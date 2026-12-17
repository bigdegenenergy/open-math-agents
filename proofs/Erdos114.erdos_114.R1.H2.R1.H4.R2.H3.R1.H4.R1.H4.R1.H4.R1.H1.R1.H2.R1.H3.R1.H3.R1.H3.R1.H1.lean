import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
  | 0 => #[0x3f3d00,0x403d00,0x100010403d01,0x1c001c403d02,0x410040413d03,0x480047413d04,0x50004f413d05,0x650064423d06,0x6c006b423d07,0x7f007d433d08,0x860084433d09,0x960093443d0a,0x9c009a443d0b,0xab00a8453d0c,0xb200ae453d0d,0xc000bb463d0e,0xc600c1463d0f,0xd300ce473d10,0xda00d4473d11,0xe600e0483d12,0xf300eb493d13,0xf900f1493d14,0x10500fc4a3d15,0x10b01024a3d16,0x117010c4b3d17,0x11d01124b3d18,0x12201164c3d18,0x128011c4c3d19,0x12d01204d3d19,0x13301264d3d1a,0x13a012b4d3d1b,0x13e012f4e3d1b,0x14401354e3d1c,0x14f013e4f3d1d,0x15501434f3d1e,0x15a0148503e1e,0x160014d503e1f,0x16a0155513d20,0x174015f523e21,0x17e0166533d22,0x1880170543e23,0x18f0175543e24,0x18e0174543d24,0x1920178553e24,0x199017d553e25,0x1a20185563e26,0x1ac018d573e27,0x1b60195583e28,0x1bc0199583e29,0x1bf019c593e29,0x1c601a1593e2a,0x1cf01a85a3e2b,0x1d801af5b3e2c,0x1e201b65c3e2d,0x1eb01bd5d3e2e,0x1f401c45e3e2f,0x1fb01c85e3e30,0x1fe01cb5f3e30,0x20701d1603e31,0x20d01d5603e32,0x21001d7613e32,0x21601db613e33,0x21901dd623e33,0x21f01e1623e34]
  | 1 => #[0x22201e3633e34,0x22801e7633e35,0x22b01e9643e35,0x23201ed643e36,0x23401ef653e36,0x23a01f2653e37,0x23d01f4663e37,0x24301f7663e38,0x24601f9673e38,0x24c01fc673e39,0x24f01fe683e39,0x2550201683e3a,0x2570203693e3a,0x25e0206693e3b,0x26002086a3e3b,0x267020b6a3e3c,0x269020c6b3e3c,0x270020f6b3e3d,0x27202106c3e3d,0x27802136c3e3e,0x27a02146d3e3e,0x28102176d3e3f,0x28302186e3e3f,0x27702106c3d3e,0x26e020c6b3d3d,0x26502086a3d3c,0x25d0203693d3b,0x25401ff683d3a,0x24b01fa673d39,0x24901f8663d39,0x24201f5663d38,0x24001f3653d38,0x23901f0653d37,0x23701ee643d37,0x23001ea643d36,0x22701e5633d35,0x22501e3623d35,0x21e01df623d34,0x21c01dd613d34,0x21501d9613d33,0x20c01d3603d32,0x20a01d15f3d32,0x20301cd5f3d31,0x20001cb5e3d31,0x1fa01c75e3d30,0x1f701c45d3d30,0x1f101c05d3d2f,0x1ee01be5c3d2f,0x1e701b95c3d2e,0x1de01b25b3d2d,0x1d501ab5a3d2c,0x1cb01a4593d2b,0x1c5019f593d2a,0x1c2019d583d2a,0x1bb0198583d29,0x1b80195573d29,0x1b20190573d28,0x1af018e563d28,0x1a80189563d27,0x1a50186553d27,0x19e0181553d26,0x1950179543d25,0x18b0171533d24,0x184016c533d23]
  | 2 => #[0x1810168523d23,0x17a0162523c22,0x17a0163523d22,0x170015a513d21,0x1650151503c20,0x160014c503d1f,0x15c01494f3d1f,0x15501424f3c1e,0x151013f4e3c1e,0x14a01394e3c1d,0x14401344e3c1c,0x139012a4d3c1b,0x12e01214c3c1a,0x12301174b3c19,0x11d01114b3c18,0x11101074a3c17,0x10b01014a3c16,0xff00f6493c15,0xf300eb483c14,0xed00e5483c13,0xe000d9473c12,0xda00d3473c11,0xcd00c7463c10,0xc600c1463c0f,0xbf00ba453c0f,0xb800b4453c0e,0xb200ae453c0d,0xa300a0443c0c,0x9c0099443c0b,0x8c008a433c0a,0x850083433c09,0x7e007d433c08,0x6c006b423c07,0x650064423c06,0x4f004f413c05,0x480047413c04,0x400040413b03,0x280027403c03,0x1c001c403c02,0xf000f403b01,0x403b00,0x3f3b00,0x3f3b01,0x3f3b02,0x3e3b03,0x3e3b04,0x3e3b05,0x3e3b06,0x3d3b07,0x3d3b08,0x21001f3d3b09,0x3600343d3b0a,0x4700443d3b0b,0x41003e3c3b0c,0x51004d3c3b0d,0x5e005a3c3b0e,0x6b00673c3b0f,0x7700723c3b10,0x7600713c3a10,0x82007c3c3b11,0x8d00863c3b12,0x96008f3c3a13,0xa000993c3a14,0xaa00a23c3a15]
  | 3 => #[0xb400ab3c3a16,0xbd00b33c3a17,0xc600bc3c3a18,0xcf00c43c3a19,0xd800cc3c3a1a,0xdf00d23d3a1a,0xe800da3d3a1b,0xf000e23d3a1c,0xf900e93d3a1d,0x10100f03d3a1e,0x10900f83d3a1f,0x10f00fd3e3a1f,0x11701043e3a20,0x11f010b3e3a21,0x12701123e3a22,0x134011d3f3a23,0x13c01243f3a24,0x13b01233f3924,0x144012a3f3a25,0x1500135403a26,0x14f0134403926,0x157013a403927,0x1620144413928,0x16a014a413929,0x175015342392a,0x17d015942392b,0x188016243392c,0x18f016743392d,0x193016b44392d,0x19a017044392e,0x19d017345392e,0x1a5017845392f,0x1ac017e453930,0x1af0181463930,0x1b70186463931,0x1c1018e473932,0x1c0018c473832,0x1ca0193483833,0x1d4019b493834,0x1dc019f493835,0x1de01a24a3835,0x1e601a64a3836,0x1e801a94b3836,0x1eb01ab4c3836,0x1f201af4c3837,0x1fc01b64d3838,0x20601bc4e3839,0x20901be4f3839,0x21001c24f383a,0x21201c450383a,0x21101c250373a,0x21c01ca51383b,0x21b01c751373b,0x21d01c952373b,0x22401cd52373c,0x22701cf53373c,0x22901d154373c,0x23001d454373d,0x23201d655373d,0x23501d856373d,0x23c01db56373e,0x23e01dc57373e,0x24001de58373e,0x24301e059373e]
  | 4 => #[0x24101dc59363e,0x24801df59363f,0x24a01e15a363f,0x24d01e25b363f,0x24f01e45c363f,0x25101e55d363f,0x25301e75e363f,0x25401e45f353f,0x25601e85f363f,0x25601e660353f,0x25001e460353e,0x25201e561353e,0x24c01e361353d,0x24e01e462353d,0x24701e262353c,0x24601de62343c,0x23f01dc62343b,0x24201dd63343b,0x23b01db63343a,0x23501d9633439,0x22f01d6633438,0x22601d2623437,0x22701d0633337,0x22501cf623337,0x21e01cc623336,0x21801c9623335,0x21201c6623334,0x20901c1613333,0x20301be613332,0x1fd01bb613331,0x1f401b6603330,0x1ee01b360332f,0x1ed01b060322f,0x1e401ab5f322e,0x1de01a75f322d,0x1d501a25e322c,0x1cf019e5e322b,0x1c601985d322a,0x1c001945d3229,0x1bd01925c3229,0x1b7018e5c3228,0x1b1018a5c3227,0x1ad01855b3127,0x1a701825b3126,0x19e017b5a3125,0x19801775a3124,0x1950174593124,0x18f0170593123,0x1860169583122,0x1800164583121,0x17d0161573121,0x177015d573120,0x16d015556311f,0x168015156311e,0x163014c55301e,0x15e014955311d,0x15a014654311d,0x154014054301c,0x14e013c54301b,0x14a013853301b,0x145013453301a,0x13b012b523019,0x1350127523018,0x1310122513018]
  | 5 => #[0x127011a503017,0x1210115503016,0x117010c4f3015,0x10d01024e3014,0x10c01024e2f14,0x10700fe4e3013,0xfc00f44d3012,0xfc00f34d2f12,0xf100ea4c2f11,0xe600df4b2f10,0xe100da4b2f0f,0xdb00d54a2f0f,0xd500d04a2f0e,0xc900c5492f0d,0xc400c0492f0c,0xbd00b9482f0c,0xb800b4482f0b,0xab00a8472f0a,0x9d009b462e09,0x980096462f08,0x8f008d452f08,0x8a0088452e07,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x570056422e04,0x510051422e03,0x3a0039412e02,0x380038412e01,0x402e00,0x3f2e00,0x3f2d00,0x3e2e01,0x3d2e01,0x3d2d02,0x3d2d03,0x3c2d03,0x3b2d04,0x3b2d05,0x3a2d06,0x392d07,0x392d08,0x382d09,0x382d0a,0x372d0a,0x372c0b,0x362c0c,0x352c0d,0x342c0e,0x342c0f,0x332c10,0x332c11,0x322c12,0x322c13,0x312c14,0x302c15,0x302b15,0x302b16,0x2f2b17,0x2f2b18,0x2e2b19,0x2d2b1a,0x2d2b1b,0x1100072c2b1c]
  | 6 => #[0x3a002c2c2a1d,0x5700472c2b1e,0x4400342b2b1e,0x5900472b2a1f,0x6c00592b2a20,0x71005d2a2a21,0x82006c2a2a22,0x86006f292a23,0x95007d292a24,0xa30089292a25,0xa7008c282a26,0xa50089282926,0xb20095282927,0xbe009f282928,0xca00aa282929,0xc300a2272929,0xce00ac27292a,0xda00b627292b,0xe500bf27292c,0xe300bc27282c,0xf000c827292d,0xf800ce27282e,0x10200d627282f,0xfc00d026282f,0x10700d8262830,0x10d00de272830,0x11600e5272831,0x11100e0262831,0x12000ed272832,0x12a00f4272833,0x12700f1272733,0x13100f7272734,0x13a00fe272735,0x1430105272736,0x1480109282736,0x151010f282737,0x1570111282638,0x165011b292639,0x16d012029263a,0x17101242a263a,0x17a01292a263b,0x17701252a253b,0x17e012d2b263b,0x18601322b263c,0x184012e2b253c,0x18801312c253c,0x19001352c253d,0x19401392d253d,0x19501372e243d,0x1a001402e253e,0x19d013b2e243e,0x1a0013e2f243e,0x1a4014130243e,0x1ac014530243f,0x1b0014831243f,0x1b3014a32243f,0x1b7014d33243f,0x1b4014833233f,0x1b7014b34233f,0x1bb014d35233f,0x1be015036233f,0x1c2015237233f,0x1bf014d37223f,0x1c2014f38223f]
  | 7 => #[0x1c6015139223f,0x1bf014f39223e,0x1c201513a223e,0x1c601533b223e,0x1c601503c213e,0x1bf014d3c213d,0x1c301503d213d,0x1c601523e213d,0x1bf014f3e213c,0x1c301513f213c,0x1c6015440213c,0x1c3014e40203c,0x1bd014c40203b,0x1c0014e41203b,0x1bc014d42203a,0x1bf014f43203a,0x1b9014d432039,0x1bc014f442039,0x1b30147441f38,0x1af0147451f37,0x1a90145451f36,0x1ac0147461f36,0x1a60145461f35,0x1a20144471f34,0x1a0013f471e34,0x19a013d471e33,0x19d013f481e33,0x197013d481e32,0x194013d491e31,0x18e013b491e30,0x1880138491e2f,0x18901364a1d2f,0x18301344a1d2e,0x17d01314a1d2d,0x177012f4a1d2c,0x175012f4b1d2b,0x16f012c4b1d2a,0x16701264b1c29,0x16101234b1c28,0x15b01214b1c27,0x155011e4b1c26,0x150011b4b1c25,0x14a01184b1c24,0x14401154b1c23,0x14301124b1b23,0x13d010f4b1b22,0x137010c4b1b21,0x13201094b1b20,0x12c01064b1b1f,0x12601034b1b1e,0x12100ff4b1b1d,0x11b00fc4b1b1c,0x11a00fa4b1a1c,0x11500f64b1a1b,0x10a00ef4a1a1a,0x10500eb4a1a19,0xff00e84a1a18,0xfa00e44a1a17,0xf900e24a1917,0xef00db491a16,0xea00d8491a15,0xe900d6491915,0xe400d2491914,0xd900c9481913]
  | 8 => #[0xd300c5481912,0xce00c1481911,0xc200b7471910,0xbd00b347190f,0xbc00b247180f,0xb700ae47180e,0xb000a746180e,0xab00a346180d,0xa6009f46180c,0x99009345180b,0x93008f45180a,0x850081441809,0x80007d441808,0x7b0079441807,0x70006d431707,0x6b0069431706,0x660065431705,0x540053421704,0x50004f421703,0x3d003c411703,0x380038411702,0x380038411701,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1601,0x3d1602,0x3d1603,0x3c1604,0x3b1505,0x3b1606,0x3a1607,0x3a1507,0x391508,0x381509,0x38150a,0x37150a,0x37150b,0x36150c,0x36150d,0x36140d,0x35140e,0x34140f,0x341410,0x331411,0x321411,0x321412,0x311412,0x311413,0x301414,0x301415,0x2f1315,0x2f1316,0x2e1317,0x2d1317,0x2d1318,0x2c1319,0x2c131a,0x2b131a,0x2b131b,0x2a131c,0x29121c,0x29121d]
  | 9 => #[0x28121e,0x28121f,0x27121f,0x271220,0x261220,0x261221,0x251121,0x251222,0x251223,0x241123,0x241124,0x231124,0x231125,0x221125,0x221126,0x211127,0x211128,0x201028,0x201029,0x1f102a,0x1f102b,0x1e102b,0x1e102c,0x1d102c,0x1d102d,0x1c102e,0x1c0f2e,0x1c0f2f,0x1b0f2f,0x1b0f30,0x1a0f30,0x1a0f31,0x190f31,0x190e31,0x190f32,0x190f33,0x180e33,0x180e34,0x170e34,0x170e35,0x160e36,0x160d36,0x160d37,0x150d37,0x150d38,0x140d38,0x120001140d39,0x130d39,0x230005130d3a,0x130c3a,0x260005130c3b,0x120c3b,0x300008120c3c,0x120b3c,0x110b3c,0x110b3d,0x370009110b3e,0x110a3e,0x48000f120a3f,0x2f0006110a3f,0x12000012093f,0x39000913093f,0x4f001014093f,0x1f000214083f]
  | 10 => #[0x3e000a15083f,0x52001116083f,0x3a000916083e,0x16073e,0x1c000217073e,0x3d000918073e,0x17000118073d,0x19063d,0x1600011a063d,0x1a063c,0x1300001b063c,0x1100001c063b,0x1d053b,0x1d053a,0x1e053a,0x1f0539,0xf0000200539,0x200439,0x200438,0x210438,0x210437,0x220437,0x230436,0x240436,0x240435,0x250435,0x250334,0x260334,0x260333,0x270333,0x270332,0x280331,0x280231,0x290331,0x290330,0x2a0230,0x2a022f,0x2b022f,0x2b022e,0x2c022e,0x2c022d,0x2d022d,0x2d022c,0x2e012c,0x2e012b,0x2f012a,0x300129,0x300128,0x310028,0x310127,0x320126,0x320026,0x320025,0x330025,0x330024,0x340024,0x340023,0x350022,0x350021,0x360020,0x36001f,0x37001f,0x37001e,0x37001d]
  | 11 => #[0x38001c,0x39001b,0x39001a,0x3a0019,0x3a0018,0x3a0017,0x3b0017,0x3b0016,0x3b0015,0x3c0014,0x3c0013,0x3c0012,0x3d0011,0x3d0010,0x3d000f,0x3e000e,0x3e000d,0x3e000c,0x3e000b,0x3e000a,0x3f0009,0x3f0008,0x3f0007,0x3f0006,0x3f0005,0x3f0004,0x3f0104,0x3f0103,0x3f0002,0x3f0102,0x3f0101,0x3f0100,0x3f0202,0x3f0203,0x3f0204,0x3f0205,0x3f0206,0x3f0207,0x3e0207,0x3e0308,0x3e0309,0x3e020a,0x3e030a,0x3e030b,0x600013e030c,0x3d030c,0x3d030d,0x3d030e,0x3d030f,0x3c040f,0x3c0410,0x3c0411,0x20000c3c0412,0x3b0412,0x3b0413,0x1700063b0414,0x3a0415,0x1000023a0416,0x390417,0xe0002390517,0x29000e390518,0x380017390519,0x120003380519,0x2c000e38051a]
  | 12 => #[0x1a000537051b,0x30000f37051c,0x40001b37061c,0x37001436061d,0x46001c36061e,0x3e001735061f,0x4c001e350620,0x46001a340621,0x530020340622,0x3f0015330622,0x4e001c330623,0x4a001d320723,0x580024320724,0x64002b320725,0x540021310725,0x50001e300726,0x5e0025300727,0x4d001b2f0727,0x69002d2f0828,0x67002b2e0829,0x6500292d082a,0x71002f2d082b,0x6400272c082b,0x70002e2c082c,0x6300252b082c,0x6f002c2b082d,0x6200242a082d,0x7c00362a092e,0x7c003429092f,0x70002d28092f,0x7c0033280930,0x7d0032270931,0x8a003d260a32,0x7e0031250933,0x8b003c250a33,0x800035240a33,0x8c003b240a34,0x810035230a34,0x8d003b230a35,0x830034220a35,0x8f003b220a36,0x91003f210b36,0x9d0045210b37,0x93003f200b37,0x95003f1f0b38,0x8b00391e0b38,0x9700401e0b39,0x8d00391d0b39,0x9a00401d0b3a,0x9d00441c0c3a,0xa000451b0c3b,0x96003f1a0c3b,0xa200461a0c3c,0xae00501a0d3c,0xa5004a190d3c,0x9c0044180d3c,0xa9004b180d3d,0x9f0045170d3d,0xa30046160d3e,0xaf0050160e3e,0xa6004a150e3e,0x9c0044140e3e,0xaa004c140e3f,0xb50056140f3f]
  | 13 => #[0xac0050130f3f,0xa10046130e3f,0xa3004a120f3f,0xaf005412103f,0xa6004d11103f,0x8c003d10103e,0x98004710113e,0xa2004e11113e,0x88003d10113d,0x9e004f11123d,0x93004511113d,0x8f004411123c,0x99004c12123c,0x89004212123b,0x94004b12133b,0x9e005313133b,0x8e004813133a,0x890045141339,0x770039141338,0x830042151338,0x7c003f151437,0x76003c161436,0x62002d161435,0x700038171435,0x5b0029171434,0x6a0035181434,0x540025181433,0x60002f181533,0x59002b191532,0x3d0017191531,0x5200271a1531,0x3300121a1530,0x4b00221b1530,0x3a00171b162f,0x1900051c152e,0x3000111c162e,0x1c162d,0x25000b1d162d,0x1d162c,0x1500041e162c,0x1e162b,0x1f162a,0x1f172a,0x1f1729,0x201729,0x201728,0x211727,0x221726,0x231725,0x241724,0x241824,0x241823,0x251822,0x261821,0x271820,0x27181f,0x28181f,0x28181e,0x29181e,0x29181d,0x2a191c,0x2b191b,0x2b191a,0x2c191a]
  | 14 => #[0x2c1919,0x2d1919,0x2d1918,0x2e1917,0x2e1a17,0x2f1a16,0x301915,0x301a15,0x301a14,0x311a14,0x321a13,0x321a12,0x331a11,0x341a10,0x341b10,0x341b0f,0x351b0e,0x361b0d,0x361b0c,0x371b0c,0x371b0b,0x381b0a,0x391b09,0x391b08,0x3a1c08,0x3a1c07,0x3b1c06,0x3b1c05,0x3c1c05,0x3c1c04,0x3d1c03,0x3d1c02,0x3e1c01,0x3f1c00,0x3f1d00,0x401d00,0xe000e401d01,0x390038411d02,0x3e003d411d03,0x550054421d04,0x5a0059421d05,0x6c006b431d06,0x720070431e07,0x82007f441e08,0x870084441e09,0x8d0089441e0a,0x960092451e0a,0x9b0096451e0b,0xa1009b451e0c,0xae00a7461e0d,0xb300ac461e0e,0xb900b1461e0f,0xba00b1461f0f,0xc600bd471f10,0xcc00c1471f11,0xd100c6471f12,0xd800cc481f12,0xdd00d0481f13,0xe300d5481f14,0xe800d9481f15,0xf400e3491f16,0xfa00e8492017,0x10000ed492018,0x10600f1492019]
  | 15 => #[0x10c00f549201a,0x11600fe4a201b,0x11c01024a201c,0x12201064a201d,0x128010a4a201e,0x129010c4a211e,0x12f01104a211f,0x13501144a2120,0x13b01184a2121,0x141011c4a2122,0x14701204a2123,0x14d01234a2124,0x15301274a2125,0x155012a4a2225,0x15b012d4a2226,0x16101314a2227,0x16701354a2228,0x16d01384a2229,0x16a0135492229,0x170013949222a,0x176013c49222b,0x178013f49232b,0x17e014349232c,0x185014649232d,0x181014348232d,0x188014748232e,0x18e014a48232f,0x18b014747232f,0x191014b472330,0x198014e472331,0x19a0151472431,0x1a00155472432,0x19d0152462432,0x1a40155462433,0x1a70156452434,0x1ae0159452435,0x1aa0157442435,0x1b1015a442436,0x1b0015c432536,0x1b7015f432537,0x1b5015b432437,0x1b4015d422537,0x1bb0160422538,0x1b8015d412538,0x1be0161412539,0x1bb015e402539,0x1c2016140253a,0x1c5016640263a,0x1c101633f263a,0x1bf015f3f253a,0x1c801663f263b,0x1c501643e263b,0x1c101623d263b,0x1c901653d263c,0x1c501623c263c,0x1c901633b263d,0x1c601613a263d,0x1c801653a273d,0x1cf01683a273e,0x1cc016639273e,0x1c9016438273e,0x1c5016137273e,0x1cd016537273f,0x1c9016236273f]
  | 16 => #[0x1cc016636283f,0x1c8016435283f,0x1c5016134283f,0x1c1015f33283f,0x1be015c32283f,0x1ba015931283f,0x1bd015d31293f,0x1b7015630283f,0x1b9015b30293f,0x1b601582f293f,0x1b201552e293f,0x1a6014d2d293e,0x1a3014a2c293e,0x1a5014e2c2a3e,0x19901462b2a3d,0x19501432a2a3d,0x189013a292a3c,0x18b013e292b3c,0x17e0135282b3b,0x17c0131282a3b,0x171012b272b3a,0x1680125272b39,0x1640121262b39,0x15b011b262b38,0x15d011e262c38,0x1540118262c37,0x146010d252c36,0x13c0105252c35,0x13300fe252c34,0x12900f7252c33,0x11f00ef252c32,0x12100f2252d32,0x11700ea252d31,0x10d00e2252d30,0x10200d9252d2f,0xf700d0252d2e,0xec00c7252d2d,0xe100bd252d2c,0xea00c6262e2c,0xde00bd262e2b,0xdc00ba262d2b,0xd300b3262e2a,0xc600a8262e29,0xba009d262e28,0xc200a5272e28,0xb5009a272e27,0xa7008e272e26,0xa3008a282e25,0x94007d282e24,0x870072282f23,0x92007c292f23,0x80006b292e22,0x82006e292f22,0x71005e292f21,0x6c005a2a2f20,0x5700472a2f1f,0x5200422b2f1e,0x3500282b2f1d,0x2e00212c2f1c,0x2c2f1b,0x2d2f1a,0x2d301a,0x2d3019,0x2e2f18]
  | 17 => #[0x2e3018,0x2f3017,0x2f3016,0x303015,0x313014,0x313013,0x323012,0x323011,0x333010,0x33310f,0x34310f,0x34300e,0x35310d,0x36310c,0x36310b,0x37310b,0x37310a,0x383109,0x383108,0x393107,0x3a3107,0x3a3106,0x3a3105,0x3b3105,0x3c3104,0x3c3103,0x3c3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0x380038413201,0x3a003a413202,0x520051423203,0x650064433204,0x6a0069433205,0x760075443205,0x7b007a443206,0x850084453306,0x8b0089453307,0x990097463308,0x9e009c463309,0xac00a947330a,0xb900b548330b,0xbe00ba48330c,0xcb00c649330d,0xd600d14a330e,0xdc00d64a330f,0xe200dc4b330f,0xed00e74c3310,0xf300ec4c3311,0xfe00f64d3312,0x10300fb4d3313,0x10801004e3313,0x10e01054e3414,0x119010e4f3415,0x1230118503416,0x12d0121513417,0x1330126513418,0x13d012e523419,0x143013352341a,0x147013753341a]
  | 18 => #[0x14d013c53341b,0x151014054341b,0x157014454341c,0x160014c55341d,0x166015155341e,0x170015a56351f,0x1790161573420,0x17a0162573520,0x1800166573521,0x189016e583522,0x18f0172583523,0x1920175593523,0x198017a593524,0x1a201815a3525,0x1a801855a3526,0x1b1018c5b3527,0x1b701905b3528,0x1ba01935c3528,0x1c001975c3529,0x1ca019f5d362a,0x1cf01a15d352b,0x1d001a35d362b,0x1d901aa5e362c,0x1df01ad5e362d,0x1e601b15e362e,0x1e801b45f362e,0x1ef01b75f362f,0x1f501bb5f3630,0x1f701bd603630,0x1fe01c1603631,0x20401c4603632,0x20d01c9613633,0x21301cd613634,0x21501cf613734,0x21b01d2613735,0x22101d6613736,0x22801d9613737,0x22e01dc613738,0x23501df613739,0x23b01e261373a,0x24301e761383b,0x24201e461373b,0x24a01ea61383c,0x24701e960383c,0x24e01eb60383d,0x25201ed5f383e,0x25001eb5e383e,0x25701ee5e383f,0x25501ec5d383f,0x25601ef5d393f,0x25401ee5c393f,0x25201ec5b393f,0x24f01eb5a393f,0x24d01e959393f,0x24b01e758393f,0x24801e657393f,0x24101e357393e,0x23f01e156393e,0x23d01df55393e,0x23e01e2553a3e,0x23c01e0543a3e,0x23a01dd54393e,0x23501dd543a3d,0x23201db533a3d]
  | 19 => #[0x23001d9523a3d,0x22901d5523a3c,0x22601d3513a3c,0x22401d1503a3c,0x21a01cc4f3a3b,0x21701c94e3a3b,0x21001c54e3a3a,0x20e01c34d3a3a,0x20401bd4c3a39,0x1fa01b64b3a38,0x1f701b44a3a38,0x1f001af4a3a37,0x1ed01ad493a37,0x1e601a8493a36,0x1e701ab493b36,0x1db01a1483a35,0x1dd01a3483b35,0x1da01a1473b35,0x1d2019c473b34,0x1cf0199463b34,0x1c80194463b33,0x1be018c453b32,0x1b30184443b31,0x1ab017e443b30,0x1a8017c433b30,0x1a10176433b2f,0x196016d423b2e,0x18e0168423b2d,0x18b0164413b2d,0x183015f413b2c,0x1780155403b2b,0x170014f403b2a,0x1680149403b29,0x16401453f3b29,0x15d01403f3c28,0x155013a3f3c27,0x15001343e3b27,0x149012f3e3c26,0x14101283e3c25,0x13901223e3c24,0x134011d3d3c24,0x12c01163d3c23,0x124010f3d3c22,0x11c01083d3c21,0x10e00fc3c3c20,0x10500f43c3c1f,0xfd00ed3c3c1e,0xf400e53c3c1d,0xec00dd3c3c1c,0xe300d63c3c1b,0xdc00cf3b3c1b,0xd300c73b3c1a,0xca00be3b3c19,0xc000b63b3c18,0xb700ad3b3c17,0xad00a43b3c16,0xa3009b3b3c15,0x9800913b3c14,0x8e00873b3c13,0x82007c3b3c12,0x7700713b3c11,0x6a00653b3c10,0x6c00673c3c0f,0x5f005b3c3c0e]
  | 20 => #[0x52004e3c3d0d,0x42003f3c3d0c,0x2e002c3c3c0b,0xd000b3c3d0a,0x3c3c09,0x3d3d08,0x3d3d07,0x3d3d06,0x3d3d05,0x3e3d04,0x3e3d03,0x3e3d02,0x3f3d01,0x960093443e0a,0xab00a8453e0c,0xb200ae453e0d,0xc700c2463e0f,0xd400ce473e10,0xda00d4473e11,0xe700e0483e12,0xf300ec493e13,0xf900f1493e14,0x10500fc4a3e15,0x10c01024a3e16,0x117010d4b3e17,0x11e01124b3e18,0x12201174c3e18,0x129011c4c3e19,0x12d01214d3e19,0x13401264d3e1a,0x13a012c4d3e1b,0x13e01304e3e1b,0x14501354e3e1c,0x14f013f4f3e1d,0x15601444f3e1e,0x16a0156513e20,0x17e0167533e22,0x27902116d3d3e,0x27f02136d3d3f,0x28202156e3d3f,0x270020d6c3d3d,0x20b01d1603c32,0x1ff01c95e3c31,0x1f901c55e3c30,0x1f001be5d3c2f,0x1ed01bc5c3c2f,0x1e601b85c3c2e,0x1dd01b15b3c2d,0x1d401aa5a3c2c,0x1ca01a3593c2b,0x1c4019e593c2a,0x1c1019b583c2a,0x1ba0197583c29,0x1b70194573c29,0x1b1018f573c28,0x1ae018c563c28,0x1a70187563c27,0x1a40184553c27,0x19e0180553c26,0x1940178543c25,0x18d0173543c24,0x18a016f533c24,0x183016a533c23,0x1800167523c23]
  | 21 => #[0x16f0159513c21,0x15f014b503c1f,0x15b01484f3c1f,0x12301164b3b19,0x10a01004a3b16,0xff00f6493b15,0xf300ea483b14,0xec00e5483b13,0xe000d9473b12,0xd900d3473b11,0xcc00c7463b10,0xc600c1463b0f,0xbf00ba453b0f,0xb800b4453b0e,0xb100ad453b0d,0xa3009f443b0c,0x9c0099443b0b,0x8c008a433b0a,0x850083433b09,0x7e007d433b08,0x6c006b423b07,0x650064423b06,0x4f004f413b05,0x480047413b04,0x400040413a03,0x270027403b03,0x1c001c403b02,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3e3a03,0x3e3a04,0x3e3a05,0x3e3a06,0x3d3a07,0x3d3a08,0x20001e3d3a09,0x3600333d3a0a,0x4600433d3a0b,0x40003d3c3a0c,0x50004c3c3a0d,0x5e005a3c3a0e,0x6a00663c3a0f,0x7600703c3910,0x81007c3c3a11,0x8c00863c3a12,0x96008f3c3913,0xa000983c3914,0xaa00a13c3915,0xb300aa3c3916,0xbc00b23c3917,0xc600bb3c3918,0xcf00c33c3919,0xd800cb3c391a,0xde00d23d391a,0xe700d93d391b,0xef00e13d391c,0xf800e83d391d,0x10000ef3d391e,0x10800f73d391f,0x10e00fc3e391f,0x11601033e3920]
  | 22 => #[0x11e010a3e3921,0x12601113e3922,0x125010f3e3822,0x132011b3f3823,0x13a01213f3824,0x14201283f3825,0x14e0132403826,0x1560138403827,0x1610142413828,0x1690148413829,0x174015142382a,0x17c015742382b,0x187016043382c,0x18e016643382d,0x191016944382d,0x199016e44382e,0x19b016f45372e,0x1a4017745382f,0x1ab017c453830,0x1ad017d463730,0x1b40182463731,0x1be018a473732,0x1c90191483733,0x1d30198493734,0x1da019d493735,0x1dd019f4a3735,0x1e401a44a3736,0x1e701a64b3736,0x1ea01a94c3736,0x1f101ad4c3737,0x1fb01b34d3738,0x1f901b14d3638,0x20301b74e3639,0x20601b94f3639,0x20d01bd4f363a,0x20f01bf50363a,0x21901c451363b,0x21b01c652363b,0x22201ca52363c,0x22501cc53363c,0x22701ce54363c,0x22e01d154363d,0x22f01cf55353d,0x23101d355363d,0x23201d156353d,0x23801d456353e,0x23b01d657353e,0x23d01d758353e,0x23f01d959353e,0x24601dc59353f,0x24901dd5a353f,0x24b01df5b353f,0x24901db5b343f,0x24d01e05c353f,0x24b01dc5c343f,0x24e01de5d343f,0x25001df5e343f,0x25201e15f343f,0x25501e260343f,0x24e01e060343e,0x24c01dc60333e,0x24f01dd61333e,0x24801db61333d,0x24b01dd62333d]
  | 23 => #[0x24401db62333c,0x23e01d862333b,0x24001da63333b,0x23801d463323a,0x23201d2633239,0x22c01cf633238,0x22301cb623237,0x22601cd633237,0x21d01c9623236,0x21501c3623135,0x20f01c0623134,0x20601bc613133,0x20001b9613132,0x1fa01b6613131,0x1f101b1603130,0x1eb01ae60312f,0x1ea01ab60302f,0x1e301a85f312e,0x1db01a35f302d,0x1d3019d5e302c,0x1cd019a5e302b,0x1c401945d302a,0x1be01905d3029,0x1bb018e5c3029,0x1b5018a5c3028,0x1af01865c3027,0x1ab01825b2f27,0x1a601805b3026,0x19c01775a2f25,0x19601745a2f24,0x1930171592f24,0x18d016d592f23,0x1840166582f22,0x17e0162582f21,0x17b015f572f21,0x175015a572f20,0x16c0153562f1f,0x166014f562f1e,0x162014a552e1e,0x15d0147552f1d,0x1590143542f1d,0x153013e542e1c,0x14d013a542e1b,0x1490136532e1b,0x1430132532e1a,0x13a0129522e19,0x1340125522e18,0x1300121512e18,0x1260118502e17,0x1200113502e16,0x116010a4f2e15,0x10c01014e2e14,0x10b01004e2d14,0x10600fd4e2e13,0xfc00f34d2e12,0xfb00f24d2d12,0xf000e84c2d11,0xe500de4b2d10,0xe000da4b2d0f,0xda00d44a2d0f,0xd400cf4a2d0e,0xc900c4492d0d,0xc300bf492d0c,0xbd00b8482d0c]
  | 24 => #[0xb700b4482d0b,0xaa00a7472d0a,0x9d009a462c09,0x980096462c08,0x8f008d452c08,0x8a0088452c07,0x7a0079442c06,0x6a0069432c05,0x640064432c04,0x570056422c04,0x510051422c03,0x390039412c02,0x380038412c01,0x402c00,0x3f2c00,0x3f2b00,0x3e2b01,0x3d2b01,0x3d2b02,0x3d2b03,0x3c2b03,0x3b2b04,0x3b2b05,0x3a2b06,0x392b07,0x392b08,0x392a08,0x382b09,0x382b0a,0x372a0a,0x372a0b,0x362a0c,0x352a0d,0x342a0e,0x342a0f,0x332a10,0x332a11,0x322a12,0x322913,0x312914,0x302915,0x302916,0x2f2917,0x2f2918,0x2e2919,0x2d291a,0x2d281a,0x2d291b,0x2c291c,0x2c281c,0x3100222c281d,0x4d003d2c281e,0x3700272b281e,0x5200402b281f,0x6700532b2820,0x6b00562a2821,0x7c00662a2822,0x800069292823,0x900077292824,0x8d0074292724,0x9b0080292725,0x9f0083282726,0xad008f282727,0xb9009a282728]
  | 25 => #[0xc500a4282729,0xbe009c272729,0xca00a627272a,0xc700a327262a,0xd300ad27262b,0xde00b627262c,0xe900bf27262d,0xf300c727262e,0xfd00cf27262f,0xf700ca26262f,0x10200d2262630,0x10500d4272530,0x11100df272631,0x10c00da262631,0x10f00db272531,0x11900e3272532,0x12200ea272533,0x12c00f1272534,0x13500f7272535,0x13200f3272435,0x13e00fe272536,0x13b00fa272436,0x14000fe282436,0x1490104282437,0x152010a282438,0x15f0113292439,0x168011929243a,0x16901182a233a,0x172011d2a233b,0x17601202b233b,0x17e01252b233c,0x18201282c233c,0x18a012d2c233d,0x18701282c223d,0x18b012b2d223d,0x18f012e2e223d,0x19701322e223e,0x19b01352f223e,0x19e013830223e,0x19b013330213e,0x1a3013630213f,0x1a7013931213f,0x1aa013c32213f,0x1ae013e33213f,0x1b2014134213f,0x1ae013b34203f,0x1b2013e35203f,0x1b6014036203f,0x1b9014237203f,0x1bd014438203f,0x1bd0141391f3f,0x1b6013e391f3e,0x1b901413a1f3e,0x1bd01433b1f3e,0x1c001453c1f3e,0x1b901433c1f3d,0x1bd01453d1f3d,0x1ba013f3d1e3d,0x1bd01413e1e3d,0x1b7013f3e1e3c,0x1ba01413f1e3c,0x1be0143401e3c,0x1b70141401e3b,0x1ba0142411e3b]
  | 26 => #[0x1b7013c411d3b,0x1b4013c421d3a,0x1b7013e431d3a,0x1b0013c431d39,0x1b4013e441d39,0x1ad013c441d38,0x1aa013c451d37,0x1a70136451c37,0x1a10134451c36,0x1a40136461c36,0x19e0134461c35,0x19b0134471c34,0x1950132471c33,0x1980134481c33,0x196012e481b33,0x190012d481b32,0x18d012d491b31,0x187012b491b30,0x1810129491b2f,0x185012b4a1b2f,0x17f01294a1b2e,0x17701224a1a2d,0x17101204a1a2c,0x16f01214b1a2b,0x169011f4b1a2a,0x16101184b1929,0x163011d4b1a29,0x15d011a4b1a28,0x15b01164b1928,0x15601144b1927,0x15001114b1926,0x14a010f4b1925,0x145010d4b1924,0x13f010a4b1923,0x13e01064b1823,0x13801044b1822,0x13301014b1821,0x12d00ff4b1820,0x12800fc4b181f,0x12200fa4b181e,0x11d00f74b181d,0x11700f44b181c,0x11600f14b171c,0x11100ee4b171b,0x10700e74a171a,0x10100e44a1719,0xfc00e14a1718,0xf700de4a1717,0xec00d6491716,0xe700d3491715,0xe100cd491614,0xd600c4481613,0xd100c1481612,0xcc00bd481611,0xc000b4471610,0xbb00b047160f,0xba00af47150f,0xb600ac47160e,0xaf00a546160e,0xa900a046150d,0xa4009c46150c,0x97009145150b,0x92008d45150a,0x84007f441509]
  | 27 => #[0x7f007b441508,0x7a0078441507,0x6f006c431407,0x6a0068431406,0x660064431405,0x530052421404,0x4f004f421403,0x3d003c411403,0x380038411402,0x380038411401,0xd000d401401,0x401400,0x3f1400,0x3f1300,0x3e1301,0x3d1302,0x3d1303,0x3c1304,0x3b1305,0x3b1306,0x3a1307,0x391208,0x381209,0x38120a,0x37120a,0x37120b,0x36120c,0x36120d,0x36110d,0x35120e,0x34120f,0x34110f,0x341110,0x331111,0x321111,0x321112,0x311112,0x311113,0x301114,0x301115,0x2f1015,0x2f1016,0x2e1017,0x2d1017,0x2d1018,0x2c1019,0x2c101a,0x2b101a,0x2b101b,0x2a101c,0x290f1c,0x290f1d,0x280f1e,0x280f1f,0x270f1f,0x270f20,0x260f20,0x260f21,0x250e21,0x250f22,0x250f23,0x240e23,0x240e24,0x230e24]
  | 28 => #[0x230e25,0x220e25,0x220e26,0x210e27,0x210e28,0x200d28,0x200d29,0x1f0d2a,0x1f0d2b,0x1e0d2b,0x1e0d2c,0x1d0d2c,0x1d0d2d,0x1c0d2e,0x1c0c2e,0x1c0c2f,0x1b0c2f,0x1b0c30,0x1a0c30,0x1a0c31,0x190c31,0x190b31,0x190b32,0x190b33,0x180b33,0x180b34,0x170b34,0x170b35,0x160b36,0x160a36,0x160a37,0x150a37,0x150a38,0x140a38,0x140a39,0x140939,0x130a39,0x13093a,0x13093b,0x12093b,0x12093c,0x12083c,0x11083c,0x11083d,0x11083e,0x11073e,0x12073f,0x11073f,0x12063f,0x13063f,0x14063f,0x14053f,0x15053f,0x15043f,0x16043f,0x16043e,0x17043e,0x18043e,0x18043d,0x19033d,0x1a033d,0x1a033c,0x1b033c,0x1b023c]
  | 29 => #[0x1c033b,0x1c023b,0x1d023b,0x1d023a,0x1e023a,0x1f0239,0x200239,0x200139,0x200138,0x210138,0x210137,0x220137,0x230136,0x230036,0x240136,0x240135,0x250035,0x250034,0x260034,0x260033,0x270033,0x270032,0x280031,0x290031,0x290030,0x2a0030,0x2a002f,0x2b002f,0x2b002e,0x2c002e,0x2c002d,0x2d002d,0x2d002c,0x2e002c,0x2e002b,0x2f002a,0x300029,0x300028,0x310027,0x3a0119,0x3a0118,0x3a0117,0x3b0117,0x3b0116,0x3b0115,0x3c0114,0x3c0113,0x3c0112,0x3c0212,0x1400033d0211,0x3d0210,0x3d020f,0x1c00083e020e,0x600003e020d,0x1a000f3f0309,0x800023f0308,0x3f0307,0x3f0306,0x3f0305,0x3f0404,0x3f0403,0x3f0402,0x3f0401,0x3f0400]
  | 30 => #[0x3f0502,0x3f0503,0x3f0504,0x3f0505,0x3f0506,0x3f0507,0x3e0607,0x3e0608,0x3e0609,0x3e060a,0x18000e3e060b,0x27001b3e060c,0x3d060c,0x3d060d,0x1c000f3d060e,0x2c001b3d060f,0x3c070f,0x1e00103c0710,0x2f001d3c0711,0x3c00263c0712,0x1b000b3b0712,0x2e001a3b0713,0x3c00243b0714,0x3800213a0815,0x46002a3a0816,0x3c0022390817,0x4a002b390818,0x550033390819,0x420023380819,0x4f002c38081a,0x48002637081b,0x55002e37081c,0x5c003637091c,0x58003136091d,0x63003936091e,0x5f003535091f,0x6a003c350920,0x680038340921,0x7a0047340a22,0x6d003d330a22,0x70003b330923,0x6b003a320a23,0x760041320a24,0x810047320a25,0x75003f310a25,0x73003c300a26,0x7e0043300a27,0x72003a2f0a27,0x86004a2f0b28,0x8600482e0b29,0x8600472d0b2a,0x90004d2d0b2b,0x8600452c0b2b,0x90004c2c0b2c,0x8600442b0b2c,0x91004b2b0b2d,0x8600432a0b2d,0x9a00532a0c2e,0x9b0052290c2f,0x91004b280c2f,0x9c0051280c30,0x9e0051270c31,0xa6005a270d31,0xa8005a260d32]
  | 31 => #[0xaa0059250d33,0xa10053240d33,0xac0059240d34,0xa30053230d34,0xae0059230d35,0xa50053220d35,0xb00059220d36,0xb0005d210e36,0xbb0063210e37,0xb3005d200e37,0xb5005d1f0e38,0xad00571e0e38,0xb8005e1e0e39,0xc100671e0f39,0xb900611d0f39,0xbb005e1d0e3a,0xbc00621c0f3a,0xbf00631b0f3b,0xb7005d1a0f3b,0xc300631a0f3c,0xcb006c1a103c,0xc4006719103c,0xbc006118103c,0xc7006818103d,0xc0006317103d,0xc3006416103e,0xcc006d16113e,0xc5006715113e,0xbd006114113e,0xc9006914113f,0xd1007114123f,0xca006c13123f,0xc1006313113f,0xc2006612123f,0xcb006f12133f,0xc3006911133f,0xad005a10133e,0xb6006310143e,0xbf006911143e,0xa8005910143d,0xb1006011143d,0xb9006911153d,0xab005f11153c,0xb4006612153c,0xa6005c12153b,0xb7006b13163b,0xa9006113163a,0xa1005913153a,0xa3005e141639,0x940053141638,0x9e005c151638,0x960058151737,0x910055161736,0x800048161735,0x8b0051171735,0x790044171734,0x86004e181734,0x730040181733,0x7c0048181833,0x760044191832,0x610034191831,0x7000401a1831,0x5a00301a1830,0x69003c1b1830]
  | 32 => #[0x53002b1b182f,0x4b00261c182e,0x55002e1c192e,0x3700181c192d,0x4e00291d192d,0x2c00101d192c,0x4600241e192c,0x1e00081e192b,0x1f192a,0x1f1a29,0x110003201a29,0x201928,0x201a28,0x211a27,0x221a26,0x231a25,0x241a24,0x241b24,0x241b23,0x251b22,0x261b21,0x271b20,0x271b1f,0x281b1f,0x281b1e,0x291b1e,0x291b1d,0x2a1c1c,0x2b1c1b,0x2b1c1a,0x2c1c1a,0x2c1c19,0x2d1c19,0x2d1c18,0x2e1c17,0x2f1c16,0x301c15,0x301d15,0x301d14,0x311d14,0x321d13,0x321d12,0x331d11,0x341d10,0x341d0f,0x351d0e,0x361d0d,0x361e0d,0x361e0c,0x371e0c,0x371e0b,0x381e0a,0x391e09,0x391e08,0x3a1e08,0x3a1e07,0x3b1e06,0x3b1e05,0x3c1f05,0x3c1f04,0x3d1f03,0x3d1f02,0x3e1f01,0x3f1f00]
  | 33 => #[0x401f00,0xe000e401f01,0xe000e402001,0x390039412002,0x3e003e412003,0x550054422004,0x5b0059422005,0x6d006b432006,0x720070432007,0x820080442008,0x880085442009,0x8e008a44210a,0x97009345210a,0x9c009845210b,0xa2009d45210c,0xaf00a946210d,0xb500ae46210e,0xbb00b346210f,0xc700be472110,0xcd00c3472111,0xd300c9472212,0xd900cf482212,0xdf00d3482213,0xe500d8482214,0xeb00dd482215,0xf600e7492216,0xfc00eb492217,0x10200f0492218,0x10800f4492219,0x10900f5492319,0x10f00fa49231a,0x11901034a231b,0x11f01074a231c,0x125010b4a231d,0x12b01104a231e,0x13101144a231f,0x13701184a2320,0x13f011e4a2421,0x14501224a2422,0x14b01274a2423,0x151012b4a2424,0x157012f4a2425,0x15e01334a2426,0x16401364a2427,0x16c013d4a2528,0x17201414a2529,0x16d013b492429,0x16e013e492529,0x175014149252a,0x17b014549252b,0x182014949252c,0x188014d49252d,0x185014a48252d,0x18d015048262e,0x193015448262f,0x192015148252f,0x190015147262f,0x1970155472630,0x19d0158472631,0x1a4015c472632,0x1a10159462632,0x1a7015d462633,0x1ab015e452634,0x1ad0161452734]
  | 34 => #[0x1b40165452735,0x1b10162442735,0x1b70166442736,0x1b40163432736,0x1bb0167432737,0x1b80164422737,0x1bf0168422738,0x1bc0166412738,0x1be0169412838,0x1c5016d412839,0x1c2016a402839,0x1c9016e40283a,0x1c6016b3f283a,0x1cd016f3f283b,0x1c9016c3e283b,0x1c6016a3d283b,0x1cd016d3d283c,0x1d001713d293c,0x1ca016b3c283c,0x1cc016f3c293c,0x1d001703b293d,0x1cd016d3a293d,0x1d401713a293e,0x1d1016e39293e,0x1cd016c38293e,0x1ca016937293e,0x1cc016d372a3e,0x1d40171372a3f,0x1d1016f362a3f,0x1cd016c352a3f,0x1ca0169342a3f,0x1c60167332a3f,0x1c9016b332b3f,0x1c50168322b3f,0x1c30164322a3f,0x1c20165312b3f,0x1be0162302b3f,0x1bb01602f2b3f,0x1b7015d2e2b3f,0x1ab01552d2b3e,0x1ae01592d2c3e,0x1aa01562c2c3e,0x19e014d2b2c3d,0x19a014a2a2c3d,0x18e0141292c3c,0x1900145292d3c,0x183013c282d3b,0x1760132272d3a,0x16d012c272d39,0x1690128262d39,0x16b012b262e39,0x1620124262e38,0x1600121262d38,0x159011e262e37,0x14b0113252e36,0x141010b252e35,0x1370104252e34,0x12d00fc252e33,0x13000ff252f33,0x12300f5252e32,0x12600f7252f32,0x11b00ef252f31,0x11100e7252f30,0x10600de252f2f]
  | 35 => #[0xfc00d5252f2e,0xf100cc252f2d,0xe500c3252f2c,0xee00cc26302c,0xe300c226302b,0xe000bf262f2b,0xd700b826302a,0xcb00ad263029,0xbe00a2263028,0xc600aa273028,0xb9009f273027,0xac0093273026,0xa7008f283025,0x990082283024,0x8c0077283123,0x960081293123,0x850071293022,0x870073293122,0x760063293121,0x71005f2a3120,0x5d004d2a311f,0x5700482b311e,0x3d00302b311d,0x36002a2c311c,0x2c311b,0x2d311a,0x2d3119,0x2e3118,0x2e3218,0x2f3217,0x2f3216,0x303215,0x313214,0x313213,0x323212,0x323211,0x333210,0x33320f,0x34320f,0x34320e,0x35330d,0x36330c,0x36330b,0x37330b,0x37330a,0x383309,0x383308,0x393307,0x3a3307,0x3a3306,0x3a3305,0x3b3305,0x3c3304,0x3c3303,0x3d3302,0x3e3301,0x3e3300,0x3f3400,0x403400,0xf000f403401,0x380038413401,0x3a003a413402,0x520051423403,0x650065433404]
  | 36 => #[0x6a006a433405,0x760075443405,0x7b007a443406,0x860084453406,0x8b0089453407,0x990097463408,0x9f009c463409,0xac00aa47350a,0xb900b648350b,0xb900b648340b,0xbf00bb48350c,0xcb00c749350d,0xd700d24a350e,0xdd00d74a350f,0xe300dd4b350f,0xee00e84c3510,0xf300ed4c3511,0xfe00f74d3512,0x10400fc4d3513,0x10901014e3513,0x10f01064e3514,0x119010f4f3515,0x1240118503516,0x12e0122513617,0x1340127513618,0x13e012f523519,0x13e0130523619,0x144013552361a,0x148013953361a,0x14e013d53361b,0x152014154361b,0x158014654361c,0x162014e55361d,0x167015355361e,0x171015b56361f,0x17a0163573620,0x1800167573621,0x18a016f583622,0x1900174583623,0x1930177593623,0x199017b593624,0x1a301845a3725,0x1a901885a3726,0x1b3018f5b3727,0x1b901935b3728,0x1bc01965c3728,0x1c2019a5c3729,0x1cb01a15d372a,0x1d101a55d372b,0x1da01ab5e372c,0x1e001af5e372d,0x1e701b35e372e,0x1e901b65f372e,0x1f001b95f372f,0x1f701bf5f3830,0x1f901bf603730,0x20001c5603831,0x20601c9603832,0x20f01ce613833,0x21601d2613834,0x21c01d5613835,0x22301d8613836,0x22901db613837,0x23001df613838]
  | 37 => #[0x23601e2613839,0x23801e4613939,0x23e01e861393a,0x24501eb61393b,0x24b01ed61393c,0x24901ec60393c,0x25001ef60393d,0x25401f05f393e,0x25201ee5e393e,0x25301f15e3a3e,0x25a01f45e3a3f,0x25801f35d3a3f,0x25601f15c3a3f,0x25301f05b3a3f,0x25101ee5a3a3f,0x24f01ec593a3f,0x24c01eb583a3f,0x24a01e9573a3f,0x24301e6573a3e,0x24101e4563a3e,0x24001e5553b3e,0x23d01e3543b3e,0x23601e0543b3d,0x23401de533b3d,0x23101dc523b3d,0x22a01d8523b3c,0x22801d6513b3c,0x22501d4503b3c,0x21c01ce4f3b3b,0x21901cc4e3b3b,0x21201c84e3b3a,0x20f01c64d3b3a,0x20501bf4c3b39,0x1fb01b94b3b38,0x1f801b64a3b38,0x1f101b24a3b37,0x1ee01af493b37,0x1e801ad493c36,0x1de01a5483c35,0x1db01a3473c35,0x1d4019e473c34,0x1d1019b463c34,0x1c90196463c33,0x1bf018e453c32,0x1b40186443c31,0x1ad0180443c30,0x1a9017d433c30,0x1a20178433c2f,0x197016f423c2e,0x18f0169423c2d,0x18c0166413c2d,0x1840160413c2c,0x1790157403c2b,0x1710151403c2a,0x169014b403c29,0x16501463f3c29,0x15101363e3c27,0x11c01093d3d21,0x10600f53c3d1f,0xfe00ee3c3d1e,0xf500e63c3d1d,0xec00de3c3d1c,0xe400d73c3d1b,0xdd00d03b3d1b]
  | 38 => #[0xd400c83b3d1a,0xca00bf3b3d19,0xc100b73b3d18,0xb700ae3b3d17,0xad00a53b3d16,0xa3009b3b3d15,0x9900923b3d14,0x8e00883b3d13,0x83007d3b3d12,0x7700723b3d11,0x6b00663b3d10,0x6c00683c3d0f,0x60005c3c3d0e,0x2f002c3c3d0b,0x3c3d09,0x3a003a413d02,0x5e005e423d05,0x780077433d07,0xa500a2453d0b,0xb900b5463d0d,0xcd00c8473d0f,0xd900d4483d10,0xe000da483d11,0xec00e5493d12,0xfe00f64a3d14,0x11001064b3d16,0x11b01114c3d17,0x137012a4e3d1a,0x14801394f3d1c,0x1530142503d1d,0x1590147503d1e,0x15e014c513e1e,0x1640151513e1f,0x16d0159523d20,0x1780162533e21,0x181016a543d22,0x1910177553d24,0x196017b563e24,0x19c0180563e25,0x1a60188573e26,0x1af0190583e27,0x1c2019f5a3e29,0x1c901a45a3e2a,0x1d201ab5b3e2b,0x1db01b25c3e2c,0x1e501b95d3e2d,0x1ee01c05e3e2e,0x1f701c65f3e2f,0x20001cd603e30,0x20901d3613e31,0x21201da623e32,0x22401e5643e34,0x22d01eb653e35,0x23601f1663e36,0x27f02156c3e3f,0x27602116b3e3e,0x275020e6b3d3e,0x26c020a6a3d3d,0x26d020d6a3e3d,0x2630206693d3c,0x2650209693e3c,0x25a0202683d3b,0x25201fd673d3a,0x24601f6653d39]
  | 39 => #[0x23d01f1643d38,0x23401ec633d37,0x22e01e8633d36,0x22b01e6623d36,0x22201e1613d35,0x21901db603d34,0x21301d7603d33,0x21001d55f3d33,0x20701cf5e3d32,0x1fe01c85d3d31,0x1f401c25c3d30,0x1eb01bb5b3d2f,0x1e501b75b3d2e,0x1e201b45a3d2e,0x1db01b05a3d2d,0x1d201a9593d2c,0x1c801a1583d2b,0x1bf019a573d2a,0x1b50192563d29,0x1ab018b553d28,0x1a20183543d27,0x19b017e543d26,0x198017b533d26,0x1910176533d25,0x187016d523d24,0x17d0165513d23,0x176015f513c22,0x1770160513d22,0x16d0157503d21,0x162014d4f3c20,0x15801454e3d1f,0x14601354d3c1d,0x13f01304d3c1c,0x13501264c3c1b,0x12a011c4b3c1a,0x11f01124a3c19,0x118010c4a3c18,0x10c0102493c17,0x10600fc493c16,0xfa00f1483c15,0xe700e0473c13,0xd300cd463c11,0xb100ad443c0e,0xaa00a6443c0d,0x940091433c0b,0x7b0079423c09,0x740072423c08,0x570056413c06,0x1900183e3b07,0x5500523d3b0c,0x61005e3d3b0d,0x6d00693d3b0e,0x7800743d3b0f,0x83007e3d3b10,0x82007d3d3a10,0x8d00873d3b11,0x9700913d3b12,0xa000993d3a13,0xa900a23d3a14,0xb300aa3d3a15,0xbc00b33d3a16,0xc500bb3d3a17,0xce00c33d3a18,0xdd00d23e3a19]
  | 40 => #[0xe600d93e3a1a,0xee00e03e3a1b,0xf600e83e3a1c,0xff00ef3e3a1d,0x10c00fc3f3a1e,0x11401033f3a1f,0x11c01093f3a20,0x1290115403a21,0x131011c403a22,0x1390122403a23,0x145012c413a24,0x144012b413924,0x14d0133413a25,0x1540139413a26,0x157013b423926,0x15f0141423927,0x1660147423928,0x16a014b433928,0x1710151433929,0x179015643392a,0x17c015a44392a,0x184015f44392b,0x18f016845392c,0x196016e45392d,0x1a1017646392e,0x1ab017e47392f,0x1b30184473930,0x1b60186483930,0x1bd018b483931,0x1c0018e493931,0x1c70193493932,0x1c60191493832,0x1d001984a3833,0x1da01a04b3834,0x1e101a44b3835,0x1e401a74c3835,0x1ee01ad4d3836,0x1f101b04e3836,0x1f801b44e3837,0x1fb01b64f3837,0x20201ba4f3838,0x20401bd503838,0x20b01c0503839,0x20e01c3513839,0x21801c852383a,0x21601c652373a,0x22101ce53383b,0x22201cd54373b,0x22c01d255373c,0x22e01d456373c,0x23701d957373d,0x23a01db58373d,0x24501e15a373e,0x24801e35b373e,0x24601e05b363e,0x25801ea60363f,0x25901e761353f,0x25a01eb61363f,0x25b01e962353f,0x25401e662353e,0x25701e863353e,0x25001e663353d,0x24a01e363353c,0x24a01e164343c]
  | 41 => #[0x24c01e564353c,0x24401df64343b,0x23e01dd64343a,0x23701da643439,0x23101d8643438,0x22b01d5643437,0x22901d2643337,0x22101ce633336,0x21b01cb633335,0x21401c8633334,0x20c01c3623333,0x20601c0623332,0x1f701b8613330,0x1e701ad60322e,0x1d801a45f322c,0x1c9019a5e322a,0x1b001885c3127,0x167015056301e,0x3c2d04,0x3a2d07,0x352c0e,0x342c10,0x332c12,0x322c14,0x312c15,0x312b15,0x302b17,0x2f2b19,0x2e2b1a,0x3400272e2b1b,0x39002b2d2b1c,0x5000402d2a1d,0x6800562c2a1f,0x7d00692b2a21,0x8d00772b2a22,0x91007a2a2a23,0x9f00862a2a24,0xac00922a2a25,0xb00094292a26,0xae0092292926,0xba009d292927,0xc600a7292928,0xd200b1292929,0xdd00ba29292a,0xe100bd28292b,0xec00c528292c,0xe900c328282c,0xf600ce28292d,0xfe00d328282e,0x10800db28282f,0x11200e3282830,0x11c00ea282831,0x12600f2282832,0x12f00f9282833,0x13200fa292733,0x13b0100292734,0x1440107292735,0x14d010d292736,0x15201112a2736,0x15a01172a2737,0x16001192a2638,0x165011d2b2638,0x16d01222b2639,0x17601282b263a]
  | 42 => #[0x17a012b2c263a,0x18201302c263b,0x184012f2d253b,0x18601332d263b,0x18e01382d263c,0x18c01342d253c,0x19001372e253c,0x19b013f2f253d,0x19f014130253d,0x19c013d30243d,0x1a7014630253e,0x1ab014831253e,0x1a8014431243e,0x1ac014732243e,0x1af014933243e,0x1ba014f34243f,0x1be015235243f,0x1c5015438233f,0x1c9015639233f,0x1c901543a223f,0x1cd01563b223f,0x1d001583c223f,0x1c901553c223e,0x1cc01573d223e,0x1d001593e223e,0x1cd01543e213e,0x1c901543f213d,0x1cd015640213d,0x1c9015541213c,0x1cc015742213c,0x1c9015242203c,0x1c6015143203b,0x1c9015344203b,0x1c2015144203a,0x1c5015345203a,0x1bf0151452039,0x1c20153462039,0x1b9014b461f38,0x1bc014d471f38,0x1b5014b471f37,0x1b2014b481f36,0x1ac0149481f35,0x1af014b491f35,0x1a90149491f34,0x1a60143491e34,0x1a401434a1e33,0x19d01414a1e32,0x19b01414b1e31,0x195013f4b1e30,0x18f013d4b1e2f,0x18c01384b1d2f,0x18a01384c1d2e,0x18401364c1d2d,0x17e01344c1d2c,0x17801314c1d2b,0x172012f4c1d2a,0x16e012b4d1c29,0x16801294d1c28,0x16301264d1c27,0x15d01244d1c26,0x15701214d1c25,0x152011e4d1c24,0x14c011c4d1c23,0x14b01184d1b23]
  | 43 => #[0x14501164d1b22,0x13b010f4c1b21,0x136010d4c1b20,0x130010a4c1b1f,0x12b01064c1b1e,0x12501034c1b1d,0x12001004c1b1c,0x11f00fe4c1a1c,0x10f00f34b1a1a,0x10a00f04b1a19,0x10400ec4b1a18,0xf500e14a1a16,0xef00dd4a1a15,0xef00db4a1915,0xde00cf491913,0xd900cb491912,0xc900be481910,0xc400ba48190f,0xa1009b46180b,0x8f008b451809,0x7b0078441707,0x3e1600,0x3b1604,0x35140d,0x33140f,0x331410,0x2f1415,0x2a131b,0x29131c,0x2e0007120b3d,0x4d0012120b3e,0x260004120a3e,0x5a0017130a3f,0x60001815093f,0x62001717083f,0x4f001017083e,0x51000f19073e,0x6100161a073e,0x4f000f1a073d,0x3900071b063d,0x3800071c063c,0x4d000e1d063c,0x3800071d063b,0x4d000e1e063b,0x3400061f053b,0x800001f053a,0x35000620053a,0x360007210539,0x220439,0x220438,0x230438,0x230437,0xd0000240437,0x180001250436,0x200002260435,0x270334,0x280334,0x280333,0x290333,0x290332,0x2a0331,0x2a0231,0x900002b0331,0x2b0330]
  | 44 => #[0x2b0230,0x2c022f,0x2d022f,0x2d022e,0x2e022e,0x2e022d,0x2f022c,0x2f012c,0x30012b,0x30012a,0x31012a,0x310129,0x320129,0x320128,0x320028,0x330127,0x330126,0x340026,0x340025,0x350024,0x350023,0x360023,0x360022,0x360021,0x370021,0x370020,0x38001f,0x38001e,0x39001d,0x39001c,0x3a001c,0x3a001b,0x3a001a,0x3b0019,0x3b0018,0x3c0017,0x3c0016,0x3c0015,0x3d0014,0x3d0013,0x3d0012,0x3e0011,0x3e0010,0x3e000f,0x3f000c,0x3f000b,0x3f000a,0x14000d400103,0x400002,0xe000b400102,0x80007400101,0x400100,0x3e0206,0x3d030a,0x3d030b,0x3c030e,0x3c030f,0x3b0410,0x3b0411,0x3a0413,0x3a0414,0x390415,0x390416,0x380517]
  | 45 => #[0x380518,0x370519,0x37051a,0x36051b,0x36051c,0x23000936061c,0xc000135061d,0x2c000d35061e,0x34061e,0x1f000734061f,0x80000330620,0x2d000c330621,0x220007320622,0x120002310623,0x33000f310723,0x450019310724,0x410015300725,0x2400072f0725,0x3c00122f0726,0x37000f2e0727,0x5a00242e0828,0x4800192d0828,0x5800212d0829,0x4500172c0829,0x56001f2c082a,0x54001e2b082b,0x4100132a082b,0x53001c2a082c,0x51001a29082d,0x62002528092e,0x62002427092f,0x620023260930,0x70002b260931,0x620023250931,0x73002e240a32,0x640022230933,0x74002d230a33,0x75002d220a34,0x680025210a34,0x77002d210a35,0x6a0025200a35,0x78002d200a36,0x870038200b36,0x7b00311f0b36,0x8900391f0b37,0x7e00321e0b37,0x8000321d0b38,0x8200331c0b39,0x76002b1b0b39,0x8500331b0b3a,0x93003e1b0c3a,0x8800371a0c3a,0x8c0038190c3b,0x8f0039180c3c,0x92003e170d3c,0x96003f160d3d,0x8b0038150d3d,0x990040150d3e,0x92003e130e3e,0x97003f120e3f,0x9a0043110f3f,0x9c004710103f,0x211728,0x221727]
  | 46 => #[0x251823,0x261822,0x271821,0x2a181d,0x2b191c,0x2e1918,0x2f1a17,0x331a12,0x351b0f,0x381b0b,0x391b0a,0x3a1b08,0x60005e421d06,0x770075431e08,0xa600a0451e0d,0xbf00b6461f10,0xc500bb461f11,0xd700cb471f13,0xdd00cf471f14,0xee00de481f16,0xf500e3482017,0xfb00e8482018,0x10100ec482019,0x10700f148201a,0x10d00f548201b,0x11200fa49201b,0x11700fe49201c,0x11d010249201d,0x123010649201e,0x125010849211e,0x12b010c49211f,0x1310110492120,0x1370114492121,0x13d0118492122,0x143011c492123,0x1490120492124,0x145011c482124,0x14b0120482125,0x14d0123482225,0x1530127482226,0x159012b482227,0x160012e482228,0x1660132482229,0x16c013648222a,0x16f013647222b,0x171013947232b,0x177013d47232c,0x17e014047232d,0x17a013e46232d,0x181014146232e,0x187014546232f,0x18a0145452330,0x1910149452331,0x193014c452431,0x196014d442432,0x19d0150442433,0x19a014e432433,0x1a10151432434,0x1a40152422435,0x1a80153412436,0x1aa0157412536,0x1b1015a412537,0x1ab0154402437,0x1ae0158402537]
  | 47 => #[0x1b4015b402538,0x1b101593f2538,0x1b8015c3f2539,0x1b401593e2539,0x1bb015d3e253a,0x1ba015e3d263a,0x1b401573c253a,0x1be015f3c263b,0x1bb015c3b263b,0x1c201603b263c,0x1be015d3a263c,0x1bb015b39263c,0x1c2015e39263d,0x1bf015c38263d,0x1c1016038273d,0x1be015d37273d,0x1c2015e36273e,0x1be015c35273e,0x1bb015934273e,0x1c2015d34273f,0x1bf015a33273f,0x1b301542f283f,0x1b001512e283f,0x1af01522d293f,0x1ab014f2c293f,0x1a7014c2b293f,0x19f01472b293e,0x19b01442a293e,0x19e01482a2a3e,0x19a0145292a3e,0x1910140292a3d,0x18d013c282a3d,0x1890139272a3d,0x1810133272a3c,0x17f0133262b3c,0x176012e262b3b,0x174012a262a3b,0x172012a252b3b,0x1690124252b3a,0x160011d252b39,0x15b0119242b39,0x1520113242b38,0x1540116242c38,0x14b010f242c37,0x1410108242c36,0x13c0104232c36,0x13200fc232c35,0x12800f5232c34,0x11e00ed232c33,0x11400e5232c32,0x11600e8232d32,0x10c00df232d31,0x10100d6232d30,0x10700dc242d30,0xfc00d3242d2f,0xf100ca242d2e,0xe600c1242d2d,0xda00b7242d2c,0xdc00ba242e2c,0xd000af242e2b,0xd500b3252d2b,0xcb00ac252e2a,0xbe00a1252e29,0xb10095252e28]
  | 48 => #[0xac0091262e27,0x9e0085262e26,0x990081272e25,0x8a0073272e24,0x7b0067272f23,0x73005f282e22,0x760062282f22,0x5d004b292f20,0x440034292f1f,0x3d002e2a2f1e,0x2a2f1d,0x2b2f1c,0x2c2f1a,0x2d2f18,0x2e3017,0x2f3015,0x303014,0x313012,0x323010,0x34310d,0xa600a4473309,0x139012a513419,0x15c014954341d,0x16d015655351f,0x175015d563420,0x176015e563520,0x186016b573522,0x19e017e593525,0x1ae01895a3527,0x1bd01945b3529,0x1c7019d5c362a,0x1cc019f5c352b,0x1d601a75d362c,0x1dd01ab5d362d,0x1ec01b55e362f,0x1f201b85e3630,0x1fb01be5f3631,0x20101c25f3632,0x20801c55f3633,0x21101cb603634,0x21201cd603734,0x21801d0603735,0x21f01d4603736,0x22501d7603737,0x22c01da603738,0x23201dd603739,0x23901e060373a,0x24101e660383b,0x23e01e45f383b,0x23d01e15f373b,0x24501e75f383c,0x24c01ea5f383d,0x24901e85e383d,0x24701e75d383d,0x24e01e95d383e,0x24c01e85c383e,0x25201eb5c383f,0x25001e95b383f,0x24601e456393f,0x24401e255393f,0x23801dc53393e,0x23701dd523a3e,0x23501da52393e,0x22d01d7513a3d]
  | 49 => #[0x22b01d5503a3d,0x22101cf4f3a3c,0x21f01cd4e3a3c,0x21c01cb4d3a3c,0x21501c74d3a3b,0x21201c54c3a3b,0x20b01c14c3a3a,0x20801bf4b3a3a,0x20601bd4a3a3a,0x1fe01b84a3a39,0x1f401b2493a38,0x1f101af483a38,0x1e701a8473a37,0x1e001a3473a36,0x1e101a6473b36,0x1de01a3463b36,0x1d6019c463a35,0x1d7019e463b35,0x1d4019b453b35,0x1cc0196453b34,0x1c90194443b34,0x1c2018e443b33,0x1bf018c433b33,0x1b70186433b32,0x1ad017e423b31,0x1a50179423b30,0x1a20176413b30,0x19a0170413b2f,0x192016a413b2e,0x18f0167403b2e,0x1870161403b2d,0x183015d3f3b2d,0x17b01573f3b2c,0x17401513f3b2b,0x170014d3e3b2b,0x16801473e3b2a,0x16001413e3b29,0x15401383d3c28,0x14c01313d3c27,0x14b01303d3b27,0x144012a3d3c26,0x137011f3c3c25,0x12f01183c3c24,0x12701113c3c23,0x11901053b3c22,0x11100fd3b3c21,0x10800f63b3c20,0xff00ee3b3c1f,0xf700e73b3c1e,0xee00df3b3c1d,0xde00d03a3c1c,0xd500c83a3c1b,0xcc00c03a3c1a,0xc200b73a3c19,0xb800ae3a3c18,0xae00a53a3c17,0xa4009b3a3c16,0x9900913a3c15,0x8e00873a3c14,0x83007c3a3c13,0x7700703a3c12,0x5d00593b3c0f,0x4e004a3b3c0e,0x3d003a3b3d0d]
  | 50 => #[0x2600233b3d0c,0x3b3c0b,0x3c3d08,0x3d3d04,0x3e3d01,0xb900b6463e0d,0xcd00c8473e0f,0xe000da483e11,0xec00e6493e12,0xff00f74a3e14,0x11101074b3e16,0x11c01114c3e17,0x138012b4e3e1a,0x14901394f3e1c,0x1530143503e1d,0x16e015a523e20,0x182016b543e22,0x27d02126c3d3f,0x20801cf5f3c32,0x1fd01c65d3c31,0x1f601c25d3c30,0x1ea01b95b3c2f,0x1e401b55b3c2e,0x1e101b25a3c2e,0x1da01ae5a3c2d,0x1d101a7593c2c,0x1c701a0583c2b,0x1be0198573c2a,0x1b40191563c29,0x1ab0189553c28,0x1a10181543c27,0x19a017d543c26,0x1970179533c26,0x1900174533c25,0x187016c523c24,0x17c0164513c23,0x16c0156503c21,0x15701444e3c1f,0x11e01114a3b19,0x10500fb493b16,0xf900f0483b15,0xe700df473b13,0xd300cd463b11,0xb100ac443b0e,0xaa00a6443b0d,0x930090433b0b,0x7b0079423b09,0x730072423b08,0x570056413b06,0x1800173e3a07,0x5400513d3a0c,0x61005d3d3a0d,0x6c00683d3a0e,0x7800733d3a0f,0x82007c3d3910,0x8c00873d3a11,0x9600903d3a12,0x9f00983d3913,0xa900a13d3914,0xb200a93d3915,0xbb00b23d3916,0xc400ba3d3917,0xcd00c23d3918,0xdd00d13e3919]
  | 51 => #[0xe500d83e391a,0xed00df3e391b,0xf600e73e391c,0xfe00ee3e391d,0x10c00fb3f391e,0x11401013f391f,0x11c01083f3920,0x1290114403921,0x130011a403922,0x12f0119403822,0x1370120403823,0x143012a413824,0x14b0130413825,0x1520136413826,0x156013a423826,0x15e0140423827,0x1650146423828,0x1690149433828,0x170014f433829,0x178015543382a,0x17b015844382a,0x183015e44382b,0x18e016745382c,0x195016c45382d,0x19f017446382e,0x19e017346372e,0x1aa017c47382f,0x1b10182473830,0x1b30182483730,0x1ba0187483731,0x1bd018a493731,0x1c5018f493732,0x1cf01964a3733,0x1d9019d4b3734,0x1e001a24b3735,0x1e301a44c3735,0x1ed01ab4d3736,0x1ef01ad4e3736,0x1f601b14e3737,0x1f901b44f3737,0x20001b84f3738,0x1ff01b54f3638,0x20101b7503638,0x20801bb503639,0x20b01bd513639,0x21501c352363a,0x21e01c853363b,0x22101ca54363b,0x22a01cf55363c,0x22c01d156363c,0x23301d456363d,0x23601d657363d,0x23401d357353d,0x23801d858363d,0x23601d558353d,0x24201db5a353e,0x24401dc5b353e,0x24f01e25d353f,0x25201e35e353f,0x25701e361343f,0x25901e562343f,0x25301e362343e,0x25101df62333e,0x25301e063333e]
  | 52 => #[0x24d01de63333d,0x24601dc63333c,0x24901dd64333c,0x24201db64333b,0x23b01d564323a,0x23401d3643239,0x22e01d1643238,0x22801cf643237,0x21f01ca633236,0x21801c5633135,0x21201c2633134,0x20901be623133,0x20301bb623132,0x1f401b3613130,0x1e501ab60312e,0x1d6019f5f302c,0x1c701965e302a,0x1ae01855c2f27,0x165014e562e1e,0x3c2b04,0x3a2b07,0x352a0e,0x342a10,0x332a12,0x322914,0x312915,0x302917,0x2f2919,0x2e291a,0x2e281a,0x2b001e2e291b,0x3000222d291c,0x2b001d2d281c,0x4900392d281d,0x6300502c281f,0x7800632b2821,0x8800712b2822,0x8c00742a2823,0x9a00812a2824,0x97007e2a2724,0xa5008a2a2725,0xa9008c292726,0xb50097292727,0xc100a1292728,0xcd00ab292729,0xd800b429272a,0xd600b129262a,0xda00b428262b,0xe500bd28262c,0xef00c528262d,0xf900cd28262e,0x10400d528262f,0x10d00dd282630,0x10b00d9282530,0x11700e4282631,0x11500e1282531,0x11e00e8282532,0x12700ef282533,0x12d00f3292533,0x13600fa292534,0x13f0100292535,0x13c00fc292435,0x1480106292536,0x1450102292436]
  | 53 => #[0x14a01062a2436,0x152010c2a2437,0x15b01122a2438,0x16001152b2438,0x168011b2b2439,0x17001202b243a,0x172011f2c233a,0x17a01242c233b,0x17e01272d233b,0x186012b2d233c,0x18a012f2e233c,0x19601362f233d,0x19301312f223d,0x197013430223d,0x1a2013a31223e,0x1a6013d32223e,0x1a7013b33213e,0x1b5014335213f,0x1b9014536213f,0x1bc014837213f,0x1c0014739203f,0x1c301493a203f,0x1c7014b3b203f,0x1c401453b1f3f,0x1c701473c1f3f,0x1c401473d1f3e,0x1c701493e1f3e,0x1c401493f1f3d,0x1c40145401e3d,0x1c10144411e3c,0x1c40146421e3c,0x1c00146431e3b,0x1c00141441d3b,0x1ba0140441d3a,0x1bd0141451d3a,0x1b7013f451d39,0x1ba0141461d39,0x1b3013f461d38,0x1b60141471d38,0x1b0013f471d37,0x1ae0139471c37,0x1ab0139481c36,0x1a50138481c35,0x1a80139491c35,0x1a20138491c34,0x19f01384a1c33,0x19c01324a1b33,0x19601304a1b32,0x19401314b1b31,0x18e012f4b1b30,0x188012d4b1b2f,0x186012e4c1b2e,0x17e01264c1a2d,0x17801254c1a2c,0x17201234c1a2b,0x16c01214c1a2a,0x168011c4d1929,0x16a01224d1a29,0x16501204d1a28,0x163011b4d1928,0x15d01194d1927,0x15801174d1926,0x15201154d1925,0x14d01134d1924]
  | 54 => #[0x14701114d1923,0x146010c4d1823,0x140010a4d1822,0x13701054c1821,0x13101024c1820,0x12c01004c181f,0x12700fd4c181e,0x12100fb4c181d,0x11c00f84c181c,0x11b00f54c171c,0x10c00eb4b171a,0x10600e94b1719,0x10100e64b1718,0xf200db4a1716,0xed00d84a1715,0xdc00ca491613,0xd700c7491612,0xc700ba481610,0xc200b648160f,0x9f009946150b,0x8d0089451509,0x7a0077441407,0x3e1300,0x3b1304,0x35110d,0x33110f,0x331110,0x2f1115,0x2a101b,0x29101c,0x12083d,0x12083e,0x12073e,0x13073f,0x15063f,0x16053f,0x17043f,0x19043e,0x1a043e,0x1a043d,0x1b033d,0x1c033c,0x1d033c,0x1d023c,0x1d033b,0x1e033b,0x1e023b,0x1f023b,0x1f023a,0x20023a,0x210239,0x220139,0x220138,0x230138,0x230137,0x240137,0x250136,0x250036,0x260135,0x260035,0x270034,0x280034,0x280033,0x290033]
  | 55 => #[0x290032,0x2a0031,0x2b0031,0x2b0030,0x2c002f,0x2d002f,0x2d002e,0x2e002e,0x2e002d,0x2f002c,0x30002b,0x30002a,0x31002a,0x310029,0x320029,0x330027,0x330026,0x3b0119,0x3b0118,0x1200013c0117,0x3c0116,0x3c0115,0x1b00033d0114,0x400003d0113,0x3d0112,0x2400093d0212,0x3900143e0211,0x3100113e0210,0x27000e3e020f,0x36001f3f030c,0x2e001b3f030b,0x1d000d3f020a,0x2500163f030a,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3e0506,0x3e0507,0x3d060a,0x3d060b,0x3c060e,0x3c060f,0x3b0710,0x3b0711,0x3a0713,0x1b000a3a0714,0x110004390815,0x2c0016390816,0x1c0009380817,0x320018380818,0x26000f370819,0x39001c37081a,0x30001436081b,0x41001f36081c,0x4b002936091c,0x45002335091d,0x53002d35091e,0x3f001e34091e,0x4f002834091f,0x4a0024330920,0x58002d330921,0x5f0032320a22,0x520026310923]
  | 56 => #[0x5c002f310a23,0x690037310a24,0x670035300a25,0x58002a2f0a25,0x6600332f0a26,0x6500302e0a27,0x7b00412e0b28,0x6e00382d0b28,0x7a00402d0b29,0x6e00372c0b29,0x7a003e2c0b2a,0x7a003d2b0b2b,0x6d00342a0b2b,0x7a003c2a0b2c,0x7b003b290b2d,0x860044280c2e,0x870043270c2f,0x880043260c30,0x94004a260c31,0x8a0043250c31,0x93004c250d31,0x95004c240d32,0x97004c230d33,0x99004c220d34,0x8f0045210d34,0x9b004d210d35,0x920046200d35,0x9e004d200d36,0xa80056200e36,0x9e00501f0e36,0xaa00571f0e37,0xa100501e0e37,0xa400511d0e38,0xa700521c0e39,0xb1005b1c0f39,0xa800551b0f39,0xaa00531b0e3a,0xb4005c1b0f3a,0xab00561a0f3a,0xaf0057190f3b,0xb20058180f3c,0xb4005b17103c,0xb7005d16103d,0xaf005715103d,0xbb005e15103e,0xb4005b13113e,0xb9005d12113f,0xba006011123f,0xbb006310133f,0x211a28,0x221a27,0x251b23,0x261b22,0x271b21,0x2a1b1d,0x2b1c1c,0x2e1c18,0x2f1c17,0x331d12,0x351d0f,0x381e0b,0x391e0a,0x60005f422006,0x780076432008]
  | 57 => #[0xa800a245210d,0xc100b8462110,0xc600bd462111,0xd900ce472213,0xdf00d2472214,0xf100e1482216,0xf700e6482217,0xfd00eb482218,0x10300ef482219,0x10400f1482319,0x10a00f548231a,0x11000fa48231b,0x11500fe49231b,0x11b010349231c,0x121010749231d,0x127010c49231e,0x12d011049231f,0x1330114492320,0x13a011a492421,0x141011f492422,0x1470123492423,0x14d0127492424,0x1490123482424,0x1500128482425,0x156012c482426,0x15c0130482427,0x1640136482528,0x16b013a482529,0x1690138482429,0x171013e48252a,0x174013f47252b,0x17b014347252c,0x181014747252d,0x17e014446252d,0x186014b46262e,0x18d014f46262f,0x18b014b46252f,0x190014f452630,0x1970153452631,0x19a0154442632,0x1a10158442633,0x19e0155432633,0x1a50159432634,0x1a6015c432734,0x1aa015d422735,0x1ae015f412736,0x1b50162412737,0x1b20160402737,0x1b90163402738,0x1b501603f2738,0x1b701643f2838,0x1bf01683f2839,0x1bb01653e2839,0x1c201693e283a,0x1bf01663d283a,0x1bb01643c283a,0x1c301673c283b,0x1bf01653b283b,0x1c601683b283c,0x1c5016a3a293c,0x1c0016339283c,0x1c2016739293c,0x1c9016b39293d,0x1c6016838293d]
  | 58 => #[0x1c3016537293d,0x1c7016736293e,0x1c3016435293e,0x1c60168352a3e,0x1c20165342a3e,0x1bf0161312a3f,0x1bc015f302a3f,0x1b8015c2f2a3f,0x1b4015a2d2b3f,0x1b001572c2b3f,0x1ac01542b2b3f,0x1a4014f2b2b3e,0x1a601532b2c3e,0x1a3014f2a2c3e,0x19f014c292c3e,0x1960147292c3d,0x1920144282c3d,0x18e0140272c3d,0x186013a272c3c,0x188013e272d3c,0x184013a262d3c,0x17b0134262d3b,0x1770131252d3b,0x16e012a252d3a,0x1640124252d39,0x1600120242d39,0x1620123242e39,0x159011c242e38,0x1570119242d38,0x14f0115242e37,0x146010e242e36,0x141010a232e36,0x1370102232e35,0x12d00fb232e34,0x12300f3232e33,0x12500f5232f33,0x11800ea232e32,0x11b00ed232f32,0x11000e5232f31,0x10500dc232f30,0x10b00e2242f30,0x10000d9242f2f,0xf500d0242f2e,0xea00c6242f2d,0xde00bc242f2c,0xe100bf24302c,0xd400b424302b,0xd900b9252f2b,0xd000b125302a,0xc300a6253029,0xb6009a253028,0xb10097263027,0xa3008a263026,0x9e0086273025,0x8f0078273024,0x81006c273123,0x790065283022,0x7b0068283122,0x630051293120,0x4b003b29311f,0x4400362a311e,0x1c00102a311d,0x2b311c,0x2c311a]
  | 59 => #[0x2d3118,0x2e3217,0x2f3215,0x303214,0x313212,0x323210,0x34330d,0xa700a4473409,0x13a012b513519,0x15e014b54361d,0x16d015855361f,0x1770160563620,0x186016c573622,0x1a00181593725,0x1af018c5a3727,0x1bf01975b3729,0x1c8019e5c372a,0x1ce01a25c372b,0x1d701a95d372c,0x1de01ad5d372d,0x1ed01b75e372f,0x1f401bd5e3830,0x1f601bd5f3730,0x1fd01c35f3831,0x20401c65f3832,0x20a01ca5f3833,0x21301d0603834,0x21a01d3603835,0x22001d6603836,0x22701da603837,0x22d01dd603838,0x23401e0603839,0x23501e3603939,0x23c01e660393a,0x24201e960393b,0x24001e75f393b,0x24701ea5f393c,0x24d01ed5f393d,0x24b01eb5e393d,0x24901ea5d393d,0x24f01ed5d393e,0x24d01eb5c393e,0x24f01ee5c3a3e,0x24801e7563a3f,0x24501e6553a3f,0x23901df533a3e,0x23901e0523b3e,0x22f01da513b3d,0x22c01d8503b3d,0x22301d24f3b3c,0x22001d04e3b3c,0x21e01ce4d3b3c,0x21601ca4d3b3b,0x21401c84c3b3b,0x20c01c44c3b3a,0x20a01c14b3b3a,0x20701bf4a3b3a,0x20001bb4a3b39,0x1f601b4493b38,0x1f301b2483b38,0x1e901aa473b37,0x1e301a8473c36,0x1e001a5463c36,0x1d801a0463c35]
  | 60 => #[0x1d5019e453c35,0x1ce0198453c34,0x1cb0196443c34,0x1c30190443c33,0x1c0018e433c33,0x1b90188433c32,0x1ae0180423c31,0x1a6017a423c30,0x1a30177413c30,0x19b0172413c2f,0x194016c413c2e,0x1900169403c2e,0x1880163403c2d,0x184015f3f3c2d,0x17d01593f3c2c,0x17501533f3c2b,0x171014f3e3c2b,0x16901493e3c2a,0x16101423e3c29,0x11200ff3b3d21,0x10000f03b3d1f,0xf800e83b3d1e,0xef00e03b3d1d,0xdf00d13a3d1c,0xd600c93a3d1b,0xcc00c13a3d1a,0xc300b83a3d19,0xb900af3a3d18,0xaf00a53a3d17,0xa5009c3a3d16,0x9a00923a3d15,0x8f00883a3d14,0x83007d3a3d13,0x7700713a3d12,0x5e00593b3d0f,0x4f004b3b3d0e,0x3b3d0b,0x3f3c00,0x403c00,0x10000f403c01,0x400040413c03,0x950093443c0a,0xab00a8453c0c,0xbf00bb463c0e,0xd300cd473c10,0xe600df483c12,0xf200eb493c13,0xf900f0493c14,0x10400fb4a3c15,0x116010b4b3c17,0x12101164c3c18,0x128011b4c3c19,0x12c011f4d3c19,0x13301254d3c1a,0x13d012e4e3c1b,0x14e013d4f3c1d,0x1580146503c1e,0x1690154513c20,0x173015d523c21,0x17d0165533c22,0x187016e543c23,0x1910176553c24,0x197017b553c25,0x1a10183563c26]
  | 61 => #[0x1aa018a573c27,0x1b40192583c28,0x1bd0199593c29,0x1cd01a55a3c2b,0x1d701ac5b3c2c,0x1e001b35c3c2d,0x1e901ba5d3c2e,0x1f201c15e3c2f,0x1fb01c75f3c30,0x20501cd603c31,0x20e01d3613c32,0x21401d7613c33,0x21701d9623c33,0x21d01dd623c34,0x22001df633c34,0x22601e3633c35,0x22901e5643c35,0x22f01e8643c36,0x23201ea653c36,0x23801ed653c37,0x23a01ef663c37,0x24101f2663c38,0x24301f4673c38,0x24a01f7673c39,0x24c01f9683c39,0x25301fc683c3a,0x25501fe693c3a,0x25b0200693c3b,0x25e02026a3c3b,0x26402056a3c3c,0x26602066b3c3c,0x26d02096b3c3d,0x26f020a6c3c3d,0x27402096c3b3e,0x275020d6c3c3e,0x276020b6d3b3e,0x278020e6d3c3e,0x27c020d6d3b3f,0x27f020e6e3b3f,0x26d02076c3b3d,0x26b02056b3b3d,0x26302026a3b3c,0x25a01fd693b3b,0x25101f9683b3a,0x25001f6683a3a,0x24701f2673a39,0x24501f0663a39,0x23e01ed663a38,0x23c01eb653a38,0x23501e8653a37,0x23301e6643a37,0x22d01e3643a36,0x22401de633a35,0x22101dc623a35,0x21b01d8623a34,0x21801d6613a34,0x21201d3613a33,0x20901cd603a32,0x20601cb5f3a32,0x20001c75f3a31,0x1fd01c55e3a31,0x1f701c15e3a30,0x1f401be5d3a30,0x1ed01ba5d3a2f]
  | 62 => #[0x1eb01b85c3a2f,0x1e401b45c3a2e,0x1db01ad5b3a2d,0x1d201a65a3a2c,0x1c8019f593a2b,0x1c7019e59392b,0x1c2019b593a2a,0x1bf0198583a2a,0x1b80192583929,0x1b5018f573929,0x1ae018b573928,0x1ab0188563928,0x1a50183563927,0x1a10180553927,0x19b017c553926,0x1910174543925,0x18b016f543924,0x188016c533924,0x1810167533923,0x17e0164523923,0x177015f523922,0x16d0156513921,0x163014e503920,0x15d014950391f,0x15901454f391f,0x15301404f391e,0x14f013c4e391e,0x14801374e391d,0x14201314e391c,0x13701284d391b,0x12c011e4c391a,0x12101144b3919,0x12101144b3819,0x11b010f4b3918,0x11001054a3917,0x10900fe4a3816,0xfd00f4493815,0xf100e9483814,0xeb00e3483813,0xdf00d7473812,0xd800d2473811,0xcb00c5463810,0xc500bf46380f,0xbe00b945380f,0xb700b345380e,0xb000ac45380d,0xa2009e44380c,0x9b009844380b,0x8b008943380a,0x840082433809,0x7e007c433808,0x6c006a423807,0x650064423806,0x640063423706,0x4f004e413805,0x470047413704,0x400040413703,0x270027403703,0x1c001c403702,0xf000f403701,0x403700,0x3f3700,0x3f3701,0x3f3702]
  | 63 => #[0x3e3703,0x3e3704,0x3e3705,0x3e3706,0x3d3707,0x3d3708,0x1d001b3d3709,0x3400313d370a,0x4400423d370b,0x4400413d360b,0x3d003a3c360c,0x4d004a3c360d,0x5b00573c360e,0x6800633c360f,0x74006e3c3610,0x7f00793c3611,0x8900833c3612,0x94008c3c3613,0x9e00963c3614,0xa7009e3c3615,0xb100a73c3616,0xba00b03c3617,0xc300b83c3618,0xcc00c03c3619,0xd500c83c361a,0xdc00cf3d361a,0xe400d53d351b,0xec00dc3d351c,0xf400e43d351d,0xfd00eb3d351e,0x10500f23d351f,0x10a00f73e351f,0x11200fe3e3520,0x11a01053e3521,0x122010b3e3522,0x12f01173f3523,0x137011d3f3524,0x13f01233f3525,0x14b012e403526,0x14a012c403426,0x1530134403527,0x15e013e413528,0x15d013c413428,0x1640142413429,0x16f014b42342a,0x177015042342b,0x182015943342c,0x189015e43342d,0x18d016244342d,0x194016744342e,0x197016a45342e,0x19e016f45342f,0x1a60174453430,0x1a90177463430,0x1a80174463330,0x1b0017b463431,0x1b90181473332,0x1c30188483333,0x1cd018f493334,0x1d40193493335,0x1d701964a3335,0x1de019a4a3336,0x1e1019c4b3336,0x1e4019e4c3336]
  | 64 => #[0x1eb01a24c3337,0x1f501a84d3338,0x1f301a64d3238,0x1fe01ae4e3339,0x1fd01ab4e3239,0x1ff01ad4f3239,0x20601b14f323a,0x20901b350323a,0x21201b851323b,0x21501ba52323b,0x21c01bd52323c,0x21e01bf53323c,0x22101c154323c,0x22701c354323d,0x22801c155313d,0x22b01c356313d,0x23101c656313e,0x23401c757313e,0x23601c958313e,0x23801ca59313e,0x23f01cc59313f,0x24101ce5a313f,0x23f01ca5a303f,0x24401cf5b313f,0x24201cb5b303f,0x24401cc5c303f,0x24601ce5d303f,0x24901cf5e303f,0x24b01d05f303f,0x24b01cd602f3f,0x24501cb602f3e,0x24701cd612f3e,0x24101cb612f3d,0x24301cc622f3d,0x23d01ca622f3c,0x23b01c6622e3c,0x23501c4622e3b,0x23801c6632e3b,0x23201c4632e3a,0x22c01c2632e39,0x22501c0632e38,0x22401bc632d38,0x21b01b9622d37,0x21e01ba632d37,0x21501b7622d36,0x20f01b5622d35,0x20901b3622d34,0x20101af612d33,0x1f901a9612c32,0x1f301a7612c31,0x1eb01a2602c30,0x1e501a0602c2f,0x1dc019b5f2c2e,0x1d701985f2c2d,0x1ce01935e2c2c,0x1c801905e2c2b,0x1c7018e5e2b2b,0x1be01885d2b2a,0x1b801855d2b29,0x1b501835c2b29,0x1b001805c2b28,0x1aa017c5c2b27,0x1a7017a5b2b27,0x1a101765b2b26]
  | 65 => #[0x19801705a2b25,0x193016d5a2b24,0x18f016a592b24,0x18a0166592b23,0x1890164592a23,0x180015e582a22,0x17a015a582a21,0x1770157572a21,0x1710153572a20,0x168014c562a1f,0x1620148562a1e,0x15f0145552a1e,0x1590141552a1d,0x155013d542a1d,0x1500139542a1c,0x149013454291b,0x1460131532a1b,0x141012d532a1a,0x1360124522919,0x1310120522918,0x12d011c512918,0x1230114502917,0x11d010f502916,0x11301074f2915,0x10900fd4e2914,0x10400f94e2913,0xf900f04d2912,0xee00e54c2811,0xe300db4b2810,0xde00d74b280f,0xd800d14a280f,0xd300cd4a280e,0xc700c249280d,0xc200bd49280c,0xbb00b648280c,0xb600b248280b,0xa900a647280a,0x9c0099462709,0x970095462808,0x8e008c452808,0x890087452707,0x7a0078442706,0x690068432705,0x640063432704,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0x402700,0x3f2700,0x3f2600,0x3e2601,0x3d2601,0x3d2602,0x3d2603,0x3c2603,0x3b2604,0x3b2605,0x3a2606,0x392607,0x392608,0x392508,0x382509,0x38250a]
  | 66 => #[0x37250a,0x37250b,0x36250c,0x35250d,0x34250e,0x34250f,0x332510,0x332410,0x332511,0x322512,0x322412,0x322413,0x312414,0x302415,0x302416,0x2f2417,0x2f2418,0x2e2419,0x2d241a,0x2d231a,0x2d231b,0x2c231c,0x2c231d,0x3800272c231e,0xd00032b231e,0x3d002b2b231f,0x5500412b2320,0x5a00442a2321,0x6900522a2222,0x6d0054292223,0x7e0063292224,0x8d0070292225,0x910073282226,0x9f007f282227,0xac008a282228,0xa90086282128,0xb50090282129,0xac0088272129,0xb9009327212a,0xc5009c27212b,0xd000a527212c,0xdb00ae27212d,0xe500b627212e,0xe200b227202e,0xed00ba27202f,0xe600b426202f,0xf100bc262030,0xf700c2272030,0x10100c9272031,0xfb00c4262031,0x10a00d0272032,0x11400d7272033,0x11100d3271f33,0x11a00d9271f34,0x12300df271f35,0x12c00e5271f36,0x13200ea281f36,0x13a00ef281f37,0x14000f0281e38,0x14d00f9291e39,0x15500fe291e3a,0x15a01012a1e3a,0x16201062a1e3b,0x15f01002a1d3b]
  | 67 => #[0x16301042b1d3b,0x16b01082b1d3c,0x16f010b2c1d3c,0x177010f2c1d3d,0x17b01122d1d3d,0x17c010f2e1c3d,0x18301122e1c3e,0x18701152f1c3e,0x18b0118301c3e,0x192011b301c3f,0x196011d311c3f,0x1920117311b3f,0x1960119321b3f,0x19a011c331b3f,0x19e011e341b3f,0x1a10120351b3f,0x1a1011b361a3f,0x1a5011d371a3f,0x1a8011f381a3f,0x1ac0121391a3f,0x1a5011f391a3e,0x1a901213a1a3e,0x1a5011a3a193e,0x1a9011c3b193e,0x1ac011e3c193e,0x1a6011c3c193d,0x1a9011e3d193d,0x1ad01203e193d,0x1a7011e3e193c,0x1a701183f183c,0x1aa011a40183c,0x1a4011940183b,0x1a7011a41183b,0x1a4011a42183a,0x1a4011443173a,0x19e0113431739,0x1a10114441739,0x19b0113441738,0x1980113451737,0x195010b451637,0x1930112451736,0x193010b461636,0x18d010b461635,0x18a010b471634,0x185010a471633,0x188010b481633,0x1850103481533,0x17f0103481532,0x17d0103491531,0x1780102491530,0x172010249152f,0x17501034a152f,0x17001024a152e,0x16800f94a142d,0x16200f84a142c,0x16100f94b142b,0x15b00f84b142a,0x15600f84b1429,0x15100f74b1428,0x14900ee4b1327,0x14400ed4b1326,0x13e00ed4b1325,0x13900ec4b1324,0x13400eb4b1323]
  | 68 => #[0x13200e34b1223,0x12f00ea4b1322,0x12800e24b1221,0x12300e14b1220,0x11e00e04b121f,0x11800de4b121e,0x11400dd4b121d,0x10f00dc4b121c,0x10d00d64b111c,0x10800d54b111b,0xfe00d04a111a,0xf900cf4a1119,0xf400cd4a1118,0xf000cb4a1117,0xe500c5491116,0xe000c3491115,0xda00bd491014,0xd000b6481013,0xcb00b4481012,0xc600b2481011,0xbb00a9471010,0xb600a747100f,0xb500a4470f0f,0xb200a447100e,0xaa009d46100e,0xa50098460f0d,0xa00095460f0c,0x93008a450f0b,0x8f0087450f0a,0x81007b440f09,0x7d0078440f08,0x780074440f07,0x6d0069430e07,0x680065430e06,0x640062430e05,0x520051420e04,0x4f004f420e03,0x3c003b410e03,0x380038410e02,0x380038410e01,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d00,0x3e0d01,0x3d0d02,0x3d0d03,0x3c0d04,0x3b0c05,0x3b0d06,0x3a0d07,0x3a0c07,0x390c08,0x380c09,0x380c0a,0x370c0a,0x370c0b,0x360c0c,0x360c0d,0x360b0d,0x350b0e,0x340b0f,0x340b10,0x330b11]
  | 69 => #[0x320b11,0x320b12,0x310b12,0x310b13,0x300b14,0x300b15,0x2f0a15,0x2f0a16,0x2e0a17,0x2d0a17,0x2d0a18,0x2c0a19,0x2c0a1a,0x2b091a,0x2b0a1b,0x2a0a1c,0x2a091c,0x29091c,0x29091d,0x28091e,0x28091f,0x27091f,0x270920,0x260920,0x260921,0x250821,0x250822,0x250823,0x240823,0x240824,0x230824,0x230825,0x220825,0x220726,0x220826,0x210827,0x210728,0x200728,0x200729,0x1f072a,0x1f072b,0x1e072b,0x1e072c,0x1d062c,0x1d062d,0x1c062e,0x1c062f,0x1b062f,0x1b0630,0x1a0630,0x1a0631,0x190631,0x190531,0x190532,0x190533,0x180533,0x180534,0x170534,0x170435,0x160436,0x160437,0x150437,0x150438,0x140438]
  | 70 => #[0x140439,0x140339,0x130339,0x13033a,0x13033b,0x12033b,0x12023b,0x12023c,0x11023c,0x11023d,0x11013d,0x11013e,0x11003e,0x12013f,0x11013f,0x12003f,0x13003f,0x14003f,0x15003f,0x16003f,0x16003e,0x17003e,0x18003e,0x18003d,0x19003d,0x1a003d,0x1a003c,0x1b003c,0x1c003b,0x1d003b,0x1d003a,0x1e003a,0x1f0039,0x200039,0x200038,0x210038,0x210037,0x220037,0x240036,0x240035,0x310128,0x320225,0x330225,0x330224,0x340224,0x340223,0x350222,0x350221,0x1e0004360320,0x36021f,0x2f000937031f,0x1c000337031e,0x37031d,0x1b000438031c,0x2f000b39031b,0x1d000539031a,0x36001239041a,0x42001a3a0419,0x3600143a0418,0x28000c3a0417,0x42001c3b0417,0x3800173b0416,0x2a000f3b0415,0x3a001b3c0414]
  | 71 => #[0x2f00143c0413,0x2d00163c0512,0x3c00233d0511,0x32001c3d0510,0x2400133d050f,0x3800243e050e,0x2e001d3e050d,0x3300243e060d,0x2900203f0609,0x1d00163f0608,0xa00053f0607,0x3f0606,0x3f0605,0x3f0704,0x3f0703,0x3f0702,0x3f0701,0x3f0700,0x3f0800,0x3f0801,0x3f0802,0x3f0803,0x3f0804,0x3f0805,0x3f0806,0x14000f3f0807,0x3e0907,0x3e0908,0x3e0909,0x14000e3e090a,0x26001e3e090b,0x3300293e090c,0x3d090c,0x1e00143d090d,0x3300273d0a0e,0x3b002c3d090f,0x2000153c0a0f,0x3200233c0a10,0x3f002e3c0a11,0x4b00373c0a12,0x3400233b0a12,0x41002e3b0a13,0x4d00373b0a14,0x4a00343a0b15,0x56003d3a0b16,0x500036390b17,0x5b003f390b18,0x660047390b19,0x560039380b19,0x620042380b1a,0x5e003d370b1b,0x690045370b1c,0x6e004b370c1c,0x6b0047360c1d,0x76004f360c1e,0x74004b350c1f,0x7e0052350c20,0x7c004f340c21,0x8c005d340d22,0x810054330d22,0x850054330c23,0x800051320d23,0x8a0058320d24,0x94005f320d25]
  | 72 => #[0x8a0057310d25,0x8a0055300d26,0x94005c300d27,0x8a00532f0d27,0x9a00612f0e28,0x9b00602e0e29,0x9c005f2d0e2a,0xa600662d0e2b,0x9d005f2c0e2b,0xa700652c0e2c,0x9e005e2b0e2c,0xa800642b0e2d,0x9f005d2a0e2d,0xb0006b2a0f2e,0xb2006b290f2f,0xa90064280f2f,0xb3006b280f30,0xb5006b270f31,0xbe0072261032,0xba006b250f33,0xc10073251033,0xb9006c241033,0xc30073241034,0xbb006d231034,0xc50073231035,0xbe006d221035,0xc80073221036,0xc80076211136,0xd2007c211137,0xcb0076201137,0xce00771f1138,0xc600711e1138,0xd100781e1139,0xc900721d1139,0xd400791d113a,0xd4007b1c123a,0xd8007c1b123b,0xd000771a123b,0xdb007d1a123c,0xdb008019133c,0xcd007318123c,0xd4007b18133c,0xdf008118133d,0xd8007c17133d,0xdc007e16133e,0xe4008616143e,0xdd008015143e,0xd6007b14143e,0xe1008214143f,0xda007d13143f,0xe1008513153f,0xda007f12153f,0xd3007a11153f,0xda008111163f,0xc6007310163e,0xd5008111173e,0xce007b10173e,0xc0007210173d,0xc8007811173d,0xcf007f11183d,0xc2007611183c,0xca007d12183c,0xbd007312183b,0xc5007a13183b]
  | 73 => #[0xb7007013183a,0xbe007713193a,0xb80074141939,0xaa006a141938,0xb30071151938,0xa50066151937,0x9f0063161936,0xa6006a161a36,0x96005e161a35,0xa00066171a35,0x90005a171a34,0x9a0063181a34,0x8a0056181a33,0x840053191a32,0x79004b191b31,0x8500551a1b31,0x7200471a1b30,0x7f00521b1b30,0x6c00421b1b2f,0x66003e1c1b2e,0x4d002a1c1b2d,0x5f00391d1b2d,0x4500241d1b2c,0x4e002c1d1c2c,0x60003b1e1c2c,0x4600261e1c2b,0x3d00201f1c2a,0x1f1c29,0x340019201c29,0x201c28,0x211c27,0x221c26,0x221d26,0x231d25,0x241d24,0x241d23,0x251d22,0x261d21,0x271d20,0x271d1f,0x281e1f,0x281e1e,0x291e1e,0x291e1d,0x2a1e1c,0x2b1e1b,0x2b1e1a,0x2c1e1a,0x2c1e19,0x2d1e19,0x2d1e18,0x2e1f17,0x2f1f16,0x301f15,0x301f14,0x311f14,0x321f13,0x321f12,0x331f11,0x341f10,0x342010,0x34200f,0x35200e,0x36200d]
  | 74 => #[0x36200c,0x37200c,0x37200b,0x38200a,0x392009,0x392008,0x3a2108,0x3a2107,0x3b2106,0x3b2105,0x3c2105,0x3c2104,0x3d2103,0x3d2102,0x3e2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x390039412202,0x3e003e412203,0x550055422204,0x5b005a422205,0x6d006c432206,0x730071432307,0x830081442308,0x890086442309,0x8f008b44230a,0x97009445230a,0x9d009945230b,0xa3009e45230c,0xb000aa46230d,0xb600af46230e,0xbc00b446230f,0xbc00b546240f,0xc900c1472410,0xcf00c6472411,0xd500ca472412,0xdb00d0482412,0xe000d5482413,0xe600da482414,0xec00df482415,0xf800e9492416,0xfd00ed492417,0x10400f3492518,0x10900f7492419,0x10a00f8492519,0x11000fd49251a,0x11b01064a251b,0x121010a4a251c,0x127010f4a251d,0x12d01134a251e,0x13301184a251f,0x13a011c4a2520,0x14101224a2621,0x14701264a2622,0x14d012b4a2623,0x154012f4a2624,0x15a01334a2625,0x16001374a2626,0x167013b4a2627,0x168013e4a2727,0x16e01424a2728,0x17501464a2729]
  | 75 => #[0x1710143492729,0x178014749272a,0x17e014b49272b,0x185014f49272c,0x18b015249272d,0x188015048272d,0x190015648282e,0x197015a48282f,0x195015748272f,0x193015747282f,0x19a015b472830,0x1a1015f472831,0x1a80163472832,0x1a40160462832,0x1ab0164462833,0x1af0165452834,0x1b10168452934,0x1b7016c452935,0x1b40169442935,0x1bb016d442936,0x1b8016b432936,0x1bf016e432937,0x1bc016c422937,0x1c3016f422938,0x1c0016d412938,0x1c90174412a39,0x1c4016e402939,0x1cd0176402a3a,0x1ca01733f2a3a,0x1d101773f2a3b,0x1ce01743e2a3b,0x1ca01713d2a3b,0x1d201753d2a3c,0x1ce01733c2a3c,0x1d101763c2b3c,0x1d501783b2b3d,0x1d101753a2b3d,0x1d901793a2b3e,0x1d50176392b3e,0x1d20174382b3e,0x1cf0171372b3e,0x1d60175372b3f,0x1d30172362b3f,0x1d50176362c3f,0x1d20174352c3f,0x1cf0171342c3f,0x1cb016e332c3f,0x1c8016c322c3f,0x1c40169312c3f,0x1c10166302c3f,0x1c3016a302d3f,0x1c001672f2d3f,0x1bc01642e2d3f,0x1b0015c2d2d3e,0x1ad01592c2d3e,0x1a001512b2d3d,0x1a301542b2e3d,0x19f01512a2e3d,0x1920148292e3c,0x186013f282e3b,0x1780135272e3a,0x17b0138272f3a,0x1720132272f39,0x16d012e262f39]
  | 76 => #[0x1640127262f38,0x15b0121262f37,0x14d0116252f36,0x143010e252f35,0x1450111253035,0x13c010a253034,0x1320102253033,0x12800fa253032,0x11d00f2253031,0x11300ea253030,0x10900e125302f,0xfe00d825302e,0x10000db25312e,0xf500d125312d,0xf300cf25302d,0xe900c825312c,0xf000ce26312c,0xe500c426312b,0xd900ba26312a,0xcd00b0263129,0xc000a5263128,0xc800ac273128,0xbb00a1273127,0xae0095273126,0xa90092283125,0x9b0085283124,0x9d0087283224,0x8e0079283223,0x980084293223,0x890076293222,0x780066293221,0x7300622a3220,0x6000502a321f,0x5a004b2b321e,0x4100332b321d,0x3a002d2c321c,0x200012c321b,0x2d321a,0x600032d331a,0x100012d3319,0x2e3318,0x2f3317,0x2f3316,0x303315,0x313314,0x313313,0x323312,0x323311,0x333310,0x33330f,0x34330f,0x34330e,0x35340d,0x36340c,0x37340b,0x37340a,0x383409,0x383408,0x393407,0x3a3407,0x3a3406,0x3a3405,0x3b3405,0x3c3404]
  | 77 => #[0x3c3403,0x3d3402,0x3e3401,0x3e3400,0x3f3500,0x403500,0x380038413501,0x3a003a413502,0x520051423503,0x650065433504,0x6b006a433505,0x760075443505,0x7b007a443506,0x860085453506,0x8b0089453507,0x990097463508,0x9f009d463509,0xdd00d84a360f,0xe300dd4b360f,0xee00e84c3610,0xf400ed4c3611,0xff00f74d3612,0x10500fc4d3613,0x10a01014e3613,0x10f01064e3614,0x11a01104f3615,0x1240119503616,0x168015455371e,0x172015c56371f,0x17b0164573720,0x1810169573721,0x18b0170583722,0x1910175583723,0x1940178593723,0x19a017c593724,0x1db01ad5e382c,0x1e101b15e382d,0x1e801b55e382e,0x1ea01b85f382e,0x1f101bb5f382f,0x1fa01c1603830,0x22a01de613937,0x23101e1613938,0x51004e3c3c0d,0x42003f3c3c0c,0xa00083c3c0a,0x3d3c08,0x3d3c07,0x3d3c06,0x3d3c05,0x3e3c04,0x3e3c03,0x3e3c02,0x3f3c01,0x3a003a413c02,0x5e005e423c05,0x780076433c07,0xa400a1453c0b,0xb900b5463c0d,0xcc00c8473c0f,0xd900d4483c10,0xe000d9483c11,0xec00e5493c12,0xfe00f64a3c14]
  | 78 => #[0x11001064b3c16,0x11b01104c3c17,0x13701294e3c1a,0x14801384f3c1c,0x1520141503c1d,0x15c014a513c1e,0x163014f513c1f,0x16d0158523c20,0x1770160533c21,0x1810169543c22,0x1940179563c24,0x19a017e563c25,0x1a40186573c26,0x1ae018d583c27,0x1c0019c5a3c29,0x1c701a15a3c2a,0x1d001a85b3c2b,0x1d901af5c3c2c,0x1e301b65d3c2d,0x1ec01bc5e3c2e,0x1f501c35f3c2f,0x1fe01c9603c30,0x20701d0613c31,0x21001d6623c32,0x22201e1643c34,0x22b01e7653c35,0x23401ec663c36,0x27a020b6c3b3f,0x27202086b3b3e,0x26902046a3b3d,0x2600200693b3c,0x25801fc683b3b,0x24f01f7673b3a,0x24e01f5673a3a,0x24201ee653a39,0x23a01ea643a38,0x23101e5633a37,0x22a01e1633a36,0x22801df623a36,0x21f01da613a35,0x21601d4603a34,0x20f01d1603a33,0x20d01cf5f3a33,0x20401c95e3a32,0x1fa01c25d3a31,0x1f101bc5c3a30,0x1e801b65b3a2f,0x1e101b15b3a2e,0x1df01af5a3a2e,0x1d801ab5a3a2d,0x1cf01a4593a2c,0x1c5019d583a2b,0x1c4019b58392b,0x1bc0195573a2a,0x1b1018d563929,0x1a80185553928,0x19e017d543927,0x1980179543926,0x1940176533926,0x18e0171533925,0x1840169523924,0x17a0160513923,0x174015b513922,0x16a0153503921]
  | 79 => #[0x15f014a4f3920,0x15501414e391f,0x14401334d391d,0x13e012d4d391c,0x13301244c391b,0x128011a4b391a,0x11c010f4a3819,0x116010a4a3918,0x10b0100493917,0x10400f9493816,0xf800ef483815,0xe500dd473813,0xd200cb463811,0xb000ab44380e,0xa900a544380d,0x92009043380b,0x7a0078423809,0x730071423808,0x570055413706,0x1600143e3707,0x52004f3d360c,0x5e005b3d360d,0x6a00663d360e,0x7500703d360f,0x80007a3d3610,0x8a00843d3611,0x94008d3d3612,0x9d00963d3613,0xa7009f3d3614,0xb000a73d3615,0xb900af3d3616,0xc200b73d3617,0xcb00bf3d3618,0xda00ce3e3619,0xe300d53e361a,0xea00db3e351b,0xf200e33e351c,0xfa00ea3e351d,0x10800f63f351e,0x11000fd3f351f,0x11801033f3520,0x125010f403521,0x12c0115403522,0x134011c403523,0x1400126413524,0x147012c413525,0x14f0132413526,0x1530136423526,0x1520134423426,0x15a013b423527,0x1620141423528,0x1640143433428,0x16c0149433429,0x173014e43342a,0x177015244342a,0x17e015744342b,0x189015f45342c,0x190016545342d,0x19b016d46342e,0x1a5017547342f,0x1ac0179473430,0x1af017c483430,0x1ae017a483330,0x1b60181483431]
  | 80 => #[0x1b90184493431,0x1bf0186493332,0x1c9018d4a3333,0x1d301944b3334,0x1da01984b3335,0x1dd019a4c3335,0x1e701a14d3336,0x1ea01a34e3336,0x1f001a74e3337,0x1f301a94f3337,0x1fa01ad4f3338,0x1f901aa4f3238,0x1fd01af503338,0x20401b2503339,0x20201af503239,0x20501b1513239,0x20e01b752323a,0x21701bc53323b,0x21a01be54323b,0x22301c255323c,0x22601c456323c,0x22c01c756323d,0x22f01c857323d,0x22d01c557313d,0x22f01c658313d,0x23b01cc5a313e,0x23d01cd5b313e,0x24601d15c313f,0x24801d25d313f,0x24d01d160303f,0x25001d361303f,0x24e01ce612f3f,0x25001cf622f3f,0x24a01ce622f3e,0x24c01cf632f3e,0x24601cd632f3d,0x24001cc632f3c,0x24001c8642e3c,0x23a01c7642e3b,0x23401c5642e3a,0x22e01c4642e39,0x22801c2642e38,0x22601be642d38,0x22001bc642d37,0x21801b8632d36,0x21201b7632d35,0x20c01b4632d34,0x20301b1622d33,0x1fc01ab622c32,0x1ee01a4612c30,0x1df019d602c2e,0x1d101955f2c2c,0x1c1018b5e2b2a,0x3c2604,0x3a2607,0x35250e,0x342510,0x342410,0x332512,0x322414,0x312415,0x302417,0x2f2419,0x2e241a]
  | 81 => #[0x2e231a,0x2e231b,0x2d231c,0x3400242d231d,0x52003e2c231f,0x6900532b2321,0x77005e2b2222,0x7a00612a2223,0x89006e2a2224,0x97007a2a2225,0x9b007c292226,0xa80087292227,0xb40092292228,0xb1008e292128,0xbd0098292129,0xc900a129212a,0xcc00a328212b,0xd700ac28212c,0xe200b428212d,0xec00bc28212e,0xe900b928202e,0xf300c028202f,0xfd00c7282030,0x10700ce282031,0x11000d5282032,0x11a00dc282033,0x11c00dc291f33,0x12500e2291f34,0x12e00e8291f35,0x13700ee291f36,0x13b00f22a1f36,0x14400f72a1f37,0x14900f82a1e38,0x14e00fb2b1e38,0x15601002b1e39,0x15e01052b1e3a,0x16301082c1e3a,0x16b010c2c1e3b,0x16c010a2d1d3b,0x173010e2d1d3c,0x17701112e1d3c,0x18301182f1d3d,0x187011a301d3d,0x1840115301c3d,0x18f011a311c3e,0x193011d321c3e,0x196011f331c3e,0x19e0122331c3f,0x1a10124341c3f,0x1a50122361b3f,0x1a90124371b3f,0x1ac0126381b3f,0x1b001233a1a3f,0x1b301253b1a3f,0x1b601263c1a3f,0x1b001253c1a3e,0x1b0011f3d193e,0x1b301213e193e,0x1b001213f193d,0x1b4012340193d,0x1b1012341193c,0x1ad011b41183c,0x1b0011c42183c,0x1ad011c43183b]
  | 82 => #[0x1b0011e44183b,0x1aa011d44183a,0x1ad011e45183a,0x1aa011645173a,0x1a40115451739,0x1a70116461739,0x1a10115461738,0x1a50116471738,0x19f0116471737,0x19b010d471637,0x19c0116481736,0x199010e481636,0x193010d481635,0x197010e491635,0x191010d491634,0x18f010e4a1633,0x18b01054a1533,0x18601054a1532,0x18401054b1531,0x17e01054b1530,0x17901044b152f,0x17701044c152e,0x16f00fb4c142d,0x16a00fb4c142c,0x16400fa4c142b,0x15f00fa4c142a,0x15d00fa4d1429,0x15800fa4d1428,0x15100f14d1327,0x14c00f04d1326,0x14600f04d1325,0x14100ef4d1324,0x13c00ef4d1323,0x13a00e64d1223,0x13700ee4d1322,0x12c00e44c1221,0x12700e34c1220,0x12200e24c121f,0x11d00e14c121e,0x11800e04c121d,0x11300df4c121c,0x11200d84c111c,0x10300d34b111a,0xfe00d24b1119,0xfa00d14b1118,0xeb00ca4a1116,0xe600c84a1115,0xd600bc491013,0xd100ba491012,0xc200af481010,0xbd00ad48100f,0x9c0093460f0b,0x8b0084450f09,0x780074440e07,0x3e0d00,0x3b0d04,0x350b0d,0x330b0f,0x330b10,0x2f0b15,0x2b0a1a,0x2a0a1b,0x12023d,0x12013d]
  | 83 => #[0x12013e,0x12003e,0x13013f,0x17003f,0x19003e,0x1a003e,0x1b003d,0x1c003c,0x1d003c,0x1e003b,0x1f003b,0x1f003a,0x20003a,0x210039,0x220039,0x220038,0x230038,0x230037,0x240037,0x340126,0x340225,0x350224,0x350223,0x230003360223,0x360222,0x360221,0x240004370221,0x3c000e370320,0x27000538021f,0x46001338031f,0x3b000f38031e,0x46001439031d,0x3b001039031c,0x4f00193a031c,0x4600163a031b,0x3c00123a031a,0x4c001e3a041a,0x5500243b0419,0x4c00213b0418,0x5500273c0417,0x4d00243c0416,0x4400203c0415,0x4f00283d0414,0x4700243d0413,0x3e00203d0412,0x4600293d0512,0x5100333e0511,0x49002f3e0510,0x41002a3e050f,0x4300333f060c,0x3b002e3f060b,0x3200273f060a,0x1c001a400703,0x130013400702,0xb000b400701,0x400700,0x3e0806,0x3e0807,0x3d090a,0x3d090b,0x3c0a0e,0x19000e3c090f,0x3b0a10,0x2100133b0a11]
  | 84 => #[0x2500153a0a13,0x3700233a0a14,0x330020390b15,0x43002c390b16,0x3b0024380b17,0x4a0030380b18,0x430029370b19,0x510034370b1a,0x4c002e360b1b,0x5a0038360b1c,0x60003f360c1c,0x5c003b350c1d,0x690043350c1e,0x590037340c1e,0x660040340c1f,0x64003d330c20,0x700045330c21,0x75004a320d22,0x6d0040310c23,0x740048310d23,0x7f004f310d24,0x7f004e300d25,0x7300442f0d25,0x7f004c2f0d26,0x7f004b2e0d27,0x91005a2e0e28,0x8600512d0e28,0x9100582d0e29,0x8700502c0e29,0x9200582c0e2a,0x9300572b0e2b,0x88004f2a0e2b,0x9400562a0e2c,0x950056290e2d,0x9e005d280f2e,0xa0005d270f2f,0xa2005d260f30,0xad0064260f31,0xa4005d250f31,0xae0066241032,0xa9005e230f33,0xb00066231033,0xb30067221034,0xaa0060211034,0xb60067211035,0xad0061201035,0xb80068201036,0xc00070201136,0xb8006a1f1136,0xc300711f1137,0xbb006b1e1137,0xbe006c1d1138,0xc2006d1c1139,0xba00671b1139,0xc5006e1b113a,0xcd00761b123a,0xc500701a123a,0xc9007119123b,0xcd007517133c,0xc5006d17123c,0xd1007716133d,0xca007115133d,0xd5007815133e,0xce007513143e]
  | 85 => #[0xd3007712143f,0xcc007410153f,0xd3007c10163f,0x290012211c28,0x1c0009221c27,0x251d23,0x261d22,0x271d21,0x281d1f,0x2a1e1d,0x2b1e1c,0x2e1e18,0x2f1f17,0x331f12,0x35200f,0x38200b,0x39200a,0x3a2008,0x61005f422206,0x790077432308,0xa900a345230d,0xc200ba462410,0xc800bf462411,0xda00cf472413,0xe100d4472414,0xf200e4482416,0xf800e8482417,0xff00ee482518,0x10400f2482419,0x10500f3482519,0x10b00f848251a,0x11200fd48251b,0x116010149251b,0x11d010649251c,0x123010a49251d,0x129010f49251e,0x12f011449251f,0x1350118492520,0x13d011e492621,0x1430123492622,0x1490127492623,0x150012b492624,0x14c0128482624,0x152012c482625,0x1590130482626,0x15f0135482627,0x1610137482727,0x167013b482728,0x16e013f482729,0x174014448272a,0x177014547272b,0x17e014947272c,0x184014d47272d,0x181014a46272d,0x189015146282e,0x190015546282f,0x18e015246272f,0x1930156452830,0x19a015a452831,0x19e015b442832,0x1a5015f442833,0x1a1015c432833,0x1a80160432834,0x1aa0163432934]
  | 86 => #[0x1ae0164422935,0x1b20166412936,0x1b90169412937,0x1b60167402937,0x1bd016b402938,0x1ba01683f2938,0x1c3016f3f2a39,0x1bf016d3e2a39,0x1bd01693e2939,0x1c701703e2a3a,0x1c3016e3d2a3a,0x1c0016b3c2a3a,0x1c7016f3c2a3b,0x1c4016c3b2a3b,0x1cb01703b2a3c,0x1c8016d3a2a3c,0x1c4016b392a3c,0x1c6016e392b3c,0x1ce0172392b3d,0x1cb0170382b3d,0x1c7016d372b3d,0x1cb016e362b3e,0x1c8016c352b3e,0x1c40169342b3e,0x1cc016d342b3f,0x1bd01632f2c3f,0x1ba01602e2c3f,0x1b801612d2d3f,0x1b5015e2c2d3f,0x1b1015b2b2d3f,0x1a901562b2d3e,0x1a501532a2d3e,0x1a10150292d3e,0x199014a292d3d,0x19b014e292e3d,0x197014a282e3d,0x1930147272e3d,0x18a0141272e3c,0x186013e262e3c,0x17d0138262e3b,0x1790134252e3b,0x170012e252e3a,0x1720131252f3a,0x169012a252f39,0x1650126242f39,0x15b011f242f38,0x1520118242f37,0x1480111242f36,0x143010d232f36,0x1390105232f35,0x13b0108233035,0x1310100233034,0x12700f8233033,0x11d00f0233032,0x11200e7233031,0x10700df233030,0x10d00e4243030,0x10300db24302f,0xf800d224302e,0xfa00d524312e,0xee00cb24312d,0xec00c924302d,0xe300c124312c,0xd700b724312b]
  | 87 => #[0xde00be25312b,0xd200b325312a,0xc500a8253129,0xb8009d253128,0xb30099263127,0xa5008d263126,0xa00089273125,0x91007b273124,0x93007e273224,0x83006f273223,0x7e006a283222,0x650054293220,0x4e003f29321f,0x4800392a321e,0x2300172a321d,0x14000a2b321c,0x2c321a,0x2d3218,0x2e3317,0x2f3315,0x303314,0x313312,0x323310,0x36340b,0xa700a5473509,0x13a012c513619,0x16e015955371f,0x1780161563720,0x187016d573722,0x1d801ab5d382c,0x1df01af5d382d,0x1ee01b95e382f,0x22801dc603937,0x22f01df603938,0x3d00393b3c0d,0x2500223b3c0c,0x3c3c08,0x3d3c04,0x3e3c01]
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
  k < 5607 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5536 : ∀ i : Fin 32, validPacked (5536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5568 : ∀ i : Fin 32, validPacked (5568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5600 : ∀ i : Fin 7, validPacked (5600+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5607) : validPacked i := by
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
  by_cases h5536 : i < 5568
  · have hh := validCert_5536 ⟨i-5536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5568 : i < 5600
  · have hh := validCert_5568 ⟨i-5568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_5600 ⟨i-5600,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,36,896,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x230022002100210020001f001e001d001c001b001a00190018001700170016,0x2e002e002d002d002c002b002a002900280027002700260026002500250024,0x3700370036003600350035003500340034003300330032003100300030002f,0x430042004200410040003f003f003e003d003c003c003b003a003900390038,0x4d004c004c004b004b004a0049004900480048004700470046004500440044,0x530053005200520052005200510051005000500050004f004f004e004e004d,0x56005600550055005600550055005500550054005400540054005400540053,0x54005400550055005500550055005500550055005500560056005600560056,0x4f005900590051005100580058005100520057005300530053005300530054,0x5f005e005e005d005c005c005c005b005b005b005b005a005a005a005a004f,0x69006800680067006700660065006400630063006300620062006100610060,0x7400730073007200720071007100700070006f006e006d006c006c006b006a,0x8200810080007f007e002a007d007c007c007b007a00790078007700760075,0x8e008d008d008c008c008b008b008a00890088008700860085008400840083,0x9900990098009700960095009500940093009300920091009100900090008f,0xa500a400a300a200a200a100a100a0009f009e009e009d009c009c009b009a,0xb000af00ae00ae00ad00ac00ac00ab00aa00a900a900a900a800a700a700a6,0xbb00ba00b900b800b800b700b600b600b500b400b400b300b200b100b100b0,0xc700c600c500c400c300c200c200c100c100c000bf00bf00be00bd00bd00bc,0xd200d100d000cf00cf00ce00ce00cd00cc00cc00cb00ca00c900c800c800c7,0xdc00db00da00da00d900d900d800d800d700d700d600d600d500d400d400d3,0xe600e600e500e500e500e400e300e200e200e100e100e000df00de00dd00dd,0xef00ef00ee00ee00ed00ed00ed00ec00ec00eb00ea00ea00e900e800e800e7,0xfa00fa00f900f900f800f700f700f600f500f500f400f300f300f200f100f0,0x1030102010201010101010000ff00fe00fe00fe00fd00fd00fc00fb00fb00fa,0x108010701060106010601060105010501050105010401040104010301030103,0x10d010d010c010c010b010b010b010b010b010a010a010a0109010901070108,0x113011301120112011201120111011001110110010f010e010e010f010e010d,0x11a011a011a0119011901190118011801170116011501140114011401140113,0x12201220122012101200120011f011e011e011d011d011c011c011c011b011b,0x12d012c012c012b012b012a0129012801270126012601250124012401240123,0x13b013a01390138013701360135013401330133013201310130012f012f012e,0x1480148014701460145014401430142014101410140013f013e013d013d013c,0x15601560155015401530152015101510150014f014e014d014c014b014a0149,0x1640163016201610160015f015e015e015d015c015c015b015a015901580157,0x170016f016f016e016e016d016c016b016a0169016901680167016601660165,0x17c017b017a017a017901780177017601760175017401740173017201720171,0x186018601850185018401830183018201810180017f017f017e017d017d017c,0x19101900190018f018e018d018d018c018c018b018a01890189018801880187,0x19c019c019a019b019a01990198019701960195019501940194019301920192,0x1a401a401a301a301a301a201a101a101a001a001a0019f019f019e019d019d,0x1ad01ac01ac01ab01aa01a901a801a801a701a701a601a601a501a501a501a4,0x1b501b401b401b301b301b301b201b101b101b001af01af01af01ae01ae01ad,0x1bc01bc01bb01bb01bb01ba01ba01b901b901b901b801b701b701b601b601b6,0x1c401c401c301c301c201c201c201c101c001c001bf01bf01be01be01bd01bc,0x1ce01cd01cd01cc01cc01cb01ca01c901c901c901c801c701c601c601c601c5,0x1d601d501d501d401d301d301d301d201d201d201d101d001d001cf01ce01ce,0x1df01df01de01dd01dc01dc01dc01db01db01da01da01d901d801d801d701d6,0x1e701e701e601e601e501e501e401e401e301e301e201e201e101e101e001e0,0x1f101f101f001f001ef01ee01ee01ed01ed01ec01eb01ea01e901e901e901e8,0x1fe01fe01fd01fc01fb01fa01f901f801f701f701f601f601f501f401f301f2,0x20b020a020a02090208020802070206020502040203020202010200020001ff,0x21902190218021702160215021402130212021102110210020f020e020d020c,0x2260225022402230222022202210220021f021e021d021d021c021b021b021a,0x23502340233023202310230022f022e022d022c022b022b022a022902280227,0x243024202410240023f023e023d023d023c023b023a02390238023702360236,0x25202510250024f024e024e024d024c024b024a024902480247024602450244,0x25e025d025c025c025b025a0259025802580257025602550254025302530252,0x26a02690268026802670267026602660265026402640263026202610260025f,0x273027302730272027102710270026f026e026e026e026d026c026b026b026b,0x279027902780278027802770277027702770277027602760276027502740273,0x27d027d027d027d027d027c027c027a027a027c027a027b027a027902790279,0x28402830282028102800280028002800280027f027f027f027f027f027e027d,0x28b028a028a028a028902890288028702870287028602850285028402840284,0x295029502940293029202910290028f028f028e028e028d028c028c028b028b,0x2a102a0029f029e029d029d029c029b029a029a029902980297029602960295,0x2ae02ad02ad02ac02ac02ab02aa02a902a802a702a602a502a502a402a302a2,0x2bb02ba02ba02b902b802b802b702b602b502b402b302b202b102b002af02ae,0x2c602c502c502c402c302c202c202c102c002c002c002bf02be02bd02bc02bb,0x2d102d002d002cf02ce02ce02cd02cc02cc02cb02cb02ca02c902c802c802c7,0x2de02dd02dc02db02da02d902d802d702d602d602d502d502d402d302d302d2,0x2e702e602e502e402e302e202e202e102e102e002de02de02df02df02df02df,0x2f602f502f402f302f202f102f002ef02ef02ee02ed02ec02eb02ea02e902e8,0x30303020301030002ff02ff02fe02fd02fc02fb02fa02f902f802f802f702f7,0x30f030e030e030d030c030b030a030903080307030703060305030503040304,0x31b031b031a0319031803170316031503140314031303130312031203110310,0x32603250325032403230322032103200320031f031f031f031e031d031c031c,0x33103310330032f032e032e032d032c032c032b032b032a0329032903280327,0x339033903390338033803370337033603360335033403330332033203320331,0x340034003410340033f033e033e033e033d033c033c033c033b033b033a033a,0x344034403440344034403440344034303430343034203420342034203420340,0x34b0349034a0349034903480348034603460346034603460347034603450344,0x3520351035103510350035003500350034f034e034d034d034c034c034b034b,0x35b035b035a0359035803570357035603550355035503540354035403530352,0x367036603660365036403630362036103610360035f035e035e035d035c035c,0x3730372037103700370036f036f036e036e036d036d036c036b036a03690368,0x380037f037e037d037c037c037b037a03790378037703760375037503740374,0x38f038e038d038c038b038b038a038903880387038603850384038303820381,0x39d039c039b039a039903980397039603950395039403930392039103910390,0x3a803a703a703a603a503a403a403a303a203a203a103a003a0039f039e039e,0x3b503b403b303b203b103b003b003af03ae03ad03ac03ab03ab03aa03a903a9,0x3c003bf03bf03be03be03bd03bc03bc03bb03ba03ba03b903b803b703b603b6,0x3cb03ca03ca03c903c803c803c703c703c603c503c403c303c303c203c103c1,0x3d603d503d403d403d303d203d203d103d003cf03cf03ce03ce03cd03cc03cb,0x3e103e103e003e003df03de03dd03dc03dc03db03da03da03d903d803d803d7,0x3ec03eb03eb03ea03ea03e903e803e703e603e503e403e403e303e203e203e2,0x3f703f603f603f503f503f503f403f303f303f203f103f003ef03ee03ed03ec,0x401040003ff03fe03fd03fd03fd03fc03fc03fb03fb03fa03f903f903f803f7,0x408040804070406040604050404040404030403040304020402040204010401,0x40e040e040e040d040d040d040c040b040b040b040b040a040a040904090409,0x41404140414041204120412041304120411041004100410040f040f040f040f,0x41b041b041b041a041a041a041a041904190418041704170416041604150415,0x42304230423042204210421042104200420041f041e041d041d041d041c041c,0x42e042e042e042d042c042b042a042a04290429042804270426042504240424,0x43a04390439043804370437043604360435043404330432043104300430042f,0x446044504450444044304430442044104410440043f043e043d043c043b043a,0x4530452045204510450044f044e044d044c044c044b044a0449044804480447,0x46204610460045f045e045e045d045c045b045a045904580457045604550454,0x46f046e046d046d046c046b046b046a04690468046704660465046404630463,0x47b047a047a0479047904780477047604750474047404730472047104700470,0x4880487048604850485048404840483048204810480047f047e047d047d047c,0x4930492049204910490048f048f048e048e048d048c048c048b048a04890489,0x49d049d049c049b049b049a049a049904980497049704960496049504940493,0x4a404a404a404a304a304a204a204a204a204a104a0049f049f049e049e049e,0x4aa04a804a904a804a804a704a704a704a704a604a604a604a604a504a504a5,0x4ae04ae04ae04ad04ad04ad04ad04ac04ac04ac04ac04ac04ac04ab04ab04aa,0x4b404b404b404b304b304b304b204b204b204b104b004b004b004af04ae04ae,0x4bb04ba04ba04b904b904b904b804b704b604b604b604b504b504b504b504b4,0x4c404c404c404c304c304c204c204c104c004c004c004bf04bf04be04bd04bc,0x4ce04cd04cc04cb04ca04c904c904c904c804c804c804c704c704c604c604c5,0x4d804d704d704d604d504d504d504d404d404d304d204d204d104d004cf04ce,0x4e204e104e104e004df04de04de04dd04dd04dc04dc04db04da04da04d904d9,0x4ed04ec04ec04eb04eb04ea04ea04e904e804e704e704e604e504e504e404e3,0x4f804f704f704f604f504f504f404f404f304f204f104f004ef04ef04ee04ee,0x503050205020501050004ff04ff04fe04fd04fd04fc04fb04fb04fa04fa04f9,0x50c050c050b050a050a050905080507050705060505050505040503]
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

def localPhase1 : Phase := ⟨293,36,928,32⟩
def refs1 : Array ℕ := #[0x50d000a00090009000800070007000600050004000400030002000200010000,0x51505140514051305130512001105110510000f000f050f050e000c000c050d,0x230522052105210520051f051e051d051c051b051a05190518051705170516,0x2e002e002d002d002c002b0029002900280524052400260026052305230024,0x3700370036003600350035003500340034003300330032003100300030002f,0x430042004200410040003f003f003e003d003c003c003b003a003900390038,0x4d004c004c004b004b004a0049004900480048004700470046004500440044,0x530053005200520052005200510051005000500050004f004f004e004e004d,0x56052705260055005605260526005500550525005400540054005400540053,0x525052505260526052605260526052605260526052605270527052705270056,0x59005900590058005800580058005805280057005700570057005700570525,0x5f005e005e005d005c005c005c005b005b005b005b005a005a005a005a0059,0x69052900680067006700660065006400630063006300620062006100610060,0x5320531053105300530052f052f052e052e052d052c006d006c052b052a006a,0x810081053f053e053d053c053b053a053a0539053805370536053505340533,0x8e0543008d008c008c008b008b008a00890088008705420541008400840540,0x54d054d054c054b054a0549054905480547054705460545054505440544008f,0x5590558055705560556055505550554055305520552055105500550054f054e,0x564056305620562056105600560055f055e055d055d055d055c055b055b055a,0x56e056d00ba056c056c056b056a056a05690568056805670566056505650564,0x57a05790578057705760575057505740574057305720572057105700570056f,0x5850584058405830583058205810580057f057f057e057d057c057b057b057a,0x58e058d058c058c058b058b058a058a05890589058805880587058605860586,0x5970597059605960596059505950594059405930593059205910590058f058f,0x5a105a105a005a0059f059f059e059d059d059c059b059b059a059905990598,0x5ab05aa05a905a905a805a705a705a605a505a505a405a405a405a305a305a2,0x5b305b205b205b105b105b005b005af05af05af05ae05ae05ad05ac05ac05ab,0x5b905b905b805b805b805b805b705b705b705b705b605b505b505b405b305b3,0x5bf05bf05be05be05bd05bd05bd05bd05bd05bc05bb05bb05ba05ba05b905b9,0x5c405c405c305c305c305c305c205c105c205c105c005c005c005c005c005bf,0x5ca05ca05ca05c905c905c905c805c805c605c705c605c505c505c505c505c4,0x5d205d205d205d105cf05d005cf05ce05ce05cd05cd05cc05cc05cc05cb05cb,0x5dd05dc05dc05db05db05da05d905d805d705d605d605d505d405d405d405d3,0x5eb05ea05e905e805e705e605e505e405e305e305e205e105e005df05df05de,0x5f805f805f705f605f505f405f305f205f105f105f005ef05ee05ed05ed05ec,0x6060606060506040603060206010601060005ff05fe05fd05fc05fb05fa05f9,0x6140613061206110610060f060e060e060d060c060c060b060a060906080607,0x62106200620061f061f061e061d061c061b061a061906180617061606160615,0x62c062b062a062a062906280628062706270626062506250624062306230622,0x63806380637063706360635063506340633063206310630062f062e062d062c,0x6440643064206410640063f063f063e063e063d063d063c063c063b063a0639,0x64f064f064e064d064c064b064a064906480647064706460646064506450645,0x658065806570657065706560655065406520653065206510651065006500650,0x65f065e065e065e065d065c065c065c065b065b065a065a0659065906590658,0x66806670666066506650665066406640664066306620662066206610660065f,0x66f066f066e066e066e066d066c066b066b066b066b066a066a066906690669,0x67606760675067506740674067406730672067206710671067006700670066f,0x6810680067f067e067e067d067d067c067c067c067b067a0679067906780677,0x68a068906890688068706870686068506850685068406830683068206810681,0x693069306920691069006900690068f068f068e068d068c068b068b068b068a,0x69d069d069c069b069a06990698069806970697069606960695069506940694,0x6a706a706a606a606a506a406a406a306a306a206a106a0069f069f069f069e,0x6b206b206b106b106b006af06af06ae06ad06ad06ac06ac06ab06aa06a906a8,0x6bf06be06be06bd06bc06bc06bb06ba06b906b806b706b606b506b406b406b3,0x6cd06cd06cc06cb06ca06c906c806c706c606c506c506c406c306c206c106c0,0x6d906d806d706d606d506d506d406d406d306d206d106d106d006cf06cf06ce,0x6e906e806e706e606e506e406e306e206e106e006df06de06dd06dc06db06da,0x6f706f606f506f406f306f206f106f106f006ef06ee06ed06ec06eb06ea06ea,0x706070507040703070207020701070006ff06fe06fd06fc06fb06fa06f906f8,0x712071107100710070f070e070d070c070c070b070a07090708070707070706,0x71e071d071c071c071b071b071a071a07190718071807170716071507140713,0x727072707270726072507250725072407220723072207210720071f071f071f,0x72d072d072c072c072c072b072b072b072b072b072a072a072a072907280727,0x731073107310731073107300730073007300730072e072f072e072d072d072d,0x738073707370736073507350734073407340733073307330733073307320731,0x740073f073e073e073d073d073c073b073b073b073a07390739073807380738,0x74b074b074a0749074807470746074507450744074407430742074207410740,0x7570756075607550754075407530752075107510750074f074e074d074c074b,0x764076307630762076207610760075f075e075d075c075b075b075a07590758,0x2bb02ba02ba02b902b802b802b702b602b502b402b302b3076602b007650764,0x76a076902c50768076702c202c202c102c002c002c002bf02be02bd02bc02bb,0x2ec077507750774077307730772077107710770076f076e076d076c076c076b,0x77e077d077d077c077b077b077a07790778077807770777077602ea02e902eb,0x787078607850784078307820782078107810780077e077e077f077f077f077f,0x79507940793079207910790078f078e078e078d078c078b078a078907890788,0x7a107a0079f079e079d079d079c079b079a0799079907980797079707960796,0x7ad07ac07ac07ab07aa07a907a807a707a607a507a507a407a307a307a207a2,0x7b907b907b807b707b607b507b407b307b207b207b107b107b007b007af07ae,0x7c407c307c307c207c107c007c007bf07bf07be07bd07bd07bc07bb07ba07ba,0x7d007d007cf07ce07cd07cc07cb07ca07ca07c907c907c807c707c707c607c5,0x7d807d807d807d707d707d607d607d507d507d407d307d207d107d107d107d0,0x7df07df07e007df07de07dd07dd07dd07dc07db07db07db07da07da07d907d9,0x7e307e307e307e307e307e307e307e207e207e207e107e107e107e107e107df,0x7ea07e907e807e807e807e707e707e507e507e507e507e507e607e507e407e3,0x7f107f007f007f007ee07ee07ef07ee07ed07ec07ec07ec07eb07eb07ea07ea,0x7fa07fa07f907f807f707f607f607f507f407f407f407f307f307f307f207f1,0x8060805080508040803080208010800080007ff07fe07fd07fd07fc07fb07fb,0x81208110810080f080f080e080e080d080d080c080b080a0809080808080807,0x81f081e081d081c081b081b081a081908180817081608150814081408130813,0x82c082b082b082a082908290828082708260825082408230822082208210820,0x83b083a08390838083708360835083408330833083208310830082f082e082d,0x8460845084508440843084208410840083f083f083f083e083e083d083c083c,0x852085108510850084f084e084e084d084c084b084a08490849084808470847,0x85e085d085c085b085b085a0859085908580857085708560855085408530853,0x8680867086708660865086508640864086308620862086108610860085f085f,0x8720871087108710870086f086e086d086c086b086b086a086a086908690868,0x87d087d087c087c087b087a087a087908790878087708760875087408740873,0x889088808870886088608850884088408830882088108810880087f087e087e,0x89408930892089108910890088f088e088e088d088c088c088b088b088a0889,0x89d089c089c089b089a089a0899089808980897089708960895089508950894,0x8a408a408a408a308a308a308a208a108a0089f089f089e089e089e089d089d,0x8aa08aa08aa08a908a908a908a908a808a808a808a708a608a608a508a508a5,0x8af08af08af08ae08ae08ae08ae08ae08ad08ad08ac08ac08ab08ab08ab08ab,0x8b708b708b708b608b608b608b608b508b508b308b408b308b208b108b008b0,0x8c008c008c008bf08be08be08be08bd08bd08bc08bb08ba08ba08b908b808b8,0x8cb08cb08cb08ca08c908c808c708c708c608c608c508c408c308c208c108c1,0x8d708d608d608d508d408d408d308d308d208d108d008cf08ce08cd08cd08cc,0x8e208e108e108e008df08df08de08dd08dd08dc08db08da08d908d908d808d7,0x8ef08ee08ee08ed08ec08eb08ea08e908e808e808e708e608e508e408e408e3,0x8fd08fc08fb08fa08f908f908f808f708f608f508f508f408f308f208f108f0,0x90b090a0909090809070906090609050904090309020901090008ff08fe08fe,0x9170916091609150915091409130912091109100910090f090e090d090c090c,0x9240923092309220922092109210920091f091e091d091c091b091a09190918,0x92f092e092e092d092c092b092b092a092a0929092809280927092609250925,0x93809380937093609360935093509340933093209320931093109300930092f,0x93e093e093e093d093d093c093c093c093c093b093b093a093a093909390939,0x944094309430943094309420942094209420941094009400940093f093f093f,0x949094809480947094709470947094609460946094609460946094509450944,0x94e094e094e094d094d094d094c094c094c094b094b094b094b094a09480949,0x95404bb04bb09530953095309520951095009500950094f094f094f094f094e,0x95c095c095c095b095b095a095a095909580958095809570957095604bc0955,0x96504ce096409630962096109610961096009600960095f095f095e095e095d,0x96e096d096d096c096b096b096b096a096a0969096809680967096604d00965,0x4e20977097709760975097409740973097309720972097109700970096f096f,0x97a04ec04ec0979097904ea04ea04e904e804e704e704e604e504e5097804e3,0x98509840984098309820982098109810980097f097e097d097c097c04ee097b,0x503098d098d05010500098c098c098b098a098a098909880988098709870986,0x50c050c050b050a050a0509050805070507050605050505098e0503]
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

def localPhase2 : Phase := ⟨329,37,896,32⟩
def refs2 : Array ℕ := #[0xb000a000900090991000700070990000500040004098f0002000200010000,0x99800140014099700130996099500110994000f000f0993000d09920992000b,0x99f099e099d099d099c001f001f099b001c001c001a001a099a099909990016,0x9a8002e09a709a709a609a509a4002b002809a309a309a209a209a109a109a0,0x9af003709ae09ae09ad09ad003509ac003409ab09ab09aa09a900310031002f,0x4409b40042004209b300400040003e003e09b2003c003c09b109b009b00039,0x4e004c004c004c004c004a004a004a00480048004800480046004609b50044,0x54005300520052005200520052005100500050005000500050004e004e004e,0x55005500550055005500550055005500550054005400540054005400540054,0x53005309b60055005500550055005500550055005500550055005500550055,0x9bc09bb005909ba09ba09b909b90051005109b809b709b70053005300530053,0x9c0005f005f09bf005d005d005d09be09be09be09be09bd09bd09bd005a09bc,0x9c80069006909c709c609c5006609c400640064006409c309c209c100610061,0x7509d009d009cf09cf09ce09ce09cd09cc09cb006f09ca006d006d09c9006b,0x9db09da09d9008009d8007e09d709d609d509d4007b09d3007909d209d209d1,0x9e409e3008d09e2008c09e109e109e009df0088008809de008609dd09dd09dc,0x9ea009900980098009609e909e9009409e809e8009209e709e709e609e609e5,0xa500a400a300a200a209ef00a100a009ee09ed009e009d09ec009c009b09eb,0x9f000af00ae00ae00ad00ac00ac00ab00aa00a900a900a900a800a700a700a6,0x9f709f609f509f409f409f309f209f209f100b400b400b300b200b100b109f0,0xa020a010a000a0009ff09fe09fe09fd09fd09fc09fb09fb09fa09f909f909f8,0xa0c0a0b0a0a0a090a090a080a080a070a060a060a050a050a040a030a030a02,0xa170a170a160a160a150a150a140a130a120a120a110a100a0f0a0e0a0e0a0d,0xa210a210a200a200a200a1f0a1e0a1d0a1c0a1b0a1b0a1a0a190a180a180a18,0xa2b0a2b0a2a0a2a0a290a280a280a270a260a250a240a2400eb0a230a230a22,0xa320a320a3200fb0a310a300a300a300a2f0a2f0a2f0a2e0a2e0a2d0a2c0a2c,0x10501040104010401030a360a350a340a340a3400ff00ff00ff0a330a330a33,0xa390a380a370a370a370a370108010801080108010601060106010501050105,0xa3d0a3d0a3d0a3d0a3c0a3c0a3c0a3b0a3b0a3b0a3b0a3b0a3a0a380a380a39,0xa430a430a420a420a420a420a410a410a410a410a3f0a400a400a3f0a3e0a3d,0x11a0a490a490a480a480a480a470a4701160a460a450a440a440a440a440a43,0x122012201220a4d01200120011f0a4c0a4c011d011d0a4b0a4b0a4b0a4a0a4a,0x12d012c012c012b012b0a50012901280126012601260a4f0124012401240a4e,0x13b013a0139013701370a510135013401330133013201310130012f012f012e,0x1480148014701460145014401430142014101410140013f013f013d013d013c,0x15601560155015401530152015101510150014f014e014d014c014b014a0149,0x1640163016201610160015f015e015e015d015c015c015b015a015901580157,0xa54016f016f016e016e016d016c016b016a016901690a530167016601660a52,0xa5b017b017a0a5a01790a590a5801760a57017501740a5601730a550a550171,0xa620a620a610a6101840a600a60018101810a5f0a5e0a5e0a5d0a5c0a5c017c,0xa6c0a6b0a6b0a6a0a6a0a690a690a680a680a670a660a650a650a640a640a63,0xa740a740a730a730a730a720a720a710a710a700a700a6f0a6f0a6e0a6d0a6d,0xa7c0a7c0a7b0a7b0a7b0a7a0a790a790a780a780a780a770a770a760a750a75,0xa860a860a850a840a830a820a810a810a800a800a7f0a7f0a7e0a7e0a7e0a7d,0x1b80a8e0a8d0a8d0a8c0a8c0a8c0a8b0a8a0a890a880a870a870a870a870a86,0xa920a910a910a9101bd01bd01bd01bc01bc01bb0a900a900a8f0a8f0a8f01b8,0xa990a990a980a980a970a970a960a960a950a940a940a940a930a930a920a92,0xaa10aa00a9f0a9f0a9f0a9e0a9d0a9d0a9c0a9c0a9c0a9b0a9b0a9b0a9a0a9a,0xaa90aa80aa80aa80aa70aa70aa70aa60aa50aa50aa40aa40aa30aa20aa20aa1,0xab20ab20ab10ab00aaf0aaf0aaf0aae0aae0aad0aad0aad0aac0aac0aab0aaa,0xaba0aba0ab90ab90ab80ab80ab70ab70ab60ab60ab50ab50ab40ab40ab30ab3,0xac40ac40ac30ac30ac20ac10ac10ac00ac00abf0abe0abd0abc0abc0abc0abb,0x1fe01fe0acd0acc0acb01fa01f90aca0ac90ac90ac80ac801f50ac70ac60ac5,0xad3020a020a0ad20208020802070205020502040ad10ad002010acf0acf0ace,0xad502190218021702160215021402130212021102110210020f0ad4020d020c,0x2260225022402230222022202210220021f021e0ad6021d021c021b021b021a,0x23502340ada0232023102300230022e022d0ad90ad8022b022a0ad702280227,0x243024202420240023f023e0adc023d0adb023b023b02390238023702370236,0x25202510250024f024e024e024d024c024b024a024902480247024602450244,0x25e025d025c025c025b025a0259025802580257025602550254025302530252,0x26a02690268026802670267026602660265026402640263026202610260025f,0x273027302730272027102710270026f026e026e026e026d026c026b026b026b,0xadf0adf0ade0ade0ade0add0add0add0add0add027502750275027502740273,0x27e027e027e027e027e027e027d0ae00ae0027d0ae00ae0027a0adf0adf0adf,0x28502850ae30ae20ae20ae2028102810281028102810280028002800ae10ae1,0xaea0ae90ae90ae80ae80ae80ae70ae7028802880ae60ae50ae40ae40ae40285,0xaf40af30af30af20af10af00aef0aef02900aee0aee0aed0aec0aec0aeb0aeb,0xafe0afd0afc0afb0afa0af90af90af80af70af70af60af60af50af50af50af4,0xb0b0b0a0b090b080b080b070b060b050b050b040b030b020b010b010b000aff,0xb190b180b170b160b150b140b130b130b120b120b110b100b0f0b0e0b0d0b0c,0xb2302c602c60b220b210b200b200b1f0b1e0b1d0b1d0b1c0b1b0b1a0b1a0b19,0xb2c02d002d002cf0b2b0b2b0b2a0b2902cc0b280b280b270b260b250b250b24,0xb320b310b300b2f02da02d902d802d702d602d602d502d502d40b2e0b2e0b2d,0x2e702e602e60b3402e302e202e202e102e102e002de02de02df02df02df0b33,0xb3b02f502f50b3a0b3902f10b380b370b3702ee02ed02ed0b360b3502e902e8,0xb460b450b440b430b420b420b4102fe0b400b3f02fa0b3e0b3d02f80b3c0b3c,0xb520b510b500b500b4f0b4e0b4d0b4c0b4c0b4b0b4b0b4a0b490b490b480b47,0xb5d0b5d0b5c0b5c0b5b0b5b0b5a0b590b580b580b570b560b550b540b530b53,0xb670b660b650b650b640b640b630b620b620b610b610b600b5f0b5e0b5e0b5e,0xb720b720b710b700b6f0b6f0b6e0b6e032d0b6d0b6d0b6c0b6b0b6a0b690b68,0xb780b770b770b770b770b760b760b76033703370b750b740b740b7403330b73,0x34203420b7b034203420341034103410b7a0b7a0b7a033d033d033d0b790b79,0xb7d0b7d0b7d0b7d0b7d0b7d0b7d0b7d034403440b7c0b7c0b7c0b7c0b7c0b7c,0x34b0349034a0349034903480348034603460346034603460346034603450b7d,0x3520351035103510350035003500350034f034e034d034d034c034c034b034b,0x35b035b035a0359035803570357035603550355035503540354035403530352,0x367036603660365036403630362036103610360035f035e035e035d035c035c,0xb800372037103700370036f036f0b7f036e0b7e036d036c036b036a03690368,0x381037f037f037d0b84037c0b83037a037a0378037803760b8203750b810374,0xb88038e038d038c0b87038b038a038903890387038603850b8603830b850381,0x39d039c039b039a039903980b8b03960b8a03950b8903930393039103910390,0x3a803a703a703a603a503a403a403a303a203a203a103a003a0039f039e039e,0xb8f03b403b303b20b8e03b003b003af03ad03ad03ac03ab0b8d03aa03a90b8c,0xb970b960b960b950b950b940b930b9303bb0b920b920b9103b703b703b60b90,0xba30ba20ba20ba10ba00ba00b9f0b9f0b9e0b9d0b9c0b9b0b9b0b9a0b990b98,0xbae0bad0bac0bac0bab0baa0baa0baa0ba90ba80ba80ba70ba70ba60ba50ba4,0xbb80bb70bb60bb60bb60bb50bb40bb30bb30bb20bb20bb20bb10bb00bb00baf,0xbc20bc10bc10bc10bc00bbf0bbe0bbd0bbc0bbb0bba0bba0bba0bb90bb90bb9,0xbcc0bcb0bcb0bca0bca0bc90bc80bc80bc70bc70bc60bc50bc50bc40bc30bc3,0x40304030bd40bd30bd20bd10bd10bd10bd00bd00bd003fd0bcf0bce0bcd0bcd,0xbd7040a0bd6040a04090bd50bd50bd504070407040504050405040404040404,0xbdf0bde0bde0bdd0bdd0bdc0bdb0bdb0bda0bda0bda0bd90bd80bd80bd80bd7,0xbe60be60be60be50be30be30be40be30be20be10be10be10be00bdf0bdf0bdf,0xbee0bee0bee0bed0bec0bec0bec0beb0beb0bea0be90be90be80be80be70be7,0xbf70bf70bf70bf60bf50bf40bf40bf30bf30bf20bf10bf00bf00bf00bef0bef,0xc010c010c010c00042b0bff0bfe0bfe0bfd0bfd0bfc0bfb0bfa0bf90bf80bf8,0xc0b04390c0a0c0904370c080c070c0704350c060c0504310c040c030c030c02,0xc11044504450c1004430c0f04420c0e0c0e04400c0d043e043d0c0c043b0c0b,0x4530452045204510450044e044e044d044c0c13044b044a044904480c120447,0x46204610460045f045e045e045d045c045b045a045904580457045604550454,0x46f046e046d046d046c0c14046b046a04690468046704660465046404630463,0x47b047a047a0479047904780477047604750474047404730472047104700470,0x4880c190c1804850c17048404840c16048204800480047f047e047d0c15047c,0xc1e04920c1d049004900c1c0c1c048e048e0c1b048c048c048a048a04890c1a,0xc240c24049b0c230c230c220c22049804980c210c210c200c2004950c1f0c1e,0xc2b0c2b0c2b0c2a0c2a0c290c290c290c290c280c270c260c260c250c250c25,0xc320c300c310c300c2f0c2e0c2e0c2e0c2e0c2d0c2d0c2d0c2d0c2c0c2c0c2c,0xc370c370c360c360c360c360c360c350c340c340c340c340c330c320c320c32,0x4b604b604b604b504b504b504b404b404b404b40c390c390c390c380c370c37,0xc3d0c3c0c3c0c3c04bd04bd04bd0c3b0c3b0c3a0c3a0c3a04b704b704b704b7,0xc450c440c440c430c420c420c410c410c400c400c400c400c3f0c3f0c3e0c3d,0xc4e0c4d0c4c0c4c0c4b0c4b0c4a0c4a0c490c490c490c480c470c470c460c45,0xc5a0c590c590c580c570c570c570c560c550c540c540c530c520c510c500c4f,0xc650c640c640c640c630c620c610c600c600c5f0c5e0c5e0c5d0c5c0c5b0c5b,0xc6f0c6e0c6e0c6d0c6d0c6c0c6c0c6b0c6a0c6a0c6a0c690c680c680c670c66,0xc790c780c780c770c760c760c750c750c740c730c730c720c710c710c700c70,0x50305020c810c800c7f0c7e0c7e0c7d04fd04fd04fc0c7c0c7c0c7b0c7b0c7a,0x50c0c84050b050a050a0c8305080507050705060c820c8205040503]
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

def localPhase3 : Phase := ⟨329,37,928,32⟩
def refs3 : Array ℕ := #[0x50d000a000900090991000700070990000500040004098f0002000200010000,0xc89051405140c8805130c87099505110c86000f000f0c85050e09920992050d,0x99f00230c8e0c8e0c8d051f051f0c8c051c051c051a051a0c8b0c8a0c8a0516,0x9a8002e09a709a709a609a5002b002b00280c900c9009a209a20c8f0c8f09a0,0x9af003709ae09ae09ad09ad003509ac003409ab09ab09aa09a900310031002f,0x4409b40042004209b300400040003e003e09b2003c003c09b109b009b00039,0x4e004c004c004c004c004a004a004a00480048004800480046004609b50044,0x54005300520052005200520052005100500050005000500050004e004e004e,0x55052605260055005505260526005500550525005400540054005400540054,0x5700570c910526052605260526052605260526052605260526052605260055,0x9bb09bb005909b909b909b909b90058005809b809b809b80057005700570057,0x9c0005f005f09bf005d005d005d09be09be09be09be09bd09bd09bd005a09bb,0x9c80c92006909c709c609c5006609c400640064006409c309c209c100610061,0x5330c9a0c9a0c990c990c980c980c970c960c95052d09ca006d0c940c93006b,0x9da09da0ca3053f0ca2053d0ca10ca00c9f0c9e05390c9d05370c9c0c9c0c9b,0x9e40ca6008d09e2008c09e109e109e009df008800880ca5054209dd09dd0ca4,0xcab054d054c054c054a0caa0caa05480ca90ca905460ca80ca80ca70ca709e5,0x55905580557055605560cb0055505540caf0cae055205510cad0550054f0cac,0xcb1056305620562056105600560055f055e055d055d055d055c055b055b055a,0xcb70cb609f60cb50cb50cb40cb30cb30cb20568056805670566056505650cb1,0xcc20cc10cc00cc00cbf0cbe0cbe0cbd0cbd0cbc0cbb0cbb0cba0cb90cb90cb8,0xccc0ccb0ccb0cca0cca0cc90cc80cc70cc60cc60cc50cc50cc40cc30cc30cc2,0xcd70cd70cd60cd60cd50cd50cd40cd30cd20cd20cd10cd00ccf0cce0cce0ccd,0xce10ce10ce00ce00ce00cdf0cdf0cde0cdd0cdc0cdc0cdb0cda0cd90cd80cd8,0xcec0cec0ceb0ceb0cea0ce90ce80ce70ce60ce50ce40ce4059c0ce30ce30ce2,0xcf30cf40cf30cf20cf10cf00cf00cf00cef0cef0cef0cee0cee0ced0ced0ced,0xcf905b505b505b505b30cf80cf80cf70cf70cf705b005b005b00cf60cf60cf5,0xcfb0cfb05ba05ba05ba05ba05b905b905b905b905b80cfa0cfa05b70cf90cf9,0xd000d000d000d000cff0cff0cff0cfe0cfe0cfe0cfd0cfd0cfc0cfb0cfb0cfb,0xd050d050d040d040d040d040d030d030d030d030d020d020d020d020d010d00,0x5ca0d0a0d0a0d090d090d090d080d0805c70d070d070d060d060d060d060d05,0x5d205d205d20d0e05cf05d005cf0d0d0d0d05cd05cd0d0c0d0c0d0c0d0b0d0b,0x5dd05dc05dc05db05db0d1105d905d805d605d605d60d1005d405d405d40d0f,0x5eb05ea05e905e705e70d1205e505e405e305e305e205e105e005df05df05de,0x5f805f805f705f605f505f405f305f205f105f105f005ef05ef05ed05ed05ec,0x6060606060506040603060206010601060005ff05fe05fd05fc05fb05fa05f9,0x6140613061206110610060f060e060e060d060c060c060b060a060906080607,0xd1506200620061f061f061e061d061c061b061a06190d140617061606160d13,0xd1b062b062a0d1a06290d190d1906270d18062606250d1706240d160d160622,0xd240d240d230d2306360d220d22063306330d210d200d1f0d1e0d1d0d1c062c,0xd2f0d2e0d2d0d2c0d2c0d2b0d2b0d2a0d2a0d290d290d280d280d270d260d25,0xd380d380d370d360d360d350d340d330d330d320d320d310d310d300d300d30,0xd420d420d410d410d410d400d3f0d3e0d3c0d3d0d3c0d3b0d3b0d3a0d390d39,0xd4a0d4a0d490d490d480d480d470d470d460d460d450d450d440d440d440d43,0x66b0d500d4f0d4f0d4e0d4e0d4e0d4e06660d4d0d4d0d4c0d4c0d4c0d4b0d4a,0xd54067106710671067006700d530d520d520d510d510d51066c066c066c066b,0xd5a0d5a0d5a0d5a0d590d59067606760d580d570d560d560d550d550d540d54,0xd610d600d5f0d5f0d5f0d5e0d5e0d5e0d5d0d5d0d5d0d5c0d5c0d5c0d5b0d5b,0xd6a0d690d690d690d680d680d670d660d650d650d640d640d630d620d620d61,0xd720d720d720d710d700d700d700d6f0d6f0d6e0d6d0d6d0d6c0d6c0d6c0d6b,0xd7c0d7c0d7b0d7a0d790d780d770d770d760d760d750d750d740d740d730d73,0xd860d860d850d850d840d830d830d820d820d810d800d7f0d7e0d7e0d7e0d7d,0x6b206b20d8e0d8e0d8d06af06af0d8c0d8b0d8b0d8a0d8a06ab0d890d880d87,0xd9406be06be0d9306bc06bc06bb06b906b906b80d920d9106b50d900d900d8f,0xd9606cd06cc06cb06ca06c906c806c706c606c506c506c406c30d9506c106c0,0x6d906d806d706d606d506d506d406d406d306d20d9706d106d006cf06cf06ce,0x6e906e80d9b06e606e506e406e406e206e10d9a0d9906de06dd0d9806db06da,0x6f706f606f606f406f306f20d9d06f10d9c06ef06ef06ed06ec06eb06eb06ea,0x706070507040703070207020701070006ff06fe06fd06fc06fb06fa06f906f8,0x712071107100710070f070e070d070c070c070b070a07090708070707070706,0x71e071d071c071c071b071b071a071a07190718071807170716071507140713,0x727072707270726072507250725072407220723072207210720071f071f071f,0xda00da00d9f0d9f0d9f0d9e0d9e0d9e0d9e0d9e072907290729072907280727,0x7320732073207320732073207310731073107310da10da1072e0da00da00da0,0x739073907380da40da40da40da30da30da30da30da30734073407340da20da2,0xdac0dab0daa0da90da90da90da80da8073c073c0da70da60da50da50da50739,0xdb70db60db60db50db40db30db20db207460db10db10db00daf0daf0dae0dad,0xdc20dc10dc10dc00dbf0dbe0dbe0dbd0dbc0dbc0dbb0dba0db80db90db80db7,0xdcd0dcc0dcb0dca0dca0dc90dc90dc80dc80dc70dc60dc50dc40dc40dc30dc3,0xb190b180b170b160b150b140b130b130b120b120b110dd00dcf0b0e0b0e0dce,0xdd3076a02c60dd20dd10b200b200b1f0b1e0b1d0b1d0b1c0b1b0b1a0b1a0b19,0xddd0775077507740ddc0ddc0ddb0dda07710dd90dd80dd70dd60dd50dd50dd4,0xde30de20de20de1077b077b077a0779077807780777077707760de00ddf0dde,0x78707860de60de5078307820782078107810780077e077e077f077f077f0de4,0xded079407940dec0deb07900dea0de90de9078d078c078c0de80de707890788,0xdf80df70df60df50df40df40df3079c0df20df107990df00def07970dee0dee,0xe040e030e020e020e010e000dff0dfe0dfe0dfd0dfd0dfc0dfb0dfb0dfa0df9,0xe0f0e0f0e0e0e0e0e0d0e0d0e0c0e0b0e0a0e0a0e090e080e070e060e050e05,0xe190e180e170e170e160e160e160e150e150e140e130e120e110e100e100e10,0xe250e250e240e230e220e210e200e2007cb0e1f0e1f0e1e0e1d0e1c0e1b0e1a,0xe2b0e2a0e2a0e2a0e2a0e290e290e2907d607d60e280e270e270e2707d20e26,0x7e107e10e2e07e107e107e007e007e00e2d0e2d0e2d07dc07dc07dc0e2c0e2c,0xe300e300e300e300e300e300e300e3007e307e30e2f0e2f0e2f0e2f0e2f0e2f,0x7ea07e907e807e807e807e707e707e507e507e507e507e507e507e507e40e30,0x7f107f007f007f007ee07ee07ef07ee07ed07ec07ec07ec07eb07eb07ea07ea,0x7fa07fa07f907f807f707f607f607f507f407f407f407f307f307f307f207f1,0x8060805080508040803080208010800080007ff07fe07fd07fd07fc07fb07fb,0xe3308110810080f080f080e080e0e32080d0e31080b080a0809080808080807,0x820081e081e081c0e37081b0e36081908190817081708150e3508140e340813,0xe3b082b082b082a0e3a08290828082708270825082408230e3908220e380820,0x83b083a0839083808370836083608340e3d08330e3c08310831082f082e082d,0x8460845084508440843084208410840083f083f083f083e083e083d083c083c,0xe410851085108500e40084e084e084d084b084b084a08490e3f084808470e3e,0xe4a0e490e480e470e470e460e450e4508580e440e440e430854085408530e42,0xe550e540e540e530e520e520e510e510e500e4f0e4f0e4e0e4e0e4d0e4c0e4b,0xe5f0e5e0e5e0e5e0e5d0e5b0e5c0e5b0e5a0e590e590e580e580e570e570e56,0xe690e680e670e670e670e660e660e650e650e630e640e630e620e610e610e60,0xe730e720e710e710e700e6f0e6f0e6e0e6d0e6d0e6c0e6c0e6c0e6b0e6a0e6a,0xe7e0e7d0e7c0e7b0e7b0e7a0e790e790e780e780e770e760e760e750e740e74,0x89f089f089f089e0e840e830e820e820e810e810e8108990e800e7f0e7f0e7f,0xe8808a608a608a608a508a50e8708a508a40e860e850e850e8508a208a208a2,0xe900e8f0e8f0e8e0e8e0e8d0e8d0e8d0e8c0e8c0e8b0e8a0e890e890e890e88,0xe970e970e970e960e950e950e950e950e940e930e920e920e910e900e900e90,0xea00ea00ea00e9f0e9e0e9e0e9e0e9d0e9d0e9b0e9c0e9b0e9a0e990e980e98,0xeaa0eaa0eaa0ea90ea80ea70ea70ea60ea60ea50ea40ea30ea30ea20ea10ea1,0xeb40eb40eb40eb308c80eb20eb10eb10eb00eb00eaf0eae0ead0eac0eab0eab,0xebe08d60ebd0ebc08d40ebb0eba0eba08d20eb90eb808ce0eb70eb60eb60eb5,0xec408e108e10ec308df0ec208de0ec10ec108dc0ec008da08d90ebf08d80ebe,0x8ef08ee08ee08ed08ec08ea08ea08e908e80ec608e708e608e508e40ec508e3,0x8fd08fc08fb08fa08f908f908f808f708f608f508f508f408f308f208f108f0,0x90b090a0909090809070ec7090609050904090309020901090008ff08fe08fe,0x9170916091609150915091409130912091109100910090f090e090d090c090c,0x9240ecb0ecb09220eca092109210ec9091f091d091d091c091b091a0ec80918,0xed0092e0ecf092c092c0ece0ece092a092a0ecd092809280926092609250ecc,0xed70ed70ed60ed50ed50ed40ed4093309330ed30ed30ed20ed209300ed10ed0,0xedd0edd0edd0edc0edc0edb0edb0edb0edb0eda0eda0ed90ed90ed80ed80ed8,0xee40ee30ee30ee30ee20ee10ee10ee10ee10ee00edf0edf0edf0ede0ede0ede,0xeea0ee90ee80ee80ee80ee80ee80ee70ee60ee60ee60ee60ee50ee40ee40ee4,0x95009500950094f094f094f094e094e094e094e094d094d094d094c0ee90eea,0xeee0eed0eed0eed04bc04bc04bc0eec0eec0eeb0eeb0eeb0951095109510951,0xef50ef40ef40ef30ef20ef20ef10ef10ef00ef00ef00ef00eef0eef0c3d0eee,0xefd0c4e0efc0efc0efb0efb0efa0efa0ef90ef90ef90ef80ef70ef70ef60ef5,0xf080f070f070f060f050f050f050f040f030f020f020f010f000eff0c510efe,0xc650f120f120f120f110f100f0f0f0e0f0e0f0d0f0c0f0c0f0b0f0a0f090f09,0xf140c6e0c6e0f130f130c6c0c6c0c6b0c6a0c6a0c6a0c690c680c680c660c66,0xf1e0f1d0f1d0f1c0f1b0f1b0f1a0f1a0f190f180f180f170f160f160c700f15,0x503098d0f240c800c7f0f230f230f22098a098a09890f210f210f200f200f1f,0x50c0c84050b050a050a0c8305080507050705060c820c82098e0503]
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

def localPhase4 : Phase := ⟨293,36,960,64⟩
def refs4 : Array ℕ := #[0xf29009e009f009f00a000a100a100a200a30f280f2800a60f270f270f260f25,0xf2f0f2e0f2e0f2d0f2d00950f2c0f2c00970f2b0f2b009a0f2a009c009c0f29,0xf3800870f370f37008a0f36008b0f350f340f330f32008e0f31009000900f30,0xf400f400f3f0f3f0f3e0f3d053c053c0f3c0f3b0f3b0f3a0f3a0f390f390541,0xf470f470f460f460f450f450f450f440f440f430f4305320f42053405340f41,0xf510f500f500f4f0f4e0f4d0f4d0f4c0f4b0f4a0f4a05290f490f480f48052b,0xf5b0f5a0f5a0f590f590f580f570f570f560f560f550f550f540f530f520f52,0xf620f610f600f600f600f600f5f0f5f0f5e0f5e0f5e0f5d0f5d0f5c0f5c0f5b,0xf660f660f650f650f660f650f650f650f650f630f630f640f640f630f630f62,0xf630f630f650f650f650f650f650f650f650f650f650f660f660f660f660f66,0xf690f690f690f680f680f680f680f680f670f610f610f610f610f610f610f63,0xf700f6f0f6f0f6e0f6d0f6d0f6d0f6b0f6b0f6c0f6b0f6a0f6a0f6a0f6a0f69,0xf7a0f790f790f780f780f770f760f750f740f740f740f730f730f720f720f71,0xf860f850f840f830f830f820f820f810f810f800f7f0f7e0f7d0f7d0f7c0f7b,0xf940f940f930f920f910f900f8f0f8e0f8e0f8d0f8c0f8b0f8a0f890f880f87,0xfa10fa00f9f0f9e0f9e0f9d0f9d0f9c0f9b0f9a0f990f980f970f960f960f95,0xfac0fac0fab0faa0fa90fa80fa80fa70fa60fa60fa50fa40fa40fa30fa30fa2,0xfb90fb80fb70fb60fb60fb50fb40fb30fb20fb10fb10fb00faf0faf0fae0fad,0xfc40fc30fc20fc20fc10fc00fc00fbf0fbe0fbd0fbd0fbd0fbc0fbb0fbb0fba,0xfcf0fce0fce0fcd0fcd0fcc0fcb0fcb0fca0fc90fc80fc70fc60fc50fc50fc4,0xfdb0fda0fd90fd80fd70fd60fd60fd50fd50fd40fd30fd30fd20fd10fd10fd0,0xfe50fe40fe40fe30fe30fe20fe20fe10fe00fe00fdf0fde0fdd0fdc0fdc0fdb,0xff00fef0fee0fee0fed0fed0fec0fec0feb0feb0fea0fe90fe80fe70fe60fe6,0xffa0ffa0ff90ff90ff90ff80ff80ff70ff70ff60ff50ff40ff30ff20ff10ff1,0x1005100510041003100110021001100010000fff0ffe0ffe0ffd0ffc0ffc0ffb,0x100e100e100d100d100c100b100b100a10091009100810081008100710071006,0x1017101610151014101410131013101210121012101110111010100f100f100e,0x101c101c101b101b101b101b101a101a101a101a101910191019101810181017,0x1021102110201020101f101f101f101f101f101e101e101e101d101d101c101c,0x1027102710261026102610261025102410251024102310231023102310221021,0x102e102e102e102d102d102d102c102c102a102b102a10291029102910281027,0x10351035103510341033103310331032103210311031103010301030102f102f,0x104110401040103f103f103e103d103c103b103a103a10391038103810371036,0x1050104f104e104d104c104b104a104910481048104710461045104410431042,0x105b105b105a105a105910581058105710561056105510541053105210521051,0x106910691068106710661065106410641063106210611060105f105e105d105c,0x107710761075107410731072107110711070106f106f106e106d106c106b106a,0x1084108310831082108210811080107f107e107d107c107b107a107910791078,0x10911090108f108f108e108d108d108c108c108b108a10891088108710861085,0x109c109c109b109b109a10991099109810971096109510951094109310921091,0x10a710a610a610a510a410a310a210a110a110a010a0109f109f109e109e109d,0x10b210b210b010b110b010af10ae10ad10ac10ab10aa10a910a910a810a810a8,0x10ba10ba10b910b910b910b810b710b710b610b610b610b510b510b410b310b3,0x10c210c110c110c110c010bf10be10be10bd10bd10bc10bc10bb10bb10bb10ba,0x10c910c810c810c710c710c710c610c610c610c510c410c410c410c310c310c2,0x10d010d010cf10cf10cf10ce10ce10cd10cd10cd10cd10cc10cc10cb10ca10ca,0x10d810d810d710d710d610d610d510d410d310d310d210d210d110d110d110d0,0x10e110e010e010df10df10de10de10dd10dd10dd10dc10db10da10da10da10d9,0x10ea10e910e910e810e610e710e610e510e510e510e410e310e310e210e110e1,0x10f310f310f210f110f010f010f010ef10ef10ee10ed10ec10eb10eb10eb10ea,0x10fb10fb10fa10fa10f910f910f810f810f710f710f610f610f510f510f410f4,0x110511051104110411031102110211011101110010ff10fe10fd10fd10fd10fc,0x11101110110f110f110e110d110d110c110b110b110a110a1109110811071106,0x111d111c111c111b111a111a1119111811171116111511141113111211121111,0x112b112b112a11291128112711261125112411231123112211211120111f111e,0x1138113711361135113411341133113211311130112f112f112e112d112d112c,0x11471146114511441143114211411140113f113e113d113d113c113b113a1139,0x1156115511541153115211511150114f114e114d114c114b114a114911481148,0x1166116511641163116211611160115f115e115d115c115b115a115911581157,0x11711170116f116f116e116d116d116c116c116b116a11691168116711671166,0x117c117b117b117b117a117a1179117911781177117711761175117411731172,0x11851186118511841183118311831182118111811180117f117e117d117d117d,0x118b118b118b118b118b118a1189118911891189118811881188118711871185,0x11901190119011901190118f118f118f118f118f118f118e118d118c118b118b,0x1195119411941193119211921192119211921191119111911191119111911190,0x119c119b119b119b119a119a1199119811981198119711961196119511951195,0x11a511a511a411a311a211a111a111a011a0119f119f119e119d119d119c119c,0x757075607560755075407540753075207510751075011a711a6074d074d11a5,0x2ae02ad076302ac02ac07610760075f075e075d075c075b075b075a07590758,0x11b011af11af11ae11ad11ad11ac11ab11aa11a902b202b202b111a802af02ae,0x11bc11bb11bb11ba11b911b811b711b611b511b511b511b411b311b211b111b0,0x78b11c711c611c511c411c411c311c211c211c102f411c011bf11be11be11bd,0x11d011cf11cf11ce11cd11cd11cc11cb11ca11ca11c911c911c807890789078a,0x11db11da11d911d811d711d611d611d511d511d411d011d311d211d111d111d1,0x11e911e811e711e611e511e411e311e211e211e111e011df11de11dd11dd11dc,0x11f511f411f311f211f111f111f011ef11ee11ed11ed11ec11eb11eb11ea11ea,0x12011200120011ff11fe11fd11fc11fb11fa11f911f911f811f711f711f611f6,0x120d120d120c120b120a12091208120712061206120512051204120412031202,0x1218121712171216121512141213121212121211121112111210120f120e120e,0x122312231222122112201220121f121e121e121d121d121c121b121b121a1219,0x122b122b122b122a122a12291228122712271226122612251224122412241223,0x12321232123112311230123012301230122f122e122e122e122d122d122c122c,0x1235123512351235123512351234123312331233123312331233123312331232,0x123c123b123a123a123a12391239123812381238123612381237123612361235,0x12431242124212421241124112401240123f123e123e123e123d123d123c123c,0x124c124c124c124b124a12491249124812471247124612451245124512441243,0x12581257125612551254125312531252125212511250124f124f124e124d124d,0x126312621262126112611260125f125e125e125d125d125c125b125a125a1259,0x1270126f126e126d126c126c126b126a12691268126712661265126512641264,0x127d127c127b127a127912791278127712761275127512741273127312721271,0x128b128a12891288128712861285128412831283128212811280127f127f127e,0x1296129512951294129312921292129112901290128f128e128e128d128c128c,0x12a312a212a112a0129f129e129e129d129c129b129a12991299129812971297,0x12af12ae12ad12ac12ac12ab12aa12aa12a912a812a812a712a612a512a412a4,0x12b912b812b812b712b612b612b512b512b412b312b312b212b212b112b012b0,0x12c312c212c212c212c112c012c012bf12be12bd12bc12bb12bb12ba12ba12b9,0x12ce12ce12cd12cd12cc12cb12cb12ca12ca12c912c812c712c612c512c512c4,0x12d912d812d812d712d712d612d512d512d412d312d212d212d112d012cf12cf,0x12e312e212e112e012e012e012df12de12de12dd12dc12dc12db12db12da12d9,0x12ec12eb12ea12e912e812e812e812e712e712e612e612e512e412e412e412e3,0x12f212f212f112f012f012f012ef12ef12ee12ee12ee12ed12ed12ed12ec12ec,0x12f812f812f712f612f612f612f612f512f512f512f512f412f412f312f312f3,0x12fd12fd12fc12fb12fb12fb12fb12fb12fa12fa12fa12fa12f912f912f912f9,0x13041304130313021302130213021301130113001300130012ff12ff12fe12fe,0x130c130b130b130a130913091309130813081307130713061306130613051305,0x1317131713171316131513141313131313121312131113111310130f130e130d,0x132313221322132113201320131f131f131e131d131d131c131b131a13191318,0x132e132d132d132c132b132b132a13291329132808dc13271326132513241323,0x133a1339133913381337133608ea1335133408e813331332133113301330132f,0x1347134608fb1345134408f913431342134113401340133f133e133d133c133b,0x90b090a09080908090713501350134f134e134d134c134b134a134913481348,0x917135a135a13591359135813571356135513541354135313521351090c090c,0x135e135d135d135c135c135b09210920091f091e091d091c091b091a091a0918,0x92f092e092e092d092c092b092b092a092a09291362136213611360135f135f,0x93809381368093609361367136713661365136409321363136309300930092f,0x1369093e093e093d093d093c093c093c093c093b093b093a093a093909390939,0x944094309430943094309420942094209420941094109410941136a093f136a,0x949094809480947094709470947094609460946094609460946094509450944,0x94e094e094e094d094d094d094c094c094c094b094b094b094b094a09480949,0x4bb04bb04bb09530953095309520951095009500950094f094f094f094f094e,0x95c095c095c095b095b095a04c20959095804c004c004bf04bf04be04bc04bc,0x4ce04ce096409630962096109610961096009600960095f095f095e095e095d,0x4d804d704d704d604d504d504d504d404d404d304d204d204d104d004d004ce,0x4e204e104e10976097504de04de04dd04dd04dc04dc04db04da04da04d904d9,0x4ed04ec04ec04eb04eb04ea04ea04e904e804e704e704e604e504e504e404e3,0x4f804f704f704f604f504f504f404f404f304f204f104f004ef04ef04ee04ee,0x136d05020502136c136b04ff04ff04fe04fd04fd04fc04fb04fb04fa04fa04f9,0xf250f25137513751374137313731372137113701370136f136e136e0504136d]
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

def localPhase5 : Phase := ⟨329,37,960,64⟩
def refs5 : Array ℕ := #[0xf29009e009f009f137800a100a1137700a30f280f2813760f270f270f260f25,0x137f0f2e0f2e137e0f2d137d137c0f2c137b0f2b0f2b137a0f2a137913790f29,0x13850f381384138413830f360f3613820f340f340f320f321381138013800f30,0x138d0f40138c138c138b138a0f3d0f3d0f3c1389138913881388138713871386,0x13940f4713931393139213920f4513910f4413901390138f138e0f420f420f41,0xf5213990f500f5013980f4e0f4e0f4c0f4c13970f4a0f4a1396139513950f48,0xf5c0f5a0f5a0f5a0f5a0f580f580f580f560f560f560f560f540f54139a0f52,0xf640f610f600f600f600f600f600f5f0f5e0f5e0f5e0f5e0f5e0f5c0f5c0f5c,0xf650f650f650f650f650f650f650f650f650f630f630f640f640f630f630f64,0xf610f61139b0f650f650f650f650f650f650f650f650f650f650f650f650f65,0x139e139e0f69139d139d139d139d0f680f68139c139c139c0f610f610f610f61,0x13a30f700f7013a20f6e0f6e0f6e13a013a013a113a0139f139f139f0f6a139e,0x13ab0f7a0f7a13aa13a913a80f7713a70f750f750f7513a613a513a40f720f72,0xf8713b413b313b213b213b113b113b013af13ae0f8013ad0f7e0f7e13ac0f7c,0x13be13be13bd0f9313bc0f9113bb13ba13b913b80f8d13b70f8b13b613b613b5,0x13c713c60f9f13c50f9e13c413c413c313c20f9a0f9a13c10f9813c013c013bf,0x13cd0fac0fab0fab0fa913cc13cc0fa713cb13cb0fa513ca13ca13c913c913c8,0xfb90fb80fb70fb60fb613d20fb40fb313d113d00fb10fb013cf0faf0fae13ce,0x13d30fc30fc20fc20fc10fc00fc00fbf0fbe0fbd0fbd0fbd0fbc0fbb0fbb0fba,0x13d913d813d813d713d713d613d513d513d40fc90fc80fc70fc60fc50fc513d3,0x13e413e313e213e213e113e013e013df13df13de13dd13dd13dc13db13db13da,0x13ed13ec13ec13eb13eb13ea13ea13e913e813e813e713e713e613e513e513e4,0x13f913f913f813f813f713f713f613f513f413f413f313f213f113f013ef13ee,0x1403140314021402140214011401140013ff13fe13fd13fc13fb13fa13fa13fa,0x140f140f140e140d140c140b140a140914081407140614060fff140514051404,0x1417141714161415141414131413141314121412141214111411141014101410,0x141c1019141b141b1017141a141a141914191419101310131013141814181418,0x141e141e141d141d141d141d101c101c101c101c101b101b101b101a101a141c,0x1423142314231423142214221422142114211421142114211420141f141e141e,0x1428142814271427142714271426142614261426142514251425142514241423,0x102e142e142e142d142d142d142c142c102b142b142b142a142a142a14291428,0x10351035103514321033103310331431143110311031143014301430142f142f,0x104110401040103f103f103d103d103c103a103a103a14341038103810371433,0x1050104f104e104c104c104a104a104910481048104710461045104410431042,0x105b105b105a105a105910581058105710561056105510541054105210521051,0x106910691068106710661065106410641063106210611060105f105e105d105c,0x107710761075107410731072107110711070106f106f106e106d106c106b106a,0x1437108310831082108210811080107f107e107d107c1436107a107910791435,0x143e1090108f143d108e143c143c108c143b108b108a143a1088143914381085,0x1446144614451445109a144414441097109714431442144214411440143f1091,0x1450144f144f144e144e144d144c144b144b144a144a14491449144814481447,0x1458145814571457145714561456145514551454145314521452145114511451,0x14601460145f145f145f145e145d145d145c145c145c145b145b145a14591459,0x1468146814671467146614661465146514641464146314631462146214621461,0x146f146e146d146d146c146c146c146c10c8146b146a14691469146914691468,0x10d310d2147314731472147214721471147110cf10cf10cf10ce10ce1470146f,0x1479147914791479147814781477147714761475147514751474147410d310d3,0x14811480147f147f147f147e147e147e147d147d147c147b147b147b147a147a,0x148c148b148b148a148814891488148714861486148514851484148314821481,0x1494149414941493149214921492149114911490148f148f148e148e148e148d,0x149c149c149b149b149a149a1499149914981498149714971496149614951495,0x14a614a614a514a514a414a314a314a214a214a114a0149f149e149e149e149d,0x1110111014ae14ae14ad110d110d14ac14ab14ab14aa14aa110914a914a814a7,0x14b4111c111c14b3111a111a111911171117111614b214b1111314b014b014af,0x14b6112b112a112911281127112611251124112311231122112114b5111f111e,0x113811371136113511341134113311321131113014b7112f112e112d112d112c,0x1147114614bb11441143114211421140113f14ba14b9113d113c14b8113a1139,0x1156115511551153115211511151114f14bd114d14bc114b114a114911491148,0x1166116511641163116211611160115f115e115d115c115b115a115911581157,0x11711170116f116f116e116d116d116c116c116b116a11691168116711671166,0x117c117b117b117b117a117a1179117911781177117711761175117411731172,0x11851186118511841183118311831182118111811180117f117e117d117d117d,0x14c014c014c014c014c014bf14be14be14be14be118711871187118711871185,0x1191119111911191119111911190119011901190119014c2118d14c114c014c0,0x11961196119514c314c314c31193119311931193119311921192119211921192,0x119d14c814c814c714c714c714c614c611991199119914c514c414c414c41196,0x14d214d114d114d014cf14ce14cd14cd11a114cc14cc14cb14ca14ca14c914c9,0xdc20dc10dc10dc00dbf0dbe0dbe0dbd0dbc0dbc0dbb0dbb0db90db90db914d2,0xb0b0b0a0dcb0b080b080dc90dc90dc80dc80dc70dc60dc50dc40dc40dc30dc3,0x14db14da14d914d814d714d614d514d514d414d414d30b100b0f0b0d0b0d0b0c,0x14e711bc11bc14e614e514e414e314e214e114e014e014df14de14dd14dc14db,0x14f111c711c611c514f014f014ef14ee11c214ed14ec14eb14ea14e914e914e8,0x14f614f514f514f411cd11cd11cc11cb11ca11ca11c911c911c814f314f314f2,0x11db11da14f914f811d711d611d611d511d511d411d011d311d211d111d114f7,0x150011e811e814ff14fe11e414fd14fc14fc11e111e011e014fb14fa11dd11dc,0x150b150a1509150815071507150611f01505150411ed1503150211eb15011501,0x15171516151515151514151315121511151115101510150f150e150e150d150c,0x152215221521152115201520151f151e151d151d151c151b151a151915181518,0x152c152b152a152a152915291528152715271526152615251524152315231523,0x15371537153615351534153415331533121f1532153215311530152f152e152d,0x153d153c153c153c153c153a153b153a12291228122815391539153912251538,0x12331233154015401540123112311231153f153f153f122f122f122f153e153e,0x1542154215421542154215421541154112341234123412341234123412341234,0x123c123b123a123a123a12391239123812381238123612381238123612361542,0x12431242124212421241124112401240123f123e123e123e123d123d123c123c,0x124c124c124c124b124a12491249124812471247124612451245124512441243,0x12581257125612551254125312531252125212511250124f124f124e124d124d,0x154512621262126112611260125f1544125e1543125d125c125b125a125a1259,0x1271126f126f126d154a126c1549126a126a1268154812661547126515461264,0x154e127c127b127a154d1279127812771277127512751274154c1273154b1271,0x128b128a12891288128712861551128415501283154f12811281127f127f127e,0x1296129512951294129312921292129112901290128f128e128e128d128c128c,0x155512a212a112a01554129e129e129d129b129b129a12991553129812971552,0x155e155d155c155b155b155a1559155912a915581558155712a512a512a41556,0x156915681568156715661566156515651564156315631562156215611560155f,0x15731572157215721571157015701570156f156e156d156c156c156b156b156a,0x157d157c157b157b157b157a157a157915791577157815771576157515751574,0x1586158515851585158415831583158215811581158015801580157f157e157e,0x159215911590158f158f158e158d158d158c158c158b158a158a158915881587,0x12ee12ee08a01598159715961596159615951595159512e81594159315931593,0x159b12f4159a159a159915991599159912f112f112f012f012f012ef12ef12ef,0x15a315a215a115a015a0159f159f159f159e159e159e159d159c159c159c159b,0x15aa15aa15a915a815a715a715a715a715a615a515a515a515a415a315a315a3,0x15b215b215b115b015af15af15af15ae15ae15ad15ad15ad15ac15ac15ab15ab,0x15bb15ba15ba15b915b815b715b715b615b615b515b515b415b415b415b315b3,0x15c515c515c515c4131415c315c215c215c115c115c015bf15be15be15bd15bc,0x15cf132215ce15cd132015cc15cb15cb131e15ca15ca131b15c915c815c715c6,0x15d5132d132d15d4132b15d3132a15d215d2132815d11327132615d0132415cf,0x133a133913391338133715d708ea133513340ec6133313321331133015d6132f,0x1347134608fb1345134408f913431342134113401340133f133e133d133c133b,0x90b090a09080908090715d81350134f134e134d134c134b134a134913481348,0x917135a135a13591359135813571356135513541354135313521351090c090c,0x135e15db15db135c15da135b09210ec9091f091d091d091c091b091a15d90918,0xed0092e0ecf092c092c0ece0ece092a092a0ecd1362136213601360135f15dc,0xed70ed709360ed50ed515df15df1365136515de0ed315dd15dd09300ed10ed0,0x15e00edd0edd0edc0edc0edb0edb0edb0edb0eda0eda0ed90ed90ed80ed80ed8,0xee40ee30ee30ee30ee20ee10ee10ee10ee10ee00ee00ee00ee015e10ede15e1,0xeea0ee90ee80ee80ee80ee80ee80ee70ee60ee60ee60ee60ee50ee40ee40ee4,0x95009500950094f094f094f094e094e094e094e094d094d094d094c0ee90eea,0xc3d0eed0eed0eed04bc04bc04bc0eec0eec0eeb0eeb0eeb0951095109510951,0xef50ef40ef40ef30ef20ef20c410ef10ef00c400c400c400c3f0c3f0c3d0c3d,0xc4e0c4e0efc0efc0efb0efb0efa0efa0ef90ef90ef90ef80ef70ef70ef60ef5,0xc5a0c590c590c580c570c570c570c560c550c540c540c530c520c510c510c4f,0xc650c640c640f120f110c620c610c600c600c5f0c5e0c5e0c5d0c5c0c5b0c5b,0xc6f0c6e0c6e0c6d0c6d0c6c0c6c0c6b0c6a0c6a0c6a0c690c680c680c670c66,0xc790c780c780c770c760c760c750c750c740c730c730c720c710c710c700c70,0x136d05020c8115e315e20c7e0c7e0c7d04fd04fd04fc0c7c0c7c0c7b0c7b0c7a,0xf250f25137515e613741373137315e5137113701370136f15e415e40504136d]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((960:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((329:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((928:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((928:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((928:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((928:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((928:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((928:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hR2_g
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
  · have hR0_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((329:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1_p hR0_g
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
