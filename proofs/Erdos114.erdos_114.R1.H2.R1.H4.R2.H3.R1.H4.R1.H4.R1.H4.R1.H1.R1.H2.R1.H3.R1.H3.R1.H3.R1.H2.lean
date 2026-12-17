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
  | 0 => #[0x3f3d00,0x403d00,0x100010403d01,0x3a003a413d02,0x410040413d03,0x480047413d04,0x5e005e423d05,0x650064423d06,0x780077433d07,0x7f007d433d08,0x890087443d08,0x8f008d443d09,0x960093443d0a,0x9e009c453d0a,0xa500a2453d0b,0xb300af463d0c,0xb900b5463d0d,0xc000bb463d0e,0xc600c2473d0e,0xcd00c8473d0f,0xd900d4483d10,0xe000da483d11,0xec00e5493d12,0xf800f04a3d13,0xfe00f64a3d14,0x10a01014b3d15,0x11001064b3d16,0x115010b4c3d16,0x11b01114c3d17,0x126011b4d3d18,0x12d01204d3d19,0x13101244e3d19,0x137012a4e3d1a,0x14201334f3d1b,0x14c013d503d1c,0x1530142503d1d,0x1570146513d1d,0x15d014b513d1e,0x161014f523e1e,0x1680155523e1f,0x171015c533d20,0x1780162533e21,0x17c0166543e21,0x181016a543d22,0x185016d553d22,0x18c0173553e23,0x196017b563e24,0x195017a563d24,0x19f0183573e25,0x1a9018b583e26,0x1af0190583e27,0x1b20193593e27,0x1b90198593e28,0x1c2019f5a3e29,0x1c501a25b3e29,0x1cc01a65b3e2a,0x1d501ae5c3e2b,0x1db01b25c3e2c,0x1de01b55d3e2c,0x1e501b95d3e2d,0x1e701bc5e3e2d,0x1f101c25f3e2e,0x1f701c65f3e2f,0x1fa01c9603e2f]
  | 1 => #[0x20001cd603e30,0x20301cf613e30,0x20901d3613e31,0x21201da623e32,0x21b01e0633e33,0x22401e5643e34,0x22d01eb653e35,0x23601f1663e36,0x23d01f4663e37,0x23f01f6673e37,0x24601f9673e38,0x24801fb683e38,0x24f01fe683e39,0x2510200693e39,0x2570203693e3a,0x25a02056a3e3a,0x26002086a3e3b,0x26202096b3e3b,0x269020c6b3e3c,0x26b020e6c3e3c,0x27202106c3e3d,0x27a02146d3e3e,0x28102176d3e3f,0x27f02156c3e3f,0x27802136c3e3e,0x27602116b3e3e,0x275020e6b3d3e,0x26d020d6a3e3d,0x26c020a6a3d3d,0x26b020c693e3d,0x2630206693d3c,0x2620207683e3c,0x25a0202683d3b,0x2580200673d3b,0x25201fd673d3a,0x24f01fb663d3a,0x24601f6653d39,0x24401f5643d39,0x23d01f1643d38,0x23b01ef633d38,0x23401ec633d37,0x23201ea623d37,0x22b01e6623d36,0x22901e4613d36,0x22201e1613d35,0x22001df603d35,0x21701d95f3d34,0x21001d55f3d33,0x20e01d35e3d33,0x20701cf5e3d32,0x20401cc5d3d32,0x1fe01c85d3d31,0x1fb01c65c3d31,0x1f401c25c3d30,0x1f201bf5b3d30,0x1eb01bb5b3d2f,0x1e801b95a3d2f,0x1e201b45a3d2e,0x1df01b2593d2e,0x1d801ad593d2d,0x1cf01a6583d2c,0x1c5019f573d2b,0x1bc0197563d2a,0x1b2018f553d29]
  | 2 => #[0x1ab018b553d28,0x1a80188543d28,0x1a20183543d27,0x19e0180533d27,0x198017b533d26,0x1940178523d26,0x18e0172523d25,0x187016d523d24,0x184016a513d24,0x17d0165513d23,0x17a0161503d23,0x172015b503c22,0x16f01594f3d22,0x16901534f3d21,0x162014d4f3c20,0x15e01494e3c20,0x15801454e3d1f,0x15401414d3d1f,0x14d013b4d3c1e,0x14201314c3c1d,0x13b012c4c3c1c,0x13001224b3c1b,0x12a011c4b3c1a,0x12501184a3c1a,0x11f01124a3c19,0x1130108493c18,0x10c0102493c17,0x10100f7483c16,0xfa00f1483c15,0xf500ec473c15,0xee00e6473c14,0xe700e0473c13,0xe100da463c13,0xda00d4463c12,0xd300cd463c11,0xcd00c7453c11,0xc600c1453c10,0xbf00ba453c0f,0xb800b3443c0f,0xb100ad443c0e,0xaa00a6443c0d,0x9b0098433c0c,0x940091433c0b,0x8c008a433c0a,0x7b0079423c09,0x740072423c08,0x6c006b423c07,0x570056413c06,0x4f004f413c05,0x480047413c04,0x270027403b03,0x280027403c03,0x1c001c403c02,0xf000f403b01,0x403b00,0x3f3b00,0x3f3b01,0x3f3b02,0x3f3b03,0x3e3b04,0x3e3b05,0x3e3b06,0x1900183e3b07,0x2f002e3e3b08]
  | 3 => #[0x3f003d3e3b09,0x4d004b3e3b0a,0x5900563e3b0b,0x6500613e3b0c,0x6f006c3e3b0d,0x61005e3d3b0d,0x7a00763e3b0e,0x7800743d3b0f,0x84007f3e3b0f,0x8e00883e3b10,0x8d00883e3a10,0x9700913e3b11,0xa0009a3e3b12,0xa900a23e3a13,0xb200aa3e3a14,0xbb00b23e3a15,0xc400ba3e3a16,0xcc00c23e3a17,0xd500ca3e3a18,0xdc00d13f3a18,0xe400d83f3a19,0xec00df3f3a1a,0xf400e73f3a1b,0xfc00ee3f3a1c,0x10a00fa403a1d,0x1120101403a1e,0x11a0108403a1f,0x122010e403a20,0x1260113413a20,0x12e0119413a21,0x1360120413a22,0x141012a423a23,0x1490130423a24,0x148012f423924,0x1510137423a25,0x15c0140433a26,0x15b013f433926,0x1660149443927,0x16e014e443928,0x1790158453929,0x180015d45392a,0x18b016646392b,0x192016b46392c,0x195016f47392c,0x19d017447392d,0x1a7017c48392e,0x1b2018449392f,0x1b90189493930,0x1bc018c4a3930,0x1c301914a3931,0x1c601944b3931,0x1cd01984b3932,0x1cc01964b3832,0x1d6019e4c3833,0x1e001a54d3834,0x1ea01ab4e3835,0x1f401b24f3836,0x1f601b4503836,0x1fd01b8503837,0x20001bb513837,0x20701bf513838,0x20a01c1523838,0x21101c5523839,0x21301c7533839]
  | 4 => #[0x21d01cd54383a,0x21b01ca54373a,0x22601d255383b,0x22701d156373b,0x23001d657373c,0x23301d858373c,0x23a01db58373d,0x23c01dd59373d,0x23e01de5a373d,0x24801e35b373e,0x24a01e55c373e,0x24c01e65d373e,0x24b01e35d363e,0x25101e55d363f,0x25301e75e363f,0x25601e85f363f,0x25801ea60363f,0x25a01eb61363f,0x25d01ec62363f,0x25b01e962353f,0x25f01ee63363f,0x25d01ea63353f,0x25701e863353e,0x25901e964353e,0x25501e865353d,0x24e01e665353c,0x24d01e365343c,0x24601e065343b,0x24001de65343a,0x23a01dc653439,0x23401d9653438,0x22d01d7653437,0x22c01d4653337,0x22901d2643337,0x22301cf643336,0x21d01cd643335,0x21701ca643334,0x21401c8633334,0x20e01c5633333,0x20801c2633332,0x20601c0623332,0x1ff01bd623331,0x1f901ba623330,0x1f701b8613330,0x1f101b561332f,0x1ef01b361322f,0x1e701ad60322e,0x1e101aa60322d,0x1d801a45f322c,0x1d201a05f322b,0x1cf019e5e322b,0x1c9019a5e322a,0x1c301975e3229,0x1c001945d3229,0x1ba01905d3228,0x1b1018a5c3227,0x1b001885c3127,0x1aa01845c3126,0x1a701825b3126,0x1a1017e5b3125,0x19e017b5a3125,0x19801775a3124,0x18f0170593123,0x1860169583122]
  | 5 => #[0x1800164583121,0x17d0161573121,0x177015d573120,0x16d015556311f,0x168015156311e,0x167015056301e,0x15e014955311d,0x154014054301c,0x14e013c54301b,0x14a013853301b,0x145013453301a,0x13b012b523019,0x1310122513018,0x127011a503017,0x1210115503016,0x117010c4f3015,0x10d01024e3014,0x10c01024e2f14,0x10700fe4e3013,0xfc00f44d3012,0xf700ee4c2f12,0xf100ea4c2f11,0xe600df4b2f10,0xe100da4b2f0f,0xdb00d54a2f0f,0xd500d04a2f0e,0xc900c5492f0d,0xc400c0492f0c,0xbd00b9482f0c,0xb800b4482f0b,0xab00a8472f0a,0x9d009b462e09,0x980096462f08,0x8f008d452f08,0x8a0088452e07,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x570056422e04,0x510051422e03,0x3a0039412e02,0x380038412e01,0x402e00,0x3f2e00,0x3f2d00,0x3e2e01,0x3d2d02,0x3d2d03,0x3c2d03,0x3c2d04,0x3b2d05,0x3a2d06,0x3a2d07,0x392d08,0x382d09,0x382d0a,0x372d0a,0x372c0b,0x372c0c,0x362c0c,0x362c0d,0x352c0d,0x352c0e,0x352c0f]
  | 6 => #[0x342c10,0x332c11,0x332c12,0x322c13,0x322c14,0x312c15,0x312b15,0x312b16,0x302b17,0x302b18,0x2f2b19,0x2f00232f2b1a,0x3400272e2b1b,0x4f00402e2b1c,0x6100512e2a1d,0x6700562d2b1e,0x7600632d2a1f,0x7a00662c2a20,0x8900742c2a21,0x9700812c2a22,0x9b00832b2a23,0xa8008f2b2a24,0xb5009a2b2a25,0xc100a42b2a26,0xbe00a22b2926,0xc200a42a2927,0xce00ae2a2928,0xd900b72a2929,0xe400c02a292a,0xee00c92a292b,0xf800d12a292c,0xf600cf2a282c,0x10300d92a292d,0x10a00de2a282e,0x11400e62a282f,0x11d00ed2a2830,0x12700f42a2831,0x13000fb2a2832,0x13901022a2833,0x13700fe2a2733,0x14001052a2734,0x14501092b2734,0x14d010f2b2735,0x15601152b2736,0x15b01192c2736,0x163011f2c2737,0x16901212c2638,0x16d01242d2638,0x17601292d2639,0x18201322e263a,0x18e013a2f263b,0x18c01362f253b,0x19a014130263c,0x197013d30253c,0x19b014031253c,0x1a3014431253d,0x1a7014732253d,0x1a8014633243d,0x1b2014e33253e,0x1b3014c34243e,0x1b6014f35243e,0x1be015235243f,0x1c1015436243f,0x1c5015737243f]
  | 7 => #[0x1c8015938243f,0x1c5015438233f,0x1c9015639233f,0x1cc01593a233f,0x1cf015b3b233f,0x1d3015d3c233f,0x1d001583c223f,0x1d3015a3d223f,0x1d6015c3e223f,0x1d3015c3f223e,0x1d6015d40223e,0x1d9015f41223e,0x1d6015a41213e,0x1d2015942213d,0x1d5015b43213d,0x1cf015943213c,0x1d2015b44213c,0x1d5015c45213c,0x1d2015745203c,0x1cb015545203b,0x1ce015646203b,0x1c8015446203a,0x1cb015647203a,0x1c70156482039,0x1bf014f481f38,0x1c20150491f38,0x1bb014e491f37,0x1be01504a1f37,0x1b8014e4a1f36,0x1b5014e4b1f35,0x1af014c4b1f34,0x1ad01474b1e34,0x1aa01474c1e33,0x1a401454c1e32,0x1a101454d1e31,0x19b01434d1e30,0x19501414d1e2f,0x193013c4d1d2f,0x191013c4e1d2e,0x18b013b4e1d2d,0x18501384e1d2c,0x17f01364e1d2b,0x17901344e1d2a,0x172012e4e1c29,0x16c012b4e1c28,0x16601294e1c27,0x16101274e1c26,0x15b01244e1c25,0x15601224e1c24,0x150011f4e1c23,0x14f011b4e1b23,0x14901194e1b22,0x14401164e1b21,0x13a01104d1b20,0x135010d4d1b1f,0x12f010a4d1b1e,0x12a01074d1b1d,0x12401044d1b1c,0x12301024d1a1c,0x11900fb4c1a1b,0x11400f74c1a1a,0x10f00f44c1a19,0x10400ec4b1a18,0xff00e94b1a17]
  | 8 => #[0xfe00e74b1917,0xfa00e54b1a16,0xf500e24b1a15,0xef00db4a1915,0xe900d84a1914,0xe400d44a1913,0xd900cb491912,0xd400c7491911,0xc900be481910,0xc400ba48190f,0xc300b948180f,0xbe00b548180e,0xb700ae47180e,0xb200aa47180d,0xad00a747180c,0xa6009f46180c,0xa1009b46180b,0x93008f45180a,0x8f008b451809,0x80007d441808,0x7b0079441807,0x7b0078441707,0x6b0069431706,0x660065431705,0x540053421704,0x50004f421703,0x3d003c411703,0x380038411702,0x380038411701,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3d1603,0x3c1604,0x3b1604,0x3b1505,0x3b1606,0x3a1607,0x391507,0x391508,0x381509,0x37150a,0x37150b,0x36150c,0x35150d,0x35140d,0x34140e,0x34140f,0x33140f,0x331410,0x321411,0x311412,0x301413,0x301414,0x2f1415,0x2f1315,0x2e1316,0x2e1317,0x2d1317,0x2c1318]
  | 9 => #[0x2c1319,0x2b131a,0x2a131b,0x2a131c,0x29131c,0x29121c,0x29121d,0x28121e,0x27121f,0x271220,0x261220,0x261221,0x251121,0x251222,0x251223,0x241123,0x241124,0x231124,0x231125,0x221125,0x221126,0x211127,0x211128,0x201028,0x201029,0x1f102a,0x1f102b,0x1e102b,0x1e102c,0x1d102c,0x1d102d,0x1c102e,0x1c0f2e,0x1c0f2f,0x1b0f2f,0x1b0f30,0x1a0f30,0x1a0f31,0x190f31,0x190e31,0x190f32,0x190f33,0x180e33,0x180e34,0x170e34,0x170e35,0x160e36,0x160d36,0x160d37,0x150d37,0x150d38,0x140d38,0x120001140d39,0x410010140d3a,0x190002140c3a,0x130c3a,0x260005130c3b,0x490012130c3c,0x240004130b3c,0x480010130b3d,0x5f001a130b3e,0x43000d130a3e,0x560015140a3e,0x6a001e140a3f]
  | 10 => #[0x4f001014093f,0x770025150a3f,0x60001815093f,0x6e001e16093f,0x62001717083f,0x70001d18083f,0x7c002319083f,0x6e001d19083e,0x51000f19073e,0x6100161a073e,0x6e001b1b073e,0x6d001b1c073d,0x4e000e1c063d,0x5e00131d063d,0x4d000e1d063c,0x5e00141e063c,0x6b00191f063c,0x5d00141f063b,0x6b001920063b,0x4a000c20053b,0x5a001121053b,0x4a000c21053a,0x5b001222053a,0x4b000d220539,0x5c0012230539,0x450009240439,0x310005240438,0x350006250437,0x4a000c260437,0x4d000d270436,0x50000e280435,0x180001290334,0x3800062a0334,0x2300022a0333,0x3e00082b0333,0x2c00042b0332,0x3400062c0331,0x2c0231,0x3b00082d0330,0x2d0230,0x2e022f,0x1200002f022f,0x2f022e,0x30022d,0x1e000231022c,0x31012c,0x31012b,0x32012b,0x32012a,0x330129,0x340128,0x340028,0x340127,0x350126,0x350026,0x350025,0x360025,0x360024,0x370024,0x370023,0x380022,0x380021,0x380020,0x390020]
  | 11 => #[0x39001f,0x3a001e,0x3a001d,0x3a001c,0x3b001c,0x3b001b,0x3b001a,0x3c0019,0x3c0018,0x3c0017,0x3d0017,0x3d0016,0x3d0015,0x3d0014,0x3e0013,0x3e0012,0x3e0011,0x3e0010,0x3f000f,0x3f000e,0x3f000d,0x3f000c,0x3f000b,0x3f000a,0x3f0009,0x400008,0x400007,0x400006,0x400005,0x400004,0x19000e400104,0x14000d400103,0x400002,0xe000b400102,0x80007400101,0x400100,0x3f0100,0x3f0101,0x3f0202,0x3f0203,0x3f0204,0x3e0204,0x3e0205,0x3e0206,0x3e0207,0x3e0308,0x3d0309,0x3d020a,0x3d030a,0x3d030b,0x3c030c,0x3c030d,0x3c030e,0x3b030f,0x3b040f,0x3b0410,0x3a0411,0x3a0412,0x3a0413,0x390414,0x390415,0x380415,0x380416,0x380417]
  | 12 => #[0x370517,0x370518,0x370519,0x360519,0x36051a,0x35051b,0x35051c,0x35061c,0x34061d,0x34061e,0x33061e,0x33061f,0x320620,0x320621,0x310621,0x310622,0x300622,0x300623,0x300723,0x2f0724,0x2400072f0725,0x2e0725,0x1b00042e0726,0xe00012d0727,0x30000c2c0828,0x2c000a2b0829,0x4300152b082a,0x2800082a082a,0x24000629082b,0x3f001129082c,0x21000528082c,0x3d001028082d,0x1d000427082d,0x52001c27092e,0x52001b26092f,0x3d001025092f,0x52001a250930,0x52001a240931,0x3e0010230931,0x650025230a32,0x55001c220a32,0x540019220933,0x660025220a33,0x57001c210a33,0x680025210a34,0x59001d200a34,0x5b001d1f0a35,0x5d001d1e0a36,0x6f00291e0b36,0x71002a1d0b37,0x74002b1c0b38,0x6600231b0b38,0x76002b1b0b39,0x6900241a0b39,0x79002c1a0b3a,0x7d0030190c3a,0x800031180c3b,0x74002a170c3b,0x840033170c3c,0x92003e170d3c,0x870037160d3c,0x7c002f150d3c,0x8b0038150d3d,0x800031140d3d]
  | 13 => #[0x8f0039140d3e,0x840033130d3e,0x92003e130e3e,0x880037120e3e,0x97003f120e3f,0x8c0039110e3f,0x9a0043110f3f,0x8f003c100f3f,0x9c004710103f,0x8c003d10103e,0x98004710113e,0x88003d10113d,0x9e004f11123d,0x93004511113d,0x8f004411123c,0x99004c12123c,0x89004212123b,0x94004b12133b,0x9e005313133b,0x8e004813133a,0x890045141339,0x770039141338,0x830042151338,0x7c003f151437,0x76003c161436,0x62002d161435,0x700038171435,0x5b0029171434,0x6a0035181434,0x540025181433,0x60002f181533,0x59002b191532,0x3d0017191531,0x5200271a1531,0x3300121a1530,0x4b00221b1530,0x3a00171b162f,0x1900051c152e,0x3000111c162e,0x1c162d,0x25000b1d162d,0x1d162c,0x1500041e162c,0x1e162b,0x1f162a,0x1f172a,0x201729,0x211728,0x221727,0x231726,0x231725,0x241725,0x251724,0x251824,0x251823,0x261822,0x271821,0x281820,0x28181f,0x29181f,0x29181e,0x2a181e,0x2a181d,0x2b191c]
  | 14 => #[0x2c191b,0x2c191a,0x2d191a,0x2d1919,0x2e1919,0x2e1918,0x2f1917,0x2f1a17,0x301a16,0x301915,0x311a15,0x311a14,0x321a14,0x321a13,0x331a12,0x341a11,0x341a10,0x351b10,0x351b0f,0x361b0e,0x361b0d,0x371b0d,0x371b0c,0x381b0c,0x381b0b,0x381b0a,0x391b0a,0x391b09,0x3a1b08,0x3a1c08,0x3b1c07,0x3b1c06,0x3c1c05,0x3c1c04,0x3d1c03,0x3d1c02,0x3e1c01,0x3f1c00,0x3f1d00,0x401d00,0xe000e401d01,0x390038411d02,0x3e003d411d03,0x440043411d04,0x550054421d04,0x5a0059421d05,0x60005e421d06,0x6c006b431d06,0x720070431e07,0x770075431e08,0x870084441e09,0x8d0089441e0a,0x92008e441e0b,0xa1009b451e0c,0xa600a0451e0d,0xac00a5451e0e,0xb200aa451e0f,0xb200aa451f0f,0xbf00b6461f10,0xc500bb461f11,0xcb00c0461f12,0xd100c5461f13,0xdd00cf471f14,0xe300d4471f15]
  | 15 => #[0xe900d8471f16,0xef00de472017,0xf600e3472018,0xfc00e7472019,0x10200ec47201a,0x10800f047201b,0x10d00f548201b,0x11300f948201c,0x11900fe48201d,0x11f010248201e,0x120010448211e,0x126010848211f,0x12c010c482120,0x12e010c472121,0x1340110472122,0x13b0115472123,0x1410119472124,0x147011d472125,0x149011f472225,0x14f0123472226,0x1560127472227,0x1520124462227,0x1580128462228,0x15f012c462229,0x165012f46222a,0x168013045222b,0x169013345232b,0x170013745232c,0x177013b45232d,0x173013844232d,0x17a013b44232e,0x180013f44232f,0x1840140432330,0x18a0143432331,0x18c0147432431,0x1900148422432,0x196014b422433,0x1930149412433,0x19a014c412434,0x197014a402434,0x19e014d402435,0x19a014a3f2435,0x1a1014e3f2436,0x1a301523f2536,0x1a601523e2537,0x1a4014e3e2437,0x1ad01563e2538,0x1aa01533d2538,0x1ad01543c2539,0x1aa01513b2539,0x1b101553b253a,0x1b301593b263a,0x1b001563a263a,0x1ad01523a253a,0x1b7015a3a263b,0x1b3015739263b,0x1b0015438263b,0x1b7015838263c,0x1b4015537263c,0x1b8015636263d,0x1b4015435263d,0x1b7015835273d,0x1bb015934273e,0x1b7015633273e]
  | 16 => #[0x1b4015432273e,0x1b8015531273f,0x1ba015931283f,0x1b7015630283f,0x1b301542f283f,0x1b001512e283f,0x1ac014e2d283f,0x1a8014b2c283f,0x1ab014f2c293f,0x1a501482b283f,0x1a7014c2b293f,0x1a301492a293f,0x1a0014629293f,0x197014129293e,0x193013e28293e,0x192013e272a3e,0x1850136262a3d,0x1810132252a3d,0x178012c252a3c,0x1740129242a3c,0x177012c242b3c,0x16e0126242b3b,0x16b0123242a3b,0x1690122232b3b,0x160011c232b3a,0x1560115232b39,0x1520111222b39,0x148010a222b38,0x14b010e222c38,0x1410106222c37,0x13700ff222c36,0x12d00f7222c35,0x12300f0222c34,0x11900e8222c33,0x10e00df222c32,0x11000e2222d32,0x10600da222d31,0xfb00d1222d30,0xef00c7222d2f,0xe400be222d2e,0xea00c4232d2e,0xdf00ba232d2d,0xd300b0232d2c,0xd500b3232e2c,0xc800a8232e2b,0xce00ac242d2b,0xc300a4242e2a,0xb60099242e29,0xa8008d242e28,0xb10095252e28,0xa30089252e27,0x94007b252e26,0x9e0085262e26,0x8f0077262e25,0x7e0068262e24,0x7b0067272f23,0x650052272e22,0x680055272f22,0x630050282f21,0x4b003a282f20,0x5d004b292f20,0x440034292f1f,0x3d002e2a2f1e,0x2a2f1d]
  | 17 => #[0x2b2f1c,0x2b2f1b,0x2c2f1a,0x2c301a,0x2c3019,0x2d2f18,0x2d3018,0x2e3017,0x2f3016,0x2f3015,0x303014,0x303013,0x313013,0x313012,0x323011,0x323010,0x33310f,0x34310f,0x34300e,0x34310d,0x35310d,0x36310c,0x36310b,0x37310a,0x383109,0x383108,0x393107,0x3a3107,0x3a3106,0x3a3105,0x3b3105,0x3c3104,0x3c3103,0x3c3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0x380038413201,0x3a003a413202,0x520051423203,0x650064433204,0x6a0069433205,0x760075443205,0x7b007a443206,0x850084453306,0x8b0089453307,0x990097463308,0x9e009c463309,0xa600a4473309,0xac00a947330a,0xb900b548330b,0xbe00ba48330c,0xcb00c649330d,0xd600d14a330e,0xdc00d64a330f,0xe200dc4b330f,0xed00e74c3310,0xf300ec4c3311,0xfe00f64d3312,0x10300fb4d3313,0x10801004e3313]
  | 18 => #[0x10e01054e3414,0x119010e4f3415,0x1230118503416,0x129011d503417,0x1330126513418,0x139012a513419,0x13d012e523419,0x143013352341a,0x14d013c53341b,0x157014454341c,0x15c014954341d,0x162014d54341e,0x166015155341e,0x16d015655351f,0x170015a56351f,0x175015d563420,0x176015e563520,0x1800166573521,0x186016b573522,0x18c016f573523,0x18f0172583523,0x1950177583524,0x198017a593524,0x19e017e593525,0x1a40182593526,0x1ae01895a3527,0x1b4018d5a3528,0x1bd01945b3529,0x1c4019a5b362a,0x1cc019f5c352b,0x1cd01a15c362b,0x1d301a55c362c,0x1da01a85c362d,0x1dd01ab5d362d,0x1e301af5d362e,0x1e901b25d362f,0x1ef01b65d3630,0x1f201b85e3630,0x1f801bc5e3631,0x1ff01c05e3632,0x20501c35e3633,0x20c01c65e3634,0x20d01c95e3734,0x21601ce5f3735,0x21301cc5e3735,0x21c01d25f3736,0x22301d55f3737,0x22901d85f3738,0x22701d65e3738,0x22d01d95e3739,0x23401dc5e373a,0x23c01e25e383b,0x23b01df5e373b,0x23a01e15d383b,0x24001e45d383c,0x24701e75d383d,0x24501e55c383d,0x24c01e85c383e,0x24901e65b383e,0x24701e55a383e,0x24b01e659383f,0x24b01e758393f,0x24801e657393f,0x24601e456393f]
  | 19 => #[0x24401e255393f,0x24101e154393f,0x23f01df53393f,0x23c01dd52393f,0x23501da52393e,0x23301d851393e,0x23001d650393e,0x23201d9503a3e,0x22e01d44f393e,0x22801d34f3a3d,0x22601d14e3a3d,0x22301cf4d3a3d,0x21c01cb4d3a3c,0x21a01c94c3a3c,0x21701c74b3a3c,0x21001c34b3a3b,0x20d01c14a3a3b,0x20301ba493a3a,0x20001b8483a3a,0x1f901b4483a39,0x1f601b1473a39,0x1ef01ad473a38,0x1ec01aa463a38,0x1e201a3453a37,0x1da019e453a36,0x1d9019e443b36,0x1d00197443a35,0x1ce0196433b35,0x1c60191433b34,0x1c3018e423b34,0x1bc0189423b33,0x1b90186413b33,0x1b10181413b32,0x1a60178403b31,0x19e0172403b30,0x19b016f3f3b30,0x19301693f3b2f,0x18b01633f3b2e,0x18701603e3b2e,0x17f015a3e3b2d,0x17301503d3b2c,0x16b01493d3b2b,0x15f013f3c3b2a,0x15701383c3b29,0x15001333c3c28,0x14301283b3c27,0x14201273b3b27,0x13b01213b3c26,0x132011a3b3c25,0x12a01133b3c24,0x125010e3a3c24,0x11c01073a3c23,0x11401003a3c22,0x10b00f83a3c21,0x10200f03a3c20,0xf900e93a3c1f,0xea00da393c1e,0xe100d2393c1d,0xd800ca393c1c,0xce00c1393c1b,0xc400b8393c1a,0xba00af393c19,0xb000a6393c18,0xa5009c393c17]
  | 20 => #[0x9b0092393c16,0x8f0087393c15,0x83007c393c14,0x83007c3a3c13,0x7700703a3c12,0x6a00643a3c11,0x5b00563a3c10,0x4b00473a3c0f,0x3800343a3c0e,0x3d003a3b3d0d,0x2600233b3d0c,0x3b3c0b,0x3b3d0a,0x3c3c09,0x3c3d08,0x3c3d07,0x3d3d06,0x3d3d05,0x3d3d04,0x3e3d03,0x3e3d02,0x3e3d01,0x3f3d01,0x960093443e0a,0x9e009c453e0a,0xb300b0463e0c,0xb900b6463e0d,0xcd00c8473e0f,0xda00d4483e10,0xe000da483e11,0xec00e6493e12,0xf800f14a3e13,0xff00f74a3e14,0x10a01014b3e15,0x11101074b3e16,0x115010c4c3e16,0x11c01114c3e17,0x127011b4d3e18,0x12d01214d3e19,0x13201254e3e19,0x138012b4e3e1a,0x14201344f3e1b,0x14d013d503e1c,0x1530143503e1d,0x1570146513e1d,0x15e014c513e1e,0x172015d533e20,0x182016b543e22,0x185016e553e22,0x27902116d3d3e,0x27f02136d3d3f,0x27d02126c3d3f,0x27702106c3d3e,0x26a0209693d3d,0x2610205683d3c,0x20601cd5e3c32,0x1fa01c45c3c31,0x1f301c05c3c30,0x1ea01b95b3c2f,0x1e701b75a3c2f,0x1e101b25a3c2e,0x1de01b0593c2e,0x1d701ac593c2d,0x1ce01a4583c2c]
  | 21 => #[0x1c4019d573c2b,0x1bb0196563c2a,0x1b1018e553c29,0x1ab0189553c28,0x1a70186543c28,0x1a10181543c27,0x19e017e533c27,0x1970179533c26,0x1940176523c26,0x18d0171523c25,0x187016c523c24,0x1830169513c24,0x17c0164513c23,0x1790160503c23,0x16f01584f3c22,0x16801524f3c21,0x15701444e3c1f,0x15301404d3c1f,0x11e01114a3b19,0x10000f6483b16,0xf900f0483b15,0xf400eb473b15,0xed00e5473b14,0xe700df473b13,0xe100d9463b13,0xda00d3463b12,0xd300cd463b11,0xcd00c7453b11,0xc600c0453b10,0xbf00ba453b0f,0xb800b3443b0f,0xb100ac443b0e,0xaa00a6443b0d,0x9a0097433b0c,0x930090433b0b,0x8c008a433b0a,0x7b0079423b09,0x730072423b08,0x6c006b423b07,0x570056413b06,0x4f004f413b05,0x480047413b04,0x270027403a03,0x1c001c403b02,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3e3a04,0x3e3a05,0x3e3a06,0x1800173e3a07,0x2f002d3e3a08,0x3f003d3e3a09,0x4c004a3e3a0a,0x5900563e3a0b,0x6400613e3a0c,0x6f006b3e3a0d,0x61005d3d3a0d,0x7900753e3a0e,0x7800733d3a0f,0x83007f3e3a0f]
  | 22 => #[0x8d00873e3910,0x9700913e3a11,0xa000993e3a12,0xa800a13e3913,0xb100a93e3914,0xba00b23e3915,0xc300ba3e3916,0xcc00c13e3917,0xd400c93e3918,0xdb00d03f3918,0xe300d73f3919,0xeb00de3f391a,0xf400e63f391b,0xfc00ed3f391c,0x10900f940391d,0x111010040391e,0x119010740391f,0x121010d403920,0x1250112413920,0x12d0118413921,0x135011f413922,0x134011d413822,0x1400128423823,0x147012e423824,0x14f0134423825,0x15a013e433826,0x1650147443827,0x16d014d443828,0x1780156453829,0x17f015c45382a,0x18a016446382b,0x191016a46382c,0x194016d47382c,0x19c017247382d,0x1a6017a48382e,0x1a5017848372e,0x1b0018249382f,0x1b80187493830,0x1b901884a3730,0x1c0018d4a3731,0x1c401904b3731,0x1cb01944b3732,0x1d5019b4c3733,0x1df01a24d3734,0x1e801a94e3735,0x1f201b04f3736,0x1f501b2503736,0x1fc01b6503737,0x1ff01b8513737,0x20601bc513738,0x20401b9513638,0x20701bc523638,0x20e01bf523639,0x21001c1533639,0x21a01c754363a,0x22301cc55363b,0x22601ce56363b,0x22f01d357363c,0x23101d558363c,0x23801d858363d,0x23a01da59363d,0x23901d659353d,0x23d01db5a363d,0x23b01d85a353d]
  | 23 => #[0x24401dc5b353e,0x24701de5c353e,0x24901df5d353e,0x24f01e25d353f,0x25201e35e353f,0x25401e45f353f,0x25201e15f343f,0x25601e660353f,0x25501e260343f,0x25701e361343f,0x25901e562343f,0x25b01e663343f,0x25501e463343e,0x25701e564343e,0x25501e164333e,0x25101e165333d,0x24b01df65333c,0x24501dd65333b,0x23d01d765323a,0x23701d5653239,0x23101d3653238,0x22a01d0653237,0x22801cf643237,0x22201cc643236,0x21a01c6643135,0x21401c4643134,0x21201c2633134,0x20c01c0633133,0x20601bd633132,0x20301bb623132,0x1fd01b8623131,0x1f701b5623130,0x1f401b3613130,0x1ee01b061312f,0x1ed01ad61302f,0x1e501ab60312e,0x1de01a560302d,0x1d6019f5f302c,0x1d0019c5f302b,0x1cd019a5e302b,0x1c701965e302a,0x1c101935e3029,0x1be01905d3029,0x1b8018d5d3028,0x1af01865c3027,0x1ae01855c2f27,0x1a901835c3026,0x1a601805b3026,0x19f017a5b2f25,0x19c01775a2f25,0x19601745a2f24,0x18d016d592f23,0x1840166582f22,0x17e0162582f21,0x17b015f572f21,0x175015a572f20,0x16c0153562f1f,0x166014f562f1e,0x165014e562e1e,0x15d0147552f1d,0x153013e542e1c,0x14d013a542e1b,0x1490136532e1b,0x1430132532e1a]
  | 24 => #[0x13a0129522e19,0x1300121512e18,0x1260118502e17,0x1200113502e16,0x116010a4f2e15,0x10c01014e2e14,0x10b01004e2d14,0x10600fd4e2e13,0xfc00f34d2e12,0xf600ed4c2d12,0xf000e84c2d11,0xe500de4b2d10,0xe000da4b2d0f,0xda00d44a2d0f,0xd400cf4a2d0e,0xc900c4492d0d,0xc300bf492d0c,0xbd00b8482d0c,0xb700b4482d0b,0xaa00a7472d0a,0x9d009a462c09,0x980096462c08,0x8f008d452c08,0x8a0088452c07,0x7a0079442c06,0x6a0069432c05,0x640064432c04,0x570056422c04,0x510051422c03,0x390039412c02,0x380038412c01,0x402c00,0x3f2c00,0x3f2b00,0x3e2b01,0x3d2b02,0x3d2b03,0x3c2b03,0x3c2b04,0x3b2b05,0x3a2b06,0x3a2b07,0x392b08,0x392a08,0x382b09,0x382b0a,0x372a0a,0x372a0b,0x372a0c,0x362a0c,0x362a0d,0x352a0d,0x352a0e,0x352a0f,0x342a10,0x332a11,0x332a12,0x322913,0x322914,0x312915,0x312916,0x302917,0x302918,0x2f2919]
  | 25 => #[0x26001a2f291a,0x2000142f281a,0x2b001e2e291b,0x49003a2e291c,0x4500362e281c,0x5b004b2e281d,0x5f004d2d281e,0x71005e2d281f,0x7400602c2820,0x84006f2c2821,0x93007c2c2822,0x96007e2b2823,0xa4008a2b2824,0xa100872b2724,0xae00922b2725,0xba009d2b2726,0xbe009f2a2727,0xc900a92a2728,0xd400b22a2729,0xdf00bb2a272a,0xdd00b82a262a,0xe700c12a262b,0xf200c92a262c,0xfc00d12a262d,0x10600d82a262e,0x10f00e02a262f,0x11900e72a2630,0x11600e42a2530,0x12200ee2a2631,0x12000eb2a2531,0x12900f12a2532,0x13200f82a2533,0x13b00fe2a2534,0x14001022b2534,0x14801082b2535,0x14601052b2435,0x151010e2b2536,0x14e010a2b2436,0x153010e2c2436,0x15c01142c2437,0x16401192c2438,0x168011d2d2438,0x17101222d2439,0x17d012a2e243a,0x17a01262e233a,0x186012d2f233b,0x192013530233c,0x196013831233c,0x19d013b31233d,0x19b013731223d,0x19e013a32223d,0x1a2013c33223d,0x1a9014033223e,0x1ad014234223e,0x1b1014535223e,0x1ae014035213e,0x1b5014335213f,0x1b9014536213f,0x1bc014837213f,0x1c0014a38213f,0x1c3014c39213f,0x1c301493a203f,0x1c7014b3b203f,0x1ca014d3c203f]
  | 26 => #[0x1cd014f3d203f,0x1d101513e203f,0x1ce014b3e1f3f,0x1ca014b3f1f3e,0x1ce014c401f3e,0x1d0014e411f3e,0x1cd014e421f3d,0x1ca0148421e3d,0x1cd0149431e3d,0x1c60147431e3c,0x1c90149441e3c,0x1cc014a451e3c,0x1c60149451e3b,0x1c9014a461e3b,0x1c60144461d3b,0x1c00143461d3a,0x1c30144471d3a,0x1c00144481d39,0x1b90143481d38,0x1bc0144491d38,0x1b60143491d37,0x1b7013e4a1c37,0x1b1013c4a1c36,0x1ae013d4b1c35,0x1a8013b4b1c34,0x1a5013b4c1c33,0x1a301354c1b33,0x19d01344c1b32,0x19a01344d1b31,0x19501334d1b30,0x18f01314d1b2f,0x18c01324e1b2e,0x185012a4e1a2d,0x17f01294e1a2c,0x17901274e1a2b,0x17401264e1a2a,0x16c011e4e1929,0x16e01244e1a29,0x16901224e1a28,0x167011d4e1928,0x161011b4e1927,0x15c01194e1926,0x15601174e1925,0x15101164e1924,0x14b01134e1923,0x14a010f4e1823,0x144010d4e1822,0x13f010b4e1821,0x13601064d1820,0x13001034d181f,0x12b01014d181e,0x12600fe4d181d,0x12100fc4d181c,0x11f00f94d171c,0x11600f24c171b,0x11000f04c171a,0x10b00ed4c1719,0x10100e64b1718,0xfc00e34b1717,0xf700e04b1716,0xf200dd4b1715,0xed00d84a1715,0xe700d34a1614,0xe200d04a1613]
  | 27 => #[0xd700c7491612,0xd200c3491611,0xc700ba481610,0xc200b648160f,0xc100b548150f,0xbd00b348160e,0xb600ac47160e,0xb100a847150d,0xac00a447150c,0xa4009c46150c,0x9f009946150b,0x92008d45150a,0x8d0089451509,0x7f007b441508,0x7a0078441507,0x7a0077441407,0x6a0068431406,0x660064431405,0x530052421404,0x4f004f421403,0x3d003c411403,0x380038411402,0x380038411401,0xd000d401401,0x401400,0x3f1400,0x3f1300,0x3e1300,0x3e1301,0x3d1302,0x3d1303,0x3c1304,0x3b1304,0x3b1305,0x3b1306,0x3a1307,0x391307,0x391208,0x381209,0x37120a,0x37120b,0x36120c,0x35120d,0x35110d,0x34120e,0x34120f,0x33110f,0x331110,0x321111,0x311112,0x301113,0x301114,0x2f1115,0x2f1015,0x2e1016,0x2e1017,0x2d1017,0x2c1018,0x2c1019,0x2b101a,0x2a101b,0x2a101c,0x29101c,0x290f1c]
  | 28 => #[0x290f1d,0x280f1e,0x270f1f,0x270f20,0x260f20,0x260f21,0x250e21,0x250f22,0x250f23,0x240e23,0x240e24,0x230e24,0x230e25,0x220e25,0x220e26,0x210e27,0x210e28,0x200d28,0x200d29,0x1f0d2a,0x1f0d2b,0x1e0d2b,0x1e0d2c,0x1d0d2c,0x1d0d2d,0x1c0d2e,0x1c0c2e,0x1c0c2f,0x1b0c2f,0x1b0c30,0x1a0c30,0x1a0c31,0x190c31,0x190b31,0x190b32,0x190b33,0x180b33,0x180b34,0x170b34,0x170b35,0x160b36,0x160a36,0x160a37,0x150a37,0x150a38,0x140a38,0x140a39,0x140939,0x14093a,0x13093a,0x13093b,0x13093c,0x13083c,0x13083d,0x13083e,0x13073e,0x14073e,0x14073f,0x14063f,0x15063f,0x16063f,0x17053f,0x18053f,0x18043f]
  | 29 => #[0x19043f,0x19043e,0x1a043e,0x1b043e,0x1c043d,0x1c033d,0x1d033d,0x1d033c,0x1e033c,0x1f033c,0x1f023c,0x1f033b,0x20033b,0x20023b,0x21023b,0x21023a,0x22023a,0x220239,0x230239,0x240139,0x240138,0x250137,0x260137,0x270136,0x270036,0x280135,0x280035,0x290034,0x2a0034,0x2a0033,0x2b0033,0x2b0032,0x2c0031,0x2d0030,0x2e002f,0x2f002f,0x2f002e,0x30002d,0x31002c,0x31002b,0x32002b,0x32002a,0x330029,0x340027,0x2c00053c0119,0x2200033c0118,0x1200013c0117,0x3600093d0117,0x2f00073d0116,0x2600053d0115,0x1b00033d0114,0x34000a3e0113,0x2d00083e0112,0x4000163e0212,0x3900143e0211,0x3100113e0210,0x42001a3f020f,0x3c00193f020e,0x3600173f020d,0x36001f3f030c,0x2e001b3f030b,0x1d000d3f020a,0x2500163f030a,0x1a000f3f0309]
  | 30 => #[0x360026400308,0x310024400307,0x2b0022400306,0x25001e400305,0x20001d400404,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3f0400,0x3f0401,0x3f0502,0x3f0503,0x3f0504,0x3e0504,0x3e0505,0x3e0506,0x3e0507,0x3e0607,0x3e0608,0x3d0609,0x3d060a,0x3d060b,0x3c060c,0x3c060d,0x3c060e,0x3b060f,0x3b070f,0x3b0710,0x3a0711,0x3a0712,0x3a0713,0x390714,0x110004390815,0x380815,0x380816,0x1c0009380817,0x370817,0x370818,0x26000f370819,0x360819,0x14000436081a,0x35081b,0x25000c35081c,0x34001735091c,0x2b001134091d,0x3f001e34091e,0x21000a33091e,0x39001833091f,0x330014320920,0x46001f320921,0x2d000f310921,0x4e0026310a22,0x380016300a22,0x3e0018300923,0x4b0022300a23,0x4800202f0a24,0x58002a2f0a25,0x46001d2e0a25,0x5600282e0a26,0x5500252d0a27,0x60002e2c0b28,0x5f002c2b0b29,0x6d00352b0b2a]
  | 31 => #[0x5f002b2a0b2a,0x5f002a290b2b,0x6e0033290b2c,0x5f0029280b2c,0x6e0032280b2d,0x600029270b2d,0x7a003c270c2e,0x7b003b260c2f,0x6f0032250c2f,0x7d003b250c30,0x7e003b240c31,0x7d003c230d31,0x8b0045230d32,0x80003d220d32,0x8d0045220d33,0x82003d210d33,0x8f0045210d34,0x84003e200d34,0x87003e1f0d35,0x8a003f1e0d36,0x9500491e0e36,0x97004a1d0e37,0x9b004a1c0e38,0x9000431b0e38,0x9e004b1b0e39,0xa800551b0f39,0x9f004e1a0f39,0xa1004c1a0e3a,0xa2004f190f3a,0xa60051180f3b,0x9c004a170f3b,0xaa0052170f3c,0xb4005b17103c,0xab005516103c,0xa2004f15103c,0xaf005715103d,0xa6005014103d,0xb3005814103e,0xaa005213103e,0xb4005b13113e,0xac005512113e,0xb9005d12113f,0xb0005711113f,0xba006011123f,0xb1005a10123f,0xbb006310133f,0xad005a10133e,0xb6006310143e,0xa8005910143d,0xb1006011143d,0xb9006911153d,0xab005f11153c,0xb4006612153c,0xa6005c12153b,0xb7006b13163b,0xa9006113163a,0xa1005913153a,0xa3005e141639,0x940053141638,0x9e005c151638,0x960058151737,0x910055161736,0x800048161735,0x8b0051171735]
  | 32 => #[0x790044171734,0x86004e181734,0x730040181733,0x7c0048181833,0x760044191832,0x610034191831,0x7000401a1831,0x5a00301a1830,0x69003c1b1830,0x53002b1b182f,0x4b00261c182e,0x55002e1c192e,0x3700181c192d,0x4e00291d192d,0x2c00101d192c,0x4600241e192c,0x1e00081e192b,0x1f192a,0x110003201a29,0x211928,0x211a28,0x221a27,0x231a26,0x231a25,0x241a25,0x251a24,0x251b24,0x251b23,0x261b22,0x271b21,0x281b20,0x281b1f,0x291b1f,0x291b1e,0x2a1b1e,0x2a1b1d,0x2b1c1c,0x2c1c1b,0x2c1c1a,0x2d1c1a,0x2d1c19,0x2e1c19,0x2e1c18,0x2f1c17,0x301c16,0x301c15,0x311d15,0x311d14,0x321d14,0x321d13,0x331d12,0x341d11,0x341d10,0x351d10,0x351d0f,0x361d0e,0x361d0d,0x371e0d,0x371e0c,0x381e0c,0x381e0b,0x381e0a,0x391e0a,0x391e09]
  | 33 => #[0x3a1e08,0x3b1e07,0x3b1e06,0x3c1e05,0x3c1f05,0x3c1f04,0x3d1f03,0x3d1f02,0x3e1f01,0x3f1f00,0x401f00,0xe000e401f01,0xe000e402001,0x390039412002,0x3e003e412003,0x440043412004,0x550054422004,0x5b0059422005,0x60005f422006,0x6d006b432006,0x720070432007,0x780076432008,0x880085442009,0x8e008a44210a,0x94008f44210b,0xa2009d45210c,0xa800a245210d,0xae00a745210e,0xb400ac45210f,0xc100b8462110,0xc600bd462111,0xcd00c3462212,0xd300c8462213,0xdf00d2472214,0xe500d7472215,0xeb00dc472216,0xf100e1472217,0xf700e6472218,0xfd00ea472219,0xfe00ec472319,0x10500f047231a,0x10b00f547231b,0x11000fa48231b,0x11600fe48231c,0x11c010348231d,0x122010748231e,0x128010c48231f,0x12f0110482320,0x1320113472421,0x1380117472422,0x13f011b472423,0x1450120472424,0x14c0124472425,0x1520128472426,0x159012c472427,0x1550129462427,0x15d0130462528,0x1630134462529,0x1620131462429,0x16a013846252a,0x16d013945252b,0x173013d45252c,0x17a014145252d,0x177013e44252d]
  | 34 => #[0x17f014544262e,0x186014944262f,0x184014644252f,0x189014a432630,0x190014e432631,0x194014f422632,0x19a0153422633,0x1970150412633,0x19e0154412634,0x19d0154402734,0x1a40158402735,0x1a001553f2735,0x1a701593f2736,0x1ab015a3e2737,0x1b2015e3e2738,0x1ae015b3d2738,0x1b0015f3d2838,0x1b401603c2839,0x1b1015d3b2839,0x1b801613b283a,0x1b4015e3a283a,0x1bc01623a283b,0x1b8015f39283b,0x1b5015c38283b,0x1bc016038283c,0x1be016438293c,0x1bb016137293c,0x1b9015e37283c,0x1bf016336293d,0x1bc016035293d,0x1c0016134293e,0x1bc015f33293e,0x1b9015c32293e,0x1bb0160322a3e,0x1bf0161312a3f,0x1bc015f302a3f,0x1b8015c2f2a3f,0x1b501592e2a3f,0x1b4015a2d2b3f,0x1b101562d2a3f,0x1b001572c2b3f,0x1ac01542b2b3f,0x1a901512a2b3f,0x1a5014e292b3f,0x19c0149292b3e,0x19b0149282c3e,0x1970146272c3e,0x18a013d262c3d,0x1860139252c3d,0x17d0133252c3c,0x17c0133242d3c,0x172012d242d3b,0x16e0129232d3b,0x1650123232d3a,0x15b011c232d39,0x159011b222e39,0x1500114222e38,0x14d0111222d38,0x146010d222e37,0x13c0105222e36,0x13200fe222e35,0x12800f6222e34,0x11d00ee222e33,0x12000f0222f33]
  | 35 => #[0x11300e5222e32,0x11500e8222f32,0x10a00df222f31,0xff00d6222f30,0xf400cd222f2f,0xe800c3222f2e,0xef00c9232f2e,0xe300c0232f2d,0xd700b5232f2c,0xda00b823302c,0xcd00ad23302b,0xd200b2242f2b,0xc800aa24302a,0xbb009e243029,0xad0092243028,0xb6009a253028,0xa8008e253027,0x990081253026,0xa3008a263026,0x94007d263025,0x83006e263024,0x81006c273123,0x6b0058273022,0x6e005b273122,0x680056283121,0x520041283120,0x630051293120,0x4b003b29311f,0x4400362a311e,0x1c00102a311d,0x2b311c,0x2b311b,0x2c311a,0x2c3119,0x2d3118,0x2d3218,0x2e3217,0x2f3216,0x2f3215,0x303214,0x303213,0x313213,0x313212,0x323211,0x323210,0x33320f,0x34320f,0x34320e,0x34330d,0x35330d,0x36330c,0x36330b,0x37330a,0x383309,0x383308,0x393307,0x3a3307,0x3a3306,0x3a3305,0x3b3305,0x3c3304,0x3c3303,0x3d3302,0x3e3301]
  | 36 => #[0x3e3300,0x3f3400,0x403400,0xf000f403401,0x380038413401,0x3a003a413402,0x520051423403,0x650065433404,0x6a006a433405,0x760075443405,0x7b007a443406,0x860084453406,0x8b0089453407,0x990097463408,0x9f009c463409,0xa700a4473409,0xac00aa47350a,0xb900b648350b,0xb900b648340b,0xbf00bb48350c,0xcb00c749350d,0xd700d24a350e,0xdd00d74a350f,0xe300dd4b350f,0xee00e84c3510,0xf300ed4c3511,0xfe00f74d3512,0x10400fc4d3513,0x10901014e3513,0x10f01064e3514,0x119010f4f3515,0x1240118503516,0x12a011e503617,0x1340127513618,0x13a012b513519,0x13e0130523619,0x144013552361a,0x14e013d53361b,0x158014654361c,0x15e014b54361d,0x164014f54361e,0x167015355361e,0x16d015855361f,0x171015b56361f,0x1770160563620,0x1800167573621,0x186016c573622,0x18c0170573623,0x1900174583623,0x1960178583624,0x199017b593624,0x1a00181593725,0x1a60185593726,0x1af018c5a3727,0x1b601915a3728,0x1bf01975b3729,0x1c5019c5b372a,0x1ce01a25c372b,0x1d401a65c372c,0x1db01aa5c372d,0x1de01ad5d372d,0x1e401b15d372e,0x1ea01b55d372f,0x1f201ba5d3830]
  | 37 => #[0x1f401bd5e3830,0x1f301bb5e3730,0x1fb01c15e3831,0x20101c45e3832,0x20801c85e3833,0x20e01cb5e3834,0x21701d15f3835,0x21501cf5e3835,0x21e01d45f3836,0x22401d85f3837,0x22b01db5f3838,0x22801d95e3838,0x22f01dc5e3839,0x23001df5e3939,0x23701e25e393a,0x23e01e55e393b,0x23b01e45d393b,0x24201e75d393c,0x24901ea5d393d,0x24601e85c393d,0x24d01eb5c393e,0x24b01e95b393e,0x24801e85a393e,0x24a01eb5a3a3e,0x24f01ec593a3f,0x24c01eb583a3f,0x24a01e9573a3f,0x24801e7563a3f,0x24501e6553a3f,0x24301e4543a3f,0x24001e2533a3f,0x23e01e0523a3f,0x23701dd523a3e,0x23501db513a3e,0x23401dc503b3e,0x23001d74f3a3e,0x22a01d64f3b3d,0x22701d44e3b3d,0x22501d24d3b3d,0x21e01ce4d3b3c,0x21b01cc4c3b3c,0x21801ca4b3b3c,0x21101c64b3b3b,0x20f01c44a3b3b,0x20401bd493b3a,0x20201bb483b3a,0x1fa01b6483b39,0x1f801b4473b39,0x1f001af473b38,0x1ed01ad463b38,0x1e301a5453b37,0x1db01a0453b36,0x1da01a0443c36,0x1d10199443b35,0x1cf0198433c35,0x1c80193433c34,0x1c50190423c34,0x1bd018b423c33,0x1ba0188413c33,0x1b20183413c32,0x1a7017a403c31,0x1a00174403c30,0x19c01713f3c30,0x194016b3f3c2f]
  | 38 => #[0x18c01653f3c2e,0x18801613e3c2e,0x180015b3e3c2d,0x17401513d3c2c,0x16c014b3d3c2b,0x16001403c3c2a,0x158013a3c3c29,0x10c00f93a3d21,0xfa00ea3a3d1f,0xeb00dc393d1e,0xe200d3393d1d,0xd800cb393d1c,0xcf00c2393d1b,0xc500b9393d1a,0xbb00b0393d19,0xb100a7393d18,0xa6009d393d17,0x9b0093393d16,0x900088393d15,0x84007d393d14,0x83007d3a3d13,0x7700713a3d12,0x6a00653a3d11,0x5c00573a3d10,0x4c00483a3d0f,0x3900353a3d0e,0x3b3d0b,0x3c3d09,0x580058423d04,0x710070433d06,0xac00a9463d0b,0xc000bc473d0d,0xd300ce483d0f,0xdf00da493d10,0xe600e0493d11,0xf200eb4a3d12,0xfd00f64b3d13,0x10300fb4b3d14,0x10f01064c3d15,0x12001154d3d17,0x12b011f4e3d18,0x13501294f3d19,0x13c012e4f3d1a,0x1460137503d1b,0x161014f523d1e,0x16b0158533e1f,0x1750160543d20,0x17f0169553e21,0x18f0176563e23,0x198017d573d24,0x199017e573e24,0x1a20186583e25,0x1ac018e593e26,0x1b501965a3e27,0x1bc019a5a3e28,0x1ce01a95c3e2a,0x1d801b05d3e2b,0x1e101b75e3e2c,0x1ea01be5f3e2d,0x1f301c5603e2e,0x20c01d6623e31,0x21501dc633e32,0x21e01e2643e33,0x22701e7653e34]
  | 39 => #[0x23001ed663e35,0x23901f2673e36,0x27d02146b3e3f,0x27402106a3e3e,0x273020d6a3d3e,0x269020a683e3d,0x2600206673e3c,0x25601fe663d3b,0x24d01fa653d3a,0x24201f3633d39,0x23901ee623d38,0x23001e8613d37,0x22601e2603d36,0x21d01dd5f3d35,0x21401d75e3d34,0x20b01d05d3d33,0x20201ca5c3d32,0x1f801c45b3d31,0x1ef01bd5a3d30,0x1e601b6593d2f,0x1dc01af583d2e,0x1d501ab583d2d,0x1d201a8573d2d,0x1cc01a3573d2c,0x1c901a1563d2c,0x1c2019c563d2b,0x1b90194553d2a,0x1af018d543d29,0x1a50185533d28,0x19b017d523d27,0x1910174513d26,0x18a016f513d25,0x1800167503d24,0x176015e4f3d23,0x16c01554e3d22,0x16501504e3d21,0x15a01464d3c20,0x150013d4c3d1f,0x14901374c3c1e,0x13e012d4b3c1d,0x13701284b3c1c,0x12c011e4a3c1b,0x1210113493c1a,0x11a010e493c19,0x10e0103483c18,0x10700fd483c17,0xfb00f2473c16,0xe800e0463c14,0xd400ce453c12,0xbf00ba443c10,0xaa00a5433c0e,0xa2009e433c0d,0x8a0088423c0b,0x830080423c0a,0x680066413c08,0x60005e413c07,0x320032403c04,0x3f3b04,0x1b001b3f3b05,0xb200aa3f3a13,0xba00b23f3a14,0xc300ba3f3a15,0xcb00c23f3a16,0xd300c93f3a17]
  | 40 => #[0xe200d7403a18,0xea00de403a19,0xf200e6403a1a,0xfa00ed403a1b,0x10200f3403a1c,0x10700f8413a1c,0x10f00ff413a1d,0x1170106413a1e,0x11f010c413a1f,0x1230111423a1f,0x12b0117423a20,0x132011e423a21,0x13e0128433a22,0x146012e433a23,0x1510138443a24,0x1500137443924,0x158013e443a25,0x1600144443a26,0x1630146453926,0x16a014c453927,0x1750155463928,0x17c015b463929,0x180015e473929,0x187016447392a,0x18e016947392b,0x192016c48392b,0x199017248392c,0x19c017549392c,0x1a3017a49392d,0x1ae01824a392e,0x1b8018a4b392f,0x1bf018f4b3930,0x1c201914c3930,0x1c901964c3931,0x1cc01994d3931,0x1d3019e4d3932,0x1d2019c4d3832,0x1dc01a34e3833,0x1e601aa4f3834,0x1ef01b0503835,0x1f901b7513836,0x1fc01b9523836,0x20301bd523837,0x20501bf533837,0x20c01c3533838,0x20f01c5543838,0x21601c9543839,0x21801cb553839,0x22201d056383a,0x22001ce56373a,0x22b01d657383b,0x22c01d558373b,0x23501da59373c,0x23801db5a373c,0x24101e05b373d,0x24301e25c373d,0x24f01e85e373e,0x25101e95f373e,0x24f01e65f363e,0x26101ef64363f,0x25f01eb64353f,0x26101ec65353f,0x25b01ea65353e,0x25d01ec66353e]
  | 41 => #[0x25701ea66353d,0x25101e866353c,0x24f01e466343c,0x24901e266343b,0x24201e066343a,0x23c01dd663439,0x23601db663438,0x22601d1653336,0x22001cf653335,0x21101c7643333,0x20201bf633331,0x1e901af61322e,0x1db01a660322c,0x163014c55301e,0x11d01104f3016,0x10200f94d3013,0xa300a0462f0a,0xf000f402e01,0x392d09,0x352c10,0x342c11,0x342c12,0x332c13,0x332c14,0x322c15,0x322b15,0x312b17,0x2b0020302b19,0x4b003e2f2b1b,0x6000512f2b1c,0x7500632e2b1e,0x82006f2e2a1f,0x8500712d2a20,0x94007e2d2a21,0xa1008a2d2a22,0xad00952d2a23,0xb100982c2a24,0xbd00a22c2a25,0xc800ac2c2a26,0xc600a92c2926,0xd100b32c2927,0xdc00bc2c2928,0xe700c42c2929,0xe000be2b2929,0xea00c72b292a,0xf500cf2b292b,0xff00d72b292c,0xfc00d42b282c,0x10800df2b292d,0x11000e42b282e,0x11900eb2b282f,0x11f00f02c282f,0x12800f72c2830,0x13100fe2c2831,0x13a01042c2832,0x143010a2c2833,0x14101072c2733,0x14e01122d2734,0x15701172d2735,0x15f011d2d2736,0x16401212e2736,0x16c01262e2737,0x17201282e2638,0x176012b2f2638]
  | 42 => #[0x17e01302f2639,0x1820134302639,0x18a013830263a,0x18e013c31263a,0x196014031263b,0x193013c31253b,0x19a014332263b,0x1a1014732263c,0x19f014332253c,0x1a3014633253c,0x1ae014d34253d,0x1b2014f35253d,0x1af014b35243d,0x1b9015335253e,0x1bd015636253e,0x1ba015136243e,0x1bd015437243e,0x1c1015638243e,0x1cb015b39243f,0x1cf015e3a243f,0x1d6015f3d233f,0x1d901613e233f,0x1dc01633f233f,0x1da015e3f223f,0x1dd016040223f,0x1e0016141223f,0x1dc016142223e,0x1df016343223e,0x1dc015d43213e,0x1df015e44213e,0x1d8015d44213d,0x1db015e45213d,0x1de016046213d,0x1d7015e46213c,0x1da015f47213c,0x1d8015a47203c,0x1d4015948203b,0x1d7015b49203b,0x1d1015949203a,0x1d4015b4a203a,0x1cd01594a2039,0x1d0015b4b2039,0x1c801534b1f38,0x1c401534c1f37,0x1be01524c1f36,0x1c101534d1f36,0x1bb01524d1f35,0x1b501504d1f34,0x1b3014a4d1e34,0x1b6014c4e1e34,0x1b0014b4e1e33,0x1aa01494e1e32,0x1a401474e1e31,0x1a701494f1e31,0x1a101474f1e30,0x19c01454f1e2f,0x19a01404f1d2f,0x194013e4f1d2e,0x18e013d4f1d2d,0x188013b4f1d2c,0x18301394f1d2b,0x186013b501d2b,0x1800139501d2a,0x1790132501c29]
  | 43 => #[0x1730130501c28,0x16e012e501c27,0x168012c501c26,0x15f01274f1c25,0x15901254f1c24,0x15401224f1c23,0x152011e4f1b23,0x14d011c4f1b22,0x14801194f1b21,0x14201174f1b20,0x13901114e1b1f,0x133010e4e1b1e,0x12e010b4e1b1d,0x12901084e1b1c,0x11e00ff4d1a1b,0x11900fc4d1a1a,0x11300f94d1a19,0x10900f14c1a18,0x10400ee4c1a17,0x10300ec4c1917,0xf400e04b1915,0xef00dd4b1914,0xdf00d14a1912,0xcf00c4491910,0x9c009746180a,0x8a0087451808,0x770074441706,0x620061431704,0x3c1603,0x3a1606,0x381508,0x36150b,0x3a000d150d39,0x430010140c3b,0x5b001b140c3c,0x42000e140b3c,0x5a0019140b3d,0x6d0022140b3e,0x66001d150a3e,0x83002b160a3f,0x7a002417093f,0x86002a18093f,0x8700281a083f,0x92002d1b083f,0x8500281b083e,0x7b00211c073e,0x8600261d073e,0x8500261e073d,0x6c00191e063d,0x78001e1f063d,0x78001e20063c,0x83002321063c,0x77001f21063b,0x83002322063b,0x68001622053b,0x75001b23053b,0x69001723053a,0x75001b24053a,0x6a0018240539,0x76001c250539,0x56000e250439,0x58000f260438,0x5a0011270437,0x680015280437]
  | 44 => #[0x6a0016290436,0x6c00182a0435,0x4c000b2b0334,0x50000d2c0333,0x5f00112d0333,0x54000e2d0332,0x5900102e0331,0x1e00012e0231,0x5d00122f0330,0x2b00032f0230,0x35000530022f,0x3e000731022e,0x46000932022d,0x3a000732022c,0x33012c,0x33012b,0x34012a,0x350129,0x350128,0x360028,0x360127,0x360126,0x370026,0x370025,0x380024,0x380023,0x390023,0x390022,0x390021,0x3a0020,0x3a001f,0x3b001f,0x3b001e,0x3b001d,0x3c001c,0x3c001b,0x3c001a,0x3d001a,0x3d0019,0x3d0018,0x3e0017,0x3e0016,0x3e0015,0x3e0014,0x3f0013,0x3f0012,0x3f0011,0x3f0010,0x40000d,0x40000c,0x40000b,0x40000a,0x400009,0x3d0207,0x3d0308,0x3c030b,0x3b030e,0x3a040f,0x3a0410,0x390412,0x390413,0x380414,0x370415,0x370416]
  | 45 => #[0x370417,0x360517,0x360518,0x350519,0x35051a,0x34051b,0x34051c,0x33061c,0x33061d,0x32061e,0x32061f,0x31061f,0x310620,0x300621,0x2f0622,0x2f0623,0x2e0723,0x2e0724,0x2d0725,0x2c0726,0x2c0727,0x2b0727,0x2b0828,0x2a0828,0x2a0829,0x290829,0x29082a,0x28082a,0x28082b,0x27082c,0x26082d,0x1d000425092e,0x1d000424092f,0x1e0004230930,0x1f0004220931,0x420012210a32,0x230005200933,0x440012200a33,0x4600131f0a34,0x2d00081e0a34,0x4900141e0a35,0x3000091d0a35,0x4b00141d0a36,0x6000211d0b36,0x4f00171c0b36,0x6300221c0b37,0x5300191b0b37,0x56001a1a0b38,0x5a001b190b39,0x5e001c180b3a,0x700029180c3a,0x620020170c3a,0x660022160c3b,0x78002b160c3c,0x6f0027140d3c,0x730029130d3d,0x78002b120d3e,0x7c002f110e3e,0x810031100e3f,0x5000271c162f,0x1f162b,0xf000220172a,0x211729,0x221728]
  | 46 => #[0x231727,0x251725,0x261823,0x271822,0x281821,0x291820,0x2b181e,0x2b181d,0x2c191c,0x2d191b,0x2f1919,0x2f1918,0x301a17,0x311915,0x331a13,0x341a12,0x351a10,0x361b0f,0x3a1b09,0x3d1c04,0x3e1c02,0x660064421e07,0x7d007a431e09,0x83007f431e0a,0x980093441e0c,0x9e0098441e0d,0xb800af451f10,0xbe00b4451f11,0xc400b9451f12,0xd700c9461f14,0xdd00ce461f15,0xe300d3461f16,0xea00d9462017,0xf000de462018,0xf600e2462019,0xfc00e746201a,0x10300ec46201b,0x10900f046201c,0x10f00f546201d,0x11500f946201e,0x11700fb46211e,0x11d00ff46211f,0x1230104462120,0x12a0108462121,0x130010d462122,0x1360111462123,0x13d0115462124,0x1430119462125,0x1410118452225,0x147011c452226,0x14e0120452227,0x1540124452228,0x1570125442229,0x15d012944222a,0x164012d44222b,0x162012d43232b,0x169013143232c,0x16f013543232d,0x173013542232e,0x179013942232f,0x17d013a412330,0x183013e412331,0x1850141412431,0x1890142402432]
  | 47 => #[0x18c01433f2433,0x19301473f2434,0x18f01443e2434,0x19601473e2435,0x19201443d2435,0x19901483d2436,0x19801493c2536,0x19f014d3c2537,0x19d01493c2437,0x19b014a3b2537,0x1a2014e3b2538,0x19f014b3a2538,0x1a2014c392539,0x1aa014f39253a,0x1a8015138263a,0x1a2014a37253a,0x1ac015237263b,0x1a9014f36263b,0x1b0015336263c,0x1ad015035263c,0x1a9014d34263c,0x1ad014e33263d,0x1af015233273d,0x1ac015032273d,0x1b0015131273e,0x1ac014e30273e,0x1a9014b2f273e,0x1b101502f273f,0x1ad014d2e273f,0x1a101452a283f,0x19d014229283f,0x19c014328293f,0x198014027293f,0x18b013726293e,0x187013425293e,0x18a0138252a3e,0x1860134242a3e,0x17d012f242a3d,0x179012b232a3d,0x1700125232a3c,0x16b0121222a3c,0x16e0125222b3c,0x165011e222b3b,0x162011b222a3b,0x160011b212b3b,0x1570114212b3a,0x14d010d212b39,0x1480109202b39,0x13e0102202b38,0x1410105202c38,0x13700fd202c37,0x12d00f6202c36,0x12200ee202c35,0x11800e6202c34,0x10d00dd202c33,0x10200d4202c32,0x10500d7202d32,0xf900ce202d31,0x10000d4212d31,0xf400cb212d30,0xe900c1212d2f,0xdd00b7212d2e,0xd800b3222d2d,0xcb00a9222d2c]
  | 48 => #[0xce00ac222e2c,0xc100a0222e2b,0xc600a5232d2b,0xbb009d232e2a,0xae0091232e29,0x9f0084232e28,0x99007f242e27,0x890071242e26,0x84006c252e25,0x72005c252e24,0x6e005a262f23,0x520040272f21,0x28001a282f1f,0x1a000e292f1e,0x292f1d,0x2a2f1c,0x2b2f1a,0x2d3017,0x2e3016,0xe800e14b3310,0x114010a4e3415,0x11f01134f3416,0x153014053341c,0x172015a553420,0x17c0163563521,0x1820167563522,0x19b017b583525,0x1a1017f583526,0x1ab0186593527,0x1b1018b593528,0x1ba01915a3529,0x1c101975a362a,0x1c9019c5b352b,0x1ca019e5b362b,0x1d101a25b362c,0x1e001ac5c362e,0x1e601b05c362f,0x1ed01b45c3630,0x1f601ba5d3631,0x1fc01bd5d3632,0x20201c15d3633,0x20901c45d3634,0x20a01c75d3734,0x21101ca5d3735,0x21701ce5d3736,0x21e01d15d3737,0x22401d45d3738,0x22b01d85d3739,0x22f01d95c373a,0x23701df5c383b,0x23601dc5c373b,0x23c01e05b383c,0x24201e35b383d,0x24001e25a383d,0x24401e359383e,0x24201e158383e,0x24001e057383e,0x24701e357383f,0x24401e156383f,0x23a01db51393f,0x23801da50393f,0x22b01d24e393e,0x22b01d34d3a3e,0x22901d04d393e]
  | 49 => #[0x22101cd4c3a3d,0x21e01cb4b3a3d,0x21c01c94a3a3d,0x21401c54a3a3c,0x21201c3493a3c,0x20801bd483a3b,0x20501ba473a3b,0x1fe01b6473a3a,0x1fb01b4463a3a,0x1f301af463a39,0x1f101ad453a39,0x1e601a5443a38,0x1e301a3433a38,0x1dc019e433a37,0x1d10197423a36,0x1d30199423b36,0x1c7018f413a35,0x1c80191413b35,0x1bd0189403b34,0x1b201803f3b33,0x1aa017a3f3b32,0x1a601773e3b32,0x19f01713e3b31,0x197016c3e3b30,0x19301683d3b30,0x18b01623d3b2f,0x183015c3d3b2e,0x17f01583c3b2e,0x17701523c3b2d,0x16b01483b3b2c,0x16301413b3b2b,0x15601373a3b2a,0x14e01303a3b29,0x147012a3a3c28,0x13e01243a3c27,0x13d01223a3b27,0x1310118393c26,0x1280110393c25,0x1200109393c24,0x1170102393c23,0x10e00fa393c22,0x10900f5383c22,0xff00ed383c21,0xf600e5383c20,0xed00dc383c1f,0xe400d4383c1e,0xda00cb383c1d,0xd000c3383c1c,0xc600ba383c1b,0xbc00b0383c1a,0xb200a7383c19,0xa7009d383c18,0x9c0093383c17,0x910088383c16,0x84007c383c15,0x770070393c13,0x690063393c12,0x5a0055393c11,0x490045393c10,0x1d001a3a3d0d,0x3a3d0c,0x3a3c0b,0x3b3c09,0x3b3d08]
  | 50 => #[0x3c3d06,0x3d3d03,0xc000bd473e0d,0xd300cf483e0f,0xe600e0493e11,0xf200eb4a3e12,0xfe00f64b3e13,0x10400fc4b3e14,0x10f01064c3e15,0x12001164d3e17,0x12b01204e3e18,0x13601294f3e19,0x13c012f4f3e1a,0x1470138503e1b,0x1750161543e20,0x27b02116b3d3f,0x2680207683d3d,0x25f0203673d3c,0x20101c85c3c32,0x1f701c25b3c31,0x1f101be5b3c30,0x1e401b4593c2f,0x1db01ad583c2e,0x1d401a9583c2d,0x1d101a6573c2d,0x1cb01a2573c2c,0x1c8019f563c2c,0x1c1019a563c2b,0x1b80193553c2a,0x1ae018b543c29,0x1a40183533c28,0x19a017b523c27,0x1900173513c26,0x18a016e513c25,0x1800166503c24,0x175015d4f3c23,0x16b01544e3c22,0x164014f4e3c21,0x14f013c4c3c1f,0x119010d493b19,0xfb00f1473b16,0xe800df463b14,0xd400cd453b12,0xbf00ba443b10,0xa900a5433b0e,0xa2009e433b0d,0x8a0087423b0b,0x820080423b0a,0x680066413b08,0x5f005e413b07,0x320032403b04,0x3f3a04,0x1b001a3f3a05,0xb100aa3f3913,0xba00b23f3914,0xc200b93f3915,0xca00c13f3916,0xd300c83f3917,0xe200d7403918,0xea00de403919,0xf200e540391a,0xfa00ec40391b,0x10200f240391c,0x10700f741391c]
  | 51 => #[0x10e00fe41391d,0x116010541391e,0x11e010b41391f,0x122011042391f,0x12a0116423920,0x131011d423921,0x13d0127433922,0x13c0126433822,0x144012c433823,0x14f0136443824,0x157013c443825,0x15e0141443826,0x1620145453826,0x169014b453827,0x1740154463828,0x17b0159463829,0x17f015d473829,0x186016247382a,0x18d016847382b,0x191016b48382b,0x198017048382c,0x19b017349382c,0x1a2017849382d,0x1ac01804a382e,0x1ab017e4a372e,0x1b701884b382f,0x1be018d4b3830,0x1bc018b4b3730,0x1c0018e4c3730,0x1c701924c3731,0x1ca01954d3731,0x1d101994d3732,0x1da01a04e3733,0x1e401a74f3734,0x1ee01ae503735,0x1f801b4513736,0x1fa01b6523736,0x20101ba523737,0x20401bd533737,0x20b01c0533738,0x20901be533638,0x20c01c0543638,0x21301c3543639,0x21501c5553639,0x21f01cb56363a,0x22801d057363b,0x22a01d258363b,0x23401d759363c,0x23601d85a363c,0x23f01dd5b363d,0x23e01d95b353d,0x24201de5c363d,0x24001db5c353d,0x24b01e15e353e,0x24d01e25f353e,0x25901e761353f,0x25e01e764343f,0x26001e865343f,0x25901e765343e,0x25801e365333e,0x25a01e466333e,0x25401e266333d,0x24d01e066333c,0x24701de66333b]
  | 52 => #[0x23f01d866323a,0x23901d6663239,0x23301d4663238,0x22401ce653236,0x21d01c8653135,0x20e01c1643133,0x20001ba633131,0x1e801ad61312e,0x1d801a260302c,0x162014a552e1e,0x11c010f4f2e16,0x10100f84d2e13,0xa300a0462d0a,0xf000f402c01,0x392b09,0x382a0a,0x352a10,0x342a11,0x342a12,0x332913,0x332914,0x322915,0x312917,0x210016302919,0x4500372f291b,0x5b004c2f291c,0x6e005c2e281e,0x7d006a2e281f,0x81006c2d2820,0x8f00792d2821,0x9d00852d2822,0xa900902d2823,0xad00932c2824,0xaa00902c2724,0xb6009a2c2725,0xc200a42c2726,0xcd00ae2c2727,0xd800b72c2728,0xe200bf2c2729,0xdb00b92b2729,0xe600c12b272a,0xe400be2b262a,0xee00c72b262b,0xf800cf2b262c,0x10200d62b262d,0x10b00de2b262e,0x11500e52b262f,0x11a00ea2c262f,0x12300f12c2630,0x12100ee2c2530,0x12c00f72c2631,0x12a00f42c2531,0x13300fa2c2532,0x13c01012c2533,0x149010b2d2534,0x15201102d2535,0x14f010d2d2435,0x15a01162d2536,0x15801122d2436,0x15c01162e2436,0x164011b2e2437,0x16d01202e2438,0x17101242f2438,0x17901292f2439]
  | 53 => #[0x17d012c302439,0x185013030243a,0x182012c30233a,0x186012f31233a,0x18e013431233b,0x192013732233b,0x19a013a32233c,0x19d013d33233c,0x1a9014434233d,0x1a6013f34223d,0x1a9014235223d,0x1b4014736223e,0x1b8014a37223e,0x1bb014c38223e,0x1b8014738213e,0x1c6014e3a213f,0x1ca01503b213f,0x1cd01523c213f,0x1d401523f203f,0x1d7015440203f,0x1d70150411f3f,0x1d30150421f3e,0x1d60151431f3e,0x1d90152441f3e,0x1d30151441f3d,0x1d50152451f3d,0x1d3014c451e3d,0x1d5014d461e3d,0x1cf014c461e3c,0x1d2014d471e3c,0x1cf014d481e3b,0x1cf0148491d3b,0x1c90147491d3a,0x1cc01484a1d3a,0x1c501474a1d39,0x1c801484b1d39,0x1c201474b1d38,0x1bf01474c1d37,0x1bd01414c1c37,0x1b7013f4c1c36,0x1ba01414d1c36,0x1b401404d1c35,0x1ae013e4d1c34,0x1b101404e1c34,0x1ab013f4e1c33,0x1a901384e1b33,0x1a301374e1b32,0x19d01364e1b31,0x1a101374f1b31,0x19b01364f1b30,0x19501354f1b2f,0x19001334f1b2e,0x188012c4f1a2d,0x182012b4f1a2c,0x17d01294f1a2b,0x180012b501a2b,0x17b012a501a2a,0x1730123501929,0x1750128501a29,0x1700127501a28,0x16e0121501928,0x1690120501927,0x163011e501926,0x15a011a4f1925]
  | 54 => #[0x15501184f1924,0x14f01164f1923,0x14e01124f1823,0x14801104f1822,0x143010e4f1821,0x13e010c4f1820,0x13501074e181f,0x12f01044e181e,0x12a01024e181d,0x12501004e181c,0x11a00f64d171b,0x11500f44d171a,0x11000f14d1719,0x10600ea4c1718,0x10100e74c1717,0xec00d84b1614,0xdd00cc4a1612,0xcd00c0491610,0x9b009546150a,0x890085451508,0x760074441406,0x620061431404,0x3c1303,0x3a1306,0x381208,0x36120b,0x150a39,0x150939,0x14093b,0x14093c,0x14083c,0x14083d,0x14083e,0x15073e,0x15073f,0x17063f,0x1c000118063f,0x19053f,0x1a053f,0x1a043f,0x1b043f,0x1c043e,0x1d043e,0x1e043d,0x1e033d,0x1f033d,0x20033c,0x21023c,0x21033b,0x22033b,0x22023b,0x23023b,0x23023a,0x24023a,0x240239,0x250239,0x250139,0x260138,0x270137,0x280137,0x290136,0x290036,0x2a0135,0x2a0035]
  | 55 => #[0x2b0034,0x2c0033,0x2d0033,0x2d0032,0x2e0031,0x2f0030,0x30002f,0x31002e,0x32002d,0x32002c,0x33002c,0x33002b,0x34002a,0x350029,0x350028,0x360027,0x360026,0x43000b3d0119,0x3d000a3d0118,0x4b000d3e0117,0x46000c3e0116,0x40000c3e0115,0x3a000b3e0114,0x4a000e3f0113,0x45000e3f0112,0x53001c3f0212,0x4e001b3f0211,0x48001b3f0210,0x4c001d40020d,0x4c002a40030c,0x47002a40030b,0x3d001d40020a,0x41002940030a,0x3c0028400309,0x3d0607,0x3d0608,0x3c060b,0x3b060e,0x3a070f,0x3a0710,0x390712,0x390713,0x380714,0x370815,0x370816,0x360817,0x360818,0x350819,0x35081a,0x34081b,0x34081c,0x33091c,0x33091d,0x32091e,0x14000332091f,0x31091f,0x310920,0x300921,0xf00022f0a22,0x1e00062f0923,0x2e0a23,0x3000102e0a24,0x2c000d2d0a25,0x28000b2c0a26]
  | 56 => #[0x4100182c0a27,0x2500092b0a27,0x4f00222b0b28,0x3900142a0b28,0x4e00212a0b29,0x380013290b29,0x4e0020290b2a,0x380012280b2a,0x4e001f280b2b,0x4f001e270b2c,0x4f001e260b2d,0x5f0029250c2e,0x600029240c2f,0x620029230c30,0x720032230c31,0x640029220c31,0x710034220d31,0x730034210d32,0x760035200d33,0x7800361f0d34,0x6b002d1e0d34,0x7b00361e0d35,0x6e002e1d0d35,0x7e00371d0d36,0x8a00411d0e36,0x7f00391c0e36,0x8d00421c0e37,0x82003b1b0e37,0x86003c1a0e38,0x9400441a0e39,0x950047190f39,0x8d003f180e3a,0x980049180f3a,0x8e0041170f3a,0x920043160f3b,0xa0004b160f3c,0x98004814103c,0x9c004a13103d,0xa1004b12103e,0xa2004e11113e,0xa7005110113f,0x6300381c182f,0x3e001f1f192b,0x36001920192a,0x39001d211a29,0x310017221a28,0x280011231a27,0xc0002251a25,0x261b23,0x271b22,0x281b21,0x291b20,0x2b1b1e,0x2b1b1d,0x2c1c1c,0x2d1c1b,0x2f1c19,0x2f1c18,0x301c17,0x311c15,0x331d13,0x341d12,0x361d0f,0x371d0d]
  | 57 => #[0x3a1e09,0x3d1f04,0x3e1f02,0x660064422007,0x7e007b432009,0x84008143210a,0x9a009544210c,0xa0009a44210d,0xba00b1452110,0xc000b6452111,0xc700bc452212,0xd900cd462214,0xdf00d2462215,0xe500d6462216,0xec00db462217,0xf200e0462218,0xf800e5462219,0xf900e7462319,0xff00eb46231a,0x10600f046231b,0x10c00f546231c,0x11300fa46231d,0x11900ff46231e,0x11f010346231f,0x1260108462320,0x12e010e462421,0x1340113462422,0x13b0118462423,0x141011c462424,0x1480120462425,0x143011d452425,0x14a0121452426,0x1510125452427,0x159012c452528,0x15c012d442529,0x15a012b442429,0x162013144252a,0x169013644252b,0x165013243252b,0x16c013743252c,0x173013b43252d,0x178013f42262e,0x17f014342262f,0x17d014042252f,0x1820144412630,0x1890148412631,0x18d0149402632,0x190014a3f2633,0x197014e3f2634,0x193014b3e2634,0x195014e3e2734,0x19c01523e2735,0x199014f3d2735,0x1a001533d2736,0x19c01503c2736,0x1a301543c2737,0x1a001513b2737,0x1a701553b2738,0x1a301523a2738,0x1a601563a2838,0x1a90157392839,0x1b1015b39283a,0x1ad015838283a,0x1a9015637283a]
  | 58 => #[0x1b1015a37283b,0x1ad015736283b,0x1b5015b36283c,0x1b4015c35293c,0x1ae015534283c,0x1b0015934293c,0x1b4015a33293d,0x1b1015832293d,0x1b5015931293e,0x1b1015630293e,0x1b001572f2a3e,0x1ad01532c2a3f,0x1aa01502b2a3f,0x1a6014d2a2a3f,0x1a1014b282b3f,0x19d0147272b3f,0x191013f262b3e,0x1930142262c3e,0x18f013f252c3e,0x18b013c242c3e,0x1820136242c3d,0x17e0132232c3d,0x175012c232c3c,0x173012c222d3c,0x16a0125222d3b,0x1650121212d3b,0x15c011b212d3a,0x1520114212d39,0x1500113202e39,0x146010b202e38,0x1440108202d38,0x13c0104202e37,0x13200fc202e36,0x12700f4202e35,0x11d00ec202e34,0x11200e3202e33,0x11400e6202f33,0x10700da202e32,0x10900dd202f32,0xfe00d4202f31,0x10400da212f31,0xf900d0212f30,0xed00c7212f2f,0xe200bd212f2e,0xdc00b9222f2d,0xd000ae222f2c,0xd200b122302c,0xc500a622302b,0xcb00ab232f2b,0xc000a223302a,0xb20096233029,0xa40089233028,0x9f0085243027,0x8f0077243026,0x890072253025,0x770062253024,0x740060263123,0x590047273121,0x33002528311f,0x29001b29311e,0x1000129311d,0x2a311c,0x2b311a,0x2d3217]
  | 59 => #[0x2e3216,0xe800e24b3510,0x115010a4e3515,0x11f01144f3516,0x13a012c513619,0x154014253361c,0x173015c553620,0x17d0164563621,0x1830169563622,0x19d017e583725,0x1a30182583726,0x1ac0189593727,0x1b3018e593728,0x1bc01955a3729,0x1c201995a372a,0x1cb01a05b372b,0x1d201a45b372c,0x1e101ae5c372e,0x1e701b25c372f,0x1ef01b85c3830,0x1f101b85d3730,0x1f801be5d3831,0x1ff01c25d3832,0x20501c65d3833,0x20b01c95d3834,0x21201cd5d3835,0x21901d05d3836,0x21f01d45d3837,0x22601d75d3838,0x22c01da5d3839,0x22e01dd5d3939,0x23201df5c393a,0x23901e25c393b,0x23d01e35b393c,0x24401e65b393d,0x24201e55a393d,0x24601e659393e,0x24401e458393e,0x24501e7583a3e,0x24101e357393e,0x23c01de513a3f,0x23901dd503a3f,0x22d01d54e3a3e,0x22c01d64d3b3e,0x22201d04c3b3d,0x22001ce4b3b3d,0x21d01cc4a3b3d,0x21601c84a3b3c,0x21301c6493b3c,0x20901bf483b3b,0x20701bd473b3b,0x1ff01b8473b3a,0x1fc01b6463b3a,0x1f501b1463b39,0x1f201af453b39,0x1e801a8443b38,0x1e501a5433b38,0x1dd01a0433b37,0x1d4019b423c36,0x1c90193413c35,0x1bf018b403c34,0x1b301823f3c33,0x1ab017c3f3c32,0x1a801793e3c32]
  | 60 => #[0x1a001733e3c31,0x198016d3e3c30,0x194016a3d3c30,0x18c01643d3c2f,0x184015e3d3c2e,0x180015a3c3c2e,0x17801543c3c2d,0x16c01493b3c2c,0x16401433b3c2b,0x15701383a3c2a,0x14f01313a3c29,0x10000ee383d21,0xee00de383d1f,0xe500d5383d1e,0xdb00cd383d1d,0xd100c4383d1c,0xc700bb383d1b,0xbd00b1383d1a,0xb300a8383d19,0xa8009e383d18,0x9d0094383d17,0x910089383d16,0x85007d383d15,0x780071393d13,0x6a0064393d12,0x5b0056393d11,0x4a0046393d10,0x3a3d0b,0x3b3d09,0x3f3c00,0x403c00,0x10000f403c01,0x3a003a413c02,0x400040413c03,0x5e005e423c05,0x650064423c06,0x780076433c07,0x7e007d433c08,0x880087443c08,0x8f008d443c09,0x950093443c0a,0x9e009b453c0a,0xa400a1453c0b,0xb200af463c0c,0xb900b5463c0d,0xbf00bb463c0e,0xc600c2473c0e,0xcc00c8473c0f,0xd900d4483c10,0xe000d9483c11,0xec00e5493c12,0xf700f04a3c13,0xfe00f64a3c14,0x10901004b3c15,0x11001064b3c16,0x114010b4c3c16,0x11b01104c3c17,0x126011a4d3c18,0x12c011f4d3c19,0x13001244e3c19,0x13701294e3c1a,0x14101334f3c1b,0x14c013c503c1c,0x1520141503c1d]
  | 61 => #[0x1560145513c1d,0x15c014a513c1e,0x160014e523c1e,0x1660153523c1f,0x170015b533c20,0x1770160533c21,0x17a0164543c21,0x1810169543c22,0x184016c553c22,0x18a0171553c23,0x1940179563c24,0x19e0181573c25,0x1a70189583c26,0x1ae018d583c27,0x1b10190593c27,0x1b70195593c28,0x1c0019c5a3c29,0x1c3019f5b3c29,0x1ca01a45b3c2a,0x1d301ab5c3c2b,0x1d901af5c3c2c,0x1dc01b15d3c2c,0x1e301b65d3c2d,0x1e501b85e3c2d,0x1ef01bf5f3c2e,0x1f501c35f3c2f,0x1f801c5603c2f,0x1fe01c9603c30,0x20101cc613c30,0x20701d0613c31,0x21001d6623c32,0x21901db633c33,0x22201e1643c34,0x22b01e7653c35,0x23401ec663c36,0x23a01ef663c37,0x23d01f1673c37,0x24301f4673c38,0x24601f6683c38,0x24c01f9683c39,0x24e01fb693c39,0x25501fe693c3a,0x25701ff6a3c3a,0x25e02026a3c3b,0x26002046b3c3b,0x26602066b3c3c,0x26802086c3c3c,0x26f020a6c3c3d,0x276020b6d3b3e,0x278020e6d3c3e,0x27c020d6d3b3f,0x27a020b6c3b3f,0x27402096c3b3e,0x27202086b3b3e,0x26902046a3b3d,0x2670203693b3d,0x2600200693b3c,0x25e01ff683b3c,0x25801fc683b3b,0x25501fa673b3b,0x24f01f7673b3a,0x24b01f3663a3a,0x24d01f6663b3a,0x24201ee653a39]
  | 62 => #[0x24001ed643a39,0x23a01ea643a38,0x23701e8633a38,0x23101e5633a37,0x22e01e3623a37,0x22801df623a36,0x22501dd613a36,0x21f01da613a35,0x21c01d8603a35,0x21301d25f3a34,0x20d01cf5f3a33,0x20a01cc5e3a33,0x20401c95e3a32,0x20101c65d3a32,0x1fa01c25d3a31,0x1f801c05c3a31,0x1f101bc5c3a30,0x1ee01ba5b3a30,0x1e801b65b3a2f,0x1e501b35a3a2f,0x1df01af5a3a2e,0x1dc01ac593a2e,0x1d501a8593a2d,0x1cc01a1583a2c,0x1c2019a573a2b,0x1c1019857392b,0x1b90193563a2a,0x1ae018a553929,0x1a80185553928,0x1a50182543928,0x19e017d543927,0x19b017a533927,0x1940176533926,0x1910172523926,0x18b016e523925,0x1840169523924,0x1810165513924,0x17a0160513923,0x177015d503923,0x1700158503922,0x16c01544f3922,0x166014f4f3921,0x15f014a4f3920,0x15c01464e3920,0x15501414e391f,0x151013d4d391f,0x14b01384d391e,0x140012f4c391d,0x13901294c391c,0x12f011f4b391b,0x128011a4b391a,0x12301164a391a,0x11d01104a3919,0x11c010f4a3819,0x1110106493918,0x10b0100493917,0xff00f4483816,0xf800ef483815,0xf300e9473815,0xec00e3473814,0xe500dd473813,0xdf00d8463813,0xd900d2463812,0xd200cb463811]
  | 63 => #[0xcb00c5453811,0xc500bf453810,0xbe00b945380f,0xb700b244380f,0xb000ab44380e,0xa900a544380d,0x9a009643380c,0x92009043380b,0x8b008943380a,0x7a0078423809,0x730071423808,0x6c006a423807,0x570056413806,0x570055413706,0x4f004e413805,0x470047413704,0x270027403703,0x1c001c403702,0xf000f403701,0x403700,0x3f3700,0x3f3701,0x3f3702,0x3f3703,0x3e3704,0x3e3705,0x3e3706,0x1600143e3707,0x2d002c3e3708,0x3d003b3e3709,0x4b00493e370a,0x5700543e370b,0x5700543e360b,0x62005f3e360c,0x6d00693e360d,0x5e005b3d360d,0x7700733e360e,0x7500703d360f,0x81007c3e360f,0x8b00853e3610,0x94008e3e3611,0x9e00973e3612,0xa7009f3e3613,0xaf00a73e3614,0xb800af3e3615,0xc100b73e3616,0xc900bf3e3617,0xd200c63e3618,0xd900cd3f3618,0xe100d53f3619,0xe900dc3f361a,0xf000e23f351b,0xf800e93f351c,0x10600f540351d,0x10e00fc40351e,0x116010240351f,0x11d0109403520,0x122010d413520,0x1290113413521,0x131011a413522,0x13d0124423523,0x144012a423524,0x14c0130423525,0x1570139433526]
  | 64 => #[0x1560138433426,0x1620143443527,0x1690148443528,0x1680147443428,0x1730150453429,0x17a015545342a,0x185015d46342b,0x18c016346342c,0x190016647342c,0x197016b47342d,0x1a1017348342e,0x1ab017a49342f,0x1b2017f493430,0x1b601824a3430,0x1b401804a3330,0x1bd01864a3431,0x1c001894b3431,0x1c5018b4b3332,0x1cf01924c3333,0x1d901994d3334,0x1e3019f4e3335,0x1ec01a54f3336,0x1ef01a8503336,0x1f601ab503337,0x1f901ad513337,0x1ff01b1513338,0x1fe01ae513238,0x20201b3523338,0x20901b7523339,0x20a01b5533239,0x21301bb54323a,0x21d01bf55323b,0x21f01c156323b,0x22801c657323c,0x22b01c758323c,0x23101ca58323d,0x23401cc59323d,0x23201c859313d,0x23401c95a313d,0x23d01cd5b313e,0x24001cf5c313e,0x24201d05d313e,0x24801d25d313f,0x24b01d35e313f,0x24901cf5e303f,0x24d01d55f313f,0x24b01d05f303f,0x24d01d160303f,0x25001d361303f,0x25201d462303f,0x25401d563303f,0x25201d0632f3f,0x24c01cf632f3e,0x24e01d0642f3e,0x24a01d0652f3d,0x24401ce652f3c,0x24201c9652e3c,0x23c01c8652e3b,0x23601c6652e3a,0x23001c5652e39,0x22a01c3652e38,0x22901bf652d38,0x22301bd652d37,0x22001bc642d37]
  | 65 => #[0x21a01ba642d36,0x21401b8642d35,0x20e01b6642d34,0x20c01b4632d34,0x20601b2632d33,0x1ff01ad632c32,0x1fc01ab622c32,0x1f601a9622c31,0x1f001a6622c30,0x1ee01a4612c30,0x1e801a2612c2f,0x1df019d602c2e,0x1d9019a602c2d,0x1d101955f2c2c,0x1cb01935f2c2b,0x1ca01905f2b2b,0x1c7018e5e2b2b,0x1c1018b5e2b2a,0x1bb01885e2b29,0x1b801855d2b29,0x1b301825d2b28,0x1aa017c5c2b27,0x1a401795c2b26,0x1a101765b2b26,0x19c01735b2b25,0x19801705a2b25,0x193016d5a2b24,0x18a0166592b23,0x1890164592a23,0x180015e582a22,0x17a015a582a21,0x1770157572a21,0x1710153572a20,0x168014c562a1f,0x1620148562a1e,0x1590141552a1d,0x1500139542a1c,0x149013454291b,0x1460131532a1b,0x141012d532a1a,0x1360124522919,0x12d011c512918,0x1230114502917,0x11d010f502916,0x11301074f2915,0x10900fd4e2914,0x10400f94e2913,0xf900f04d2912,0xf400eb4c2912,0xee00e54c2811,0xe300db4b2810,0xde00d74b280f,0xd800d14a280f,0xd300cd4a280e,0xc700c249280d,0xc200bd49280c,0xbb00b648280c,0xb600b248280b,0xa900a647280a,0x9c0099462709,0x970095462808,0x8e008c452808,0x890087452707,0x7a0078442706]
  | 66 => #[0x690068432705,0x640063432704,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0x402700,0x3f2700,0x3f2600,0x3e2601,0x3d2602,0x3d2603,0x3c2603,0x3c2604,0x3b2605,0x3a2606,0x3a2607,0x392608,0x392508,0x382509,0x38250a,0x37250a,0x37250b,0x37250c,0x36250c,0x36250d,0x35250d,0x35250e,0x35250f,0x342510,0x342410,0x332511,0x332512,0x332412,0x322413,0x322414,0x312415,0x312416,0x302417,0x302418,0x2f2419,0x2f241a,0x2f231a,0x2e231b,0x3000212e231c,0x4b003a2e231d,0x4e003c2d231e,0x62004e2d231f,0x6600502c2320,0x7700602c2321,0x83006a2c2222,0x86006c2b2223,0x9400782b2224,0xa100832b2225,0xad008e2b2226,0xb100902a2227,0xbd009a2a2228,0xba00962a2128,0xc5009f2a2129,0xd000a82a212a,0xdb00b12a212b,0xe500b92a212c,0xef00c02a212d,0xf900c82a212e]
  | 67 => #[0xf600c42a202e,0x10000cb2a202f,0x10900d22a2030,0x11200d92a2031,0x11b00df2a2032,0x12400e52a2033,0x12100e12a1f33,0x12a00e72a1f34,0x12f00eb2b1f34,0x13800f12b1f35,0x14000f62b1f36,0x14500fa2c1f36,0x14d00ff2c1f37,0x15300ff2c1e38,0x15701032d1e38,0x15f01072d1e39,0x16b010f2e1e3a,0x17701162f1e3b,0x17401102f1d3b,0x1800117301d3c,0x184011a311d3c,0x18b011d311d3d,0x18f0120321d3d,0x18f011c331c3d,0x196011f331c3e,0x19a0122341c3e,0x19e0124351c3e,0x1a50126351c3f,0x1a80129361c3f,0x1a90124371b3f,0x1ac0126381b3f,0x1b00128391b3f,0x1b3012a3a1b3f,0x1b7012c3b1b3f,0x1b301253b1a3f,0x1b601263c1a3f,0x1ba01283d1a3f,0x1bd01293e1a3f,0x1ba012a3f1a3e,0x1b701223f193e,0x1ba012440193e,0x1bd012541193e,0x1ba012542193d,0x1bd012643193d,0x1b7012543193c,0x1b6011e44183c,0x1b9011f45183c,0x1b3011f45183b,0x1b6012046183b,0x1b0011f46183a,0x1b3012047183a,0x1b0011847173a,0x1ad0118481739,0x1a80117481738,0x1ab0118491738,0x1a50118491737,0x1a501104a1637,0x1a801184a1737,0x1a201184a1736,0x19f010f4a1636,0x19d01104b1635,0x197010f4b1634,0x19501104c1633,0x19201074c1533]
  | 68 => #[0x18d01064c1532,0x18a01074d1531,0x18501064d1530,0x18001064d152f,0x17e01064e152e,0x17600fd4e142d,0x17100fd4e142c,0x16c00fc4e142b,0x16600fc4e142a,0x16100fc4e1429,0x15c00fb4e1428,0x15500f24e1327,0x14f00f24e1326,0x14a00f14e1325,0x14500f14e1324,0x14000f04e1323,0x13e00e74e1223,0x13b00ef4e1322,0x13500e74e1221,0x12b00e54d1220,0x12700e44d121f,0x12200e34d121e,0x11d00e24d121d,0x11800e14d121c,0x11600da4d111c,0x10d00d74c111b,0x10800d64c111a,0x10300d54c1119,0xfa00d14b1118,0xf500cf4b1117,0xf000ce4b1116,0xec00cc4b1115,0xe600c84a1115,0xe000c24a1014,0xdc00c04a1013,0xd100ba491012,0xcd00b7491011,0xc200af481010,0xbd00ad48100f,0xbc00ab480f0f,0xb900ab48100e,0xb200a447100e,0xac009f470f0d,0xa8009d470f0c,0xa00095460f0c,0x9c0093460f0b,0x8f0087450f0a,0x8b0084450f09,0x7d0078440f08,0x780074440f07,0x780074440e07,0x680065430e06,0x640062430e05,0x520051420e04,0x4f004f420e03,0x3c003b410e03,0x380038410e02,0x380038410e01,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d00,0x3e0d00,0x3e0d01]
  | 69 => #[0x3d0d02,0x3d0d03,0x3c0d04,0x3b0d04,0x3b0c05,0x3b0d06,0x3a0d07,0x390c07,0x390c08,0x380c09,0x370c0a,0x370c0b,0x360c0c,0x350c0d,0x350b0d,0x340b0e,0x340b0f,0x330b0f,0x330b10,0x320b11,0x310b12,0x300b13,0x300b14,0x2f0b15,0x2f0a15,0x2e0a16,0x2e0a17,0x2d0a17,0x2c0a18,0x2c0a19,0x2b0a1a,0x2b091a,0x2a0a1b,0x2a0a1c,0x29091c,0x29091d,0x28091e,0x27091f,0x270920,0x260920,0x260921,0x250821,0x250822,0x250823,0x240823,0x240824,0x230824,0x230825,0x220825,0x220726,0x220826,0x210827,0x210728,0x200728,0x200729,0x1f072a,0x1f072b,0x1e072b,0x1e072c,0x1d062c,0x1d062d,0x1c062e,0x1c062f,0x1b062f]
  | 70 => #[0x1b0630,0x1a0630,0x1a0631,0x190631,0x190531,0x190532,0x190533,0x180533,0x180534,0x170534,0x170435,0x160436,0x160437,0x150437,0x150438,0x140438,0x140439,0x140339,0x14033a,0x13033a,0x13033b,0x13023b,0x13023c,0x13023d,0x13013d,0x13013e,0x14013e,0x14003e,0x14013f,0x14003f,0x15003f,0x16003f,0x17003f,0x18003f,0x19003f,0x19003e,0x1a003e,0x1b003e,0x1c003d,0x1d003d,0x1d003c,0x1e003c,0x1f003c,0x1f003b,0x20003b,0x21003b,0x21003a,0x22003a,0x220039,0x230039,0x240039,0x240038,0x250037,0x260037,0x240003350225,0x3e000a360225,0x330007360224,0x48000d370224,0x3e000a370223,0x48000e380222,0x3f000b380221,0x500016380320,0x60001d390320,0x41000d39021f]
  | 71 => #[0x58001a39031f,0x5f001e3a031e,0x58001c3a031d,0x4f00193a031c,0x5f00203b031c,0x58001e3b031b,0x50001c3b031a,0x5d00273b041a,0x64002c3c0419,0x5d002a3c0418,0x5500273c0417,0x65002f3d0417,0x5e002d3d0416,0x57002b3d0415,0x4f00283d0414,0x59002f3e0413,0x52002d3e0412,0x5800363e0512,0x5100333e0511,0x49002f3e0510,0x5400393f050f,0x4e00363f050e,0x4700323f050d,0x4a00383f060d,0x4300333f060c,0x3b002e3f060b,0x3200273f060a,0x2900203f0609,0x3d0035400608,0x370030400607,0x30002b400606,0x290026400605,0x230021400704,0x1c001a400703,0x130013400702,0xb000b400701,0x400700,0x3f0700,0x3f0800,0x3f0801,0x3f0701,0x3f0802,0x3f0803,0x3f0804,0x3e0804,0x3e0805,0x3e0806,0x3e0807,0x3e0907,0x3e0908,0x3d0909,0x3d090a,0x3d090b,0x3c090c,0x3c090d,0x3c0a0e,0x3b090f,0x3b0a0f,0x3b0a10,0x3a0a11,0x3a0a12,0x2500153a0a13,0xc0003390a14,0x330020390b15]
  | 72 => #[0x380b15,0x270015380b16,0x3b0024380b17,0x170008370b17,0x32001c370b18,0x430029370b19,0x280013360b19,0x3d0023360b1a,0x36001c350b1b,0x480029350b1c,0x4f0031350c1c,0x4b002c340c1d,0x590037340c1e,0x470028330c1e,0x570033330c1f,0x540030320c20,0x62003a320c21,0x52002d310c21,0x67003f310d22,0x580032300d22,0x5f0035300c23,0x66003d300d23,0x66003b2f0d24,0x7300442f0d25,0x6500392e0d25,0x7200422e0d26,0x7200412d0d27,0x7a00482c0e28,0x7b00472b0e29,0x87004f2b0e2a,0x7c00462a0e2a,0x7d0046290e2b,0x8a004e290e2c,0x7e0045280e2c,0x8b004e280e2d,0x800045270e2d,0x940056270f2e,0x960056260f2f,0x8c004e250f2f,0x980056250f30,0x9b0056240f31,0x91004f230f31,0xa5005f231032,0x9b0058221032,0x9f0057220f33,0xa7005f221033,0x9e0058211033,0xaa0060211034,0xa10059201034,0xa4005a1f1035,0xa7005b1e1036,0xaf00631e1136,0xb300641d1137,0xb600651c1138,0xad005f1b1138,0xba00671b1139,0xb100601a1139,0xbd00681a113a,0xbd006a19123a,0xc1006b18123b,0xb9006517123b,0xc5006d17123c,0xc5006f16133c,0xbd006716123c]
  | 73 => #[0xbd006915133c,0xca007115133d,0xc2006b14133d,0xce007314133e,0xc6006d13133e,0xce007513143e,0xc7006f12143e,0xd3007712143f,0xcb007111143f,0xd3007a11153f,0xcc007410153f,0xd3007c10163f,0xc6007310163e,0xce007b10173e,0xc0007210173d,0xc8007811173d,0xcf007f11183d,0xc2007611183c,0xca007d12183c,0xbd007312183b,0xc5007a13183b,0xb7007013183a,0xbe007713193a,0xb80074141939,0xaa006a141938,0xb30071151938,0xa50066151937,0x9f0063161936,0xa6006a161a36,0x96005e161a35,0xa00066171a35,0x90005a171a34,0x9a0063181a34,0x8a0056181a33,0x840053191a32,0x79004b191b31,0x8500551a1b31,0x7200471a1b30,0x7f00521b1b30,0x6c00421b1b2f,0x66003e1c1b2e,0x4d002a1c1b2d,0x5f00391d1b2d,0x4500241d1b2c,0x4e002c1d1c2c,0x60003b1e1c2c,0x4600261e1c2b,0x3d00201f1c2a,0x340019201c29,0x290012211c28,0x1c0009221c27,0x231c26,0x1f000c231d26,0x231d25,0xc0002241d25,0x251d24,0x251d23,0x261d22,0x271d21,0x281d20,0x281d1f,0x291e1f,0x291e1e,0x2a1e1e]
  | 74 => #[0x2a1e1d,0x2b1e1c,0x2c1e1b,0x2c1e1a,0x2d1e1a,0x2d1e19,0x2e1e19,0x2e1e18,0x2f1f17,0x301f16,0x301f15,0x311f15,0x311f14,0x321f14,0x321f13,0x331f12,0x341f11,0x341f10,0x352010,0x35200f,0x36200e,0x36200d,0x37200d,0x37200c,0x38200c,0x38200b,0x38200a,0x39200a,0x392009,0x3a2008,0x3a2108,0x3b2107,0x3b2106,0x3c2105,0x3c2104,0x3d2103,0x3d2102,0x3e2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x390039412202,0x3e003e412203,0x450044412204,0x550055422204,0x5b005a422205,0x61005f422206,0x6d006c432206,0x730071432307,0x790077432308,0x890086442309,0x8f008b44230a,0x94009044230b,0xa3009e45230c,0xa900a345230d,0xaf00a845230e,0xb500ad45230f,0xb500ae45240f,0xc200ba462410,0xc800bf462411,0xce00c4462412,0xd400c9462413,0xe100d4472414]
  | 75 => #[0xe700d9472415,0xed00de472416,0xf300e3472417,0xfa00e9472518,0xff00ed472419,0x10000ee472519,0x10600f347251a,0x10d00f847251b,0x11200fd48251b,0x118010148251c,0x11e010648251d,0x124010b48251e,0x12b010f48251f,0x1310114482520,0x1340116472621,0x13b011b472622,0x1410120472623,0x1480124472624,0x14e0129472625,0x155012d472626,0x15b0131472627,0x1590130462727,0x1600135462728,0x1660139462729,0x16d013d46272a,0x170013e45272b,0x177014345272c,0x17d014745272d,0x17a014444272d,0x182014b44282e,0x189014f44282f,0x188014c44272f,0x18d0150432830,0x1940154432831,0x1970155422832,0x19e0159422833,0x19b0157412833,0x1a2015a412834,0x1a1015b402934,0x1a8015f402935,0x1a4015c3f2935,0x1ab01603f2936,0x1af01613e2937,0x1b601653e2938,0x1b201623d2938,0x1b801673c2a39,0x1b301613b2939,0x1bc01683b2a3a,0x1b901653a2a3a,0x1c001693a2a3b,0x1bd0167392a3b,0x1b90164382a3b,0x1c10168382a3c,0x1bd0165372a3c,0x1bf0169372b3c,0x1c4016a362b3d,0x1c00168352b3d,0x1c40169342b3e,0x1c10166332b3e,0x1bd0164322b3e,0x1c20165312b3f,0x1c40169312c3f,0x1c10166302c3f,0x1bd01632f2c3f]
  | 76 => #[0x1ba01602e2c3f,0x1b6015e2d2c3f,0x1b2015b2c2c3f,0x1af01582b2c3f,0x1b1015b2b2d3f,0x1ae01582a2d3f,0x1aa0155292d3f,0x1a10150292d3e,0x19d014d282d3e,0x19a0149272d3e,0x18d0140262d3d,0x18f0144262e3d,0x18b0140252e3d,0x182013a252e3c,0x17e0137242e3c,0x1750130242e3b,0x171012c232e3b,0x1670126232e3a,0x16a0129232f3a,0x1600122232f39,0x15c011e222f39,0x1520117222f38,0x1480110222f37,0x13e0108222f36,0x1340101222f35,0x1360103223035,0x12c00fb223034,0x12200f3223033,0x11700eb223032,0x10d00e2223031,0x10200d9223030,0xf600d022302f,0xeb00c622302e,0xf300cf23312e,0xe800c523312d,0xe600c223302d,0xdc00bb23312c,0xcf00b023312b,0xd700b724312b,0xca00ac24312a,0xbd00a1243129,0xaf0095243128,0xb8009d253128,0xaa0091253127,0x9c0083253126,0xa5008d263126,0x96007f263125,0x860070263124,0x880073263224,0x83006f273223,0x71005e273222,0x6b0059283221,0x550045283220,0x650054293220,0x4e003f29321f,0x4800392a321e,0x2300172a321d,0x14000a2b321c,0x200012b321b,0x2c321a,0x600032c331a,0x100012c3319,0x2d3318,0x2e3317]
  | 77 => #[0x2f3316,0x2f3315,0x303314,0x303313,0x313313,0x313312,0x323311,0x323310,0x33330f,0x34330f,0x34330e,0x35340d,0x36340c,0x36340b,0x37340a,0x383409,0x383408,0x393407,0x3a3407,0x3a3406,0x3a3405,0x3b3405,0x3c3404,0x3c3403,0x3d3402,0x3e3401,0x3e3400,0x3f3500,0x403500,0x380038413501,0x3a003a413502,0x520051423503,0x650065433504,0x6b006a433505,0x760075443505,0x7b007a443506,0x860085453506,0x8b0089453507,0x990097463508,0x9f009d463509,0xa700a5473509,0xdd00d84a360f,0xe300dd4b360f,0xee00e84c3610,0xf400ed4c3611,0xff00f74d3612,0x10500fc4d3613,0x10a01014e3613,0x10f01064e3614,0x11a01104f3615,0x1240119503616,0x168015455371e,0x16e015955371f,0x172015c56371f,0x1780161563720,0x1810169573721,0x187016d573722,0x18d0172573723,0x1910175583723,0x1970179583724,0x19a017c593724,0x1d501a85c382c,0x1df01af5d382d,0x1e501b35d382e]
  | 78 => #[0x1eb01b75d382f,0x22501da5f3937,0x22c01de5f3938,0x22a01dc5e3938,0x3d00393b3c0d,0x2500223b3c0c,0x3b3c0a,0x3c3c08,0x3c3c07,0x3d3c06,0x3d3c05,0x3d3c04,0x3e3c03,0x3e3c02,0x3e3c01,0x3f3c01,0x580057423c04,0x710070433c06,0xac00a9463c0b,0xc000bc473c0d,0xd300ce483c0f,0xdf00da493c10,0xe500df493c11,0xf100ea4a3c12,0xfd00f54b3c13,0x10300fb4b3c14,0x10e01054c3c15,0x11f01154d3c17,0x12a011e4e3c18,0x13501284f3c19,0x13b012d4f3c1a,0x1450137503c1b,0x16a0156533c1f,0x174015f543c20,0x17e0167553c21,0x18e0174563c23,0x197017c573c24,0x1a10184583c25,0x1aa018c593c26,0x1b401935a3c27,0x1ba01985a3c28,0x1cd01a65c3c2a,0x1d601ad5d3c2b,0x1df01b45e3c2c,0x1e801bb5f3c2d,0x1f101c1603c2e,0x20a01d2623c31,0x21301d8633c32,0x21c01dd643c33,0x22501e3653c34,0x22e01e9663c35,0x23601ee673c36,0x278020a6b3b3f,0x27002066a3b3e,0x2650201683b3d,0x25c01fd673b3c,0x25301f9663b3b,0x24901f1653a3a,0x24a01f4653b3a,0x23e01eb633a39,0x23501e6623a38,0x22c01e1613a37,0x22301db603a36,0x21a01d65f3a35]
  | 79 => #[0x21101d05e3a34,0x20701ca5d3a33,0x1fe01c45c3a32,0x1f501be5b3a31,0x1ec01b75a3a30,0x1e201b1593a2f,0x1d901aa583a2e,0x1d201a6583a2d,0x1cf01a3573a2d,0x1c9019e573a2c,0x1c6019c563a2c,0x1bf0197563a2b,0x1be019656392b,0x1b60190553a2a,0x1ab0187543929,0x1a1017f533928,0x1980177523927,0x18e016f513926,0x187016a513925,0x17d0162503924,0x17301594f3923,0x16901514e3922,0x162014c4e3921,0x15801434d3920,0x14d01394c391f,0x14701344c391e,0x13c012b4b391d,0x13501254b391c,0x12a011b4a391b,0x11f011149391a,0x118010b493919,0x118010b493819,0x10d0101483918,0x10600fb483917,0xf900ef473816,0xe600de463814,0xd200cb453812,0xbe00b8443810,0xa800a443380e,0xa1009d43380d,0x89008642380b,0x82007f42380a,0x670065413808,0x5f005d413807,0x320031403704,0x3f3704,0x1a00193f3705,0xaf00a83f3613,0xb800af3f3614,0xc000b73f3615,0xc900bf3f3616,0xd100c63f3617,0xe000d4403618,0xe800db403619,0xf000e240361a,0xf700e840351b,0xfe00ee40351c,0x10300f441351c,0x10b00fa41351d,0x113010041351e,0x11a010741351f,0x11f010b42351f,0x1260112423520,0x12e0118423521]
  | 80 => #[0x13a0122433522,0x1410128433523,0x14c0132443524,0x1540137443525,0x15b013d443526,0x15f0141453526,0x15e013f453426,0x1660146453527,0x171014f463528,0x170014e463428,0x1770153463429,0x17a0156473429,0x181015c47342a,0x189016147342b,0x18c016448342b,0x193016948342c,0x196016c49342c,0x19d017149342d,0x1a801794a342e,0x1b201804b342f,0x1b901854b3430,0x1ba01854c3330,0x1c3018c4c3431,0x1c6018e4d3431,0x1cb01904d3332,0x1d501974e3333,0x1df019e4f3334,0x1e801a4503335,0x1f201aa513336,0x1f501ac523336,0x1fb01b0523337,0x1fe01b2533337,0x20501b5533338,0x20301b2533238,0x20701b7543338,0x20e01bb543339,0x20f01b9553239,0x21801be56323a,0x22201c357323b,0x22401c558323b,0x22d01c959323c,0x22f01cb5a323c,0x23601cd5a323d,0x23801cf5b323d,0x23701cb5b313d,0x23901cc5c313d,0x24401d15e313e,0x24701d35f313e,0x24f01d660313f,0x25101d761313f,0x25601d664303f,0x25701d2652f3f,0x25001d1652f3e,0x25301d2662f3e,0x24d01d1662f3d,0x24701cf662f3c,0x24501cb662e3c,0x23f01c9662e3b,0x23901c8662e3a,0x23301c6662e39,0x22d01c5662e38,0x22b01c0662d38,0x21d01bb652d36,0x21701ba652d35]
  | 81 => #[0x20901b4642d33,0x1f901aa632c31,0x1e2019f612c2e,0x1d40198602c2c,0x15f0145552a1e,0x119010b4f2916,0xff00f44d2913,0xa1009e46280a,0xe000e402701,0x392509,0x352510,0x342511,0x342512,0x332413,0x332414,0x322415,0x312417,0x302419,0x2c001e2f231b,0x4800382f231c,0x5f004c2e231e,0x71005c2e231f,0x73005e2d2320,0x83006b2d2321,0x8e00742d2222,0x9b00802d2223,0x9e00812c2224,0xaa008c2c2225,0xb600962c2226,0xc1009f2c2227,0xcc00a82c2228,0xc900a52c2128,0xd400ad2c2129,0xcd00a72b2129,0xd700af2b212a,0xe200b72b212b,0xec00bf2b212c,0xf500c62b212d,0xff00cd2b212e,0xfc00ca2b202e,0x10500d12b202f,0x10b00d62c202f,0x11400dc2c2030,0x11d00e22c2031,0x12600e82c2032,0x12f00ee2c2033,0x12c00ea2c1f33,0x13900f42d1f34,0x14200f92d1f35,0x14a00fe2d1f36,0x14f01022e1f36,0x15701062e1f37,0x15c01062e1e38,0x160010a2f1e38,0x168010e2f1e39,0x16c0111301e39,0x1740115301e3a,0x1780118311e3a,0x17f011c311e3b,0x17c0116311d3b,0x1800119321d3b,0x187011d321d3c,0x18b011f331d3c,0x1960125341d3d]
  | 82 => #[0x19a0127351d3d,0x1970121351c3d,0x1a20126361c3e,0x1a50128371c3e,0x1a9012a381c3e,0x1b0012d381c3f,0x1b3012f391c3f,0x1ba012d3c1b3f,0x1bd012f3d1b3f,0x1c0012b3f1a3f,0x1c4012c401a3f,0x1c7012d411a3f,0x1c1012c411a3e,0x1c3012e421a3e,0x1c0012642193e,0x1c3012743193e,0x1c6012844193e,0x1c0012744193d,0x1c3012845193d,0x1c6012946193d,0x1c0012846193c,0x1bc012046183c,0x1bf012147183c,0x1bc012148183b,0x1bf012249183b,0x1b9012249183a,0x1b9011a4a173a,0x1b301194a1739,0x1b6011a4b1739,0x1b1011a4b1738,0x1ae011a4c1737,0x1ab01114c1637,0x1a9011a4c1736,0x1a501114c1636,0x1a901114d1636,0x1a301114d1635,0x19e01114d1634,0x1a101114e1634,0x19b01114e1633,0x19801084e1533,0x19301084e1532,0x18e01074e1531,0x19101084f1531,0x18c01084f1530,0x18701074f152f,0x18101074f152e,0x17900fe4f142d,0x17400fd4f142c,0x16f00fd4f142b,0x17300fe50142b,0x16e00fe50142a,0x16800fd501429,0x16300fd501428,0x15c00f3501327,0x15700f3501326,0x14e00f24f1325,0x14900f24f1324,0x14400f14f1323,0x14200e84f1223,0x14000f14f1322,0x13900e84f1221,0x13400e74f1220,0x12b00e64e121f,0x12600e54e121e]
  | 83 => #[0x12100e44e121d,0x11d00e44e121c,0x11200da4d111b,0x10d00d94d111a,0x10800d84d1119,0xff00d44c1118,0xfa00d34c1117,0xe600c64b1014,0xd700bf4a1012,0xc800b5491010,0x980090460f0a,0x870081450f08,0x740071440e06,0x610061430e04,0x3c0d03,0x3a0d06,0x380c08,0x360c0b,0x150439,0x150339,0x14033b,0x14023b,0x14023c,0x14023d,0x14013d,0x15013e,0x15003e,0x15013f,0x1a003f,0x1b003f,0x1c003e,0x1d003e,0x1e003d,0x1f003d,0x20003c,0x21003c,0x22003b,0x23003b,0x23003a,0x24003a,0x250039,0x260038,0x270037,0x280037,0x1e0001360128,0x240002370126,0x51000f370225,0x580011380224,0x510010380223,0x5f0014390223,0x590013390222,0x510011390221,0x6d00223a0320,0x5300123a021f,0x7300243b031f,0x6d00233b031e,0x6600223b031d,0x6d00253c031c,0x6700243c031b,0x6000223c031a,0x7700343d041a,0x7100323d0419,0x6b00313d0418,0x7200353e0417]
  | 84 => #[0x6c00343e0416,0x6600333e0415,0x6000313e0414,0x6800363f0413,0x6200353f0412,0x67003f3f0512,0x61003d3f0511,0x5b003b3f0510,0x59003f40050d,0x5c004640060d,0x56004340060c,0x50004040060b,0x4a003d40060a,0x440039400609,0x3d0907,0x3d0908,0x3c090b,0x3b0a0e,0x3a0a0f,0x3a0a10,0x390a12,0x390a13,0x380a14,0x370b15,0x370b16,0x360b17,0x360b18,0x350b19,0x1c000a350b1a,0x50000340b1b,0x2f0016340b1c,0x140005330c1c,0x340019330c1d,0x2e0014320c1e,0x440024320c1f,0x280010310c1f,0x400020310c20,0x3d001d300c21,0x4500232f0d22,0x4d00272f0c23,0x4400212e0d23,0x56002e2e0d24,0x55002c2d0d25,0x55002b2c0d26,0x6500362c0d27,0x55002a2b0d27,0x6e003d2b0e28,0x5f00322a0e28,0x6e003d2a0e29,0x600032290e29,0x6f003c290e2a,0x610031280e2a,0x71003c280e2b,0x72003c270e2c,0x74003c260e2d,0x7f0045250f2e,0x810045240f2f,0x830046230f30,0x860046220f31,0x910050211032,0x8b0048200f33,0x940051201033,0x9700521f1034,0x8d004a1e1034]
  | 85 => #[0x9b00531e1035,0x90004b1d1035,0x9e00541d1036,0xa6005c1d1136,0x9d00551c1136,0xaa005e1c1137,0xa100571b1137,0xa400581a1138,0xa8005a191139,0xac005b18113a,0xb5006418123a,0xac005d17123a,0xb0005f16123b,0xb5006115123c,0xac005a14123c,0xb5006314133c,0xba006513133d,0xbe006712133e,0xbf006911143e,0xc4006c10143f,0x79004e1c1b2f,0x5800341e1b2c,0x5900371f1c2b,0x520032201c2a,0x4c002d211c29,0x450028221c28,0x3e0023231c27,0x380020251d25,0x261d23,0x271d22,0x281d21,0x291d20,0x291d1f,0x2b1e1e,0x2b1e1d,0x2c1e1c,0x2d1e1b,0x2f1e19,0x2f1e18,0x301f17,0x331f13,0x341f12,0x351f10,0x36200f,0x3a2009,0x3d2104,0x3e2102,0x670065422307,0x7f007c432309,0x85008243230a,0x9b009644230c,0xa1009b44230d,0xbb00b3452410,0xc200b9452411,0xc800be452412,0xdb00cf462414,0xe100d4462415,0xe700d9462416,0xed00de462417,0xf500e4462518,0xfa00e8462419,0xfb00e9462519,0x10100ee46251a,0x10800f346251b]
  | 86 => #[0x10e00f846251c,0x11500fd46251d,0x11b010246251e,0x122010746251f,0x128010c462520,0x1300112462621,0x1360117462622,0x13d011c462623,0x1440120462624,0x14a0125462625,0x1460121452625,0x14d0126452626,0x154012a452627,0x155012d452727,0x15c0131452728,0x15f0132442729,0x165013744272a,0x16c013b44272b,0x169013843272b,0x16f013c43272c,0x176014143272d,0x17b014442282e,0x182014942282f,0x181014642272f,0x186014a412830,0x18d014e412831,0x1900150402832,0x19401513f2833,0x19b01553f2834,0x19701523e2834,0x19901553e2934,0x1a001593e2935,0x19d01563d2935,0x1a4015a3d2936,0x1a001573c2936,0x1a8015b3c2937,0x1a401583b2937,0x1ab015d3b2938,0x1a8015a3a2938,0x1ae015e392a39,0x1ab015b392939,0x1b50163392a3a,0x1b20160382a3a,0x1ae015d372a3a,0x1b60161372a3b,0x1b2015e362a3b,0x1ba0162362a3c,0x1b60160352a3c,0x1b3015d342a3c,0x1b50160342b3c,0x1b90162332b3d,0x1b6015f322b3d,0x1ba0161312b3e,0x1b6015e302b3e,0x1b3015b2f2b3e,0x1bb01602f2b3f,0x1b7015d2e2b3f,0x1ab01552a2c3f,0x1a70151292c3f,0x1a60152282d3f,0x1a2014f272d3f,0x1960146262d3e,0x1920143252d3e,0x18e013f242d3e]
  | 87 => #[0x1850139242d3d,0x187013d242e3d,0x1830139232e3d,0x17a0133232e3c,0x176012f222e3c,0x16c0129222e3b,0x1680125212e3b,0x15e011e212e3a,0x1610121212f3a,0x157011a212f39,0x1520116202f39,0x148010e202f38,0x13e0107202f37,0x13400ff202f36,0x12a00f7202f35,0x12c00fa203035,0x12200f2203034,0x11700e9203033,0x10c00e0203032,0x10100d7203031,0x10700dd213031,0xfb00d3213030,0xf000ca21302f,0xe400c021302e,0xe600c221312e,0xe100be22312d,0xdf00bc22302d,0xd500b422312c,0xc800a922312b,0xc200a523312a,0xb50099233129,0xa6008c233128,0xa10088243127,0x91007a243126,0x8c0075253125,0x7a0065253124,0x770063263223,0x5c004a273221,0x38002928321f,0x2e002129321e,0x9000629321d,0x600032a321c,0x2b321a,0x2d3317,0x2e3316,0xe900e24b3610,0x115010b4e3615,0x12001154f3616,0x164015054371e,0x174015d553720,0x17e0165563721,0x184016a563722,0x1d301a65b382c,0x1dc01ac5c382d,0x1e201b05c382e,0x1e901b45c382f,0x22101d65d3937,0x22701da5d3938,0x1b00183a3c0d,0x3a3c0c,0x3b3c08,0x3c3c06,0x3d3c03]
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
  k < 5631 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5600 : ∀ i : Fin 31, validPacked (5600+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5631) : validPacked i := by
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
def localPhase0 : Phase := ⟨366,36,896,32⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1800170017001600160015001400140013001200110010000f000e000e000d,0x260025002400230022002100210020001f001e001d001d001c001b001a0019,0x330032003100310030002e002f002e002d002c002b002a0029002800280027,0x3f003e003d003d003c003c003b003a00390038003800370036003500350034,0x47004600460046004500450045004400440043004300430042004100410040,0x50004f004f004e004e004d004d004c004b004b004b004a0049004800470047,0x55005500540054005400540054005400530052005200520052005100510050,0x56005600560056005600560056005600560055005500550055005500550055,0x58005800570057005700570056005600560056005600560056005600560056,0x5f005e005e005d005d005c005c005b005b005a005900590059005900590058,0x6700660066006500640064006400630063006300620061006100600060005f,0x72007100710070006f006e006e006d006d006c006c006b006a006900680068,0x7e007d007d007c007c007b007b007a00790078007700760075007500740073,0x8c008b008a0089008800870086008500840083008200810080007f007f007e,0x99009800980097009600950095009400930092009200910090008f008e008d,0xa700a700a600a500a400a300a200a100a0009f009e009d009c009b009b009a,0xb300b200b100b000b000af00af00ae00ad00ac00ac00ab00aa00aa00a900a8,0xbe00bd00bc00bc00bb00ba00ba00b900b800b700b700b700b600b500b500b4,0xcb00ca00c900c800c700c600c500c400c300c200c200c100c000bf00bf00be,0xd700d600d500d500d400d300d200d100d100d000cf00cf00ce00cd00cd00cc,0xe200e100e000df00df00de00de00dd00dc00db00da00da00d900d800d800d7,0xec00ec00eb00ea00e900e900e800e800e700e700e600e600e500e400e400e3,0xf600f600f500f500f500f400f300f200f100f000f000ef00ee00ed00ed00ed,0xff00ff00ff00fe00fd00fc00fc00fb00fa00f900f900f800f800f700f700f7,0x107010701070106010501040104010401030103010301020102010101000100,0x10e010e010e010e010d010c010b010a010a010a010901090109010801080108,0x112011301120112011201110111011101110110011001100110010f010f010f,0x118011801180118011701170117011701170117011701160115011501150114,0x11d011d011c011c011c011c011b011b011b011b011a01190119011a01190118,0x125012501240123012301230122012201210120011f011e011e011e011e011d,0x12f012f012f012e012d012d012c012b012a0129012901280128012701260126,0x13d013c013b013a013901380137013601350135013401330132013101310130,0x14901480147014601460145014401430142014201410140013f013e013e013d,0x155015501540153015201510150014f014e014e014d014c014c014b014b014a,0x1630163016201610160015f015e015e015d015c015b015a0159015801570156,0x170016f016e016d016d016c016b016b016a0169016901680167016601650164,0x17e017d017c017b017a01790178017701760175017501740173017201720171,0x18a01890188018801870186018501840184018301820182018101800180017f,0x193019301920192019101900190018f018f018e018d018d018c018b018b018a,0x19d019c019c019b019b019a019a019901990198019701960196019501950194,0x1a501a501a401a401a401a301a301a201a201a101a101a001a0019f019e019e,0x1ae01ae01ad01ad01ad01ac01ab01ab01aa01aa01aa01a901a801a701a601a6,0x1b501b501b501b401b201b301b201b201b101b101b101b101b001b001b001af,0x1bd01bc01bc01bc01bb01bb01bb01ba01ba01b901b801b801b701b701b701b6,0x1c401c401c401c301c301c301c201c201c101c101c001bf01bf01bf01be01be,0x1cc01cc01cb01ca01ca01c901c901c901c801c801c801c701c701c601c501c5,0x1d501d401d401d401d301d201d101d001d001d001cf01ce01cd01cd01cd01cd,0x1dd01dc01dc01dc01db01db01da01d901d901d801d701d701d701d601d601d6,0x1e501e501e401e301e201e201e201e101e101e001e001e001df01df01de01dd,0x1ed01ed01ec01ec01eb01eb01ea01ea01e901e901e801e801e701e701e601e6,0x1f701f701f601f601f501f401f401f301f301f201f101f001ef01ef01ef01ee,0x2040204020302020201020001ff01fe01fd01fd01fc01fc01fb01fa01f901f8,0x212021102110210020f020e020d020c020b020a020902080207020602060205,0x2210220021f021e021d021c021b021a02190218021802170216021502140213,0x22e022d022d022c022b022b022a022902280227022602250224022302230222,0x23c023b023a023902380237023702360236023502340233023202310230022f,0x24902480248024702460245024402430242024102410240023f023e023e023d,0x258025702560255025402540253025202510250024f024e024d024c024b024a,0x26402630262026202610260025f025e025e025d025c025b025a025902590258,0x270026f026e026e026d026d026c026c026b026a026a02690268026702660265,0x278027802780278027702760275027402740274027402730272027102710271,0x27d027d027c027c027c027b027b027b027b027b027a027a027a027a02790278,0x2830283028302820282028202820281027f0280027f027f027f027e027e027d,0x289028802870286028502850285028502850284028402840284028402830283,0x29102900290028f028f028e028d028d028c028c028b028a028a028a02890289,0x29c029b029b029a029a02990298029802970296029602950294029302920292,0x2a402a502a402a302a202a102a102a0029f029f029e029e029d029d029d029c,0x2b102b002b002af02ae02ad02ac02ab02ab02aa02aa02a902a802a802a702a6,0x2be02bd02bd02bc02bb02bb02ba02b902b802b702b602b502b402b302b202b1,0x2ca02c902c902c802c702c602c602c502c402c302c302c202c102c002c002bf,0x2d502d402d402d302d202d202d102d002d002cf02cf02ce02cd02cc02cc02cb,0x2e202e102e002df02de02dd02dc02db02da02da02d902d902d802d702d702d6,0x2ed02ec02ec02eb02ea02e902e802e702e702e602e502e502e402e402e402e3,0x2fa02f902f902f802f702f602f502f402f402f302f202f202f102f002ef02ee,0x30803070306030503040304030303020301030002ff02fe02fd02fc02fb02fb,0x3160315031503140313031203110310030f030e030d030c030b030b030a0309,0x32103210320031f031e031d031c031c031b031a031903190318031803170317,0x32e032d032d032c032b032a0329032803270326032503250324032303230322,0x3370337033603350334033403330332033203310331033103300330032f032e,0x33f033f033f033e033e033d033c033c033c033b033a03390338033803380337,0x346034603450346034603450344034403430343034303420342034203410340,0x348034803480348034803480348034803480348034703470347034703460346,0x34e034c034d034c034c034b034b034a034a034a034a034a034a034a03490348,0x35503540354035403530353035303530352035103500350034f034f034e034e,0x35e035e035d035c035b035a035a035903580358035803570357035703560355,0x36a0369036903680367036603650364036403630362036103610360035f035f,0x37603750374037303720371037103700370036f036f036e036e036d036c036b,0x383038203810380037f037f037e037d037c037b037a03790378037803770377,0x39203910390038f038e038e038d038c038b038a038903880387038603850384,0x3a103a003a0039f039e039d039c039b039a0399039803970396039503940393,0x3ad03ac03ab03aa03a903a803a803a703a603a603a503a403a403a303a203a2,0x3ba03b903b803b703b603b503b503b403b303b303b203b103b103b003af03ae,0x3c403c303c303c203c203c103c003c003bf03be03be03bd03bc03bc03bb03bb,0x3d003cf03cf03ce03cd03cd03cc03cc03cb03ca03c903c803c803c703c603c5,0x3db03da03d903d903d803d703d703d703d603d503d403d303d303d203d103d0,0x3e503e403e303e303e303e203e103e003e003df03df03df03de03dd03dc03dc,0x3f003ef03ef03ef03ee03ec03ed03ec03eb03ea03e903e803e803e703e603e6,0x3fb03fa03fa03fa03f903f903f803f703f703f603f503f403f303f203f103f0,0x40304020401040104000400040003ff03ff03fe03fe03fe03fd03fd03fc03fb,0x40a040a04090408040804070406040604060405040504050404040404040403,0x41004100410040f040f040f040e040e040e040e040d040c040c040b040b040b,0x418041804180417041504150416041504140413041204120411041104110410,0x41f041f041f041e041e041e041e041d041d041c041b041b041a041904190419,0x428042704270426042504250425042404240423042204210421042104200420,0x43404330433043204310430042f042f042e042e042d042c042b042a04290429,0x440043f043f043e043d043d043c043b043a0439043804370437043604360435,0x44d044c044b044a044904490448044704470446044504440443044204410440,0x45a045904590458045704560456045504540453045204510450044f044f044e,0x4690468046704660465046504640463046204610460045f045e045d045c045b,0x47704760475047504740473047204710470046f046e046d046c046b046a046a,0x48304820482048104810480047f047e047d047c047c047b047a047904780478,0x4910490048f048e048d048c048b048a04890488048804870487048604850484,0x49c049b049b049a049a04990499049804980497049604950494049304920492,0x4a604a604a504a504a404a304a304a204a204a104a0049f049f049e049d049c,0x4ae04ae04ae04ad04ad04ab04ab04ac04ab04aa04a904a804a804a704a704a7,0x4b604b504b404b304b304b204b204b204b204b104b104b104b104b004af04af,0x4bb04bb04ba04ba04ba04ba04b904b804b804b804b804b804b704b604b604b6,0x4bf04bf04bf04bf04be04be04be04bd04bd04bd04bc04bc04bc04bc04bb04bb,0x4c704c604c504c504c404c404c404c304c204c204c104c104c104c004c004c0,0x4d004cf04cf04ce04cd04cd04cd04cc04cb04ca04ca04ca04c904c904c804c7,0x4d904d804d704d704d604d604d604d504d404d304d304d204d104d104d104d0,0x4e304e204e204e104e004e004e004df04de04dd04dd04dc04db04db04da04d9,0x4ec04eb04eb04eb04ea04e904e904e804e804e704e704e704e604e504e404e4,0x4f704f604f604f504f504f404f404f304f204f204f104f004ef04ef04ee04ed,0x5010500050004ff04fe04fe04fd04fd04fc04fb04fb04fa04f904f904f804f8,0x50c050b050b050a050905080508050705060506050505040504050305030502,0x51605150514051305130512051105100510050f050e050e050d050c]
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

def localPhase1 : Phase := ⟨366,36,928,32⟩
def refs1 : Array ℕ := #[0x517000b000a0009000800070007000600050004000400030002000200010000,0x520051f051f051e051e051d0014051c051b00120011051a0519000e000e0518,0x26052d052c052b052a05290529052805270526052505250524052305220521,0x330032003100310030002e002e002e002d0530052f002a0029052e052e0027,0x3f003e003d003d003c003c003b003a00390038003800370036003500350034,0x47004600460046004500450045004400440043004300430042004100410040,0x50004f004f004e004e004d004d004c004b004b004b004a0049004800470047,0x55005500540054005400540054005400530052005200520052005100510050,0x56053205320056005605320532005600560531005500550055005500550055,0x534053405330533053305330532053205320532053205320532053205320056,0x536005e005e05350535005c005c005c005c005a005a005a005a005a005a0534,0x67006600660065006400640064006300630063006200610061006000600536,0x72053700710070006f006e006e006d006d006c006c006b006a006900680068,0x54105400540053f053f053e053e053d053c053b053a00760075053905380073,0x54e008b054d054c054b054a0549054805470546054505440543054205420541,0x99055200980097009600950095009400930092009205510550008f008e054f,0x55f055f055e055d055c055b055a05590558055705560555055405530553009a,0xb2056a05690568056805670567056605650564056405630562056205610560,0x5750574057305730572057105710570056f056e056e056e056d056c056c056b,0x581058000ca057f057e057d057c057b057a0579057905780577057605760575,0x58d058c058b058b058a05890588058705870586058505850584058305830582,0x59805970597059605960595059405930592059105900590058f058e058e058d,0x5a105a105a0059f059e059e059d059d059c059c059b059b059a059905990599,0x5ab05ab05aa05aa05aa05a905a905a805a705a605a605a505a405a305a205a2,0x5b505b505b505b405b305b205b105b005af05ae05ae05ad05ad05ac05ac05ac,0x5bc05bd05bc05bb05ba05b905b905b905b805b805b805b705b705b605b605b6,0x5c405c405c405c405c305c205c205c105c105c105c005c005c005bf05bf05be,0x5ca05ca05ca05ca05ca05c905c905c905c905c805c805c705c705c605c505c5,0x5cf05cf05cf05cf05ce05ce05ce05ce05ce05ce05cd05cc05cb05cb05cb05cb,0x5d305d305d205d205d205d205d105d105d105d105d005d005d005d005d005cf,0x5da05da05d905d805d805d805d705d705d605d505d505d405d405d405d405d3,0x5e405e405e405e305e105e205e105e005df05de05de05dd05dd05dc05db05db,0x5f205f105f005ef05ee05ed05ec05eb05ea05ea05e905e805e705e605e605e5,0x5fe05fd05fc05fb05fb05fa05f905f805f705f705f605f505f405f305f305f2,0x60a060a060906080607060606050604060306030602060106010600060005ff,0x6180618061706160615061406130613061206110610060f060e060d060c060b,0x6250624062306220622062106200620061f061e061e061d061c061b061a0619,0x6340633063206310630062f062e062d062c062b062a06290628062706270626,0x63f063e063d063d063c063b063b063a063a0639063806380637063606360635,0x64a064a0649064906480647064706460646064506440643064206410640063f,0x65506540653065206520651065106500650064f064f064e064e064d064c064b,0x65e065e065d065c065c065b065a065906590658065806570657065606560656,0x668066806670667066706660665066406620663066206610660065f065f065f,0x66e066e066e066e066d066d066d066d066c066c066b066b066a066a066a0669,0x67806770676067606750675067506740674067306720672067106710670066f,0x67e067e067e067d067d067d067c067c067b067b067b067a067a067a06790679,0x685068506850684068406830683068306820682068106800680067f067f067f,0x68f068e068d068d068c068b068b068a068a068a068906880687068706860686,0x697069606960696069506950694069306930692069106910691069006900690,0x69e069e069e069d069c069c069c069b069b069a069906990698069806980697,0x6a806a806a706a606a506a406a306a306a206a206a106a106a006a0069f069f,0x6b206b206b106b106b006af06af06ae06ae06ad06ac06ab06aa06aa06aa06a9,0x6be06be06bd06bc06bb06ba06ba06b906b806b806b706b706b606b506b406b3,0x6cc06cb06cb06ca06c906c806c706c606c506c406c306c206c106c006c006bf,0x6db06da06d906d806d706d606d506d406d306d206d206d106d006cf06ce06cd,0x6e806e706e706e606e506e506e406e306e206e106e006df06de06dd06dd06dc,0x6f606f506f406f306f206f106f106f006f006ef06ee06ed06ec06eb06ea06e9,0x703070207020701070006ff06fe06fd06fc06fb06fb06fa06f906f806f806f7,0x71207110710070f070e070e070d070c070b070a070907080707070607050704,0x71e071d071c071c071b071a0719071807180717071607150714071307130712,0x72a07290728072807270727072607260725072407240723072207210720071f,0x732073207320732073107300730072e072e072f072e072d072c072b072b072b,0x737073707360736073607350735073507350735073407340734073407330732,0x73c073c073c073b073b073b073b073b073a073a073907390739073807380737,0x742074107410740073f073f073e073e073e073d073d073d073d073d073c073c,0x74b074a07490748074807470746074607450745074407430743074307420742,0x7560755075507540754075307520752075107500750074f074e074d074d074c,0x76007600760075f075e075d075d075c075b075b075a07590757075807570756,0x76a076907690768076707660766076507650764076407630762076207610761,0x2be02bd02bd02bc02bb02bb02ba02b902b802b702b602b6076b02b302b3076a,0x76f076e02c9076d076c02c602c602c502c402c302c302c202c102c002c002bf,0x77b077a077a0779077807780777077607760775077407730772077107710770,0x78707860786078507840784078307820781078107800780077f077e077d077c,0x793079207910790078f078e078d078c078c078b078a078a0789078907890788,0x79f079e079e079d079c079b079a079907990798079707970796079507950794,0x7ad07ac07ab07aa07a907a907a807a707a607a507a407a307a207a107a007a0,0x7bb07ba07ba07b907b807b707b607b507b407b307b207b107b007b007af07ae,0x7c607c607c507c407c307c207c107c107c007bf07be07be07bd07bd07bc07bc,0x7d207d107d107d007cf07ce07ce07cd07cc07cb07ca07ca07c907c807c807c7,0x7dc07dc07db07da07d907d807d707d607d607d507d507d507d407d407d307d2,0x7e407e407e407e307e307e207e107e107e107e007df07de07dd07dd07dd07dc,0x7eb07eb07ea07eb07eb07ea07e907e907e807e807e807e707e707e707e607e5,0x7ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ec07ec07ec07ec07eb07eb,0x7f307f207f107f107f107f007f007ef07ef07ef07ef07ef07ef07ef07ee07ed,0x7fa07f907f907f907f707f707f807f707f607f507f507f507f407f407f307f3,0x803080308020801080007ff07ff07fe07fd07fd07fd07fc07fc07fc07fb07fa,0x80f080e080e080d080c080b080a080908090808080708060806080508040804,0x81b081a08190818081708160816081508150814081308120812081108110810,0x828082708260825082408240823082208210820081f081e081d081d081c081c,0x8360835083408330832083208310830082f082e082d082c082b082b082a0829,0x845084408430842084108400840083f083e083d083c083b083a083908380837,0x8510850084f084e084d084c084b084a08490849084908480848084708460846,0x85d085c085c085b085a08590859085808570857085608550855085408530852,0x86808670866086508650864086308630862086108610860085f085f085e085e,0x87308720872087108700870086f086f086e086d086d086c086c086b086a0869,0x87d087c087c087c087b0879087a087908780877087608750875087408740873,0x887088608850885088508840884088308830881088208810880087f087e087e,0x8910890088f088f088e088d088d088d088c088c088b088a088a088908880888,0x89c089a089b089a089908980897089608960895089408940893089308920891,0x8a308a208a208a208a108a108a0089f089f089e089e089e089d089d089d089c,0x8a908a908a908a808a808a808a708a608a608a508a508a508a408a408a408a3,0x8af08af08af08ae08ae08ae08ad08ad08ad08ad08ac08ab08ab08aa08aa08aa,0x8b508b508b508b408b308b308b308b308b208b208b108b108b008b008b008af,0x8bc08bc08bc08bb08bb08bb08bb08ba08ba08b808b908b808b708b608b608b6,0x8c608c508c508c408c308c308c308c208c208c108c008bf08bf08be08bd08bd,0x8d208d108d108d008cf08ce08cd08cd08cc08cc08cb08ca08c908c808c708c7,0x8de08dd08dd08dc08db08db08da08d908d808d708d608d508d508d408d408d3,0x8ea08e908e808e708e608e608e508e408e408e308e208e108e008e008df08de,0x8f708f608f608f508f408f308f308f208f108f008ef08ee08ed08ec08ec08eb,0x90509040903090209010901090008ff08fe08fd08fd08fc08fb08fa08f908f8,0x9140913091209110910090f090e090d090c090b090a09090908090709060906,0x920091f091f091e091e091d091c091b091a0919091909180917091609150915,0x92d092c092c092b092a09290928092709260925092509240924092309220921,0x938093709370936093609350935093409340933093209310930092f092e092e,0x942094209410940093f093e093e093d093d093c093b093a093a093909390938,0x949094909490948094809460946094709460945094509440944094309430943,0x9510950094f094f094f094e094e094e094e094d094c094c094c094b094a094a,0x957095609550955095509550954095309530953095309530952095109510951,0x95b095b095b095b095a095a095a095909590959095809580958095809560957,0x96204c709610961096009600960095f095e095e095d095d095d095c095c095c,0x96b096a096a0969096809680968096709660965096509650964096409630962,0x9740973097209720971097109710970096f096e096e096d096c096c096c096b,0x97e097d097d097c097b097b097b097a09790978097809770976097609750974,0x4ec0986098609860985098409840983098309820982098209810980097f097f,0x98804f604f60987098704f404f404f304f204f204f104f004ef04ef04ed04ed,0x992099109910990098f098f098e098e098d098c098c098b098a098a04f80989,0x50c099a099a050a050909990999099809970997099609950995099409940993,0x51605150514051305130512051105100510050f050e050e099b050c]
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

def localPhase2 : Phase := ⟨402,37,896,32⟩
def refs2 : Array ℕ := #[0xd000b000a00090008099d00070006099c0004000400030002000200010000,0x9a509a4001709a3001609a209a1001409a000120012099f000f099e000e000d,0x2609ac00240024002209ab09ab09aa09a9001f09a8001d09a7001b001b09a6,0x9b5003309b4003109b309b209b1002e09b0002c002c09af002a09ae002809ad,0x3f003f09bb003d09ba003c003c09b9003a09b8003809b700360036003609b6,0x4709c009c0004609bf0045004509be004409bd09bd004309bc004100410041,0x50004f004f004f004e004d004d004d004b004b004b004b0049004909c10047,0x55005800540054005400540054005400530052005200520052005100510051,0x56005600560056005600560056005600560055005500550055005500550055,0x59005909c20057005700570057005700570057005700570057005600560056,0x9c60536053609c509c505350535005d005d09c409c309c309c309c300590059,0x9ca0067006709c909c90065006509c809c809c8006309c709c70061006109c6,0x9d009d0007209cf09cf09ce09ce09cd09cd006d006d09cc006b09cb09cb0069,0x9da09d909d909d809d709d609d509d409d409d309d309d209d2007609d109d1,0x9e2054e09e1008a09e009e009df09de008509dd09dd09dc09dc09db09db09da,0x9ec09eb09eb09ea009709e909e909e809e709e609e609e5009109e409e409e3,0x9f200a700a600a609f100a300a309f000a000a009ef009d009d09ee009b09ed,0xb300b209f800b000b000af00af09f709f600ac00ac09f509f400aa00a909f3,0xbe00bd00bc09fa09f900ba00ba00b900b800b700b700b700b600b500b500b4,0xcb00ca00c900c800c800c600c400c400c300c200c200c100c000bf00bf00be,0xa040a030a020a020a010a0000d309ff09ff09fe09fd09fd09fc09fb09fb00cc,0xa100a0f0a0e0a0d0a0d0a0c0a0c0a0b0a0a0a0a0a090a080a070a060a060a05,0xa1c0a1c0a1b0a1a0a190a180a170a170a160a150a140a140a130a120a120a11,0xa260a260a250a250a250a240a230a220a210a200a1f0a1f0a1e0a1d0a1d0a1d,0xa2f0a2f0a2f0a2e0a2d0a2c0a2c0a2b0a2a0a290a290a280a280a270a270a27,0xa360a360a3601080a350a340a340a340a330a330a330a320a320a310a300a30,0x110011001100110010f0a3a0a390a380a380a38010b010b010b0a370a370a37,0xa3b0a3c0a3b0a3b011401140114011401140112011201120112011101110111,0xa400a400a400a400a3f0a3f0a3f0a3e0a3e0a3e0a3e0a3e0a3d0a3d0a3c0a3b,0xa450a450a440a440a440a440a430a430a430a430a420a410a410a420a410a40,0x1240124012401230a480a480a470a4701200120011f0a460a460a460a460a45,0x12f012f012f0a4b012d012d012c012a012a01290a4a01270127012701260a49,0x13d013b013b013a013901380137013601350134013401330131013101310a4c,0x14901480147014601460a4d014401430142014201400140013f013e013e013d,0x1550155015401530a4f01510150014f0a4e014e014d014c014c014b014b014a,0x1630163016201610160015f0a50015e015d015c015c015a0159015801580156,0x170016f016e016d016d016c016b016b016a0a51016901680167016601650164,0x17e017c017c017a017a0179017701770a520175017501740173017201720171,0xa5b01890a5a0a5a01870a590a5801840a570a5601820a550a5401800a53017f,0xa620a620a610a610a600a5f0a5f0a5e0a5e018e018d0a5d0a5c018b018b0a5b,0xa6d0a6c0a6c0a6b0a6a0a690a690a680a680a670a660a650a650a640a640a63,0xa760a760a750a750a750a740a740a730a720a710a710a700a700a6f0a6e0a6e,0xa7f0a7e0a7d0a7d0a7d0a7c0a7b0a7b0a7a0a7a0a7a0a790a790a780a770a77,0xa890a880a880a870a860a850a840a840a830a820a820a820a810a800a800a7f,0x1c00a910a910a900a900a8f0a8f0a8e0a8d0a8c0a8b0a8a0a8a0a8a0a8a0a89,0xa950a950a940a940a9401c501c501c501c401c40a930a930a930a920a920a92,0xa9d0a9c0a9b0a9b0a9a0a9a0a9a01cb0a990a990a980a980a980a970a960a95,0xaa60aa50aa40aa40aa40aa30aa20aa20aa20aa10aa10aa00a9f0a9f0a9f0a9e,0xaae0aad0aac0aac0aab0aab0aab0aaa0aaa0aaa0aa90aa80aa80aa70aa60aa6,0xab80ab80ab70ab60ab50ab50ab40ab30ab30ab20ab20ab20ab10ab00aaf0aae,0xac10ac10ac00ac00abf0abf0abe0abe0abd0abc0abb0abb0aba0aba0ab90ab9,0xacb0acb0aca0aca0ac90ac80ac80ac70ac70ac60ac50ac40ac30ac30ac30ac2,0x2040ad50ad4020202010ad30ad20ad101fd0ad00acf0acf0ace01fa0acd0acc,0x21202110ad80210020e020e020d020b020b020a02090ad702070ad60ad60205,0x2210220021f021e021d021c021b021a021902180adb02170ada021502140ad9,0xadf022d022d022c0ade022b022a02290add0227022602250adc022302230222,0x23c023b023a023902380237023702360236023502340233023202310230022f,0x24902480248024702460245024402430242024102410240023f023e023e023d,0x258025702560255025402540253025202510250024f024e024d024c024b024a,0x26402630262026202610260025f025e025e025d025c025b025a025902590258,0x270026f026e026e026d026d026c026c026b026a026a02690268026702660265,0xae10ae10ae10ae10276027602750ae00ae00ae00ae002720272027102710270,0xae6027e0ae50ae50ae50ae40ae40ae40ae40ae40ae30ae30ae30ae30ae20ae1,0xae80ae80ae80ae80ae8028302830ae70ae702820281028102810ae60ae60ae6,0xaed028a0aec0aeb0aea0aea0aea0aea0286028602860286028502850ae90ae9,0xaf40af30af20af20af202900af10af10af00af00aef0aee0aee0aed0aed0aed,0xaff0afe0afe0afd0afd0afc0afb0afb0afa0af90af90af80af70af60af50af5,0xb060b070b060b050b040b030b030b020b0202a00b010b010b000b000b000aff,0xb110b100b100b0f0b0f0b0e0b0d0b0c0b0c0b0b0b0b0b0a0b0a02a90b090b08,0xb1d0b1c0b1c0b1b0b1a0b190b180b180b170b170b160b150b140b130b120b11,0xb2802ca02ca0b270b260b250b240b230b220b2202c40b210b200b1f0b1e0b1d,0xb310b300b3002d302d202d20b2f0b2e0b2e0b2d0b2d0b2c0b2b0b2a0b2a0b29,0x2e202e102e002df02de02dd02dc02db02da02da02d902d90b340b330b330b32,0xb360b3502ec02eb02ea02e902e902e702e702e602e502e502e402e402e402e3,0xb3c0b3b0b3b02f80b3a0b3902f50b380b3802f302f202f20b3702f002ef02ee,0xb480b470b460b450b440b440b4303030b420b410b400b3f0b3e02fd0b3d0b3d,0xb530b520b520b520b510b500b4f0b4e03100b4d0b4d0b4c0b4b0b4a0b49030a,0xb5f0b5f0b5e0b5e0b5d0b5d0b5c0b5c0b5b0b5a0b590b580b570b560b550b54,0xb680b670b660b660b650b650b640b630b630b620b6203260b610b600b600b60,0xb720b720b710b700b7003350b6f0b6f03330b6e0b6e0b6d0b6c0b6b0b6a0b69,0xb770b770b77033f033f0b760b76033d033d033d0b750b740b74033903390b73,0x34703470b7a034703470b7a034503450b790b790b790343034303430b780341,0x348034803480348034803480348034803480348034703470347034703470347,0x34e034c034d034c034c034b034b034a034a034a034a034a034a034a03490348,0x35503540354035403530353035303530352035103500350034f034f034e034e,0x35e035e035d035c035b035a035a035903580358035803570357035703560355,0x36a036a036a03680368036603650b7b036403630362036103610360035f035f,0xb82037503740b810373037103710b8003700b7f036f0b7e036e0b7d036c0b7c,0x384038203820b890b88037f0b870b86037d037b037b0b850b8403780b830b83,0xb9103910b90038f0b8f038e0b8e038c038c038a0b8d03880b8c03860b8b0b8a,0xb9303a003a0039f039e039d039c0b92039a039a039803970396039503950393,0x3ad03ab03ab03aa03a903a803a803a703a603a603a503a403a40b9403a203a2,0xb9a03b903b803b70b990b980b9803b403b30b970b9603b103b10b9503ae03ae,0xba30ba20ba20ba10ba10ba00b9f0b9f0b9e0b9d0b9d03bd03bc0b9c0b9b0b9b,0xbae0bad0bad0bac0bab0bab0baa0baa0ba90ba80ba70ba60ba60ba50ba40ba4,0xbb80bb70bb60bb60bb50bb40bb40bb40bb30bb20bb20bb10bb10bb00baf0bae,0xbc00bc00bbf0bbf0bbf0bbe0bbd0bbc0bbc0bbb0bbb0bbb0bba0bb90bb90bb9,0xbcc0bcb0bcb0bca0bca0bc90bc80bc70bc60bc50bc40bc40bc30bc20bc20bc1,0xbd50bd40bd40bd30bd30bd20bd10bd10bd10bd00bcf0bce0bce0bcd0bcc0bcc,0x40604050bdc0bdb0bda0bda0bd90bd90bd90bd80bd804000bd70bd60bd50bd5,0xbdf040c0bde040c040c0bdd0bdd0bdd04090409040704070407040604060406,0xbe50be50be50be40be40be30be20be20be10be10be10be00be00be00bdf0bdf,0xbed0bed0bed0bec0bec0bea0beb0bea0be90be80be70be70be60be60be60be6,0xbf40bf40bf40bf30bf30bf30bf30bf20bf20bf10bf00bf00bef0bee0bee0bee,0xbfd0bfd0bfd0bfc0bfb0bfb0bfb0bfa0bf90bf80bf70bf60bf60bf60bf50bf5,0x4330c070c070c0604300c050c040c040c030c030c020c010c000bff0bfe0bfe,0xc0f043f0c0e0c0d043d0c0c043b043b0c0b043904380c0a0c0a04360c090c08,0x44d044b044b044a044904490c1204470c1104460445044404430c1004410440,0x45a045904590458045704560456045504540453045204510450044f044f044e,0x4690468046704660465046504640463046204610460045f045e045d045c045b,0x47704760475047504740472047204710470046f046e046d046c046b046a046a,0x48304820c1504810c140480047f047e047d047c047c0c13047a047904780478,0xc1804900c17048d048d048b048b048a0c160488048804870487048504850484,0xc1f0c1e0c1e049a0c1d0c1c0c1c04980c1b0c1a049504950493049304920c19,0xc260c2604a40c250c250c240c240c230c2304a004a00c220c220c210c20049c,0xc2d0c2d0c2d0c2c0c2c0c2b0c2b0c2b0c2b0c2a0c290c280c280c270c270c27,0xc330c310c320c310c310c300c300c300c300c2f0c2f0c2f0c2f0c2e0c2e0c2e,0xc370c370c360c360c360c360c360c350c350c350c350c350c340c330c330c33,0x4c204c104c104c104c104c004c004c004bf04bf0c3a0c390c390c390c380c37,0xc3e0c3d0c3d04c804c804c804c60c3c0c3c0c3b0c3b0c3b04c304c304c204c2,0xc460c450c450c440c440c430c430c430c420c410c410c400c4004cb0c3f0c3e,0xc4f0c4e0c4d0c4d0c4c0c4b0c4b0c4b0c4a0c4a0c490c480c480c470c470c46,0xc580c570c570c560c550c540c540c530c530c520c520c520c510c510c500c4f,0xc610c600c600c600c5f0c5e0c5e0c5d0c5d0c5c0c5c0c5c0c5b0c5a0c590c59,0xc6c0c6b0c6b0c6a0c6a0c690c680c670c660c660c660c650c640c640c630c62,0xc760c750c750c740c730c730c720c720c710c700c700c6f0c6e0c6e0c6d0c6d,0x50c050b0c7d0c7c0c7b0508050805070c7a0c7a0c790c780c780c770c770502,0x5160515051405130c81051205110c800c80050f050e0c7f0c7e050c]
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

def localPhase3 : Phase := ⟨402,37,928,32⟩
def refs3 : Array ℕ := #[0x518000b000a00090008099d00070006099c0004000400030002000200010000,0xc870c86051f0c85051e0c8409a1051c0c83001200120c820519099e000e0518,0x260026052c052c052a0c8d0c8d0c8c0c8b05270c8a05250c89052305230c88,0x9b5003309b4003109b309b209b2002e09b00530053009af002a0c8e052e09ad,0x3f003f09bb003d09ba003c003c09b9003a09b8003809b700360036003609b6,0x4709c009c0004609bf0045004509be004409bd09bd004309bc004100410041,0x50004f004f004f004e004d004d004d004b004b004b004b0049004909c10047,0x55005800540054005400540054005400530052005200520052005100510051,0x56053205320056005605320532005600560531005500550055005500550055,0x5a005a0c8f0533053305330533053305330533053305330533053205320056,0xc91053605360c900c90053505350535053509c409c409c409c409c4005a005a,0x9ca0067006709c909c90065006509c809c809c8006309c709c7006100610c91,0x9d00c92007209cf09cf09ce09ce09cd09cd006d006d09cc006b09cb09cb0069,0xc9c0c9b0c9b0c9a0c990c980c970c960c960c950c9509d209d20c940c9309d1,0xca4054e0ca3054d0ca20ca20ca10ca005480c9f0c9f0c9e0c9e0c9d0c9d0c9c,0x9ec0ca709eb09ea009709e909e909e809e709e609e60ca6055109e409e40ca5,0xcac055f055e055e0cab055b055b0caa055805580ca9055505550ca8055309ed,0xb2056a0cb205680568056705670cb10cb0056405640caf0cae056205610cad,0x575057405730cb40cb3057105710570056f056e056e056e056d056c056c056b,0x581058000ca057f057f057d057b057b057a0579057905780577057605760575,0xcbe0cbd0cbc0cbc0cbb0cba05890cb90cb90cb80cb70cb70cb60cb50cb50582,0xcca0cc90cc90cc80cc80cc70cc60cc50cc40cc40cc30cc20cc10cc00cc00cbf,0xcd60cd60cd50cd40cd30cd20cd10cd10cd00ccf0cce0cce0ccd0ccc0ccc0ccb,0xce10ce10ce00ce00ce00cdf0cdf0cde0cdd0cdc0cdb0cda0cd90cd80cd70cd7,0xceb0ceb0ceb0cea0ce90ce80ce70ce60ce50ce40ce40ce30ce30ce20ce20ce2,0xcf10cf20cf105be0cf00cef0cef0cef0cee0cee0cee0ced0ced0cec0cec0cec,0x5c705c705c705c705c50cf60cf60cf50cf50cf505c205c205c20cf40cf40cf3,0xcf80cf80cf80cf805cb05cb05cb05cb05cb05ca05ca0113011305c90cf70cf7,0xcfd0cfd0cfd0cfd0cfc0cfc0cfc0cfb0cfb0cfb0cfa0cfa0cf90cf90cf80cf8,0xd010d010d000d000d000d000cff0cff0cff0cff0cfe0cfe0cfe0cfe0cfe0cfd,0x5d905d905d905d80d040d040d030d0305d505d505d50d020d020d020d020d01,0x5e405e405e40d0705e105e205e105df05df05de0d0605dc05dc05dc05db0d05,0x5f205f005f005ef05ee05ed05ec05eb05ea05e905e905e805e605e605e60d08,0x5fe05fd05fc05fb05fb0d0905f905f805f705f705f505f505f405f305f305f2,0x60a060a060906080d0b0606060506040d0a06030602060106010600060005ff,0x618061806170616061506140d0c0613061206110611060f060e060d060d060b,0x6250624062306220622062106200620061f0d0d061e061d061c061b061a0619,0x6340632063206300630062f0d0f062d0d0e062b062a06290628062706270626,0xd17063e0d160d16063c0d150d15063a0d140d1306380d120d1106360d100635,0xd1e0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a064506440d190d18064106400d17,0xd2a0d290d280d270d260d250d250d240d240d230d230d220d220d210d200d1f,0xd340d340d330d320d320d310d300d2f0d2e0d2d0d2d0d2c0d2c0d2b0d2b0d2b,0xd3e0d3d0d3c0d3c0d3c0d3b0d3a0d390d370d380d370d360d360d350d350d35,0xd470d460d460d460d450d440d440d440d430d420d410d410d400d3f0d3f0d3e,0x67b0d4e0d4d0d4c0d4c0d4b0d4b0d4b06760d4a0d4a0d490d490d490d480d47,0x6810681068006800680067f0d510d510d500d500d4f0d4f0d4f067c067c067c,0xd570d560d560d560d550d550d5506850d540d540d530d530d530d520d520681,0xd600d5f0d5e0d5e0d5e0d5d0d5d0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d58,0xd690d680d670d670d660d660d650d640d640d640d630d620d620d610d600d60,0xd720d720d720d710d700d700d6f0d6e0d6e0d6d0d6c0d6c0d6b0d6a0d6a0d69,0xd7d0d7d0d7c0d7b0d7a0d790d780d780d770d760d750d750d740d740d730d73,0xd870d870d860d860d850d840d840d830d830d820d810d800d7f0d7f0d7f0d7e,0x6be0d8f06bc06bc06bb0d8e0d8e0d8d06b80d8c0d8b0d8b0d8a06b50d890d88,0x6cc06cb0d9206ca06c806c806c706c506c506c406c30d9106c10d900d9006bf,0x6db06da06d906d806d706d606d506d406d306d20d9506d10d9406cf06ce0d93,0xd9906e706e706e60d9806e506e406e30d9706e106e006df0d9606dd06dd06dc,0x6f606f506f406f306f206f106f106f006f006ef06ee06ed06ec06eb06ea06e9,0x703070207020701070006ff06fe06fd06fc06fb06fb06fa06f906f806f806f7,0x71207110710070f070e070e070d070c070b070a070907080707070607050704,0x71e071d071c071c071b071a0719071807180717071607150714071307130712,0x72a07290728072807270727072607260725072407240723072207210720071f,0xd9c0d9c0d9c0d9c0730073007300d9a0d9a0d9b0d9a072c072c072b072b072a,0xda107380da00da00da00d9f0d9f0d9f0d9f0d9f0d9e0d9e0d9e0d9e0d9d0d9c,0xda30da30da30da30da3073c073c073c073c073b0da20da20da20da10da10da1,0xda9074307430da80da70da70da60da60da50da50da50da5073e073e0da40da4,0xdb00daf0dae0dae0dae07490dad0dad0dac0dac0dab0daa0daa0da90da90da9,0xdbb0dba0dba0db90db90db80db70db70db60db50db50db40db30db20db20db1,0xdc40dc40dc40dc30dc20dc10dc10dc00dc0075c0dbf0dbe0dbc0dbd0dbc0dbb,0xdcd0dcc0dcc0dcb0dcb0dca0dc90dc80dc80dc70dc70dc60dc607630dc50dc5,0xb1d0b1c0b1c0b1b0b1a0b190b180b180b170b170b160dd00dcf0b130dce0dcd,0xdd3076f02ca0dd20dd10b250b240b230b220b2202c40b210b200b1f0b1e0b1d,0xddd0ddc0ddc0779077807780ddb0dda0dda0dd90dd80dd70dd60dd50dd50dd4,0x787078607860785078407840783078207810781078007800de10de00ddf0dde,0xde30de207910790078f078e078e078c078c078b078a078a0789078907890788,0xde90de80de8079d0de70de6079a0de50de50798079707970de4079507950794,0xdf40df30df20df10df00df00def07a80dee0ded07a50dec0deb07a20dea0dea,0xdff0dfe0dfe0dfe0dfd0dfc0dfb0dfa07b50df90df90df80df70df60df507af,0xe0b0e0b0e0a0e0a0e090e090e080e080e070e060e050e040e030e020e010e00,0xe150e140e130e130e120e120e120e110e110e100e0f0e0e0e0d0e0c0e0c0e0c,0xe200e200e1f0e1e0e1e0e1d0e1c0e1c07d70e1b0e1b0e1a0e190e180e170e16,0xe250e250e2507e407e40e240e2407e207e207e20e230e220e2207de07de0e21,0x7ec07ec0e2807ec07ec0e2807ea07ea0e270e270e2707e807e807e80e2607e6,0x7ed07ed07ed07ed07ed07ed07ed07ed07ed07ed07ec07ec07ec07ec07ec07ec,0x7f307f207f107f107f107f007f007ef07ef07ef07ef07ef07ef07ef07ee07ed,0x7fa07f907f907f907f707f707f807f707f607f507f507f507f407f407f307f3,0x803080308020801080007ff07ff07fe07fd07fd07fd07fc07fc07fc07fb07fa,0x80f080f080f080d080d080b080a0e2908090808080708060806080508040804,0xe30081a08190e2f0818081608160e2e08150e2d08130e2c08120e2b08110e2a,0x829082708270e370e3608240e350e340822082008200e330e32081d0e310e31,0xe3e0835083508330e3d08320e3c08300830082e0e3b082c0e3a082b0e390e38,0xe410844084308420841084008400e40083e083e083c083b083a08390e3f0837,0x851084f084f084e084d084c084b084a084908490849084808480e4208460846,0xe48085c085c085b0e470e460e46085808570e450e44085508550e4308520852,0xe520e510e500e4f0e4f0e4e0e4d0e4d0e4c0e4b0e4b0860085f0e4a0e490e49,0xe5c0e5b0e5b0e5a0e590e590e580e580e570e560e560e550e550e540e530e53,0xe670e660e650e650e640e620e630e620e610e600e600e5f0e5f0e5e0e5d0e5c,0xe6f0e6f0e6e0e6e0e6e0e6d0e6d0e6c0e6c0e6a0e6b0e6a0e690e680e680e68,0xe7c0e7b0e7a0e790e790e780e770e770e760e750e740e740e730e720e710e70,0xe860e850e840e830e830e820e810e810e810e800e7f0e7e0e7e0e7d0e7c0e7c,0x8a708a508a508a40e8a0e8a0e890e890e890e880e8808a00e870e860e860e86,0xe8e08ab08ab08ab08ab08aa0e8d08aa08a90e8c0e8b0e8b0e8b08a708a708a7,0xe940e940e940e930e930e920e920e920e910e910e900e8f0e8f0e8f0e8e0e8e,0xe9a0e9a0e9a0e990e990e980e980e980e970e970e960e960e950e950e950e95,0xea10ea10ea10ea00ea00ea00ea00e9f0e9f0e9d0e9e0e9d0e9c0e9b0e9b0e9b,0xeab0eab0eab0eaa0ea90ea90ea90ea80ea70ea60ea50ea40ea40ea30ea20ea2,0x8d10eb50eb50eb408ce0eb30eb20eb20eb10eb10eb00eaf0eae0ead0eac0eac,0xebd08dd0ebc0ebb08db0eba08d908d90eb908d708d60eb80eb808d40eb70eb6,0x8ea08e808e808e708e608e60ec008e40ebf08e308e208e108e00ebe08df08de,0x8f708f608f608f508f408f308f308f208f108f008ef08ee08ed08ec08ec08eb,0x90509040903090209010901090008ff08fe08fd08fd08fc08fb08fa08f908f8,0x9140913091209110910090e090e090d090c090b090a09090908090709060906,0x920091f0ec3091e0ec2091d091c091b091a091909190ec10917091609150915,0xec7092c0ec6092a092a0928092809270ec509250925092409240ec409220921,0xece0ecd0ecd09360ecc0ecb0ecb09340eca0ec909310931092f092f092e0ec8,0xed50ed50ed40ed30ed30ed20ed20ed10ed1093b093b0ed00ed00ecf0ecf0938,0xedb0edb0edb0eda0eda0ed90ed90ed90ed90ed80ed80ed70ed70ed60ed60ed6,0xee10ee00ee00ee00ee00edf0edf0edf0edf0ede0edd0edd0edd0edc0edc0edc,0xee60ee50ee40ee40ee40ee40ee40ee30ee30ee30ee30ee30ee20ee10ee10ee1,0x95e095d095d095d095d095c095c095c095b095b095b095a095a095a0ee70ee6,0xeeb0eea0eea09630963096304c70ee90ee90ee80ee80ee8095f095f095e095e,0xef20ef10ef10ef00ef00eef0eef0eef0eee0eed0eed0eec0eec09660c3e0eeb,0xefa0c4f0ef90ef90ef80ef70ef70ef70ef60ef60ef50ef40ef40ef30ef30ef2,0xf020f010f010f000eff0efe0efe0efd0efd0efc0efc0efc0efb0efb0c510efa,0xc610f0a0f0a0f0a0f090f080f080f070f070f060f060f060f050f040f030f03,0xf0c0c6b0c6b0f0b0f0b0c690c680c670c660c660c660c650c640c640c620c62,0xf160f150f150f140f130f130f120f120f110f100f100f0f0f0e0f0e0c6d0f0d,0x50c099a0f1b0c7c0c7b0999099909980f1a0f1a0f190f180f180f170f170993,0x5160515051405130c81051205110c800c80050f050e0c7f0f1c050c]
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

def localPhase4 : Phase := ⟨366,36,960,64⟩
def refs4 : Array ℕ := #[0xf280f270f260f250f240f230f230f2200b10f210f210f200f1f0f1f0f1e0f1d,0xf340f330f330f320f320f310f300f300f2f0f2e0f2d0f2c0f2b0f2a0f2a0f29,0xf420f410f400f3f0f3e0f3d0f3d0f3c0f3b0f3a0f390f390f380f370f360f35,0xf4e0f4d0f4c0f4c0f4b0f4a0f4a0f4a0f490f480f470f460f450f440f440f43,0xf5a0f590f580f580f570f570f560f550f540f530f530f520f510f500f500f4f,0xf620f610f610f610f600f600f600f5f0f5f0f5e0f5e0f5e0f5d0f5c0f5c0f5b,0xf6b0f6a0f6a0f690f690f680f680f670f660f660f660f650f640f630f620f62,0xf710f700f6f0f6f0f6f0f6f0f6f0f6f0f6e0f6d0f6d0f6d0f6d0f6c0f6c0f6b,0xf720f720f720f720f720f720f720f720f720f700f700f710f710f700f700f71,0xf740f740f730f730f730f730f720f720f720f720f720f720f720f720f720f72,0xf790f780f780f770f770f760f760f760f760f750f750f750f750f750f750f74,0xf820f810f810f800f7f0f7f0f7f0f7e0f7e0f7d0f7c0f7b0f7b0f7a0f7a0f79,0xf8d0f8c0f8c0f8b0f8a0f890f890f880f880f870f870f860f850f840f830f83,0xf9a0f990f980f970f970f960f960f950f940f930f920f910f900f900f8f0f8e,0xfa80fa70fa60fa50fa40fa30fa20fa10fa00f9f0f9e0f9d0f9c0f9b0f9b0f9a,0xfb60fb50fb40fb30fb20fb10fb10fb00faf0fae0fae0fad0fac0fab0faa0fa9,0xfc40fc40fc30fc20fc10fc00fbf0fbe0fbd0fbc0fbb0fba0fb90fb80fb80fb7,0xfd00fd00fcf0fce0fce0fcd0fcc0fcb0fca0fc90fc90fc80fc70fc70fc60fc5,0xfdb0fda0fd90fd90fd80fd70fd70fd60fd50fd40fd40fd40fd30fd20fd20fd1,0xfe80fe70fe70fe60fe50fe40fe30fe20fe10fe00fdf0fde0fdd0fdc0fdc0fdb,0xff40ff30ff20ff20ff10ff00fef0fee0fee0fed0fec0fec0feb0fea0fea0fe9,0xffe0ffd0ffd0ffc0ffc0ffb0ffb0ffa0ff90ff80ff70ff70ff60ff50ff50ff4,0x100910091008100710061006100510051004100410031002100110000fff0fff,0x10131013101210121012101110111010100f100e100d100c100b100a100a100a,0x101d101d101d101c101b101a1019101810171016101610151015101410141014,0x10251025102410231022102110211021102010201020101f101f101e101e101e,0x102b102c102b102b102a10291029102810281028102710271027102610261026,0x103110311031103110311030103010301030102f102f102f102f102e102e102d,0x1036103610361036103510351035103510351035103510341033103310321032,0x103b103b103a103a103a103a1039103910391039103810381038103810371036,0x10431043104210411041104110401040103f103e103e103d103d103d103c103b,0x104c104c104c104b104a104a104a104910481047104710461046104510441044,0x105a105910581057105610551055105410531053105210511050104f104e104d,0x1066106510641063106310621062106110601060105f105e105d105c105b105a,0x107110711070106f106e106d106d106c106b106b106a10691069106810681067,0x107f107f107e107d107c107b107a107a10791078107710761075107410731072,0x108c108b108a1089108910881087108710861085108510841083108210811080,0x109b109a1099109810971096109510941093109210911090108f108e108e108d,0x10a810a710a610a610a510a410a410a310a310a210a110a0109f109e109d109c,0x10b210b210b110b110b010af10af10ae10ae10ad10ac10ac10ab10aa10a910a8,0x10bc10bb10bb10ba10ba10b910b810b710b710b610b610b510b510b410b410b3,0x10c410c410c310c310c310c210c210c110c110c010bf10be10be10bd10bd10bd,0x10cd10cd10cc10cc10cc10cb10ca10ca10c910c910c910c810c710c610c510c5,0x10d310d310d310d310d210d210d110d110d010d010d010d010cf10cf10cf10ce,0x10db10da10da10da10d910d910d910d810d810d710d610d610d510d510d510d4,0x10e210e210e110e010e010e010df10df10de10de10de10dd10dd10dd10dc10dc,0x10e910e910e910e810e810e710e610e610e510e510e510e410e410e310e310e3,0x10f110f010f010f010ef10ee10ee10ed10ed10ed10ec10eb10ea10ea10ea10ea,0x10fc10fb10fb10fa10f910f810f710f610f610f510f410f410f410f310f210f2,0x11031103110311021101110111011100110010ff10fe10fe10fd10fd10fd10fc,0x110b110b110a110a110911091108110811071107110611061105110511041104,0x1115111511141114111311121112111111111110110f110e110d110d110d110c,0x112111211120111f111e111d111d111c111b111b111a111a1119111811171116,0x112f112e112e112d112c112b112a112911281127112611251124112311231122,0x113e113d113c113b113a11391138113711361135113511341133113211311130,0x114b114a114a114911481148114711461145114411431142114111401140113f,0x115911581157115611551154115411531153115211511150114f114e114d114c,0x116611651165116411631162116211611160115f115e115d115c115b115b115a,0x1176117511741173117211711170116f116e116d116c116b116a116911681167,0x11811180117f117f117e117d117d117c117c117b117a11791178117711771176,0x118c118b118b118b118a118a1189118911881187118711861185118411831182,0x11941195119411941193119211921191119111911190118f118e118d118d118d,0x1199119911991199119911981197119711971197119611961196119611961194,0x119f119f119f119e119e119e119e119e119d119d119d119c119c119b119a1199,0x11a411a311a311a211a111a111a111a111a111a011a011a011a011a0119f119f,0x11ab11aa11aa11a911a911a811a711a711a611a611a611a511a511a511a411a4,0x11b511b411b411b311b311b211b111b111b011af11af11ae11ad11ac11ac11ac,0x76007600760075f075e075d075d075c075b075b075a075a07580758075811b5,0x2b102b0076902af02ae07660766076507650764076407630762076207610761,0x11bd11bc11bc11bb11ba11ba11b911b811b711b602b502b502b402b202b202b1,0x11cb11ca11ca11c911c811c711c611c511c411c311c311c211c111c011bf11be,0x11d811d711d611d511d411d411d311d211d211d111d011cf11ce11cd11cd11cc,0x11e311e211e211e111e011e011df11de11dd11dd11dc11dc11db11da11da11d9,0x11f111f011ef11ee11ed11ec11eb11ea11ea11e911e811e711e611e511e511e4,0x11fd11fc11fc11fb11fa11f911f811f711f711f611f511f511f411f311f311f2,0x120b120a1209120812071207120612051204120312021201120011ff11fe11fe,0x12191218121812171216121512141213121212111210120f120e120e120d120c,0x122412241223122212211220121f121f121e121d121c121c121b121b121a121a,0x123112301230122f122e122d122c122b122a1229122812281227122612261225,0x123a123a12391238123712371236123512351234123412341233123312321231,0x124212421242124112411240123f123e123e123d123d123c123b123b123b123a,0x1249124912481248124812481247124712461246124612451245124512441243,0x124b124b124b124b124b124b124a124a124a124a124a124a124a124a12491249,0x12511250124f124f124f124e124e124d124d124d124c124d124d124c124c124b,0x1258125712571257125612561255125512541253125312531252125212511251,0x1261126112611260125f125e125e125d125c125c125b125a125a125a12591258,0x126d126c126b126a126912681268126712671266126512641264126312621262,0x1278127712771276127512741273127212721271127112701270126f126f126e,0x1285128412831282128112811280127f127e127d127c127b127a127a12791279,0x1293129212911290128f128f128e128d128c128b128a12891288128812871286,0x12a212a112a112a0129f129e129d129c129b129a129912981297129612951294,0x12ae12ad12ac12ab12aa12a912a912a812a712a712a612a512a512a412a312a3,0x12bb12ba12b912b812b712b612b612b512b412b412b312b212b212b112b012af,0x12c612c512c412c312c312c212c112c112c012bf12bf12be12bd12bd12bc12bc,0x12d112d012d012cf12ce12ce12cd12cd12cc12cb12cb12ca12ca12c912c812c7,0x12da12d912d912d912d812d712d712d712d612d512d412d312d312d212d212d1,0x12e412e312e212e212e212e112e112e012e012de12df12de12dd12dc12db12db,0x12ed12ec12ec12ec12eb12ea12ea12ea12e912e912e812e712e712e612e512e5,0x12f712f612f512f512f412f412f312f212f212f112f012f012ef12ef12ee12ed,0x12fe12fd12fc12fc12fb12fb12fb12fa12fa12f912f912f912f812f812f812f7,0x13041304130313021302130213011301130113001300130012ff12ff12ff12fe,0x130b130b130a1309130913091308130813081308130713061306130513051305,0x1312131213111310130f130f130f130f130e130e130d130d130c130c130c130b,0x1319131913181317131713171317131613161315131513151314131313131313,0x132113201320131f131e131e131e131d131d131c131c131b131b131b131a131a,0x132d132c132c132b132a13291328132813271327132613251324132413231322,0x13391338133813371336133613351334133313321332133113311330132f132e,0x1345134413431342134113411340133f133f133e08e3133d133c133b133a1339,0x135113501350134f134e134d08f3134c134b08f0134a13491348134713471346,0x135e135d0903135c135b0901135a135913581357135713561355135413531352,0x9140913091109110910136813671366136513641363136213611360135f135f,0x92013721372137113711370136f136e136d136c136c136b136a136909150915,0x137713761376137513741373092809270926092509250924092409230ec40921,0x938093709370936093609350935093409340933137c137b137a137913781378,0x942094209400940093f13801380137f137f137e093b137d137d093909390938,0x1381094909490948094809460946094709460945094509440944094309430943,0x9510950094f094f094f094e094e094e094e094d094d094d094d1383094a1382,0x957095609550955095509550954095309530953095309530952095109510951,0x95b095b095b095b095a095a095a095909590959095809580958095809560957,0x4c704c709610961096009600960095f095e095e095d095d095d095c095c095c,0x96b096a096a09690968096804cd0967096604ca04ca04ca04c904c9096304c7,0x4d90973097209720971097109710970096f096e096e096d096c096c096c096b,0x4e304e204e204e104e004e004e004df04de04dd04dd04dc04db04db097504d9,0x4ec04eb04eb0986098504e904e904e804e804e704e704e704e604e504e404e4,0x4f704f604f604f504f504f404f404f304f204f204f104f004ef04ef04ee04ed,0x5010500050004ff04fe04fe04fd04fd04fc04fb04fb04fa04f904f904f804f8,0x1386050b050b1385138405080508050705060506050505040504050305030502,0xf1d0f1d138f138e138d138c138c138b138a13891389138813871387050d1386]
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

def localPhase5 : Phase := ⟨402,37,960,64⟩
def refs5 : Array ℕ := #[0xf290f270f260f250f2413910f230f2213900f210f210f200f1f0f1f0f1e0f1d,0x139913980f3313970f32139613950f3013940f2e0f2e13930f2b13920f2a0f29,0xf420f420f400f400f3e139f139f139e139d0f3b139c0f39139b0f370f37139a,0x13a70f4e13a60f4c13a513a413a40f4a13a30f480f4813a20f4613a10f4413a0,0xf5a0f5a13ad0f5813ac0f570f5713ab0f5513aa0f5313a90f510f510f5113a8,0xf6213b213b20f6113b10f600f6013b00f5f13af13af0f5e13ae0f5c0f5c0f5c,0xf6b0f6a0f6a0f6a0f690f680f680f680f660f660f660f660f640f6413b30f62,0xf710f740f6f0f6f0f6f0f6f0f6f0f6f0f6e0f6d0f6d0f6d0f6d0f6c0f6c0f6c,0xf720f720f720f720f720f720f720f720f720f700f700f710f710f700f700f71,0xf750f7513b40f730f730f730f730f730f730f730f730f730f730f720f720f72,0x13b70f790f7913b613b60f770f770f770f7713b513b513b513b513b50f750f75,0x13bc0f820f8213bb13bb0f800f8013ba13ba13b90f7e13b813b80f7b0f7b13b7,0x13c213c20f8d13c113c113c013c013bf13bf0f880f8813be0f8613bd13bd0f84,0x13cd13cc13cb13ca13c913c813c713c613c613c513c513c413c40f9113c313c3,0x13d50fa813d40fa613d313d313d213d10fa113d013d013cf13cf13ce13ce13cd,0x13e013df13de13dd0fb313dc13dc13db13da13d913d913d80fad13d713d713d6,0x13e60fc40fc30fc313e50fc00fc013e40fbd0fbd13e30fba0fba13e20fb813e1,0xfd00fd013ec0fce0fce0fcd0fcc13eb13ea0fc90fc913e913e80fc70fc613e7,0xfdb0fda0fd913ee13ed0fd70fd70fd60fd50fd40fd40fd40fd30fd20fd20fd1,0xfe80fe70fe70fe60fe60fe40fe20fe20fe10fe00fdf0fde0fdd0fdc0fdc0fdb,0x13f813f713f613f613f513f40ff013f313f313f213f113f113f013ef13ef0fe9,0x140314021402140114011400140013ff13fe13fe13fd13fc13fb13fa13fa13f9,0x141114111410140f140e140d140c140c140b140a140914081407140614051404,0x141a141a14191419141914181418141714161415141414141413141214121412,0x1424142414241423142214211420141f141e141d141d141c141c141b141b141b,0x142c142c142b142a142914281428142814271427142714261426142514251425,0x1430102f14301430102d142f142f142e142e142e102910291029142d142d142d,0x1432143214321432103210321032103210321031103110311031103010301431,0x1436143614361436143514351435143414341434143414341433143314321432,0x143b143b143a143a143a143a1439143914391439143814381438143814371436,0x1042104210421041143f143f143e143e103e103e103e143d143d143d143c143b,0x104c104c104c1442104a104a104a104810481047144110451045104510441440,0x105a10581058105710561055105510541053105210521051104f104f104e1443,0x1066106510641063106314441062106110601060105e105e105d105c105b105a,0x107110711070106f1446106d106d106c1445106b106a10691069106810681067,0x107f107f107e107d107c107b1447107a10791078107810761075107410741072,0x108c108b108a1089108910881087108710861448108510841083108210811080,0x109b10991099109710971096109410941449109210911090108f108e108e108d,0x145110a71450145010a5144f144f10a3144e144d10a1144c144b109e144a109c,0x14581458145714571456145514551454145410ad10ac1453145210aa10a91451,0x14631462146214611460145f145e145d145d145c145c145b145b145a145a1459,0x146c146c146b146b146b146a146a146914681467146614651465146414641464,0x14751474147314731473147214711471147014701470146f146f146e146d146d,0x147e147d147d147d147c147b147a147a14791478147814781477147614761475,0x1485148414841483148314821482148210da14811480147f147f147f147f147e,0x10e510e514881488148814871487148710e110e110e010e010e010df14861486,0x1490148f148f148f148e148e148d148c148b148b148a148a148a1489148910e5,0x1499149814971497149714961496149614961495149414931492149214921491,0x14a314a214a114a0149e149f149e149d149d149d149c149b149b149a14991499,0x14ac14ac14ac14ab14aa14aa14a914a814a814a714a614a614a514a414a414a3,0x14b514b514b414b414b314b314b214b214b114b014af14af14ae14ae14ad14ad,0x14bf14bf14be14be14bd14bc14bc14bb14bb14ba14b914b814b714b714b714b6,0x112114c7111f111f111e14c614c614c5111b14c414c314c314c2111814c114c0,0x112f112e14ca112d112b112b112a112811281127112614c9112414c814c81122,0x113e113d113c113b113a1139113811371136113514cd113414cc1132113114cb,0x14d1114a114a114914d011481147114614cf11441143114214ce11401140113f,0x115911581157115611551154115411531153115211511150114f114e114d114c,0x116611651165116411631162116211611160115f115e115d115c115b115b115a,0x1176117511741173117211711170116f116e116d116c116b116a116911681167,0x11811180117f117f117e117d117d117c117c117b117a11791178117711771176,0x118c118b118b118b118a118a1189118911881187118711861185118411831182,0x14d414d514d414d411921192119214d314d314d314d2118e118e118d118d118c,0x14d9119a119a119a119a14d814d714d714d714d714d614d614d614d614d614d4,0x11a011a011a011a011a0119f119f119f119f119e119e14db14db14da14d914d9,0x14de11a511a514dd14dc14dc14dc14dc11a211a211a211a211a111a111a111a1,0x11ad14e314e214e214e211aa14e114e114e014e014e014df14df14de14de14de,0x14eb14ea14ea14e914e914e814e814e811b214e714e714e614e514e414e414e4,0xdc40dc40dc40dc30dc20dc10dc10dc00dc0075c0dbf0dbf0dbd0dbd0dbd14eb,0xb110b100dcc0b0f0b0f0dca0dc90dc80dc80dc70dc70dc60dc607630dc50dc5,0x14f414f314f314f214f114f014ef14ef14ee14ee14ed0b150b1414ec0b120b11,0x14ff11cb11cb14fe14fd14fc14fb14fa14f914f911c414f814f714f614f514f4,0x150a1509150811d511d411d41507150615061505150415031502150115011500,0x11e311e211e211e111e011e011df11de11dd11dd11dc11dc150d150c150c150b,0x150f150e11ef11ee11ed11ec11ec11ea11ea11e911e811e711e611e511e511e4,0x15151514151411fb1513151211f81511151111f611f511f5151011f311f311f2,0x1520151f151e151d151c151c151b1206151a1519120315181517120015161516,0x152b152a152a152a15291528152715261213152515251524152315221521120d,0x153715371536153615351535153415341533153215311530152f152e152d152c,0x1540153f153e153e153d153d153c153b153b153a153a12291539153815381538,0x154a154a15491548154812381547154712361546154615451544154315421541,0x15501550155012421242154f154e12401240154d123f154c154c123c123c154b,0x124a124a15531553155315531248124815521552155212461246124615511244,0x124b124b124b124b124b124b124a124a124a124a124a124a124a124a124a124a,0x12511250124f124f124f124e124e124d124d124d124c124d124d124c124c124b,0x1258125712571257125612561255125512541253125312531252125212511251,0x1261126112611260125f125e125e125d125c125c125b125a125a125a12591258,0x126d126d1555126a126a12681268155412671266126512641264126312621262,0x155c12771277155b127612741273155a127215591271155812701557126f1556,0x12861284128415641563128115621561127f127d1560155f155e127a155d155d,0x156b1292156a12901569128f1568128d128d128b128b12891567128815661565,0x156d12a112a112a0129f129e129d156c129b129b129912981297129612961294,0x12ae12ac12ac12ab12aa12a912a912a812a712a712a612a512a5156e12a312a3,0x157412ba12b912b815731572157212b512b41571157012b212b2156f12af12af,0x157e157d157c157b157b157a1579157915781577157712be12bd157615751575,0x15881587158715861585158515841584158315821582158115811580157f157f,0x15931592159115911590158f158f158f158e158d158c158b158b158a15891588,0x159b159b159a159a159a15991599159815981596159715961595159415941594,0x15a715a615a615a515a515a415a315a315a215a115a015a0159f159e159d159c,0x15b215b115b015af15af15ae15ad15ad15ad15ac15ab15aa15aa15a915a815a7,0x1301130015b815b715b615b615b515b515b515b415b412fb15b315b215b215b2,0x15bb130615ba15ba15ba15b915b915b913031303130213021302130113011301,0x15c115c115c015bf15bf15be15be15be15bd15bd15bd15bc15bc15bc15bb15bb,0x15c815c815c715c615c615c515c515c515c415c415c315c315c215c215c215c2,0x15cf15cf15ce15cd15cd15cd15cd15cc15cc15cb15cb15cb15ca15c915c915c9,0x15d815d715d715d615d515d515d515d415d315d215d215d115d115d115d015d0,0x132c15e115e115e0132915df15de15de15dd15dd132515dc15db15db15da15d9,0x15e9133815e815e7133615e61334133415e51332133215e415e4133015e315e2,0x13451343134313421341134115ec133f15eb133e08e3133d133c15ea133a1339,0x135113501350134f134e134d08f3134c134b08f0134a13491348134713471346,0x135e135d0903135c135b0901135a135913581357135713561355135413531352,0x9140913091109110910136713671366136513641363136213611360135f135f,0x920137215ef137115ee1370136f136e136d136c136c15ed136a136909150915,0x15f2137615f11374137415f0092809270ec509250925092409240ec40ec40921,0xece0ecd0ecd09360ecc0ecb0ecb09340eca0ec9137b137b13791379137815f3,0xed50ed5093f0ed30ed315f715f715f615f615f5093b15f415f40ecf0ecf0938,0x15f80edb0edb0eda0eda0ed90ed90ed90ed90ed80ed80ed70ed70ed60ed60ed6,0xee10ee00ee00ee00ee00edf0edf0edf0edf0ede0ede0ede0ede15f90edc15f9,0xee60ee50ee40ee40ee40ee40ee40ee30ee30ee30ee30ee30ee20ee10ee10ee1,0x95e095d095d095d095d095c095c095c095b095b095b095a095a095a0ee70ee6,0xc3e0eea0eea09630963096304c70ee90ee90ee80ee80ee8095f095f095e095e,0xef20ef10ef10ef00ef00eef0c430eef0eee0c410c410c400c4004cb0c3e0c3e,0xc4f0c4f0ef90ef90ef80ef70ef70ef70ef60ef60ef50ef40ef40ef30ef30ef2,0xc580c570c570c560c550c540c540c530c530c520c520c520c510c510c510c4f,0xc610c600c600f0a0f090c5e0c5e0c5d0c5d0c5c0c5c0c5c0c5b0c5a0c590c59,0xc6c0c6b0c6b0c6a0c6a0c690c680c670c660c660c660c650c640c640c630c62,0xc760c750c750c740c730c730c720c720c710c700c700c6f0c6e0c6e0c6d0c6d,0x1386050b0c7d15fb15fa0508050805070c7a0c7a0c790c780c780c770c770502,0xf1d0f1d138f138e138d138c15fe138b138a15fd15fd1388138715fc0c7e1386]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
    by_cases hcut1 : φ ≤ ((402:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((402:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
