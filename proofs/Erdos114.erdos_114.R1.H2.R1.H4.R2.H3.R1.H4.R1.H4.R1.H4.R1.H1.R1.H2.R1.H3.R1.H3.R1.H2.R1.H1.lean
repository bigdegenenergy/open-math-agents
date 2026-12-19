import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
  | 0 => #[0x3f3900,0x403800,0xf000f403901,0x1c001c403902,0x400040413903,0x470047413904,0x4f004e413905,0x650064423906,0x6c006a423907,0x7e007c433908,0x850083433909,0x95009244390a,0x9b009844390b,0xaa00a745390c,0xb100ad45390d,0xbe00ba46390e,0xc500c046390f,0xd200cc473910,0xd800d2473911,0xe500de483912,0xf100e9493913,0xf800ef493a14,0x10300fa4a3a15,0x10900ff4a3916,0x10a01004a3a16,0x115010a4b3a17,0x11c01104b3a18,0x12001144c3a18,0x127011a4c3a19,0x12b011e4d3a19,0x13101234d3a1a,0x13801294d3a1b,0x13c012d4e3a1b,0x14201324e3a1c,0x14d013b4f3a1d,0x15301414f3a1e,0x1570144503a1e,0x15d014a503a1f,0x1680152513a20,0x172015b523a21,0x17c0163533a22,0x185016b543a23,0x18c0170543a24,0x18f0174553a24,0x1950178553a25,0x19f0180563a26,0x1a90188573a27,0x1b2018f583a28,0x1b90194583a29,0x1bc0197593a29,0x1c2019b593a2a,0x1cb01a25a3a2b,0x1d601ab5b3b2c,0x1de01b05c3a2d,0x1df01b25c3b2d,0x1e801b85d3b2e,0x1f101bf5e3b2f,0x1f801c35e3b30,0x1fa01c55f3b30,0x20301cb603b31,0x20a01cf603b32,0x20d01d1613b32,0x21301d5613b33,0x21601d7623b33]
  | 1 => #[0x21c01db623b34,0x21e01dd633b34,0x22501e0633b35,0x22701e2643b35,0x22e01e6643b36,0x23001e8653b36,0x23701eb653b37,0x23901ed663b37,0x24001f0663b38,0x24201f2673b38,0x24801f5673b39,0x24b01f6683b39,0x25101f9683b3a,0x25301fb693b3a,0x25a01fd693b3b,0x25c01ff6a3b3b,0x26302026a3b3c,0x26502036b3b3c,0x26b02056b3b3d,0x26d02076c3b3d,0x26f020a6c3c3d,0x27402096c3b3e,0x275020d6c3c3e,0x276020b6d3b3e,0x278020e6d3c3e,0x27e02106d3c3f,0x28002116e3c3f,0x26d02096b3c3d,0x26402056a3c3c,0x25b0200693c3b,0x25301fc683c3a,0x24a01f7673c39,0x24701f6663c39,0x24101f2663c38,0x23f01f1653c38,0x23801ed653c37,0x23601eb643c37,0x22f01e8643c36,0x22601e3633c35,0x22401e1623c35,0x21d01dd623c34,0x21b01db613c34,0x21401d7613c33,0x20b01d1603c32,0x20801cf5f3c32,0x20201cb5f3c31,0x1ff01c95e3c31,0x1f901c55e3c30,0x1f601c25d3c30,0x1f001be5d3c2f,0x1ed01bc5c3c2f,0x1e601b85c3c2e,0x1dd01b15b3c2d,0x1d401aa5a3c2c,0x1ca01a3593c2b,0x1c4019e593c2a,0x1c1019b583c2a,0x1ba0197583c29,0x1b70194573c29,0x1b1018f573c28,0x1ae018c563c28,0x1a70187563c27,0x1a40184553c27,0x19e0180553c26]
  | 2 => #[0x1940178543c25,0x18d0173543c24,0x18a016f533c24,0x183016a533c23,0x1800167523c23,0x17a0162523c22,0x16f0159513c21,0x1650151503c20,0x15f014b503c1f,0x15b01484f3c1f,0x15501424f3c1e,0x151013f4e3c1e,0x14a01394e3c1d,0x14401344e3c1c,0x139012a4d3c1b,0x12e01214c3c1a,0x12301174b3c19,0x11d01114b3c18,0x11101074a3c17,0x10b01014a3c16,0xff00f6493c15,0xf300eb483c14,0xed00e5483c13,0xe000d9473c12,0xda00d3473c11,0xcd00c7463c10,0xc600c1463c0f,0xbf00ba453c0f,0xb800b4453c0e,0xb200ae453c0d,0xa300a0443c0c,0x9c0099443c0b,0x8c008a433c0a,0x850083433c09,0x7e007d433c08,0x6c006b423c07,0x650064423c06,0x4f004f413c05,0x480047413c04,0x400040413c03,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3f3c01,0x3f3c02,0x3e3c03,0x3e3c04,0x3e3c05,0x3e3c06,0x3d3c07,0x3d3c08,0x2100203d3c09,0x3700353d3c0a,0x4700453d3c0b,0x42003f3c3c0c,0x51004e3c3c0d,0x5f005b3c3c0e,0x6c00673c3c0f,0x7700723c3c10,0x7700723c3b10,0x83007d3c3c11,0x8d00873c3c12]
  | 3 => #[0x9700903c3b13,0xa2009a3c3c14,0xac00a33c3c15,0xab00a33c3b15,0xb400ab3c3b16,0xbe00b43c3b17,0xc700bc3c3b18,0xd000c53c3b19,0xd900cd3c3b1a,0xe000d33d3b1a,0xe800db3d3b1b,0xf100e33d3b1c,0xf900ea3d3b1d,0x10200f13d3b1e,0x10a00f93d3b1f,0x11000fe3e3b1f,0x11801053e3b20,0x120010c3e3b21,0x12801133e3b22,0x135011f3f3b23,0x13d01253f3b24,0x145012c3f3b25,0x1510136403b26,0x159013d403b27,0x1640147413b28,0x16c014d413b29,0x1770156423b2a,0x17f015c423b2b,0x18a0165433b2c,0x192016b433b2d,0x195016e443b2d,0x19c0174443b2e,0x1a00177453b2e,0x1a7017c453b2f,0x1af0181453b30,0x1b20184463b30,0x1b10182463a30,0x1b9018a463b31,0x1c20190473a32,0x1cd0197483a33,0x1d7019f493a34,0x1de01a4493a35,0x1e101a64a3a35,0x1e801ab4a3a36,0x1eb01ad4b3a36,0x1ee01b04c3a36,0x1f501b44c3a37,0x1ff01bb4d3a38,0x20901c14e3a39,0x20c01c34f3a39,0x21301c84f3a3a,0x21501ca503a3a,0x21f01d0513a3b,0x22201d2523a3b,0x22901d5523a3c,0x22b01d7533a3c,0x22e01d9543a3c,0x23501dd543a3d,0x23601dc55393d,0x23701df553a3d,0x23801de56393d,0x23f01e156393e,0x24101e357393e,0x24401e458393e]
  | 4 => #[0x24601e659393e,0x24d01e959393f,0x24f01eb5a393f,0x25201ec5b393f,0x25401ee5c393f,0x25601ef5d393f,0x25801f15e393f,0x25901ef5f383f,0x25b01f35f393f,0x25b01f160383f,0x25501ee60383e,0x25701f061383e,0x25001ed61383d,0x25301ef62383d,0x24c01ec62383c,0x24601e962383b,0x24801eb63383b,0x24001e563373a,0x24101e863383a,0x23901e2633739,0x23301df633738,0x22a01db623737,0x22d01dc633737,0x22401d8623736,0x21d01d4623735,0x21701d1623734,0x20e01cc613733,0x20801c8613732,0x20201c5613731,0x20001c3613631,0x1f701bd603630,0x1f101b960362f,0x1e801b45f362e,0x1e201b05f362d,0x1d901aa5e362c,0x1d301a65e362b,0x1ca019f5d362a,0x1c4019b5d3629,0x1c101995c3629,0x1bb01955c3628,0x1b501905c3627,0x1b2018e5b3627,0x1ac01895b3626,0x1a201825a3625,0x1a201815a3525,0x19c017d5a3524,0x198017a593524,0x1920175593523,0x189016e583522,0x183016a583521,0x1800166573521,0x17a0162573520,0x170015a56351f,0x16a015556351e,0x167015255351e,0x161014d55351d,0x15d014a54351d,0x157014554351c,0x151014054351b,0x14d013d53351b,0x148013853351a,0x13e012f523519,0x13d012e523419,0x138012b523518]
  | 5 => #[0x1340126513518,0x129011d503417,0x1230118503416,0x119010e4f3415,0x10e01054e3414,0x10901004e3413,0xfe00f64d3412,0xf300ec4c3411,0xe800e24b3410,0xe200dd4b340f,0xdc00d74a340f,0xd700d24a340e,0xcb00c649340d,0xc500c149340c,0xbe00ba48330c,0xb900b648340b,0xac00a947340a,0xac00a947330a,0x9e009c463309,0x990097463308,0x90008e453308,0x8b0089453307,0x7b007a443306,0x6a006a433305,0x650064433304,0x570057423304,0x520051423303,0x3a003a413302,0x380038413301,0x403300,0x3f3300,0x3f3200,0x3e3301,0x3d3301,0x3d3202,0x3d3203,0x3c3203,0x3b3204,0x3b3205,0x3a3206,0x393207,0x393208,0x383209,0x38320a,0x37320a,0x37320b,0x36320c,0x35320d,0x35310d,0x34310e,0x34310f,0x333110,0x333111,0x323112,0x323113,0x313114,0x303115,0x303116,0x2f3117,0x2f3018,0x2e3119,0x2d301a,0x2b001f2d301b,0x3200262c301c]
  | 6 => #[0x4f00412c301d,0x6500552c301e,0x5500452b301e,0x6900592b301f,0x7b00692b3020,0x80006d2a3021,0x90007b2a3022,0x94007f293023,0xa3008c293024,0xa00089292f24,0xae0096292f25,0xb20099282f26,0xbf00a4282f27,0xcc00af282f28,0xd700b9282f29,0xd000b2272f29,0xdc00bc272f2a,0xe700c6272f2b,0xf200cf272f2c,0xf000cd272e2c,0xfb00d6272e2d,0x10600de272e2e,0x11000e7272e2f,0x10a00e1262e2f,0x11400ea262e30,0x11a00ef272e30,0x12400f7272e31,0x11f00f2262e31,0x12e00fe272e32,0x1380106272e33,0x1350103272d33,0x13f010a272d34,0x1480111272d35,0x1520118272d36,0x156011c282d36,0x15f0123282d37,0x1690129282d38,0x1760133292d39,0x1730130292c39,0x17c0136292c3a,0x180013a2a2c3a,0x189013f2a2c3b,0x18d01432b2c3b,0x19601482b2c3c,0x199014b2c2c3c,0x1a201512c2c3d,0x19f014d2c2b3d,0x1a301502d2b3d,0x1a701532e2b3d,0x1af01582e2b3e,0x1b3015b2f2b3e,0x1b6015e302b3e,0x1be0162302b3f,0x1c20165312b3f,0x1bf0161312a3f,0x1c30164322a3f,0x1c60167332a3f,0x1ca0169342a3f,0x1cd016c352a3f,0x1ce016b36293f,0x1d1016f362a3f,0x1d2016d37293f,0x1d5016f38293f,0x1d8017239293f]
  | 7 => #[0x1d1016e39293e,0x1d401713a293e,0x1d701733b293e,0x1d801713c283e,0x1d1016e3c283d,0x1d401713d283d,0x1d801733e283d,0x1d101703e283c,0x1d401723f283c,0x1d7017440283c,0x1d5017040273c,0x1d0017140283b,0x1d1016f41273b,0x1cd016e42273a,0x1d0017043273a,0x1c9016d432739,0x1cc016f442739,0x1c5016c442738,0x1c1016b452737,0x1bf0167452637,0x1b80164452636,0x1bb0167462636,0x1b50163462635,0x1b10163472634,0x1ab015f472633,0x1ae0162482633,0x1ac015e482533,0x1a5015b482532,0x1a2015a492531,0x19c0157492530,0x195015449252f,0x19801564a252f,0x19201534a252e,0x18a014c4a242d,0x18c014f4a252d,0x185014c4a252c,0x18401494a242c,0x18101484b242b,0x17a01454b242a,0x17401414b2429,0x16e013d4b2428,0x168013a4b2427,0x16101364b2426,0x15b01324b2425,0x15a01304b2325,0x154012c4b2324,0x14e01284b2323,0x14801244b2322,0x14201204b2321,0x13c011c4b2320,0x13601184b231f,0x12f01124b221e,0x129010e4b221d,0x123010a4b221c,0x11d01064b221b,0x11200fd4a221a,0x10d00f94a2219,0x10700f44a2218,0x10100f04a2217,0x10000ef4a2117,0xf500e5492116,0xf000e1492115,0xea00dd492114,0xde00d2482113]
  | 8 => #[0xd900ce482112,0xd300c9482111,0xc700be472110,0xc200ba47210f,0xc100b947200f,0xbc00b447200e,0xb400ad46200e,0xaf00a946200d,0xa900a446200c,0x9c009745200b,0x96009345200a,0x880085442009,0x820080442008,0x7d007b442007,0x720070431f07,0x6d006b431f06,0x680067431f05,0x550054421f04,0x500050421f03,0x3e003e411f03,0x390038411f02,0x380038411f01,0xe000e401f01,0x401f00,0x3f1f00,0x3f1e00,0x3e1e01,0x3d1e02,0x3d1e03,0x3c1e04,0x3b1e05,0x3b1e06,0x3a1e07,0x391d08,0x381d09,0x381d0a,0x371d0a,0x371d0b,0x361d0c,0x361d0d,0x351d0e,0x341d0f,0x341c10,0x331c11,0x321c11,0x321c12,0x311c12,0x311c13,0x301c14,0x301c15,0x2f1c15,0x2f1c16,0x2e1c17,0x2d1b17,0x2d1b18,0x2c1b19,0x2c1b1a,0x2b1b1a,0x2b1b1b,0x2a1b1c,0x291b1c,0x291b1d,0x281b1e,0x281b1f]
  | 9 => #[0x271a1f,0x271a20,0x261a20,0x261a21,0x251a21,0x251a22,0x251a23,0x241a23,0x241a24,0x231a24,0x231a25,0x221a25,0x221926,0x211927,0x211928,0x201928,0x201929,0x1f192a,0x3e001f1f192b,0x1e00081e192b,0x4600241e192c,0x1500041d182c,0x4300201d182d,0x4b00261c182e,0x6300381c182f,0x53002b1b182f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x610034191831,0x57002c191731,0x6d003c191732,0x80004b191733,0x730040181733,0x86004e181734,0x790044171734,0x83004a171635,0x8b0051171735,0x910055161736,0x89004d161636,0x990059161637,0x8e0050151637,0x9e005c151638,0x940053141638,0xa3005e141639,0x9b0057141539,0x91004e131539,0xa1005913153a,0xaf006313153b,0xa6005c12153b,0xb4006612153c,0xac005e12143c,0xa3005711143c,0xb1006011143d,0xbf006911143e,0xb6006111133e,0xcb006f12133f,0xc3006911133f,0xc2006612123f,0xca006c13123f,0xd1007114123f,0xc9006914113f,0xd0006e15113f,0xd8007316113f]
  | 10 => #[0xcc006d16113e,0xc3006416103e,0xcb006917103e,0xd2006e18103e,0xc7006818103d,0xc60064190f3d,0xcf006d19103d,0xcd00691a0f3d,0xc300631a0f3c,0xca00691b0f3c,0xc700681c0f3b,0xc600641d0e3b,0xbb005e1d0e3a,0xc300641e0e3a,0xc000631f0e39,0xc80069200e39,0xbd0063200e38,0xc50068210e38,0xbb0063210e37,0xba005f220d37,0xb8005f230d36,0xc00064240d36,0xb6005f240d35,0xbe0065250d35,0xab0056250c34,0xb4005f250d34,0xbc0065260d34,0xaa0056260c33,0xb2005c270c33,0xa80057270c32,0xa70057280c31,0xaf005d290c31,0xa60058290c30,0xae005e2a0c30,0x9c004f2a0b2f,0xa500562b0b2f,0x9b00502b0b2e,0xa400572c0b2e,0x9b00512c0b2d,0xa400582d0b2d,0x9a00532d0b2c,0xa400592e0b2c,0x9a00542e0b2b,0x9a00552f0b2a,0x92004d2f0a2a,0x92004e300a29,0x890049300a28,0x930050310a28,0x89004b310a27,0x8a004d320a26,0x78003f320925,0x8b004f330a25,0x82004a330a24,0x860049340924,0x7c0044340923,0x7e0047350922,0x750042350921,0x770045360920,0x6e003f36091f,0x73004037081f,0x6a003b37081e,0x60003537081d,0x64003a38081c,0x69003f39081b]
  | 11 => #[0x5f003939081a,0x58003139071a,0x65003f3a0819,0x5b00393a0818,0x4a002a3a0717,0x5c00383b0717,0x5200323b0716,0x48002c3b0715,0x5100343c0714,0x47002e3c0713,0x3c00263c0712,0x35001f3c0612,0x43002b3d0611,0x3800243d0610,0x2c001b3d060f,0x3d002b3e060e,0x3300243e060d,0x27001b3e060c,0x18000e3e060b,0x3e060a,0x3e050a,0x25001b3f0509,0x1900113f0508,0x3f0507,0x3f0506,0x3f0505,0x3f0404,0x3f0403,0x3f0402,0x3f0401,0x3f0400,0x3f0302,0x3f0303,0x3f0304,0x3f0305,0x3f0306,0x3f0307,0x3e0207,0x3e0308,0x3e0309,0x3e020a,0x3e020b,0x3e020c,0x3d020c,0x3d020d,0x3d020e,0x3d020f,0x3c010f,0x3c0110,0x3c0111,0x3c0112,0x3b0112,0x3b0113,0x3b0114,0x3a0015,0x3a0115,0x3a0116,0x390017,0x390018,0x390019,0x380019,0x38001a,0x37001b,0x37001c]
  | 12 => #[0x36001d,0x36001e,0x35001f,0x350020,0x340021,0x340022,0x330022,0x330023,0x320023,0x320024,0x320025,0x310025,0x300026,0x300027,0x2f0027,0x2f0028,0x2e0029,0x2d002a,0x2d002b,0x2c002b,0x2c002c,0x2b002c,0x2b002d,0x2a002d,0x2a002e,0x29002f,0x28002f,0x280030,0x270031,0x260032,0x250033,0x240033,0x240034,0x230034,0x230035,0x220035,0x220036,0x210036,0x210037,0x200037,0x1f0038,0x1e0038,0x1e0039,0x1d0039,0x1d003a,0x1c003a,0x1b003b,0x1a003b,0x1a003c,0x19003c,0x18003c,0x18013d,0x17003d,0x17013d,0x16013e,0x15013e,0x15023e,0x14023e,0x14023f,0x13023f,0x13033f,0x12023f,0x12033f,0x11033f]
  | 13 => #[0x11043f,0x10043e,0x11043e,0x10053e,0x10053d,0x11053d,0x11063d,0x11063c,0x12063c,0x12063b,0x13063b,0x13063a,0x13073a,0x140739,0x140738,0x150738,0x150737,0x150837,0x160736,0x160836,0x160835,0x170835,0x170834,0x180834,0x180833,0x180933,0x190932,0x190931,0x1a0931,0x1a0930,0x1b0930,0x1b0a2f,0x1c092e,0x1c0a2e,0x1c0a2d,0x1d0a2d,0x1d0a2c,0x1e0a2c,0x1e0a2b,0x1f0a2a,0x1f0b2a,0x1f0b29,0x200b29,0x200b28,0x210b27,0x220b26,0x230b25,0x240b24,0x240c24,0x240c23,0x250c22,0x260c21,0x270c20,0x270c1f,0x280c1f,0x280d1e,0x290d1e,0x290c1d,0x2a0d1c,0x2b0d1b,0x2b0d1a,0x2c0d1a,0x2c0d19,0x2d0d19]
  | 14 => #[0x2d0d18,0x2e0e17,0x2f0e16,0x300e15,0x300e14,0x310e14,0x320e13,0x320e12,0x330e11,0x340e10,0x340f10,0x340f0f,0x350f0e,0x360f0d,0x360f0c,0x370f0c,0x370f0b,0x380f0a,0x38100a,0x391009,0x390f08,0x3a1008,0x3a1007,0x3b1006,0x3b1005,0x3c1005,0x3c1004,0x3d1003,0x3d1102,0x3e1101,0x3f1100,0x401100,0xd000c401101,0x380038411102,0x3c003b411103,0x530052421104,0x530052421204,0x580056421205,0x6a0067431206,0x6e006b431207,0x7e007a441208,0x83007d441209,0x87008144120a,0x91008b45130a,0x96008f45130b,0x9a009145120c,0x9b009345130c,0xa8009e46130d,0xad00a146130e,0xb200a546130f,0xbe00af471310,0xc300b2471311,0xc900b7471412,0xcf00bd481412,0xd400c1481413,0xd900c4481414,0xde00c7481415,0xe900cf491416,0xee00d2491417,0xf300d4491418,0xf800d7491419,0xfa00da491519,0xff00dd49151a,0x10900e44a151b]
  | 15 => #[0x10e00e64a151c,0x11400e84a151d,0x11900eb4a151e,0x11e00ed4a151f,0x12400ef4a1520,0x12b00f64a1621,0x13000f84a1622,0x13600fa4a1623,0x13b00fc4a1624,0x14100fe4a1625,0x14801054a1726,0x14c01014a1627,0x14e01074a1727,0x15301084a1728,0x159010a4a1729,0x1550108491729,0x15b010a49172a,0x161010b49172b,0x163011149182b,0x169011349182c,0x16e011449182d,0x16b011248182d,0x171011448182e,0x177011548182f,0x173011447182f,0x1790115471830,0x17f0117471831,0x181011d471931,0x187011f471932,0x184011d461932,0x18a011e461933,0x18d011e451934,0x193011f451935,0x18f011e441935,0x1980126441a36,0x1950124431a36,0x19b0126431a37,0x1980124421a37,0x19e0126421a38,0x19b0124411a38,0x1a10126411a39,0x19e0124401a39,0x1a8012c401b3a,0x1a4012a3f1b3a,0x1aa012c3f1b3b,0x1a7012a3e1b3b,0x1a301283d1b3b,0x1aa012a3d1b3c,0x1a601283c1b3c,0x1aa012f3c1c3c,0x1ad012f3b1c3d,0x1a9012c3a1c3d,0x1b0012f3a1c3e,0x1ac012d391c3e,0x1a9012a381c3e,0x1a50128371c3e,0x1a9012e371d3e,0x1af0131371d3f,0x1ac012f361d3f,0x1a8012c351d3f,0x1a5012a341d3f,0x1a10128331d3f,0x1a4012e331e3f,0x1a1012b321e3f]
  | 16 => #[0x19d0129311e3f,0x1990126301e3f,0x19601242f1e3f,0x19901292f1f3f,0x19501272e1f3f,0x18a01202d1f3e,0x186011d2c1f3e,0x17a01162b1f3d,0x17d011b2b203d,0x17901182a203d,0x16c011129203c,0x160010828203b,0x163010d28213b,0x156010427213a,0x14d00ff272139,0x14800fb262139,0x14000f5262138,0x14300fa262238,0x13a00f4262237,0x12b00e9252236,0x12200e3252235,0x11800dc252234,0x11200d9252333,0x10800d1252332,0xfe00ca252331,0xf300c2252330,0xe900ba25232f,0xde00b125232e,0xe100b525242e,0xd500ac25242d,0xca00a225242c,0xd100a926242c,0xc6009f26242b,0xb9009526242a,0xad008b262429,0x9f007f262428,0xab008b272528,0x9e0080272527,0x8d0070272426,0x900073272526,0x8b0070282525,0x7c0062282524,0x6a0053282523,0x77005f292523,0x65004f292522,0x50003c292521,0x4b00382a2520,0x3200222a261f,0x2c001c2b261e,0x2b261d,0x2c261c,0x2c261b,0x2d261a,0x2d2619,0x2e2618,0x2e2718,0x2f2717,0x2f2716,0x302715,0x312714,0x312713,0x322712,0x322711,0x332710]
  | 17 => #[0x33280f,0x34280f,0x34270e,0x35280d,0x36280c,0x36280b,0x37280b,0x37280a,0x382809,0x382808,0x392807,0x3a2807,0x3a2806,0x3a2905,0x3b2905,0x3c2904,0x3c2903,0x3d2902,0x3e2901,0x3e2900,0x3f2900,0x402900,0xf000e402901,0x380038412901,0x390039412a02,0x510051422a03,0x510051422903,0x640064432a04,0x690068432a05,0x750074442a05,0x7a0079442a06,0x840083452a06,0x890087452a07,0x970095462a08,0x9c009a462a09,0xaa00a7472a0a,0xb600b3482a0b,0xbc00b8482b0c,0xc800c3492b0d,0xd400ce4a2b0e,0xd900d34a2b0f,0xdf00d94b2b0f,0xea00e34c2b10,0xef00e74c2b11,0xfa00f14d2b12,0x10000f64d2b13,0x10500fb4e2b13,0x10a00ff4e2b14,0x11401084f2b15,0x11f0111502b16,0x11f0112502c16,0x129011b512c17,0x12f011f512c18,0x1380127522c19,0x13e012c522c1a,0x1420130532c1a,0x1480134532c1b,0x14c0138542c1b,0x151013c542c1c,0x15b0143552c1d,0x1600147552c1e,0x16a014f562c1f,0x1730156572c20,0x1740158572d20]
  | 18 => #[0x179015c572d21,0x1820163582d22,0x1880167582d23,0x18c016a592d23,0x191016d592d24,0x19a01745a2d25,0x1a001785a2d26,0x1a9017e5b2d27,0x1af01815b2d28,0x1b201845c2d28,0x1b801875c2d29,0x1b9018a5c2e29,0x1c2018f5d2e2a,0x1c701935d2e2b,0x1d001985e2e2c,0x1d6019b5e2e2d,0x1dc019e5e2e2e,0x1df01a15f2e2e,0x1e501a45f2e2f,0x1eb01a65f2e30,0x1ee01a8602e30,0x1f501ae602f31,0x1fb01b1602f32,0x20401b5612f33,0x20a01b8612f34,0x21001ba612f35,0x21601bd612f36,0x21c01bf612f37,0x21e01c3613037,0x22401c5613038,0x22a01c7613039,0x23001c961303a,0x23601cb61303b,0x23e01d161313c,0x23a01cc60303c,0x23c01d060313c,0x24201d260313d,0x24701d35f313e,0x24401d15e313e,0x24c01d75e323f,0x24a01d65d323f,0x24801d55c323f,0x24601d35b323f,0x24301d25a323f,0x24101d059323f,0x24301d459333f,0x23e01cf58323f,0x24001d358333f,0x23e01d157333f,0x23701cf57333e,0x23501cd56333e,0x23201cb55333e,0x23001ca54333e,0x22901c754333d,0x22701c553333d,0x22401c352333d,0x22601c752343d,0x21f01c452343c,0x21b01be51333c,0x21d01c251343c,0x21a01c050343c,0x21101ba4f343b,0x20e01b84e343b,0x20701b54e343a]
  | 19 => #[0x20401b34d343a,0x1fb01ad4c3439,0x1f101a74b3438,0x1f001a74a3538,0x1e801a34a3537,0x1e4019e493437,0x1de019c493536,0x1d40196483535,0x1d10193473535,0x1ca018f473534,0x1c7018c463534,0x1c00187463533,0x1b60180453532,0x1ab0178443531,0x1a40173443530,0x1a00170433530,0x199016b43352f,0x190016442362e,0x188015f42362d,0x185015c41362d,0x17d015641362c,0x172014d40362b,0x16a014740362a,0x1630141403629,0x15e013d3f3629,0x15701373f3628,0x14f01313f3627,0x14b012d3e3627,0x14301273e3626,0x13b01203e3625,0x133011a3e3624,0x12e01153d3624,0x126010e3d3623,0x11e01083d3622,0x11f01093d3722,0x11701023d3721,0x10900f63c3720,0x10100ef3c371f,0xf800e73c371e,0xf000e03c371d,0xe700d83c371c,0xdf00d13c371b,0xd800ca3b371b,0xcf00c23b371a,0xc600ba3b3719,0xbc00b13b3718,0xb300a83b3717,0xa900a03b3716,0x9f00963b3715,0x95008d3b3714,0x8a00833b3713,0x8000793b3812,0x73006d3b3711,0x6800623b3810,0x6900643c380f,0x5d00583c380e,0x4f004b3c380d,0x3f003c3c380c,0x2b00283c380b,0x3c380a,0x3c3809,0x3d3808,0x3d3807,0x3d3806]
  | 20 => #[0x3d3805,0x3e3804,0x3e3803,0x3e3802,0x3f3801,0x3f3800,0x3a003a413902,0x5e005d423905,0x770076433907,0xa400a145390b,0xb800b446390d,0xcb00c647390f,0xd800d2483910,0xde00d8483911,0xeb00e3493912,0xfd00f44a3a14,0x10e01044b3916,0x10f01054b3a16,0x11a010f4c3a17,0x13601284e3a1a,0x14601364f3a1c,0x151013f503a1d,0x15b0148513a1e,0x161014d513a1f,0x16b0156523a20,0x175015e533a21,0x17f0167543a22,0x1920177563a24,0x199017b563a25,0x1a20183573a26,0x1ac018b583a27,0x1bf01995a3a29,0x1c5019e5a3a2a,0x1ce01a55b3a2b,0x1d801ad5c3b2c,0x1e201b45d3b2d,0x1eb01bb5e3b2e,0x1f401c15f3b2f,0x1fd01c7603b30,0x20601ce613b31,0x20f01d3623b32,0x22101df643b34,0x22a01e4653b35,0x23301e9663b36,0x27c020f6c3c3f,0x273020b6b3c3e,0x26b02076a3c3d,0x2620203693c3c,0x25901ff683c3b,0x25001fa673c3a,0x24501f4653c39,0x23c01ef643c38,0x23301ea633c37,0x22d01e6633c36,0x22a01e4623c36,0x22101df613c35,0x21801d9603c34,0x21201d5603c33,0x20f01d35f3c33,0x20601cd5e3c32,0x1fd01c65d3c31,0x1f301c05c3c30,0x1ea01b95b3c2f,0x1e401b55b3c2e]
  | 21 => #[0x1e101b25a3c2e,0x1da01ae5a3c2d,0x1d101a7593c2c,0x1c701a0583c2b,0x1be0198573c2a,0x1b40191563c29,0x1ab0189553c28,0x1a10181543c27,0x19a017d543c26,0x1970179533c26,0x1900174533c25,0x187016c523c24,0x17c0164513c23,0x176015f513c22,0x16c0156503c21,0x162014d4f3c20,0x15701444e3c1f,0x14601354d3c1d,0x13f01304d3c1c,0x13501264c3c1b,0x12a011c4b3c1a,0x11f01124a3c19,0x118010c4a3c18,0x10c0102493c17,0x10600fc493c16,0xfa00f1483c15,0xe700e0473c13,0xd300cd463c11,0xb100ad443c0e,0xaa00a6443c0d,0x940091433c0b,0x7b0079423c09,0x740072423c08,0x570056413c06,0x1a00183e3c07,0x5500523d3c0c,0x62005e3d3c0d,0x6e006a3d3c0e,0x7900743d3c0f,0x83007e3d3c10,0x83007e3d3b10,0x8e00883d3c11,0x9800913d3c12,0xa1009a3d3b13,0xab00a33d3c14,0xb400ac3d3c15,0xb300ab3d3b15,0xbd00b33d3b16,0xc600bc3d3b17,0xce00c43d3b18,0xde00d23e3b19,0xe600da3e3b1a,0xef00e13e3b1b,0xf700e93e3b1c,0xff00f03e3b1d,0x10d00fd3f3b1e,0x11501043f3b1f,0x11d010a3f3b20,0x12a0116403b21,0x132011d403b22,0x13a0123403b23,0x146012e413b24,0x14e0134413b25,0x155013a413b26]
  | 22 => #[0x159013e423b26,0x1610144423b27,0x168014a423b28,0x16c014e433b28,0x1740154433b29,0x17b015a433b2a,0x17f015d443b2a,0x1860163443b2b,0x191016c453b2c,0x1980171453b2d,0x1a3017a463b2e,0x1ae0182473b2f,0x1b50187473b30,0x1b8018a483b30,0x1b70188483a30,0x1bf018f483b31,0x1c20192493b31,0x1c80195493a32,0x1d3019d4a3a33,0x1dd01a44b3a34,0x1e401a94b3a35,0x1e701ab4c3a35,0x1f101b24d3a36,0x1f401b44e3a36,0x1fb01b94e3a37,0x1fd01bb4f3a37,0x20501bf4f3a38,0x20701c1503a38,0x20e01c6503a39,0x21101c8513a39,0x21b01ce523a3a,0x22401d4533a3b,0x22701d6543a3b,0x23001db553a3c,0x23301dd563a3c,0x23a01e1563a3d,0x23c01e2573a3d,0x23a01df57393d,0x23e01e4583a3d,0x23d01e158393d,0x24801e85a393e,0x24b01e95b393e,0x25d01f460393f,0x25e01f261383f,0x25f01f661393f,0x26001f462383f,0x25901f162383e,0x25b01f363383e,0x25501f063383d,0x24e01ed63383c,0x25101ef64383c,0x24a01ec64383b,0x24201e764373a,0x24401ea64383a,0x23c01e4643739,0x23501e1643738,0x22f01de643737,0x22601d9633736,0x22001d6633735,0x21a01d3633734,0x21101ce623733,0x20a01cb623732,0x1fa01bf613630,0x1eb01b660362e]
  | 23 => #[0x1dc01ac5f362c,0x1cd01a25e362a,0x3c3204,0x3a3207,0x35310e,0x343110,0x333112,0x323114,0x313115,0x303117,0x2100182f3119,0x2300192e301a,0x4500392e301b,0x4a003d2d301c,0x6000522d301d,0x7700662c301f,0x8b00782b3021,0x9a00852b3022,0x9e00882a3023,0xac00952a3024,0xaa00922a2f24,0xb7009e2a2f25,0xbb00a1292f26,0xc700ac292f27,0xd300b6292f28,0xde00c0292f29,0xe900c9292f2a,0xee00cc282f2b,0xf900d5282f2c,0xf700d3282e2c,0x10100db282e2d,0x10b00e4282e2e,0x11600ec282e2f,0x12000f4282e30,0x12900fc282e31,0x1330103282e32,0x13d010a282e33,0x13f010c292d33,0x1490113292d34,0x152011a292d35,0x15b0120292d36,0x15f01242a2d36,0x168012b2a2d37,0x17101312a2d38,0x17501352b2d38,0x17e013b2b2d39,0x17c01372b2c39,0x184013d2b2c3a,0x18801412c2c3a,0x19101462c2c3b,0x19501492d2c3b,0x19d014f2d2c3c,0x1a101522e2c3c,0x1ad015a2f2c3d,0x1ab01562f2b3d,0x1ae0159302b3d,0x1ba0161312b3e,0x1bd0164322b3e,0x1c10166332b3e,0x1c9016b332b3f,0x1cc016d342b3f,0x1d40171372a3f,0x1d70174382a3f,0x1db0176392a3f]
  | 24 => #[0x1dc01743a293f,0x1df01773b293f,0x1e201793c293f,0x1db01763c293e,0x1de01783d293e,0x1e1017a3e293e,0x1df01763e283e,0x1db01753f283d,0x1de017840283d,0x1da017741283c,0x1dd017942283c,0x1db017442273c,0x1d9017843283b,0x1d7017343273b,0x1da017544273b,0x1d3017244273a,0x1d6017545273a,0x1cf0172452739,0x1d20174462739,0x1cb0171462738,0x1ce0173472738,0x1c70170472737,0x1c5016c472637,0x1c2016b482636,0x1bb0168482635,0x1be016a492635,0x1b70167492634,0x1b401674a2633,0x1b201634a2533,0x1ac01604a2532,0x1a8015f4b2531,0x1a2015c4b2530,0x19c01594b252f,0x19901584c252e,0x19101524c242d,0x19201554c252d,0x18c01514c252c,0x18a014e4c242c,0x184014b4c242b,0x17e01484c242a,0x17b01474d2429,0x17501444d2428,0x16f01404d2427,0x169013c4d2426,0x16301394d2425,0x16201364d2325,0x15c01334d2324,0x156012f4d2323,0x150012b4d2322,0x14601244c2321,0x14001204c2320,0x13a011c4c231f,0x13301164c221e,0x12d01124c221d,0x127010e4c221c,0x11701024b221a,0x11100fd4b2219,0x10c00f94b2218,0xfb00ea4a2116,0xf500e64a2115,0xe400d8492113,0xdf00d4492112,0xce00c5482110,0xc800c048210f]
  | 25 => #[0xa4009f46200b,0x91008e452009,0x7d007b441f07,0x3e1e00,0x3b1e04,0x351d0d,0x331d0f,0x331c10,0x2d1c17,0x2a1b1b,0x271b1f,0xba006712143d,0xc7006f12143e,0xbe006712133e,0xd2007413133f,0xd9007715123f,0xdf007817113f,0xd4007217113e,0xda007319103e,0xe000781a103e,0xd600721a103d,0xdd00771b103d,0xd5006e1b0f3d,0xd2006e1c0f3c,0xd900731d0f3c,0xce006d1d0f3b,0xd600721e0f3b,0xd4006e1f0e3b,0xca00691f0e3a,0xd2006e200e3a,0xcf006e210e39,0xd60072220e39,0xcd006d220e38,0xd40072230e38,0xca006d230e37,0xc20064230d37,0xca0069240d37,0xc8006a250d36,0xc6006a260d35,0xbc0061270c34,0xc4006a270d34,0xcb006f280d34,0xba0062280c33,0xc20067290c33,0xb90062290c32,0xb800632a0c31,0xbf00682b0c31,0xb600642b0c30,0xae005b2c0b2f,0xb600612d0b2f,0xad005d2d0b2e,0xb500622e0b2e,0xad005e2e0b2d,0xac005f2f0b2c,0xac0061300b2b,0xa3005c300b2a,0xa50059310a2a,0x9c0055310a29,0xa5005b320a29,0x9d0057320a28,0x9d0059330a27,0x950054330a26,0x9e005b340a26,0x8e004e340925]
  | 26 => #[0x960057340a25,0x970059350a24,0x900051350924,0x87004c350923,0x920053360923,0x89004f360922,0x81004a360921,0x8b0052370921,0x83004e370920,0x86005138091f,0x7f004938081f,0x77004438081e,0x7a004939081d,0x72004439081c,0x7e004d3a081c,0x7600493a081b,0x6e00443a081a,0x67003c3a071a,0x7200493b0819,0x6a00453b0818,0x6a00433c0717,0x62003f3c0716,0x5a003a3c0715,0x6100413d0714,0x59003d3d0713,0x5100373d0712,0x4c00313d0612,0x56003a3e0611,0x4e00363e0610,0x4600313e060f,0x4300333f060c,0x3b002e3f060b,0x3200273f060a,0x2f00233f050a,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3e0306,0x3e0307,0x3d020a,0x3d020b,0x3c020e,0x3c020f,0x3b0110,0x3b0111,0x3a0113,0x3a0114,0x390115,0x390116,0x380017,0x380018,0x370019,0x37001a,0x36001b,0x36001c,0x35001d,0x35001e,0x34001e,0x34001f,0x330020,0x330021,0x320022,0x310023]
  | 27 => #[0x310024,0x300025,0x2f0025,0x2f0026,0x2e0027,0x2e0028,0x2d0028,0x2d0029,0x2c0029,0x2c002a,0x2b002b,0x2a002b,0x2a002c,0x29002d,0x28002e,0x27002f,0x260030,0x260031,0x250031,0x240032,0x230033,0x220034,0x210034,0x210035,0x200035,0x200036,0x1f0036,0x1f0037,0x1e0037,0x1d0038,0x1c0039,0x1b0039,0x1b003a,0x1a003a,0x19003b,0x17003c,0x16013d,0x16003d,0x15013d,0x14013e,0x13013e,0x13023e,0x11023f,0x10033f,0x10043f,0x210b28,0x220b27,0x250c23,0x260c22,0x270c21,0x2a0c1d,0x2b0d1c,0x2e0d18,0x2f0e17,0x330e12,0x350f0f,0x380f0b,0x39100a,0x3a0f08,0x5c005a421206,0x73006f431208,0x88008244130a,0xa0009645130d,0xb700a8461310]
  | 28 => #[0xbc00ac461311,0xce00bb471413,0xd300be471414,0xe300ca481416,0xe800cd481417,0xee00d0481418,0xf300d2481419,0xf400d6481519,0xfa00d848151a,0xff00db48151b,0x10400e049151b,0x10a00e249151c,0x10f00e549151d,0x11400e749151e,0x11a00e949151f,0x11f00ec491520,0x12600f2491621,0x12c00f5491622,0x13100f7491623,0x13700f9491624,0x13300f6481624,0x13800f8481625,0x14000ff481726,0x14400fc481627,0x1460101481727,0x14c0103481728,0x1510105481729,0x157010748172a,0x159010747172b,0x15b010c47182b,0x161010e47182c,0x167011047182d,0x164010e46182d,0x169011046182e,0x16f011246182f,0x1720111451830,0x1780113451831,0x17a0119451931,0x17d0119441932,0x183011b441933,0x1800119431933,0x186011a431934,0x189011a421935,0x18f0121411a36,0x1950122411a37,0x1920121401a37,0x1980122401a38,0x19401203f1a38,0x19b01223f1a39,0x19701203e1a39,0x1a001283e1b3a,0x19d01263d1b3a,0x19901243c1b3a,0x1a001263c1b3b,0x19c01243b1b3b,0x1a301263b1b3c,0x19f01243a1b3c,0x19b0122391b3c,0x19f0128391c3c,0x1a6012a391c3d,0x1a20128381c3d,0x19e0126371c3d,0x1a20126361c3e,0x19e0124351c3e]
  | 29 => #[0x1a1012a351d3e,0x19e0128341d3e,0x19d0126321d3f,0x19a0123311d3f,0x19201212e1e3f,0x18e011e2d1e3f,0x18a011c2c1e3f,0x18d01212c1f3f,0x189011e2b1f3f,0x182011a2b1f3e,0x17d01172a1f3e,0x1790114291f3e,0x1710110291f3d,0x175011529203d,0x170011228203d,0x16c010e27203d,0x164010a27203c,0x15f010626203c,0x157010126203b,0x15a010626213b,0x155010225213b,0x14d00fd25213a,0x14400f7252139,0x13f00f3242139,0x13600ed242138,0x13900f1242238,0x13000eb242237,0x12600e4242236,0x12100e0232236,0x11700d9232235,0x10d00d2232234,0x10600ce232333,0xfc00c6232332,0xf100be232331,0xe600b6232330,0xed00bc242330,0xe200b324232f,0xd700aa24232e,0xda00ae24242e,0xce00a524242d,0xc2009b24242c,0xb5009024242b,0xbe009825242b,0xb1008d25242a,0xa40082252429,0x950076252428,0xa20083262528,0x940076262527,0x810065262426,0x850069262526,0x800066272525,0x6f0056272524,0x5b0044272523,0x550040282522,0x330022292520,0x29261f,0x2a261e,0x2a261d,0x2b261c,0x2c261a,0x2d2618,0x2e2717,0x2f2715,0x302714]
  | 30 => #[0x312712,0x322710,0x34280d,0xa500a2472a09,0x1340123512c19,0x1570140542c1d,0x166014b552c1f,0x16f0153562c20,0x1700154562d20,0x17f0160572d22,0x1970171592d25,0x1a6017b5a2d27,0x1b501855b2d29,0x1bf018d5c2e2a,0x1c501905c2e2b,0x1cd01965d2e2c,0x1d301995d2e2d,0x1e201a15e2e2f,0x1e801a45e2e30,0x1f201ac5f2f31,0x1f801af5f2f32,0x1fe01b25f2f33,0x20701b6602f34,0x20d01b9602f35,0x21301bb602f36,0x21a01bd602f37,0x21b01c1603037,0x22101c3603038,0x22801c6603039,0x22e01c860303a,0x23401ca60303b,0x23201c95f303b,0x23a01cf5f313c,0x23801cb5f303c,0x24001d15f313d,0x23e01cf5e313d,0x23b01ce5d313d,0x24201d05d313e,0x24001cf5c313e,0x23c01cd57323f,0x23c01d056333f,0x23a01cc56323f,0x23901ce55333f,0x22e01c853333e,0x22b01c652333e,0x22201c251333d,0x21f01c050333d,0x22101c350343d,0x21701be4f343c,0x21601bb4f333c,0x21501bc4e343c,0x21201ba4d343c,0x20b01b64d343b,0x20901b44c343b,0x20201b14c343a,0x1ff01af4b343a,0x1fc01ac4a343a,0x1f501a94a3439,0x1eb01a2493438,0x1e801a0483438,0x1ea01a3483538,0x1e0019c473537,0x1de0199473437,0x1d90198473536]
  | 31 => #[0x1d60195463536,0x1ce0191463535,0x1cb018e453535,0x1c40189453534,0x1c10187443534,0x1ba0182443533,0x1b7017f433533,0x1af017a433532,0x1a50172423531,0x19d016d423530,0x19a016a413530,0x192016541352f,0x18c016141362e,0x189015e40362e,0x181015840362d,0x17d01553f362d,0x175014f3f362c,0x16e01493f362b,0x16a01453e362b,0x162013f3e362a,0x15a01393e3629,0x14e012f3d3628,0x14601283d3627,0x13e01223d3626,0x13101173c3625,0x12901103c3624,0x12101093c3623,0x11300fd3b3622,0x11400ff3b3722,0x10c00f73b3721,0x10300f03b3720,0xfb00e93b371f,0xf200e13b371e,0xe900da3b371d,0xda00cb3a371c,0xd100c33a371b,0xc700bb3a371a,0xbe00b23a3719,0xb400a93a3718,0xaa00a03a3717,0xa000973a3716,0x95008d3a3715,0x8a00823a3714,0x7f00783a3713,0x73006d3a3812,0x5a00553b380f,0x4b00473b380e,0x3900353b380d,0x20001d3b380c,0x3b380b,0x3c3808,0x3d3804,0x3e3801,0x403b00,0x950093443c0a,0xab00a8453c0c,0xbf00bb463c0e,0xd300cd473c10,0xe600df483c12,0xf200eb493c13,0xf900f0493c14,0x10400fb4a3c15,0x116010b4b3c17,0x12101164c3c18]
  | 32 => #[0x128011b4c3c19,0x12c011f4d3c19,0x13301254d3c1a,0x13d012e4e3c1b,0x14401354e3d1c,0x14f013e4f3d1d,0x14e013d4f3c1d,0x1590147503d1e,0x160014c503d1f,0x1690154513c20,0x16a0155513d20,0x174015e523d21,0x17e0166533d22,0x188016f543d23,0x18e0174543d24,0x1910177553d24,0x198017c553d25,0x1a20184563d26,0x1ab018c573d27,0x1b50193583d28,0x1bb0198583d29,0x1be019b593d29,0x1c5019f593d2a,0x1ce01a75a3d2b,0x1d801ae5b3d2c,0x1e101b55c3d2d,0x1ea01bc5d3d2e,0x1f301c25e3d2f,0x1fa01c75e3d30,0x1fc01c95f3d30,0x20601cf603d31,0x20c01d3603d32,0x20f01d5613d32,0x21501d9613d33,0x21801db623d33,0x21e01df623d34,0x22101e1633d34,0x22701e5633d35,0x22a01e7643d35,0x23001ea643d36,0x23301ec653d36,0x23901f0653d37,0x23c01f2663d37,0x24201f5663d38,0x24501f7673d38,0x24b01fa673d39,0x24d01fc683d39,0x25401ff683d3a,0x2560200693d3a,0x25e0206693e3b,0x25f02056a3d3b,0x267020b6a3e3c,0x26802096b3d3c,0x269020c6b3e3c,0x270020f6b3e3d,0x26e020c6b3d3d,0x27202106c3e3d,0x27802136c3e3e,0x27a02146d3e3e,0x28102176d3e3f,0x28302186e3e3f,0x2550201683e3a,0x24c01fc673e39,0x24a01fb663e39]
  | 33 => #[0x24301f7663e38,0x24101f6653e38,0x23a01f2653e37,0x23801f0643e37,0x23201ed643e36,0x22801e7633e35,0x22601e5623e35,0x21f01e1623e34,0x21d01df613e34,0x21601db613e33,0x20d01d5603e32,0x20b01d35f3e32,0x20401cf5f3e31,0x20101cc5e3e31,0x1fb01c85e3e30,0x1f801c65d3e30,0x1f201c25d3e2f,0x1ef01bf5c3e2f,0x1e801bb5c3e2e,0x1df01b45b3e2d,0x1d601ad5a3e2c,0x1cc01a6593e2b,0x1c601a1593e2a,0x1c3019e583e2a,0x1bc0199583e29,0x1b90197573e29,0x1b30192573e28,0x1af018f563e28,0x1a9018a563e27,0x1a50186553d27,0x19f0182553e26,0x1950179543d25,0x18b0172533e24,0x185016d533e23,0x1810168523d23,0x17a0163523d22,0x17b0164523e22,0x171015b513e21,0x1660152503d20,0x15c01494f3d1f,0x15501434f3d1e,0x15101404e3d1e,0x14b013a4e3d1d,0x13a012b4d3d1b,0x12f01214c3d1a,0x12401174b3d19,0x11d01124b3d18,0x11201074a3d17,0x10b01024a3d16,0x10000f7493d15,0xf400ec483d14,0xed00e6483d13,0xe100da473d12,0xda00d4473d11,0xcd00c8463d10,0xc600c1463d0f,0xc000bb453d0f,0xb900b4453d0e,0xb200ae453d0d,0xa300a0443d0c,0x9c009a443d0b,0x8d008a433d0a,0x860084433d09,0x7f007d433d08]
  | 34 => #[0x6c006b423d07,0x650064423d06,0x50004f413d05,0x480047413d04,0x410040413d03,0x280027403d03,0x1c001c403d02,0x100010403d01,0x403d00,0x3f3d00,0x3f3d01,0x3f3d02,0x3e3d03,0x3e3d04,0x3e3d05,0x3d3d07,0x2200203d3d09,0x3800353d3d0a,0x9800913c3c13,0xb500ac3c3c16,0xbf00b53c3c17,0xc800bd3c3c18,0xd100c63c3c19,0xda00ce3c3c1a,0xe100d43d3c1a,0xe900dc3d3c1b,0xf200e43d3c1c,0xfa00eb3d3c1d,0x10300f23d3c1e,0x10b00fa3d3c1f,0x11100ff3e3c1f,0x11901063e3c20,0x121010d3e3c21,0x12901143e3c22,0x13601203f3c23,0x13e01263f3c24,0x146012d3f3c25,0x1520138403c26,0x1c40192473b32,0x1ce0199483b33,0x1d801a1493b34,0x1e001a6493b35,0x25701ee5e383f,0x24b01e962373c,0x24401e662373b,0x24601e863373b,0x21c01d2623635,0x21601cf623634,0x20d01c9613633,0x20701c6613632,0x1e101ae5f352d,0x1d201a45e352b,0x1c9019d5d352a,0x1c3019a5d3529,0x1c001975c3529,0x1ba01935c3528,0x1b4018f5c3527,0x1b1018c5b3527,0x1ab01885b3526,0x1920174593423,0x17f0165573421,0x1790161573420,0x170015956341f,0x16a015456341e]
  | 35 => #[0x166015155341e,0x160014c55341d,0x15c014954341d,0x157014454341c,0x151014054341b,0x14d013c53341b,0x147013753341a,0x137012a523418,0x1330126513418,0x1230117503316,0x118010e4f3315,0x10e01044e3314,0x10801004e3313,0xfe00f64d3312,0xf300ec4c3311,0xe800e14b3310,0xe200dc4b330f,0xdc00d64a330f,0xd600d14a330e,0xcb00c649330d,0xc500c149330c,0xb900b548330b,0x9e009c463209,0x990097463208,0x90008e453208,0x8a0089453207,0x7b007a443206,0x6a0069433205,0x650064433204,0x570057423204,0x520051423203,0x3a003a413202,0x380038413201,0x403200,0x3f3100,0x3e3101,0x3d3101,0x3d3102,0x3d3103,0x3c3103,0x3b3104,0x3b3105,0x3a3106,0x393107,0x393108,0x383109,0x38310a,0x37310a,0x37300b,0x36310c,0x35300d,0x34300e,0x34300f,0x333010,0x333011,0x323012,0x323013,0x313014,0x303015,0x302f15,0x303016,0x2f3017,0x2f2f17,0x2f2f18]
  | 36 => #[0x2e2f19,0x2d2f1a,0x26001a2d2f1b,0x2e00212c2f1c,0x4c003e2c2f1d,0x6200522c2f1e,0x5200422b2f1e,0x6700562b2f1f,0x6400532b2e1f,0x7900672b2f20,0x7e006a2a2f21,0x7b00682a2e21,0x8b00762a2e22,0x90007a292e23,0x9e0087292e24,0xac0093292e25,0xb00096282e26,0xbd00a2282e27,0xc900ac282e28,0xc700aa282d28,0xd500b7282e29,0xce00b0272e29,0xd800b7272d2a,0xe300c1272d2b,0xee00ca272d2c,0xf900d3272d2d,0x10300dc272d2e,0x10e00e4272d2f,0x10800df262d2f,0x11200e7262d30,0x11600e9272c30,0x12000f1272c31,0x11a00ec262c31,0x12a00f9272c32,0x1330100272c33,0x13d0107272c34,0x146010e272c35,0x14f0115272c36,0x1520116282b36,0x15b011d282b37,0x1640123282b38,0x171012d292b39,0x17a0133292b3a,0x17c01332a2a3a,0x17e01362a2b3a,0x187013c2a2b3b,0x18401382a2a3b,0x188013c2b2a3b,0x19101412b2a3c,0x19501442c2a3c,0x19d01492c2a3d,0x1a1014c2d2a3d,0x1a2014c2e293d,0x1aa01502e293e,0x1ae01532f293e,0x1b1015630293e,0x1b9015b30293f,0x1bd015d31293f,0x1ba015931283f,0x1c0016032293f,0x1c1015f33283f,0x1c5016134283f,0x1c8016435283f,0x1cc016636283f]
  | 37 => #[0x1cf016937283f,0x1cd016537273f,0x1d0016738273f,0x1d3016939273f,0x1cc016639273e,0x1cf01683a273e,0x1d3016b3b273e,0x1d301693c263e,0x1cc01663c263d,0x1d001683d263d,0x1d3016a3e263d,0x1cc01673e263c,0x1cf016a3f263c,0x1d3016c40263c,0x1d0016740253c,0x1cc016940263b,0x1cc016741253b,0x1c8016642253a,0x1cb016843253a,0x1c50165432539,0x1c80167442539,0x1bf0160442438,0x1c10164442538,0x1bb015f452437,0x1b4015c452436,0x1b7015e462436,0x1b1015c462435,0x1ad015b472434,0x1a70158472433,0x1aa015a482433,0x1a80156482333,0x1a10153482332,0x19e0153492331,0x1980150492330,0x191014d49232f,0x195014f4a232f,0x18e014c4a232e,0x18601454a222d,0x18001424a222c,0x17d01424b222b,0x177013f4b222a,0x171013b4b2229,0x16b01384b2228,0x16301314b2127,0x15d012e4b2126,0x157012a4b2125,0x15101274b2124,0x14b01234b2123,0x14501204b2122,0x13f011c4b2121,0x13e01194b2021,0x13801164b2020,0x13201124b201f,0x12c010e4b201e,0x127010a4b201d,0x12101064b201c,0x11b01024b201b,0x11100fa4a201a,0x10a00f44a1f19,0x10400f04a1f18,0xff00ec4a1f17,0xf400e3491f16,0xee00df491f15,0xe800da491f14]
  | 38 => #[0xdd00d0481f13,0xd800cc481f12,0xd700cb481e12,0xd100c7481e11,0xc500bc471e10,0xc000b8471e0f,0xbb00b3471e0e,0xb300ac461e0e,0xae00a7461e0d,0xa900a3461e0c,0x9b0096451e0b,0x960092451e0a,0x950091451d0a,0x870084441d09,0x82007f441d08,0x7d007a441d07,0x72006f431d07,0x6c006b431d06,0x670066431d05,0x550054421d04,0x500050421d03,0x3e003d411d03,0x390038411d02,0x380038411c01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c01,0x3d1c02,0x3d1c03,0x3c1c04,0x3b1b05,0x3b1b06,0x3a1b07,0x391b08,0x381b09,0x381b0a,0x371b0a,0x371b0b,0x361b0c,0x361b0d,0x361a0d,0x351a0e,0x341a0f,0x341a10,0x331a11,0x321a11,0x321a12,0x311912,0x311a13,0x301a14,0x301915,0x2f1915,0x2f1916,0x2e1917,0x2d1917,0x2d1918,0x2c1919,0x2c191a,0x2b181a,0x2b181b,0x2a181c,0x29181c,0x29181d]
  | 39 => #[0x28181e,0x28181f,0x27181f,0x271820,0x261820,0x261821,0x251721,0x251722,0x251723,0x241723,0x241724,0x231724,0x231725,0x221725,0x221726,0x211727,0x211728,0x201628,0x201629,0x1f162a,0x1f162b,0x1e162b,0x1500041e162c,0x1d152c,0x25000b1d162d,0x1900051c152e,0x44001e1c152f,0x28000c1b152f,0x4b00221b1530,0x3300121a1530,0x5200271a1531,0x3d0017191531,0x2a000c191431,0x4d0021191432,0x650032191433,0x540025181433,0x6a0035181434,0x5b0029171434,0x700038171435,0x76003c161436,0x6b0032161336,0x7e0040161337,0x710036151337,0x830042151338,0x770039141338,0x890045141339,0x7d003c131339,0x8e004813133a,0x84003f13123a,0x94004a13123b,0x89004212123b,0x99004c12123c,0x8e004312113c,0x8f004411123c,0x83003b11113c,0x93004511113d,0xa2004e11113e,0x97004511103e,0xaf005412103f,0xa6004d11103f,0xa3004a120f3f,0xac0050130f3f,0xb50056140f3f,0xaa004c140e3f]
  | 40 => #[0xb20052150e3f,0xbb0057160e3f,0xaf0050160e3e,0xa30046160d3e,0xac004c170d3e,0xb40051180d3e,0xa9004b180d3d,0xb10051190d3d,0xba00561a0d3d,0xa200461a0c3c,0xab004b1b0c3c,0xa9004b1c0c3b,0xa500461d0b3b,0x9a00401d0b3a,0xa300461e0b3a,0xa100451f0b39,0xaa004b200b39,0x9f0045200b38,0xa8004b210b38,0x9d0045210b37,0x9a0041220a37,0x990041230a36,0xa20047240a36,0x970041240a35,0xa10047250a35,0x890037250934,0x960042250a34,0xa00048260a34,0x890038260933,0x93003e270933,0x880038270932,0x880039280931,0x920040290931,0x87003a290930,0x9200412a0930,0x7a00302a082f,0x8600372b082f,0x7b00322b082e,0x8600392c082e,0x7c00332c082d,0x87003a2d082d,0x7c00352d082c,0x88003c2e082c,0x7d00372e082b,0x7f00392f082a,0x72002e2f072a,0x740030300729,0x69002b300728,0x760033310728,0x6c002d310727,0x6e0030320726,0x56001f320625,0x650028330625,0x5a0023330624,0x69002b340624,0x5e0026340623,0x63002a350622,0x580025350621,0x5d0029360620,0x52002336061f,0x56002237051f,0x4b001d37051e,0x3f001737051d,0x48001d38051c]
  | 41 => #[0x50002339051b,0x45001e39051a,0x36001239041a,0x42001a3a0419,0x3600143a0418,0x28000c3a0417,0x42001c3b0417,0x3800173b0416,0x2a000f3b0415,0x3a001b3c0414,0x2f00143c0413,0x20000c3c0412,0x3c0312,0x2900103d0311,0x1b00083d0310,0x3d030f,0x2900143e030e,0x1d000c3e030d,0x600003e020d,0x600013e030c,0x3e030b,0x1000063f0209,0x3f0208,0x3f0207,0x3f0206,0x3f0205,0x3f0104,0x3f0103,0x3f0102,0x3f0101,0x3f0100,0x3f0000,0x3f0001,0x3f0002,0x3f0003,0x3f0004,0x3f0005,0x3f0006,0x3f0007,0x3e0007,0x3e0008,0x3e0009,0x3e000a,0x3e000b,0x3e000c,0x3d000c,0x3d000d,0x3d000e,0x3d000f,0x3c000f,0x3c0010,0x3c0011,0x3c0012,0x3b0012,0x3b0013,0x3b0014,0x3a0016,0x320124,0x320125,0x310125,0x300126,0x300127,0x2f0127,0x2f0128]
  | 42 => #[0x2e0129,0x2d022a,0x2d022b,0x2c022b,0x2c022c,0x2b022c,0x2b022d,0x2a022d,0x2a022e,0x2a032e,0x29032f,0x29022f,0x28032f,0x280330,0x270331,0x260332,0x250333,0x250433,0x240433,0x240434,0x230434,0x230435,0x220435,0x220436,0x210436,0x210437,0x200437,0x200537,0x1f0538,0x1e0538,0x1e0539,0x1d0539,0x1d053a,0x1c063a,0x1b063b,0x1a063b,0x1a063c,0x19063c,0x18063c,0x18073c,0x17000118073d,0x17073d,0x16073e,0x3a000916083e,0x16000115083e,0x14083e,0x1f000214083f,0x13083f,0x39000913093f,0x12000012093f,0x48000f120a3f,0x11093f,0x2f0006110a3f,0x100a3e,0x30000100b3e,0x370009110b3e,0x100b3d,0x110b3d,0x39000b110c3d,0x110c3c,0x300008120c3c,0x120c3b,0x2f0008120d3b,0x480013130d3b]
  | 43 => #[0x230005130d3a,0x120001140d39,0x140d38,0x150d38,0x150e37,0x160e36,0x160e35,0x170e35,0x170f34,0x180f34,0x180e33,0x180f33,0x190f32,0x190f31,0x1a0f31,0x1a0f30,0x1b1030,0x1b102f,0x1c102e,0x1c102d,0x1d102d,0x1d102c,0x1e102c,0x1e102b,0x1f102a,0x1f112a,0x1f1129,0x201129,0x201128,0x211127,0x221126,0x231225,0x241124,0x241224,0x241223,0x251222,0x261221,0x271220,0x27121f,0x28131f,0x28131e,0x29131e,0x29131d,0x2a131c,0x2b131b,0x2b131a,0x2c131a,0x2c1319,0x2d1319,0x2d1318,0x2e1417,0x2f1416,0x301415,0x301414,0x311414,0x321413,0x321412,0x331411,0x341410,0x341510,0x34150f,0x35150e,0x36150d,0x36150c]
  | 44 => #[0x37150c,0x37150b,0x38150a,0x38160a,0x391609,0x391508,0x3a1608,0x3a1607,0x3b1606,0x3b1605,0x3c1605,0x3c1604,0x3d1603,0x3d1702,0x3e1701,0x3f1700,0x401700,0xd000d401701,0x380038411702,0x3d003c411703,0x540053421704,0x540053421804,0x590058421805,0x6b0069431806,0x70006e431807,0x80007d441808,0x850081441809,0x8a008644180a,0x93008f45180a,0x99009345180b,0x9e009745180c,0x9e009845190c,0xab00a446190d,0xb100a846190e,0xb600ac46190f,0xc200b7471910,0xc800bb471911,0xcd00bf471912,0xd400c6481a12,0xd900ca481a13,0xde00cd481914,0xdf00ce481a14,0xe400d2481a15,0xef00db491a16,0xf500df491a17,0xfa00e3491a18,0x10000e6491a19,0x10100e8491b19,0x10600ec491b1a,0x11100f44a1b1b,0x11700f84a1b1c,0x11c00fb4a1b1d,0x12200ff4a1b1e,0x12701024a1b1f,0x12d01054a1b20,0x134010b4a1c21,0x13a010f4a1c22,0x14001124a1c23,0x14601154a1c24,0x14c01184a1c25,0x152011b4a1c26,0x157011e4a1c27,0x15901214a1d27,0x15f01244a1d28]
  | 45 => #[0x16501274a1d29,0x1610124491d29,0x1670127491d2a,0x16d012a491d2b,0x173012c491d2c,0x179012f491d2d,0x176012c481d2d,0x1780131481e2d,0x17e0133481e2e,0x1840136481e2f,0x1810133471e2f,0x1870136471e30,0x18d0138471e31,0x194013b471e32,0x1900139461e32,0x1990140461f33,0x19c0140451f34,0x1a20143451f35,0x19f0140441f35,0x1a60143441f36,0x1a20141431f36,0x1a90143431f37,0x1a80146422037,0x1af0149422038,0x1ac0147412038,0x1b20149412039,0x1af0147402039,0x1b6014a40203a,0x1b201473f203a,0x1bc014f3f213b,0x1b8014d3e213b,0x1b5014a3d213b,0x1bc014d3d213c,0x1b8014b3c213c,0x1bc014b3b213d,0x1b801493a213d,0x1bb014e3a223d,0x1c201513a223e,0x1bf014f39223e,0x1bb014c38223e,0x1b8014a37223e,0x1bf014d37223f,0x1bc014a36223f,0x1be015036233f,0x1bb014d35233f,0x1b7014b34233f,0x1b4014833233f,0x1b0014632233f,0x1b0014831243f,0x1ac014530243f,0x1a801422f243f,0x1a5013f2e243f,0x19901382d243e,0x19c013d2d253e,0x19501362c243e,0x198013a2c253e,0x18c01322b253d,0x188012f2a253d,0x18b01332a263d,0x17e012b29263c,0x17b012729253c,0x172012228263b,0x165011927263a,0x15c0113272639]
  | 46 => #[0x15a0113262739,0x151010d262738,0x1480107262737,0x13900fc252736,0x13000f5252735,0x13300f9252835,0x12900f1252834,0x11f00ea252833,0x11500e3252832,0x10b00db252831,0x10100d3252830,0x10300d6252930,0xf900cd25292f,0xeb00c225282e,0xee00c525292e,0xe300bc25292d,0xd700b225292c,0xde00b926292c,0xd300af26292b,0xc700a526292a,0xba009b262929,0xb00092262a28,0xb9009a272a28,0xac008f272a27,0x9e0083272a26,0x990080282a25,0x8a0072282a24,0x7a0064282a23,0x86006f292a23,0x750060292a22,0x660052292b21,0x61004e2a2b20,0x5d004b2a2a20,0x4a00392a2b1f,0x4400342b2b1e,0x1e00122b2b1d,0x1100072c2b1c,0x2c2b1b,0x2d2b1a,0x2d2b19,0x2e2b18,0x2e2c18,0x2f2c17,0x2f2c16,0x302c15,0x312c14,0x312c13,0x322c12,0x322c11,0x332c10,0x332c0f,0x342c0f,0x342c0e,0x352d0d,0x362d0c,0x362d0b,0x372d0b,0x372d0a,0x382d09,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05]
  | 47 => #[0x3b2e05,0x3c2e04,0x3c2d03,0x3c2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3f2e00,0x402e00,0xf000f402e01,0x380038412e01,0x3a0039412e02,0x510051422e03,0x650064432e04,0x6a0069432f05,0x760075442f05,0x7b0079442e06,0x850084452f06,0x8a0088452f07,0x980096462f08,0x9e009b462f09,0xab00a8472f0a,0xb800b4482f0b,0xbd00b9482f0c,0xc900c5492f0d,0xd500d04a2f0e,0xdb00d54a2f0f,0xe100db4b300f,0xec00e54c3010,0xf100ea4c2f11,0xf200ea4c3011,0xfc00f44d3012,0x10200f94d3013,0x10700fe4e3013,0x10d01024e3014,0x117010c4f3015,0x1210115503016,0x12b011e513017,0x1310122513018,0x13b012b523019,0x141013052311a,0x145013453311a,0x14a013853301b,0x14f013d54311b,0x155014154311c,0x15e014955311d,0x164014e55311e,0x16d015556311f,0x177015d573120,0x17d0161573121,0x1860169583122,0x18c016d583123,0x18f0170593123,0x1950174593124,0x19f017c5a3225,0x1a501805a3226,0x1ae01875b3227,0x1b4018b5b3228,0x1b7018e5c3228,0x1bd01925c3229,0x1c601985d322a,0x1cc019b5d322b,0x1d501a25e322c,0x1db01a55e322d]
  | 48 => #[0x1dc01a75e332d,0x1e201ab5e332e,0x1e501ad5f332e,0x1eb01b05f332f,0x1f101b45f3330,0x1f401b6603330,0x1fa01b9603331,0x20001bc603332,0x20901c1613333,0x20f01c4613334,0x21601c7613335,0x21701ca613435,0x21d01cd613436,0x22401d0613437,0x22a01d3613438,0x23001d5613439,0x23701d861343a,0x23f01de61353b,0x23d01da61343b,0x24501e061353c,0x24301df60353c,0x24901e160353d,0x24d01e25f353e,0x24b01e15e353e,0x24d01e45e363e,0x25301e75e363f,0x25101e55d363f,0x24f01e45c363f,0x24d01e25b363f,0x24a01e15a363f,0x24801df59363f,0x24601de58363f,0x24701e158373f,0x24501df57373f,0x23e01dc57373e,0x23c01db56373e,0x23901d955373e,0x23701d754373e,0x23001d454373d,0x22e01d253373d,0x22b01d052373d,0x22401cd52373c,0x22201cb51373c,0x22101cc50383c,0x21501c34f373b,0x21701c64f383b,0x21401c44e383b,0x20d01c04e383a,0x20b01be4d383a,0x20101b84c3839,0x1f701b14b3838,0x1f401af4a3838,0x1ed01ab4a3837,0x1ea01a8493837,0x1e301a4493836,0x1d9019d483835,0x1d6019a473835,0x1ce0195473834,0x1cd0195463934,0x1c50190463933,0x1bb0188453932,0x1b00180443931,0x1a9017b443930,0x1a60178433930]
  | 49 => #[0x19e017243392f,0x193016a42392e,0x18c016442392d,0x188016141392d,0x181015b41392c,0x176015240392b,0x16e014c40392a,0x1660146403929,0x16201423f3929,0x15b013d3f3a28,0x15301373f3a27,0x14e01313e3927,0x147012c3e3a26,0x13f01263e3a25,0x137011f3e3a24,0x132011a3d3a24,0x12a01143d3a23,0x122010d3d3a22,0x11a01063d3a21,0x10c00f93c3a20,0x10400f23c3a1f,0xfb00eb3c3a1e,0xf200e33c3a1d,0xea00db3c3a1c,0xe100d43c3a1b,0xda00cd3b3a1b,0xd100c53b3a1a,0xc800bc3b3a19,0xbf00b43b3a18,0xb500ab3b3a17,0xab00a23b3a16,0xa2009a3b3b15,0x9800903b3b14,0x8c00853b3a13,0x8d00863b3b13,0x82007c3b3b12,0x7600703b3b11,0x6a00653b3b10,0x6b00673c3b0f,0x5e005a3c3b0e,0x51004d3c3b0d,0x41003e3c3b0c,0x2d002b3c3b0b,0x600043c3b0a,0x3c3b09,0x3d3b08,0x3d3b07,0x3d3b06,0x3d3b05,0x3e3b04,0x3e3b03,0x3e3b02,0x3f3b01,0x3f3b00,0x960093443d0a,0xab00a8453d0c,0xc000bb463d0e,0xd300ce473d10,0xe600e0483d12,0xf300eb493d13,0xf900f1493d14,0x10500fc4a3d15,0x117010c4b3d17,0x12201164c3d18]
  | 50 => #[0x128011c4c3d19,0x12d01204d3d19,0x13301264d3d1a,0x13e012f4e3d1b,0x1f401c45e3e2f,0x20701d1603e31,0x21901dd623e33,0x22201e3633e34,0x22b01e9643e35,0x23401ef653e36,0x23d01f4663e37,0x24601f9673e38,0x24f01fe683e39,0x2570203693e3a,0x26002086a3e3b,0x21c01dd613d34,0x20001cb5e3d31,0x1f701c45d3d30,0x1f101c05d3d2f,0x1ee01be5c3d2f,0x1e701b95c3d2e,0x1de01b25b3d2d,0x1d501ab5a3d2c,0x1cb01a4593d2b,0x1c2019d583d2a,0x1b80195573d29,0x1b20190573d28,0x1af018e563d28,0x1a80189563d27,0x19e0181553d26,0x18b0171533d24,0x184016c533d23,0x170015a513d21,0xa1009a3c3b14,0x13c01243f3a24,0x1500135403a26,0x158013b403a27,0x1630145413a28,0x16b014b413a29,0x1760155423a2a,0x17e015a423a2b,0x1890163433a2c,0x1900169433a2d,0x194016c443a2d,0x19b0172443a2e,0x19f0175453a2e,0x1a6017a453a2f,0x1ad0180453a30,0x1b80188463a31,0x1d6019d493934,0x1e001a44a3935,0x1e701a94a3936,0x1ea01ab4b3936,0x1ed01ad4c3936,0x1f401b24c3937,0x1fe01b84d3938,0x20801bf4e3939,0x20a01c14f3939,0x21101c54f393a,0x21401c750393a,0x21e01cd51393b,0x22001cf52393b,0x22701d352393c,0x22a01d553393c]
  | 51 => #[0x22801d253383c,0x22b01d454383c,0x23201d754383d,0x23401d955383d,0x23601db56383d,0x23d01de56383e,0x24001e057383e,0x24201e158383e,0x24401e359383e,0x24b01e659383f,0x24e01e85a383f,0x25001e95b383f,0x24e01e65b373f,0x25201eb5c383f,0x25101e75c373f,0x25301e95d373f,0x25501ea5e373f,0x25701ec5f373f,0x25a01ed60373f,0x25301eb60373e,0x25501ec61373e,0x25401e961363e,0x24d01e661363d,0x24f01e862363d,0x24901e562363c,0x24301e362363b,0x24501e463363b,0x23e01e263363a,0x23701dc633539,0x23801df633639,0x23001d9633538,0x22701d5623537,0x22a01d7633537,0x22101d2623536,0x21b01cf623535,0x21501cc623534,0x20c01c7613533,0x20401c1613432,0x20501c4613532,0x1fe01be613431,0x1f501b8603430,0x1ef01b560342f,0x1e601af5f342e,0x1e001ac5f342d,0x1d701a65e342c,0x1d101a25e342b,0x1c8019c5d342a,0x1c201985d3429,0x1c101965d3329,0x1be01935c3329,0x1b801905c3328,0x1b2018c5c3327,0x1af01895b3327,0x1a901855b3326,0x1a0017e5a3325,0x19a017a5a3324,0x1970177593324,0x1910173593323,0x187016b583322,0x1820167583321,0x17e0164573321,0x178015f573320,0x16f015856331f,0x169015356331e]
  | 52 => #[0x165014f55321e,0x15f014a55321d,0x15b014754321d,0x155014254321c,0x150013e54321b,0x14c013a53321b,0x146013553321a,0x13c012d523219,0x1360128523218,0x1320124513218,0x128011b503217,0x1220116503216,0x118010d4f3215,0x10e01044e3214,0x10d01034e3114,0x10700fe4e3113,0xfd00f54d3112,0xf200eb4c3111,0xe700e04b3110,0xe100db4b310f,0xdb00d64a310f,0xd600d14a310e,0xca00c549310d,0xc400c149310c,0xbe00ba48310c,0xb800b548310b,0xab00a947310a,0x9e009b463009,0x990097463108,0x90008e453108,0x8a0089453007,0x7b007a443006,0x6a0069433005,0x650064433004,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0x403000,0x3f3000,0x3f2f00,0x3e3001,0x3d3001,0x3d2f02,0x3d2f03,0x3c2f03,0x3b2f04,0x3b2f05,0x3a2f06,0x392f07,0x392f08,0x382f09,0x382f0a,0x372f0a,0x372e0b,0x362f0c,0x352e0d,0x342e0e,0x342e0f,0x332e10,0x332e11,0x322e12,0x322e13,0x312e14]
  | 53 => #[0x302e15,0x302d15,0x302e16,0x2f2e17,0x2f2d17,0x2f2d18,0x2e2d19,0x2d2d1a,0x19000e2d2d1b,0x2300172c2d1c,0x4600372c2d1d,0x5d004d2c2d1e,0x4b003c2b2d1e,0x6200512b2d1f,0x5f004e2b2c1f,0x72005f2b2c20,0x7600622a2c21,0x8700712a2c22,0x8b0075292c23,0x9a0082292c24,0xa8008e292c25,0xac0091282c26,0xb9009d282c27,0xc500a7282c28,0xc300a5282b28,0xcf00af282b29,0xc700a8272b29,0xd300b2272b2a,0xdf00bc272b2b,0xea00c5272b2c,0xf500ce272b2d,0xff00d6272b2e,0xfd00d3272a2e,0x10900df272b2f,0x10400d9262b2f,0x10c00de262a30,0x11100e4272a30,0x11b00eb272a31,0x11600e6262a31,0x12500f3272a32,0x12f00fa272a33,0x1380101272a34,0x1410108272a35,0x13f0105272935,0x148010c272936,0x14d0110282936,0x1560116282937,0x15f011c282938,0x16c0126292939,0x16a0122292839,0x175012c29293a,0x172012829283a,0x177012c2a283a,0x17f01312a283b,0x18301342b283b,0x18c013a2b283c,0x190013d2c283c,0x19801422c283d,0x195013e2c273d,0x19901412d273d,0x19d01442e273d,0x1a501482e273e,0x1a9014b2f273e,0x1ac014e30273e]
  | 54 => #[0x1aa014a30263e,0x1b2014e30263f,0x1b5015131263f,0x1b9015332263f,0x1bc015633263f,0x1c0015934263f,0x1bd015434253f,0x1c3015b35263f,0x1c0015735253f,0x1c4015936253f,0x1c7015b37253f,0x1cb015e38253f,0x1cb015b39243f,0x1ce016039253f,0x1c7015d39253e,0x1c8015b3a243e,0x1cb015d3b243e,0x1ce015f3c243e,0x1c7015c3c243d,0x1cb015f3d243d,0x1ce01613e243d,0x1c7015e3e243c,0x1c8015c3f233c,0x1cb015e40233c,0x1c4015b40233b,0x1c7015d41233b,0x1c4015d42233a,0x1c4015a43223a,0x1be0157432239,0x1c10159442239,0x1ba0157442238,0x1b60156452237,0x1b00153452236,0x1b30156462236,0x1b10151462136,0x1aa014e462135,0x1a7014e472134,0x1a1014b472133,0x1a4014e482133,0x19d014b482132,0x19a014b492131,0x1980146492031,0x1920144492030,0x18c014149202f,0x18f01434a202f,0x18901414a202e,0x183013e4a202d,0x17d013b4a202c,0x17801374b1f2b,0x17201344b1f2a,0x16c01314b1f29,0x166012e4b1f28,0x160012b4b1f27,0x15a01284b1f26,0x15401254b1f25,0x15301224b1e25,0x14d011f4b1e24,0x147011b4b1e23,0x14101184b1e22,0x13b01154b1e21,0x13601114b1e20,0x130010d4b1e1f,0x12901084b1d1e,0x12301044b1d1d]
  | 55 => #[0x11e01004b1d1c,0x11800fd4b1d1b,0x10e00f54a1d1a,0x10800f14a1d19,0x10200ed4a1d18,0xfd00e94a1d17,0xfc00e84a1c17,0xf100df491c16,0xec00db491c15,0xe600d7491c14,0xdb00cd481c13,0xd500c9481c12,0xd000c5481c11,0xc400ba471c10,0xbf00b6471c0f,0xbe00b5471b0f,0xb900b1471b0e,0xb200aa461b0e,0xac00a5461b0d,0xa700a1461b0c,0x9a0095451b0b,0x950090451b0a,0x860083441b09,0x81007e441b08,0x7c007a441b07,0x71006e431a07,0x6c006a431a06,0x670066431a05,0x540053421a04,0x50004f421a03,0x3d003d411a03,0x380038411a02,0x380038411901,0xd000d401a01,0x401a00,0x3f1900,0x3e1901,0x3d1902,0x3d1903,0x3c1904,0x3b1805,0x3b1806,0x3a1807,0x391808,0x381809,0x38180a,0x37180a,0x37180b,0x36180c,0x36180d,0x36170d,0x35170e,0x34170f,0x341710,0x331711,0x321711,0x321712,0x311712,0x311713,0x301714,0x301715,0x2f1615,0x2f1616,0x2e1617]
  | 56 => #[0x2d1617,0x2d1618,0x2c1619,0x2c161a,0x2b151a,0x2b161b,0x2a161c,0x2a151c,0x29151c,0x29151d,0x28151e,0x28151f,0x27151f,0x271520,0x261520,0x261521,0x251421,0x251422,0x251423,0x241423,0x241424,0x231424,0x231425,0x221425,0x221426,0x211427,0x211428,0x201328,0x201329,0x1f132a,0x1f132b,0x1e132b,0x1e132c,0x1d132c,0x1d132d,0x1c132e,0x1c122e,0x1c122f,0x1b122f,0x1b1230,0x1a1230,0x1900041a1231,0x191231,0x191131,0x28000a191232,0x4b001d191233,0xf0001181133,0x410016181134,0x220007171134,0x48001a171135,0x50001d161136,0x3c0011161036,0x580021161037,0x440015151037,0x5e0024151038,0x4c0019141038,0x640027141039,0x53001d131039,0x6a002a13103a,0x59001f130f3a,0x6f002b130f3b,0x600022120f3b,0x74002e120f3c,0x630022120e3c]
  | 57 => #[0x660025110f3c,0x530019110e3c,0x690025110e3d,0x7c002f110e3e,0x6b0023110d3e,0x880034120d3f,0x7d002d110d3f,0x780029120c3f,0x840030130c3f,0x8f0036140c3f,0x7e002a140b3f,0x890031150b3f,0x940037160b3f,0x860030160b3e,0x730024160a3e,0x80002a170a3e,0x8b0030180a3e,0x7d0029180a3d,0x75002319093d,0x880030190a3d,0x8100291a093d,0x7300231a093c,0x7f00291b093c,0x7d00291c093b,0x7500231d083b,0x66001c1d083a,0x7400231e083a,0x7200231f0839,0x7e0029200839,0x710023200838,0x7d0029210838,0x700023210837,0x68001d220737,0x68001e230736,0x750024240736,0x68001e240735,0x750025250735,0x500012250634,0x600019260634,0x510013260633,0x61001a270633,0x520014270632,0x540015280631,0x63001c290631,0x560017290630,0x65001e2a0630,0x3b000b2a052f,0x4f00122b052f,0x3f000d2b052e,0x5200142c052e,0x43000f2c052d,0x5600162d052d,0x4700112d052c,0x3c000b2e042c,0x2900052e042b,0x3200082f042a,0x39000b300429,0x250005300428,0x40000e310428,0x2f0008310427,0x38000c320426,0x320325,0x150001330325,0x330324]
  | 58 => #[0x270005340324,0x30000340323,0x220004350322,0x350321,0x350221,0x1e0004360320,0x36021f,0x37021f,0x37021e,0x37021d,0x38021c,0x39021b,0x39021a,0x39011a,0x3a0119,0x3a0118,0x3a0117,0x3b0117,0x3b0116,0x3b0115,0x3b0015,0x3c0114,0x3c0113,0x3d0011,0x3d0010,0x3e000e,0x3e000d,0x3f0009,0x3f0008,0x390117,0x390217,0x390218,0x390219,0x380219,0x38021a,0x37021b,0x37021c,0x36031d,0x36031e,0x36021e,0x35031f,0x350320,0x340321,0x340322,0x330322,0x330323,0x320423,0x320424,0x250005320425,0x310425,0x300426,0x300427,0x2f0427,0x2f0428,0x2e0429,0x1c00032d052a,0x36000a2d052b,0xc00002c052b,0x3000082c052c,0x2b052c,0x2a00062b052d,0x2a052d,0x4800122a062e,0x46001029062f]
  | 59 => #[0x2d000728062f,0x43000f280630,0x41000d270631,0x3f000c260632,0x3d000b250633,0x5a0019250733,0x480011240733,0x590018240734,0x480010230734,0x590017230735,0x470010220735,0x590017220736,0x61001c210836,0x62001c200837,0x64001c1f0838,0x5400151e0838,0x65001c1e0839,0x5500151d0839,0x6e00221c093a,0x7100221b093b,0x63001b1a093b,0x7a0029190a3c,0x56001518093c,0x6d0022180a3c,0x700023170a3d,0x7a0029150b3e,0x6d0022140b3e,0x710023130b3f,0x5b001b100d3e,0x6f0027100e3e,0x5a001c100e3d,0x790030110f3d,0x70002d12103b,0x7d003613103b,0x560021151137,0x2f000c161135,0x3c0014171234,0x520021181234,0x33000f181233,0x2a000c1b1330,0x1b132f,0x1c132d,0x1f142a,0x1f1429,0x201429,0x201428,0x241524,0x241523,0x251522,0x28161e,0x29161e,0x2b161a,0x2d1619,0x2e1717,0x2f1716,0x311714,0x321713,0x341810,0x34180f,0x35180e,0x37180c,0x391809,0x3a1908,0x3a1907]
  | 60 => #[0x3b1906,0x3b1905,0x3c1905,0x3e1a01,0x3f1a00,0x540054421b04,0x5a0058421b05,0x6c006a431b06,0x71006f431b07,0x8c0087441b0a,0x9f0099451b0c,0xa0009a451c0c,0xad00a6461c0d,0xb200ab461c0e,0xb800af461c0f,0xca00be471c11,0xcf00c3471c12,0xe000d1481c14,0xe100d2481d14,0xe700d7481d15,0xf200e0491d16,0xf800e4491d17,0xfd00e8491d18,0x10300ec491d19,0x10900f0491d1a,0x11300f94a1d1b,0x11a00fe4a1e1c,0x12001024a1e1d,0x12601064a1e1e,0x12b010a4a1e1f,0x131010d4a1e20,0x13701114a1e21,0x13d01144a1e22,0x14301184a1e23,0x144011b4a1f23,0x14a011e4a1f24,0x15001214a1f25,0x15601254a1f26,0x15c01284a1f27,0x162012b4a1f28,0x169012e4a1f29,0x165012b491f29,0x167012f492029,0x16d013249202a,0x173013549202b,0x179013849202c,0x17f013b49202d,0x17c013948202d,0x182013c48202e,0x188013e48202f,0x187014047212f,0x18d0143472130,0x1940146472131,0x19a0149472132,0x1970146462132,0x19d0149462133,0x1a1014a452134,0x1a3014e452234,0x1a90151452235,0x1a6014e442235,0x1ad0151442236,0x1aa014f432236,0x1b00152432237,0x1ad0150422237]
  | 61 => #[0x1b40152422238,0x1b10150412238,0x1b30155412338,0x1ba0158412339,0x1b70156402339,0x1be015840233a,0x1ba01563f233a,0x1c101593f233b,0x1be01573e233b,0x1ba01543d233b,0x1c4015c3d243c,0x1c001593c243c,0x1c4015a3b243d,0x1c001583a243d,0x1c4015839243e,0x1c3015b38253e,0x1bd015437243e,0x1c0015837253e,0x1b9015233253f,0x1ae014b2f263f,0x1b101502f273f,0x1ad014d2e273f,0x1a101452d273e,0x19d01422c273e,0x191013b2b273d,0x194013f2b283d,0x190013b2a283d,0x184013329283c,0x177012a28283b,0x179012e28293b,0x16a012127283a,0x16c012427293a,0x164011e272939,0x15f011a262939,0x1560114262938,0x14d010e262937,0x13f0103252936,0x1410106252a36,0x13800ff252a35,0x12e00f8252a34,0x12400f1252a33,0x11a00e9252a32,0x11200e4252b31,0x10600d9252a30,0x10800dc252b30,0xfd00d3252b2f,0xf300cb252b2e,0xe800c1252b2d,0xdc00b8252b2c,0xe300be262b2c,0xd800b5262b2b,0xce00ae262c2a,0xc200a3262c29,0xb50098262c28,0xbd00a0272c28,0xb00095272c27,0xa30089272c26,0x9e0085282c25,0x900078282c24,0x80006a282c23,0x7b0066292c22,0x7d0069292d22,0x6b0058292d21,0x6600542a2d20]
  | 62 => #[0x5100402a2d1f,0x2b001e2b2d1d,0x2c2d1b,0x2d2e1a,0x2d2e19,0x2e2d18,0x2e2e18,0x2f2e16,0x312e13,0x322e11,0x332f0f,0x342f0f,0x352f0d,0x362f0b,0x372f0b,0x382f08,0x3a2f07,0x3a2f05,0x3b3005,0x3c3004,0x3c3003,0x3d3002,0x3e3000,0xf000f403001,0x6a0069433105,0x760075443105,0x850084453106,0x8a0089453107,0x9e009c463109,0xec00e64c3110,0xf200eb4c3211,0xfd00f54d3212,0x10300fa4d3213,0x10800ff4e3213,0x12c011f513217,0x142013152321a,0x150013f54331b,0x156014354331c,0x160014b55331d,0x165015055331e,0x18d0170583323,0x1a601825a3326,0x1b0018a5b3427,0x1b6018e5b3428,0x1b901915c3428,0x1bf01955c3429,0x1ce019f5d342b,0x1dd01a95e342d,0x1e301ad5e342e,0x1ec01b35f342f,0x1f401b95f3530,0x1fd01be603531,0x20301c1603532,0x21201ca613534,0x21801cd613535,0x21f01d0613536,0x22501d3613537,0x22601d6613637,0x22d01d9613638,0x22b01d6613538,0x23301dc613639,0x23a01de61363a,0x24001e161363b,0x24701e461363c]
  | 63 => #[0x24401e260363c,0x24b01e560363d,0x24c01e860373d,0x25101e95f373e,0x24f01e85e373e,0x24c01e45a373f,0x24901e458383f,0x24701e357383f,0x23b01dc55383e,0x23901da54383e,0x22f01d553383d,0x22d01d352383d,0x22e01d652393d,0x22501d151393c,0x22201cf50393c,0x21801c94f393b,0x21601c74e393b,0x20f01c34e393a,0x20c01c14d393a,0x20201ba4c3939,0x1f801b44b3938,0x1f601b14a3938,0x1ee01ad4a3937,0x1eb01ab493937,0x1e401a6493936,0x1e601a8493a36,0x1da019f483935,0x1db01a1483a35,0x1d8019f473a35,0x1d1019a473a34,0x1ce0197463a34,0x1c70192463a33,0x1bc018a453a32,0x1b20182443a31,0x1aa017d443a30,0x1a7017a433a30,0x19f0174433a2f,0x195016c423a2e,0x18d0166423a2d,0x18a0163413a2d,0x182015d413a2c,0x1770154403a2b,0x16f014e403a2a,0x1670148403a29,0x16301443f3a29,0x15c013f3f3b28,0x15401383f3b27,0x14f01333e3a27,0x148012e3e3b26,0x14001273e3b25,0x13801203e3b24,0x133011c3d3b24,0x12b01153d3b23,0x123010e3d3b22,0x11b01073d3b21,0x10d00fa3c3b20,0x10400f33c3b1f,0xfc00ec3c3b1e,0xf300e43c3b1d,0xeb00dc3c3b1c,0xe200d53c3b1b,0xdb00ce3b3b1b,0xd200c63b3b1a,0xc900bd3b3b19]
  | 64 => #[0xbf00b53b3b18,0xb600ac3b3b17,0xac00a33b3b16,0xa3009b3b3c15,0x9800913b3c14,0x8e00873b3c13,0x82007c3b3c12,0x7700713b3c11,0x6a00653b3c10,0x2e002c3c3c0b,0xa00083c3c0a,0x3c3c09,0x3d3c06,0x3d3c05,0x3e3c02,0x3a003a413c02,0x5e005e423c05,0x780076433c07,0xa400a1453c0b,0xb900b5463c0d,0xcc00c8473c0f,0xd900d4483c10,0xe000d9483c11,0xec00e5493c12,0xfe00f64a3c14,0x11001064b3c16,0x11b01104c3c17,0x13701294e3c1a,0x14801394f3d1c,0x1530142503d1d,0x1520141503c1d,0x1580146503c1e,0x15d014b513d1e,0x1630150513d1f,0x16d0158523c20,0x16d0159523d20,0x1770161533d21,0x181016a543d22,0x195017a563d24,0x19b017f563d25,0x1a50187573d26,0x1ae018f583d27,0x1c1019e5a3d29,0x1c801a25a3d2a,0x1d101a95b3d2b,0x1da01b15c3d2c,0x1e401b75d3d2d,0x1ed01be5e3d2e,0x1f601c55f3d2f,0x1ff01cb603d30,0x20801d1613d31,0x21101d8623d32,0x22301e3643d34,0x22c01e9653d35,0x23501ee663d36,0x270020d6c3d3d,0x27f02156c3e3f,0x27602116b3e3e,0x26d020d6a3e3d,0x2650209693e3c,0x25c0204683e3b,0x2530200673e3a,0x24801f9653e39,0x23f01f4643e38]
  | 65 => #[0x23601ee633e37,0x22f01eb633e36,0x22d01e9623e36,0x22401e3613e35,0x21a01dd603e34,0x21401d9603e33,0x21101d75f3e33,0x20801d15e3e32,0x1ff01ca5d3e31,0x1f501c45c3e30,0x1ec01bd5b3e2f,0x1e601b85b3e2e,0x1e301b65a3e2e,0x1dc01b15a3e2d,0x1d301aa593e2c,0x1c901a3583e2b,0x1c0019b573e2a,0x1b60194563e29,0x1ac018c553e28,0x1a60187553e27,0x1a20183543d27,0x19c017f543e26,0x199017c533e26,0x1910176533d25,0x188016e523e24,0x1820169523e23,0x17d0165513d23,0x1770160513d22,0x1770161513e22,0x16d0158503e21,0x162014e4f3d20,0x15801454e3d1f,0x14701364d3d1d,0x14001314d3d1c,0x13501274c3d1b,0x12a011d4b3d1a,0x11f01134a3d19,0x118010d4a3d18,0x10d0102493d17,0x10600fd493d16,0xfa00f2483d15,0xe700e0473d13,0xd400ce463d11,0xb100ad443d0e,0xaa00a7443d0d,0x940091433d0b,0x7b0079423d09,0x740072423d08,0x580057413d06,0x1a00193e3d07,0xa1009a3d3c13,0xbd00b43d3c16,0xc600bc3d3c17,0xcf00c53d3c18,0xdf00d33e3c19,0xe700db3e3c1a,0xf000e23e3c1b,0xf800ea3e3c1c,0x10000f13e3c1d,0x10e00fe3f3c1e,0x11601053f3c1f,0x11e010c3f3c20,0x12b0117403c21,0x133011e403c22]
  | 66 => #[0x13b0124403c23,0x147012f413c24,0x14e0135413c25,0x156013c413c26,0x1ca0197493b32,0x1d4019f4a3b33,0x1de01a64b3b34,0x1e501ab4b3b35,0x24f01ec64373c,0x24901e964373b,0x21f01d4633635,0x21801d1633634,0x21001cb623633,0x20901c8623632,0x1cc01a05e352a,0x3c3104,0x3a3107,0x35300e,0x343010,0x333012,0x323014,0x313015,0x312f15,0x303017,0x14000b2f2f19,0x1e00132e2f1a,0x4200362e2f1b,0x47003a2d2f1c,0x5e004f2d2f1d,0x7500642c2f1f,0x7200612c2e1f,0x8900762b2f21,0x8700732b2e21,0x9600812b2e22,0x9a00842a2e23,0xa800902a2e24,0xb5009c2a2e25,0xb9009f292e26,0xc500a9292e27,0xd100b4292e28,0xcf00b1292d28,0xdc00bd292e29,0xe500c4292d2a,0xea00c7282d2b,0xf500d0282d2c,0xff00d9282d2d,0x10900e1282d2e,0x11400e9282d2f,0x11d00f1282d30,0x11b00ef282c30,0x12500f6282c31,0x12f00fe282c32,0x1380105282c33,0x13d0109292c33,0x1460110292c34,0x1500117292c35,0x159011d292c36,0x15b011e2a2b36,0x16401252a2b37,0x16d012b2a2b38,0x171012e2b2b38,0x17a01342b2b39,0x182013a2b2b3a,0x184013a2c2a3a]
  | 67 => #[0x186013d2c2b3a,0x18f01432c2b3b,0x18c013f2c2a3b,0x19001422d2a3b,0x19801472d2a3c,0x19c014b2e2a3c,0x1a801532f2a3d,0x1ac0156302a3d,0x1a9015230293d,0x1b5015931293e,0x1b9015c32293e,0x1bc015f33293e,0x1c4016333293f,0x1c7016534293f,0x1cb016835293f,0x1d2016b38283f,0x1d6016e39283f,0x1d7016c3a273f,0x1da016e3b273f,0x1dd01703c273f,0x1d6016d3c273e,0x1d9016f3d273e,0x1dc01723e273e,0x1da016d3e263e,0x1d6016d3f263d,0x1da016f40263d,0x1d5016e41263c,0x1d8017042263c,0x1d6016b42253c,0x1d4016f43263b,0x1d2016b43253b,0x1d5016c44253b,0x1ce016a44253a,0x1d1016c45253a,0x1ca0169452539,0x1cd016b462539,0x1c50164462438,0x1c70168462538,0x1ca016a472538,0x1c10163472437,0x1bd0163482436,0x1b70160482435,0x1ba0162492435,0x1b4015f492434,0x1b0015f4a2433,0x1ae015b4a2333,0x1a801584a2332,0x1a501584b2331,0x19e01554b2330,0x19801524b232f,0x19501514c232e,0x18d014b4c222d,0x18701484c222c,0x18101454c222b,0x17b01414c222a,0x17801414d2229,0x172013e4d2228,0x16b01384d2127,0x16501344d2126,0x15f01314d2125,0x159012e4d2124,0x153012a4d2123,0x14d01274d2122,0x143011f4c2121]
  | 68 => #[0x142011d4c2021,0x13c011a4c2020,0x13601164c201f,0x13101124c201e,0x12b010e4c201d,0x125010b4c201c,0x11500fe4b201a,0x10f00f94b1f19,0x10900f54b1f18,0xf900e84a1f16,0xf300e44a1f15,0xe300d6491f13,0xde00d2491f12,0xdd00d1491e12,0xcc00c2481e10,0xc700be481e0f,0xa3009e461e0b,0x90008d451d09,0x3e1c00,0x3b1c04,0x351a0d,0x331a0f,0x331a10,0x311a12,0x2b191a,0x2a181b,0x9d004c12113d,0xac005512113e,0xa1004b12103e,0xb7005a13103f,0xbd005b150f3f,0xc3005c170e3f,0xb70056170e3e,0xbd0057190d3e,0xc4005c1a0d3e,0xc1005b1b0d3d,0xb400511c0c3c,0xbc00561d0c3c,0xb100501d0c3b,0xb900561e0c3b,0xb600501f0b3b,0xac004b1f0b3a,0xb40050200b3a,0xb20050210b39,0xba0055220b39,0xb00051220b38,0xb90056230b38,0xaf0051230b37,0xa30046230a37,0xac004c240a37,0xab004c250a36,0xaa004d260a35,0x9d0043270934,0xa8004d270a34,0xb10052280a34,0x9c0043280933,0xa50049290933,0x9c0044290932,0x9c00452a0931,0xa5004b2b0931,0x9b00472b0930,0x90003d2c082f,0x9a00432d082f,0x91003f2d082e]
  | 69 => #[0x9a00442e082e,0x9100402e082d,0x9200422f082c,0x93004430082b,0x89004030082a,0x89003b31072a,0x800037310729,0x8b003d320729,0x820039320728,0x84003c330727,0x7b0038330726,0x86003e340726,0x720030340625,0x750033350624,0x6c002f350623,0x790036360623,0x700032360622,0x67002e360621,0x740036370621,0x6b0032370620,0x70003638061f,0x65002b38051f,0x5c002738051e,0x62002c39051d,0x59002839051c,0x6800313a051c,0x60002d3a051b,0x5700293a051a,0x4c001e3a041a,0x5500243b0419,0x4c00213b0418,0x5500273c0417,0x4d00243c0416,0x4400203c0415,0x4f00283d0414,0x4700243d0413,0x3e00203d0412,0x3400163d0312,0x4300203e0311,0x3c001d3e0310,0x3300193e030f,0x36001f3f030c,0x2e001b3f030b,0x1d000d3f020a,0x14000d400103,0xe000b400102,0x80007400101,0x400100,0x3e0006,0x3d000a,0x3d000b,0x3c000e,0x3b0010,0x3b0011,0x3a0013,0x3a0014,0x390015,0x390016,0x310124,0x300125,0x2f0125,0x2f0126,0x2e0127,0x2e0128]
  | 70 => #[0x2d0128,0x2d0129,0x2c0129,0x2c022a,0x2b022b,0x2a022b,0x2a022c,0x29022d,0x28022e,0x28032e,0x27032f,0x27022f,0x260330,0x260331,0x250331,0x240332,0x230333,0x230433,0x220434,0x210434,0x210435,0x200435,0x200436,0x1f0436,0x1f0437,0x1e0437,0x1e0537,0x1d0538,0x1c0539,0x1b0539,0x1b053a,0x1b063a,0x1a063a,0x19063b,0x17063c,0x17073c,0x16073d,0x15073d,0x15073e,0x13083e,0x12083f,0x100a3f,0x10093f,0x211128,0x221127,0x251223,0x261222,0x271221,0x28121f,0x2a131d,0x2b131c,0x2e1318,0x2f1417,0x331412,0x35150f,0x38150b,0x39160a,0x3a1508,0x5e005c421806,0x750072431808,0xa4009c45190d,0xbb00b0461910,0xc100b5461911,0xce00c0471a12]
  | 71 => #[0xd300c5471a13,0xd800c7471914,0xd900c9471a14,0xea00d6481a16,0xef00da481a17,0xf500de481a18,0xfb00e2481a19,0xfc00e4481b19,0x10100e8481b1a,0x10700eb481b1b,0x10c00f0491b1b,0x11200f4491b1c,0x11700f7491b1d,0x11d00fb491b1e,0x12300fe491b1f,0x1290101491b20,0x1300108491c21,0x136010b491c22,0x13c010e491c23,0x1420111491c24,0x13e010e481c24,0x1440111481c25,0x14a0114481c26,0x1500117481c27,0x151011b481d27,0x157011e481d28,0x15e0121481d29,0x1640124481d2a,0x1660124471d2b,0x16c0127471d2c,0x172012a471d2d,0x16f0127461d2d,0x171012b461e2d,0x177012e461e2e,0x17d0131461e2f,0x1800131451e30,0x1870134451e31,0x18a0134441e32,0x192013b441f33,0x18f0139431f33,0x195013c431f34,0x199013c421f35,0x19c013c411f36,0x1a3013f411f37,0x19f013d401f37,0x1a20142402037,0x1a90145402038,0x1a501423f2038,0x1ac01453f2039,0x1a801423e2039,0x1af01453e203a,0x1ab01433d203a,0x1a801403c203a,0x1b101483c213b,0x1ae01463b213b,0x1b501483b213c,0x1b101463a213c,0x1ae014439213c,0x1b5014739213d,0x1b1014438213d,0x1b4014938223d,0x1b1014737223d,0x1b4014736223e,0x1b1014535223e]
  | 72 => #[0x1ad014234223e,0x1b5014634223f,0x1b1014333223f,0x1ad014331233f,0x1a9014030233f,0x1a5013e2f233f,0x1a1013d2d243f,0x19d013a2c243f,0x19901372b243f,0x19101322b243e,0x19401372b253e,0x19001342a253e,0x18d012f2a243e,0x18c013129253e,0x184012c29253d,0x180012928253d,0x17f012927263d,0x176012427263c,0x173012027253c,0x172012126263c,0x169011b26263b,0x165011725263b,0x15c011225263a,0x153010c252639,0x151010b242739,0x1470105242738,0x13e00fe242737,0x13400f7242736,0x12f00f3232736,0x12600ec232735,0x12800ef232835,0x11e00e8232834,0x11400e0232833,0x10a00d8232832,0xff00d0232831,0xf400c7232830,0xfd00d0242930,0xf200c824292f,0xe500bb24282e,0xe700bf24292e,0xdc00b524292d,0xd000ab24292c,0xc400a124292b,0xcb00a825292b,0xbf009e25292a,0xb20093252929,0xa7008a252a28,0xa20086262a27,0x940079262a26,0x8f0076272a25,0x7f0067272a24,0x6d0057272a23,0x680053282a22,0x50003e292b20,0x4c003a292a20,0x310022292b1f,0x28001a2a2b1e,0x2a2b1d,0x2b2b1c,0x2c2b1a,0x2d2b18,0x2e2c17,0x2f2c15,0x302c14]
  | 73 => #[0x312c12,0x322c10,0x342d0d,0xa600a3472f09,0x1370127513019,0x14b013953311b,0x15a014654311d,0x16a015255311f,0x173015a563120,0x1820165573122,0x19c0179593225,0x1ab01845a3227,0x1ba018f5b3229,0x1c301955c322a,0x1c901995c322b,0x1d2019f5d322c,0x1d801a35d322d,0x1d901a55d332d,0x1e801ae5e332f,0x1ef01b25e3330,0x1f701b75f3331,0x1fe01ba5f3332,0x20401bd5f3333,0x20d01c2603334,0x21301c5603335,0x21401c8603435,0x21b01cb603436,0x22101ce603437,0x22701d1603438,0x22e01d4603439,0x23401d660343a,0x23c01dc60353b,0x23a01db5f353b,0x23801d75f343b,0x24001dd5f353c,0x24701e05f353d,0x24501de5e353d,0x24201dd5d353d,0x24901df5d353e,0x24701de5c353e,0x24801e15c363e,0x24301dc57363f,0x24101da56363f,0x24301de56373f,0x24001dc55373f,0x23401d553373e,0x23201d452373e,0x22901ce51373d,0x22601cd50373d,0x21c01c74f373c,0x21a01c54e373c,0x21c01c84e383c,0x21901c64d383c,0x21001bf4d373b,0x21201c24d383b,0x20f01c04c383b,0x20801bc4c383a,0x20501ba4b383a,0x20301b84a383a,0x1fb01b34a3839,0x1f101ad493838,0x1ef01aa483838,0x1e401a3473837,0x1dd019f473836]
  | 74 => #[0x1da019c463836,0x1d30198463835,0x1d00195453835,0x1c80190453834,0x1c5018d443834,0x1c70190443934,0x1bf018a443933,0x1bc0188433933,0x1b50182433932,0x1aa017a423931,0x1a20175423930,0x19f0172413930,0x198016c41392f,0x190016741392e,0x18d016340392e,0x185015e40392d,0x181015a3f392d,0x17901543f392c,0x171014e3f392b,0x16d014a3e392b,0x16501443e392a,0x15e013e3e3929,0x15201353d3a28,0x14a012e3d3a27,0x149012d3d3927,0x14201283d3a26,0x135011c3c3a25,0x12d01163c3a24,0x125010f3c3a23,0x11701023b3a22,0x10f00fb3b3a21,0x10600f43b3a20,0xfe00ec3b3a1f,0xf500e53b3a1e,0xec00dd3b3a1d,0xdd00ce3a3a1c,0xd300c63a3a1b,0xca00be3a3a1a,0xc000b53a3a19,0xb700ac3a3a18,0xad00a33a3a17,0xa200993a3a16,0x9800903a3b15,0x8d00863a3b14,0x81007a3a3a13,0x82007b3a3b13,0x7600703a3b12,0x5c00583b3b0f,0x4d00493b3b0e,0x3c00383b3b0d,0x2400213b3b0c,0x3b3b0b,0x3c3b08,0x3d3b04,0x3e3b01,0x780077433d07,0xa500a2453d0b,0xb900b5463d0d,0xcd00c8473d0f,0xd900d4483d10,0xe000da483d11,0xec00e5493d12,0xfe00f64a3d14,0x11001064b3d16]
  | 75 => #[0x11b01114c3d17,0x137012a4e3d1a,0x1f701c65f3e2f,0x1fe01cb5f3e30,0x20901d3613e31,0x21001d7613e32,0x22401e5643e34,0x22d01eb653e35,0x23601f1663e36,0x22501e3623d35,0x21901db603d34,0x20a01d15f3d32,0x1fe01c85d3d31,0x1f401c25c3d30,0x1eb01bb5b3d2f,0x1e501b75b3d2e,0x1e201b45a3d2e,0x1db01b05a3d2d,0x1d201a9593d2c,0x1c801a1583d2b,0x1bf019a573d2a,0x1b50192563d29,0x1ab018b553d28,0x19b017e543d26,0x198017b533d26,0x187016d523d24,0x16d0157503d21,0xaa00a23d3b14,0x145012c413a24,0x158013d423a26,0x1600143423a27,0x1670149423a28,0x16b014c433a28,0x1720152433a29,0x17a0158433a2a,0x17e015b443a2a,0x1850161443a2b,0x190016a453a2c,0x197016f453a2d,0x1a20178463a2e,0x1ac0180473a2f,0x1b40185473a30,0x1be018d483a31,0x1c10190493a31,0x1db01a24b3934,0x1e601a94c3935,0x1ef01b04d3936,0x1f201b24e3936,0x1f901b64e3937,0x1fc01b94f3937,0x20301bd4f3938,0x20601bf503938,0x20d01c3503939,0x20f01c5513939,0x21901cb52393a,0x22301d153393b,0x22501d354393b,0x22f01d855393c,0x22d01d555383c,0x23001d756383c,0x23901dc57383d,0x23b01de58383d,0x24701e55a383e,0x24901e65b383e]
  | 76 => #[0x25501ec5d383f,0x25c01ef61373f,0x25e01f062373f,0x25801ee62373e,0x25a01ef63373e,0x25801eb63363e,0x25201e963363d,0x24b01e763363c,0x24e01e864363c,0x24701e664363b,0x24101e364363a,0x23901de643539,0x23a01e1643639,0x23301db643538,0x22c01d8643537,0x22401d4633536,0x21d01d1633535,0x21701ce633534,0x20e01c9623533,0x20701c3623432,0x20801c6623532,0x1f801bb613430,0x1e901b260342e,0x1da01a85f342c,0x1cb019e5e342a,0x168015256321e,0x3c2f04,0x352e0e,0x342e10,0x332e12,0x322e14,0x312e15,0x312d15,0x302e17,0x2f2d19,0xa00032e2d1a,0x3c002f2e2d1b,0x4100332d2d1c,0x5900492d2d1d,0x70005e2c2d1f,0x6e005c2c2c1f,0x82006e2b2c21,0x91007c2b2c22,0x95007f2a2c23,0xa3008b2a2c24,0xb000972a2c25,0xb5009a292c26,0xc100a4292c27,0xcd00af292c28,0xcb00ac292b28,0xd600b6292b29,0xe100bf292b2a,0xe500c2282b2b,0xf000cb282b2c,0xfb00d4282b2d,0x10500dc282b2e,0x10300d9282a2e,0x10f00e4282b2f,0x11700e9282a30,0x12100f0282a31,0x12a00f8282a32,0x13400ff282a33,0x1390103292a33,0x142010a292a34]
  | 77 => #[0x14b0111292a35,0x149010e292935,0x1520114292936,0x15601182a2936,0x15f011e2a2937,0x16801242a2938,0x16c01282b2938,0x175012d2b2939,0x172012a2b2839,0x17d01332b293a,0x17b012f2b283a,0x17f01332c283a,0x18701382c283b,0x18b013b2d283b,0x19401402d283c,0x19701432e283c,0x1a3014b2f283d,0x1a101472f273d,0x1a4014a30273d,0x1b0015131273e,0x1b4015432273e,0x1b5015233263e,0x1c7015e36263f,0x1ca016037263f,0x1cd016238263f,0x1d101633a253f,0x1d501653b253f,0x1d201603b243f,0x1d801673c253f,0x1d101643c253e,0x1d201623d243e,0x1d501643e243e,0x1d101633f243d,0x1d5016540243d,0x1d1016541243c,0x1ce016041233c,0x1d1016242233c,0x1cd016143233b,0x1d0016344233b,0x1ca016044233a,0x1cd016245233a,0x1ca015d45223a,0x1c4015b452239,0x1c6015d462239,0x1c0015b462238,0x1c3015d472238,0x1bd015a472237,0x1b9015a482236,0x1b70155482136,0x1b00153482135,0x1b40155492135,0x1ad0152492134,0x1aa01524a2133,0x1a401504a2132,0x1a1014f4b2131,0x19f014b4b2031,0x19901484b2030,0x19201464b202f,0x19001464c202e,0x18a01434c202d,0x18401404c202c,0x17c013a4c1f2b,0x17601374c1f2a,0x17301374d1f29]
  | 78 => #[0x16e01344d1f28,0x16801314d1f27,0x162012e4d1f26,0x15c012b4d1f25,0x15b01284d1e25,0x15501254d1e24,0x14f01224d1e23,0x149011f4d1e22,0x14001184c1e21,0x13a01154c1e20,0x13401114c1e1f,0x12d010c4c1d1e,0x12801084c1d1d,0x12201054c1d1c,0x11200f94b1d1a,0x10d00f64b1d19,0x10700f24b1d18,0xf600e44a1c16,0xf100e04a1c15,0xe100d3491c13,0xdc00cf491c12,0xcb00c1481c10,0xc600bc481c0f,0xa2009d461b0b,0x90008c451b09,0x7c0079441a07,0x3e1900,0x3b1904,0x35170d,0x33170f,0x331710,0x2f1715,0x2a161b,0x77002d120e3d,0x880037120e3e,0x78002b120d3e,0x93003b130d3f,0x99003c150c3f,0x9e003c170b3f,0x910036170b3e,0x950036190a3e,0x9f003b1a0a3e,0x9200351a0a3d,0x9c003b1b0a3d,0x8c002f1b093d,0x8a002f1c093c,0x9400351d093c,0x88002f1d093b,0x9200351e093b,0x8b002e1f083b,0x7f00291f083a,0x8a002e20083a,0x89002f210839,0x930034220839,0x88002f220838,0x920034230838,0x870030230837,0x750023230737,0x810029240737,0x80002a250736,0x80002b260735,0x6d001f270634,0x790025280634,0x6e0020280633]
  | 79 => #[0x7a0026290633,0x6f0021290632,0x7000232a0631,0x7c00292b0631,0x7200242b0630,0x5f00192c052f,0x6d001f2d052f,0x62001b2d052e,0x6f00212e052e,0x64001d2e052d,0x67001f2f052c,0x5000122f042c,0x55001430042b,0x48001030042a,0x59001731042a,0x4e0013310429,0x5e0019320429,0x530016320428,0x580018330427,0x4d0014330426,0x5d001c340426,0x38000a340325,0x41000e350324,0x34000a350323,0x4a0012360323,0x3e000e360322,0x310009360321,0x240004370221,0x3c000e370320,0x27000538021f,0x11000138021e,0x2a000639021d,0x19000239021c,0x39000c3a021c,0x2f00093a021b,0x2000053a021a,0x3a011a,0x3b0119,0x3b0118,0x1200013c0117,0x3c0116,0x3c0115,0x3c0015,0x1b00033d0114,0x400003d0113,0x3d0012,0x3e0011,0x3e0010,0x3e000f,0x3f000c,0x3f000b,0x3f000a,0x400003,0x400002,0x400001,0x400000,0x380217,0x380218,0x370219,0x37021a,0x36021b,0x36021c,0x35031d,0x35031e]
  | 80 => #[0x34021e,0x34031f,0x330320,0x330321,0x320322,0x310323,0x310423,0x310424,0x300425,0x2f0425,0x2f0426,0x2e0427,0x2e0428,0x2d0428,0x2d0429,0x2c0429,0x2c052a,0x2b052b,0x2a052b,0x2a052c,0x29052d,0x28062e,0x27062f,0x260630,0x250004260631,0x250631,0x240632,0x230633,0x300008230733,0x300007220734,0x210734,0x2f0007210735,0x200735,0x2f0007200736,0x510015200836,0x3d000c1f0836,0x5200151f0837,0x3e000c1e0837,0x40000d1d0838,0x42000d1c0839,0x2700041b0839,0x44000e1b083a,0x60001b1b093a,0x5000131a093a,0x53001419093b,0x5f001a170a3c,0x42000d17093c,0x62001b160a3d,0x520014150a3d,0x66001d150a3e,0x5f001a130b3e,0x63001c120b3f,0x6a0021110c3f,0x700026100d3f,0x221427,0x251523,0x261522,0x271521,0x2a151d,0x2b161c,0x2e1618,0x2f1717,0x331712,0x35180f]
  | 81 => #[0x38180b,0x39180a,0x3a1808,0x5f005d421b06,0x770074431b08,0xa5009e451c0d,0xbd00b4461c10,0xc300b8461c11,0xd500c7471c13,0xda00cb471c14,0xdb00cd471d14,0xed00db481d16,0xf200df481d17,0xf800e3481d18,0xfe00e7481d19,0x10400eb481d1a,0x10900ef481d1b,0x10e00f4491d1b,0x11500fa491e1c,0x11b00fe491e1d,0x1210102491e1e,0x1270106491e1f,0x12d0109491e20,0x133010d491e21,0x1390111491e22,0x13f0114491e23,0x1400117491f23,0x146011b491f24,0x1420117481f24,0x148011b481f25,0x14f011e481f26,0x1550122481f27,0x15b0125481f28,0x1610128481f29,0x163012c482029,0x169012f48202a,0x16c012f47202b,0x172013347202c,0x178013647202d,0x175013346202d,0x17b013646202e,0x182013946202f,0x184013d46212f,0x187013e452130,0x18d0141452131,0x1900141442132,0x1970144442133,0x1930142432133,0x19a0145432134,0x19c0149432234,0x1a0014a422235,0x1a3014a412236,0x1aa014d412237,0x1a7014b402237,0x1ae014e402238,0x1aa014c3f2238,0x1ac01503f2338,0x1b301533f2339,0x1b001513e2339,0x1b701543e233a,0x1b301513d233a,0x1b0014f3c233a,0x1b701523c233b,0x1b3014f3b233b]
  | 82 => #[0x1bd01573b243c,0x1b901553a243c,0x1b6015239243c,0x1bd015539243d,0x1ba015338243d,0x1b6015037243d,0x1ba015136243e,0x1bd015636253e,0x1b9015335253e,0x1b6014f35243e,0x1b5015034253e,0x1b6014f32253f,0x1b2014c31253f,0x1aa01482e263f,0x1a701462d263f,0x1a301432c263f,0x1a601472c273f,0x1a201442b273f,0x19a013f2b273e,0x196013c2a273e,0x192013929273e,0x189013429273d,0x18c013829283d,0x188013528283d,0x184013127283d,0x17b012c27283c,0x177012826283c,0x16e012326283b,0x171012626293b,0x16d012325293b,0x161011925283a,0x164011d25293a,0x15b0117252939,0x1560113242939,0x14d010c242938,0x1430105242937,0x13a00fe242936,0x13c0102242a36,0x13700fd232a36,0x12d00f6232a35,0x12300ee232a34,0x11900e7232a33,0x10f00df232a32,0x10700d9232b31,0xf900ce232a30,0xfc00d1232b30,0x10200d6242b30,0xf700ce242b2f,0xec00c4242b2e,0xe100bb242b2d,0xd500b1242b2c,0xc900a7242b2b,0xd000ae252b2b,0xc600a6252c2a,0xba009b252c29,0xac0090252c28,0xa7008c262c27,0x99007f262c26,0x94007c272c25,0x84006d272c24,0x73005e272c23,0x6e0059282c22,0x71005c282d22,0x560045292d20]
  | 83 => #[0x3b002c292d1f,0x3400252a2d1e,0x2a2d1d,0x2b2d1c,0x2c2d1a,0x2d2d18,0x2e2e17,0x2f2e15,0x302e14,0x312e12,0x322e10,0x342f0d,0xa600a4473109,0x1380129513219,0x14c013b53331b,0x15c014854331d,0x16b015455331f,0x175015c563320,0x1840168573322,0x19d017b593325,0x1ac01865a3327,0x1ad01885a3427,0x1bc01925b3429,0x1c501995c342a,0x1cb019d5c342b,0x1d401a35d342c,0x1da01a75d342d,0x1ea01b05e342f,0x1f101b65e3530,0x1f201b65f3430,0x1fa01bc5f3531,0x20001bf5f3532,0x20601c35f3533,0x20f01c8603534,0x21601cb603535,0x21c01ce603536,0x22201d1603537,0x22401d4603637,0x22a01d7603638,0x22901d4603538,0x23101da603639,0x23701dd60363a,0x23e01e060363b,0x23b01de5f363b,0x24201e15f363c,0x24901e35f363d,0x24601e25e363d,0x24801e55e373d,0x24601e35d373d,0x24c01e65d373e,0x24a01e55c373e,0x24a01e359373f,0x24401e156383f,0x24201df55383f,0x23601d953383e,0x23401d752383e,0x22a01d151383d,0x22801d050383d,0x22901d250393d,0x22001cd4f393c,0x21d01cb4e393c,0x21b01c94d393c,0x21301c54d393b,0x21101c34c393b]
  | 84 => #[0x20901bf4c393a,0x20701bc4b393a,0x20401ba4a393a,0x1fd01b64a3939,0x1f301af493938,0x1f001ad483938,0x1e601a6473937,0x1de01a1473936,0x1e001a3473a36,0x1dd01a1463a36,0x1d4019a463935,0x1d6019c463a35,0x1d30199453a35,0x1cb0194453a34,0x1c80192443a34,0x1c1018c443a33,0x1be018a433a33,0x1b60184433a32,0x1ab017c423a31,0x1a40177423a30,0x1a00174413a30,0x199016e413a2f,0x1910168413a2e,0x18e0165403a2e,0x186015f403a2d,0x182015c3f3a2d,0x17a01563f3a2c,0x17301503f3a2b,0x16e014c3e3a2b,0x16701463e3a2a,0x15f013f3e3a29,0x15301363d3b28,0x14b01303d3b27,0x14301293d3b26,0x136011e3c3b25,0x12e01173c3b24,0x12601103c3b23,0x11801043b3b22,0x11000fc3b3b21,0x10700f53b3b20,0xff00ed3b3b1f,0xf600e63b3b1e,0xed00de3b3b1d,0xde00cf3a3b1c,0xd400c73a3b1b,0xcb00bf3a3b1a,0xc100b63a3b19,0xb700ad3a3b18,0xad00a43a3b17,0xa3009a3a3b16,0x9900913a3c15,0x8e00873a3c14,0x83007c3a3c13,0x7700703a3c12,0x5d00593b3c0f,0x4e004a3b3c0e,0x3d00393b3c0d,0x2500223b3c0c,0x3b3c0b,0x3c3c08,0x3d3c04,0x3e3c01]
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
  k < 5438 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5408 : ∀ i : Fin 30, validPacked (5408+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5438) : validPacked i := by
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
  have hh := validCert_5408 ⟨i-5408,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,36,768,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x2400230022002200210020001f001e001d001c001b001a0019001800170016,0x2e002e002d002d002c002b002a002a00290028002800270027002600260025,0x3800380037003700360036003500340034003300330032003100300030002f,0x44004300430042004100400040003f003e003d003d003c003b003a003a0039,0x4e004d004d004c004c004b004a004a00490049004800480047004600450045,0x56005500530054005400530052005200510051005100500050004f004f004e,0x5a005a00590059005a00590059005900590058005800580058005800570056,0x580058005900590059005900590059005900590059005a005a005a005a005a,0x5c005c005c005b005b005b005b005b00540056005600560056005600560058,0x62006100610060005f005f005f005e005e005e005e005d005d005d005d005c,0x6c006b006b006a006a00690068006700660066006600650065006400640063,0x7700760076007500750074007400730073007200710070006f006f006e006d,0x85008500840083008200810080007f007f007e007d007c007b007a00790078,0x9100900090008f008f008e008e008d008c008b008a00890088008700870086,0x9c009c009b009a009900980098009700960096009500940094009300930092,0xa800a700a600a500a500a400a400a300a200a100a100a0009f009f009e009d,0xb300b200b100b100b000af00af00ae00ad00ac00ac00ac00ab00aa00aa00a9,0xbe00bd00bc00bb00bb00ba00b900b900b800b700b700b600b500b400b400b3,0xcb00ca00c900c800c700c600c600c500c500c400c300c200c100c000c000bf,0xd500d400d400d300d300d200d200d100d000d000cf00ce00cd00cc00cc00cb,0xde00dd00dc00dc00db00db00da00da00d900d900d800d800d700d600d600d6,0xe800e800e700e700e700e600e600e500e500e400e300e200e100e000df00df,0xf100f100f000f000ef00ef00ef00ee00ee00ed00ec00ec00eb00ea00ea00e9,0xfb00fa00f900f900f800f700f700f600f500f500f400f400f400f300f300f2,0x10301020102010101010100010000ff00ff00ff00fe00fe00fd00fc00fc00fb,0x108010701060106010601060105010501050105010401040104010301030103,0x10d010d010c010c010b010b010b010b010b010a010a010a0109010901070108,0x113011301110112011201110110010f0110010f010e010e010e010e010e010d,0x119011901190118011801180117011701150116011501140114011401140113,0x121012101210120011f011f011f011e011e011d011c011b011b011b011a011a,0x12d012c012b012a012a01290128012701260125012501240123012301230122,0x13b013a01390138013701360135013401330133013201310130012f012f012e,0x14701470146014601450144014401430142014201410140013f013e013d013c,0x1560156015501540153015201510150014f014e014d014c014b014a01490148,0x1640163016201610160015f015e015e015d015c015c015b015a015901580157,0x1710170016f016e016e016d016c016b016a0169016901680167016601660165,0x17c017b017a017a017901780178017701770176017501750174017301730172,0x186018601850185018401830183018201810180017f017f017e017d017d017c,0x19101900190018f018e018d018d018c018c018b018b018a018a018901880187,0x19c019c019a019b019a01990198019701960195019501940194019301920192,0x1a401a401a301a301a301a201a101a101a001a001a0019f019f019e019d019d,0x1ac01ab01ab01ab01aa01a901a901a901a801a801a701a701a601a601a501a4,0x1b401b301b301b201b201b201b101b101b101b001af01af01af01ae01ad01ac,0x1bc01bb01ba01ba01ba01b901b901b801b801b801b801b701b701b601b501b5,0x1c301c301c201c201c101c101c101c001bf01bf01be01be01bd01bd01bd01bc,0x1cd01cc01cc01cb01cb01ca01c901c801c801c801c701c601c501c501c501c4,0x1d601d501d501d401d301d301d201d101d101d101d001cf01cf01ce01cd01cd,0x1df01df01de01dd01dc01dc01dc01db01db01da01d901d801d701d701d701d6,0x1e901e901e801e801e701e701e601e601e501e501e401e301e201e101e001e0,0x1f301f301f201f201f101f001f001ef01ef01ee01ee01ed01ec01ec01eb01ea,0x1fe01fe01fd01fd01fc01fb01fa01f901f801f801f701f701f601f501f501f4,0x20b020a020a02090208020802070206020502040203020202010200020001ff,0x21902190218021702160215021402130212021102110210020f020e020d020c,0x2250224022302220221022102200220021f021e021d021d021c021b021b021a,0x233023202310230022f022e022d022c022b022a022902290228022702270226,0x2410240023f023e023d023c023b023b023a0239023802370236023502340234,0x250024f024e024d024c024c024b024a02490248024702460245024402430242,0x25b025a02590259025802570257025602560255025402530252025102510250,0x26802670267026602650264026302630262026102610260025f025e025d025c,0x271027102710270026f026f026f026e026d026d026c026b026a026902690269,0x277027702760276027602750275027502750275027402740274027302720271,0x27b027b027b027b027b027a027a02780278027a027802790278027702770277,0x28202810280027f027e027e027e027e027e027d027d027d027d027d027c027b,0x28a028902890289028802880287028602860285028402830283028202820282,0x2930293029202910290028f028f028e028e028d028d028c028b028b028a028a,0x29f029e029e029d029c029c029b029a02990298029702960295029402940293,0x2ad02ac02ab02aa02aa02a902a802a702a602a502a402a302a302a202a102a0,0x2b902b802b802b702b602b602b502b402b302b202b102b102b002af02ae02ad,0x2c502c402c402c302c202c102c002bf02be02be02be02bd02bc02bb02ba02b9,0x2d102d002d002cf02ce02ce02cd02cc02cc02cb02ca02c902c802c702c702c6,0x2dd02dc02dc02db02da02da02d902d802d702d702d602d602d502d402d302d2,0x2e602e502e402e302e202e102e102e002e002df02dd02dd02de02de02de02de,0x2f402f302f202f102f002ef02ee02ed02ed02ec02eb02ea02e902e802e802e7,0x30002ff02ff02fe02fd02fd02fc02fb02fa02f902f902f802f702f602f502f5,0x30c030b030b030a030903080307030603050304030403030302030203010301,0x31803180317031603150314031303120311031103100310030f030f030e030d,0x322032103210320031f031e031e031d031d031c031c031c031b031a03190319,0x32d032d032c032b032a032a0329032803280327032703260325032503240323,0x3350335033403330333033203320331033103300330032f032e032e032e032d,0x33c033b033b033b033a033a033a033a03390338033703370336033603360336,0x34003400340034003400340033f033e033e033e033e033e033e033e033d033c,0x347034603450345034503440344034303430343034103410342034103410340,0x34e034d034d034d034c034c034b034b034a0349034903490348034803470347,0x3590359035803570356035503550354035303530352035103510350034f034e,0x365036403640363036203610360035f035f035e035d035c035c035b035a035a,0x3710370036f036e036e036d036d036c036c036b036b036a0369036803670366,0x37e037d037c037b037a037a0379037803770376037503740373037303720372,0x38b038a0389038803870387038603850384038303830382038103810380037f,0x39a0399039803970396039503940393039203910390038f038e038d038d038c,0x3a503a403a303a203a103a003a0039f039e039e039e039d039d039c039b039b,0x3b203b103b103b003af03ae03ad03ac03ab03aa03a903a803a803a703a603a6,0x3be03bd03bc03bb03bb03ba03b903b903b803b703b703b603b503b403b303b3,0x3c803c703c703c603c503c503c403c403c303c203c203c103c103c003bf03bf,0x3d303d203d103d103d003cf03cf03ce03cd03cc03cb03ca03ca03c903c903c8,0x3de03de03dd03dd03dc03db03da03d903d903d803d703d703d603d503d503d4,0x3e803e703e703e603e603e503e403e403e303e203e103e103e003df03df03df,0x3f203f103f003ef03ef03ef03ee03ed03ed03ec03eb03eb03ea03ea03e903e8,0x3fb03fa03fa03f903f803f803f703f603f603f503f503f403f303f303f303f2,0x4010401040104000400040003ff03ff03fe03fe03fd03fc03fc03fc03fb03fb,0x408040804070406040604060406040504050405040504040404040304020402,0x40d040d040d040c040c040c040b040b040a040a040a040a0409040904090409,0x41404140414041304130413041304120412041104100410040f040f040e040e,0x41c041c041b041a041904190419041804180417041704160416041604150415,0x42704270426042504240423042204220421042104200420041f041e041d041d,0x432043104310430042f042f042e042e042d042c042c042b042a042904290428,0x43d043c043c043b043a043a0439043804380437043604350434043404330432,0x44a044904490448044704460445044404430443044204410440043f043f043e,0x4580457045604550454045404530452045104500450044f044e044d044c044b,0x46604650464046404630462046204610460045f045e045d045c045b045a0459,0x4730472047104700470046f046e046d046c046b046b046a0469046804670467,0x480047f047e047d047d047c047c047b047a0479047804770476047504750474,0x48c048b048a0489048804870487048604860485048404840483048204810481,0x49504950494049304930492049204910490048f048f048e048e048d048d048c,0x49c049c049b049a049a04990499049904990498049804970497049604960496,0x4a104a004a004a004a0049f049f049f049f049e049e049e049e049d049d049d,0x4a604a604a604a504a504a504a504a404a404a404a404a404a404a304a204a1,0x4ab04ab04ab04aa04aa04aa04a904a904a904a804a804a804a804a704a604a6,0x4b304b304b304b204b204b204b104b004af04af04ae04ad04ad04ac04ac04ab,0x4bd04bd04bd04bc04bc04bb04ba04b904b804b704b704b604b604b504b404b4,0x4c604c604c504c404c304c204c204c204c104c104c104c004c004bf04bf04be,0x4cf04ce04ce04cd04cc04cc04cc04cb04cb04ca04c904c904c804c704c704c6,0x4d904d804d804d704d604d504d504d404d404d304d304d204d104d104d004d0,0x4e504e404e404e304e304e204e104e004df04de04de04dd04dc04dc04db04da,0x4f004ef04ef04ee04ed04ed04ec04ec04eb04ea04e904e804e704e704e604e6,0x4fb04fa04fa04f904f804f704f704f604f504f504f404f304f304f204f204f1,0x505050405040503050205020501050004ff04ff04fe04fd04fd04fc04fb]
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

def localPhase1 : Phase := ⟨329,37,768,64⟩
def refs1 : Array ℕ := #[0xb000a00090009050800070007050700050004000405060002000200010000,0x50f00140014050e0013050d050c0011050b000f000f050a000d05090509000b,0x5160024051505150514002000200513001d001d001b001b0512051105100016,0x51e002e051d051d051c051b002b002b0029051a051a05190519051805180517,0x52500380524052405230523003505220034052105210520051f00310031002f,0x45052a00430043052900410041003f003f0528003d003d052705260526003a,0x4f004d004d004d004d004b004b004b004900490049004900470047052b0045,0x58005500530054005400530053005200510051005100510051004f004f004f,0x59005900590059005900590059005900590058005800580058005800570058,0x560056052c0059005900590059005900590059005900590059005900590059,0x52f052f005c052e052e052e052e005b005b052d052d052d0056005600560056,0x5330062006205320060006000600531053105310531053005300530005d052f,0x53b006c006c053a053905380069053700670067006705360535053400640064,0x780543054305420542054105410540053f053e0072053d00700070053c006e,0x54d054d054c0084054b0082054a054905480547007e0546007c054505450544,0x556055500900554008f0553055305520551008b008b05500089054f054f054e,0x55c009c009b009b0099055b055b0097055a055a009505590559055805580557,0xa800a700a600a500a5056100a400a30560055f00a100a0055e009f009e055d,0x56200b200b100b100b000af00af00ae00ad00ac00ac00ac00ab00aa00aa00a9,0x5690568056705660566056505640564056300b700b700b600b500b400b40562,0x57505740573057305720571057105700570056f056e056d056c056b056b056a,0x57e057d057d057c057c057b057b057a05790579057805780577057605760575,0x58905890588058805870587058605850584058405830582058105800580057f,0x5930593059205920592059105910590058f058e058d058c058b058a058a058a,0x59d059d059c059c059b059a059a0599059805970596059600ed059505950594,0x5a405a505a405a305a205a105a105a105a005a005a0059f059f059e059e059e,0x105010401040104010305a905a905a805a805a801000100010005a705a705a6,0x5ac05ab05aa05aa05aa05aa0108010801080108010601060106010501050105,0x5b005b005b005b005af05af05af05ae05ae05ae05ae05ae05ad05ab05ab05ac,0x5b605b605b405b505b505b405b305b305b305b305b205b205b205b205b105b0,0x11905bb05bb05ba05ba05ba05b905b9011605b805b805b705b705b705b705b6,0x1210121012105bf011f011f011f05be05be011d011c05bd05bd05bd05bc05bc,0x12d012c012b012a012a01280128012701250125012505c101230123012305c0,0x13b013a01390137013701350135013401330133013201310130012f012f012e,0x147014701460146014501440144014301420142014101400140013e013d013c,0x1560156015501540153015201510150014f014e014d014c014b014a01490148,0x1640163016201610160015f015e015e015d015c015c015b015a015901580157,0x5c40170016f016e016e016d016c016b016a0169016905c301670166016605c2,0x5ca017b017a05c9017905c805c8017705c70176017505c6017405c505c50172,0x5d105d105d005d0018405cf05cf0181018105ce05cd05cd05cc05cb05cb017c,0x5db05da05da05d905d905d805d805d705d705d605d605d505d505d405d305d2,0x5e305e305e205e205e205e105e105e005e005df05df05de05de05dd05dc05dc,0x5eb05eb05ea05ea05ea05e905e805e805e705e705e705e605e605e505e405e4,0x5f405f405f305f305f205f205f105f105f005f005ef05ef05ee05ee05ed05ec,0x5fb05fa05f905f905f805f805f805f801b305f705f705f605f605f605f505f4,0x5ff01be05fe05fe05fd05fd05fd01bc01bc01ba01ba01ba01b901b905fc05fb,0x606060606050605060406040603060306020601060106010600060001bf05ff,0x60f060e060d060c060c060b060a060a06090609060906080608060806070607,0x61806170617061706160616061506140613061306120612061106100610060f,0x62006200620061f061e061e061e061d061d061c061b061b061a061a061a0619,0x62a062a06290629062806280627062706260626062506240623062206210621,0x63406340633063306320631063106300630062f062f062e062d062d062c062b,0x1fe01fe063b063b063a01fb01fa0639063806380637063701f6063606360635,0x641020a020a0640020802080207020502050204063f063e0201063d063d063c,0x64302190218021702160215021402130212021102110210020f0642020d020c,0x2250224022302220221022102200220021f021e0644021d021c021b021b021a,0x233023202320230022f022e022e022c022b0647064602290228064502270226,0x2410240064a023e023d023c023c023b06490239023902370236023506480234,0x250024f024e024d024c024c024b024a02490248024702460245024402430242,0x25b025a02590259025802570257025602560255025402530252025102510250,0x26802670267026602650264026302630262026102610260025f025e025d025c,0x271027102710270026f026f026f026e026d026d026c026b026a026902690269,0x64d064d064c064c064c064b064b064b064b064b027302730273027302720271,0x27c027c027c027c027c027c027b064e064e027b064e064e0278064d064d064d,0x28302830651065006500650027f027f027f027f027f027e027e027e064f064f,0x659065806580657065706570656065506540287065406530652065206520283,0x6640663066206610660065f065e065e028f065d065d065c065b065b065a065a,0x66e066d066d066c066b066a066a066906680667066606660665066506650664,0x6790678067706760676067506750674067406730672067106700670066f066f,0x68806870686068506840683068206810680067f067e067d067c067b067b067a,0x69402c502c50693069206910690068f068e068d068d068c068b068a06890688,0x69e02d002d002cf069d069d069c069b02cc069a069906980697069606960695,0x6a406a306a306a202da02da02d902d802d702d702d602d602d506a106a0069f,0x2e602e506a706a602e202e102e102e002e002df02dd02dd02de02de02de06a5,0x6ae02f302f306ad06ac02ef06ab06aa06aa02ec02eb02eb06a906a802e802e7,0x6b806b706b706b606b506b506b402fc06b306b202f906b106b002f606af06af,0x6c306c206c106c106c006bf06bf06be06be06bd06bd06bc06bb06bb06ba06b9,0x6ce06ce06cd06cd06cc06cc06cb06ca06c906c906c806c706c606c506c406c4,0x6d706d606d506d506d406d406d406d306d306d206d206d106d006cf06cf06cf,0x6e006e006e006df06de06de06dd06dd032906dc06dc06db06da06d906d906d8,0x6e606e406e506e406e406e306e306e303320332033206e206e206e2032f06e1,0x33e033d033d033d033d033b033b033b06e906e906e806e706e706e703370337,0x6ec06ec06ec06ec06ec06ec06eb06eb033f033f033f033f033f033f06ea033f,0x3470346034503450345034403440343034303430341034103410341034106ec,0x34e034d034d034d034c034c034b034b034a0349034903490348034803470347,0x3590359035803570356035503550354035303530352035103510350034f034e,0x365036403640363036203610360035f035f035e035d035c035c035b035a035a,0x6ef0370036f036e036e036d036d06ee036c06ed036b036a0369036803670366,0x37f037d037d037b06f3037a06f20378037803760376037406f1037306f00372,0x6f7038a0389038806f6038703860385038503830383038206f5038106f4037f,0x39a0399039803970396039506fa039306f9039106f8038f038f038d038d038c,0x3a503a403a303a203a103a003a0039f039e039e039e039d039d039c039b039b,0x6ff03b103b103b006fe03ae03ad03ac06fd03aa03a903a806fc03a703a606fb,0x708070707060705070507040703070303b807020702070103b403b403b30700,0x71307120712071107100710070f070f070e070d070d070c070c070b070a0709,0x71e071d071c071c071b071a071a071a07190718071707160716071507150714,0x72807270726072607260725072407230723072207220722072107200720071f,0x730072f072f072f072e072d072d072c072b072b072a072a072a072907290729,0x73b073a07390738073807370736073607350735073407330733073207310731,0x3fd03fd03fd03fc07410740073f073f073e073e073e03f7073d073c073c073c,0x745074407440744040204020402040204010401074307430743074207420742,0x74e074d074c074b074b074a074a074a07490749074907480747074707460745,0x75507550755075407530753075207520751075007500750074f074e074e074e,0x75d075d075d075c075b075b075b075a075a0759075807580757075707560756,0x7660766076507640763076207620761076107600760075f075f075f075e075e,0x77107710770076f076e076d076c076c076b076b076a07690768076807670767,0x77a043107790778042f077707760776042d07750775042a0774077307730772,0x780043c043c077f043a077e0439077d077d0437077c04350434077b0433077a,0x44a044904490448044704450445044404430782044204410440043f0781043e,0x4580457045604550454045404530452045104500450044f044e044d044c044b,0x46604650464046404630783046204610460045f045e045d045c045b045a0459,0x4730472047104700470046f046e046d046c046b046b046a0469046804670467,0x48007880787047d0786047c047c0785047a0478047804770476047507840474,0x78d048b078c04880488078b078b04860486078a048404840482048204810789,0x7930793049307920792079107910490049007900790078f078f048d078e078d,0x79a079a07990798079807970797079707970796079607950795079407940794,0x7a0079f079f079f079e079d079d079d079d079c079c079c079c079b079b079b,0x7a607a607a507a507a507a507a507a407a307a307a307a307a207a007a107a0,0x4ae04ae04ae04ac04ac04ac04ab04ab04ab04ab04aa04aa04aa04a907a607a6,0x7ac07ab07ab07ab04b404b404b407aa07aa07a807a907a804b007a707a707a7,0x7b507b407b407b307b207b207b107b007af07ae07ae07ae07ad07ad07ac07ac,0x7bf07bf07be07bd07bc07bb07ba07ba07b907b907b907b807b707b707b607b5,0x7ca07c907c907c807c707c707c707c607c507c407c407c307c207c107c107c0,0x7d507d407d407d407d307d207d107d007d007cf07ce07ce07cd07cc07cb07cb,0x7df07de07de07dd07dd07dc07db07da07d907d907d907d807d707d707d607d6,0x7e907e807e807e707e607e607e507e507e407e307e307e207e107e107e007e0,0x4fb04fa07f107f007ef07ee07ee07ed04f504f504f407ec07ec07eb07eb07ea,0x505050407f405030502050207f3050004ff04ff04fe07f207f204fc04fb]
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

def localPhase2 : Phase := ⟨293,36,832,32⟩
def refs2 : Array ℕ := #[0x7f600a100a200a200a300a400a400a500a600a700a700a900aa00aa07f500ac,0x7fc07fb07fb07fa07fa009807f907f9009a07f807f8009d07f7009f009f07f6,0x807008a0806080508040803008e08020801080007ff009107fe0093009307fd,0x8120812081108110810080f080e080e080d080c080c080b080b080a08090808,0x81b081b081a081a081908190819081808180817081708160815081408140813,0x8270826082608250824082308230822082108200820081f081e081d081d081c,0x83108300830082f082f082e082d082d082c082c082b082b082a082908280828,0x839083908380838083808380837083608350834083408330833083208320831,0x83c083c083b083b083c083b083b083b083b083a083a083a083a083a083a0839,0x83a083a083b083b083b083b083b083b083b083b083b083c083c083c083c083c,0x83308330833083608360836083608360838083908390839083908390839083a,0x84108400840083f083e083e083e083d083d083d083d08310831083108310833,0x84b084a084a0849084908480847084608450845084508440844084308430842,0x8560855085508540854085308530852085208510850084f084e084e084d084c,0x8640863086208610860080e085f085e085e085d085c085b085a085908580857,0x86e086d086d086c086c086b086b0804086a0869086808670808086608660865,0x87908790878087708760875087508740873087308720871087108700870086f,0x8850884088308820882088108810880087f087e087e087d087c087c087b087a,0x88f00b2088e088e088d088c088c088b088a0889088908890888088708870886,0xbe00bc00bc00bb00bb00ba00b900b900b800b700b70891089000b400b4088f,0x89a08990898089708960895089508940894089300c200c200c10892089200bf,0x8a400d408a308a208a208a108a108a0089f089f089e089d089c089b089b089a,0xde00dd00dc00dc00db00db00da00da00d900d900d800d800d700d600d608a5,0x8a800e808a708a708a708a608a600e500e500e300e300e200e100e000df00df,0xf100f100f000f000ef00ef00ef00ee00ee00ed00ec00ec00eb00ea00ea08a9,0xfb00fa00f900f900f800f700f700f600f500f500f400f400f400f300f300f2,0x10301020102010101010100010000ff00ff00ff00fe00fe00fd00fc00fc00fb,0x107010708aa08aa08aa08aa0105010501050105010401040104010301030103,0x10d010d010c010c010b010b010b010b010b010a010a010a0109010901070107,0x1130113011101110111011108ad08ac08ad08ac08ab010e010e08ab010e010d,0x8af08af08af08ae08ae08ae0117011701150116011501140114011401140113,0x12108b201210120011f011f011f011e011e011d011d08b108b108b108b008b0,0x12d012c012c08ba08ba08b908b808b708b608b508b508b408b308b308b30122,0x8c508c408c308c208c108c008bf08be08bd08bd08bc0131013008bb012f012e,0x8ce08ce08cd08cd08cc08cb08cb08ca08c908c9014108c808c7013e013e08c6,0x8da08da08d908d808d708d60151015108d5014e08d408d308d208d108d008cf,0x8e708e608e508e408e308e2015f015f08e108e008e008df08de08dd08dc08db,0x8f308f208f208f108f108f008ef08ee08ed08ec08ec08eb08ea08e908e908e8,0x90008ff08fe08fd08fc08fb08fa08f908f908f808f708f708f608f508f508f4,0x90c090c090b090a090909080907090609050904090309030902090109010900,0x9170916091609150914091309120911091109100910090f090f090e090e090d,0x9210921091f0920091f091e091d091c091b091a091a09190919091809180918,0x928092809270927092709260925092509240924092409230923092209220922,0x931093009300930092f092e092e092d092c092b092a092a0929092909290928,0x938093709370936093609360935093509350934093309330933093209320931,0x93f093f093e093e093e093d093d093c093c093c093c093b093b093a09390939,0x94709470946094609450945094509440943094309420942094109410940093f,0x95109500950094f094f094e094d094c094c094c094b094a0949094909490948,0x95a095909590958095709570957095609560955095409530953095209510951,0x963096309620961096009600960095f095f095e095d095c095b095b095b095a,0x96b096b096a096a096909690968096809670967096609660965096509640964,0x97509750974097409730972097109700970096f096f096e096d096d096d096c,0x97f097f097e097e097d097c097c097b097a097a097909790978097709770976,0x98d098c098b098a098909890988098709860985098509840983098209810980,0x99a099a099a09990998099709960995099409930993099209910990098f098e,0x9a609a509a409a309a209a209a109a109a0099f099e099e099d099c099c099b,0x9b509b409b309b209b109b009af09ae09ad09ac09ab09ab09aa09a909a809a7,0x9c309c209c109c009bf09be09bd09bd09bc09bb09ba09b909b809b709b609b6,0x9d209d109d009cf09ce09ce09cd09cc09cb09ca09c909c809c709c609c509c4,0x9dd09dc09db09db09da09d909d909d809d809d709d609d509d409d309d309d2,0x9e909e809e709e709e609e609e509e509e409e309e309e209e109e009df09de,0x9f209f209f209f109f009f009ef09ee09ed09ed09ed09ec09eb09ea09ea09ea,0x9f909f909f809f809f809f709f709f709f709f709f609f509f509f409f309f2,0x9fd09fd09fd09fd09fd09fc09fa09fa09fa09fa09fa09fb09fa09f909f909f9,0xa040a030a020a010a000a000a000a000a0009ff09ff09fe09fe09ff09fe09fd,0xa0b0a0a0a0a0a0a0a090a090a080a070a070a070a060a050a050a040a040a04,0xa140a140a130a120a110a100a100a0f0a0f0a0e0a0e0a0d0a0c0a0c0a0b0a0b,0xa200a1f0a1f0a1e0a1d0a1d0a1c0a1b0a1a0a190a180a170a160a150a150a14,0xa2e0a2d0a2c0a2b0a2b0a2a0a290a280a270a260a250a240a240a230a220a21,0xa3a0a390a390a380a370a370a360a350a340a330a320a320a310a300a2f0a2e,0xa460a450a450a440a430a420a410a400a3f0a3f0a3f0a3e0a3d0a3c0a3b0a3a,0xa530a520a510a500a4f0a4f0a4e0a4d0a4d0a4c0a4b0a4a0a490a480a480a47,0xa5d0a5c0a5c0a5b0a5a0a5a0a590a580a570a570a560a560a5502e802e80a54,0xa680a670a660a650a640a630a630a620a620a610a600a5d0a5e0a5f0a5e0a5e,0xa760a750a740a730a720a710a700a6f0a6f0a6e0a6d0a6c0a6b0a6a0a6a0a69,0x30002ff02ff02fe02fd02fd02fc02fb02fa02f902f90a7802f602f60a770a77,0xa7c0a7b030b0a7a0a7903080307030603050304030403030302030203010301,0xa890a880a870a860a850a840a830a820a810a810a800a800a7f0a7f0a7e0a7d,0xa950a940a940a930a920a910a900a8f0a8f0a8e0a8e0a8e0a8d0a8c0a8b0a8a,0xaa10aa10aa00a9f0a9e0a9e0a9d0a9c0a9c0a9b0a9a0a990a980a980a970a96,0xaa90aa90aa90aa80aa80aa70aa60aa50aa50aa40aa40aa30aa20aa20aa20aa1,0xab00ab00aaf0aaf0aae0aae0aae0aae0aad0aac0aac0aac0aab0aab0aaa0aaa,0xab40ab40ab40ab40ab40ab40ab30ab20ab20ab10ab10ab10ab10ab10ab10ab0,0xabb0aba0ab90ab90ab90ab80ab80ab60ab60ab60ab60ab60ab70ab60ab50ab4,0xac20ac10ac10ac10ac00ac00ac00ac00abf0abe0abd0abd0abc0abc0abb0abb,0xacb0acb0aca0ac90ac80ac70ac70ac60ac50ac50ac50ac40ac40ac40ac30ac2,0xad60ad50ad50ad40ad30ad20ad20ad10ad10ad00acf0ace0ace0acd0acc0acc,0xae20ae10ae00adf0adf0ade0ade0add0add0adc0adc0adb0ada0ad90ad80ad7,0xaef0aee0aed0aec0aeb0aeb0aea0ae90ae80ae70ae60ae50ae40ae40ae30ae3,0xafc0afb0afa0af90af80af80af70af60af50af40af40af30af20af20af10af0,0xb0b0b0a0b090b080b070b060b050b040b030b020b010b000aff0afe0afe0afd,0xb160b150b140b130b120b110b110b100b0f0b0f0b0f0b0e0b0e0b0d0b0c0b0c,0xb230b220b220b210b200b1f0b1e0b1d0b1c0b1b0b1a0b190b190b180b170b17,0xb300b2f0b2e0b2d0b2d0b2c0b2b0b2b0b2a0b290b280b270b260b250b240b24,0xb3a0b390b390b380b370b370b360b360b350b340b340b330b330b320b310b31,0xb440b430b430b430b420b410b410b400b3f0b3e0b3d0b3c0b3c0b3b0b3b0b3a,0xb4f0b4f0b4e0b4e0b4d0b4c0b4c0b4b0b4b0b4a0b490b490b480b470b460b45,0xb590b580b580b570b570b560b550b550b540b530b520b520b510b500b500b50,0xb620b610b610b600b600b600b5f0b5e0b5e0b5d0b5c0b5c0b5b0b5b0b5a0b59,0xb6c0b6b0b6a0b690b680b680b680b670b670b660b660b650b640b640b630b62,0xb710b710b710b700b700b700b6f0b6f0b6e0b6e0b6e0b6d0b6d0b6d0b6c0b6c,0xb780b780b780b770b770b770b760b750b750b740b740b730b730b720b720b72,0xb7e0b7e0b7e0b7d0b7d0b7d0b7d0b7d0b7b0b7b0b7c0b7b0b7a0b790b790b79,0xb850b850b840b830b830b830b830b820b820b810b810b810b800b800b7f0b7f,0xb8e0b8e0b8d0b8c0b8b0b8a0b8a0b890b890b880b880b870b870b870b860b86,0xb980b980b980b970b960b950b940b940b930b930b920b920b910b900b8f0b8f,0xba40ba30ba30ba20ba10ba10ba00b9f0b9e0b9d0b9d0b9c0b9b0b9a0b9a0b99,0xbaf0bae0bae0bad0bac0bac0bab0baa0baa0ba90ba80ba70ba60ba60ba50ba4,0xbbc0bbb0bbb0bba0bb90bb80bb70bb60bb50bb50bb40bb30bb20bb10bb10bb0,0xbcb0bca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc10bc00bbf0bbe0bbd,0xbd80bd70bd60bd60bd50bd40bd40bd30bd20bd10bd00bcf0bce0bcd0bcc0bcc,0xbe50be40be40be30be30be20be10be00bdf0bde0bdd0bdc0bdb0bda0bd90bd9,0xbf10bf00bf00bef0bef0bee0bee0bed0bec0beb0bea0be90be80be70be70be6,0xbfc0bfb0bfb0bfa0bf90bf80bf80bf70bf70bf60bf50bf50bf40bf30bf20bf2,0xc060c060c050c040c040c030c030c020c010c000bff0bfe0bfe0bfd0bfd0bfc,0xc0d0c0d0c0d0c0c0c0c0c0b0c0a0c0a0c0a0c090c090c080c080c070c070c07,0xc130c110c120c110c110c100c100c100c100c0f0c0f0c0f0c0f0c0e0c0e0c0e,0xc180c170c170c160c160c160c160c150c150c150c150c150c150c140c140c13,0xc1d0c1d0c1d0c1c0c1c0c1c0c1b0c1b0c1b0c1a0c1a0c1a0c1a0c190c170c18,0xc240c240c240c230c230c230c220c210c200c200c1f0c1e0c1e0c1e0c1e0c1d,0xc2d0c2d0c2c0c2b0c2b0c2a0c2a0c290c280c280c280c270c270c260c250c25,0xc360c360c350c340c330c320c320c320c310c310c310c300c300c2f0c2f0c2e,0xc3f0c3e0c3e0c3d0c3c0c3c0c3c0c3b0c3b0c3a0c390c390c380c370c370c36,0xc490c480c480c470c460c450c450c440c440c430c430c420c410c410c400c40,0xc540c530c530c520c520c510c510c500c4f0c4e0c4e0c4d0c4c0c4c0c4b0c4a,0xc5f0c5e0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c590c580c570c560c560c550c55,0xc6b0c6a0c6a0c690c680c670c670c660c650c650c640c630c630c620c610c60,0xac0c750c740c740c730c720c720c710c700c6f0c6f0c6e0c6d0c6d0c6c0c6b]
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

def localPhase3 : Phase := ⟨293,36,864,32⟩
def refs3 : Array ℕ := #[0xc7600a100a2087f088000a400a400a500a600a700a700a900aa00aa00ab00ac,0xc7c0c7b0c7b0c7a0c7a08750c790c7908770c780c78087a0c77087c009f0c76,0x80708680805080508040c83086b0c820c810c800c7f086e0c7e087008700c7d,0x8120812081108110810080f080e080e080d080c080c080b080b080a080a0808,0xc84081b081a081a081908190819081808180817081708160815081408140813,0x8440c880c8808450c87084708230c86084908200820084a0c85081d081d084e,0x8310c8d0c8d083d083d0c8c083e083e0c8b0c8b084008400c8a08420c890c89,0x8390839083808380838083808360836083508350835083308330c8e0c8e0831,0x83c083c083b083b083c083b083b083b083b083a083a083a083a083a083a0839,0x83a083a083b083b083b083b083b083b083b083b083b083c083c083c083c083c,0x83308330833083608360836083608360838083908390839083908390839083a,0x84108400840083f083e083e083e083d083d083d083d08310831083108310833,0x84b081f081f084908490c8f0823084608450825084508440844084308430842,0x8160c970c970c960c960c950c950c940c940c930c920c91081c081c0c90084c,0x863086308620c9f0c9e080e085f0c9d0c9d085d0c9c0c9b0c9a0c9908140c98,0x86e086d086d086c086c086b086b0804086a0869086808670808086608660ca0,0x879009c0878087708760875087508740873087308720871087108700870086f,0xa800a700a600a500a500a400a400a300a200a100a1087d087c009f009e087a,0xb300b200b100b100b000af00af00ae00ad00ac00ac00ac00ab00aa00aa00a9,0xbe00bd00bc00bb00bb00ba00b900b900b800b700b700b600b500b400b400b3,0xcb00ca00c900c800c700c600c600c500c500c400c300c30ca100c000c000bf,0xd50ca200d400d300d300d200d200d100d000d000cf00ce00cd00cc00cc00cb,0xcab0caa0ca90ca90ca80ca80ca70ca70ca60ca60ca50ca50ca40ca30ca300d6,0xe80cb100e700e700e700e600e60cb00cb000e400e40caf0cae0cad0cac0cac,0xcb90cb90cb80cb80cb70cb70cb70cb60cb60cb50cb40cb40cb30cb20cb200e9,0xcc30cc30cc20cc20cc10cc00cbf0cbe0cbd0cbd0cbc0cbc0cbc0cbb0cbb0cba,0xccb0cca0cca0cc90cc90cc80cc80cc70cc70cc70cc60cc60cc50cc40cc40cc3,0xcd10cd10cd00cd00cd00cd00ccf0ccf0ccf0ccf0cce0ccd0ccd0ccc0ccb0ccb,0xcd70cd70cd60cd60cd50cd50cd40cd40cd40cd30cd30cd30cd20cd20cd10cd1,0xcdd0cdc0cdb0cdb0cdb0cdb0cda0cd90cda0cd90cd80cd80cd80cd80cd80cd7,0xce30ce30ce30ce20ce20ce20ce10ce10cdf0ce00cdf0cde0cde0cde0cde0cdd,0xceb0ceb0ceb0cea0ce90ce90ce90ce80ce80ce70ce70ce60ce60ce50ce40ce4,0xcf70cf60cf60cf50cf50cf40cf30cf20cf10cf00cef0cee0ced0ced0ced0cec,0xd050d040d030d020d010d000cff0cfe0cfd0cfd0cfc0cfb0cfa0cf90cf90cf8,0xd110d110d100d100d0f0d0e0d0d0d0c0d0b0d0b0d0a0d090d080d070d070d06,0xd1f0d1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d180d170d160d150d140d130d12,0xd2d0d2c0d2b0d2a0d290d280d270d270d260d250d250d240d230d220d210d20,0xd390d380d380d370d370d360d350d340d330d320d320d310d300d2f0d2f0d2e,0xd460d450d440d430d420d410d400d3f0d3f0d3e0d3d0d3d0d3c0d3b0d3b0d3a,0xd510d510d500d500d4f0d4e0d4d0d4c0d4b0d4a0d490d490d480d470d470d46,0xd5c0d5b0d5b0d5a0d590d580d570d560d560d550d550d540d540d530d530d52,0xd670d670d650d660d650d640d630d620d610d600d5f0d5e0d5e0d5d0d5d0d5d,0xd6f0d6f0d6e0d6e0d6e0d6d0d6c0d6c0d6b0d6b0d6a0d690d690d680d680d68,0xd780d770d770d770d760d750d750d750d740d740d730d720d700d710d700d6f,0xd810d800d7f0d7e0d7e0d7e0d7d0d7d0d7d0d7c0d7b0d7b0d7b0d7a0d790d78,0xd890d890d880d870d870d860d850d840d840d840d840d830d830d820d820d82,0xd910d910d900d900d8f0d8f0d8f0d8e0d8d0d8c0d8b0d8b0d8a0d8a0d8a0d89,0xd9a0d990d990d980d980d970d970d960d960d960d950d940d930d930d930d92,0xda30da20da10da00d9f0d9f0d9f0d9e0d9e0d9e0d9d0d9c0d9c0d9b0d9a0d9a,0xdac0dac0dab0daa0da90da90da80da70da70da60da60da50da40da40da40da3,0xdb40db40db30db30db20db20db10db10db00db00daf0daf0dae0dae0dad0dad,0xdbe0dbe0dbd0dbd0dbc0dbb0dbb0dba0dba0db90db90db80db70db70db60db5,0xdc90dc90dc80dc80dc70dc60dc50dc40dc30dc30dc20dc20dc10dc00dc00dbf,0xdd60dd50dd50dd40dd30dd30dd20dd10dd00dcf0dce0dcd0dcc0dcb0dcb0dca,0xde30de30de30de20de10de00ddf0dde0ddd0ddc0ddc0ddb0dda0dd90dd80dd7,0xdef0dee0ded0dec0deb0deb0dea0dea0de90de80de70de70de60de50de50de4,0xdfe0dfd0dfc0dfb0dfa0df90df80df70df60df50df40df40df30df20df10df0,0xe0d0e0c0e0b0e0a0e090e080e070e060e050e040e030e020e010e000dff0dff,0xe1c0e1b0e1a0e190e180e180e170e160e150e140e130e120e110e100e0f0e0e,0xe280e270e260e260e250e240e230e220e220e210e200e1f0e1e0e1d0e1d0e1c,0xe340e330e320e320e310e310e300e300e2f0e2e0e2e0e2d0e2c0e2b0e2a0e29,0xe3d0e3d0e3d0e3c0e3b0e3b0e3a0e390e380e380e380e370e360e350e350e35,0xe440e440e430e430e430e420e420e420e420e420e410e400e400e3f0e3e0e3d,0xe480e480e480e480e480e470e450e450e450e450e450e460e450e440e440e44,0xe4f0e4e0e4d0e4c0e4b0e4b0e4b0e4b0e4b0e4a0e4a0e4a0e4a0e4a0e490e48,0xe570e560e560e560e550e550e540e530e530e520e510e500e500e4f0e4f0e4f,0xe600e600e5f0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e590e580e580e570e57,0xe6b0e6a0e6a0e690e680e680e670e660e650e650e640e630e620e610e610e60,0xe780e770e770e760e760e750e740e730e720e710e700e6f0e6f0e6e0e6d0e6c,0xe850e840e830e820e810e810e800e7f0e7e0e7d0e7c0e7c0e7b0e7a0e790e78,0xe910e900e900e8f0e8e0e8d0e8c0e8b0e8a0e8a0e8a0e890e880e870e860e85,0xa6c0e9a0e9a0e990a700a700e980e970e970a740a740e960e950e940e930e92,0xa600a610a610a620a630a630a640a650a660a660e9c0e9c0e9b0a6a0a6a0a6b,0xa680a670a660a650a640a630a630a620a620a610a600a600a5f0a5f0a5f0a5f,0x2f402f30a7402f102f00a710a700a6f0a6f0a6e0a6d0a6c0a6b0a6a0a6a0a69,0xea50ea40ea40ea30ea20ea20ea10ea00e9f0e9e0e9d02f802f702f702f502f5,0xeb20eb10eb10eb00eaf0eae0ead0eac0eab0eaa0eaa0ea90ea80ea80ea70ea6,0xebe0ebe0ebd0ebc0ebb0eba0eb90eb80eb70eb70eb60eb60eb50eb50eb40eb3,0xec90ec80ec80ec70ec60ec50ec40ec30ec30ec20ec20ec20ec10ec00ebf0ebf,0xed20ed20e590ed10ed00ed00ecf0ece0ece0ecd0ecd0e5f0ecc0ecc0ecb0eca,0xed80ed80ed80e510e510ed70ed60ed50ed50e550e550ed40ed30ed30ed30ed2,0xe480e480edb0edb0e4a0e4a0e4a0e4a0eda0ed90ed90ed90e4d0e4d0e4e0e4e,0xe460e460e460e460e460e460e460e450e450e450e470e470e470e470e470e48,0xe400edf0e420edf0edf0ede0ede0edd0edd0edd0edd0edd0e430edd0edc0e46,0xe370e380e380e380e3a0e3a0e3a0e3a0ee10ee00e3d0e3d0e3e0e3e0e400e40,0xee60ee60e2e0ee50ee40e310e310ee30e320e320e320ee20ee20ee20e360e37,0xe200e210e210e220ee90e230e230ee80ee80ee70e280e290e290e2a0e2c0e2c,0xeef0eee0e140e160e160e180e180e190e190eed0eed0eec0eeb0eea0e1d0e1f,0xe020e030ef30e050e060e060e090ef20ef10e0b0e0c0e0d0e0f0e0f0ef00ef0,0xefa0ef90df50df60df80df80ef80ef70dfb0dfc0dfc0ef60ef50ef50e010ef4,0xde70f020f010f000eff0efe0deb0efd0ded0ded0def0efc0df00df10df10efb,0xf060f050ddc0dde0ddf0de10de10de20f040f040de30f030f030de50de60de6,0xdcd0f0e0f0e0f0d0f0c0f0b0f0a0dd40dd50f090dd60dd70dd70f080f070f07,0xf180f170f170f160f160f150f140f140f130f120f110dca0dcb0f100f0f0f0f,0xf230f220f210f200f1f0f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1b0f1a0f190f19,0xf2d0f2c0f2c0f2c0f2b0f2a0f290f280f270f260f260f250f250f240f240f23,0xf370f370f360f360f350f340f340f330f330f320f310f310f300f2f0f2f0f2e,0xf430f420f410f400f400f3f0f3e0f3e0f3d0f3c0f3b0f3b0f3a0f390f380f38,0xf4c0f4b0f4b0f4a0f4a0f4a0f490f480f480f470f460f460f450f450f440f43,0xd880d890d890d8a0f510f510f500f4f0f4f0f4e0f4e0d8f0f4d0f4d0f4d0f4c,0xd810d810d810d820d820d820d830d830d840d840f520d850d850d860d880d88,0xf590f590f580f570f570f570f570f560f560f560f560f550f550f540f530f53,0xf5f0f5f0f5e0f5d0f5d0f5c0f5c0f5c0f5b0f5b0f5b0f5b0f5a0f5a0f5a0f5a,0xf660f660f660f650f650f650f640f630f630f620f620f620f610f610f600f60,0xf6e0f6e0f6e0f6d0f6c0f6c0f6b0f6a0f6a0f690f690f680f680f680f670f67,0xf780f780f780f770f760f750f740f740f730f730f720f720f710f700f6f0f6f,0xd490f810f810d4c0f800f800f7f0f7f0f7e0f7d0f7c0d520f7b0f7a0f7a0f79,0xd3d0f880f880d3f0d400d400f870d430d430f860f850f840f830d470f820d49,0xd310f8f0f8f0d330d350f8e0f8d0d370f8c0f8c0d390f8b0f8a0d3b0d3b0f89,0xd240d250f970d260d270d270f960d290f950f940d2d0f930f920f910d300f90,0xd160d180d190d190d1a0f9c0f9c0d1c0f9b0f9a0d1f0f990f980d210d230d23,0xfa20d0b0d0b0d0c0d0c0d0d0fa10fa00f9f0f9e0d110f9d0d130d140d150d15,0xcfc0cfd0cfd0cfe0cfe0fa70fa70fa60fa50fa40d050d060fa30d070d070d09,0xcee0fad0fad0fac0fab0faa0cf40fa90fa90cf60cf80cf80cf90fa80cfa0cfa,0xfb30fb30ce80fb20fb20fb10fb10cea0fb00faf0faf0cec0cec0fae0fae0cee,0xfb90fb80fb80fb70fb70fb60fb60fb60fb60fb50fb50ce40ce40fb40fb40fb4,0xfbf0fbe0fbe0fbe0fbe0fbd0fbd0fbd0fbd0fbc0fbc0fbc0fbc0fba0fbb0fba,0xfc40fc40fc40fc30fc30fc30fc30fc20fc20fc20fc10fc10fc10fc00fc00fbf,0xcca0cca0fc50ccb0ccb0ccc0cce0cce0cce0ccf0ccf0ccf0ccf0cd00fc40fc4,0xfc80fc80fc80cc50cc50cc50cc60fc70fc60fc60fc60cc90cc90cc90cc90cca,0xfcf0fcf0fcf0fce0fce0fcd0fcd0cbe0fcc0fcc0fcb0fca0fca0cc20fc90fc9,0xfd90fd80fd70fd60fd50fd40fd40fd40fd30fd30fd30fd20fd20fd10fd10fd0,0xfe30fe20fe20fe10fe00fe00fe00fdf0fdf0fde0fdd0fdd0fdc0fdb0fda0fd9,0xfed0fec0fec0feb0fea0fe90fe90fe80fe80fe70fe70fe60fe50fe50fe40fe4,0xff80ff70ff70ff60ff60ff50ff50ff40ff30ff20ff20ff10ff00ff00fef0fee,0x1003100210021001100010000fff0fff0ffe0ffd0ffc0ffb0ffa0ffa0ff90ff9,0x100a1009100900b800b900ba00ba00bb1008100810071006100610050c621004,0xac00ac00ad00ad100e00af00af00b0100d100c100c00b300b400b4100b100a]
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

def localPhase4 : Phase := ⟨329,37,832,32⟩
def refs4 : Array ℕ := #[0x7f600a100a200a2101100a400a4101000a600a700a7100f00aa00aa07f500ac,0x101807fb07fb101707fa1016101507f9101407f807f8101307f71012101207f6,0x1020101f101e101d101c08030803101b0801080107ff07ff101a1019101907fd,0x102908121028102810271026080f080f080d1025102510241024102310221021,0x1030081b102f102f102e102e0819102d0818102c102c102b102a081508150813,0x82810350826082610340824082408220822103308200820103210311031081d,0xc8e0830083008300830082e082e082e082c082c082c082c082a082a10360828,0x83a083908380838083808381037083608350834083408350835083208320c8e,0x83b083b083b083b083b083b083b083b083b083a083a083a083a083a083a083a,0x83908391038083b083b083b083b083b083b083b083b083b083b083b083b083b,0x103b103b0833103a103a103a103a083608361039103910390839083908390839,0x103f08410841103e083f083f083f103d103d103d103d103c103c103c0831103b,0x1047084b084b1046104510440848104308460846084610421041104008430843,0x857104f104f104e104e104d104d104c104b104a08511049084f084f1048084d,0x105c105b105a105910580c9e105710561055105410531052085b105110511050,0x10651064086d1063086c106210621061106008690869105f0867105e105e105d,0x106b0879087808780876106a106a087410691069087210681068106710671066,0x8850884088308820882107008810880106f106e087e087d106d087c087b106c,0x107100b2088e088e088d088c088c088b088a0889088908890888088708870886,0x5690567056705660566056505640564056300b700b70891089000b400b41071,0x1079107810771077107610751075107410741073056d056d056c10721072056a,0x1082057d108110801080107f107f107e107d107d107c107c107b107a107a1079,0x589058905880588058705870586058505840584058305820581058005801083,0x10860593108510851085108410840590058f058d058d058c058b058a058a058a,0x59d059d059c059c059b059a059a0599059805970596059600ed059505951087,0x5a405a505a405a305a205a105a105a105a005a005a0059f059f059e059e059e,0x105010401040104010305a905a905a805a805a801000100010005a705a705a6,0x5ab05ab01090109010901090108010801080108010601060106010501050105,0x5b005b005b005b005af05af05af05ae05ae05ae05ae05ae05ad05ab05ab05ab,0x5b605b605b405b405b405b41089108910891089108805b205b2108805b105b0,0x8af108b108b108a108a108a05b905b9011605b805b805b705b705b705b705b6,0x12108b2012105bf011f011f011f05be05be011d011d108d108d108d108c108c,0x12d012c012c08ba08ba08b808b808b708b508b508b5108e08b308b308b305c0,0x8c508c408c308c108c108bf08bf08be08bd08bd08bc0131013008bb012f012e,0x8ce08ce08cd08cd08cc08cb08cb08ca08c908c9014108c808c8013e013e08c6,0x8da08da08d908d808d708d60151015108d5014e08d408d308d208d108d008cf,0x8e708e608e508e408e308e2015f015f08e108e008e008df08de08dd08dc08db,0x109108f208f208f108f108f008ef08ee08ed08ec08ec109008ea08e908e9108f,0x109808ff08fe109708fc1096109508f9109408f808f7109308f61092109208f4,0x10a110a110a0109f0909109e109d09050905109c109b109b109a109910990900,0x10ab10aa10aa10a910a910a810a710a610a610a510a510a410a410a310a310a2,0x10b310b310b210b210b210b110b010af10af10ae10ae10ad10ad10ac10ac10ac,0x10bb10bb10ba10ba10ba10b910b810b810b710b710b710b610b610b510b410b4,0x10c510c510c410c410c310c310c210c110c010bf10be10be10bd10bd10bd10bc,0x10cc10cb10ca10ca10c910c910c910c9093710c810c710c610c610c610c610c5,0x10d010cf10cf10cf094009400940093f093f093e093e10ce10cd093d10cd10cc,0x10d710d710d610d610d510d510d410d410d310d210d210d210d110d110d010d0,0x10e010df10de10dd10dd10dc10db10db10da10da10da10d910d910d910d810d8,0x10e910e810e810e810e710e710e710e610e510e410e310e310e210e110e110e0,0x10f110f110f110f010ef10ef10ef10ee10ee10ed10ec10ec10eb10eb10eb10ea,0x10f910f910f810f810f710f710f610f610f510f510f410f410f310f310f210f2,0x11031103110211021101110010ff10fe10fe10fd10fd10fc10fb10fb10fb10fa,0x97f097f110a110a1109097c097c110811071107110611060978110511051104,0x1111098c098b1110098909890988098609860985110f110e0983110d110c110b,0x1112099a099a0999099809970996099509940993099309920991098f098f098e,0x9a609a509a409a309a209a209a109a109a0099f1113099e099d099c099c099b,0x9b509b409b409b209b109b0111709ae09ad1116111509ab09aa111409a809a7,0x9c309c209c209c009bf09be09be09bd111909bb111809b909b809b709b709b6,0x9d209d109d009cf09ce09ce09cd09cc09cb09ca09c909c809c709c609c509c4,0x9dd09dc09db09db09da09d909d909d809d809d709d609d509d409d309d309d2,0x9e909e809e709e709e609e609e509e509e409e309e309e209e109e009df09de,0x9f209f209f209f109f009f009ef09ee09ed09ed09ed09ec09eb09ea09ea09ea,0x111c111c111b111b111b111a111a111a111a111a09f409f309f309f409f309f2,0x9fe09fe09fe09fe09fe09fe111d111d111d111d111d111d09fa111c111c111c,0xa050a051120111f111f111f0a010a010a010a010a01111e111e0a00111e111e,0x112611251125112411241124112311230a080a080a0811221121112111210a05,0x11311130112f112e112d112c112b112b0a10112a112a11291128112811271127,0x113b113a113a1139113811371137113611351134113311331132113211321131,0x1146114511441143114311421142114111411140113f113e113d113d113c113c,0x1153115211511150114f114e114d114d114c114c114b114a1149114811481147,0x115f0a460a46115e115d115c115b115a11591158115811571156115511541153,0x11690a520a510a5011681168116711660a4d1165116411631162116111611160,0x116e116d116d116c0a5a0a5a0a590a580a570a570a560a560a55116b116b116a,0xa680a670a6711700a640a630a630a620a620a610a600a5d0a5e0a5f0a5e116f,0x11760a750a75117511740a710a71117311730a6e0a6d0a6d117211710a6a0a69,0x6b806b706b706b606b506b506b402fc06b306b202f91179117802f611771177,0x117d117c06c1117b117a06bf06bf06be06be06bd06bd06bc06bb06bb06ba06b9,0x1189118811871187118611861185118411831183118211811180117f117e117e,0x1194119311921192119111911190118f118f118e118e118d118c118a118b118a,0x119f119f119e119d119c119c119b119b0a9d119a119911981197119611961195,0x11a511a411a411a411a411a311a211a20aa60aa60aa611a111a111a10aa311a0,0xab10ab111a811a811a80aaf0aaf0aaf11a711a711a70aad0aad0aad11a611a6,0x11a911a911a911a911a911a911aa11a90ab40ab30ab30ab30ab30ab30ab30ab3,0xabb0aba0ab90ab90ab90ab80ab80ab60ab60ab60ab60ab60ab60ab60ab511a9,0xac20ac10ac10ac10ac00ac00ac00ac00abf0abe0abd0abd0abc0abc0abb0abb,0xacb0acb0aca0ac90ac80ac70ac70ac60ac50ac50ac50ac40ac40ac40ac30ac2,0xad60ad50ad50ad40ad30ad20ad20ad10ad10ad00acf0ace0ace0acd0acc0acc,0x11ad0ae10ae00adf0adf0ade0ade11ac0add11ab0adc0adb0ada0ad90ad80ad7,0xaf00aee0aee0aec11b20aeb11b10ae90ae90ae711b00ae511af0ae411ae0ae3,0x11b60afb0afa0af911b50af80af70af60af60af40af40af311b40af211b30af0,0xb0b0b0a0b090b080b070b0611b90b0411b80b0211b70b000b000afe0afe0afd,0xb160b150b140b130b120b110b110b100b0f0b0f0b0f0b0e0b0e0b0d0b0c0b0c,0x11bd0b220b220b2111bc0b1f0b1e0b1d0b1b0b1b0b1a0b1911bb0b180b1711ba,0x11c811c711c611c511c511c411c311c30b2a11c211c111c011bf0b250b2411be,0x11d311d211d211d111d011d011cf11cf11ce11cd11cd11cc11cc11cb11ca11c9,0x11dd11dc11dc11dc11db11da11da11da11d911d811d711d611d611d511d511d4,0x11e711e611e511e511e511e411e411e311e311e211e211e211e111e011df11de,0x11f011ef11ef11ef11ee11ed11ec11eb11ea11ea11e911e911e911e811e811e8,0x11fa11f911f911f811f811f711f611f611f511f511f411f311f311f211f111f1,0xb6e0b6e12021201120011ff11ff11ff11fe11fe11fe0b6811fd11fc11fb11fb,0x12060b730b730b730b720b7212051205120412041203120312030b6f0b6f0b6f,0x120f120e120e120d120d120b120c120b120a1209120912081207120712071206,0x1216121612161215121412141214121412131211121212111210120f120f120f,0x121e121e121d121c121b121b121b121a121a1219121912191218121812171217,0x12271227122612251224122312231222122212211221122012201220121f121f,0x123012301230122f0b95122e122d122d122c122c122b122a1229122912281228,0x123a0ba3123912380ba11237123612350b9e123412340b9b1233123212321231,0x12400bae0bae123f0bac123e0bab123d123d0ba9123c0ba70ba6123b0ba5123a,0xbbc0bbb0bbb0bba0bb90bb70bb70bb60bb512420bb40bb30bb20bb112410bb0,0xbcb0bca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc10bc00bbf0bbe0bbd,0xbd80bd70bd60bd60bd512430bd40bd30bd20bd10bd00bcf0bce0bcd0bcc0bcc,0xbe50be40be40be30be30be20be10be00bdf0bde0bdd0bdc0bdb0bda0bd90bd9,0xbf1124812480bef12470bee0bee12460bec12450bea0be90be80be712440be6,0x124d0bfb124c0bf90bf9124b124b0bf70bf7124a0bf50bf50bf30bf30bf21249,0x125412540c0412531253125212520c010c0112511250124f124f0bfd124e124d,0x125b125b125b125a125a12591258125812581257125712561256125512551255,0x1262126012611260125f125e125e125e125e125d125d125d125d125c125c125c,0x1268126712661266126612661266126512641264126412641263126212621262,0xc1f0c1f0c1f0c1e0c1e0c1e0c1d0c1d0c1d0c1d0c1c0c1c0c1c0c1b12671268,0x126e126d126d126d0c250c250c25126c126c126b126a126a1269126912691269,0x127712761275127412731272127112711270127012701270126f126f126e126e,0x127f127f127e127e127d127d127c127c127b127b127b127a1279127912781277,0x128b128a128a1289128812881288128712861285128412831282128112811280,0x1296129512951295129412931292129112911290128f128f128e128d128c128c,0x12a0129f129f129e129e129d129d129c129b129b129b129a1299129912981297,0x12aa12a912a912a812a712a712a612a612a512a412a412a312a212a212a112a1,0xc6b0c6a12b312b212b112b012b012af0c650c650c6412ae12ae12ad12ac12ab,0xac0c750c7412b60c730c720c7212b50c700c6f0c6f0c6e12b412b40c6c0c6b]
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

def localPhase5 : Phase := ⟨329,37,864,32⟩
def refs5 : Array ℕ := #[0xc7600a100a2087f12b700a400a4101000a600a700a7100f00aa00aa00ab00ac,0x12be0c7b0c7b12bd0c7a12bc12bb0c7912ba0c780c7812b90c7712b810120c76,0x10200807101d101d101c0c830c8312c10c810c810c7f0c7f12c012bf12bf0c7d,0x102908121028102810271026080f080f080d1025102510241024102310231021,0x12c2081b102f102f102e102e0819102d0818102c102c102b102a081508150813,0xc8912c70c880c8812c60c8708240c860c861033082012c512c41031103112c3,0xc8e0c8d0c8d0c8d0c8d0c8c0c8c0c8c0c8b0c8b0c8b0c8b0c8a0c8a12c80c89,0x83a0839083808380838083808380836083508350835083508350c8e0c8e0c8e,0x83b083b083b083b083b083b083b083b083b083a083a083a083a083a083a083a,0x83908391038083b083b083b083b083b083b083b083b083b083b083b083b083b,0x103b103b0833103a103a103a103a083608361039103910390839083908390839,0x103f08410841103e083f083f083f103d103d103d103d103c103c103c0831103b,0x104712cb12cb1046104512ca0c8f1043084612c9084610421041104008430843,0xc9812d312d312d212d212d112d112d012cf12ce0c9312cd0c910c9112cc084d,0x105b105b105a086212d90c9e105712d812d71054085d12d60c9b12d512d512d4,0x10651064086d1063086c106210621061106008690869105f0867105e105e12da,0x106b009c087808780876106a106a087410691069087210681068106710671066,0xa800a700a600a500a5056100a400a30560055f00a1087d106d009f009e106c,0x56200b200b100b100b000af00af00ae00ad00ac00ac00ac00ab00aa00aa00a9,0x5690568056705660566056505640564056300b700b700b600b500b400b40562,0x57505740573057305720571057105700570056f056e056e12db056b056b056a,0x57e12dc057d057c057c057b057b057a05790579057805780577057605760575,0x12e612e612e512e512e412e412e312e212e112e112e012df12de12dd12dd057f,0x59312ec0592059205920591059112eb12ea058e058e12e912e812e712e712e7,0x12f512f512f412f412f312f212f212f112f012ef12ee12ee0cb512ed12ed0594,0x12fc12fc12fc0cc412fb12fa12f912f912f812f812f812f712f712f612f612f6,0x13000ccd0ccd0ccd0ccb12ff12ff12fe12fe12fe0cc80cc80cc812fd12fd12fd,0x130113010cd20cd20cd20cd20cd10cd10cd10cd10cd008aa08aa0ccf13001300,0x1306130613061306130513051304130313031303130313031302130113011301,0x130c130b130a130a130a130a1309130913091309130813081308130813071306,0xce313111311131013101310130f130f0ce0130e130e130d130d130d130d130c,0xceb0ceb0ceb13160ce90ce90ce9131513150ce70ce713141314131313121312,0xcf70cf60cf60cf50cf50cf30cf30cf20cf00cf00cef13180ced0ced0ced1317,0xd050d040d030d010d0113190cff0cfe0cfd0cfd0cfc0cfb0cfa0cf90cf90cf8,0xd110d110d100d100d0f0d0e0d0d0d0c0d0b0d0b0d0a0d090d090d070d070d06,0xd1f0d1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d180d170d160d150d140d130d12,0xd2d0d2c0d2b0d2a0d290d280d270d270d260d250d250d240d230d220d210d20,0x131b0d380d380d370d370d360d350d340d330d320d320f900d300d2f0d2f131a,0x13220d450d4413210d421320131f0d3f131e0d3e0d3d131d0d3c131c131c0d3a,0x132a132a132913290d4f132813270d4b0d4b1326132513251324132313230d46,0x1334133313331332133213311330132f132f132e132e132d132d132c132c132b,0x133c133c133b133b133b133a133a133913391338133713361336133513351335,0x13451345134413441344134313421342134113411340133f133f133e133d133d,0x134f134f134e134e134d134d134c134c134b134b134a13491347134813471346,0xd8413551354135413531353135313530d7f135213521351135113511350134f,0xd8d0d8b0d8b135813570d8a1357135613560d870d870d870d850d850d850d84,0x135f135f135f135f135e135e0d91135d135c135b135a135a135913590d8d0d8d,0x1367136613651365136513641364136413631363136213611361136113601360,0x13711370136f136f136e136e136e136d136c136c136b136b136a136913681367,0x1379137913791378137713771376137513751374137413741373137313731372,0x1381138113801380137f137f137e137e137d137d137c137c137b137b137a137a,0x138b138b138a138a138913881388138713871386138613851384138413831382,0xdc90dc91392139213910dc60dc51390138f138f138e138e0dc1138d138d138c,0x13980dd50dd513970dd30dd30dd20dd00dd00dcf139613950dcc139413941393,0x139a0de30de30de20de10de00ddf0dde0ddd0ddc0ddc0ddb0dda13990dd80dd7,0xdef0dee0ded0dec0deb0deb0dea0dea0de90de8139b0de70de60de50de50de4,0xdfe0dfd139f0dfb0dfa0df90df90df70df6139e139d0df40df3139c0df10df0,0xe0d0e0c0e0c0e0a0e090e080e080e0613a00e040ef30e020e010e000e000dff,0xe1c0e1b0e1a0e190e180e180e170e160e150e140e130e120e110e100e0f0e0e,0xe280e270e260e260e250e240e230e220e220e210e200e1f0e1e0e1d0e1d0e1c,0xe340e330e320e320e310e310e300e300e2f0e2e0e2e0e2d0e2c0e2b0e2a0e29,0xe3d0e3d0e3d0e3c0e3b0e3b0e3a0e390e380e380e380e370e360e350e350e35,0x13a313a313a213a213a213a113a113a113a113a10e3f0e3e0e3e0e3f0e3e0e3d,0xe490e490e490e490e490e4913a413a413a413a413a413a40e4513a313a313a3,0xe500e5013a713a613a613a60e4c0e4c0e4c0e4c0e4c0e4b0e4b0e4b13a513a5,0x13af13ae13ae13ad13ad13ad13ac13ab13aa0e5413aa13a913a813a813a80e50,0x13ba13b913b813b713b613b513b413b40e5c13b313b313b213b113b113b013b0,0x13c313c213c213c113c013bf13bf13be13bd13bd13bc13bc13bb13bb13bb13ba,0x13cf13ce13cd13cc13cc13cb13ca13c913c913c813c713c613c513c513c413c4,0x13dc13db13da13d913d813d713d613d613d513d513d413d313d213d113d113d0,0x13e70e910e9113e613e513e413e313e213e113e013e013df13de13dd13dd13dc,0x13f10e9a0e9a0e9913f013f013ef13ee0e9713ed13ed13ec13eb13ea13e913e8,0x13f613f513f513f40a630a630a640a650a660a660e9c0e9c0e9b13f313f313f2,0xa680a670a6711700a640a630a630a620a620a610a600a600a5f0a5f0a5f13f7,0x6ae02f30a7506ad06ac0a710a71117311730a6e0a6d0a6d117211710a6a0a69,0x13fe13fd13fd13fc13fb13fb13fa0ea113f913f80e9d06b106b002f706af06af,0x140a1409140814081407140614051404140414031403140214011401140013ff,0x1415141514141414141314131412141114101410140f140e140d140c140b140b,0x141f141e141d141d141c141c141b141a141a1419141914181417141614161416,0x142a142a1429142814271427142614260ecf1425142514241423142214211420,0x1430142f142f142f142f142d142e142d0ed70ed60ed6142c142c142c0ed4142b,0xe470e471433143314330edb0edb0edb1432143214320eda0eda0eda14311431,0x143514351435143514351435143514350e460e46143414341434143414341434,0xe400edf0e420edf0edf0ede0ede0edd0edd0edd0edd0edd0edd0edd0edc1435,0xe370e380e380e380e3a0e3a0e3a0e3a0ee10ee00e3d0e3d0e3e0e3e0e400e40,0xee60ee60e2e0ee50ee40e310e310ee30e320e320e320ee20ee20ee20e360e37,0xe200e210e210e220ee90e230e230ee80ee80ee70e280e290e290e2a0e2c0e2c,0x14370eee0e140e160e160e180e1814360e190e1a0eed0eec0eeb0eea0e1d0e1f,0xef40e030e030e05143b0e06143a0ef20ef20e0b0e0b0e0d14390e0f14380ef0,0x143f0ef90df50df6143e0df80ef80ef70ef70dfc0dfc0ef6143d0ef5143c0ef4,0xde70f020f010f000eff0efe14420efd14410ded14400efc0efc0df10df10efb,0xf060f050ddc0dde0ddf0de10de10de20f040f040de30f030f030de50de60de6,0x14460f0e0f0e0f0d14450f0b0f0a0dd40f090f090dd60dd714440f080f071443,0x144f144e144e144d144d144c144b144b0f13144a144914480f100f100f0f1447,0x145b145a14591458145714571456145614551454145414531453145214511450,0x146514641464146414631462146114611460145f145f145e145e145d145d145c,0x146f146e146d146d146d146c146c146b146b146a146914691468146714671466,0x1479147814771477147614751475147414731473147214721472147114701470,0x148314821482148114811480147f147f147e147e147d147c147c147b147a147a,0xf520f520f520d86148a1488148914881487148614860f501485148414841484,0x148e148d148d148d0f530f530f530f530d810d81148c0d820d82148b148b148b,0x14971496149514941494149314931493149214921492149114901490148f148e,0x149f149f149e149d149c149b149b149b149a1499149914991498149714971497,0x14a714a714a714a614a514a514a414a314a314a214a214a214a114a114a014a0,0x14b014b014b014af14ae14ad14ac14ab14ab14aa14aa14a914a914a914a814a8,0x14b914b914b914b80f7514b714b614b614b514b514b414b314b214b214b114b1,0x14c30f8114c214c10f8014c014bf14bf0f7e14be14bd0f7b14bc14bb14bb14ba,0x14c90f880f8814c80d4014c70f8714c614c60f8614c50f840f8314c40f8214c3,0xd310f8f0f8f0d330d350f8d0f8d0d370f8c14cb0d390f8b0f8a0d3b14ca0f89,0xd240d250f970d260d270d270f960d290f950f940d2d0f930f920f910d300f90,0xd160d180d190d190d1a14cc0f9c0d1c0f9b0f9a0d1f0f990f980d210d230d23,0xfa20d0b0d0b0d0c0d0c0d0d0fa10fa00f9f0f9e0d110f9d0d130d140d150d15,0xcfc14d114d10cfe14d00fa70fa714cf0fa514ce0d050d060fa30d0714cd0d09,0x14d70fad14d60fab0fab14d514d40fa90fa914d30cf80cf80fa80fa80cfa14d2,0x14de14de14dd14dc14dc14db14db0fb00fb014da14da14d914d90fae14d814d7,0x14e514e414e414e314e314e214e214e214e214e114e114e014e014df14df14df,0x14ec14eb14eb14eb14ea14e914e914e914e914e814e814e814e814e614e714e6,0x14f214f214f114f114f114f114f114f014ef14ef14ee14ee14ed14ec14ec14ec,0xfc60fc60c200cc90cc914f30fc50fc50fc50fc50ccc0ccc0ccc0cce14f214f2,0x14f714f614f614f60fc90fc90fc914f514f514f414f414f40fc70fc70fc70fc7,0x14ff14fe14fe14fd14fc14fc14fb14fb14fa14fa14f914f914f814f814f714f7,0x15081507150615061505150515041504150315031503150215011501150014ff,0x15141513151315121511151115111510150f150e150e150d150c150b150a1509,0x151f151e151e151e151d151c151b151a151a1519151815181517151615151515,0x1528152715271526152615251525152415231523152315221521152112971520,0x1532153115311530152f152f152e152e152d152c152c152b152a152a15291529,0x100a1009153a1539153815371537153610081008100715351535153412ad1533,0xac00ac00ad153d100e00af00af153c100d100c100c00b3153b153b100b100a]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((832:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((768:ℝ)*(Real.pi/2048)) ((832:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((329:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
  · have hR0_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((329:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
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
    · have hR1_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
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
