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
  | 0 => #[0x3f3900,0x403800,0xf000f403901,0x3a003a413902,0x400040413903,0x470047413904,0x5e005d423905,0x650064423906,0x770076433907,0x7e007c433908,0x880086443908,0x8e008c443909,0x95009244390a,0x9d009b45390a,0xa400a145390b,0xb200ae46390c,0xb800b446390d,0xbe00ba46390e,0xc500c147390e,0xcb00c647390f,0xd800d2483910,0xde00d8483911,0xeb00e3493912,0xf600ee4a3913,0xfd00f44a3a14,0x10800ff4b3a15,0x10e01044b3916,0x11401094c3a16,0x11a010f4c3a17,0x12001144c3a18,0x12501194d3a18,0x12b011e4d3a19,0x12f01224e3a19,0x13601284e3a1a,0x14001314f3a1b,0x14b013a503a1c,0x151013f503a1d,0x15b0148513a1e,0x1650151523a1f,0x16b0156523a20,0x16f0159533a20,0x175015e533a21,0x1790162543a21,0x17f0167543a22,0x189016f553a23,0x18f0174553a24,0x1920177563a24,0x19c017e573a25,0x1a20183573a26,0x1a60186583a26,0x1ac018b583a27,0x1b50192593a28,0x1bc0197593a29,0x1bf01995a3a29,0x1c801a05b3a2a,0x1ce01a55b3a2b,0x1d801ad5c3b2c,0x1e101b25d3a2d,0x1e201b45d3b2d,0x1e401b75e3b2d,0x1eb01bb5e3b2e,0x1f401c15f3b2f,0x1fa01c55f3b30,0x1fd01c7603b30]
  | 1 => #[0x20601ce613b31,0x20d01d1613b32,0x20f01d3623b32,0x21601d7623b33,0x21e01dd633b34,0x22701e2643b35,0x23001e8653b36,0x23901ed663b37,0x24001f0663b38,0x24201f2673b38,0x24801f5673b39,0x24b01f6683b39,0x25101f9683b3a,0x25301fb693b3a,0x25a01fd693b3b,0x26302026a3b3c,0x26b02056b3b3d,0x26d02096b3c3d,0x27202086b3b3e,0x273020b6b3c3e,0x275020d6c3c3e,0x27c020f6c3c3f,0x27a020e6b3c3f,0x278020c6a3c3f,0x271020a6a3c3e,0x26f0208693c3e,0x2680206693c3d,0x2660204683c3d,0x2640203673c3d,0x25d0200673c3c,0x25b01fe663c3c,0x25501fc663c3b,0x25201fa653c3b,0x24c01f7653c3a,0x24901f5643c3a,0x24001f0633c39,0x23701eb623c38,0x22e01e6613c37,0x22c01e4603c37,0x22501e0603c36,0x21c01da5f3c35,0x21a01d85e3c35,0x21301d55e3c34,0x21001d25d3c34,0x20a01ce5d3c33,0x20101c85c3c32,0x1f701c25b3c31,0x1f401bf5a3c31,0x1ee01bb5a3c30,0x1eb01b9593c30,0x1e401b4593c2f,0x1db01ad583c2e,0x1d101a6573c2d,0x1cb01a2573c2c,0x1c8019f563c2c,0x1be0198553c2b,0x1b80193553c2a,0x1b50190543c2a,0x1ae018b543c29,0x1a40183533c28,0x19a017b523c27,0x1940176523c26,0x1900173513c26,0x186016b503c25]
  | 2 => #[0x1800166503c24,0x175015d4f3c23,0x16f01584f3c22,0x16b01544e3c22,0x164014f4e3c21,0x15a01464d3c20,0x15301404d3c1f,0x14f013c4c3c1f,0x14901374c3c1e,0x14501334b3c1e,0x13e012d4b3c1d,0x13701284b3c1c,0x12c011e4a3c1b,0x12501184a3c1a,0x1210113493c1a,0x11a010e493c19,0x10e0103483c18,0x10700fd483c17,0xfb00f2473c16,0xf500ec473c15,0xe800e0463c14,0xe100da463c13,0xd400ce453c12,0xcd00c7453c11,0xbf00ba443c10,0xb800b3443c0f,0xb100ad443c0e,0xaa00a5433c0e,0xa2009e433c0d,0x9b0098433c0c,0x940091433c0b,0x8a0088423c0b,0x830080423c0a,0x7b0079423c09,0x740072423c08,0x60005e413c07,0x570056413c06,0x4f004f413c05,0x320032403c04,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3f3c01,0x3f3c02,0x3f3c03,0x3e3c04,0x3e3c05,0x3e3c06,0x1a00183e3c07,0x30002e3e3c08,0x40003e3e3c09,0x4d004b3e3c0a,0x5a00573e3c0b,0x6500623e3c0c,0x70006c3e3c0d,0x62005e3d3c0d,0x7a00763e3c0e,0x8400803e3c0f,0x8e00893e3c10,0x8e00883e3b10,0x9800923e3c11,0xa1009b3e3c12]
  | 3 => #[0xaa00a33e3b13,0xb300ac3e3c14,0xbc00b43e3c15,0xbc00b33e3b15,0xc400bb3e3b16,0xcd00c33e3b17,0xd600cb3e3b18,0xdc00d23f3b18,0xe500d93f3b19,0xed00e03f3b1a,0xf500e73f3b1b,0xfd00ef3f3b1c,0x10b00fb403b1d,0x1130102403b1e,0x11b0109403b1f,0x1270114413b20,0x12f011b413b21,0x1360121413b22,0x142012b423b23,0x14a0132423b24,0x155013c433b25,0x15d0142433b26,0x168014b443b27,0x1700151443b28,0x17b015b453b29,0x1820160453b2a,0x18d0169463b2b,0x194016f463b2c,0x1980172473b2c,0x19f0177473b2d,0x1a90180483b2e,0x1b40188493b2f,0x1bb018d493b30,0x1bd018e4a3a30,0x1c501954a3b31,0x1ce019a4b3a32,0x1d901a24c3a33,0x1e301a94d3a34,0x1ea01ad4d3a35,0x1ec01b04e3a35,0x1f601b74f3a36,0x1f901b9503a36,0x20001bd503a37,0x20a01c4513a38,0x20c01c6523a38,0x21401ca523a39,0x21601cc533a39,0x22001d2543a3a,0x22901d8553a3b,0x22c01da563a3b,0x23501df573a3c,0x23701e1583a3c,0x23e01e4583a3d,0x23f01e359393d,0x24101e6593a3d,0x24201e55a393d,0x24b01e95b393e,0x24d01eb5c393e,0x24f01ed5d393e,0x25601ef5d393f,0x25801f15e393f,0x25b01f35f393f,0x25d01f460393f,0x25f01f661393f]
  | 4 => #[0x26101f762393f,0x26001f462383f,0x26201f563383f,0x25b01f363383e,0x25e01f464383e,0x25701f264383d,0x25101ef64383c,0x24a01ec64383b,0x24d01ee65383b,0x24501e865373a,0x24601eb65383a,0x24401ea64383a,0x24201e764373a,0x23c01e4643739,0x23501e1643738,0x22f01de643737,0x22901db643736,0x22601d9633736,0x22001d6633735,0x21a01d3633734,0x21101ce623733,0x20a01cb623732,0x20801c8613732,0x20201c5613731,0x20001c3613631,0x1fa01bf613630,0x1f101b960362f,0x1eb01b660362e,0x1e201b05f362d,0x1d901aa5e362c,0x1d301a65e362b,0x1ca019f5d362a,0x1c4019b5d3629,0x1c101995c3629,0x1bb01955c3628,0x1b2018e5b3627,0x1ac01895b3626,0x1a801875a3626,0x1a201825a3625,0x1a201815a3525,0x198017a593524,0x18f0172583523,0x189016e583522,0x1800166573521,0x17a0162573520,0x176015e563520,0x170015a56351f,0x167015255351e,0x15d014a54351d,0x153014153351c,0x14d013d53351b,0x144013452351a,0x13e012f523519,0x139012a513419,0x1340126513518,0x12f0122503518,0x129011d503417,0x11f01134f3416,0x114010a4e3415,0x10e01054e3414,0x10400fb4d3413,0xfe00f64d3412,0xf900f14c3412,0xf300ec4c3411]
  | 5 => #[0xee00e74b3411,0xe800e24b3410,0xdc00d74a340f,0xd000cc49340e,0xcb00c649340d,0xbe00bb48340c,0xbe00ba48330c,0xb200ae47340b,0xac00a947340a,0xa400a146330a,0x9e009c463309,0x990097463308,0x90008e453308,0x81007f443307,0x7b007a443306,0x6a006a433305,0x650064433304,0x570057423304,0x520051423303,0x3a003a413302,0x380038413301,0xf000f403301,0x403300,0x3f3300,0x3f3200,0x3e3301,0x3d3301,0x3d3202,0x3d3203,0x3c3203,0x3c3204,0x3b3205,0x3a3206,0x3a3207,0x393208,0x383209,0x38320a,0x37320a,0x37320b,0x37320c,0x36320c,0x36320d,0x35310d,0x35310e,0x34310f,0x343110,0x333111,0x333112,0x323112,0x323113,0x323114,0x313114,0x313115,0x313116,0x303117,0x13000b303018,0x2100182f3119,0x4100352f301a,0x2300192e301a,0x4500392e301b,0x5c004e2e301c,0x4a003d2d301c,0x6000522d301d,0x7300632d301e]
  | 6 => #[0x7700662c301f,0x8700752c3020,0x9600822c3021,0xa3008f2c3022,0x9a00852b3022,0xa700922b3023,0xb4009d2b3024,0xb2009b2b2f24,0xbf00a62b2f25,0xc300a92a2f26,0xcf00b32a2f27,0xda00bd2a2f28,0xe500c62a2f29,0xf000cf2a2f2a,0xfa00d82a2f2b,0x10500e12a2f2c,0x10300de2a2e2c,0x10d00e62a2e2d,0x11700ee2a2e2e,0x12100f62a2e2f,0x12a00fe2a2e30,0x13401052a2e31,0x13d010c2a2e32,0x14601132a2e33,0x14401112a2d33,0x152011c2b2d34,0x15b01222b2d35,0x16401282b2d36,0x168012c2c2d36,0x17101322c2d37,0x17a01382c2d38,0x17e013c2d2d38,0x18601422d2d39,0x184013e2d2c39,0x18c01442d2c3a,0x19001472e2c3a,0x199014d2e2c3b,0x19d01502f2c3b,0x1a501552f2c3c,0x1a90158302c3c,0x1ac015b312c3c,0x1b40160312c3d,0x1b2015c312b3d,0x1b6015f322b3d,0x1b90162332b3d,0x1c10166332b3e,0x1c40169342b3e,0x1c8016c352b3e,0x1d30172362b3f,0x1d40171372a3f,0x1d70174382a3f,0x1db0176392a3f,0x1de01783a2a3f,0x1e1017b3b2a3f,0x1df01773b293f,0x1e4017d3c2a3f,0x1e201793c293f,0x1e5017b3d293f,0x1e8017e3e293f,0x1e4017d3f293e,0x1e8017f40293e,0x1ea018141293e,0x1e8017d41283e,0x1e1017a41283d]
  | 7 => #[0x1e4017c42283d,0x1e7017d43283d,0x1e0017b43283c,0x1e3017d44283c,0x1e5017e45283c,0x1e3017a45273c,0x1df017c45283b,0x1df017946273b,0x1db017947273a,0x1d80178482739,0x1d40177492738,0x1cd0174492737,0x1ce01724a2637,0x1c8016f4a2636,0x1c4016f4b2635,0x1be016c4b2634,0x1c1016e4c2634,0x1ba016b4c2633,0x1b801674c2533,0x1b201644c2532,0x1ac01614c2531,0x1af01644d2531,0x1a801614d2530,0x1a2015e4d252f,0x19c015b4d252e,0x19701574e242d,0x199015a4e252d,0x19301574e252c,0x19101544e242c,0x18b01514e242b,0x185014d4e242a,0x17f014a4e2429,0x17901474e2428,0x17301434e2427,0x16d01404e2426,0x167013c4e2425,0x165013a4e2325,0x15f01364e2324,0x15901324e2323,0x154012f4e2322,0x14a01284d2321,0x14401244d2320,0x13e01204d231f,0x137011a4d221e,0x13101164d221d,0x127010e4c221c,0x122010a4c221b,0x11c01064c221a,0x11601024c2219,0x10c00f94b2218,0x10600f54b2217,0x10500f44b2117,0x10000ef4b2116,0xf500e64a2115,0xef00e24a2114,0xe400d8492113,0xdf00d4492112,0xd900cf492111,0xce00c5482110,0xc800c048210f,0xc800c048200f,0xbc00b447200e,0xb600b047200d,0xb100ac47200c]
  | 8 => #[0xa900a446200c,0xa4009f46200b,0x96009345200a,0x91008e452009,0x820080442008,0x7d007b442007,0x7d007b441f07,0x6d006b431f06,0x680067431f05,0x550054421f04,0x500050421f03,0x3e003e411f03,0x390038411f02,0x380038411f01,0xe000e401f01,0x401f00,0x3f1f00,0x3f1e00,0x3e1e00,0x3e1e01,0x3d1e02,0x3c1e03,0x3c1e04,0x3b1e04,0x3b1e05,0x3a1e06,0x3a1e07,0x391e07,0x391d08,0x381d08,0x381d09,0x371d0a,0x361d0b,0x361d0c,0x351d0d,0x341d0e,0x341d0f,0x331d0f,0x331c10,0x321c11,0x311c12,0x301c13,0x301c14,0x2f1c15,0x2e1c16,0x2e1c17,0x2d1c17,0x2d1b17,0x2c1b18,0x2c1b19,0x2b1b1a,0x2a1b1b,0x2a1b1c,0x291b1c,0x291b1d,0x281b1e,0x271b1f,0x271a1f,0x271a20,0x261a20,0x261a21,0x251a21,0x251a22,0x251a23]
  | 9 => #[0x241a23,0x241a24,0x231a24,0x231a25,0x221a25,0x221926,0x211927,0x211928,0x201928,0x201929,0x1f192a,0x3e001f1f192b,0x1e00081e192b,0x4600241e192c,0x1500041d182c,0x4300201d182d,0x4b00261c182e,0x6300381c182f,0x53002b1b182f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x610034191831,0x57002c191731,0x6d003c191732,0x80004b191733,0x730040181733,0x86004e181734,0x790044171734,0x83004a171635,0x8b0051171735,0x910055161736,0x89004d161636,0x990059161637,0x8e0050151637,0x9e005c151638,0x940053141638,0xa3005e141639,0x9b0057141539,0x91004e131539,0xa1005913153a,0xaf006313153b,0xa6005c12153b,0xb4006612153c,0xac005e12143c,0xba006712143d,0xc7006f12143e,0xc6006d13133e,0xd2007413133f,0xd1007114123f,0xda007a14133f,0xd9007715123f,0xe0007c16123f,0xd8007316113f,0xdf007817113f,0xe5007d18113f,0xe2007c19113e,0xda007319103e,0xe000781a103e,0xe7007d1b103e,0xdd00771b103d,0xdc00731c0f3d,0xe4007c1c103d,0xe200781d0f3d]
  | 10 => #[0xd900731d0f3c,0xdf00771e0f3c,0xe6007c1f0f3c,0xdd00771f0f3b,0xe3007c200f3b,0xdb0073200e3b,0xe20077210e3b,0xd90072210e3a,0xdf0077220e3a,0xd60072220e39,0xdd0077230e39,0xdb0077240e38,0xd90077250e37,0xd1006e250d37,0xd80073260d37,0xcf006e260d36,0xd60073270d36,0xd40073280d35,0xc30066280c34,0xd20074290d34,0xc9006c2a0c33,0xd100702b0c33,0xc8006c2b0c32,0xbf00682b0c31,0xc7006d2c0c31,0xc6006e2d0c30,0xbe00662e0b2f,0xbd00672f0b2e,0xbd0069300b2d,0xb50065300b2c,0xbc006a310b2c,0xb40066310b2b,0xbc006b320b2b,0xb40068320b2a,0xad005f320a2a,0xae0061330a29,0xae0063340a28,0xa6005f340a27,0xa70061350a26,0x980055350925,0xa80063360a25,0xa00060360a24,0xa3005d370924,0x9b005a370923,0x940056370922,0x950059380921,0x8e0055380920,0x98005c390920,0x90005939091f,0x8a005039081f,0x8d00543a081e,0x8600503a081d,0x7e004d3a081c,0x8900543b081c,0x8200513b081b,0x7a004d3b081a,0x80004d3c071a,0x7e00523c0819,0x77004e3c0818,0x6a00433c0717,0x77004c3d0717,0x7000493d0716,0x6900453d0715,0x6100413d0714]
  | 11 => #[0x6800483e0713,0x6100453e0712,0x5d003e3e0612,0x56003a3e0611,0x4e00363e0610,0x5800403f060f,0x51003c3f060e,0x4a00383f060d,0x4300333f060c,0x3b002e3f060b,0x3200273f060a,0x2f00233f050a,0x25001b3f0509,0x1900113f0508,0x3b0031400508,0x35002d400507,0x2f0029400506,0x280024400505,0x20001d400404,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3f0400,0x3f0401,0x3f0302,0x3f0303,0x3e0304,0x3e0305,0x3e0306,0x3e0307,0x3d0207,0x3d0308,0x3d0309,0x3d020a,0x3c020a,0x3c020b,0x3c020c,0x3b020d,0x3b020e,0x3b020f,0x3a010f,0x3a0110,0x3a0111,0x390112,0x390113,0x380114,0x380015,0x370115,0x370116,0x370017,0x360017,0x360018,0x360019,0x350019,0x35001a,0x34001b,0x34001c,0x33001c,0x33001d,0x33001e,0x32001e,0x32001f,0x31001f]
  | 12 => #[0x310020,0x300021,0x300022,0x2f0022,0x2e0023,0x2e0024,0x2d0025,0x2c0025,0x2c0026,0x2c0027,0x2b0027,0x2b0028,0x2a0028,0x2a0029,0x290029,0x29002a,0x28002a,0x28002b,0x27002b,0x27002c,0x26002d,0x25002d,0x25002e,0x24002f,0x23002f,0x230030,0x220031,0x210031,0x210032,0x200033,0x1f0033,0x1f0034,0x1e0034,0x1e0035,0x1d0035,0x1c0036,0x1b0037,0x1a0038,0x190038,0x190039,0x180039,0x18003a,0x17003a,0x16003b,0x15003b,0x15003c,0x14003c,0x13003c,0x13013d,0x12003d,0x12013d,0x12013e,0x11013e,0x10013e,0x10023e,0x10023f,0x10033f,0x10043f,0x10043e,0x10053e,0x10053d,0x11053d,0x11063d,0x11063c]
  | 13 => #[0x12063c,0x12063b,0x13063b,0x13063a,0x13073a,0x140739,0x140738,0x150738,0x150737,0x150837,0x160736,0x160836,0x160835,0x170835,0x170834,0x180834,0x180833,0x180933,0x190932,0x190931,0x1a0931,0x1a0930,0x1b0930,0x1b0a2f,0x1c092e,0x1c0a2e,0x1c0a2d,0x1d0a2d,0x1d0a2c,0x1e0a2c,0x1e0a2b,0x1f0a2a,0x1f0b2a,0x1f0b29,0x200b29,0x200b28,0x210b27,0x220b27,0x220b26,0x230b25,0x240b25,0x240b24,0x240c24,0x250c23,0x260c22,0x260c21,0x270c21,0x280c20,0x280c1f,0x290d1e,0x2a0d1e,0x2a0c1d,0x2a0d1c,0x2b0d1c,0x2c0d1b,0x2c0d1a,0x2d0d19,0x2e0d19,0x2e0d18,0x2f0e17,0x300e16,0x300e15,0x310e15,0x310e14]
  | 14 => #[0x320e14,0x320e13,0x330e12,0x340e11,0x340e10,0x350f10,0x350f0f,0x360f0e,0x360f0d,0x370f0c,0x380f0c,0x380f0b,0x380f0a,0x39100a,0x391009,0x3a0f08,0x3a1008,0x3b1007,0x3b1006,0x3c1005,0x3c1004,0x3d1003,0x3d1102,0x3e1101,0x3f1100,0x401100,0xd000c401101,0x380038411102,0x3c003b411103,0x410040411104,0x410040411204,0x580056421205,0x5c005a421206,0x62005f421207,0x73006f431208,0x780073431209,0x7d007743120a,0x88008244130a,0x8d008644130b,0x91008944120c,0x92008a44130c,0x97008e44130d,0xa5009a45130e,0xaa009e45130f,0xaf00a2451310,0xb500a5451311,0xbb00ab451412,0xc200b1461412,0xc700b5461413,0xcd00b8461414,0xd200bc461415,0xd700bf461416,0xdd00c3461417,0xe200c6461418,0xe800c9461419,0xe900cc461519,0xef00cf46151a,0xf500d246151b,0xfa00d646151c,0x10000d946151d,0x10600db46151e,0x10b00de46151f,0x11100e1461520,0x11900e8461621]
  | 15 => #[0x11e00eb461622,0x12400ed461623,0x12a00f0461624,0x12c00ef451625,0x13400f6451726,0x13700f4451627,0x13a00f9451727,0x13f00fb451728,0x14500fe451729,0x14100fb441729,0x14700fd44172a,0x14d00ff44172b,0x14900fd43172b,0x14c010243182b,0x152010443182c,0x158010743182d,0x154010442182d,0x15a010642182e,0x161010942182f,0x15d010641182f,0x1630108411830,0x169010a411831,0x169010e401931,0x16f0110401932,0x16b010e3f1932,0x17101103f1933,0x17801123f1934,0x17401103e1934,0x17a01123e1935,0x176010f3d1935,0x18001183d1a36,0x17c01153c1a36,0x18201173c1a37,0x17e01153b1a37,0x18501173b1a38,0x18101153a1a38,0x18801173a1a39,0x1840115391a39,0x18a011b381b3a,0x1860118371b3a,0x18d011b371b3b,0x1890119361b3b,0x18c0119351b3c,0x1890116341b3c,0x18c011c341c3c,0x193011f341c3d,0x18f011c331c3d,0x18b011a321c3d,0x193011d321c3e,0x18f011a311c3e,0x18b0118301c3e,0x18701152f1c3e,0x18b011b2f1d3e,0x192011e2f1d3f,0x18e011b2e1d3f,0x18a01192d1d3f,0x18601162c1d3f,0x18201132b1d3f,0x18601192b1e3f,0x18201162a1e3f,0x17e0113291e3f,0x17a0110281e3f,0x176010d271e3f,0x1790112271f3f]
  | 16 => #[0x175010f261f3f,0x16d010b261f3e,0x1680107251f3e,0x1640104241f3e,0x15c00ff241f3d,0x15f010424203d,0x15b010023203d,0x15200fb23203c,0x14d00f722203c,0x14400f222203b,0x13f00ee21203b,0x14300f221213b,0x13900ec21213a,0x13000e6212139,0x12b00e2202139,0x12100db202138,0x12400df202238,0x11a00d8202237,0x11000d1202236,0x10600ca202235,0xfb00c2202234,0xf400be202333,0xe800b5202332,0xdd00ac202331,0xd100a2202330,0xd800a9212330,0xcc00a021232f,0xc0009521232e,0xc3009921242e,0xb6008f21242d,0xa9008321242c,0xb1008b22242c,0xa4008022242b,0x95007322242a,0x90006f232429,0x7f0061232428,0x830065232528,0x7e0061242527,0x67004c242426,0x6b0051242526,0x66004c252525,0x4f0038252524,0x480033262523,0x230013262522,0x140008272521,0x272520,0x28261f,0x29261e,0x29261d,0x2a261c,0x2a261b,0x2b261a,0x2c2619,0x2c2618,0x2c2718,0x2d2717,0x2e2717,0x2e2716,0x2e2715,0x2f2715,0x302714,0x302713,0x312712,0x322711]
  | 17 => #[0x322710,0x33280f,0x34280f,0x34270e,0x34280d,0x35280d,0x36280c,0x36280b,0x37280a,0x382809,0x382808,0x392807,0x3a2807,0x3a2806,0x3a2905,0x3b2905,0x3c2904,0x3c2903,0x3d2902,0x3e2901,0x3e2900,0x3f2900,0x402900,0xf000e402901,0x380038412901,0x390039412a02,0x510051422a03,0x510051422903,0x560056422a04,0x690068432a05,0x750074442a05,0x7a0079442a06,0x890087452a07,0x970095462a08,0x9c009a462a09,0xaa00a7472a0a,0xaf00ab472a0b,0xb600b3482a0b,0xbc00b8482b0c,0xc800c3492b0d,0xcd00c8492b0e,0xd400ce4a2b0e,0xd900d34a2b0f,0xdf00d94b2b0f,0xe400dd4b2b10,0xef00e74c2b11,0xf500ec4c2b12,0x10000f64d2b13,0x10a00ff4e2b14,0x11001034e2b15,0x11401084f2b15,0x11a010d4f2b16,0x11a010d4f2c16,0x1250116502c17,0x12a011b502c18,0x1340123512c19,0x13a0128512c1a,0x13e012c522c1a,0x1440130522c1b,0x14d0138532c1c,0x153013c532c1d,0x15c0144542c1e,0x1620148542c1f,0x166014b552c1f]
  | 18 => #[0x16c014f552c20,0x16c0151552d20,0x1760158562d21,0x17b015c562d22,0x1810160562d23,0x1850163572d23,0x18b0167572d24,0x194016e582d25,0x19a0172582d26,0x19f0175582d27,0x1a30178592d27,0x1a9017c592d28,0x1ae017f592d29,0x1b301845a2e29,0x1b901885a2e2a,0x1bf018b5a2e2b,0x1c801915b2e2c,0x1ce01945b2e2d,0x1d401985b2e2e,0x1d6019a5c2e2e,0x1dd019d5c2e2f,0x1e301a05c2e30,0x1ea01a65c2f31,0x1f001a95c2f32,0x1f901ae5d2f33,0x1ff01b15d2f34,0x20501b35d2f35,0x20c01b65d2f36,0x21201b85d2f37,0x21401bc5d3037,0x21a01be5d3038,0x21701bd5c3038,0x21e01bf5c3039,0x22401c25c303a,0x22a01c45c303b,0x22801c25b303b,0x23001c95b313c,0x22e01c55b303c,0x22e01c75a313c,0x23401c95a313d,0x23201c859313d,0x23801ca59313e,0x23601c958313e,0x23401c757313e,0x23c01cd57323f,0x23a01cc56323f,0x23701ca55323f,0x23501c954323f,0x23301c753323f,0x23001c652323f,0x23201c952333f,0x23001c851333f,0x22e01c451323f,0x22d01c650333f,0x22401c14f333e,0x22101bf4e333e,0x21f01bd4d333e,0x21501b84c333d,0x21201b64b333d,0x21401ba4b343d,0x20a01b44a343c,0x20901b14a333c,0x20801b249343c,0x1fe01ac48343b]
  | 19 => #[0x1fb01aa47343b,0x1f401a647343a,0x1f101a446343a,0x1e7019d453439,0x1dd0196443438,0x1dc0197433538,0x1d40192433537,0x1d0018d423437,0x1ca018b423536,0x1bf0183413535,0x1b5017c403534,0x1ad0177403533,0x1a901733f3533,0x1a2016e3f3532,0x19e016b3e3532,0x19601653e3531,0x18f01603e3530,0x18b015c3d3530,0x18301573d352f,0x179014f3c362e,0x17101493c362d,0x16d01453b362d,0x165013f3b362c,0x15d01393b362b,0x15501333b362a,0x14801283a3629,0x14001213a3628,0x137011b3a3627,0x1330116393627,0x12a010f393626,0x1220108393625,0x1190101393624,0x11100fa393623,0x10200ed383622,0x10300ee383722,0xfa00e6383721,0xf100de383720,0xe800d638371f,0xdf00ce38371e,0xd500c638371d,0xcc00bd38371c,0xc200b438371b,0xb800ab38371a,0xad00a2383719,0xa30098383718,0x98008e383717,0x8c0083383716,0x800077383715,0x7f0077393714,0x72006b393713,0x66005f393812,0x560050393711,0x450040393810,0x4800433a380f,0x3400303a380e,0x12000e3a380d,0x3a380c,0x3a380b,0x3b380b,0x3b380a,0x3b3809,0x3b3808,0x3c3808,0x3c3807]
  | 20 => #[0x3c3806,0x3d3805,0x3d3804,0x3d3803,0x3e3802,0x3e3801,0x3f3801,0x3f3800,0x403b00,0x3a003a413c02,0x400040413c03,0x480047413c04,0x5e005e423c05,0x650064423c06,0x780076433c07,0x7e007d433c08,0x880087443c08,0x8f008d443c09,0x950093443c0a,0x9e009b453c0a,0xa400a1453c0b,0xb200af463c0c,0xb900b5463c0d,0xbf00bb463c0e,0xc600c2473c0e,0xcc00c8473c0f,0xd900d4483c10,0xe000d9483c11,0xec00e5493c12,0xf700f04a3c13,0xfe00f64a3c14,0x10901004b3c15,0x11001064b3c16,0x114010b4c3c16,0x11b01104c3c17,0x126011a4d3c18,0x12c011f4d3c19,0x13001244e3c19,0x13701294e3c1a,0x14101334f3c1b,0x14c013d503d1c,0x1530142503d1d,0x1560145513c1d,0x15c014a513c1e,0x161014f523d1e,0x1670154523d1f,0x170015b533c20,0x171015c533d20,0x1770161533d21,0x17b0165543d21,0x181016a543d22,0x185016d553d22,0x18b0172553d23,0x195017a563d24,0x19e0182573d25,0x1a8018a583d26,0x1ae018f583d27,0x1b10192593d27,0x1b80196593d28,0x1c1019e5a3d29,0x1c401a05b3d29,0x1cb01a55b3d2a,0x1d401ac5c3d2b,0x1da01b15c3d2c]
  | 21 => #[0x1dd01b35d3d2c,0x1e401b75d3d2d,0x1e601ba5e3d2d,0x1f001c15f3d2e,0x1f601c55f3d2f,0x1f901c7603d2f,0x1ff01cb603d30,0x20201cd613d30,0x20801d1613d31,0x21101d8623d32,0x21a01de633d33,0x22301e3643d34,0x22c01e9653d35,0x23501ee663d36,0x23c01f2663d37,0x23e01f3673d37,0x24501f7673d38,0x24701f9683d38,0x24d01fc683d39,0x25001fd693d39,0x2560200693d3a,0x25802026a3d3a,0x26002086a3e3b,0x26102066b3d3b,0x269020c6b3e3c,0x26802096b3d3c,0x26b020e6c3e3c,0x27202106c3e3d,0x270020d6c3d3d,0x27a02146d3e3e,0x28102176d3e3f,0x27f02156c3e3f,0x27802136c3e3e,0x27602116b3e3e,0x26d020d6a3e3d,0x26b020c693e3d,0x2650209693e3c,0x2620207683e3c,0x25c0204683e3b,0x25a0203673e3b,0x2530200673e3a,0x25101fe663e3a,0x24801f9653e39,0x24501f7643e39,0x23f01f4643e38,0x23c01f2633e38,0x23601ee633e37,0x23301ec623e37,0x22d01e9623e36,0x22a01e7613e36,0x22401e3613e35,0x22101e1603e35,0x21801db5f3e34,0x21101d75f3e33,0x20f01d55e3e33,0x20801d15e3e32,0x20501ce5d3e32,0x1ff01ca5d3e31,0x1fc01c85c3e31,0x1f501c45c3e30,0x1f301c15b3e30,0x1ec01bd5b3e2f,0x1e901ba5a3e2f,0x1e301b65a3e2e]
  | 22 => #[0x1e001b3593e2e,0x1d901af593e2d,0x1d001a7583e2c,0x1c601a0573e2b,0x1bd0199563e2a,0x1b30191553e29,0x1ac018c553e28,0x1a90189543e28,0x1a20184543e27,0x19e0180533d27,0x199017c533e26,0x1950179523e26,0x18e0172523d25,0x187016d523d24,0x185016b513e24,0x17e0166513e23,0x17a0161503d23,0x173015c503d22,0x170015a4f3e22,0x16a01544f3e21,0x162014e4f3d20,0x15e014a4e3d20,0x15801454e3d1f,0x15401414d3d1f,0x14d013c4d3d1e,0x14301324c3d1d,0x13c012d4c3d1c,0x13101234b3d1b,0x12a011d4b3d1a,0x12601194a3d1a,0x11f01134a3d19,0x1140108493d18,0x10d0102493d17,0x10100f8483d16,0xfa00f2483d15,0xf500ec473d15,0xee00e6473d14,0xe700e0473d13,0xe200da463d13,0xdb00d4463d12,0xd400ce463d11,0xce00c8453d11,0xc700c1453d10,0xc000bb453d0f,0xb900b4443d0f,0xb100ad443d0e,0xaa00a7443d0d,0x9b0098433d0c,0x940091433d0b,0x8d008a433d0a,0x7b0079423d09,0x740072423d08,0x6c006b423d07,0x580057413d06,0x50004f413d05,0x480047413d04,0x280027403d03,0x1c001c403d02,0x100010403d01,0x403d00,0x3f3d00,0x3f3d01,0x3f3d02,0x3f3d03]
  | 23 => #[0x3e3d04,0x3e3d05,0x1a00193e3d07,0x40003e3e3d09,0x4e004b3e3d0a,0x7900743d3c0f,0xaa00a33e3c13,0xc500bc3e3c16,0xce00c43e3c17,0xd600cc3e3c18,0xdd00d23f3c18,0xe500da3f3c19,0xee00e13f3c1a,0xf600e83f3c1b,0xfe00f03f3c1c,0x10c00fc403c1d,0x1140103403c1e,0x11b010a403c1f,0x1230111403c20,0x1280115413c20,0x130011c413c21,0x1370122413c22,0x143012d423c23,0x14b0133423c24,0x1520139423c25,0x15e0143433c26,0x1be01904a3b30,0x1c801974b3b31,0x1d0019c4b3b32,0x1da01a44c3b33,0x1e401ab4d3b34,0x1ee01b24e3b35,0x20301c0513a37,0x24301e85a3a3d,0x25e01f261383f,0x25901f365383d,0x25301f165383c,0x25101ed65373c,0x24b01eb65373b,0x23e01e6653739,0x23801e3653738,0x23101e0653737,0x22101d5643635,0x21b01d2643634,0x21801d1633634,0x21201cd633633,0x20c01ca633632,0x20901c8623632,0x20301c5623631,0x1fd01c1623630,0x1f401bc61362f,0x1e501b260362d,0x1e401b060352d,0x1dc01ac5f362c,0x1d501a65f352b,0x1d201a45e352b,0x1cc01a05e352a,0x1c6019c5e3529,0x1c3019a5d3529,0x1bd01965d3528,0x1b4018f5c3527,0x1ae018b5c3526,0x1ab01885b3526,0x1a501845b3525]
  | 24 => #[0x19c017d5a3524,0x1920175593523,0x1920174593423,0x183016a583521,0x17f0165573421,0x1790161573420,0x170015956341f,0x16a015456341e,0x160014c55341d,0x157014454341c,0x151014054341b,0x14d013c53341b,0x147013753341a,0x13d012e523419,0x1330126513418,0x1230117503316,0x118010e4f3315,0x10e01044e3314,0x10801004e3313,0xfe00f64d3312,0xf800f14c3312,0xf300ec4c3311,0xe800e14b3310,0xe200dc4b330f,0xdc00d64a330f,0xd600d14a330e,0xcb00c649330d,0xc500c149330c,0xb900b548330b,0xac00a947330a,0x9e009c463209,0x990097463208,0x90008e453208,0x8a0089453207,0x7b007a443206,0x6a0069433205,0x650064433204,0x570057423204,0x520051423203,0x3a003a413202,0x380038413201,0x403200,0x3f3100,0x3e3101,0x3d3102,0x3d3103,0x3c3103,0x3c3104,0x3b3105,0x3a3106,0x3a3107,0x393108,0x383109,0x38310a,0x37310a,0x37300b,0x37310c,0x36310c,0x36300d,0x35300d,0x35300e,0x35300f,0x343010,0x333011]
  | 25 => #[0x333012,0x323013,0x323014,0x313015,0x312f15,0x313016,0x303017,0x302f17,0x60001302f18,0x14000b2f2f19,0x3e00322f2f1a,0x4200362e2f1b,0x5a004c2e2f1c,0x6d005d2e2f1d,0x7100602d2f1e,0x8100702d2f1f,0x7f006d2d2e1f,0x8500722c2f20,0x9400802c2f21,0x92007e2c2e21,0x9f008a2c2e22,0xa3008d2b2e23,0xb000992b2e24,0xbd00a42b2e25,0xc900ae2b2e26,0xcd00b12a2e27,0xd800bb2a2e28,0xd600b82a2d28,0xe300c42a2e29,0xec00cb2a2d2a,0xf700d32a2d2b,0x10100dc2a2d2c,0x10b00e42a2d2d,0x11500ec2a2d2e,0x11f00f42a2d2f,0x12800fb2a2d30,0x12600f82a2c30,0x13001002a2c31,0x13901072a2c32,0x142010e2a2c33,0x14b01142a2c34,0x15001192b2c34,0x159011f2b2c35,0x16201252b2c36,0x16401262c2b36,0x16d012c2c2b37,0x17501322c2b38,0x17901362d2b38,0x182013b2d2b39,0x18e01442e2b3a,0x18c01412e2a3a,0x19a014c2f2b3b,0x19801492f2a3b,0x1a40151302a3c,0x1a80154312a3c,0x1b00158312a3d,0x1b3015b322a3d,0x1b4015a33293d,0x1bc015f33293e,0x1c0016134293e,0x1c3016435293e,0x1cb016835293f,0x1ce016b36293f,0x1cf016937283f]
  | 26 => #[0x1d2016d37293f,0x1d2016b38283f,0x1d6016e39283f,0x1d901703a283f,0x1dc01723b283f,0x1e001753c283f,0x1dd01703c273f,0x1e001723d273f,0x1e401753e273f,0x1e001743f273e,0x1e3017640273e,0x1e6017841273e,0x1e3017341263e,0x1df017342263d,0x1e2017443263d,0x1db017243263c,0x1de017444263c,0x1e1017645263c,0x1df017145253c,0x1da017345263b,0x1dd017546263b,0x1db017046253b,0x1d4016e46253a,0x1d7017047253a,0x1d3016f482539,0x1ca0168482438,0x1d0016e492538,0x1c70167492437,0x1ca01694a2437,0x1c301674a2436,0x1c001664b2435,0x1ba01644b2434,0x1b601634c2433,0x1b4015f4c2333,0x1ae015d4c2332,0x1ab015c4d2331,0x1a501594d2330,0x19f01574d232f,0x19c01564e232e,0x19401504e222d,0x18e014d4e222c,0x188014a4e222b,0x18201474e222a,0x17c01444e2229,0x17601414e2228,0x16e013b4e2127,0x16801384e2126,0x16301344e2125,0x15d01314e2124,0x157012e4e2123,0x151012a4e2122,0x14b01274e2121,0x14a01244e2021,0x140011d4d2020,0x13b011a4d201f,0x13501164d201e,0x12f01124d201d,0x12a010f4d201c,0x12001074c201b,0x11a01034c201a,0x11400fd4c1f19,0x10900f54b1f18,0x10400f14b1f17,0xfe00ed4b1f16]
  | 27 => #[0xf900e94b1f15,0xf300e44a1f15,0xee00e04a1f14,0xe900dc4a1f13,0xde00d2491f12,0xdd00d1491e12,0xd800cd491e11,0xcc00c2481e10,0xc700be481e0f,0xc100ba481e0e,0xbb00b3471e0e,0xb500af471e0d,0xb000aa471e0c,0xa900a3461e0c,0xa3009e461e0b,0x960092451e0a,0x950091451d0a,0x90008d451d09,0x82007f441d08,0x7d007a441d07,0x6c006b431d06,0x670066431d05,0x550054421d04,0x500050421d03,0x3e003d411d03,0x390038411d02,0x380038411c01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3d1c03,0x3c1c04,0x3b1c04,0x3b1b05,0x3b1b06,0x3a1b07,0x391b07,0x391b08,0x381b09,0x371b0a,0x371b0b,0x361b0c,0x351b0d,0x351a0d,0x341a0e,0x341a0f,0x331a0f,0x331a10,0x321a11,0x311a12,0x311912,0x301a13,0x301a14,0x2f1915,0x2e1916,0x2e1917,0x2d1917,0x2c1918,0x2c1919,0x2b191a,0x2b181a]
  | 28 => #[0x2a181b,0x2a181c,0x29181c,0x29181d,0x28181e,0x27181f,0x271820,0x261820,0x261821,0x251721,0x251722,0x251723,0x241723,0x241724,0x231724,0x231725,0x221725,0x221726,0x211727,0x211728,0x201628,0x201629,0x1f162a,0x1f162b,0x1e162b,0x1500041e162c,0x1d152c,0x25000b1d162d,0x1900051c152e,0x44001e1c152f,0x28000c1b152f,0x4b00221b1530,0x3300121a1530,0x5200271a1531,0x3d0017191531,0x2a000c191431,0x4d0021191432,0x650032191433,0x540025181433,0x6a0035181434,0x5b0029171434,0x700038171435,0x76003c161436,0x6b0032161336,0x7e0040161337,0x710036151337,0x830042151338,0x770039141338,0x890045141339,0x99005014133a,0x8f004714123a,0x84003f13123a,0x94004a13123b,0xa3005313123c,0x99004a13113c,0xa7005313113d,0xb4005b13113e,0xaa005213103e,0xb3005814103e,0xbf005f14103f,0xc7006515103f,0xbd005b150f3f,0xc50061160f3f,0xc3005c170e3f]
  | 29 => #[0xcd0066170f3f,0xca0061180e3f,0xd20066190e3f,0xc70061190e3e,0xbd0057190d3e,0xc4005c1a0d3e,0xcc00611b0d3e,0xc900601c0d3d,0xd000651d0d3d,0xbc00561d0c3c,0xc4005b1e0c3c,0xcb005f1f0c3c,0xc1005b1f0c3b,0xc9005f200c3b,0xbe0055200b3b,0xc6005a210b3b,0xbc0055210b3a,0xc4005a220b3a,0xba0055220b39,0xc2005a230b39,0xca005f240b39,0xc0005a240b38,0xbf005b250b37,0xb40051250a37,0xbc0055260a37,0xbb0056270a36,0xba0057280a35,0xaf004d290934,0xb90057290a34,0xc1005c2a0a34,0xae004e2a0933,0xb600522b0933,0xae004f2b0932,0xad00502c0931,0xad00512d0930,0xa300482e082f,0xab004d2f082f,0xa3004a2f082e,0xa4004b30082d,0xa4004d31082c,0x9c004a31082b,0xa5004f32082b,0x9d004b32082a,0x93004132072a,0x950043330729,0x960045340728,0x8e0042340727,0x900044350726,0x7e0036350625,0x89003c360625,0x810039360624,0x8c003f370624,0x84003c370623,0x87003f380622,0x80003d380621,0x780039380620,0x830040390620,0x7c003d39061f,0x72003239051f,0x7700363a051e,0x7000343a051d,0x6800313a051c,0x7500383b051c,0x6e00353b051b]
  | 30 => #[0x6600323b051a,0x5d00273b041a,0x64002c3c0419,0x5d002a3c0418,0x5500273c0417,0x65002f3d0417,0x5e002d3d0416,0x57002b3d0415,0x4f00283d0414,0x59002f3e0413,0x52002d3e0412,0x4b00223e0312,0x4300203e0311,0x3c001d3e0310,0x4a00263f030f,0x4400243f030e,0x3d00223f030d,0x3600173f020d,0x36001f3f030c,0x2e001b3f030b,0x1d000d3f020a,0x1000063f0209,0x33001c400208,0x2d001c400207,0x28001b400206,0x220019400205,0x19000e400104,0x14000d400103,0xe000b400102,0x80007400101,0x400100,0x3f0100,0x3f0000,0x3f0101,0x3f0001,0x3f0002,0x3f0003,0x3f0004,0x3e0004,0x3e0005,0x3e0006,0x3e0007,0x3e0008,0x3d0009,0x3d000a,0x3d000b,0x3c000c,0x3c000d,0x3c000e,0x3b000f,0x3b0010,0x3a0011,0x3a0012,0x3a0013,0x390014,0x390015,0x380016,0x380017,0x370018,0x370019,0x36001a,0x35001b,0x35001c,0x34001d]
  | 31 => #[0x34001e,0x33001f,0x320020,0x320021,0x310021,0x310022,0x300023,0x2f0124,0x2f0125,0x2e0025,0x2e0125,0x2e0126,0x2d0127,0x2c0128,0x2b0129,0x2b022a,0x2a022a,0x29022b,0x29022c,0x28022c,0x28022d,0x27022d,0x27022e,0x27032e,0x26032f,0x25022f,0x25032f,0x250330,0x240331,0x230331,0x230332,0x220332,0x220333,0x220433,0x210433,0x210434,0x200434,0x1f0435,0x1e0436,0x1d0437,0x1d0537,0x1c0538,0x1b0538,0x1b0539,0x1a0539,0x1a053a,0x19063a,0x18063b,0x17063b,0x17063c,0x16063c,0x15073c,0x15073d,0x14073d,0x14073e,0x13073e,0x13083e,0x12083e,0x12083f,0x11083f,0x11093f,0x10093f,0x100a3f,0x100a3e]
  | 32 => #[0x30000100b3e,0x100b3d,0x110b3d,0x39000b110c3d,0x110c3c,0x300008120c3c,0x120c3b,0x2f0008120d3b,0x480013130d3b,0x230005130d3a,0x120001140d39,0x140d38,0x150d38,0x150e37,0x160e36,0x160e35,0x170e35,0x170f34,0x180f34,0x180e33,0x180f33,0x190f32,0x190f31,0x1a0f31,0x1a0f30,0x1b1030,0x1b102f,0x1c102e,0x1c102d,0x1d102d,0x1d102c,0x1e102c,0x1e102b,0x1f102a,0x1f112a,0x201129,0x211128,0x221127,0x231126,0x231225,0x241225,0x251124,0x251224,0x251223,0x261222,0x271221,0x281220,0x28121f,0x29131f,0x29131e,0x2a131e,0x2a131d,0x2b131c,0x2c131b,0x2c131a,0x2d131a,0x2d1319,0x2e1319,0x2e1318,0x2f1417,0x301416,0x301415,0x311415,0x311414]
  | 33 => #[0x321414,0x321413,0x331412,0x341411,0x341410,0x351510,0x35150f,0x36150e,0x36150d,0x37150d,0x37150c,0x38150c,0x38150b,0x38150a,0x39160a,0x391609,0x3a1508,0x3a1608,0x3b1607,0x3b1606,0x3c1605,0x3c1604,0x3d1603,0x3d1702,0x3e1701,0x3f1700,0x401700,0xd000d401701,0x380038411702,0x3d003c411703,0x430042411704,0x540053421804,0x590058421805,0x5e005c421806,0x6b0069431806,0x70006e431807,0x750072431808,0x850081441809,0x8a008644180a,0x90008a44180b,0x9e009745180c,0x9e009845190c,0xa4009c45190d,0xa900a145190e,0xaf00a545190f,0xbb00b0461910,0xc100b5461911,0xc600b9461912,0xc700ba461a12,0xcd00bf461a13,0xd800c7471914,0xd900c9471a14,0xde00cd471a15,0xe400d1471a16,0xea00d5471a17,0xef00d9471a18,0xf500dd471a19,0xf600df471b19,0xfc00e3471b1a,0x10200e7471b1b,0x10700eb481b1b,0x10d00ef481b1c,0x11300f3481b1d,0x11900f6481b1e]
  | 34 => #[0x11e00fa481b1f,0x12400fd481b20,0x1270100471c21,0x12d0104471c22,0x1330107471c23,0x139010a471c24,0x13f010e471c25,0x1460111471c26,0x14c0114471c27,0x1490114461d27,0x1500118461d28,0x156011b461d29,0x15c011e461d2a,0x15f011e451d2b,0x1650121451d2c,0x16b0124451d2d,0x1690126441e2d,0x1700129441e2e,0x176012c441e2f,0x179012c431e30,0x180012f431e31,0x183012f421e32,0x18c0137421f33,0x1880134411f33,0x18f0137411f34,0x18b0135401f34,0x1920137401f35,0x18e01353f1f35,0x19501383f1f36,0x19801383e1f37,0x19b013d3e2037,0x1a101403e2038,0x19e013d3d2038,0x1a1013d3c2039,0x19d013b3b2039,0x1a4013e3b203a,0x1a0013b3a203a,0x1aa01433a213b,0x1a7014139213b,0x1a3013e38213b,0x1aa014138213c,0x1a7013f37213c,0x1aa013f36213d,0x1a6013d35213d,0x1a9014235223d,0x1ad014234223e,0x1a9014033223e,0x1a6013d32223e,0x1aa013e31223f,0x1ad014331233f,0x1a9014030233f,0x1a5013e2f233f,0x1a2013b2e233f,0x19e01382d233f,0x19d013a2c243f,0x19901372b243f,0x19501342a243f,0x192013129243f,0x189012c29243e,0x185012928243e,0x188012d28253e,0x184012a27253e,0x177012226253d,0x173011e25253d]
  | 35 => #[0x176012225263d,0x16d011d25263c,0x16a011925253c,0x169011924263c,0x160011424263b,0x15c011023263b,0x152010a23263a,0x1490103232639,0x14c0107232739,0x1470103222739,0x13e00fc222738,0x13400f5222737,0x12a00ee222736,0x12000e7222735,0x12300ea222835,0x11900e3222834,0x10e00db222833,0x10400d3222832,0xf900ca222831,0xee00c1222830,0xf100c4222930,0xe500bb22292f,0xd700ae22282e,0xd900b222292e,0xe000b823292e,0xd500ae23292d,0xc800a423292c,0xbc009923292b,0xc400a124292b,0xb7009624292a,0xa9008a242929,0x9e0081242a28,0xa7008a252a28,0x99007d252a27,0x89006f252a26,0x940079262a26,0x84006b262a25,0x72005b262a24,0x6d0057272a23,0x580044272a22,0x550043282b21,0x3a0029282b20,0x4c003a292a20,0x310022292b1f,0x28001a2a2b1e,0x2a2b1d,0x2b2b1c,0x2b2b1b,0x2c2b1a,0x2c2b19,0x2d2b18,0x2d2c18,0x2e2c17,0x2f2c16,0x2f2c15,0x302c14,0x302c13,0x312c13,0x312c12,0x322c11,0x322c10,0x332c0f,0x342c0f,0x342c0e]
  | 36 => #[0x342d0d,0x352d0d,0x362d0c,0x362d0b,0x372d0a,0x382d09,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05,0x3b2e05,0x3c2e04,0x3c2d03,0x3c2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3f2e00,0x402e00,0xf000f402e01,0x380038412e01,0x3a0039412e02,0x510051422e03,0x650064432e04,0x6a0069432f05,0x760075442f05,0x7b0079442e06,0x850084452f06,0x8a0088452f07,0x980096462f08,0x9e009b462f09,0xa600a3472f09,0xab00a8472f0a,0xb800b4482f0b,0xbd00b9482f0c,0xc900c5492f0d,0xd500d04a2f0e,0xdb00d54a2f0f,0xe100db4b300f,0xec00e54c3010,0xf100ea4c2f11,0xf200ea4c3011,0xfc00f44d3012,0x10200f94d3013,0x10700fe4e3013,0x10d01024e3014,0x117010c4f3015,0x1210115503016,0x127011a503017,0x1310122513018,0x1370127513019,0x13b012b523019,0x141013052311a,0x14a013853301b,0x14b013953311b,0x155014154311c,0x15a014654311d,0x160014a54311e,0x164014e55311e,0x16a015255311f,0x16d015556311f,0x173015a563120,0x17d0161573121]
  | 37 => #[0x1820165573122,0x188016a573123,0x18c016d583123,0x1920171583124,0x1950174593124,0x19c0179593225,0x1a2017d593226,0x1ab01845a3227,0x1b101885a3228,0x1ba018f5b3229,0x1c001935b322a,0x1c901995c322b,0x1cf019d5c322c,0x1d501a05c322d,0x1d901a55d332d,0x1df01a85d332e,0x1e601ac5d332f,0x1ec01af5d3330,0x1ef01b25e3330,0x1f501b55e3331,0x1fb01b85e3332,0x20101bb5e3333,0x20801be5e3334,0x21001c35f3335,0x20e01c25e3335,0x21201c65f3435,0x21801c95f3436,0x21f01cc5f3437,0x22501cf5f3438,0x22201cd5e3438,0x22901d05e3439,0x22f01d35e343a,0x23701d95e353b,0x23601d65e343b,0x23501d75d353b,0x23c01da5d353c,0x24201dd5d353d,0x24001db5c353d,0x24701de5c353e,0x24401dc5b353e,0x24201db5a353e,0x24401de5a363e,0x24801df59363f,0x24601de58363f,0x24301dc57363f,0x24101da56363f,0x23f01d955363f,0x23c01d754363f,0x23b01d953373f,0x23901d752373f,0x23201d452373e,0x23001d251373e,0x22d01d050373e,0x22b01ce4f373e,0x22401cb4f373d,0x22101c94e373d,0x21e01c74d373d,0x21701c34d373c,0x21501c14c373c,0x21601c44c383c,0x21401c24b383c,0x20b01bb4b373b,0x20d01be4b383b,0x20a01bc4a383b]
  | 38 => #[0x20001b549383a,0x1fd01b348383a,0x1f601af483839,0x1f301ac473839,0x1ec01a8473838,0x1e901a6463838,0x1df019e453837,0x1d7019a453836,0x1d40197443836,0x1cd0192443835,0x1ca0190433835,0x1c2018b433834,0x1bf0188423834,0x1c1018a423934,0x1b90185423933,0x1b60182413933,0x1ae017d413932,0x1a30174403931,0x19c016f403930,0x198016b3f3930,0x19001663f392f,0x18901603f392e,0x185015c3e392e,0x17d01563e392d,0x171014c3d392c,0x16901463d392b,0x15d013c3c392a,0x15501353c3929,0x14e01303c3a28,0x14101253b3a27,0x14001243b3927,0x139011e3b3a26,0x13001183b3a25,0x12801113b3a24,0x123010c3a3a24,0x11a01043a3a23,0x11200fd3a3a22,0x10900f63a3a21,0x10000ee3a3a20,0xf800e63a3a1f,0xe800d8393a1e,0xdf00d0393a1d,0xd600c8393a1c,0xcc00bf393a1b,0xc200b6393a1a,0xb800ad393a19,0xae00a4393a18,0xa4009a393a17,0x990090393a16,0x8e0086393b15,0x83007b393b14,0x81007a3a3a13,0x82007b3a3b13,0x7600703a3b12,0x6900633a3b11,0x5b00563a3b10,0x4b00463a3b0f,0x3700333a3b0e,0x3c00383b3b0d,0x2400213b3b0c,0x3b3b0b,0x3b3b0a,0x3c3b09,0x3c3b08]
  | 39 => #[0x3c3b07,0x3d3b06,0x3d3b05,0x3d3b04,0x3e3b03,0x3e3b02,0x3e3b01,0x3f3b01,0x3f3b00,0x780077433d07,0x7f007d433d08,0x960093443d0a,0x9e009c453d0a,0xa500a2453d0b,0xb300af463d0c,0xb900b5463d0d,0xc000bb463d0e,0xc600c2473d0e,0xcd00c8473d0f,0xd900d4483d10,0xe000da483d11,0xec00e5493d12,0xf800f04a3d13,0xfe00f64a3d14,0x10a01014b3d15,0x11001064b3d16,0x115010b4c3d16,0x11b01114c3d17,0x126011b4d3d18,0x12d01204d3d19,0x13101244e3d19,0x137012a4e3d1a,0x14201334f3d1b,0x1570146513d1d,0x15d014b513d1e,0x1fa01c9603e2f,0x20001cd603e30,0x20901d3613e31,0x21201da623e32,0x21b01e0633e33,0x22401e5643e34,0x22d01eb653e35,0x23601f1663e36,0x23d01f4663e37,0x23f01f6673e37,0x24601f9673e38,0x24801fb683e38,0x24f01fe683e39,0x2510200693e39,0x2570203693e3a,0x25a02056a3e3a,0x26202096b3e3b,0x22201e1613d35,0x21701d95f3d34,0x20701cf5e3d32,0x1fb01c65c3d31,0x1f401c25c3d30,0x1f201bf5b3d30,0x1eb01bb5b3d2f,0x1e801b95a3d2f,0x1e201b45a3d2e,0x1df01b2593d2e,0x1d801ad593d2d,0x1cf01a6583d2c]
  | 40 => #[0x1c5019f573d2b,0x1bc0197563d2a,0x1b2018f553d29,0x1ab018b553d28,0x1a80188543d28,0x1a20183543d27,0x198017b533d26,0x1940178523d26,0x184016a513d24,0x17d0165513d23,0x16f01594f3d22,0x16901534f3d21,0x6c006b423c07,0xb300ab3e3b14,0x1230110403b20,0x1490130423a24,0x1520138423b25,0x15c0140433a26,0x167014a443a27,0x16f0150443a28,0x17a0159453a29,0x181015f453a2a,0x18c0168463a2b,0x193016d463a2c,0x1970170473a2c,0x19e0176473a2d,0x1a8017e483a2e,0x1b30186493a2f,0x1ba018b493a30,0x1c401934a3a31,0x1c701964b3a31,0x1e101a74d3934,0x1eb01ae4e3935,0x1f501b44f3936,0x1f801b7503936,0x1ff01bb503937,0x20101bd513937,0x20801c1513938,0x20b01c3523938,0x21201c7523939,0x21501c9533939,0x21e01cf54393a,0x22801d555393b,0x22a01d756393b,0x23401dc57393c,0x23201d957383c,0x23401db58383c,0x23b01de58383d,0x23e01e059383d,0x24001e25a383d,0x24901e65b383e,0x24c01e85c383e,0x24e01e95d383e,0x25501ec5d383f,0x25701ee5e383f,0x25901ef5f383f,0x25701ec5f373f,0x25b01f160383f,0x25a01ed60373f,0x25c01ef61373f,0x25e01f062373f,0x26001f163373f,0x25a01ef63373e,0x25c01f064373e]
  | 41 => #[0x25a01ed64363e,0x25601ec65363d,0x25001ea65363c,0x24a01e765363b,0x24301e565363a,0x23b01df653539,0x23d01e2653639,0x23501dd653538,0x22f01da653537,0x22c01d8643537,0x22601d6643536,0x22001d3643535,0x21a01d0643534,0x21701ce633534,0x21101cb633533,0x20901c5633432,0x20801c6623532,0x20101c0623431,0x1fb01bd623430,0x1f801bb613430,0x1f201b761342f,0x1e901b260342e,0x1e301ae60342d,0x1da01a85f342c,0x1d401a55f342b,0x1d101a25e342b,0x1cb019e5e342a,0x1c5019a5e3429,0x1c101965d3329,0x1bb01925d3328,0x1b2018c5c3327,0x1ac01885c3326,0x1a901855b3326,0x1a301815b3325,0x1a0017e5a3325,0x19a017a5a3324,0x1910173593323,0x187016b583322,0x1820167583321,0x17e0164573321,0x178015f573320,0x16f015856331f,0x169015356331e,0x168015256321e,0x15f014a55321d,0x155014254321c,0x150013e54321b,0x14c013a53321b,0x146013553321a,0x13c012d523219,0x1320124513218,0x128011b503217,0x1220116503216,0x118010d4f3215,0x10e01044e3214,0x10d01034e3114,0x10700fe4e3113,0xfd00f54d3112,0xf800ef4c3112,0xf200eb4c3111,0xe700e04b3110,0xe100db4b310f,0xdb00d64a310f,0xd600d14a310e]
  | 42 => #[0xca00c549310d,0xc400c149310c,0xbe00ba48310c,0xb800b548310b,0xab00a947310a,0x9e009b463009,0x990097463108,0x90008e453108,0x8a0089453007,0x7b007a443006,0x6a0069433005,0x650064433004,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0x403000,0x3f3000,0x3f2f00,0x3e3001,0x3d2f02,0x3d2f03,0x3c2f03,0x3c2f04,0x3b2f05,0x3a2f06,0x3a2f07,0x392f08,0x382f09,0x382f0a,0x372f0a,0x372e0b,0x372f0c,0x362f0c,0x362e0d,0x352e0d,0x352e0e,0x352e0f,0x342e10,0x332e11,0x332e12,0x322e13,0x322e14,0x312e15,0x312d15,0x312e16,0x302e17,0x302d17,0x302d18,0x2f2d19,0x37002b2f2d1a,0x3c002f2e2d1b,0x5500462e2d1c,0x6800592e2d1d,0x6c005b2d2d1e,0x7d006b2d2d1f,0x7b00682d2c1f,0x7e006b2c2c20,0x8d00792c2c21,0x9b00862c2c22,0x9f00882b2c23,0xac00942b2c24,0xb9009f2b2c25,0xc500a92b2c26]
  | 43 => #[0xc900ac2a2c27,0xd400b62a2c28,0xd200b32a2b28,0xdd00bd2a2b29,0xe800c62a2b2a,0xf200ce2a2b2b,0xfd00d72a2b2c,0x10700df2a2b2d,0x11100e72a2b2e,0x10f00e42a2a2e,0x11a00ee2a2b2f,0x12200f32a2a30,0x12b00fa2a2a31,0x13501012a2a32,0x13e01082a2a33,0x147010e2a2a34,0x14c01132b2a34,0x15401192b2a35,0x15201162b2935,0x15b011c2b2936,0x15f01202c2936,0x16801262c2937,0x171012b2c2938,0x175012f2d2938,0x17d01342d2939,0x17b01312d2839,0x189013d2e293a,0x18701392e283a,0x19301422f283b,0x19f014930283c,0x1a3014c31283c,0x1ab015131283d,0x1a8014d31273d,0x1ac015032273d,0x1af015233273d,0x1b7015633273e,0x1bb015934273e,0x1be015c35273e,0x1bc015835263e,0x1c3015b35263f,0x1c7015e36263f,0x1ca016037263f,0x1cd016238263f,0x1d1016539263f,0x1d101633a253f,0x1d401673a263f,0x1d501653b253f,0x1d801673c253f,0x1db01693d253f,0x1de016b3e253f,0x1dc01663e243f,0x1db016b3f253e,0x1d801663f243e,0x1db016840243e,0x1de016a41243e,0x1da016942243d,0x1dd016b43243d,0x1d6016843243c,0x1d7016544233c,0x1da016745233c,0x1d3016545233b,0x1d6016746233b,0x1cf016446233a,0x1d2016647233a]
  | 44 => #[0x1d0016147223a,0x1cc0161482239,0x1c6015e482238,0x1c90160492238,0x1c3015e492237,0x1c501604a2237,0x1bf015e4a2236,0x1bd01594a2136,0x1ba01594b2135,0x1b301564b2134,0x1b001564c2133,0x1aa01544c2132,0x1a701544d2131,0x1a5014f4d2031,0x19f014d4d2030,0x199014b4d202f,0x196014a4e202e,0x19001484e202d,0x18a01454e202c,0x183013f4e1f2b,0x17d013c4e1f2a,0x177013a4e1f29,0x17101374e1f28,0x16b01344e1f27,0x16601314e1f26,0x160012e4e1f25,0x15e012b4e1e25,0x15901284e1e24,0x15301254e1e23,0x14d01224e1e22,0x148011f4e1e21,0x13e01184d1e20,0x13801154d1e1f,0x132010f4d1d1e,0x12c010c4d1d1d,0x12701094d1d1c,0x11d01014c1d1b,0x11700fe4c1d1a,0x11200fa4c1d19,0x10700f24b1d18,0x10200ee4b1d17,0x10100ec4b1c17,0xfc00e94b1c16,0xf600e54b1c15,0xf100e04a1c15,0xec00dc4a1c14,0xe700d84a1c13,0xdc00cf491c12,0xd600cb491c11,0xcb00c1481c10,0xc600bc481c0f,0xc500bc481b0f,0xc000b8481b0e,0xb900b1471b0e,0xb400ad471b0d,0xaf00a9471b0c,0xa700a1461b0c,0xa2009d461b0b,0x950090451b0a,0x90008c451b09,0x81007e441b08,0x7c007a441b07,0x7c0079441a07,0x6c006a431a06]
  | 45 => #[0x670066431a05,0x540053421a04,0x50004f421a03,0x3d003d411a03,0x380038411a02,0x380038411901,0xd000d401a01,0x401a00,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3d1903,0x3c1904,0x3b1904,0x3b1805,0x3b1806,0x3a1807,0x391807,0x391808,0x381809,0x37180a,0x37180b,0x36180c,0x35180d,0x35170d,0x34170e,0x34170f,0x33170f,0x331710,0x321711,0x311712,0x301713,0x301714,0x2f1715,0x2f1615,0x2e1616,0x2e1617,0x2d1617,0x2c1618,0x2c1619,0x2b161a,0x2b151a,0x2a161b,0x2a161c,0x29151c,0x29151d,0x28151e,0x27151f,0x271520,0x261520,0x261521,0x251421,0x251422,0x251423,0x241423,0x241424,0x231424,0x231425,0x221425,0x221426,0x211427,0x211428,0x201328]
  | 46 => #[0x201329,0x1f132a,0x1f132b,0x1e132b,0x1e132c,0x1d132c,0x1d132d,0x1c132e,0x1c122e,0x1c122f,0x1b122f,0x1b1230,0x1a1230,0x1900041a1231,0x191231,0x191131,0x28000a191232,0x4b001d191233,0xf0001181133,0x410016181134,0x220007171134,0x48001a171135,0x50001d161136,0x3c0011161036,0x580021161037,0x440015151037,0x5e0024151038,0x4c0019141038,0x640027141039,0x78003314103a,0x690028140f3a,0x59001f130f3a,0x6f002b130f3b,0x810036130f3c,0x72002b130e3c,0x830035130e3d,0x92003e130e3e,0x840033130d3e,0x8f0039140d3e,0x9d0041140d3f,0xa60047150d3f,0x99003c150c3f,0xa20042160c3f,0x9e003c170b3f,0xa70042180b3f,0xaf0047190b3f,0xa40041190b3e,0x950036190a3e,0x9f003b1a0a3e,0xa800401b0a3e,0xa500401c0a3d,0x9600351c093d,0xae00451d0a3d,0x9f003a1d093d,0x9400351d093c,0x9e003a1e093c,0xa7003f1f093c,0x9c003a1f093b,0xa5003f20093b,0x95003320083b,0x9f003821083b,0x94003321083a,0x9e003822083a,0x930034220839]
  | 47 => #[0x9d0039230839,0xa6003e240839,0x9c003a240838,0x9b003a250837,0x8b002e250737,0x950033260737,0x950034270736,0x950035280735,0x84002a290634,0x8f002f2a0634,0x85002b2a0633,0x8f00302b0633,0x86002d2b0632,0x87002e2c0631,0x88002f2d0630,0x7900252e052f,0x84002a2f052f,0x7b00272f052e,0x7d002830052d,0x7f002a31052c,0x6d001e31042c,0x63001a31042b,0x70002032042b,0x67001d32042a,0x6b001f330429,0x6f0022340428,0x67001f340427,0x6b0022350426,0x4c0011350325,0x5c0018360325,0x540015360324,0x62001a370324,0x5a0018370323,0x61001b380322,0x590019380321,0x3f000b380221,0x500016380320,0x60001d390320,0x41000d39021f,0x4b00113a021e,0x43000f3a021d,0x39000c3a021c,0x4e00133b021c,0x4600113b021b,0x3d000e3b021a,0xd00003b011a,0x2c00053c0119,0x2200033c0118,0x1200013c0117,0x3600093d0117,0x2f00073d0116,0x2600053d0115,0x3d0015,0x1b00033d0114,0x34000a3e0113,0x3e0012,0x3e0011,0x3e0010,0x3f000f,0x3f000e,0x3f000d,0x3f000c,0x3f000b,0x3f000a]
  | 48 => #[0x3f0009,0x400008,0x400007,0x400006,0x400005,0x400004,0x400003,0x400002,0x400001,0x400000,0x3b0110,0x3a0112,0x3a0113,0x390114,0x390115,0x380115,0x380116,0x380117,0x370217,0x370218,0x370219,0x360219,0x36021a,0x35021b,0x35021c,0x34031d,0x34031e,0x33021e,0x33031f,0x320320,0x320321,0x310321,0x310322,0x300322,0x300323,0x300423,0x2f0424,0x2f0425,0x2e0425,0x2e0426,0x2d0427,0x2c0428,0x2b0429,0x2b052a,0x2a052a,0x29052b,0x29052c,0x28052c,0x28052d,0x27052d,0x27062e,0x26062f,0x25062f,0x250630,0x240631,0x230631,0x230632,0x220632,0x220633,0x220733,0x210733,0x210734,0x200734,0x1f0735]
  | 49 => #[0x1e0736,0x1d00031e0836,0x2000031d0837,0x2300041c0838,0x1b0838,0x2700041b0839,0x1a0839,0x2a00051a083a,0x3a000b19093a,0x3e000c18093b,0x1f000317093b,0x42000d17093c,0x4d0012160a3c,0x26000416093c,0x370009150a3c,0x520014150a3d,0x3d000b140a3d,0x560015140a3e,0x43000d130a3e,0x5f001a130b3e,0x4d0012120b3e,0x63001c120b3f,0x530014110b3f,0x6a0021110c3f,0x5b0019100c3f,0x700026100d3f,0x5b001b100d3e,0x6f0027100e3e,0x5a001c100e3d,0x790030110f3d,0x690025110e3d,0x660025110f3c,0x74002e120f3c,0x600022120f3b,0x70002d12103b,0x7d003613103b,0x6a002a13103a,0x560021151137,0x2f000c161135,0x3c0014171234,0x520021181234,0x33000f181233,0x2a000c1b1330,0x1b132f,0x1c132d,0x1f142a,0x201429,0x221427,0x231426,0x241425,0x251424,0x251524,0x251523,0x261522,0x271521,0x281520,0x28151f,0x29151f,0x29161e,0x2a161e,0x2a151d,0x2b161c,0x2c161b,0x2c161a]
  | 50 => #[0x2d161a,0x2d1619,0x2e1619,0x2e1618,0x2f1717,0x301716,0x301715,0x311715,0x311714,0x321714,0x321713,0x331712,0x341711,0x341710,0x351810,0x35180f,0x36180e,0x36180d,0x37180d,0x37180c,0x38180c,0x38180b,0x38180a,0x39180a,0x391809,0x3a1808,0x3a1908,0x3b1907,0x3b1906,0x3c1905,0x3e1a01,0x3f1a00,0x430042411a04,0x540054421b04,0x5a0058421b05,0x5f005d421b06,0x6c006a431b06,0x71006f431b07,0x770074431b08,0x860083441b09,0x8c0087441b0a,0x91008c441b0b,0x9f0099451b0c,0xa0009a451c0c,0xa5009e451c0d,0xab00a3451c0e,0xb100a8451c0f,0xbd00b4461c10,0xc300b8461c11,0xc900bd461c12,0xcf00c1461c13,0xda00cb471c14,0xdb00cd471d14,0xe100d1471d15,0xe700d5471d16,0xed00da471d17,0xf300de471d18,0xf900e2471d19,0xfe00e7471d1a,0x10400eb471d1b,0x10900ef481d1b,0x11100f6481e1c,0x11600fa481e1d,0x11c00fe481e1e]
  | 51 => #[0x1220101481e1f,0x1280105481e20,0x12a0105471e21,0x1300109471e22,0x136010d471e23,0x1380110471f23,0x13e0113471f24,0x1440117471f25,0x14b011b471f26,0x151011e471f27,0x14d011b461f27,0x153011f461f28,0x1590122461f29,0x15b0125462029,0x162012946202a,0x164012945202b,0x16b012d45202c,0x171013045202d,0x16d012d44202d,0x174013144202e,0x17b013444202f,0x17d013844212f,0x1800138432130,0x186013c432131,0x189013c422132,0x190013f422133,0x18d013d412133,0x1930140412134,0x1920142402234,0x1990145402235,0x19501423f2235,0x19c01453f2236,0x19f01463e2237,0x1a601493e2238,0x1a301463d2238,0x1a5014b3d2338,0x1a9014b3c2339,0x1a501493b2339,0x1ac014c3b233a,0x1a801493a233a,0x1b0014d3a233b,0x1ac014a39233b,0x1a8014738233b,0x1b2014f38243c,0x1af014d37243c,0x1b2014e36243d,0x1af014b35243d,0x1b3014c34243e,0x1b2014e33253e,0x1ac014732243e,0x1ae014b32253e,0x1b2014c31253f,0x1af014a30253f,0x1ab01472f253f,0x1ae014b2f263f,0x1aa01482e263f,0x1a701442e253f,0x1a701462d263f,0x1a301432c263f,0x19f01402b263f,0x19b013d2a263f,0x19e01412a273f,0x19a013e29273f,0x192013929273e]
  | 52 => #[0x18e013628273e,0x18a013327273e,0x17d012a26273d,0x180012e26283d,0x17c012a25283d,0x173012525283c,0x16f012124283c,0x166011b24283b,0x168011f24293b,0x164011b23293b,0x158011123283a,0x15b011523293a,0x151010e232939,0x14d010a222939,0x1430103222938,0x13900fc222937,0x13000f5222936,0x13200f9222a36,0x12800f1222a35,0x11e00e9222a34,0x11400e1222a33,0x10900d9222a32,0x10100d4222b31,0xf300c8222a30,0xf600cb222b30,0xea00c1222b2f,0xdf00b8222b2e,0xe600be232b2e,0xda00b4232b2d,0xce00aa232b2c,0xc1009f232b2b,0xc900a7242b2b,0xbf009f242c2a,0xb10093242c29,0xa30087242c28,0xac0090252c28,0x9e0083252c27,0x8f0075252c26,0x99007f262c26,0x8a0071262c25,0x780062262c24,0x73005e272c23,0x5f004b272c22,0x62004f272d22,0x5c004a282d21,0x430032282d20,0x560045292d20,0x3b002c292d1f,0x3400252a2d1e,0x2a2d1d,0x2b2d1c,0x2b2d1b,0x2c2d1a,0x2c2e1a,0x2c2e19,0x2d2d18,0x2d2e18,0x2e2e17,0x2f2e16,0x2f2e15,0x302e14,0x302e13,0x312e13,0x312e12]
  | 53 => #[0x322e11,0x322e10,0x332f0f,0x342f0f,0x342e0e,0x342f0d,0x352f0d,0x362f0b,0x382f08,0x392f07,0x3a2f05,0x3b3005,0x3c3004,0x3c3003,0x3d3002,0x3e3000,0xf000f403001,0x6a0069433105,0x760075443105,0x850084453106,0x8a0089453107,0x9e009c463109,0xa600a4473109,0xec00e64c3110,0xf200eb4c3211,0xfd00f54d3212,0x10300fa4d3213,0x10800ff4e3213,0x1380129513219,0x142013152321a,0x14c013b53331b,0x156014354331c,0x15c014854331d,0x162014c54331e,0x165015055331e,0x16b015455331f,0x175015c563320,0x1840168573322,0x18a016c573323,0x18d0170583323,0x1930174583324,0x1970177593324,0x19d017b593325,0x1a3017f593326,0x1ac01865a3327,0x1ad01885a3427,0x1b3018c5a3428,0x1bc01925b3429,0x1c201965b342a,0x1cb019d5c342b,0x1d101a15c342c,0x1d701a45c342d,0x1da01a75d342d,0x1e101ab5d342e,0x1e701ae5d342f,0x1ee01b45d3530,0x1f101b65e3530,0x1f001b45e3430,0x1f701ba5e3531,0x1fe01bd5e3532,0x20401c15e3533,0x20a01c45e3534,0x21301c95f3535,0x21101c75e3535]
  | 54 => #[0x21a01cc5f3536,0x22001cf5f3537,0x22101d25f3637,0x22801d55f3638,0x22601d25f3538,0x22501d35e3638,0x22c01d65e3639,0x23201d95e363a,0x23901dc5e363b,0x23701db5d363b,0x23d01dd5d363c,0x24401e05d363d,0x24201de5c363d,0x24301e25c373d,0x24a01e55c373e,0x24801e35b373e,0x24501e15a373e,0x24a01e359373f,0x24701e158373f,0x24501df57373f,0x24701e357383f,0x24401e156383f,0x24301de56373f,0x24201df55383f,0x24001de54383f,0x23d01dc53383f,0x23b01da52383f,0x23401d752383e,0x23101d551383e,0x22f01d350383e,0x22c01d14f383e,0x22501ce4f383d,0x22301cc4e383d,0x22401cf4e393d,0x22201cd4d393d,0x21b01c94d393c,0x21801c74c393c,0x21501c54b393c,0x20e01c04b393b,0x20b01be4a393b,0x20101b849393a,0x1ff01b648393a,0x1f701b1483939,0x1f501af473939,0x1ed01aa473938,0x1ea01a8463938,0x1e001a1453937,0x1d9019c453936,0x1d7019c443a36,0x1ce0195443935,0x1cd0194433a35,0x1c5018f433a34,0x1c2018c423a34,0x1ba0187423a33,0x1b70184413a33,0x1b0017f413a32,0x1a50176403a31,0x19d0171403a30,0x199016d3f3a30,0x19201673f3a2f,0x18a01623f3a2e,0x186015e3e3a2e,0x17e01583e3a2d,0x172014e3d3a2c]
  | 55 => #[0x16a01483d3a2b,0x15e013d3c3a2a,0x15601373c3a29,0x14f01323c3b28,0x14201273b3b27,0x13a01203b3b26,0x13101193b3b25,0x12901123b3b24,0x124010d3a3b24,0x11b01063a3b23,0x11300fe3a3b22,0x10a00f73a3b21,0x10100ef3a3b20,0xf900e73a3b1f,0xe900d9393b1e,0xe000d1393b1d,0xd700c9393b1c,0xcd00c0393b1b,0xc300b7393b1a,0xb900ae393b19,0xaf00a5393b18,0xa5009b393b17,0x9a0091393b16,0x8f0087393c15,0x83007c393c14,0x83007c3a3c13,0x7700703a3c12,0x6a00643a3c11,0x5b00563a3c10,0x4b00473a3c0f,0x3800343a3c0e,0x3d00393b3c0d,0x2500223b3c0c,0x3b3c0b,0x3b3c0a,0x3c3c09,0x3c3c08,0x3c3c07,0x3d3c06,0x3d3c05,0x3d3c04,0x3e3c03,0x3e3c02,0x3e3c01,0x580057423c04,0x710070433c06,0xac00a9463c0b,0xc000bc473c0d,0xd300ce483c0f,0xdf00da493c10,0xe500df493c11,0xf100ea4a3c12,0xfd00f54b3c13,0x10300fb4b3c14,0x10e01054c3c15,0x11f01154d3c17,0x12a011e4e3c18,0x13501284f3c19,0x13b012d4f3c1a,0x1450137503c1b,0x160014e523c1e,0x16b0157533d1f,0x1750160543d20,0x17e0168553d21]
  | 56 => #[0x18e0175563d23,0x198017d573d24,0x1a20185583d25,0x1ab018d593d26,0x1b501945a3d27,0x1bb01995a3d28,0x1ce01a85c3d2a,0x1d701af5d3d2b,0x1e001b65e3d2c,0x1e901bc5f3d2d,0x1f201c3603d2e,0x20b01d4623d31,0x21401da633d32,0x21d01e0643d33,0x22601e5653d34,0x22f01eb663d35,0x23801f0673d36,0x27d02146b3e3f,0x27402106a3e3e,0x269020a683e3d,0x2600206673e3c,0x2570201663e3b,0x24e01fc653e3a,0x24301f5633e39,0x23a01f0623e38,0x23101ea613e37,0x22801e5603e36,0x21f01df5f3e35,0x21501d95e3e34,0x20c01d25d3e33,0x20301cc5c3e32,0x1f901c55b3e31,0x1f001bf5a3e30,0x1e701b8593e2f,0x1dd01b1583e2e,0x1d601ac583e2d,0x1d301a9573e2d,0x1cd01a5573e2c,0x1ca01a2563e2c,0x1c3019d563e2b,0x1b90196553e2a,0x1b0018e543e29,0x1a60186533e28,0x19c017e523e27,0x19b017d523d27,0x1920176513e26,0x18a016f513d25,0x1800167503d24,0x1810168503e24,0x17a0163503e23,0x176015e4f3d23,0x16d01564e3e22,0x16601514e3e21,0x15b01474d3d20,0x150013d4c3d1f,0x14901384c3d1e,0x13e012e4b3d1d,0x13801284b3d1c,0x12d011e4a3d1b,0x1210114493d1a,0x11a010e493d19,0x10f0104483d18,0x10800fe483d17,0xfc00f2473d16]
  | 57 => #[0xe900e1463d14,0xd500ce453d12,0xc000ba443d10,0xaa00a6433d0e,0xa2009f433d0d,0x8b0088423d0b,0x830081423d0a,0x680066413d08,0x60005e413d07,0x330032403d04,0x3f3d04,0x1c001c3f3d05,0xb300ac3f3c13,0xbb00b43f3c14,0xc400bb3f3c15,0xcc00c33f3c16,0xd500cb3f3c17,0xe400d9403c18,0xec00e0403c19,0xf400e7403c1a,0xfc00ee403c1b,0x10400f5403c1c,0x10900fa413c1c,0x1110101413c1d,0x1180108413c1e,0x120010e413c1f,0x1250113423c1f,0x12c0119423c20,0x1340120423c21,0x140012a433c22,0x1470131433c23,0x153013b443c24,0x1520139443b24,0x15a0141443c25,0x1620147443c26,0x1650149453b26,0x16c014f453b27,0x1770158463b28,0x17e015e463b29,0x1820161473b29,0x1890167473b2a,0x190016c473b2b,0x194016f483b2b,0x19b0175483b2c,0x19e0178493b2c,0x1a5017d493b2d,0x1b001854a3b2e,0x1ba018d4b3b2f,0x1c101924b3b30,0x1c401954c3b30,0x1cb019a4c3b31,0x1ce019d4d3b31,0x1d601a24d3b32,0x1e001a94e3b33,0x1e801ae4f3a34,0x1e901b04f3b34,0x1f301b7503b35,0x1f201b5503a35,0x1fc01bb513a36,0x1fe01be523a36,0x20501c2523a37,0x20801c4533a37,0x20f01c8533a38,0x21201ca543a38]
  | 58 => #[0x21901ce543a39,0x21b01d0553a39,0x22501d6563a3a,0x22e01db573a3b,0x23101dd583a3b,0x23a01e3593a3c,0x23c01e45a3a3c,0x24601e95b3a3d,0x24401e65b393d,0x24801eb5c3a3d,0x24601e85c393d,0x25201ee5e393e,0x25401f05f393e,0x26401f863393f,0x26401f664383f,0x26601f865383f,0x26001f565383e,0x26201f766383e,0x25c01f466383d,0x25501f266383c,0x25401ef66373c,0x24d01ec66373b,0x24701ea66373a,0x24101e7663739,0x23a01e4663738,0x22b01dd653736,0x22401d7653635,0x21501cf643633,0x20601c7633631,0x1ee01b861362e,0x1df01af60362c,0x1820168583421,0x166015155341e,0x11e01134f3316,0x10300fb4d3313,0xf000f403201,0x393109,0x353010,0x343011,0x343012,0x333013,0x333014,0x323015,0x322f15,0x80003313017,0x312f17,0x3a002f302f19,0x5600492f2f1b,0x69005b2f2f1c,0x7d006d2e2f1e,0x8c007a2e2f1f,0x8a00782e2e1f,0x90007d2d2f20,0x9e008a2d2f21,0x9c00872d2e21,0xa900932d2e22,0xb5009e2d2e23,0xb900a12c2e24,0xc500ab2c2e25,0xd000b52c2e26,0xdb00bf2c2e27,0xe600c82c2e28,0xe400c52c2d28,0xf000d02c2e29]
  | 59 => #[0xea00ca2b2e29,0xf200d12b2d2a,0xfd00d92b2d2b,0x10700e12b2d2c,0x11100e92b2d2d,0x11a00f12b2d2e,0x12400f92b2d2f,0x12900fe2c2d2f,0x13201052c2d30,0x13001022c2c30,0x13a01092c2c31,0x14301102c2c32,0x14c01162c2c33,0x15901212d2c34,0x16201272d2c35,0x16a012d2d2c36,0x16d012e2e2b36,0x17501342e2b37,0x17d01392e2b38,0x182013d2f2b38,0x18a01422f2b39,0x18e0145302b39,0x196014b302b3a,0x1940147302a3a,0x19a014e312b3a,0x1a20153312b3b,0x1a0014f312a3b,0x1a30152322a3b,0x1ab0157322a3c,0x1af015a332a3c,0x1ba0161342a3d,0x1be0164352a3d,0x1bc016035293d,0x1c7016736293e,0x1ca016937293e,0x1cd016c38293e,0x1d5016f38293f,0x1d8017239293f,0x1dc01743a293f,0x1e301773d283f,0x1e601793e283f,0x1e9017b3f283f,0x1e701773f273f,0x1ea017940273f,0x1ed017b41273f,0x1e9017a42273e,0x1eb017c43273e,0x1e9017743263e,0x1ec017944263e,0x1e5017644263d,0x1e8017845263d,0x1ea017a46263d,0x1e4017746263c,0x1e7017947263c,0x1e4017447253c,0x1e3017948263b,0x1e0017448253b,0x1e3017649253b,0x1dd017349253a,0x1df01754a253a,0x1d901734a2539,0x1dc01754b2539,0x1d3016e4b2438,0x1d501724b2538]
  | 60 => #[0x1d0016d4c2437,0x1c9016b4c2436,0x1cc016d4d2436,0x1c6016a4d2435,0x1c001684d2434,0x1c3016a4e2434,0x1bc01684e2433,0x1bb01634e2333,0x1b401614e2332,0x1ae015e4e2331,0x1b101614f2331,0x1ab015e4f2330,0x1a5015b4f232f,0x19f01594f232e,0x19701524f222d,0x19101504f222c,0x18b014d4f222b,0x18f014f50222b,0x189014d50222a,0x183014a502229,0x17d0147502228,0x1760141502127,0x170013e502126,0x16601374f2125,0x16101344f2124,0x15b01314f2123,0x155012e4f2122,0x14f012a4f2121,0x14e01284f2021,0x14901254f2020,0x13f011d4e201f,0x139011a4e201e,0x13401164e201d,0x12e01134e201c,0x124010b4d201b,0x11f01074d201a,0x11801024d1f19,0x10e00fa4c1f18,0x10900f64c1f17,0xf300e54b1f14,0xe300d84a1f12,0xe300d74a1e12,0xd200c9491e10,0x9e009a461e0a,0x8b0089451d08,0x780076441d06,0x630062431d04,0x3c1c03,0x3a1b06,0x381b08,0x361b0b,0x94004e151339,0x9e005114123b,0xac005a14123c,0xa2005114113c,0xb0005a14113d,0xbd006114113e,0xbb005e15103e,0xcf006a16103f,0xd4006b180f3f,0xdb0070190f3f,0xd9006b1a0e3f,0xe0006f1b0e3f,0xd6006a1b0e3e]
  | 61 => #[0xd300651c0d3e,0xda006a1d0d3e,0xd700691e0d3d,0xde006e1f0d3d,0xd20064200c3c,0xd90068210c3c,0xd00064210c3b,0xd70068220c3b,0xcd005e220b3b,0xd40062230b3b,0xcb005e230b3a,0xd20062240b3a,0xd10063250b39,0xcf0063260b38,0xce0064270b37,0xc4005a270a37,0xcb005e280a37,0xca005f290a36,0xc9005f2a0a35,0xb700512a0934,0xc800602b0a34,0xbe00572c0933,0xc5005b2d0933,0xbd00582d0932,0xbd00592e0931,0xbd005a2f0930,0xb3005130082f,0xb4005331082e,0xb4005432082d,0xad005232082c,0xb5005633082c,0xad005333082b,0xae005534082a,0xa5004b34072a,0xa7004d350729,0x9f004a350728,0xa8004f360728,0xa1004c360727,0x9a004a360726,0xa3004f370726,0x930041370625,0x950044380624,0x8e0042380623,0x980046390623,0x910045390622,0x8a0042390621,0x8e00453a0620,0x8700433a061f,0x89003d3b051f,0x83003c3b051e,0x7c003a3b051d,0x81003d3c051c,0x7a003c3c051b,0x73003a3c051a,0x7700343d041a,0x7100323d0419,0x6b00313d0418,0x7200353e0417,0x6c00343e0416,0x6600333e0415,0x6000313e0414,0x6800363f0413,0x6200353f0412,0x5c00293f0312]
  | 62 => #[0x5600283f0311,0x5000273f0310,0x51002b40030d,0x4c001d40020d,0x4c002a40030c,0x47002a40030b,0x3d001d40020a,0x38001d400209,0x3d0007,0x3d0008,0x3c000b,0x3b000e,0x3a000f,0x3a0010,0x390012,0x390013,0x380014,0x370015,0x370016,0x2f0023,0x2e0124,0x2d0125,0x2c0126,0x2c0127,0x2b0127,0x2b0128,0x2a0128,0x2a0129,0x290129,0x29022a,0x28022a,0x28022b,0x27022c,0x26022d,0x25022e,0x25032e,0x24032f,0x24022f,0x230330,0x220331,0x210332,0x200333,0x200433,0x1f0434,0x1e0434,0x1e0435,0x1d0435,0x1d0436,0x1c0436,0x1c0437,0x1b0437,0x1b0537,0x1a0538,0x190539,0x18053a,0x18063a,0x17063a,0x16063b,0x15063c,0x14063c,0x14073c,0x13073d,0x12073e,0x11083e]
  | 63 => #[0x10083f,0x1c102f,0x1f102b,0x20112a,0x211129,0x221128,0x231127,0x251225,0x261223,0x271222,0x281221,0x291220,0x29121f,0x2b131e,0x2b131d,0x2c131c,0x2d131b,0x2f1319,0x2f1318,0x301417,0x331413,0x341412,0x351410,0x36150f,0x39150a,0x3a1609,0x3d1604,0x3e1702,0x430042411804,0x640061421807,0x7b0077431809,0x81007c43180a,0x95008f44180c,0x96008f44190c,0x9b009444190d,0xb400aa451910,0xba00ae451911,0xc000b2451912,0xd200c1461914,0xd300c3461a14,0xd800c7461a15,0xde00cb461a16,0xe400d0461a17,0xea00d4461a18,0xf000d8461a19,0xf100da461b19,0xf700de461b1a,0xfd00e2461b1b,0x10300e6461b1c,0x10900ea461b1d,0x10f00ee461b1e,0x11500f2461b1f,0x11b00f5461b20,0x12300fc461c21,0x1290100461c22,0x12f0103461c23,0x1350107461c24,0x13b010a461c25,0x1370107451c25,0x13d010a451c26,0x144010e451c27,0x1450111451d27,0x14c0115451d28,0x14e0115441d29]
  | 64 => #[0x1540118441d2a,0x15b011b441d2b,0x1570118431d2b,0x15d011b431d2c,0x164011f431d2d,0x1660123431e2d,0x1690123421e2e,0x16f0126421e2f,0x1720127411e30,0x179012a411e31,0x17c012a401e32,0x181012f3f1f33,0x18801323f1f34,0x184012f3e1f34,0x18a01323e1f35,0x187012f3d1f35,0x18d01323d1f36,0x18a012f3c1f36,0x19001333c1f37,0x18f01353b2037,0x19601383b2038,0x19201353a2038,0x1960135392039,0x19d013939203a,0x199013638203a,0x195013337203a,0x19f013b37213b,0x19c013936213b,0x1a3013c36213c,0x19f013935213c,0x19b013734213c,0x19f013733213d,0x1a2013c33223d,0x19e013a32223d,0x1a2013a31223e,0x19e013830223e,0x19b01352f223e,0x1a201392f223f,0x19f01362e223f,0x19a01352c233f,0x19601322b233f,0x192012f2a233f,0x18e012e28243f,0x18a012b27243f,0x17d012326243e,0x180012726253e,0x17c012425253e,0x179011f25243e,0x178012024253e,0x16f011b24253d,0x16b011723253d,0x16e011b23263d,0x165011623263c,0x162011223253c,0x160011222263c,0x157010c22263b,0x152010821263b,0x149010121263a,0x13f00fb212639,0x14200ff212739,0x13d00fa202739,0x13400f3202738,0x12a00ec202737,0x11f00e5202736]
  | 65 => #[0x11500dd202735,0x11800e0202835,0x10d00d8202834,0x10300d0202833,0xf800c7202832,0xec00be202831,0xf300c4212831,0xe700bb212830,0xea00be212930,0xde00b521292f,0xcf00a721282e,0xd200ab21292e,0xcd00a722292d,0xc1009d22292c,0xb3009122292b,0xae008e23292a,0xa00081232929,0x940077232a28,0x8e0073242a27,0x7d0064242a26,0x780060252a25,0x64004e252a24,0x5e0049262a23,0x410030272b21,0x340024282a20,0x282b1f,0x292b1e,0x292b1d,0x2a2b1c,0x2b2b1a,0x2d2c17,0x2e2c16,0xe600e04b3010,0x11201074e3015,0x11d01104f3016,0x151013d53311c,0x1700156553120,0x179015e563121,0x17f0162563122,0x1980176583225,0x19e017b583226,0x1a80181593227,0x1ae0185593228,0x1b7018c5a3229,0x1bd01905a322a,0x1c601965b322b,0x1cc019a5b322c,0x1d601a25c332d,0x1dd01a65c332e,0x1e301aa5c332f,0x1e901ad5c3330,0x1f201b35d3331,0x1f801b65d3332,0x1ff01b95d3333,0x20501bc5d3334,0x20b01c05d3335,0x20d01c25d3435,0x21301c65d3436,0x21a01c95d3437,0x22001cc5d3438,0x22601ce5d3439,0x22b01d05c343a,0x23301d65c353b,0x23101d25c343b]
  | 66 => #[0x23701d75b353c,0x23e01d95b353d,0x23b01d85a353d,0x23f01d959353e,0x23d01d758353e,0x23f01db58363e,0x23b01d657353e,0x23a01d553363f,0x23701d452363f,0x23501d251363f,0x23701d551373f,0x23401d350373f,0x22801cc4e373e,0x22601ca4d373e,0x21c01c54c373d,0x21901c34b373d,0x21701c14a373d,0x21001bd4a373c,0x20f01be49383c,0x20301b548373b,0x20501b748383b,0x20201b547383b,0x1fa01b147383a,0x1f801af46383a,0x1f001aa463839,0x1ee01a8453839,0x1e301a1443838,0x1e0019e433838,0x1d90199433837,0x1ce0192423836,0x1c4018a413835,0x1b90182403834,0x1ba0185403934,0x1af017c3f3933,0x1a701763f3932,0x1a401733e3932,0x19c016d3e3931,0x19401683e3930,0x19001643d3930,0x189015e3d392f,0x18101583d392e,0x17d01553c392e,0x175014f3c392d,0x16801443b392c,0x160013e3b392b,0x15401333a392a,0x14c012d3a3929,0x14401283a3a28,0x13c01213a3a27,0x13b011f3a3927,0x12f0115393a26,0x126010e393a25,0x11e0106393a24,0x11500ff393a23,0x10c00f8393a22,0x10600f2383a22,0xfd00ea383a21,0xf400e2383a20,0xeb00da383a1f,0xe200d2383a1e,0xd800c9383a1d,0xcf00c1383a1c,0xc500b8383a1b,0xbb00ae383a1a]
  | 67 => #[0xb000a5383a19,0xa5009b383a18,0x9a0091383a17,0x8f0086383a16,0x84007b383b15,0x75006e393a13,0x76006f393b13,0x680062393b12,0x5a0054393b11,0x480044393b10,0x1900163a3b0d,0x3a3b0c,0x3a3b0b,0x3b3b09,0x3b3b08,0x3c3b06,0x3d3b03,0xac00a9463d0b,0xc000bc473d0d,0xd300ce483d0f,0xdf00da493d10,0xe600e0493d11,0xf200eb4a3d12,0xfd00f64b3d13,0x10300fb4b3d14,0x10f01064c3d15,0x12001154d3d17,0x12b011f4e3d18,0x13501294f3d19,0x13c012e4f3d1a,0x1460137503d1b,0x20301cf613e30,0x20c01d6623e31,0x21e01e2643e33,0x22701e7653e34,0x23001ed663e35,0x23901f2673e36,0x22001df603d35,0x21401d75e3d34,0x20401cc5d3d32,0x20201ca5c3d32,0x1f801c45b3d31,0x1ef01bd5a3d30,0x1e601b6593d2f,0x1dc01af583d2e,0x1d501ab583d2d,0x1d201a8573d2d,0x1cc01a3573d2c,0x1c901a1563d2c,0x1c2019c563d2b,0x1b90194553d2a,0x1af018d543d29,0x1a50185533d28,0x1910174513d26,0x16c01554e3d22,0x16501504e3d21,0x680066413c08,0x3f3c04,0x1c001b3f3c05,0xb200ab3f3b13,0xbb00b33f3b14,0xc300bb3f3b15,0xcc00c23f3b16,0xd400ca3f3b17]
  | 68 => #[0xe300d8403b18,0xeb00df403b19,0xf300e6403b1a,0xfb00ed403b1b,0x10300f4403b1c,0x10800f9413b1c,0x1100100413b1d,0x1180107413b1e,0x11f010d413b1f,0x1240112423b1f,0x12c0118423b20,0x133011f423b21,0x13f0129433b22,0x147012f433b23,0x1510138443a24,0x159013f443b25,0x1610145443b26,0x1640148453a26,0x16b014e453a27,0x1760157463a28,0x17d015c463a29,0x1810160473a29,0x1880165473a2a,0x18f016b473a2b,0x193016e483a2b,0x19a0173483a2c,0x19d0176493a2c,0x1a4017c493a2d,0x1af01844a3a2e,0x1b9018c4b3a2f,0x1c001914b3a30,0x1c301934c3a30,0x1ca01984c3a31,0x1cd019b4d3a31,0x1d401a04d3a32,0x1de01a74e3a33,0x1e701ac4f3934,0x1f101b2503935,0x1fa01b9513936,0x1fd01bb523936,0x20401bf523937,0x20701c2533937,0x20e01c6533938,0x21001c8543938,0x21701cb543939,0x21a01ce553939,0x22301d356393a,0x22d01d957393b,0x22f01db58393b,0x23801e059393c,0x23701dd59383c,0x23901df5a383c,0x24201e35b383d,0x24501e55c383d,0x25001eb5e383e,0x25201ed5f383e,0x26301f364373f,0x26501f465373f,0x25e01f265373e,0x26101f366373e,0x25f01f066363e,0x25901ed66363d,0x25201eb66363c,0x24c01e966363b]
  | 69 => #[0x24501e666363a,0x23e01e1663539,0x23f01e4663639,0x23701de663538,0x22801d7653536,0x22201d5653535,0x21301cd643533,0x20b01c8633532,0x20301c2633431,0x1ec01b461342e,0x1dd01ab60342c,0x1c401995e3329,0x165014f55321e,0x11e01124f3216,0x10200f94d3113,0xa400a146310a,0x392f09,0x352e10,0x342e11,0x342e12,0x332e13,0x332e14,0x322e15,0x322d15,0x312e17,0x312d17,0x330028302d19,0x5100442f2d1b,0x6500562f2d1c,0x7900682e2d1e,0x8800762e2d1f,0x8600742e2c1f,0x8a00762d2c20,0x9800832d2c21,0xa5008f2d2c22,0xb1009a2d2c23,0xb5009c2c2c24,0xc100a72c2c25,0xcc00b12c2c26,0xd700ba2c2c27,0xe200c32c2c28,0xe000c12c2b28,0xeb00c92c2b29,0xe400c32b2b29,0xee00cc2b2b2a,0xf900d42b2b2b,0x10300dc2b2b2c,0x10d00e42b2b2d,0x11600ec2b2b2e,0x11400e92b2a2e,0x12000f32b2b2f,0x12500f82c2b2f,0x12c00fd2c2a30,0x13501032c2a31,0x13e010a2c2a32,0x14701112c2a33,0x155011b2d2a34,0x15d01212d2a35,0x15b011e2d2935,0x16401242d2936,0x16801282e2936,0x171012d2e2937,0x17901332e2938,0x17d01362f2938]
  | 70 => #[0x185013b2f2939,0x18301382f2839,0x189013f302939,0x191014430293a,0x18f014030283a,0x193014331283a,0x19b014831283b,0x19f014b32283b,0x1a7014f32283c,0x1aa015233283c,0x1b6015934283d,0x1b3015534273d,0x1b7015835273d,0x1c2015e36273e,0x1c5016137273e,0x1c9016438273e,0x1c6015f38263e,0x1d701693b263f,0x1db016c3c263f,0x1de016e3d263f,0x1e2016d3f253f,0x1e5016f40253f,0x1e5016c41243f,0x1e8017141253f,0x1e1016f41253e,0x1e1016b42243e,0x1e4016d43243e,0x1e7016f44243e,0x1e0016d44243d,0x1e3016e45243d,0x1e6017046243d,0x1df016e46243c,0x1dd016946233c,0x1df016a47233c,0x1dc016a48233b,0x1de016c49233b,0x1d8016a49233a,0x1d901664a223a,0x1d201644a2239,0x1d501664b2239,0x1cf01644b2238,0x1cb01644c2237,0x1c501624c2236,0x1c6015e4d2136,0x1c0015c4d2135,0x1ba015a4d2134,0x1bd015c4e2134,0x1b6015a4e2133,0x1b001584e2132,0x1aa01564e2131,0x1ab01534f2031,0x1a501514f2030,0x1a0014f4f202f,0x19a014d4f202e,0x194014a4f202d,0x18e01484f202c,0x18601414f1f2b,0x18a0144501f2b,0x1840142501f2a,0x17e013f501f29,0x178013d501f28,0x173013a501f27,0x16d0137501f26,0x16401314f1f25]
  | 71 => #[0x162012e4f1e25,0x15c012b4f1e24,0x15701294f1e23,0x15101264f1e22,0x14c01234f1e21,0x14601204f1e20,0x13d01194e1e1f,0x13601134e1d1e,0x13001104e1d1d,0x12b010d4e1d1c,0x12101054d1d1b,0x11c01024d1d1a,0x11600fe4d1d19,0x10c00f64c1d18,0x10700f34c1d17,0x10600f14c1c17,0xf100e14b1c14,0xe100d44a1c12,0xd100c7491c10,0x9d0099461b0a,0x8b0088451b08,0x770075441a06,0x630062431a04,0x3c1903,0x3a1806,0x381808,0x36180b,0x720031151039,0x7c0034140f3b,0x8c003d140f3c,0x7e0033140e3c,0x8e003c140e3d,0x9c0044140e3e,0x990040150d3e,0xaf004d160d3f,0xab0048170c3f,0xb4004d180c3f,0xb8004c1a0b3f,0xbf00511b0b3f,0xb5004c1b0b3e,0xb000451c0a3e,0xb8004a1d0a3e,0xb6004a1e0a3d,0xa8003f1e093d,0xbe004e1f0a3d,0xb100431f093d,0xaf004320093c,0xb7004821093c,0xae004421093b,0xb6004822093b,0xa7003c22083b,0xb0004123083b,0xa6003d23083a,0xaf004124083a,0xae0042250839,0xad0043260838,0xad0044270837,0x9e0038270737,0xa7003c280737,0xa7003d290736,0xa7003e2a0735,0x9800332b0634,0x9900342c0633,0xa200382d0633]
  | 72 => #[0x9900362d0632,0x9a00372e0631,0x9b00392f0630,0x8e002e30052f,0x90003031052e,0x91003232052d,0x8a002f32052c,0x83002733042c,0x7c002433042b,0x7f002734042a,0x820029350429,0x7b0027350428,0x86002b360428,0x7f0029360427,0x770027360426,0x82002b370426,0x6a001d370325,0x6f001f380324,0x68001d380323,0x750022390323,0x6e0020390322,0x67001f390321,0x510011390221,0x6d00223a0320,0x5300123a021f,0x6100173b021f,0x5b00163b021e,0x5500143b021d,0x5d00173c021c,0x5700163c021b,0x5100153c021a,0x49000b3d011a,0x43000b3d0119,0x3d000a3d0118,0x4b000d3e0117,0x46000c3e0116,0x40000c3e0115,0x3e0015,0x3a000b3e0114,0x4a000e3f0113,0x3f0012,0x3f0011,0x3f0010,0x40000d,0x40000c,0x40000b,0x40000a,0x400009,0x370117,0x360217,0x360218,0x350219,0x35021a,0x34021b,0x34021c,0x33021c,0x33031d,0x33031e,0x32021e,0x32031f,0x31031f,0x310320,0x300321,0x2f0322]
  | 73 => #[0x2f0323,0x2e0423,0x2e0424,0x2d0425,0x2c0426,0x2c0427,0x2b0427,0x2b0428,0x2a0428,0x2a0429,0x290429,0x29052a,0x28052a,0x28052b,0x27052c,0x26052d,0x25062e,0x24062f,0x230630,0x220631,0x210632,0x200633,0x200733,0x1f0734,0x1e0734,0x1e0735,0x1d0735,0x1d0736,0x1d0836,0x1c0836,0x1c0837,0x1b0837,0x1a0838,0x190839,0x18083a,0x16000118093a,0x17093a,0x16093b,0x15093c,0x14093c,0x90000140a3c,0x1b0002130a3d,0x260004120a3e,0x370009110b3e,0x3e000c100b3f,0x1e00061c132f,0x20142a,0x211429,0x221428,0x231427,0x251425,0x261523,0x271522,0x281521,0x291520,0x2b161e,0x2b151d,0x2c161c,0x2d161b,0x2f1619,0x2f1618,0x301717,0x331713,0x341712]
  | 74 => #[0x351710,0x36180f,0x3a1809,0x3d1904,0x3e1902,0x430042411b04,0x650063421b07,0x7c0079431b09,0x82007e431b0a,0x970091441b0c,0x970092441c0c,0x9d0096441c0d,0xb600ad451c10,0xbc00b1451c11,0xc200b6451c12,0xd400c6461c14,0xd500c7461d14,0xdb00cb461d15,0xe100d0461d16,0xe700d4461d17,0xed00d9461d18,0xf300dd461d19,0xf900e2461d1a,0xff00e6461d1b,0x10700ec461e1c,0x10d00f1461e1d,0x11300f5461e1e,0x11900f9461e1f,0x11f00fd461e20,0x1260101461e21,0x12c0105461e22,0x1320109461e23,0x134010c461f23,0x13a0110461f24,0x1400114461f25,0x13c0110451f25,0x1420114451f26,0x1490118451f27,0x14f011b451f28,0x152011c441f29,0x153011f442029,0x15a012344202a,0x160012644202b,0x15d012343202b,0x163012743202c,0x16a012a43202d,0x16d012b42202e,0x173012e42202f,0x175013242212f,0x1790133412130,0x17f0136412131,0x1830137402132,0x18501373f2133,0x18c013b3f2134,0x18801383e2134,0x18b013c3e2234,0x192013f3e2235,0x18e013c3d2235,0x19501403d2236,0x191013d3c2236,0x19801403c2237,0x194013e3b2237,0x19b01413b2238,0x198013e3a2238]
  | 75 => #[0x19a01423a2338,0x19e0143392339,0x1a5014739233a,0x1a1014438233a,0x19d014137233a,0x1a5014537233b,0x1a1014236233b,0x1ab014a36243c,0x1a7014735243c,0x1a4014534243c,0x1a8014633243d,0x1a4014332243d,0x1a8014431243e,0x1a7014630253e,0x1a4014130243e,0x1a301432f253e,0x1a401412d253f,0x1a0013e2c253f,0x197013a29263f,0x193013728263f,0x192013827273f,0x186012f26273e,0x182012c25273e,0x17e012924273e,0x175012324273d,0x178012724283d,0x173012323283d,0x16a011e23283c,0x166011a22283c,0x15d011422283b,0x15b011321293b,0x14f010921283a,0x151010d21293a,0x1480106212939,0x1430102202939,0x13900fb202938,0x12f00f3202937,0x12500ec202936,0x12800ef202a36,0x11d00e7202a35,0x11300df202a34,0x10800d7202a33,0xfd00ce202a32,0xf400c8202b31,0xfb00ce212b31,0xed00c2212a30,0xef00c5212b30,0xe400bb212b2f,0xd800b1212b2e,0xd300ae222b2d,0xc600a3222b2c,0xb90098222b2b,0xb60097232c2a,0xa8008b232c29,0x99007e232c28,0x940079242c27,0x84006b242c26,0x7e0066252c25,0x6b0055252c24,0x650050262c23,0x4a0038272d21,0x17000b282d1f,0x292d1e,0x292d1d]
  | 76 => #[0x2a2d1c,0x2b2d1a,0x2d2e17,0x2e2e16,0x11301094e3215,0x152013f53331c,0x1710159553320,0x17b0160563321,0x1810165563322,0x1990178583325,0x19f017c583326,0x1a90183593327,0x1aa0185593427,0x1b00189593428,0x1b901905a3429,0x1bf01945a342a,0x1c8019a5b342b,0x1ce019e5b342c,0x1de01a85c342e,0x1e401ac5c342f,0x1eb01b25c3530,0x1ed01b25d3430,0x1f401b85d3531,0x1fb01bb5d3532,0x20101be5d3533,0x20801c25d3534,0x20e01c55d3535,0x21401c85d3536,0x21b01cc5d3537,0x21c01ce5d3637,0x22301d25d3638,0x22101cf5d3538,0x22901d55d3639,0x22e01d65c363a,0x23401d95c363b,0x23901da5b363c,0x23f01dd5b363d,0x23d01db5a363d,0x23e01de5a373d,0x24301e059373e,0x24001de58373e,0x23e01dc57373e,0x24001dc55373f,0x23e01da54373f,0x23801d851383f,0x23601d750383f,0x22a01cf4e383e,0x22701cd4d383e,0x22001ca4d383d,0x21e01c84c383d,0x21b01c64b383d,0x21d01c94b393d,0x21a01c74a393d,0x21301c24a393c,0x21001c049393c,0x20601ba48393b,0x20301b847393b,0x1fc01b347393a,0x1f901b146393a,0x1f201ad463939,0x1ef01aa453939,0x1e501a3443938,0x1e201a1433938,0x1da019c433937]
  | 77 => #[0x1d00194423936,0x1d10197423a36,0x1c5018d413935,0x1c7018f413a35,0x1bc0187403a34,0x1b1017e3f3a33,0x1a901783f3a32,0x1a501753e3a32,0x19d016f3e3a31,0x196016a3e3a30,0x19201663d3a30,0x18a01603d3a2f,0x182015a3d3a2e,0x17e01563c3a2e,0x17601503c3a2d,0x16a01463b3a2c,0x16201403b3a2b,0x15501353a3a2a,0x14d012e3a3a29,0x14601293a3b28,0x13d01223a3b27,0x1300116393b26,0x127010f393b25,0x11f0108393b24,0x1160100393b23,0x10d00f9393b22,0x10800f3383b22,0xfe00eb383b21,0xf500e3383b20,0xec00db383b1f,0xe300d3383b1e,0xd900ca383b1d,0xcf00c2383b1c,0xc600b9383b1b,0xbb00af383b1a,0xb100a6383b19,0xa6009c383b18,0x9b0092383b17,0x900087383b16,0x84007c383c15,0x770070393c13,0x690063393c12,0x5a0055393c11,0x490045393c10,0x1b00183a3c0d,0x3a3c0c,0x3a3c0b,0x3b3c09,0x3b3c08,0x3c3c06,0x3d3c03]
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
  k < 4979 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4960 : ∀ i : Fin 19, validPacked (4960+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4979) : validPacked i := by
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
  have hh := validCert_4960 ⟨i-4960,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨366,73,768,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1800170017001600160015001400140013001200110010000f000e000e000d,0x2500250024002400230022002200210020001f001e001d001c001b001a0019,0x32003200310030002f002e002e002d002c002b002b002a0029002800270026,0x3d003d003c003c003b003a0039003800380037003700360035003500340033,0x46004500450045004400440044004300430042004100410040003f003f003e,0x4e004d004c004c004c004b004b004a00490049004800480047004700460046,0x530052005000510051005000500050004f004f004f004f004f004e004e004e,0x55005500550055005500550055005500550054005400540054005300520053,0x58005800570056005600560056005600560056005600560055005500560055,0x5d005d005d005c005b005b005b005b005a0059005900590059005800580058,0x6400640064006300630063006300620062006100610060005f005f005f005e,0x6d006d006d006c006c006b006a006900680068006800670067006600650065,0x780077007700760075007400740073007300720072007100700070006f006e,0x8300820081008100800080007f007e007d007c007c007b007b007a007a0079,0x90008f008f008e008d008c008c008b008a0089008800870086008500850084,0x9b009a00990099009800970097009600950095009400930093009200920091,0xa700a700a600a500a500a400a400a300a200a100a100a0009f009e009d009c,0xb200b100b000b000af00ae00ae00ad00ac00ab00ab00ab00aa00a900a900a8,0xbe00bd00bc00bb00bb00ba00b900b800b700b600b600b500b400b300b300b2,0xcb00ca00c900c900c800c700c600c500c500c400c300c200c100c000c000bf,0xd400d300d300d200d200d100d100d000cf00cf00ce00ce00cd00cc00cc00cb,0xdd00dd00dc00db00da00da00d900d900d800d800d700d700d600d500d500d5,0xe500e500e400e400e400e300e300e200e200e100e000e000df00de00de00de,0xee00ee00ed00ed00ec00eb00eb00ea00ea00e900e800e800e800e700e700e6,0xf600f500f400f400f300f200f200f200f100f100f000f000f000ef00ef00ef,0xfc00fc00fc00fb00fb00fa00f900f900f900f800f800f800f800f700f700f6,0x1000101010000ff00ff00ff00ff00fe00fe00fe00fe00fe00fd00fd00fd00fc,0x105010501050105010401040104010301030103010301030102010201010100,0x10d010d010c010b010a01090107010701080107010601060106010601060105,0x1130113011301120112011201110110010f010f010f010e010e010e010e010d,0x11c011c011c011b011a011a011a011901190118011701160115011501140114,0x1280127012601250124012301230122012101200120011f011e011e011e011d,0x1320132013101300130012f012f012e012d012c012b012b012a012901290128,0x140013f013e013d013c013b013b013a01390139013801370136013501340133,0x14e014e014d014c014b014a0149014801470146014501440143014201420141,0x15d015c015b015a01590158015701570156015501540153015201510150014f,0x16b016a01690168016701660165016401630162016201610160015f015f015e,0x1780177017601760175017401740173017201710170016f016e016d016d016c,0x184018301820182018101800180017f017f017e017d017c017b017a01790178,0x18e018d018d018c018c018b018b018a018a0189018901880188018701860185,0x1960196019501950195019401940193019301920192019101910190018f018f,0x19e019e019d019d019d019c019b019b019a019a019a01990199019801970197,0x1a701a701a701a601a501a501a501a401a301a301a301a201a101a101a0019f,0x1b001af01af01ae01ae01ae01ae01ad01ad01ac01ab01ab01ab01aa01a901a8,0x1b501b601b501b401b401b401b301b301b301b201b201b101b101b101b001b0,0x1be01be01bd01bc01bc01bb01bb01bb01ba01ba01ba01b901b901b901b801b7,0x1c801c701c701c601c601c501c401c301c301c301c201c101c101c001c001bf,0x1ce01cd01cd01cd01cc01cc01cb01ca01ca01ca01c901c901c901c801c801c8,0x1d701d701d701d601d501d501d401d301d301d201d101d101d001cf01cf01ce,0x1e101e101e001e001df01df01de01de01dd01dd01dc01db01da01d901d801d8,0x1eb01eb01ea01ea01e901e801e801e701e701e601e601e501e401e401e301e2,0x1f601f601f501f501f401f301f201f101f001f001ef01ef01ee01ed01ed01ec,0x203020202020201020001ff01fe01fd01fd01fc01fb01fa01f901f801f801f7,0x21202110210020f020e020d020c020b020a0209020902080207020602050204,0x220021f021f021e021d021c021b021a02190218021702160215021402140213,0x22c022b022b022a022902280228022702270226022502240223022202220221,0x23a023902380237023602350235023402330232023202310230022f022e022d,0x2490248024702460245024502440243024202410240023f023e023d023c023b,0x254025302520252025102500250024f024f024e024d024c024b024a024a0249,0x26102600260025f025e025d025c025c025b025a025a02590258025702560255,0x26a026a026a0269026802680268026702660266026502640263026202620262,0x26f026f026e026e026e026d026d026d026d026d026c026c026c026c026b026a,0x273027302730273027302710271027202720271027002700270026f026f026f,0x279027902780277027702770277027602760276027602750275027502740273,0x28302820281028102800280027f027e027e027d027c027b027b027a027a027a,0x28e028d028c028b028b028a028a028902890288028702870286028502840283,0x2980298029702960295029402940293029302920291029102900290028f028e,0x2a302a202a102a0029f029e029d029c029c029b029b029a029a029a02990299,0x2ae02ad02ad02ac02ab02ab02aa02a902a802a702a602a602a502a402a402a3,0x2bc02bb02bb02ba02b902b802b702b602b502b402b402b302b202b102b002af,0x2c802c702c702c602c502c502c402c302c302c202c102c002bf02be02be02bd,0x2d502d402d402d302d202d202d102d002cf02cf02ce02cd02cc02cb02ca02c9,0x2e002df02de02dd02dc02db02db02da02da02d902d802d802d702d702d702d6,0x2ed02ec02ec02eb02ea02e902e802e702e702e602e502e502e402e302e202e1,0x2fb02fa02f902f802f702f702f602f502f402f302f202f102f002ef02ee02ee,0x3080307030603060305030403040303030203010301030002ff02fe02fd02fc,0x31603160315031403130313031203110310030f030e030d030c030b030a0309,0x32103200320031f031e031d031d031c031c031b031a031a0319031803170317,0x32a032a03290328032703270326032503250324032403240323032303230322,0x3320332033103300330032f032e032e032e032d032d032c032b032b032b032a,0x338033703370337033703370337033703360336033503340334033403340333,0x339033903390339033903390338033803380338033803380338033803370338,0x33f033e033d033d033d033c033c033b033b033b033a033a033a033a033a0339,0x3460345034503450344034403430343034203410341034103400340033f033f,0x35103510350034f034e034d034d034c034b034b034a03490349034803470346,0x35d035c035c035b035a03590358035703570356035503540354035303520352,0x36b036a036903680367036603660365036403630363036203610360035f035e,0x3780377037703760375037403730372037103700370036f036e036d036c036c,0x3860385038403830382038203810380037f037e037d037c037b037b037a0379,0x39403930393039203910390038f038e038d038c038b038a0389038803880387,0x39f039e039d039c039b039a039a039903980398039803970397039603950395,0x3ac03ab03ab03aa03a903a803a703a603a503a403a303a203a203a103a003a0,0x3b803b703b603b503b503b403b303b303b203b103b103b003af03ae03ad03ad,0x3c203c103c103c003bf03bf03be03be03bd03bc03bc03bb03bb03ba03b903b9,0x3ce03cd03cc03cb03ca03c903c903c803c703c603c503c403c403c303c303c2,0x3d903d903d803d703d703d603d503d403d403d303d203d203d103d003cf03cf,0x3e403e303e303e203e203e103e003e003df03de03dd03dd03dc03db03db03da,0x3ed03ec03eb03ea03ea03ea03e903e903e803e803e703e603e603e603e503e5,0x3f603f603f603f503f403f403f303f203f103f103f103f003ef03ef03ee03ee,0x3fd03fd03fd03fc03fc03fb03fb03fb03fa03fa03f903f803f803f803f703f7,0x4050405040404030402040204020402040104010401040003ff03ff03fe03fd,0x40c040c040c040b040b040b040a040904080408040804070406040604060406,0x413041304130412041204120412041104110410040f040f040e040e040e040d,0x41c041c041b041a041904180418041704170416041604150415041504140414,0x42704270426042504240423042204220421042104200420041f041e041d041d,0x43104300430042f042e042e042d042d042c042b042b042a042a042904290428,0x43e043d043d043c043b043a0439043804370436043504340433043304320431,0x44b044a044a044904480447044704460445044404430442044104400440043f,0x45904580457045604550455045404530452045104510450044f044e044d044c,0x46704660465046404630462046204610460045f045f045e045d045c045b045a,0x47504740473047204710470046f046f046e046d046d046c046b046a04690468,0x48204810480047f047e047d047d047c047b047a047a04790478047704770476,0x48e048d048c048b048b048a0489048804880487048604860485048404830483,0x496049604950495049504940494049304920491049104900490048f048f048e,0x49d049d049c049b049b049a049a049a049a0499049904980498049704970497,0x4a404a304a304a204a204a104a104a104a104a004a004a004a0049f049f049e,0x4aa04aa04aa04a904a904a904a904a804a704a704a704a704a704a604a504a4,0x4b004b004b004af04af04ae04ae04ae04ad04ad04ad04ad04ac04ac04ab04aa,0x4b704b704b704b604b604b604b604b504b504b304b404b304b204b104b104b0,0x4bf04bf04bf04be04be04be04bd04bc04bb04ba04ba04b904b904b904b804b8,0x4c804c804c704c604c504c404c404c404c304c304c304c204c204c204c104c0,0x4d104d104d004cf04ce04cd04cd04cc04cb04ca04ca04ca04c904c904c904c8,0x4da04d904d904d904d804d704d704d604d604d504d404d404d304d304d204d2,0x4e504e404e404e304e304e204e104e004df04df04df04de04dd04dd04dc04db,0x4ef04ee04ee04ed04ec04ec04eb04eb04ea04e904e904e804e704e704e604e6,0x4fb04fa04f904f804f704f604f604f504f404f404f304f204f204f104f104f0,0x50705060505050405030503050205010500050004ff04fe04fd04fc04fb]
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

def localPhase1 : Phase := ⟨366,36,832,32⟩
def refs1 : Array ℕ := #[0x51205110510050f050e050d050d050c050b050a050a050900a900a9050800ab,0x51e051d051d051c051c051b051a051a05190518051705160515051405140513,0x52c052b052a052905280527052705260525052405230523052205210520051f,0x539053805370537053605350535053505340533053205310530052f052e052d,0x5450544054305430542054205410540053f053e053e053d053c053b053b053a,0x54d054c054c054c054b054b054b054a054a0549054905490548054705470546,0x55605550555055405540553055305520551055105510550054f054e054d054d,0x55d055d055b055b055b055b055c055b055a0559055905580558055705570556,0x55e055e055e055e055e055e055e055e055e055d055d055d055d055d055d055d,0x5600560055f055f055f055f055e055e055e055e055e055e055e055e055e055e,0x565056405640563056305620562056205620561056105610561056105610560,0x56d056c056c056b056a056a056a056905690569056805670567056605660565,0x578057705770576057505740574057305730572057205710570056f056e056e,0x5840583058305820582058105810580057f057e057d057c057b057b057a0579,0x59205910590058f058e058d058c058b058a0589058805870586058505850584,0x59f059e059e059d059c059b059b059a05990598059805970596059505940593,0x5ad05ad05ac05ab05aa05a905a805a705a605a505a405a305a205a105a105a0,0x5b805b805b705b605b605b505b505b405b305b205b205b105b005b005af05ae,0x5c200b105c105c105c005bf05bf05be05bd05bc05bc05bc05bb05ba05ba05b9,0xbe00bc00bc00bb05c500ba00b900b800b700b600b605c405c300b300b305c2,0x5ce05cd05cc05cc05cb05ca05c905c805c805c700c200c200c105c605c600bf,0x5d800d305d705d605d605d505d505d405d305d205d105d105d005cf05cf05ce,0xdd00dd00dc00db00da00da00d900d900d800d800d700d700d600d500d505d9,0x5de00e505dd05dd05dd05dc05dc05db00e205da05da00e000df00de00de00de,0xee00ee00ee00ed00ec00eb00eb05e000ea00e900e900e800e800e700e705df,0xf600f500f600f400f300f200f200f200f100f100f100f000f000ef00ef00ef,0xfc00fc00fc00fc00fb00fa00fa00f900f900f900f800f800f800f700f705e1,0x101010101010101010105e200ff00ff00ff00fe00fe00fe00fe00fd00fd00fd,0x5e305e305e305e3010401040104010401040104010401030102010201020102,0x5e705e7010901090109010905e605e605e605e605e505e405e405e505e405e3,0x5ec05ec05eb05ea05ea05ea01100110010f05e905e905e805e805e805e805e7,0x5f305f405f3011b05f205f205f2011905f105f005f005ef05ef05ee05ed05ed,0x600012705ff05fe05fd05fc05fc05fb05fa05fa05f905f805f705f605f605f5,0x60b060a0609060806080607060706060605060506040603012a060206010600,0x6150615061406130612061106110610060f060f0138060e060e060d060d060c,0x622062206210620061f061e061d061d061c0146061b061a0619061806170616,0x62e062d062c062b062b062a0158015806290628062806270626062506240623,0x63c063b063a063906380637063606350634063306330632063106300630062f,0x64906480647064606450644064306420642064106400640063f063e063e063d,0x65406540653065206510650064f064e064e064d064c064c064b064a064a0649,0x65e065d065d065c065c065b065a065906590658065806570657065606560655,0x666066606650665066506640663066206620661066106600660065f065f065f,0x66e066e066d066d066d066c066b066b066a066a066a06690668066706670667,0x67506750675067506740674067406730671067206710671067006700670066f,0x67d067c067c067c067b067b067b067a067a0679067806780677067706770676,0x684068406840683068306830682068206810681068106800680067f067e067e,0x68c068c068b068a068a06890689068906880688068806870687068606850685,0x696069506950694069306920691069006900690068f068e068d068d068d068d,0x69e069d069d069d069c069c069b069a069a0699069806980698069706970697,0x6a506a506a506a406a306a306a306a206a206a106a006a0069f069f069f069e,0x6ad06ad06ac06ac06ab06ab06aa06aa06a906a906a806a806a706a706a606a6,0x6b706b706b606b606b506b406b306b206b206b106b106b006af06af06af06ae,0x6c206c206c106c006bf06be06be06bd06bc06bc06bb06bb06ba06b906b906b8,0x6d106d006cf06ce06cd06cc06cb06ca06c906c806c806c706c606c506c406c3,0x6de06dd06dd06dc06db06da06d906d806d706d606d606d506d406d306d306d2,0x6eb06ea06ea06e906e806e806e706e606e506e406e306e206e106e006e006df,0x6f906f806f806f706f606f506f406f306f306f206f106f006ef06ee06ed06ec,0x7060705070507040703070207020701070006ff06fe06fd06fc06fb06fb06fa,0x715071407130712071107110710070f070e070d070c070b070a070907080707,0x720071f071e071e071d071c071c071b071b071a071907180717071607160715,0x72c072b072a072a072907290728072807270726072607250724072307220721,0x7340734073407340733073207310730073007300730072f072e072d072d072d,0x739073907380738073807370737073707370737073607350735073607350734,0x73e073e073e073d073d073d073c073c073b073b073b073b073b073a073a0739,0x74507440743074207410741074107410741073f073f07400740073f073e073e,0x74c074b074b074a074a07490748074807470747074707460746074607450745,0x75807570756075507550754075307530752075107510750074f074e074d074d,0x761076107610760075f075e075e075d075c075b075a075a0759075907590758,0x76c076b076a0769076807670767076607660765076507640763076307620762,0x777077607760775077407740773077207710770076f076f076e076d076d076c,0x785078407840783078207810780077f077e077d077d077c077b077a07790778,0x79207910790078f078e078e078d078c078c078b078a07890788078707870786,0x79d079c079c079b079a079a0799079807970797079607960795079407940793,0x7aa07a907a907a807a707a607a507a407a407a307a207a1079f07a0079f079e,0x7b507b407b407b307b207b107b107b007b007af07ae07ae07ad07ac07ac07ab,0x7bf07be07be07bd07bc07bc02f507bb07ba02f207b907b802ef07b707b607b6,0x7cb07ca07c907c807c707c607c6030207c507c407c307c207c107c102fc07c0,0x7d707d607d507d407d307d207d107d107d007cf07ce07ce07cd07cd07cc07cc,0x7e507e407e407e307e207e107e007df07de07dd07dc07dc07db07da07d907d8,0x7ee07ee07ed07ec07eb07eb07ea07e907e907e807e707e707e607e607e607e5,0x7f507f507f507f407f407f307f207f207f207f107f107f007ef07ef07ef07ee,0x7fc07fc07fb07fb07fb07fb07fa07fa07f907f907f907f807f807f807f707f6,0x7fe07fe07fe07fe07fe07fe07fd07fe07fe07fd07fd07fd07fd07fd07fc07fc,0x804080308020802080208010801080008000800080008000800080007ff07fe,0x80b080a080a080a080908090809080908080807080608060805080508040804,0x814081408130812081108100810080f080e080e080e080d080d080d080c080b,0x81f081e081e081d081c081b081b081a081a0819081808170817081608150815,0x82b082a08290828082708260826082508250824082408230823082208210820,0x838083708360835083408340833083208310830082f082e082d082d082c082c,0x8460845084408430842084208410840083f083e083d083c083b083b083a0839,0x855085408540853085208510850084f084e084d084c084b084a084908480847,0x860085f085e085d085c085b085b085a08590859085908580858085708560856,0x86d086c086c086b086a08690868086708660866086508640864086308620861,0x87a087908780877087708760875087508740873087208710870086f086e086e,0x88508840884088308820882088108810880087f087f087e087e087d087c087b,0x88e088d088d088d088c088b088b088b088a0889088808870887088608860885,0x8970896089508950895089408940893089308920892089208910890088f088f,0x8a108a008a008a0089f089e089d089d089c089c089b089a089a089908980898,0x8aa08a908a908a908a808a808a708a608a608a508a408a408a308a308a208a1,0x8b208b108b008b008af08af08af08ae08ae08ad08ad08ad08ac08ac08ab08aa,0x8b708b708b708b608b608b608b508b508b508b408b408b408b308b308b308b2,0x8be08be08be08bd08bd08bd08bb08bc08bc08bb08ba08b908b908b808b808b8,0x8c608c608c608c508c408c408c408c408c308c308c208c108c008bf08bf08be,0x8ce08ce08cd08cc08cc08cc08cc08cb08cb08ca08ca08ca08c908c808c708c7,0x8d808d708d608d508d408d308d308d208d208d108d108d008d008d008cf08cf,0x8e308e208e208e108e008df08de08de08dd08dd08dc08db08da08da08d908d9,0x8ee08ed08ed08ec08eb08eb08ea08e908e808e708e708e608e608e508e508e4,0x8fa08f908f808f708f608f608f508f408f408f308f208f108f008f008ef08ee,0x90709060906090509040903090309020901090008ff08fe08fd08fc08fc08fb,0x9160915091409130912091209110910090f090e090d090c090b090a09090908,0x92409230922092209210920091f091e091d091c091b091a0919091809170917,0x93109300930092f092f092e092d092c092b092a092909280927092609250925,0x93f093e093e093d093c093b093a093909380937093609350935093409330932,0x94a094909490948094809470947094609460945094409430942094109400940,0x953095309520952095109500950094f094f094e094d094c094c094b094b094a,0x95b095b095b095a095a09590957095809570956095609550955095409540954,0x9630962096109600960095f095f095f095f095e095e095e095e095d095c095c,0x969096809670967096709670966096509650965096509650964096309630963,0x96d096d096d096d096c096c096c096b096b096b096a096a096a096a09680969,0x974097409730973097209720972097109700970096f096f096f096e096e096e,0x97f097e097d097c097b097a097a097909780977097709770976097609750974,0x98809870986098609850985098509840983098209820981098009800980097f,0x993099209920991099009900990098f098e098d098c098b098a098a09890988,0x99c099b099b099b099a09990999099809980997099709970996099509940994,0x9a709a609a609a509a509a409a409a309a209a209a109a0099f099f099e099d,0x9b109b009b009af09ae09ae09ad09ad09ac09ab09ab09aa09a909a909a809a8,0x9bd09bc09bc09bb09ba09b909b909b809b709b709b609b509b509b409b309b2,0xab09c809c709c609c509c409c409c309c209c109c109c009bf09bf09be09bd]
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

def localPhase2 : Phase := ⟨366,36,864,32⟩
def refs2 : Array ℕ := #[0x9cb0511051009ca09c9050d050d050c050b050a050a050900a900a900aa00ab,0x9d709d609d609d509d509d409d309d309d209d109d009cf09ce09cd051409cc,0x52c09e209e10529052809e009e009df09de09dd09dc09dc09db09da09d909d8,0x539053805370537053605350535053505340533053205310530052f052f052d,0x9e30544054305430542054205410540053f053e053e053d053c053b053b053a,0x9ea09e909e909e909e809e8054b09e709e70549054909e609e50547054709e4,0x55609f209f209f109f109f009f009ef09ee09ee09ee09ed09ec09eb09ea09ea,0x55d055d055b055b055b055b055b055b055a055805580558055809f309f30556,0x55e055e055e055e055e055e055e055e055e055d055d055d055d055d055d055d,0x5600560055f055f055f055f055e055e055e055e055e055e055e055e055e055e,0x565056405640563056305620562056205620561056105610561056105610560,0x56d056c056c056b056a056a056a056905690569056805670567056605660565,0x57809f609f60576057509f509f50573057309f4057205710570056f056e056e,0xa010a000a0009ff09ff09fe09fe09fd09fc09fb09fa09f909f809f809f70579,0xa0a059105900a090a08058d058c0a070a0605890a050a040a030a020a020a01,0x59f059e059e059d059c059b059b059a05990598059805970596059505940a0b,0x5ad009a05ac05ab05aa05a905a805a705a605a505a405a305a205a105a105a0,0xa700a7050b00a500a500a400a40a0c00a200a100a105b105b0009e009d05ae,0xb200b100b000b000af00ae00ae00ad00ac00ab00ab00ab00aa00a900a900a8,0xbe00bd00bc00bb05c500ba00b900b800b700b600b600b500b400b300b300b2,0xcb00ca00c900c900c800c700c600c500c500c400c300c30a0d00c000c000bf,0xa100a0f00d300d200d200d100d100d000cf0a0e00ce00ce00cd00cc00cc00cb,0xa190a190a180a170a160a160a150a150a140a140a130a130a120a110a1100d5,0xe50a1f00e400e400e400e300e30a1e0a1d00e100e10a1c0a1b0a1a0a1a0a1a,0xa280a280a280a270a260a250a250a240a230a220a220a210a210a200a2000e7,0xa300a300a300a2f0a2e0a2d0a2c0a2c0a2b0a2b0a2b0a2a0a2a0a290a290a29,0xa360a360a360a360a350a340a340a330a330a330a320a320a320a310a310a31,0xa3c0a3c0a3c0a3c0a3c0a3b0a3b0a3b0a3b0a3a0a3a0a390a390a380a370a37,0xa410a410a410a410a400a400a3f0a3f0a3f0a3f0a3f0a3e0a3d0a3d0a3d0a3d,0xa460a450a440a440a440a440a430a430a430a430a420a420a420a420a420a41,0xa4d0a4d0a4c0a4b0a4b0a4b0a4a0a4a0a490a480a480a470a470a470a470a46,0xa560a560a560a550a540a540a540a530a520a510a510a500a500a4f0a4e0a4e,0xa630a620a610a600a5f0a5e0a5e0a5d0a5c0a5c0a5b0a5a0a590a580a580a57,0xa6f0a6e0a6d0a6c0a6c0a6b0a6a0a690a680a680a670a660a650a640a640a63,0xa7b0a7b0a7a0a790a780a770a760a750a740a740a730a720a720a710a710a70,0xa890a890a880a870a860a850a840a840a830a820a810a800a7f0a7e0a7d0a7c,0xa960a950a940a930a930a920a910a910a900a8f0a8f0a8e0a8d0a8c0a8b0a8a,0xaa40aa30aa20aa10aa00a9f0a9e0a9d0a9c0a9b0a9b0a9a0a990a980a980a97,0xab10ab00aaf0aae0aad0aac0aab0aaa0aaa0aa90aa80aa80aa70aa60aa60aa5,0xabb0abb0aba0aba0ab90ab80ab70ab60ab60ab50ab40ab40ab30ab20ab20ab1,0xac50ac40ac40ac30ac30ac20ac10ac00ac00abf0abf0abe0abe0abd0abd0abc,0xacd0acd0acc0acc0acc0acb0acb0aca0aca0ac90ac80ac70ac70ac60ac60ac6,0xad60ad60ad50ad50ad50ad40ad30ad30ad20ad20ad10ad00acf0ace0ace0ace,0xadd0add0add0add0adc0adc0adc0adc0adb0adb0adb0ada0ad80ad90ad80ad7,0xae70ae60ae50ae50ae40ae40ae40ae30ae30ae20ae10ae10ae00ae00adf0ade,0xaee0aee0aee0aed0aed0aec0aeb0aeb0aea0aea0aea0ae90ae90ae90ae80ae8,0xaf60af60af60af50af50af40af40af30af10af20af10af00af00aef0aef0aef,0xafe0afd0afd0afd0afc0afb0afb0afa0afa0afa0af90af80af70af70af70af7,0xb080b070b060b060b050b050b040b030b030b020b010b010b010b000aff0aff,0xb0f0b0f0b0f0b0e0b0d0b0d0b0c0b0b0b0b0b0a0b0a0b0a0b090b090b090b08,0xb170b170b160b160b150b150b140b140b130b130b120b120b110b110b100b10,0xb210b210b200b200b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1a0b1a0b190b18,0xb2d0b2d0b2c0b2b0b2a0b290b280b270b260b260b250b250b240b230b230b22,0xb3b0b3a0b3a0b390b380b370b360b350b340b330b320b310b300b2f0b2f0b2e,0xb490b480b480b470b460b450b440b430b420b410b410b400b3f0b3e0b3d0b3c,0xb560b550b550b540b530b530b520b510b500b4f0b4e0b4d0b4c0b4b0b4b0b4a,0xb640b630b620b610b600b5f0b5f0b5e0b5e0b5d0b5c0b5b0b5a0b590b580b57,0xb710b700b700b6f0b6e0b6d0b6d0b6c0b6b0b6a0b690b680b670b660b660b65,0xb800b7f0b7e0b7d0b7c0b7c0b7b0b7a0b790b780b770b760b750b740b730b72,0xb8c0b8b0b8a0b8a0b890b880b870b860b860b850b840b830b820b810b810b80,0xb980b970b960b960b950b950b940b940b930b920b920b910b900b8f0b8e0b8d,0xba00ba00ba00ba00b9f0b9e0b9d0b9c0b9c0b9c0b9c0b9b0b9a0b990b990b99,0xba50ba50ba40ba40ba40ba30ba30ba30ba30ba30ba20ba10ba10ba20ba10ba0,0xbaa0baa0baa0ba90ba90ba90ba80ba80ba70ba70ba70ba70ba70ba60ba60ba5,0xbb00baf0bae0bad0bac0bac0bac0bac0bac0bab0bab0bab0bab0bab0baa0baa,0xbb90bb80bb80bb70bb70bb60bb50bb40bb20bb30bb20bb10bb10bb10bb00bb0,0xbc50bc40bc30bc20bc20bc10bc00bc00bbf0bbe0bbe0bbd0bbc0bbb0bba0bba,0xbcd0bcd0bcd0bcc0bcb0bca0bca0bc90bc80bc80bc70bc70bc60bc60bc60bc5,0xbd80bd70bd70bd60bd50bd40bd30bd20bd20bd10bd10bd00bcf0bcf0bce0bce,0xbe40be30be20be10be00be00bdf0bde0bdd0bdc0bdb0bdb0bda0bd90bd90bd8,0xbf10bf00bf00bef0bee0bed0bec0beb0bea0be90be90be80be70be60be60be5,0xbfd0bfc0bfc0bfb0bfa0bfa0bf90bf80bf80bf70bf70bf60bf50bf40bf30bf2,0xc080c070c070c060c050c050c040c030c020c020c010c010c000bff0bff0bfe,0x7aa07a907a907a807a707a607a507a407a407a307a207a207a007a007a00c09,0xc0c0c0b07b402eb0c0a07b107b107b007b007af07ae07ae07ad07ac07ac07ab,0xc190c180c180c170c160c160c150c140c130c120c110c100c0f0c0e0c0d0c0d,0xc270c260c260c250c240c230c220c210c200c1f0c1e0c1d0c1c0c1c0c1b0c1a,0xc320c320c310c300c2f0c2e0c2d0c2d0c2c0c2b0c2a0c2a0c290c290c280c28,0xc3f0c3e0c3e0c3d0c3c0c3b0c3a0c390c380c370c360c360c350c340c340c33,0xc480c480c470c460c450c450c440c430c430c420c420c420c410c410c400c3f,0xc500c500c500c4f0c4f0c4e0c4d0c4c0c4c0c4b0c4b0c4a0c490c490c490c48,0xc570c570c560c560c560c560c550c550c540c540c540c530c530c530c520c51,0xc590c590c590c590c590c590c590c590c590c590c580c580c580c580c570c57,0xc5f0c5d0c5e0c5d0c5d0c5c0c5c0c5b0c5b0c5b0c5b0c5b0c5b0c5b0c5a0c59,0xb9b0b9c0b9c0b9c0c640c640c640c640c630c620c610c610c600c600c5f0c5f,0xc690c690b920c680c670b950b950c660b960b960b960c650c650c650b9a0b9b,0xb840b850b850b860c6c0b870b870c6b0c6b0c6a0b8c0b8d0b8d0b8e0b900b90,0xc740c730c720c710b7a0c700c700c6f0c6f0b7e0b7e0c6e0c6e0c6d0b810b83,0xc810c800c7f0c7e0c7d0c7d0c7c0c7b0c7a0c790c780c770c760c760c750c75,0xc8f0c8e0c8d0c8c0c8b0c8b0c8a0c890c880c870c860c850c840c840c830c82,0xb4d0c9d0c9d0c9c0c9b0c9a0c990c980c970c960c950c940c930c920c910c90,0xca20ca10ca00b430b440b460b460b470c9f0c9f0b480c9e0c9e0b4b0b4c0b4c,0xcaf0cae0cae0cad0cac0cab0caa0ca90ca80ca80ca70ca60ca60ca50ca40ca3,0xcba0cb90cb90cb80cb80cb70cb60cb60cb50cb40cb30cb20cb10cb10cb00cb0,0xcc60cc50cc40cc30cc20cc20cc10cc10cc00cbf0cbf0cbe0cbe0cbd0cbc0cbb,0xcd00ccf0ccf0ccf0cce0ccd0ccc0ccc0ccb0cca0cc90cc80cc80cc70cc70cc6,0xcda0cd90cd80cd80cd80cd70cd70cd60cd60cd50cd40cd40cd30cd20cd10cd1,0xce40ce30ce20ce20ce10ce00ce00ce00cdf0cdf0cde0cdd0cdd0cdc0cdb0cdb,0xced0cec0cec0cec0ceb0ceb0cea0ce90ce90ce80ce70ce70ce60ce60ce50ce4,0xcf40cf30cf30cf30cf20cf20cf10cf00cf00cef0cef0cef0cee0cee0cee0ced,0xcfb0cfb0cfb0cfa0cfa0cfa0cf90cf90cf90cf70cf80cf70cf60cf50cf50cf4,0xd030d030d020d010d010d010d000d000d000d000cff0cfe0cfe0cfd0cfc0cfc,0xd0b0d0b0d0a0d090d080d070d070d070d060d060d050d050d040d040d040d03,0xd120d120d120d110d110d110d100d0f0d0f0d0e0d0e0d0e0d0d0d0c0d0c0d0c,0xd1b0d1a0d1a0d190d180d180d170d160d160d150d150d140d140d140d130d13,0xd260d250d250d240d230d220d210d210d200d200d1f0d1e0d1d0d1d0d1c0d1c,0xd320d310d310d300d2f0d2f0d2e0d2d0d2c0d2b0d2a0d290d290d280d280d27,0xd3f0d3e0d3d0d3c0d3b0d3b0d3a0d390d390d380d370d360d350d340d330d32,0xd490d480d480a9c0a9e0d470d470aa10d460d450d440d430d420d410d410d40,0xa8e0a8f0d500a900a910a910d4f0a930d4e0d4d0a960d4c0d4b0d4a0a990a9a,0xa800a820a830a830a840d560d550a860d540d530a890d520d510a8b0a8d0a8d,0xa730a740a740a750a750a760d5b0d5a0d590d580a7b0d570a7d0a7e0a7f0a7f,0xa670d640d640a690d630d620d610d600d5f0d5e0a6f0d5d0d5d0a710d5c0a72,0xd700d6f0d6f0d6e0d6e0d6d0d6c0d6b0d6b0d6a0d690d680d670d660d650d65,0xd7a0d7a0d790d780d770d760d760d750d750d740d730d720d720d710d710d70,0xd820d810d810d800d800d7e0d7e0d7f0d7e0d7d0d7d0d7c0d7c0d7b0d7b0d7b,0xd8a0d890d880d880d880d870d870d870d870d860d860d860d860d850d840d83,0xd900d900d8f0d8f0d8f0d8f0d8e0d8d0d8d0d8d0d8c0d8c0d8b0d8a0d8a0d8a,0xd950d950d960d950d940d930d930d920d920d920d910d910d910d910d900d90,0xd9d0d9d0d9c0d9c0d9b0d9b0d9b0d9a0d990d990d980d980d980d970d970d97,0xda70da60da60da50da40da40da40da30da20da10da00da00d9f0d9f0d9e0d9d,0xdb00daf0dae0dae0dad0dad0dad0dac0dab0daa0daa0da90da80da80da80da7,0xdba0db90db90db80db70db70db70db60db50db40db40db30db20db20db10db0,0xdc30dc20dc20dc20dc10dc00dc00dbf0dbf0dbe0dbe0dbe0dbd0dbc0dbb0dbb,0xdcd0dcc0dcc0dcb0dcb0dca0dca0dc90dc80dc80dc70dc60dc50dc5099d0dc4,0xdd70dd60dd60dd50dd40dd40dd30dd30dd20dd10dd10dd00dcf0dcf0dce0dce,0xde20de10de10de00ddf0dde0dde0ddd0ddc0ddc0ddb0dda0dda0dd909b40dd8,0xab00ab00ac0deb0dea0de90de90de80de70de60de60de50de40de40de30de2]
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

def localPhase3 : Phase := ⟨402,37,832,32⟩
def refs3 : Array ℕ := #[0x51305110510050f050e0ded050d050c0dec050a050a050900a900a9050800ab,0xdf50df4051d0df3051c0df20df1051a0df0051805180def05150dee05140513,0x52c0dfc052a09e105280dfb0dfb0dfa0df905250df805230df7052105210df6,0xe0405390e0305370e020e010e0105350e00053305330dff05310dfe052e0dfd,0x54505450e0a05430e09054205420e0805400e07053e0e06053c053c053c0e05,0x54d0e0f0e0f054c0e0e054b054b0e0d054a0e0c0e0c05490e0b054705470547,0x55605550555055505540553055305530551055105510551054f054f0e10054d,0x55d0560055b055b055b055b055c055b055a05590559055805580557055709f3,0x55e055e055e055e055e055e055e055e055e055d055d055d055d055d055d055d,0x56105610e11055f055f055f055f055f055f055f055f055f055f055e055e055e,0xe14056505650e130e1305630563056305630e120e120e120e120e1205610561,0xe18056d056d0e170e17056b056b0e160e160e1605690e150e15056705670e14,0xe1e0e1e05780e1d0e1d0e1c0e1c0e1b0e1b057305730e1a05710e190e19056f,0xe280e270e270e260e250e240e230e220e220e210e210e200e20057c0e1f0e1f,0xe330a0a0e320e310e300e2f0e2e0e2d058b0e2c0e2b0e2a0e2a0e290e290e28,0xe3d0e3c0e3c0e3b059d0e3a0e3a0e390e380e370e370e3605970e350e350e34,0xe4305ad05ac05ac0e4205a905a90e4105a605a60e4005a305a30e3f05a10e3e,0x5b805b80e4905b605b605b505b50e480e4705b205b20e460e4505b005af0e44,0x5c200b105c10e4b0e4a05bf05bf05be05bd05bc05bc05bc05bb05ba05ba05b9,0xbe00bc00bc00bb00bb00ba00b800b800b700b600b605c405c300b300b305c2,0xe550e540e530e530e520e5105ca0e500e500e4f0e4e0e4e0e4d0e4c0e4c00bf,0xe610e600e5f0e5e0e5e0e5d0e5d0e5c0e5b0e5b0e5a0e590e580e570e570e56,0xe6d0e6d0e6c0e6b0e6a0e690e680e680e670e660e650e650e640e630e630e62,0xe770e760e750e750e750e740e740e730e720e710e700e700e6f0e6e0e6e0e6e,0xe810e810e810e800e7f0e7e0e7e0e7d0e7c0e7b0e7b0e7a0e7a0e790e790e78,0xe870e880e8705e10e860e850e850e850e840e840e840e830e830e820e820e82,0xfe00fe00fe00fe00fd0e8c0e8c0e8b0e8b0e8b00fa00fa00fa0e8a0e8a0e89,0xe8e0e8e0e8e0e8e010201020e8d0e8d0e8d010001000100010000ff00ff00ff,0xe920e920e920e920e910e910e910e900e900e900e900e900e8f0e8f0e8e0e8e,0xe970e970e960e960e960e960e950e950e950e950e940e930e930e940e930e92,0x5eb05eb05eb05ea0e9a0e9a0e990e9905e905e905e90e980e980e980e980e97,0x5f305f405f30e9d05f205f205f205f105f105f00e9c05ee05ee05ee05ed0e9b,0x60005ff05ff05fe05fd05fc05fc05fb05fa05f905f905f805f605f605f60e9e,0x60b060a0609060806080ea006070606060506050e9f0603012a060206010600,0x6150615061406130ea20611061106100ea1060f0138060e060e060d060d060c,0x622062206210620061f061e0149061d061c01460146061a0619061806180616,0x62e062d062c062b062b062a0158015806290ea3062806270626062506240623,0x63c063a063a063806380637063506350ea4063306330632063106300630062f,0xeae06480ead0eac06450eab0eaa06420ea90ea806400ea70ea6063e0ea5063d,0xeb70eb70eb60eb50eb40eb30eb20eb10eb1064d064c0eb00eaf064a064a0eae,0xec20ec10ec10ec00ebf0ebe0ebd0ebc0ebc0ebb0ebb0eba0eba0eb90eb90eb8,0xecb0ecb0eca0eca0eca0ec90ec80ec70ec60ec50ec50ec40ec40ec30ec30ec3,0xed30ed20ed10ed10ed10ed00ecf0ecf0ece0ece0ece0ecd0ecd0ecc0ecc0ecc,0xedd0edc0edc0edc0edb0eda0eda0ed90ed80ed70ed60ed60ed50ed40ed40ed3,0xee40ee30ee30ee20ee20ee10ee10ee1067c0ee00edf0ede0ede0ede0ede0edd,0xee80ee80ee70ee70ee70685068506850684068406830ee60ee606820ee50ee5,0xef00eef0eee0eee0eed0eed0eed068b0eec0eec0eeb0eeb0eeb0eea0ee90ee8,0xefa0ef90ef80ef70ef70ef60ef50ef50ef50ef40ef40ef30ef20ef20ef20ef1,0xf030f020f010f010f000f000f000eff0eff0efe0efd0efc0efc0efb0efa0efa,0xf0c0f0c0f0c0f0b0f0a0f0a0f090f080f080f070f060f060f050f040f040f03,0xf150f150f140f140f130f130f120f120f110f100f0f0f0f0f0e0f0e0f0d0f0d,0xf1f0f1f0f1e0f1e0f1d0f1c0f1b0f1a0f1a0f190f190f180f170f170f170f16,0x6c20f2706c006c006bf0f260f260f2506bc0f240f230f230f2206b90f210f20,0x6d106d00f2b06ce06cc06cc06cb06c906c906c806c80f2a06c60f290f2806c3,0x6de06dd06dd06dc06db06da06d906d806d706d60f2e06d50f2d06d306d30f2c,0xf3206ea06ea06e90f3106e806e706e60f3006e406e306e20f2f06e006e006df,0x6f906f806f806f706f606f506f406f306f306f206f106f006ef06ee06ed06ec,0x7060705070507040703070207020701070006ff06fe06fd06fc06fb06fb06fa,0x715071407130712071107110710070f070e070d070c070b070a070907080707,0x720071f071e071e071d071c071c071b071b071a071907180717071607160715,0x72c072b072a072a072907290728072807270726072607250724072307220721,0xf340f340f340f340732073207310f330f330f330f33072e072e072d072d072c,0xf39073a0f380f380f380f370f370f370f370f370f360f350f350f360f350f34,0x7400740074007400740073e0f3a0f3a0f3a073c073c073c073c0f390f390f39,0xf4007460f3f0f3e0f3d0f3d0f3d0f3d0742074207420f3c0f3b07410f3b0f3b,0xf460f450f440f440f44074b0f430f430f420f420f420f410f410f400f400f40,0xf500f4f0f4e0f4d0f4d0f4c0f4c0f4c07540f4b0f4b0f4a0f490f480f470f47,0xf580f580f580f570f560f550f550f540f540f530f520f520f510f510f510f50,0xf620f610f600f5f0f5f0f5e0f5d0f5c0f5c0f5b0f5b0f5a0f5a07640f590f59,0xf6e0f6d0f6d0f6c0f6b0f6a0f690f690f680f680f670f660f650f640f630f62,0xf79078507850f780f770f760f750f740f730f73077e0f720f710f700f6f0f6e,0xf840f830f82078f078e078e0f810f800f800f7f0f7e0f7d0f7c0f7b0f7b0f7a,0x79d079c079c079b079a079a0799079807970797079607960f870f860f860f85,0xf890f8807a907a807a707a607a607a407a407a307a207a1079f07a0079f079e,0xf8f0f8e0f8e07b30f8d0f8c07b10f8b0f8b07af07ae07ae0f8a07ac07ac07ab,0x2fb02fa02f902f802f702f702f602f502f402f302f20f920f9102ef0f900f90,0xf960f9503060f950f9403040f930303030203010301030002ff02fe02fd02fc,0xfa30fa20fa10fa10fa00fa00f9f0f9f0f9e0f9d0f9c0f9b0f9a0f990f980f97,0xfad0fac0fab0fab0faa0faa0fa90fa80fa80fa70fa707dd0fa60fa40fa50fa4,0xfb70fb70fb60fb50fb507ec0fb40fb407ea0fb30fb20fb10fb00faf0faf0fae,0xfbd0fbd0fbd07f507f50fbc0fbb0fba0fba0fba07f20fb90fb907f007f00fb8,0x7fd07fd0fc00fc00fc00fc007fb07fb0fbf0fbf0fbf07f907f907f90fbe07f7,0x7fe07fe07fe07fe07fe07fe07fd07fe07fe07fd07fd07fd07fd07fd07fd07fd,0x804080308020802080208010801080008000800080008000800080007ff07fe,0x80b080a080a080a080908090809080908080807080608060805080508040804,0x814081408130812081108100810080f080e080e080e080d080d080d080c080b,0x81f081f081f081d081d081b081b0fc1081a0819081808170817081608150815,0xfc8082a08290fc70828082608260fc608250fc508240fc408230fc308210fc2,0x839083708370fd00fcf08340fce0fcd083208300fcc0fcb0fca082d0fc90fc9,0xfd708450fd608430fd508420fd408400840083e083e083c0fd3083b0fd20fd1,0xfda0854085408530852085108500fd9084e0fd8084c084b084a084908490847,0x8600fdc085e085d085c085b085b085a085908590859085808580fdb08560856,0xfe3086c086c086b0fe20fe10fe0086708660fdf0fde086408640fdd08610861,0xfee0fed0fec0feb0feb0fea0fe90fe90fe80fe70fe6087108700fe50fe40fe4,0xff80ff70ff70ff60ff50ff50ff40ff40ff30ff20ff20ff10ff10ff00fef0fef,0x100310021001100110000fff0fff0fff0ffe0ffd0ffc0ffb0ffb0ffa0ff90ff8,0x100b100b100a100a100a10091009100810081007100710071006100510041004,0x1016101510151014101410131012101210111010100f100f100e100d100d100c,0x101f101e101e101d101d101c101b101b101b101a101910181018101710161016,0x8b508b410261025102410241023102310231022102208af10211020101f101f,0x102a08b908b908b908b908b8102910291028102810271027102708b508b508b5,0x10311031103110301030102e102f102e102d102c102c102b102b102b102a102a,0x1039103910391038103810371037103710361036103510341033103210321032,0x104110411040103f103f103f103f103e103e103d103d103d103c103b103a103a,0x104b104b104a1049104810471047104610451044104410431043104310421042,0x8e210531053105208df105110501050104f104f08db104e104d104d104c104c,0x105c08ed105b105a08eb1059105808e9105708e708e71056105608e510551054,0x8fa08f808f808f708f608f6105f08f4105e08f308f208f108f0105d08ef08ee,0x90709060906090509040903090309020901090008ff08fe08fd08fc08fc08fb,0x9160915091409130912091209110910090f090e090d090c090b090a09090908,0x9240923092209220921091f091f091e091d091c091b091a0919091809170917,0x93109301062092f1061092e092d092c092b092a092910600927092609250925,0x1065093e1064093c093c093a093a093910630937093609350935093309330932,0x106c106b106b0948106a10691069094610681067094309430941094109401066,0x107310730951107210721071107110701070106f094d106e106e106d106d094a,0x107a107a107a1079107910781077107710771076107610751075107410741074,0x1080107e107f107e107e107d107d107d107d107c107c107c107c107b107b107b,0x1085108410831083108310831083108210821082108210821081108010801080,0x1087096f096f096f096f096e096e096e096d096d096d096c096c096c10861085,0x108d108c108c0975097509750974108b108b108a108910891088108810871087,0x109510941093109210921091109110911090108f108f108e108e0978108d108d,0x109d109d109c109c109b109a109a109a10991099109810971097109610961095,0x10a610a510a510a410a310a210a210a110a110a0109f109f109e109e109e109d,0x10af10ae10ae10ae10ad10ac10ac10ab10ab10aa10aa10aa10a910a810a710a7,0x10ba10b910b910b810b810b710b610b510b410b410b410b310b210b210b110b0,0x10c410c310c310c210c110c110c010c010bf10be10be10bd10bc10bc10bb10bb,0x9bd09bc10cc10cb10ca09b909b909b810c910c910c810c710c710c610c509b2,0xab09c809c709c609c509c410d009c309c210cf10cf09c009bf10ce10cd09bd]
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

def localPhase4 : Phase := ⟨402,37,864,32⟩
def refs4 : Array ℕ := #[0x9cc0511051009ca09c90ded050d050c0dec050a050a050900a900a900aa00ab,0x10d810d709d610d609d510d510d409d310d309d109d110d209ce10d1051409cc,0x52c052c09e109e1052810de10de10dd10dc09de10db09dc10da09da09da10d9,0xe0405390e0305370e020e010e0105350e00053305330dff05310dfe052f0dfd,0x9e305450e0a05430e09054205420e0805400e07053e0e06053c053c053c0e05,0x9ea10e310e309e910e209e8054b10e109e70e0c0e0c09e610e00547054710df,0x55609f209f209f209f109f009f009f009ee09ee09ee09ee09ec09ec10e409ea,0x55d0560055b055b055b055b055b055b055a055805580558055809f309f309f3,0x55e055e055e055e055e055e055e055e055e055d055d055d055d055d055d055d,0x56105610e11055f055f055f055f055f055f055f055f055f055f055e055e055e,0xe14056505650e130e1305630563056305630e120e120e120e120e1205610561,0xe18056d056d0e170e17056b056b0e160e160e1605690e150e15056705670e14,0xe1e10e810e70e1d0e1d10e610e60e1b0e1b10e505730e1a05710e190e19056f,0x10f210f110f110f010ef10ee10ed10ec10ec10eb10eb10ea10ea09f910e90e1f,0x10f60a0a0e3205900e2f0e2f0e2e10f50a070e2c0e2c10f410f410f310f310f2,0xe3d0e3c0e3c0e3b059d0e3a0e3a0e390e380e370e370e3605970e350e3510f7,0xe43009a05ac05ac0e4205a905a90e4105a605a60e4005a305a30e3f05a10e3e,0xa700a700a600a500a500a400a400a310f800a100a10e460e45009e009d0e44,0xb200b100b010fa10f900ae00ae00ad00ac00ab00ab00ab00aa00a900a900a8,0xbe00bd00bc00bb00bb00ba00b800b800b700b600b600b500b400b300b300b2,0x11041103110211021101110000c710ff10ff10fe10fd10fd10fc10fb10fb00bf,0x110f110e0e60110d110d110c110c110b110a110a110911081107110611061105,0x111b111b111a1119111811171116111611151114111311131112111111111110,0xe7611241123112311231122112211211120111f111e111e111d111c111c111c,0x112d112d112d112c112b112a112a112911281127112711261126112511250e79,0x1134113411340a311133113211311131113011301130112f112f112e112e112e,0xa390a390a390a390a37113711371136113611360a340a340a34113511351135,0x11381138113811380a3d0a3d0a3d0a3d0a3d0a3c0a3c010101010a3b05e205e2,0x113d113d113d113d113c113c113b113a113a113a113a113a1139113911381138,0x114211411140114011401140113f113f113f113f113e113e113e113e113e113d,0xa4c0a4c0a4c0a4b11451145114411440a480a480a4811431143114311431142,0xa560a560a5611490a540a540a540a520a520a511148114711470a4f0a4e1146,0xa630a610a610a600a5f0a5e0a5e0a5d0a5c114b0a5b0a5a0a580a580a58114a,0xa6f0a6e0a6d0a6c0a6c114c0a6a0a690a680a680a660a660a650a640a640a63,0xa7b0a7b0a7a0a79114e0a770a760a75114d0a740a730a720a720a710a710a70,0xa890a890a880a870a860a85114f0a840a830a820a820a800a7f0a7e0a7e0a7c,0xa960a950a940a930a930a920a910a910a900d500a8f0a8e0a8d0a8c0a8b0a8a,0xaa40aa20aa20aa00aa00a9f0a9d0a9d11500a9b0a9b0a9a0a990a980a980a97,0x115a0ab0115911580aad115711560aaa115511540aa8115311520aa611510aa5,0x11621162116111611160115f115e115d115d0ab50ab4115c115b0ab20ab2115a,0x116d116c116c116b116a11691168116711671166116611651165116411641163,0x11761176117511751175117411741173117211711170116f116f116e116e116e,0x117f117e117d117d117d117c117b117b117a117a117911781178117711771177,0x118911881188118811871186118611861185118411841183118211811180117f,0xaea1190118f118e118e118d118d118d0ae5118c118c118b118b118b118a1189,0xaf10af10af0119311930aef11921192119111910aed0aed0aed0aeb0aeb0aeb,0x119b119a119a119a119911991199119811971196119511951195119411940af1,0x11a411a311a211a211a211a111a111a111a111a0119f119e119d119d119d119c,0x11ac11ab11aa11aa11a911a911a911a811a811a811a711a611a611a511a411a4,0x11b411b411b411b311b211b211b111b011b011af11af11af11ae11ad11ad11ac,0x11bd11bd11bc11bc11bb11bb11ba11ba11b911b811b711b711b611b611b511b5,0x11c711c711c611c611c511c411c411c311c311c211c211c111c011c011bf11be,0xb2d11d00b2b0b2b0b2a11cf11ce11cd0b2611cc11cb11cb11ca0b2311c911c8,0xb3b0b3a11d30b390b370b370b360b340b340b330b3211d20b3011d111d10b2e,0xb490b480b480b470b460b450b440b430b420b4111d60b4011d50b3e0b3d11d4,0x11da0b550b550b5411d90b530b520b5111d80b4f0b4e0b4d11d70b4b0b4b0b4a,0xb640b630b620b610b600b5f0b5f0b5e0b5e0b5d0b5c0b5b0b5a0b590b580b57,0xb710b700b700b6f0b6e0b6d0b6d0b6c0b6b0b6a0b690b680b670b660b660b65,0xb800b7f0b7e0b7d0b7c0b7c0b7b0b7a0b790b780b770b760b750b740b730b72,0xb8c0b8b0b8a0b8a0b890b880b870b860b860b850b840b830b820b810b810b80,0xb980b970b960b960b950b950b940b940b930b920b920b910b900b8f0b8e0b8d,0x11dc11dc11dc11dc0b9e0b9e0b9d11db11db11db11db0b9a0b9a0b990b990b98,0x11e10ba611e011e011e011df11df11df11df11df11de11dd11dd11de11dd11dc,0x11e311e311e311e311e30baa11e211e211e20ba80ba80ba80ba811e111e111e1,0x11e80bb111e711e611e511e511e511e50bad0bad0bad0bad0bac0bac11e411e4,0x11f011ef11ee11ee11ee0bb811ed11ec11ea11eb11ea11e911e911e811e811e8,0x11fa11f911f811f711f711f611f611f60bc111f511f511f411f311f211f111f1,0x120112011201120011ff11fe11fe11fd11fd0bc911fc11fc11fb11fb11fb11fa,0x120a1209120912081208120712061205120512041204120312030bd012021202,0x1217121612151214121312121211121112101210120f120e120d120c120b120a,0x12220bf10bf112211220121f121e121d121c121c0bea121b121a121912181217,0x122c122b122b0bfb0bfa0bfa122a122912291228122812271226122512241223,0xc080c070c070c060c050c050c040c030c020c020c010c01122f122e122e122d,0xf890f8807a907a807a707a607a607a407a407a307a207a207a007a007a00c09,0x2ed02ec0f8e02eb02ea0f8c07b10f8b0f8b07af07ae07ae0f8a07ac07ac07ab,0x12381237123612351234123412330c1512321231123002f102f00c0f02ee02ee,0x1244124312431243124212411240123f0c21123e123e123d123c123b123a1239,0x12501250124f124f124e124e124d124d124c124b124a12491248124712461245,0x125912581257125712561256125512541254125312530c371252125112511251,0x126312631262126112610c46126012600c44125f125f125e125d125c125b125a,0x1269126912690c500c50126812670c4e0c4e12660c4d126512650c4a0c4a1264,0xc580c58126c126c126c126c0c560c56126b126b126b0c540c540c54126a0c52,0xc590c590c590c590c590c590c590c590c590c590c580c580c580c580c580c58,0xc5f0c5d0c5e0c5d0c5d0c5c0c5c0c5b0c5b0c5b0c5b0c5b0c5b0c5b0c5a0c59,0xb9b0b9c0b9c0b9c0c640c640c640c640c630c620c610c610c600c600c5f0c5f,0xc690c690b920c680c670b950b950c660b960b960b960c650c650c650b9a0b9b,0xb840b840b840b860b860b870b87126d0c6b0c6a0b8c0b8d0b8d0b8e0b900b90,0x12730c730c7212720c710c700c7012710c6f12700b7e126f0c6e126e0b810b82,0xc820c800c80127a12790c7d127812770c7b0c790c79127612750c7612741274,0x12810c8e12800c8c127f0c8b127e0c890c890c870c870c85127d0c84127c127b,0x12830c9d0c9d0c9c0c9b0c9a0c9912820c970c970c950c940c930c920c920c90,0xca212850ca00b430b440b460b460b470c9f0c9f0b480c9e0c9e12840b4c0b4c,0x128c0cae0cae0cad128b128a12890ca90ca8128812870ca60ca612860ca30ca3,0x1296129512951294129412931292129212911290128f0cb20cb1128e128d128d,0x12a112a0129f129e129d129d129c129c129b129a129a12991299129812971297,0x12ac12ab12aa12aa12a912a812a712a712a612a512a512a412a412a312a212a1,0x12b412b412b312b312b312b212b212b112b112b012af12af12ae12ad12ad12ad,0x12c112c012bf12be12be12bd12bc12bc12bb12ba12b912b912b812b712b612b5,0x12ca12c912c912c812c812c712c612c612c612c512c412c312c312c212c112c1,0x12d00cf80cf80cf512cf12cf12ce12cd12cd12cc12cc0cf112cb12ca12ca12ca,0x12d312d212d212d212d20cfc0cfc0cfc0cfb0cfb12d10cfa0cfa12d012d012d0,0x12d912d912d812d712d712d612d612d612d512d512d512d412d412d412d312d3,0x12e012e012df12de12de12dd12dd12dd12dc12dc12db12db12da12da12da12da,0x12e712e712e712e612e612e612e512e412e412e312e312e312e212e112e112e1,0x12f012f012f012ef12ee12ee12ed12ec12eb12ea12ea12e912e912e912e812e8,0xd2512f812f812f70d2212f612f512f512f412f40d1e12f312f212f212f112f1,0x13000d3112ff12fe0d2f12fd0d2d0d2d12fc0d2b0d2a12fb12fb0d2812fa12f9,0xd3f0d3d0d3d0d3c0d3b0d3b13030d3913020d380d370d360d3513010d330d32,0xd490d480d480a9c0a9e0d470d470aa10d460d450d440d430d420d410d410d40,0xa8e0a8f0d500a900a910a910d4f0a930d4e0d4d0a960d4c0d4b0d4a0a990a9a,0xa800a820a830a830a840d550d550a860d540d530a890d520d510a8b0a8d0a8d,0xa730a74114d0a7513040a760d5b0d5a0d590d580a7b0a7c0a7d0a7e0a7f0a7f,0x13070d6413060d630d630d610d610d6013050d5e0a6f0d5d0d5d0d5c0d5c0a72,0x130f130e130e0d6e130d130c130b0d6b130a13090d680d680d660d660d651308,0x1316131613151314131413131313131213120d730d7313111311131013100d70,0x131d131c131c131b131b131a131a131a131a1319131913181318131713171317,0x1323132213221322132213211321132113211320132013201320131e131f131e,0x1328132813271327132713271327132613261326132513251324132313231323,0xd990d98132b0d980d98132a132a132a0d960d960d960d930d930d9313291328,0x132f132e132e0d9e0d9e0d9e0d9d132d132d132c132c132c0d9a0d9a0d990d99,0x13381337133713361336133513351335133413331332133113311330132f132f,0x13411340133f133f133e133d133d133d133c133c133b133a133a133913391338,0x134a134913491348134713461346134513451344134413441343134313421341,0x1353135213521352135113501350134f134f134e134e134e134d134c134b134b,0x135d135c135c135b135b135a1359135813571357135713561355135510b01354,0x136713661366136513641364136313631362136113611360135f135f135e135e,0xde20de1136e136d136c0dde0dde0ddd136b136b136a13691369136810c60dd8,0xab00ab00ac0deb0dea0de913720de80de7137113710de50de41370136f0de2]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
    have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
      simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL0_g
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
  · have hR0_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((402:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR1_p hR2_g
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
