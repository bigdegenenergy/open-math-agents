import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
  | 0 => #[0x3f3600,0x403600,0xf000f403601,0x3a003a413602,0x400040413603,0x570057423604,0x5e005d423605,0x71006f433606,0x770075433607,0x870086443608,0x8d008b443509,0x9c009a45350a,0xaa00a746350b,0xb000ad46350c,0xbe00ba47350d,0xc400bf47350e,0xca00c648350e,0xd000cb48350f,0xdd00d7493510,0xe300dc493511,0xee00e74a3512,0xfa00f14b3513,0x10500fc4c3514,0x10b01014c3515,0x116010b4d3516,0x115010a4d3416,0x11c01104d3517,0x12701194e3518,0x12601194e3418,0x13001224f3419,0x13b012b50341a,0x141013050341b,0x14b013951341c,0x155014152341d,0x15b014652341e,0x15f014a53341e,0x165014e53341f,0x16e0156543420,0x178015e553421,0x1810166563422,0x1810165563322,0x18b016e573423,0x1910172573424,0x1930174583324,0x1990178583325,0x1a3017f593326,0x1ac01865a3327,0x1b5018d5b3328,0x1bb01915b3329,0x1be01935c3329,0x1c7019a5d332a,0x1cd019e5d332b,0x1d601a45e332c,0x1df01aa5f332d,0x1de01a75f322d,0x1e801af60332e,0x1e701ad60322e,0x1ed01b060322f,0x1ef01b361322f,0x1f501b6613230,0x1f801b8623230,0x1fe01bb623231,0x20701c0633232,0x20f01c4643233]
  | 1 => #[0x21801c9653234,0x22101cd663235,0x21f01ca663135,0x22501cc663136,0x22801ce673136,0x22e01d0673137,0x23001d1683137,0x23601d3683138,0x23901d5693138,0x23f01d7693139,0x24701da6a313a,0x24501d56a303a,0x24d01db6a313b,0x24f01dc6b313b,0x24e01d86b303b,0x25401d96b303c,0x25601da6c303c,0x25c01db6c303d,0x26201dd6c303e,0x26401dd6d303e,0x26001d86c2f3e,0x26201d86d2f3e,0x26801d96d2f3f,0x26601d86c2f3f,0x26401d36c2e3f,0x26201d26b2e3f,0x25a01d16a2e3e,0x25801cb6a2d3e,0x25601cb692d3e,0x24d01c9682d3d,0x24b01c8672d3d,0x24501c7672d3c,0x24301c6662d3c,0x23d01c4662d3b,0x23901bf652c3b,0x23001bc642c3a,0x22e01bb632c3a,0x22801b9632c39,0x22601b8622c39,0x22001b6622c38,0x21d01b5612c38,0x21701b3612c37,0x21501b2602c37,0x21301ae602b37,0x20a01aa5f2b36,0x20401a85f2b35,0x20201a75e2b35,0x1ff01a55d2b35,0x1f901a35d2b34,0x1f0019e5c2b33,0x1e8019a5b2b32,0x1e501985a2b32,0x1df01955a2b31,0x1d4018d592a30,0x1d2018b582a30,0x1cc0188582a2f,0x1c30183572a2e,0x1b9017e562a2d,0x1b00178552a2c,0x1aa0174552a2b,0x1a6016f54292b,0x1a1016e542a2a,0x19e016c532a2a,0x1960166532929]
  | 2 => #[0x18d015f522928,0x1840158512927,0x17a0152502926,0x174014e502925,0x16a01464f2924,0x160013f4e2923,0x15901394e2822,0x15501354d2822,0x14f01314d2821,0x14501294c2820,0x13f01244c281f,0x13b01204b281f,0x135011c4b281e,0x12a01134a281d,0x124010e4a281c,0x119010549281b,0x118010449271b,0x113010049281a,0x10e00fc48281a,0x10700f6482719,0xfb00ec472718,0xf500e7472717,0xef00e1472716,0xe900dc462716,0xe300d7462715,0xd700cb452714,0xd000c6452713,0xca00c0452712,0xbc00b4442711,0xbc00b3442611,0xb500ae442610,0xaf00a844260f,0xa700a043260f,0xa0009b43260e,0x9a009543260d,0x8a008642260c,0x83007f42260b,0x7c007942260a,0x690067412609,0x690066412509,0x62005f412508,0x5a0058412507,0x530052412506,0x4c004b412505,0x380037402505,0x2e002e402504,0x240024402503,0x1a001a402502,0xe000e402501,0xe000e402401,0x402500,0x3f2500,0x3f2400,0x3f2401,0x3f2402,0x3f2403,0x3f2404,0xe000d3f2405,0x2400233f2406,0x3300313f2407,0x3f003c3f2408,0x3e003c3f2308,0x4900463f2309,0x5300503f230a]
  | 3 => #[0x5d00593f230b,0x6600623f230c,0x6f006a3f230d,0x7800723f230e,0x81007a3f230f,0x8900823f2310,0x8800813f2210,0x9100883f2211,0x99008f3f2212,0xa100963f2213,0xb100a5402214,0xb900ac402215,0xc000b2402216,0xc700b8402217,0xcf00be402218,0xd400c3412118,0xdb00c9412119,0xe200ce41211a,0xe900d441211b,0xf500de42211c,0xfc00e342211d,0x10300e942211e,0x10f00f243211f,0x11400f5432020,0x11f00fe442021,0x1260102442022,0x131010a452023,0x137010f452024,0x1420116462025,0x148011a462026,0x1460117461f26,0x151011e471f27,0x1570122471f28,0x15b0125481f28,0x1610128481f29,0x16b012f491f2a,0x1710132491f2b,0x17501344a1f2b,0x17b01374a1f2c,0x18201384b1e2d,0x188013b4b1e2e,0x18c013d4c1e2e,0x19501414d1e2f,0x19b01434d1e30,0x1a401474e1e31,0x1ad014b4f1e32,0x1ab01454f1d32,0x1b40148501d33,0x1bd014a511d34,0x1c5014d521d35,0x1ce014f531d36,0x1d10150541d36,0x1ce0148541c36,0x1d40149541c37,0x1d70149551c37,0x1dc014a551c38,0x1df014b561c38,0x1e4014b561c39,0x1e7014b571c39,0x1ef014c581c3a,0x1ec0143581b3a,0x1f40144591b3b,0x1f701445a1b3b,0x1f901445b1b3b]
  | 4 => #[0x1ff01445b1b3c,0x20101445c1b3c,0x20601445c1b3d,0x20901445d1b3d,0x206013b5d1a3d,0x208013b5e1a3d,0x20f013b5f1a3e,0x212013d601a3e,0x2140141611a3e,0x211014161193e,0x216014161193f,0x218014662193f,0x21a014b63193f,0x21c015064193f,0x219015064183f,0x21b015465183f,0x21d015966183f,0x219015966173f,0x215015966173e,0x217015e67173e,0x213015e67163e,0x213015e67173d,0x20f015e67163d,0x20b015e67163c,0x203015e67153b,0x1fe015e67153a,0x1fa015e671539,0x1f6015e671538,0x1f2015e671438,0x1f00159661438,0x1eb0159661437,0x1e70159661436,0x1e50154651436,0x1e00154651435,0x1dc0154651434,0x1d90154651334,0x1d60150641334,0x1d20150641333,0x1ce0150641332,0x1cb014b631332,0x1c7014b631331,0x1c3014b631231,0x1c00146621330,0x1b8014662122f,0x1b5014161122f,0x1b1014161122e,0x1ad014161122d,0x1aa013d60122d,0x1a6013d60122c,0x19f01385f122b,0x19c01385f112b,0x19501325e112a,0x19001325e1129,0x18d012d5d1129,0x189012d5d1128,0x18201285c1127,0x17d01285c1126,0x17a01235b1126,0x17601235b1125,0x17301235b1025,0x16c011d5a1024,0x1640118591023,0x15c0112581022,0x1580112581021]
  | 5 => #[0x154010c571021,0x14e010c570f20,0x150010c571020,0x148010656101f,0x1420106560f1e,0x13e0100550f1e,0x13a0100550f1d,0x13600fa540f1d,0x13200fa540f1c,0x12e00fa540f1b,0x12a00f4530f1b,0x12600f4530f1a,0x11d00ed520f19,0x11b00ed520e19,0x11300e7510e18,0x10a00e0500e17,0x10600e0500e16,0x10100d94f0e16,0xfd00d94f0e15,0xf400d14e0e14,0xeb00ca4d0e13,0xe700ca4d0e12,0xe100c24c0e12,0xdc00c24c0d11,0xd600b94b0d11,0xd200b94b0d10,0xc800b14a0d0f,0xbd00a8490d0e,0xb900a8490d0d,0xae00a0480d0c,0xae009e480c0c,0xa30097470d0b,0x9f0095470d0a,0x96008b460c0a,0x92008a460c09,0x8f0089460c08,0x85007f450c08,0x770072440c07,0x730070440c06,0x640061430c05,0x610061430c04,0x510050420b04,0x4f004f420b03,0x380038410b02,0x380038410b01,0xc000b400b01,0x400b00,0x3f0b00,0x3e0b01,0x3d0b02,0x3d0a03,0x3c0a03,0x3c0a04,0x3b0a05,0x3b0a06,0x3a0a07,0x3a0a08,0x390908,0x390a09,0x380a0a,0x38090a,0x38090b,0x37090c,0x36090d]
  | 6 => #[0x36090e,0x35090f,0x350910,0x350810,0x340811,0x340812,0x330813,0x330814,0x320815,0x320715,0x320816,0x320817,0x310717,0x310718,0x310719,0x30071a,0x30071b,0x30071c,0x2f071c,0x2f061d,0x2f061e,0x2f061f,0x2e0620,0x2e0621,0x2e0622,0x2e0623,0x2e0624,0x2d0524,0x2d0525,0x2d0526,0x2d0527,0x2d0528,0x2d0428,0x2d0429,0x2d042a,0x2d042b,0x1e00032d042c,0x3600092d042d,0x47000e2d042e,0x2d032e,0x2800042d032f,0x3b00082d0330,0x5900102e0331,0x3100042e0232,0x6300122e0332,0x6b00152e0333,0x3f00062e0233,0x59000c2f0234,0x61000d2f0235,0x730011300236,0x300002300136,0x3a0003300137,0x500006310138,0x560007310139,0x320039,0x600008320139,0x65000932013a,0x32003a,0x33003a,0x33003b,0x34003b,0x35003c,0x36003c,0x36003d]
  | 7 => #[0x37003d,0x38003d,0x38003e,0x39003e,0x3a003e,0x3b003f,0x3c003f,0x3d003f,0x3e003f,0x3f003f,0x40003f,0x38003841003f,0x4f004f42003f,0x61006143003f,0x70007044003f,0x70007044003e,0x7d007d45003e,0x89008946003e,0x94009447003d,0x9e009e48003d,0x9e009e48003c,0xa800a849003c,0xb100b14a003c,0xb100b14a003b,0xb900b94b003b,0xb900b94b003a,0xc200c24c003a,0xc200c24c0039,0xca00ca4d0039,0xca00ca4d0038,0xd100d14e0038,0xd100d14e0037,0xd100d14e0137,0xd100d14e0136,0xd100d14e0036,0xd900d94f0136,0xd900d94f0135,0xd900d94f0134,0xe000e0500134,0xe000e0500133,0xf300e0500233,0xf300e0500232,0xf300e0500231,0xf400e7510231,0xf400e7510230,0xf300e751022f,0x11800e751032f,0x11700e751032e,0xf300e751022e,0x11600e751032d,0x11500e751032c,0x11300e751032b,0x11200e751032a,0x12100e7510429,0x11e00e7510428,0x11c00e7510427,0x11a00e7510426,0x11800e7510425,0x11100e0500424,0x10f00e0500423,0x11700e0500523,0x11500e0500522,0x11200e0500521,0x10f00e0500520]
  | 8 => #[0x10800d94f051f,0x10a00d94f061e,0x10700d94f061d,0xff00d14e061c,0xfc00d14e061b,0xf900d14e061a,0xf300ca4d061a,0xf000ca4d0619,0xed00ca4d0618,0xe400c24c0617,0xe700c24c0717,0xe400c24c0716,0xe100c24c0715,0xdb00b94b0715,0xd700b94b0714,0xd400b94b0713,0xca00b14a0712,0xc900b14a0811,0xbf00a8490810,0xba00a849070f,0xbb00a849080f,0xb1009e48080e,0xa6009447080d,0xa2009447080c,0x96008946080b,0x93008946080a,0x94008946090a,0x87007d450909,0x83007d450908,0x760070440907,0x720070440906,0x630061430905,0x610061430904,0x51004f420904,0x4f004f420a03,0x380038410902,0x380038410a01,0xb000b400a01,0x400a00,0x3f0a00,0x3e0a00,0x3e0a01,0x3d0a02,0x3c0b03,0x3c0b04,0x3b0b04,0x3b0b05,0x3a0b06,0x3a0b07,0x390b07,0x390b08,0x380b08,0x380b09,0x370b0a,0x370c0a,0x360c0b,0x360c0c,0x350c0d,0x340c0e,0x340c0f,0x330c0f,0x330c10,0x320d11,0x310c12]
  | 9 => #[0x310d12,0x300d13,0x300d14,0x2f0d15,0x2e0d16,0x2e0d17,0x2d0d17,0x2d0e17,0x2c0e18,0x2c0e19,0x2b0e1a,0x2a0e1b,0x2a0e1c,0x290e1c,0x290e1d,0x280e1e,0x270e1f,0x270f1f,0x270f20,0x260f20,0x260f21,0x250f21,0x250f22,0x250f23,0x240f23,0x240f24,0x231024,0x231025,0x220f25,0x221026,0x211027,0x211028,0x201028,0x201029,0x1f102a,0x1f112a,0x1f112b,0x1e112b,0x1e112c,0x1d112c,0x1d112d,0x1c112e,0x1c112f,0x1b112f,0x1b1230,0x1a1230,0x1900041a1231,0x191231,0x28000a191232,0x4b001d191233,0x33000f181233,0x5f002b181334,0x3c0014171234,0x65002f171335,0x79003d171336,0x7e0040161337,0x880048161437,0x980054161438,0xa6005e161439,0x9d0056151439,0xab006015143a,0xb8006915143b,0xc0007115153b,0xcd007915153c]
  | 10 => #[0xd8008115153d,0xdf008815163d,0xf1009516163e,0x10800a717173f,0x10200a017163f,0x10e00ab18173f,0x11300b019173f,0x11900b619183f,0x11e00bb1a183f,0x12400bf1b183f,0x12900c31c183f,0x12e00c91c193f,0x13300cd1d193f,0x12a00c81d193e,0x12f00cc1e193e,0x13400d01f193e,0x12b00cb1f193d,0x13500d5201a3d,0x13a00d9211a3d,0x13100d4211a3c,0x13600d8221a3c,0x13b00db231a3c,0x13200d6231a3b,0x13700da241a3b,0x13b00e0241b3b,0x14000e4251b3b,0x13700df251b3a,0x13c00e3261b3a,0x13400de261b39,0x13900e2271b39,0x13500e1281b38,0x13a00e5291b38,0x13200e0291b37,0x13500e5291c37,0x13a00e92a1c37,0x13700e82b1c36,0x13300e72c1c35,0x12b00e22c1c34,0x13000e62d1c34,0x12d00e62e1c33,0x13000ea2e1d33,0x13500ee2f1d33,0x12d00e92f1d32,0x12500e42f1d31,0x12a00e8301d31,0x12700e8311d30,0x11f00e2311d2f,0x12400e7321d2f,0x12100e6331d2e,0x12400ea331e2e,0x11c00e5331e2d,0x12100e9341e2d,0x11900e4341e2c,0x11700e4351e2b,0x11400e3361e2a,0x10c00de361e29,0x11200e3371e29,0x10a00dd371e28,0x10c00e0371f28,0x10a00e0381f27,0x10200da381f26,0xfa00d4381f25,0x10000da391f25,0xf800d4391f24]
  | 11 => #[0xfe00da3a1f24,0xf600d43a1f23,0xee00ce3a1f22,0xed00ce3b1f21,0xef00d03b2021,0xe700ca3b2020,0xed00d13c2020,0xe500cb3c201f,0xde00c53c201e,0xdd00c53d201d,0xd500bf3d201c,0xcd00b93d201b,0xcd00b93e201a,0xce00bb3e211a,0xc600b53e2119,0xbf00ae3e2118,0xb700a83e2117,0xbf00af3f2117,0xb700a93f2116,0xaf00a23f2115,0xa8009c3f2114,0xa000953f2113,0x98008e3f2112,0xa20098402212,0x9b0092402211,0x93008b402210,0x8b008440220f,0x83007d40220e,0x7b007640220d,0x73006f40220c,0x6b006740220b,0x63006040220a,0x63006040230a,0x5b0058402309,0x520050402308,0x4a0048402307,0x41003f402306,0x380037402305,0x2e002d402304,0x240024402303,0x1a0019402302,0x1a001a402402,0x402400,0x3e2403,0x3e2404,0x3e2505,0x3e2506,0x3d2407,0x3d2507,0x3d2508,0x3d2509,0x3c250a,0x900063c250b,0x3b250c,0x1e001a3b250d,0x3700313b250e,0x800043a250e,0x2f00293a250f,0x31002b3a260f,0x290023392610,0x400039392611,0x510049392612,0x3c0034382612,0x4f0046382613]
  | 12 => #[0x5e0055382614,0x4d0044372614,0x5d0053372615,0x5d0051362616,0x6b005f362617,0x6d0061362717,0x6e0061352718,0x7b006d352719,0x6e0061342719,0x7c006d34271a,0x7e006e33271b,0x8b007a33271c,0x80006f32271c,0x8d007b32271d,0x99008632271e,0x8f007c31271e,0x9b008731271f,0x93008030281f,0xa0008b302820,0xa1008a2f2721,0xa3008c2f2821,0xa6008e2e2822,0xb200992e2823,0xa900902d2823,0xb5009b2d2824,0xb9009d2c2825,0xb000952b2825,0xbc009f2b2826,0xc000a22a2827,0xce00ae2a2928,0xc600a7292928,0xd200b1292929,0xca00aa282929,0xd600b328292a,0xce00ac27292a,0xda00b627292b,0xd300af26292b,0xde00b926292c,0xd700b225292c,0xe300bc25292d,0xdc00b524292d,0xe700bf24292e,0xea00c2242a2e,0xee00c5232a2f,0xec00c123292f,0xe800be222a2f,0xf300c8222a30,0xf800cb212a31,0xfd00ce202a32,0x10200d11f2a33,0xfc00cb1e2a33,0x10700d41e2a34,0x10100cf1d2a34,0x10400d21d2b34,0x10f00db1d2b35,0x10900d61c2b35,0x11400de1c2b36,0x10f00d91b2b36,0x11a00e21b2b37,0x11400dd1a2b37,0x11900e0192b38,0x11f00e4182b39,0x12500e7172b3a,0x12800eb172c3a]
  | 13 => #[0x12200e6162c3a,0x12d00ee162c3b,0x12800e9152c3b,0x13300f2152c3c,0x12e00ed142c3c,0x12800e8132c3c,0x13400f1132c3d,0x12e00ec122c3d,0x13200f0122d3d,0x13d00f8122d3e,0x13800f4112d3e,0x13200ef102d3e,0x13e00f8102d3f,0x14100fb102e3f,0x14400ff102f3f,0x13900f7102f3e,0x12d00ee102f3d,0x13200f2112f3d,0x13500f611303d,0x12a00ed11303c,0x12f00f212303c,0x12300e912303b,0x12900ee13303b,0x11d00e513303a,0x11700e0143039,0x10e00da143138,0x11100dc153038,0x10700d6153137,0x10100d1163136,0xf500c7163135,0xfb00cd173135,0xee00c2173134,0xf500c8183134,0xe800be183133,0xe200b9193132,0xd700b1193231,0xde00b71a3231,0xe500be1b3231,0xd800b31b3230,0xd200ae1c322f,0xcc00aa1d322e,0xbe009d1d322d,0xc600a51e322d,0xb800991e322c,0xc000a01f322c,0xba009c20322b,0xac008f20322a,0xa8008d213329,0xb10096223329,0xa00086223228,0xa20088223328,0x9c0084233327,0x96007f243326,0x90007a253325,0x8b0076263324,0x850071273323,0x730061273322,0x80006d283322,0x6e005c283321,0x7b0069293321,0x680057293320,0x6200522a331f,0x5f00502b341e,0x5700492c331d]
  | 14 => #[0x4100342c341c,0x5500482d341c,0x3b002f2d341b,0x3400292e341a,0x2e00242f3419,0x29001f303418,0x303417,0x23001b313417,0x313416,0x323415,0x323414,0x333414,0x333413,0x343412,0x343512,0x353511,0x353410,0x363510,0x36350f,0x37350e,0x37350d,0x38350c,0x39350b,0x39350a,0x3a350a,0x3a3509,0x3a3508,0x3b3508,0x3b3507,0x3c3506,0x3c3505,0x3d3504,0x3d3503,0x3e3602,0x3e3601,0x3f3601,0x470047413604,0x640063423606,0x6b006a423607,0x720071423608,0x7d007c433608,0x840082433609,0x8b008843360a,0x92008f43360b,0xa1009e44360c,0xa2009e44370c,0xa800a444370d,0xaf00ab44370e,0xb600b144370f,0xbd00b8443710,0xcb00c5453711,0xd200cb453712,0xd900d1453713,0xe000d7453714,0xe700de453715,0xee00e4453716,0xf500ea453717,0xfc00f0453718,0x10300f6453719,0x10a00fd45371a,0x112010345371b,0x119010945371c,0x121011045381d,0x127011545371e]
  | 15 => #[0x128011645381e,0x12f011c45381f,0x1360122453820,0x13d0128453821,0x145012e453822,0x14c0134453823,0x1480130443823,0x14f0136443824,0x157013c443825,0x15e0141443826,0x1610144433827,0x1690149433828,0x170014f433829,0x16d014c423829,0x174015142382a,0x17c015742382b,0x181015b41392c,0x188016141392d,0x187015f41382d,0x18d016340392e,0x194016940392f,0x198016b3f3930,0x1a001713f3931,0x19c016d3e3931,0x1a401733e3932,0x1a801753d3933,0x1b0017b3d3934,0x1ac01783c3934,0x1b0017a3b3935,0x1b8017f3b3936,0x1b5017c3a3936,0x1bd01823a3937,0x1b9017f393937,0x1c10184393938,0x1be0181383938,0x1c40186373a39,0x1c20184373939,0x1c90188363a3a,0x1c50185353a3a,0x1ce018b353a3b,0x1ca0188343a3b,0x1c70185333a3b,0x1cf018b333a3c,0x1cc0188323a3c,0x1d1018a313a3d,0x1cd0187303a3d,0x1ca01842f3a3d,0x1d2018a2f3a3e,0x1cf01872e3a3e,0x1cb01842d3a3e,0x1c801812c3a3e,0x1d101872c3a3f,0x1cd01842b3a3f,0x1ca01812a3a3f,0x1c6017e293a3f,0x1c4017d283b3f,0x1c2017a283a3f,0x1c1017a273b3f,0x1bd0177263b3f,0x1ba0174253b3f,0x1b60170243b3f,0x1ad016a243b3e,0x1a90166233b3e,0x1a50163223b3e]
  | 16 => #[0x19b015c223b3d,0x1980158213b3d,0x18e0151213b3c,0x18a014e203b3c,0x1800146203b3b,0x17c01421f3b3b,0x172013b1f3b3a,0x16801331f3b39,0x15d012b1f3b38,0x15301231f3b37,0x149011a1f3b36,0x14a011d1f3c36,0x13e01121f3b35,0x14001141f3c35,0x135010b1f3c34,0x13301091f3b34,0x12a01021f3c33,0x11f00f91f3c32,0x11400ef1f3c31,0x10e00eb203c30,0x10200e1203c2f,0xf600d6203c2e,0xf000d2213c2d,0xe400c7213c2c,0xd700bb213c2b,0xde00c2223c2b,0xd100b7223c2a,0xc400ab223c29,0xcb00b2233c29,0xbe00a6233c28,0xaf0099233c27,0xa90094243c26,0x9a0085243c25,0x940080253c24,0x820070253c23,0x8d007b263c23,0x7c006b263c22,0x750065273c21,0x600051273c20,0x59004b283c1f,0x510044293c1e,0x4d0036293c1d,0x4900342a3c1c,0x4600312b3c1b,0x42002f2b3c1a,0x3e002c2c3c19,0x3a00292c3c18,0x3600262d3c17,0x3600262e3c17,0x3100232e3c16,0x2d00202e3c15,0x2d00202f3c15,0x28001c303c14,0x230018303c13,0x1d0015313c12,0x170010323c11,0x11000c323c10,0xa0007333c0f,0xa0007343c0f,0x30002343c0e,0x343c0d,0x353c0d,0x363c0c,0x363c0b]
  | 17 => #[0x373c0a,0x383c09,0x383c08,0x393c07,0x3a3c07,0x3a3c06,0x3a3c05,0x3b3c05,0x3c3c04,0x3c3c03,0x3d3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x660065433c04,0x6b006b433c05,0x770076443c05,0x7c007b443c06,0x860085453c06,0x8c008b453c07,0x9a0099463c08,0xa0009e463c09,0xae00ab473c0a,0xbb00b8483c0b,0xc000bd483c0c,0xcd00c9493c0d,0xd300ce493c0e,0xd900d54a3c0e,0xdf00da4a3c0f,0xe500e04b3c0f,0xeb00e54b3c10,0xf600f04c3c11,0x10100fa4d3c12,0x10700ff4d3c13,0x11201094e3c14,0x118010f4e3c15,0x11c01134f3c15,0x12201184f3c16,0x12d0122503c17,0x1330127503c18,0x13d0130513c19,0x1430135513c1a,0x1470139523c1a,0x14e013e523c1b,0x1580147533c1c,0x15e014c533c1d,0x1680155543c1e,0x16e015a543c1f,0x171015d553c1f,0x1780162553c20,0x181016b563c21,0x187016f563c22,0x18e0174563c23,0x1910177573c23,0x197017c573c24,0x19e0181573c25,0x1a70189583c26,0x1ae018d583c27,0x1b70195593c28]
  | 18 => #[0x1bd0199593c29,0x1c4019e593c2a,0x1c701a15a3c2a,0x1cd01a55a3c2b,0x1d401aa5a3c2c,0x1dd01b15b3c2d,0x1e401b55b3c2e,0x1ea01b95b3c2f,0x1f101be5b3c30,0x1f701c25b3c31,0x20101c85c3c32,0x20701cc5c3c33,0x20e01d05c3c34,0x21401d45c3c35,0x21b01d85c3c36,0x22201dc5c3c37,0x21e01d75b3b37,0x21f01da5b3c37,0x22601dd5b3c38,0x22501db5b3b38,0x22d01e15b3c39,0x22c01df5b3b39,0x23201e25b3b3a,0x23001e05a3b3a,0x23701e45a3b3b,0x23b01e5593b3c,0x24201e9593b3d,0x24001e7583b3d,0x24501e9573b3e,0x24201e7563b3e,0x24001e5553b3e,0x24701e9553b3f,0x24401e7543b3f,0x24201e5533b3f,0x24001e3523b3f,0x23d01e1513b3f,0x23b01e0503b3f,0x23801de4f3b3f,0x23401d94e3a3f,0x23601dc4e3b3f,0x22b01d34d3a3e,0x22801d14c3a3e,0x22601cf4b3a3e,0x22301cd4a3a3e,0x21c01c94a3a3d,0x21901c7493a3d,0x21701c5483a3d,0x20f01c1483a3c,0x20c01bf473a3c,0x20a01bd463a3c,0x20201b8463a3b,0x20001b6453a3b,0x1f801b1453a3a,0x1f501af443a3a,0x1f301ad433a3a,0x1eb01a8433a39,0x1e801a5423a39,0x1e001a1423a38,0x1de019e413a38,0x1d60199413a37,0x1d30196403a37,0x1ca018f403936,0x1cb0191403a36,0x1c8018e3f3a36]
  | 19 => #[0x1bf01873f3935,0x1bb01843e3935,0x1b3017e3e3934,0x1a001703d3932,0x19c016c3c3932,0x19401673c3931,0x18c01613c3930,0x189015d3b3930,0x18101573b392f,0x17901513b392e,0x174014d3a392e,0x16c01473a392d,0x160013c39392c,0x157013639392b,0x14f012f39392a,0x1470128393929,0x1420124383929,0x1410122383829,0x13a011d383928,0x1310116383927,0x1300114383827,0x127010d383826,0x11f0106383825,0x11000f9373824,0x10800f1373823,0xfe00ea373822,0xf500e2373821,0xec00da373820,0xe300d137381f,0xd900c937381e,0xcf00c037381d,0xc500b737381c,0xbb00ae37381b,0xb000a437381a,0xa5009a373819,0x99008e373718,0x9a0090373818,0x8e0085373817,0x810078373716,0x800077383715,0x73006b383714,0x65005e383713,0x55004f383712,0x560050393711,0x44003f393710,0x2d002939370f,0x39370e,0xe000b3a370d,0x3a370c,0x3a370b,0x3a370a,0x3b370a,0x3b3709,0x3b3708,0x3c3707,0x3c3706,0x3c3606,0x3d3605,0x3d3604,0x3d3603,0x960094453509,0xa400a246350a,0xb800b447350c,0xd700d149350f]
  | 20 => #[0xe800e24a3511,0xf400ec4b3512,0xff00f74c3513,0x11001064d3515,0x12101144e3517,0x12a011d4f3418,0x1350126503419,0x145013451341b,0x14f013d52341c,0x159014553341d,0x162014d54341e,0x168015254341f,0x172015a553420,0x17b0162563421,0x1840168573322,0x1940175583424,0x19d017b593325,0x1a601825a3326,0x1af01895b3327,0x1c101965d3329,0x1d001a05e332b,0x1d901a65f332c,0x1e201ac60332d,0x1e901af61322e,0x20101bd633231,0x20901c2643232,0x21201c6653233,0x21b01cb663234,0x26401d86b2f3f,0x26001d26a2e3f,0x25801d0692e3e,0x25301ca682d3e,0x25101c9672d3e,0x24901c7662d3d,0x24101c5652d3c,0x23801c2642d3b,0x23601bd642c3b,0x22c01ba622c3a,0x22301b7612c39,0x21b01b4602c38,0x21801b25f2c38,0x21201b05f2c37,0x20e01ab5e2b37,0x20801a95e2b36,0x1fd01a35c2b35,0x1f601a15c2b34,0x1f4019f5b2b34,0x1ee019d5b2b33,0x1eb019b5a2b33,0x1e20196592b32,0x1dc0193592b31,0x1d90191582b31,0x1cf0189572a30,0x1c90186572a2f,0x1c60184562a2f,0x1c00181562a2e,0x1bd017e552a2e,0x1b6017b552a2d,0x1b30179542a2d,0x1ad0175542a2c,0x1a4016f532a2b,0x1a3016d53292b,0x19b0169522a2a,0x1900160512929]
  | 21 => #[0x18a015c512928,0x1860159502928,0x1800155502927,0x17d01524f2927,0x176014e4f2926,0x16d01474e2925,0x16701434e2924,0x16301404d2924,0x15d013b4d2923,0x15101324c2822,0x14b012d4c2821,0x14101254b2820,0x137011c4a281f,0x13001184a281e,0x12c011449281e,0x126010f49281d,0x11f010a49281c,0x114010148281b,0x11300ff48271b,0x10900f747281a,0x10200f1472719,0xf600e6462718,0xf000e1462717,0xe400d6452716,0xdd00d1452715,0xca00c0442713,0xc300ba442712,0xb500ac432611,0xae00a6432610,0x98009242260e,0x91008c42260d,0x79007541260b,0x71006e41260a,0x410040402506,0x8c008540230f,0x94008c402310,0xaa009f402213,0xc000b3412215,0xc700b9412216,0xce00be412217,0xd500c4412218,0xda00c9422118,0xe100ce422119,0xe800d442211a,0xf400de43211b,0xfb00e343211c,0x10100e843211d,0x10d00f244211e,0x11400f744211f,0x11900f9442020,0x11d00fe452020,0x1240102452021,0x12a0106452022,0x12f010a462022,0x135010e462023,0x13b0112462024,0x1400116472024,0x146011a472025,0x1500121482026,0x14f011e481f26,0x1590125491f27,0x15f0128491f28,0x165012b491f29,0x169012e4a1f29]
  | 22 => #[0x16f01314a1f2a,0x17201344b1f2a,0x17801374b1f2b,0x182013c4c1f2c,0x186013b4c1e2d,0x189013d4d1e2d,0x18f013f4d1e2e,0x19301414e1e2e,0x19801434e1e2f,0x1a101474f1e30,0x1aa014b501e31,0x1b3014e511e32,0x1b10148511d32,0x1b70149511d33,0x1ba014b521d33,0x1c3014d531d34,0x1c8014e531d35,0x1cb014f541d35,0x1d40150551d36,0x1d4014a561c36,0x1d9014a561c37,0x1dc014b571c37,0x1e2014b571c38,0x1e4014c581c38,0x1ea014c581c39,0x1ec014c591c39,0x1f4014d5a1c3a,0x1f201445a1b3a,0x1fc01445c1b3b,0x20401445d1b3c,0x20601445e1b3c,0x20b01445e1b3d,0x20a013b5f1a3d,0x20d013d601a3d,0x2160146621a3e,0x213014662193e,0x21f015465193f,0x21f015e67183f,0x21c015e67173f,0x21e016268173f,0x219016268173e,0x216016268163e,0x215016268173d,0x211016268163d,0x20d016268163c,0x205016268153b,0x201016268153a,0x1fc0162681539,0x1ee015e671437,0x1e30159661435,0x1d40154651333,0x1c2014b631330,0x170011d5a1025,0x12100ed520f1a,0x11700e7510e19,0x10e00e0500e18,0xf800d14e0e15,0x520050420c04,0x3a0908,0x390a0a,0x38090c,0x37090d,0x36090f,0x350811]
  | 23 => #[0x350812,0x340813,0x340814,0x330815,0x330715,0x330816,0x320717,0x320718,0x320719,0x31071a,0x31071b,0x31071c,0x30061d,0x30061e,0x30061f,0x300620,0x2f0621,0x2f0622,0x2f0623,0x2f0624,0x2f0524,0x2f0525,0x2e0526,0x2f0526,0xb00002f0527,0x2e0528,0x2e0428,0x2e0429,0x2e042a,0x3200082f042a,0x42000d2f042b,0x5000122f042c,0x3c000b2e042c,0x5c00162f042d,0x6600192f042e,0x47000c2f032e,0x53000f2f032f,0x5d00122f0330,0x720018300331,0x55000b300232,0x7a001a300332,0x81001b300333,0x5e000d300233,0x6a0010310233,0x700011310234,0x770012310235,0x850015320236,0x500006320136,0x560007320137,0x600008330137,0x650009330138,0x6d000a340138,0x71000b340139,0x340039,0x7b000c35013a,0x35003a,0x36003a,0x36003b,0x37003b,0x37003c,0x38003c,0x39003d,0x3a003d,0x3b003e]
  | 24 => #[0x3c003e,0x3d003e,0x7d007d45003f,0x89008946003f,0x94009447003e,0x9e009e48003e,0xa800a849003e,0xa800a849003d,0xb100b14a003d,0xb900b94b003d,0xb900b94b003c,0xc200c24c003c,0xca00ca4d003b,0xd100d14e003a,0xd900d94f0039,0xd900d94f0038,0xe000e0500038,0xe000e0500037,0xe000e0500137,0xe000e0500136,0xe000e0500036,0xe700e7510136,0xe700e7510135,0xe700e7510134,0xed00ed520134,0xed00ed520133,0xf400ed520233,0xf400ed520232,0xf400ed520231,0xf400ed520230,0xf400ed52022f,0x11c00f453032f,0x11c00f453032e,0xf400ed52022e,0x11b00f453032d,0x11a00f453032c,0x11700ed52032c,0x11800f453032b,0x11700f453032a,0x11500ed52032a,0x12400ed520429,0x12200ed520428,0x12000ed520427,0x11e00ed520426,0x11b00ed520425,0x11900ed520424,0x11300e7510423,0x11c00e7510523,0x11900e7510522,0x11600e7510521,0x11300e7510520,0x10c00e050051f,0x10f00e050061e,0x10400d94f061c,0x10100d94f061b,0xfe00d94f061a,0xf500d14e0619,0xf200d14e0618,0xea00ca4d0617,0xed00ca4d0717,0xea00ca4d0716,0xdd00c24c0714,0xd100b94b0712,0xc500b14a0810]
  | 25 => #[0xb800a849080e,0xad009e48080d,0xaa009e48080c,0x9f009447080b,0x900089460909,0x6e0037191334,0x520021181234,0x73003a181335,0x850046181336,0x8a0048171337,0x930051171437,0xa2005b171438,0xaf0065171439,0xb4006716143a,0xc1006f16143b,0xc8007716153b,0xd4007f16153c,0xdb008517153c,0xe6008c17153d,0xed009317163d,0xf7009a17163e,0xfe009e18163e,0x10800a418163f,0x11900b41a173f,0x12e00c71d183f,0x13800d11e193f,0x13900d420193e,0x13e00d721193e,0x13500d321193d,0x13f00dc221a3d,0x14400e0231a3d,0x14000df241a3c,0x14500e3251a3c,0x13c00de251a3b,0x14100e2261a3b,0x14500e8261b3b,0x14a00eb271b3b,0x14100e7271b3a,0x14600ea281b3a,0x14200e9291b39,0x14700ed2a1b39,0x13f00e92a1b38,0x14400ec2b1b38,0x13c00e82b1b37,0x13f00ed2b1c37,0x14400f12c1c37,0x13c00ec2c1c36,0x14100f02d1c36,0x13d00ef2e1c35,0x13a00ee2f1c34,0x13700ee301c33,0x13a00f2301d33,0x13f00f6311d33,0x13700f2311d32,0x12f00ed311d31,0x13400f1321d31,0x13100f0331d30,0x12900eb331d2f,0x12e00f0341d2f,0x12600eb341d2e,0x12e00f3351e2e,0x12600ee351e2d,0x12b00f2361e2d,0x12400ed361e2c]
  | 26 => #[0x12100ed371e2b,0x11900e8371e2a,0x11f00ed381e2a,0x11700e7381e29,0x11500e7391e28,0x11700ea391f28,0x10f00e5391f27,0x10d00e53a1f26,0x10600df3a1f25,0x10b00e43b1f25,0x10400df3b1f24,0xfc00da3b1f23,0x10200df3c1f23,0xfb00da3c1f22,0xf300d43c1f21,0xf500d63c2021,0xf300d63d2020,0xec00d13d201f,0xeb00d13e201e,0xe300cb3e201d,0xdc00c53e201c,0xdb00c63f201b,0xd400c03f201a,0xd500c23f211a,0xce00bc3f2119,0xc600b63f2118,0xc600b7402117,0xbf00b1402116,0xb800ab402115,0xb000a4402114,0xa9009e402113,0xa10097402112,0x9c0094412210,0x94008d41220f,0x8d008741220e,0x86008041220d,0x7e007941220c,0x77007341220b,0x6f006c41220a,0x70006c41230a,0x680066412309,0x61005f412308,0x5a0058412307,0x3d2505,0x3d2506,0x3c2508,0x3c2509,0x3b250b,0x3a250d,0x39250f,0x39260f,0x22001b382611,0x390031372613,0x4c0042362615,0x4b0040352616,0x5d0051352617,0x5f0053352717,0x5f0052342718,0x600053332719,0x70006133271a,0x71006232271b,0x73006331271c,0x82007031271d,0x84007130271e]
  | 27 => #[0x91007d30271f,0x8900752f281f,0x9600812f2820,0x9700812e2721,0x9900832e2821,0x9d00852d2822,0xa000872c2823,0xad00932c2824,0xa7008c2a2825,0xb400972a2826,0xb8009a292827,0xbe009f282928,0xc300a2272929,0xc700a526292a,0xcb00a825292b,0xd000ab24292c,0xd500ae23292d,0xe000b823292e,0xdc00b5222a2e,0xde00b521292f,0xe100b8212a2f,0xed00c2212a30,0xf200c5202a31,0xeb00bf1f2a31,0xf700c81f2a32,0xf000c21e2a32,0xf600c61d2a33,0xfb00c91c2a34,0xfe00cd1c2b34,0x10300d01b2b35,0x10900d41a2b36,0x10e00d7192b37,0x10800d2182b37,0x11400db182b38,0x10e00d6172b38,0x11900de172b39,0x11400d9162b39,0x11f00e2162b3a,0x11d00e1152c3a,0x12200e5142c3b,0x12300e3122c3c,0x12900e7112c3d,0x12c00eb112d3d,0xef00c4193133,0xe900bf1a3132,0xdf00ba1c3230,0xd900b51d322f,0xce00ac1f322d,0xc800a820322c,0xb4009721322a,0xa9008f233228,0xab0091233328,0xa6008d243327,0xa00088253326,0x9b0084263325,0x950080273324,0x90007c283323,0x7500642a3320,0x7000602b331f,0x6e005f2c341e,0x5000442e341b,0x4c00402f341a,0x48003d303419,0x1f0017323416]
  | 28 => #[0x190013343414,0x343413,0x353512,0x363410,0x37350f,0x38350d,0x39350c,0x3e3503,0x4f004e413605,0x99009543360c,0x99009643370c,0xa0009d43370d,0xc500be443711,0xcc00c5443712,0xd300cb443713,0xda00d1443714,0xe100d8443715,0xe800de443716,0xf000e5443717,0xf700eb443718,0xfe00f1443719,0x10500f844371a,0x10d00fe44371b,0x114010444371c,0x11c010b44381d,0x122011044371e,0x123011144381e,0x12b011844381f,0x132011e443820,0x1350120433821,0x13c0126433822,0x144012c433823,0x14b0132433824,0x14f0134423825,0x156013a423826,0x15e0140423827,0x15a013c413827,0x1610142413828,0x1690148413829,0x16d014b40382a,0x174015040382b,0x17901543f392c,0x181015a3f392d,0x18001583f382d,0x17d01563e392d,0x185015c3e392e,0x18c01623e392f,0x189015e3d392f,0x19001643d3930,0x198016a3d3931,0x19901693b3932,0x1a0016f3b3933,0x1a501713a3934,0x1a1016e393934,0x1a90173393935,0x1ae0176383936,0x1b20178373937,0x1ae0175363937,0x1b7017b363938,0x1b30178353938,0x1bd0180353a39,0x1b9017c343a39,0x1b8017a343939,0x1be017f333a3a]
  | 29 => #[0x1c30182323a3b,0x1c0017f313a3b,0x1c50181303a3c,0x1c1017e2f3a3c,0x1c601812e3a3d,0x1c3017e2d3a3d,0x1c4017e2b3a3e,0x1c1017b2a3a3e,0x1bf0177273a3f,0x1bb0174263a3f,0x1b80171253a3f,0x1b2016d233b3f,0x1ae016a223b3f,0x1a1015f213b3e,0x19d015c203b3e,0x1940155203b3d,0x18f01511f3b3d,0x186014a1f3b3c,0x18101461e3b3c,0x177013e1e3b3b,0x16d01371e3b3a,0x16901331d3b3a,0x15f012a1d3b39,0x15401221d3b38,0x14a011a1d3b37,0x13f01111d3b36,0x14101131d3c36,0x13401081d3b35,0x136010a1d3c35,0x12b01011d3c34,0x12900ff1d3b34,0x11f00f81d3c33,0x12500fd1e3c33,0x11900f31e3c32,0x10e00e91e3c31,0x10200df1e3c30,0x10800e51f3c30,0xfc00db1f3c2f,0xf000d01f3c2e,0xea00cb203c2d,0xdd00c0203c2c,0xca00af213c2a,0xbc00a3213c29,0xb5009e223c28,0xa0008b233c26,0x890076243c24,0x670057263c21,0x53003b273c1f,0x500039283c1e,0x490034293c1c,0x4600312a3c1b,0xfc00f54c3c12,0x10d01054d3c14,0x139012c503c19,0x1540143523c1c,0x1640151533c1e,0x174015f543c20,0x17e0167553c21,0x184016c553c22,0x1940179563c24,0x1a40186573c26,0x1aa018a573c27,0x1b40192583c28,0x1ba0197583c29]
  | 30 => #[0x1c1019b583c2a,0x1ca01a3593c2b,0x1d101a7593c2c,0x1d701ac593c2d,0x1e101b25a3c2e,0x1e701b75a3c2f,0x1ee01bb5a3c30,0x1f401bf5a3c31,0x1fb01c45a3c32,0x20201c85a3c33,0x20901cc5a3c34,0x20f01d05a3c35,0x21601d45a3c36,0x21d01d85a3c37,0x21c01d55a3b37,0x22401db5a3c38,0x22201d95a3b38,0x22001d7593b38,0x22801dd593c39,0x22701db593b39,0x22e01de593b3a,0x22b01dc583b3a,0x23201e0583b3b,0x23001de573b3b,0x23701e2573b3c,0x23b01e3563b3d,0x23901e2553b3d,0x23d01e3543b3e,0x23b01e1533b3e,0x23401da4d3b3f,0x23101d84c3b3f,0x22f01d54c3a3f,0x22f01d64b3b3f,0x22101cb493a3e,0x21e01c9483a3e,0x21401c3473a3d,0x21101c1463a3d,0x20701ba453a3c,0x20401b8443a3c,0x1fa01b1433a3b,0x1f701af423a3b,0x1f001aa423a3a,0x1ed01a8413a3a,0x1e501a3413a39,0x1e201a0403a39,0x1db019b403a38,0x1d701993f3a38,0x1cc01903e3a37,0x1c301893e3936,0x1c101883d3a36,0x1b801803d3935,0x1b4017d3c3935,0x1a801743b3934,0x19501653a3932,0x18d015f3a3931,0x18501593a3930,0x1810156393930,0x178014f39392f,0x16c014538392e,0x164013f38392d,0x15b013838392c,0x157013437392c,0x14e012d37392b,0x146012637392a]
  | 31 => #[0x13d011f373929,0x1370119363829,0x1300113363928,0x127010c363927,0x126010a363827,0x11d0103363826,0x11400fb363825,0x10b00f4363824,0x10200ec363823,0xf800e4363822,0xf200de353822,0xef00dc363821,0xe500d3363820,0xdf00cd353820,0xdc00cb36381f,0xd200c236381e,0xc000b135381d,0xc800b936381d,0xbd00af36381c,0xb300a636381b,0xa8009b36381a,0x9c0091363819,0x8f0085363718,0x900086363818,0x84007a363817,0x74006b373715,0x65005d373714,0x55004e373713,0x41003b373712,0x42003d383711,0x290024383710,0x38370f,0x39370d,0x39370c,0x3b3707,0x3c3605,0x3f3300,0x403300,0xf000f403301,0x3a003a413302,0x40003f413303,0x570057423304,0x5d005d423305,0x70006f433306,0x70006f433206,0x760075433307,0x870085443308,0x870085443208,0x8d008a443209,0x9c009945320a,0xaa00a646320b,0xb000ac46320c,0xbd00b847320d,0xc300be47320e,0xcf00ca48320f,0xd500cf483210,0xdc00d5493210,0xe100da493211,0xed00e54a3212,0xf900f04b3213,0xf800ef4b3113,0xfe00f44b3114,0x10900fe4c3115,0x10f01034c3116]
  | 32 => #[0x11401084d3116,0x11a010d4d3117,0x12401164e3118,0x12a011b4e3119,0x12f011f4f3119,0x13501244f311a,0x13f012d50311b,0x149013651311c,0x14f013a51311d,0x153013e52311d,0x158014252301e,0x15c014653311e,0x162014b53311f,0x16b0152543020,0x1710156543021,0x1750159553021,0x17b015d553022,0x17e0161563022,0x1840165563023,0x18d016c573024,0x1970173583025,0x19d0177583026,0x1a0017a593026,0x1a6017e593027,0x1a901815a3027,0x1af01855a3028,0x1b8018b5b3029,0x1b701895b2f29,0x1c0018f5c2f2a,0x1c601935c2f2b,0x1c901955d2f2b,0x1cf01985d2f2c,0x1d1019b5e2f2c,0x1d7019e5e2f2d,0x1da01a05f2f2d,0x1e001a35f2f2e,0x1e901a9602f2f,0x1f201ad612f30,0x1f001ab612e30,0x1f901af622e31,0x1ff01b2622e32,0x20101b3632e32,0x20701b6632e33,0x21001ba642e34,0x21801bd652e35,0x21e01bf652e36,0x22101c1662e36,0x22501bf662d37,0x22801c0672d37,0x22d01c1672d38,0x23001c3682d38,0x23601c4682d39,0x23c01c5682d3a,0x23e01c6692d3a,0x24401c8692d3b,0x24401c36a2c3b,0x24a01c46a2c3c,0x25001c56a2c3d,0x25201c66b2c3d,0x25801c76b2c3e,0x25601c16b2b3e,0x25c01c16b2b3f,0x25a01c16a2b3f,0x25801bb6a2a3f]
  | 33 => #[0x25501ba692a3f,0x24e01b369293e,0x24d01b9682a3e,0x24b01b368293e,0x24901b267293e,0x24301b267293d,0x24101b166293d,0x23f01b065293d,0x23901b065293c,0x23701aa65283c,0x23501a964283c,0x22f01a864283b,0x22c01a763283b,0x22401a562283a,0x22201a461283a,0x21c01a3612839,0x21a019e612739,0x21901a2602839,0x212019c602738,0x20f019b5f2738,0x20901995f2737,0x20701985e2737,0x20101975e2736,0x1fe01955d2736,0x1f801945d2735,0x1f601925c2735,0x1f301915b2735,0x1ed018f5b2734,0x1eb018a5b2634,0x1e301875a2633,0x1da0183592632,0x1d1017f582631,0x1cb017d582630,0x1c8017b572630,0x1c0017656262f,0x1be017356252f,0x1b8017056252e,0x1b5016e55252e,0x1af016b55252d,0x1ac016954252d,0x1a6016654252c,0x1a3016453252c,0x19d016153252b,0x194015b52252a,0x18a0156512529,0x1890153512429,0x1850152512528,0x181014f502528,0x17a0149502427,0x17601464f2427,0x17001434f2426,0x16d01404e2426,0x167013c4e2425,0x16101384e2424,0x15d01354d2424,0x15701314d2423,0x153012e4c2423,0x14d012a4c2422,0x14301224b2421,0x13d011e4b2420,0x13c011c4b2320,0x13101144a231f,0x12b01104a231e,0x127010c49231e]
  | 34 => #[0x121010749231d,0x11b010349231c,0x11000fa48231b,0x10a00f548231a,0x10500f047231a,0xfe00ec472319,0xfd00ea472219,0xf200e0462218,0xec00db462217,0xe500d6462216,0xd900cc452215,0xd300c7452214,0xc600bb442213,0xc000b6442212,0xb900b0442211,0xb100a8432111,0xab00a3432110,0xa4009d43210f,0x95008f42210e,0x8e008942210d,0x88008342210c,0x81007d42210b,0x76007241210b,0x6f006b41210a,0x680065412109,0x670064412009,0x60005d412008,0x590057412007,0x40003e402006,0x370036402005,0x2d002d402004,0x240023402003,0x190019402002,0xe000e402001,0xe000e401f01,0x401f00,0x3f1f00,0x3f1f01,0x3f1f02,0x3f1f03,0x3f1f04,0x700063f1f05,0x20001f3f1e06,0x2f002d3f1e07,0x3b00393f1e08,0x4600433f1e09,0x50004d3f1e0a,0x5a00563f1e0b,0x63005e3f1e0c,0x6c00663f1e0d,0x74006d3f1d0e,0x7c00743f1d0f,0x84007c3f1d10,0x8c00833f1d11,0x9400893f1d12,0x9c00903f1d13,0xa50099401d13,0xac009f401d14,0xb400a5401d15,0xba00aa401c16,0xc100af401c17,0xce00bb411c18,0xd500c0411c19,0xdc00c5411c1a]
  | 35 => #[0xe300ca411c1b,0xef00d5421c1c,0xf600d9421c1d,0xf400d7421b1d,0xfb00db421b1e,0x10600e5431b1f,0x10d00e9431b20,0x11800f1441b21,0x11e00f5441b22,0x12400f9441b23,0x12900fc451b23,0x12f0100451b24,0x12d00fc451a24,0x1380103461a25,0x13e0106461a26,0x142010a471a26,0x148010c471a27,0x14e010f471a28,0x1520112481a28,0x1580115481a29,0x161011a491a2a,0x165011749192b,0x16f011b4a192c,0x178011e4b192d,0x17e01204b192e,0x18101224c192e,0x18701234c192f,0x19001264d1930,0x19101204e1830,0x19601214e1831,0x19f01224f1832,0x1a401234f1833,0x1a70124501833,0x1b00125511834,0x1b50125511835,0x1b80126521835,0x1b5011d521735,0x1bd011d531736,0x1c0011d541736,0x1c6011e541737,0x1c8011e551737,0x1ce011e551738,0x1ca0114551638,0x1d0011e561738,0x1d5011e561739,0x1d20114561639,0x1d50114571639,0x1dc011458163a,0x1e4011859163b,0x1e3011d5a153b,0x1ea01235b153c,0x1ed01285c153c,0x1f101285c153d,0x1f4012d5d153d,0x1f601325e153d,0x1f201325e143d,0x1f601325e143e,0x1f901385f143e,0x1fb013d60143e,0x202014161143f,0x1ff014662133f,0x202014b63133f,0x1fd014b63123f,0x204015064133f]
  | 36 => #[0x1ff015064123f,0x201015465123f,0x1fe015966113f,0x1fa015966113e,0x1f7015966113d,0x1f4015e67103d,0x1f0015e67103c,0x1e7015e670f3b,0x1ed015e67103b,0x1ea015966103b,0x1e50159660f3b,0x1e10159660f3a,0x1de0159660f39,0x1da0159660f38,0x1d50159660e38,0x1d30154650e38,0x1cf0154650e37,0x1cc0154650e36,0x1c80154650e35,0x1c60150640e35,0x1c20150640e34,0x1bd0150640d34,0x1b7014b630d33,0x1b4014b630d32,0x1b10146620d32,0x1ad0146620d31,0x1a80146620c31,0x1aa0146620d30,0x1a70141610d30,0x19f0141610c2f,0x19c013d600c2f,0x199013d600c2e,0x195013d600c2d,0x19201385f0c2d,0x18f01385f0c2c,0x18801325e0c2b,0x18401325e0b2b,0x17d012d5d0b2a,0x17a012d5d0b29,0x17601285c0b29,0x17301285c0b28,0x16f01285c0b27,0x16c01235b0b27,0x16901235b0b26,0x165011d5a0b26,0x162011d5a0b25,0x15e011d5a0a25,0x1570118590a24,0x1500112580a23,0x14c0112580a22,0x145010c570a21,0x13a0106560920,0x13e0106560a20,0x1360100550a1f,0x130010055091e,0x12800fa54091d,0x12000f453091c,0x11d00f453091b,0x11900ed52091b,0x11500ed52091a,0x10d00e7510919,0x10a00e7510819,0x10700e7510818,0x10200e0500818]
  | 37 => #[0xfa00d94f0817,0xf700d94f0816,0xee00d14e0815,0xeb00d14e0814,0xe300ca4d0714,0xe200ca4d0813,0xd900c24c0812,0xd700c24c0712,0xcd00b94b0711,0xc400b14a0710,0xc100b14a070f,0xb700a849070e,0xac009e48070d,0xa9009e48070c,0xa7009e48060c,0x9c009447060b,0x9a009447060a,0x91008946060a,0x8e0089460609,0x81007d450608,0x740070440607,0x710070440606,0x640061430606,0x610061430605,0x50004f420604,0x4f004f420504,0x4f004f420503,0x380038410502,0x380038410501,0xa000a400501,0x400500,0x3f0500,0x3f0400,0x3e0401,0x3d0402,0x3d0403,0x3c0403,0x3c0404,0x3b0405,0x3a0406,0x3a0407,0x390408,0x390308,0x390309,0x38030a,0x38030b,0x37030c,0x36030d,0x36020d,0x36030e,0x35030f,0x350210,0x340211,0x340212,0x330212,0x330213,0x330214,0x320215,0x320115,0x320116,0x310117,0x310118,0x310119,0x300119]
  | 38 => #[0x30011a,0x30001a,0x30011b,0x30011c,0x2f001c,0x2f001d,0x2f001e,0x2e001f,0x2e0020,0x2e0021,0x2e0022,0x2e0023,0x2d0024,0x2d0025,0x2d0026,0x2d0027,0x2d0028,0x2d0029,0x2d002a,0x2d002b,0x2d002c,0x2d002d,0x2d002e,0x2d002f,0x2d0030,0x2d0031,0x2e0031,0x2e0032,0x2e0033,0x2e0034,0x2f0034,0x2f0035,0x2f0036,0x300036,0x300037,0x310038,0x310039,0x98000e39013e,0x9c000e3a013e,0x9f000e3b013e,0xa0000e3b013f,0xa3000e3c013f,0xa5000e3d013f,0xde001d3e023f,0xe0001d3f023f,0xe3001d40023f,0x108003841033f,0xe7004f42023f,0x10b004f42033f,0x10d006143033f,0x110007044033f,0x10e007044033e,0x12a007d45043e,0x12d008946043e,0x12d009447043d,0x12f009e48043d,0x12e009e48043c,0x14300a849053c,0x14600b14a053c,0x14400b14a053b,0x14600b94b053b,0x15600b94b063b,0x15300b94b063a,0x15600c24c063a]
  | 39 => #[0x15300c24c0639,0x15600ca4d0639,0x15300ca4d0638,0x15300d14e0637,0x15f00d14e0737,0x15c00d14e0736,0x15f00d94f0736,0x15c00d94f0735,0x15800d94f0734,0x16100d94f0834,0x16100e0500833,0x15800e0500733,0x15e00e0500832,0x15a00e0500831,0x15a00e7510830,0x15700e751082f,0x15d00e751092f,0x15a00e751092e,0x15600e751092d,0x15200e751092c,0x14f00e751092b,0x15400e7510a2b,0x15000e7510a2a,0x14b00e751092a,0x14c00e7510a29,0x14800e7510a28,0x14400e7510a27,0x14000e7510a26,0x13800e0500a25,0x14000e7510b25,0x13c00e0500b25,0x13800e0500b24,0x13400e0500b23,0x13000e0500b22,0x12c00e0500b21,0x12400d94f0b20,0x12000d94f0b1f,0x11e00d94f0c1e,0x11500d14e0c1d,0x11100d14e0c1c,0x10d00d14e0c1b,0x10900d14e0c1a,0x10400ca4d0c1a,0x10000ca4d0c19,0x10200ca4d0d19,0xfe00ca4d0d18,0xf300c24c0c17,0xf400c24c0d17,0xf000c24c0d16,0xec00c24c0d15,0xe600b94b0d15,0xe200b94b0d14,0xd800b14a0d13,0xd400b14a0d12,0xd500b64a0e12,0xd100b54a0e11,0xc600af490e10,0xc200ad490e0f,0xb700a6480e0e,0xac009d470e0d,0xa8009b470e0c,0x9b0091460e0b,0x97008f460e0a,0x980090460f0a]
  | 40 => #[0x8b0084450f09,0x870081450f08,0x780074440f07,0x740071440f06,0x650062430f05,0x610061430f04,0x520051420f04,0x4f004f421003,0x3c003b411003,0x380038410f02,0x380038411001,0xc000c401001,0x401000,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3d1102,0x3c1103,0x3c1104,0x3b1104,0x3b1105,0x3a1106,0x3a1107,0x391107,0x391108,0x381108,0x381109,0x37110a,0x37120a,0x36120b,0x36120c,0x35120d,0x34120e,0x34120f,0x33120f,0x331210,0x321311,0x311212,0x311312,0x301313,0x301314,0x2f1315,0x2e1316,0x2e1317,0x2d1317,0x2d1417,0x2c1418,0x2c1419,0x2b141a,0x2a141b,0x2a141c,0x29141c,0x29141d,0x28141e,0x27141f,0x27151f,0x271520,0x261520,0x261521,0x251521,0x251522,0x251523,0x241523]
  | 41 => #[0x241524,0x231524,0x231525,0x221525,0x221626,0x211627,0x211628,0x201628,0x201629,0x1f162a,0x21000a1f172b,0x1e172b,0x1500041e162c,0x1d172c,0x3600161d172d,0x3f001c1c172e,0x5a00301c172f,0x4800211b172f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x610034191831,0x760044191832,0x880052191833,0x7c0048181833,0x8d0055181834,0x82004c171834,0x990060171935,0x9f0063161936,0xae006e161937,0xa50066151937,0xb30071151938,0xc1007b151939,0xc70082151a39,0xd4008b151a3a,0xd9008e141a3b,0xe50096141a3c,0xea009c141b3c,0xf100a2151b3c,0xfc00a9151b3d,0x10700b1151b3e,0x10c00b7151c3e,0x11200bb161c3e,0x11c00c2161c3f,0x12200c7171c3f,0x12c00d1181d3f,0x13100d5191d3f,0x13600d91a1d3f,0x13a00df1a1e3f,0x13f00e31b1e3f,0x14400e71c1e3f,0x13b00e11c1e3e,0x14000e51d1e3e,0x14500e91e1e3e,0x14900ee1e1f3e,0x14d00f21f1f3e,0x14400ec1f1f3d,0x14900f0201f3d,0x14e00f4211f3d,0x14500ef211f3c,0x14900f2221f3c,0x15200fb23203c,0x14900f623203b,0x14d00fa24203b]
  | 42 => #[0x15200fd25203b,0x14900f825203a,0x14e00fc26203a,0x14500f7262039,0x14a00fa272039,0x14d00ff272139,0x14900fd282138,0x14500fc292137,0x14a01002a2137,0x14100fa2a2136,0x14600ff2b2136,0x14300fd2c2135,0x13d00fc2c2234,0x14201002d2234,0x13e00fe2e2233,0x13b00fd2f2232,0x13200f72f2231,0x13700fc302231,0x13400fb312230,0x12e00f831232f,0x13300fd32232f,0x13000fb33232e,0x12700f633232d,0x12d00fa34232d,0x12400f534232c,0x12100f435232b,0x11f00f236232a,0x12100f536242a,0x11800ef362429,0x11e00f4372429,0x11600ee372428,0x11300ed382427,0x10b00e7382426,0x10900e7392425,0x10100e0392424,0x10700e63a2424,0xff00e03a2423,0x10000e23a2523,0xf800dc3a2522,0xf500d93b2421,0xf600db3b2521,0xee00d53b2520,0xf400db3c2520,0xed00d43c251f,0xe500ce3c251e,0xe300ce3d251d,0xdc00c73d251c,0xd400c13d251b,0xd300c13e251a,0xd400c33e261a,0xcc00bc3e2619,0xc400b53e2618,0xbc00ae3e2617,0xc400b63f2617,0xbc00af3f2616,0xb400a83f2615,0xac00a13f2614,0xa4009a3f2613,0x9c00933f2612,0xa6009d402712,0x9e0096402711,0x96008f402710,0x8e008840270f,0x86008140270e]
  | 43 => #[0x7e007940270d,0x76007240270c,0x6e006a40270b,0x65006240270a,0x5d005b402809,0x540052402808,0x540052402708,0x4b004a402807,0x420041402806,0x390038402805,0x2f002e402804,0x250025402803,0x1a001a402802,0xe000e402801,0x402800,0x3f2800,0x3f2900,0x3f2901,0x3f2902,0x3e2903,0x3e2904,0x3d2905,0x3d2906,0x3d2907,0x3c2a08,0x3c2a09,0x3c290a,0x3c2a0a,0x3b2a0b,0x3b2a0c,0x3a2a0d,0x1c00183a2a0e,0xb0007392a0f,0x32002c392a10,0x2d0026382a11,0x43003c382a12,0x45003e382b12,0x43003b372b13,0x55004d372b14,0x420039362b14,0x55004b362b15,0x55004b352b16,0x66005a352b17,0x67005b342b18,0x750068342b19,0x68005b332b19,0x770069332b1a,0x79006a322b1b,0x870077322b1c,0x7d006e312c1c,0x8b007b312c1d,0x8e007c302c1e,0x9b0088302c1f,0x91007e2f2c1f,0x9400812e2c20,0xa1008c2e2c21,0xa5008f2d2c22,0xa900912c2c23,0xac00942b2c24,0xb9009f2b2c25,0xb000972a2c25,0xb200992a2d25,0xbf00a42a2d26,0xc300a7292d27]
  | 44 => #[0xbb009f282d27,0xc700aa282d28,0xcc00ad272d29,0xd000b0262d2a,0xd500b3252d2b,0xda00b7242d2c,0xdf00ba232d2d,0xe600c0222e2e,0xeb00c4212e2f,0xf000c8202e30,0xfc00d1202e31,0xf600cb1f2e31,0xfb00cf1e2e32,0x10000d31d2e33,0x10600d61c2e34,0x10200d41b2f34,0x10e00dd1b2f35,0x10800d81a2f35,0x11400e11a2f36,0x10e00dc192f36,0x11900e5192f37,0x11400e0182f37,0x11f00e9182f38,0x11900e3172f38,0x12500ec172f39,0x11f00e7162f39,0x12500eb152f3a,0x12800ef15303a,0x12300ea14303a,0x12e00f314303b,0x13400f713303c,0x13000f110303d,0x13300f510313d,0x13e00fe10313e,0x13c00fa10303e,0x14a010610313f,0x14d010a10323f,0x141010110323e,0x144010510333e,0x13900fc10333d,0x13e010011333d,0x13200f711333c,0x13700fc12333c,0x12c00f312333b,0x13400fb13343b,0x12800f213343a,0x12500ef13333a,0x12200ed143439,0x11600e4143438,0x11b00e9153438,0x10f00df153437,0x10900da163436,0xfd00d0163435,0x10300d6173435,0xf900ce173534,0xff00d4183534,0xf000c7183433,0xf200ca183533,0xec00c5193532,0xdf00b9193531,0xe600c01a3531,0xd800b41a3530,0xdf00bb1b3530,0xd200b01b352f]
  | 45 => #[0xcc00ab1c352e,0xc500a61d352d,0xbf00a11e352c,0xc700a91f352c,0xb9009c1f352b,0xb3009720352a,0xb5009a20362a,0xa6008c203629,0xaf0095213629,0xa00087213628,0xa90090223628,0x990082223627,0xa3008b233627,0x93007d233626,0x9d0086243626,0x8d0077243625,0x970082253625,0x870072253624,0x92007d263624,0x81006d263623,0x7b0068273622,0x750063283621,0x6f005f293620,0x5a004b29361f,0x69005a2a361f,0x5400452a361e,0x6400552b361e,0x4d00402b361d,0x4a003d2c371c,0x4400382d371b,0x2300182d371a,0x3e00332e371a,0x1f00152e3719,0x38002e2f3719,0x1a00122f3718,0x16000f303717,0x11000c313716,0xd0008313715,0xd0008323715,0x70005323714,0x70005333714,0x20001333713,0x343712,0x353711,0x353710,0x36370f,0x37370e,0x37370d,0x38380c,0x39370b,0x39380a,0x3a3809,0x3a3808,0x3b3808,0x3b3807,0x3c3806,0x3c3805,0x3d3804,0x3d3803,0x3e3802,0x3e3801,0x3f3801,0x3f3800,0x403800]
  | 46 => #[0xf000f403801,0x3a003a413802,0x400040413803,0x470047413804,0x4f004e413905,0x650064423906,0x650064423806,0x6c006a423907,0x730071423908,0x850083433909,0x8c008943390a,0x93009043390b,0x9a009743390c,0xa1009d43390d,0xa800a443390e,0xb700b244390f,0xbe00b9443910,0xc500bf443911,0xcd00c6443912,0xd400cc443913,0xdb00d3443914,0xe200d9443915,0xea00e0443916,0xf100e6443917,0xf800ed443918,0xff00f3443919,0x10700fa443a1a,0x10f0101443a1b,0x10e010044391b,0x1160107443a1c,0x11d010d443a1d,0x1250113443a1e,0x12c011a443a1f,0x1340120443a20,0x1370122433a21,0x13e0128433a22,0x146012e433a23,0x14d0134433a24,0x1490130423a24,0x1510137423a25,0x158013d423a26,0x1600143423a27,0x1630145413a28,0x16b014b413a29,0x16f014e403a2a,0x1770154403a2b,0x17a01563f3a2c,0x182015c3f3a2d,0x186015e3e3a2e,0x18e01643e3a2f,0x19301683d3b30,0x19601683c3a31,0x197016a3c3b31,0x19f01703c3b32,0x19b016d3b3b32,0x1a301733b3b33,0x1a801753a3b34,0x1ac0178393b35,0x1a80174383b35,0x1b1017a383b36,0x1b5017d373b37,0x1ba017f363b38,0x1b6017c353b38,0x1bf0182353b39]
  | 47 => #[0x1bb017f343b39,0x1c30185343b3a,0x1c00182333b3a,0x1bc017e323b3a,0x1c50184323b3b,0x1c10181313b3b,0x1ca0187313b3c,0x1c60184303b3c,0x1c301812f3b3c,0x1cb01872f3b3d,0x1c801842e3b3d,0x1c401812d3b3d,0x1ca01832c3b3e,0x1c601802b3b3e,0x1c3017d2a3b3e,0x1c401802a3c3e,0x1ca0183293c3f,0x1c80180293b3f,0x1c60180283c3f,0x1c3017d273c3f,0x1bf0179263c3f,0x1bb0176253c3f,0x1b80173243c3f,0x1b40170233c3f,0x1b0016c223c3f,0x1a30162213c3e,0x19f015f203c3e,0x1950157203c3d,0x19101541f3c3d,0x18301491e3c3c,0x17901411e3c3b,0x175013d1d3c3b,0x16b01351d3c3a,0x161012d1d3c39,0x15601251d3c38,0x14b011c1d3c37,0x11400ee1d3c32,0xf600d51e3c2f,0xe900ca1e3c2e,0xe300c51f3c2d,0xd600b91f3c2c,0xd000b4203c2b,0xc200a8203c2a,0xad0095213c28,0xa60090223c27,0x960081223c26,0x8f007b233c25,0x760064243c23,0x6f005e253c22,0x560040263c20,0x580057423c04,0x920090453c08,0xb400b1473c0b,0xf100ea4b3c11,0x10200fa4c3c13,0x12201184f3b16,0x129011d4f3c17,0x139012b503b19,0x149013a513b1b,0x14d013e523b1b,0x1530143523b1c,0x1590148523b1d,0x1630150533b1e,0x1690155533b1f]
  | 48 => #[0x16d0159543b1f,0x173015e543b20,0x17d0166553b21,0x183016b553b22,0x18a0170553b23,0x18d0173563b23,0x1930178563b24,0x19a017d563b25,0x1a30184573b26,0x1aa0189573b27,0x1b0018e573b28,0x1b30191583b28,0x1b90195583b29,0x1c0019a583b2a,0x1c6019e583b2b,0x1c901a1593b2b,0x1d001a5593b2c,0x1d601aa593b2d,0x1dd01ae593b2e,0x1e301b3593b2f,0x1ed01b95a3b30,0x1f301bd5a3b31,0x1fa01c25a3b32,0x20101c65a3b33,0x20701ca5a3b34,0x20601c75a3a34,0x20e01ce5a3b35,0x20d01cb5a3a35,0x21401cf5a3a36,0x21101cd593a36,0x21a01d35a3a37,0x21801d1593a37,0x21f01d5593a38,0x22501d8593a39,0x22c01dc593a3a,0x22a01da583a3a,0x23101dd583a3b,0x22e01db573a3b,0x23501df573a3c,0x23a01e1563a3d,0x23701df553a3d,0x23e01e2553a3e,0x23c01e0543a3e,0x23a01dd54393e,0x23901df533a3e,0x23801dc53393e,0x23c01dd52393f,0x23a01db51393f,0x23801da50393f,0x23501d84f393f,0x23301d64e393f,0x23001d44d393f,0x22e01d24c393f,0x22b01d04b393f,0x22401cc4b393e,0x22101ca4a393e,0x21f01c849393e,0x21d01c649383e,0x21c01c648393e,0x21b01c448383e,0x21101bd47383d,0x20e01bb46383d,0x20401b545383c,0x20101b344383c]
  | 49 => #[0x1f701ac43383b,0x1f401aa42383b,0x1ed01a542383a,0x1ea01a341383a,0x1e2019e413839,0x1df019c403839,0x1d401943f3838,0x1d301913f3738,0x1c9018c3e3837,0x1c801893e3737,0x1c001843e3736,0x1bc01813d3736,0x1b5017c3d3735,0x1b101793c3735,0x1a901733c3734,0x1a501703b3734,0x19e016a3b3733,0x19601653b3732,0x19201613a3732,0x18a015b3a3731,0x18201553a3730,0x17e0152393730,0x176014c39372f,0x16d014539372e,0x169014138372e,0x161013b38372d,0x160013938362d,0x157013338362c,0x153012e37362c,0x14a012837362b,0x142012137362a,0x13a011a373629,0x12c010e363628,0x1230107363627,0x11a0100363626,0x11100f8363625,0x10800f1363624,0xff00e9363623,0xf600e1363622,0xed00d9363621,0xe600d2353621,0xe300d0363620,0xe200cf363520,0xd800c736351f,0xc700b735351e,0xcf00be36351e,0xc400b536351d,0xba00ac36351c,0xaf00a236351b,0xa4009836351a,0x99008d363519,0x8d0082363518,0x800076363517,0x720069363516,0x7f0076373516,0x710069373515,0x63005b373514,0x52004b373513,0x51004a373413,0x3e0038373512,0x53004c383512,0x3e0038383411,0x23001e383410,0x38340f]
  | 50 => #[0x39340e,0x39340d,0x39340c,0x39340b,0x3a340b,0x3a340a,0x3b3409,0x3b3408,0x3b3407,0x3c3406,0x3c3306,0x3c3405,0x3d3404,0x3d3303,0x3e3302,0x3e3301,0x380038413601,0x520052423603,0x810080443607,0xe300dc4a3510,0x11a010f4e3416,0x12b011e4f3518,0x13f012f51341a,0x20d01c3633233,0x21601c7643234,0x21e01cb653235,0x21d01c8653135,0x22b01ce663137,0x23401d2673138,0x23c01d5683139,0x24201d768313a,0x24501d869313a,0x24301d469303a,0x24b01da69313b,0x24901d669303b,0x24f01d769303c,0x25101d86a303c,0x25701d96a303d,0x25d01db6a303e,0x25c01d66a2f3e,0x26201d76a2f3f,0x25f01d6692f3f,0x25d01d1692e3f,0x25b01d0682e3f,0x25901cf672e3f,0x25101cd662e3e,0x24d01c7652d3e,0x24a01c6642d3e,0x24401c5642d3d,0x24201c4632d3d,0x23a01c1622d3c,0x23701c0612d3c,0x23101bf612d3b,0x22f01ba612c3b,0x22d01b9602c3b,0x22701b7602c3a,0x22401b65f2c3a,0x21c01b35e2c39,0x21901b15d2c39,0x21301af5d2c38,0x21101ae5c2c38,0x20a01ab5c2c37,0x20801aa5b2c37,0x20601a65b2b37]
  | 51 => #[0x1fd01a25a2b36,0x1f701a05a2b35,0x1f5019e592b35,0x1f2019c582b35,0x1ec0199582b34,0x1e30195572b33,0x1da0190562b32,0x1d1018b552b31,0x1c60182542a30,0x1bd017d532a2f,0x1b30177522a2e,0x1ad0173522a2d,0x1aa0171512a2d,0x1a4016d512a2c,0x1a1016b502a2c,0x19a0167502a2b,0x199016450292b,0x19101604f2a2a,0x18601574e2929,0x17f01534e2928,0x17c01504d2928,0x176014c4d2927,0x16c01454c2926,0x162013d4b2925,0x15b01394b2924,0x15101304a2923,0x149012a4a2822,0x1450126492822,0x13f0122492821,0x139011d492820,0x1340119482820,0x12e011448281f,0x123010b47281e,0x11c010647281d,0x11100fd46281c,0x10b00f746281b,0x10a00f646271b,0x10400f246281a,0xff00ed45281a,0xf700e7452719,0xeb00dc442718,0xe500d6442717,0xde00d1442716,0xd100c5432715,0xca00bf432714,0xc300b9432713,0xb500ac422712,0xae00a6422711,0xad00a5422611,0xa6009f422610,0x9f009942260f,0x97009041260f,0x8f008941260e,0x88008341260d,0x80007c41260c,0x65006240260a,0x5c005a402609,0x5c0059402509,0x530051402508,0x4a0049402507,0x6c006840230b,0x74006f40230c,0x7c007740230d,0x84007e40230e]
  | 52 => #[0xa3009a412211,0xaa00a0412212,0xb100a6412213,0xb800ad412214,0xc600b9422215,0xcd00bf422216,0xd400c5422217,0xdb00ca422218,0xe000cf432118,0xe700d4432119,0xed00d943211a,0xf900e344211b,0x10000e844211c,0x10600ed44211d,0x10b00f245211d,0x11200f745211e,0x11800fb45211f,0x11d00ff46211f,0x1220102462020,0x1280106462021,0x133010e472022,0x1390112472023,0x13e0116482023,0x144011a482024,0x14e0121492025,0x1540125492026,0x1520122491f26,0x15c01284a1f27,0x162012b4a1f28,0x166012e4b1f28,0x16c01314b1f29,0x17601374c1f2a,0x17c013a4c1f2b,0x17f013c4d1f2b,0x185013f4d1f2c,0x18901414e1f2c,0x18d013f4e1e2d,0x19601444f1e2e,0x19f0147501e2f,0x1a50149501e30,0x1a8014b511e30,0x1b1014e521e31,0x1b60150521e32,0x1b7014b531d32,0x1bd014c531d33,0x1c0014d541d33,0x1c5014e541d34,0x1c8014f551d34,0x1ce0150551d35,0x1d10151561d35,0x1d60151561d36,0x1d90152571d36,0x1d7014a571c36,0x1df014b581c37,0x1e7014c591c38,0x1ef014d5a1c39,0x1f2014d5b1c39,0x1f7014d5b1c3a,0x1f9014d5c1c3a,0x1f701445c1b3a,0x1fe01445d1b3b,0x20101445e1b3b,0x20801455f1b3c,0x2100145601b3d]
  | 53 => #[0x20f0141611a3d,0x219014b631a3e,0x215014b63193e,0x221015966193f,0x222016268183f,0x1d90150641434,0x1cf014b631333,0x1c40146621331,0x1c10146621231,0x1ae013d60122e,0x1a701385f122d,0x1a301385f122c,0x19b01325e122b,0x19901325e112b,0x191012d5d112a,0x18a01285c1129,0x18601285c1128,0x17e01235b1127,0x177011d5a1126,0x172011d5a1125,0x16c0118591025,0x1680118591024,0x1650112581024,0x1610112581023,0x159010c571022,0x1510106561021,0x14a0106560f20,0x1490100551020,0x144010055101f,0x13a00fa540f1e,0x13200f4530f1d,0x12e00f4530f1c,0x12500ed520f1b,0x11d00e7510f1a,0x11800e7510f19,0x11200e0500e19,0x10900d94f0e18,0x10500d94f0e17,0xfc00d14e0e16,0xef00ca4d0e14,0xe500c24c0e13,0xdb00b94b0e12,0xd000b14a0d11,0xcc00b14a0d10,0xc100a9490d0f,0xb200a1480d0d,0xa70099470d0c,0xa60096470c0c,0x97008d460d0a,0x890081450c09,0x7b0075440c08,0x680064430c06,0x37090e,0x360910,0x360810,0x340815,0x330817,0x330717,0x330718,0x32071a,0x32071b,0x31061d,0x31061e,0x31061f]
  | 54 => #[0x310620,0x300621,0x300622,0x300623,0x300624,0x300524,0x300525,0x1e0004300526,0x36000c300527,0x460013300528,0x250005300428,0x39000b300429,0x48001030042a,0x55001430042b,0x5f001830042c,0x69001b30042d,0x76002031042d,0x7e002331042e,0x66001531032e,0x6e001731032f,0x760019310330,0x7d001b310331,0x87001e320331,0x6e0011320232,0x8d001f320332,0x930020320333,0x740012320233,0x830015330234,0x880016330235,0x900017340235,0x950018340236,0x650009340136,0x71000b350137,0x75000b350138,0x7c000c360138,0x7f000c360139,0x360039,0x85000d370139,0x87000d37013a,0x37003a,0x38003a,0x38003b,0x39003b,0x3a003c,0x3b003c,0x3b003d,0x3c003d,0x3d003d,0x3e003e,0x3f003e,0x40003e,0x94009447003f,0x9e009e48003f,0xa800a849003f,0xb100b14a003e,0xb900b94b003e,0xc200c24c003d,0xca00ca4d003d,0xca00ca4d003c,0xd100d14e003c,0xd900d94f003b,0xe000e050003a,0xe700e7510039,0xe700e7510038]
  | 55 => #[0xed00ed520038,0xed00ed520037,0xed00ed520137,0xed00ed520136,0xed00ed520036,0xf400f4530135,0xf400f4530134,0xf400f4530133,0xf400f4530233,0xfa00fa540232,0xfa00fa540231,0xfa00fa540230,0xfa00fa54022f,0x11e00fa54032f,0x11e00fa54032e,0xfa00fa54022e,0x11d00fa54032d,0x11c00fa54032c,0x11b00fa54032b,0x11a00fa54032a,0x12700f4530429,0x12b00fa540429,0x12500f4530428,0x12300f4530427,0x12100f4530426,0x11f00f4530425,0x11700ed520423,0x12000ed520523,0x11d00ed520522,0x11100e751051f,0x10c00e050061d,0x10800e050061c,0xe600ca4d0715,0x80007d450907,0x940051181337,0xbc006d17143a,0xc9007617143b,0xd0007d17153b,0xed009118153d,0xf3009818163d,0x10400a319163e,0x11300ad1a163f,0x11e00b81b173f,0x12400bc1c173f,0x13300cb1e183f,0x13800ce1f183f,0x13d00d51f193f,0x14200d820193f,0x14300db22193e,0x14800de23193e,0x13f00da23193d,0x14800e4241a3d,0x14d00e7251a3d,0x14900e6261a3c,0x14e00ea271a3c,0x14600e6271a3b,0x14a00e9281a3b,0x14e00ef281b3b,0x15300f2291b3b,0x14b00ee291b3a,0x14f00f12a1b3a,0x14c00f12b1b39,0x15100f42c1b39,0x14900f02c1b38]
  | 56 => #[0x14d00f42d1b38,0x14500ef2d1b37,0x14900f42d1c37,0x14d00f82e1c37,0x14a00f72f1c36,0x14f00fb301c36,0x14700f7301c35,0x14400f6311c34,0x14800fa321c34,0x14100f6321c33,0x14400fa321d33,0x14800fe331d33,0x14100fa331d32,0x13900f5331d31,0x13e00f9341d31,0x13b00f8351d30,0x13300f4351d2f,0x13800f8361d2f,0x13100f3361d2e,0x13800fb371e2e,0x13000f7371e2d,0x12e00f6381e2c,0x12600f1381e2b,0x12b00f6391e2b,0x12400f1391e2a,0x12200f13a1e29,0x11a00ec3a1e28,0x12200f43b1f28,0x11a00ef3b1f27,0x11300ea3b1f26,0x11800ef3c1f26,0x11100e93c1f25,0x10a00e43c1f24,0x10f00e93d1f24,0x10800e43d1f23,0x10100df3d1f22,0xff00df3e1f21,0x10100e13e2021,0xfa00dc3e2020,0xf200d73e201f,0xf800dc3f201f,0xf100d73f201e,0xea00d13f201d,0xe300cc3f201c,0xe900d240201c,0xe200cc40201b,0xdb00c740201a,0xdc00c840211a,0xd500c3402119,0xce00bd402118,0xcd00bd412117,0xc600b7412116,0xbf00b1412115,0xb800ab412114,0xb000a5412113,0xa9009f412112,0x520051412306,0x4b004a412305,0x3e2402,0x3d2404,0x3c2407,0x3c2507,0x3b2509,0x3b250a]
  | 57 => #[0x3a250b,0x3a250c,0x39250d,0x39250e,0x38250f,0x38260f,0x372610,0x372611,0x1a0013372612,0x362612,0x11000b362613,0x50001352614,0x35002b352615,0x342615,0x340029342616,0x330028332617,0x37002c332717,0x38002c322718,0x4f0042322719,0x39002d312719,0x51004331271a,0x53004430271b,0x65005530271c,0x5500462f271c,0x6800572f271d,0x6b00592e271e,0x6e005b2d271f,0x71005e2d281f,0x7400602c2820,0x82006c2c2721,0x84006f2c2821,0x8800712b2822,0x8c00742a2823,0x900077292824,0x9e0083292825,0x94007a282825,0x98007d272826,0xa60089272827,0x9d0080262827,0xad008f262928,0xa40087252928,0xb20093252929,0xa9008a242929,0xb7009624292a,0xae008e23292a,0xbc009923292b,0xb3009122292b,0xc1009d22292c,0xb8009521292c,0xc600a021292d,0xbe009920292d,0xcb00a420292e,0xc600a01f2a2e,0xd300ab1f2a2f,0xd000a71f292f,0xcb00a41e2a2f,0xd800ae1e2a30,0xdd00b21d2a31,0xd600ab1c2a31,0xe300b61c2a32,0xdc00af1b2a32,0xe800b91b2a33,0xe200b31a2a33,0xee00bd1a2a34]
  | 58 => #[0xe700b7192a34,0xea00bb192b34,0xf000bf182b35,0xfc00c8182b36,0xf600c3172b36,0x10200cc172b37,0xfc00c7162b37,0x10200cb152b38,0x10800cf142b39,0x10e00d2132b3a,0x11100d6132c3a,0x11700da122c3b,0x11d00de112c3c,0x12700e6102d3d,0xd300b11e322e,0xc200a421322b,0xb9009e233329,0xaf0095253327,0xa4008d273325,0x8b0078293322,0x8600742a3321,0x8200702b3320,0x7b006b2d341e,0x6700592d331d,0x6500582e341c,0x44003a313418,0x410038323417,0x1b0014333415,0x353412,0x363511,0x3b3509,0x3c3507,0x3d3505,0x1c001b403602,0x560055413606,0x5e005d413607,0x7a0078423609,0x81007f42360a,0x89008642360b,0x90008d42360c,0x90008d42370c,0x98009442370d,0xa0009b42370e,0xa700a242370f,0xaf00a9423710,0xbe00b7433711,0xc500be433712,0xcc00c5433713,0xd400cb433714,0xdb00d2433715,0xe300d9433716,0xe400da423717,0xec00e0423718,0xf300e7423719,0xfb00ed42371a,0x10300f442371b,0x10a00fa42371c,0x112010242381d,0x114010341371e,0x115010441381e,0x11d010a41381f,0x1250111413820,0x12c0117413821,0x1280113403821]
  | 59 => #[0x12f0119403822,0x1370120403823,0x13f0126403824,0x13a01213f3824,0x14201283f3825,0x14a012e3f3826,0x14d01303e3827,0x15501363e3828,0x15c013c3e3829,0x15801383d3829,0x160013e3d382a,0x16301403c382b,0x16801443b392c,0x170014b3b392d,0x16f01493b382d,0x17c01533a392f,0x1850158383931,0x18d015e383932,0x189015a373932,0x1910161373933,0x18d015d363933,0x1960163363934,0x1920160353934,0x19a0166353935,0x1960162343935,0x19f0168343936,0x19b0165333936,0x1a3016b333937,0x19f0168323937,0x1a4016a313938,0x1a00167303938,0x1ab016f303a39,0x1a5016a2f3939,0x1b001722f3a3a,0x1ac016f2e3a3a,0x1b101722d3a3b,0x1ad016e2c3a3b,0x1b601752c3a3c,0x1b301712b3a3c,0x1af016e2a3a3c,0x1b40171293a3d,0x1b0016e283a3d,0x1b90174283a3e,0x1b60171273a3e,0x1b2016e263a3e,0x1ae016a253a3e,0x1b4016e243a3f,0x1b0016a233a3f,0x1ac0167223a3f,0x1ab0166213b3f,0x1a90164213a3f,0x1a70163203b3f,0x1a3015f1f3b3f,0x19f015c1e3b3f,0x19b01581d3b3f,0x19101511d3b3e,0x18d014e1c3b3e,0x18301461c3b3d,0x17f01421b3b3d,0x175013a1b3b3c,0x17001361a3b3c,0x166012e1a3b3b,0x15b01261a3b3a,0x151011d1a3b39]
  | 60 => #[0x14601151a3b38,0x13b010c1a3b37,0x12f01031a3b36,0x13101051a3c36,0x12400f91a3b35,0x12600fb1a3c35,0x11a00f21a3c34,0x11e00f51b3b34,0x11400ed1b3c33,0x10800e31b3c32,0xfc00d81b3c31,0x10200de1c3c31,0xf500d31c3c30,0xe900c81c3c2f,0xe200c31d3c2e,0xd500b71d3c2d,0xdc00be1e3c2d,0xce00b21e3c2c,0xc000a51e3c2b,0xc800ad1f3c2b,0xba00a01f3c2a,0xb3009b203c29,0xa4008c203c28,0x9d0087213c27,0x7d006a233c24,0xc600c3483c0d,0xd900d4493c0f,0xe500df4a3c10,0x113010a4d3c15,0x11e01144e3c16,0x12401194e3c17,0x12f01234f3c18,0x13501284f3c19,0x13f0131503c1a,0x1450137503c1b,0x14a013b513c1b,0x1500140513c1c,0x1560145513c1d,0x160014e523c1e,0x1660153523c1f,0x170015b533c20,0x1770160533c21,0x17d0165533c22,0x1810169543c22,0x187016e543c23,0x18d0173543c24,0x197017b553c25,0x19e0180553c26,0x1a40184553c27,0x1ab0189553c28,0x1ae018c563c28,0x1b40191563c29,0x1bb0196563c2a,0x1c1019a563c2b,0x1c8019f563c2c,0x1cb01a2573c2c,0x1d101a6573c2d,0x1d801ab573c2e,0x1df01af573c2f,0x1e601b4573c30,0x1ec01b8573c31,0x1f301bc573c32,0x1fa01c1573c33,0x20101c5573c34]
  | 61 => #[0x20501c7563c35,0x20c01cb563c36,0x21301cf563c37,0x21101cd563b37,0x21a01d3563c38,0x21801d1563b38,0x21601cf553b38,0x21e01d5553c39,0x21d01d3553b39,0x22101d4543b3a,0x22801d8543b3b,0x22601d6533b3b,0x22d01da533b3c,0x22a01d8523b3c,0x23101dc523b3d,0x22f01da513b3d,0x23401dc503b3e,0x23101da4f3b3e,0x22f01d84e3b3e,0x22c01d44a3b3f,0x22a01d2493b3f,0x22701d0483b3f,0x22501ce473b3f,0x22301cb473a3f,0x22201cc463b3f,0x21901c5463a3e,0x21601c3453a3e,0x21401c1443a3e,0x21101bf433a3e,0x20701b8423a3d,0x20401b6413a3d,0x20101b4403a3d,0x1fa01af403a3c,0x1f601ac3f3a3c,0x1eb01a53e3a3b,0x1e801a23d3a3b,0x1e0019d3d3a3a,0x1dd019a3c3a3a,0x1d501953c3a39,0x1d201923b3a39,0x1ca018d3b3a38,0x1c6018a3a3a38,0x1be01843a3a37,0x1bb0181393a37,0x1b10179393936,0x1b3017b393a36,0x1af0178383a36,0x1a50170383935,0x1a2016d373935,0x1990167373934,0x1850157363932,0x17d0150363931,0x1700146353930,0x167014035392f,0x15f013935392e,0x15a013534392e,0x152012e34392d,0x149012734392c,0x140012034392b,0x13b011b33392b,0x132011433392a,0x129010c333929,0x128010a333829,0x1200104333928]
  | 62 => #[0x11700fc333927,0x11600fb333827,0x10c00f3333826,0x10300eb333825,0xf900e2333824,0xef00da333823,0xe500d1333822,0xdb00c8333821,0xd100bf333820,0xc600b533381f,0xbb00ab33381e,0xb000a133381d,0xa4009633381c,0xa1009434381b,0x95008934381a,0x88007d343819,0x78006e343718,0x7a006f343818,0x78006e353817,0x67005e353716,0x56004e353715,0x41003a353714,0x41003a363713,0x24001e363712,0x363711,0x373710,0x37370f,0x38370e,0x38370d,0x38370c,0x39370a,0x3a3709,0x3a3708,0x3b3706,0x3b3606,0x3c3604,0x3d3602,0x3e3600,0x380038413301,0x520051423303,0x81007f443307,0x960093453209,0xa400a146320a,0xb700b347320c,0xc900c448320e,0xd600d049320f,0xe100db4a3210,0xe700e04a3211,0xf300eb4b3212,0xfd00f44c3113,0x10300f94c3114,0x10e01034d3115,0x119010d4e3116,0x11e01114e3117,0x129011b4f3118,0x1330124503119,0x13d012c51311a,0x143013151311b,0x14d013a52311c,0x157014253311d,0x15c014553301e,0x160014a54311e,0x166014e54311f,0x16f0155553020]
  | 63 => #[0x178015d563021,0x1820164573022,0x1870168573023,0x191016f583024,0x19a0176593025,0x1a3017d5a3026,0x1ac01845b3027,0x1b201875b3028,0x1bb018e5c3029,0x1ba018c5c2f29,0x1c301925d2f2a,0x1e301a6602f2e,0x1ec01ab612f2f,0x1f401b0622f30,0x1f301ad622e30,0x20a01b8642e33,0x21201bb652e34,0x24201c3692c3b,0x24801c3692c3c,0x25601c66a2c3e,0x25401c06a2b3e,0x25701c0692b3f,0x25301ba682a3f,0x25101b9672a3f,0x24701b266293e,0x24901b8662a3e,0x24501b165293e,0x24201b064293e,0x23c01b064293d,0x23a01af63293d,0x23201ad62293c,0x23001a762283c,0x22e01a661283c,0x22801a561283b,0x22501a560283b,0x21f01a360283a,0x21d01a25f283a,0x21401a05e2839,0x212019b5e2739,0x212019f5d2839,0x20a01985d2738,0x20801975c2738,0x20201955c2737,0x1ff01945b2737,0x1f601915a2736,0x1f0018f5a2735,0x1ee018d592735,0x1eb018c582735,0x1e5018a582734,0x1e30185582634,0x1da0182572633,0x1d2017e562632,0x1c90179552631,0x1c00175542630,0x1b7017053262f,0x1b5016c53252f,0x1ac016752252e,0x1a6016452252d,0x1a3016251252d,0x19d015f51252c,0x199015c50252c,0x193015950252b,0x18a01534f252a,0x180014d4e2529]
  | 64 => #[0x17f014a4e2429,0x17a01494e2528,0x17701464d2528,0x16f01404d2427,0x16501394c2426,0x15b01324b2425,0x155012e4b2424,0x14b01274a2423,0x14501224a2422,0x141011f492422,0x13a011a492421,0x1340116492420,0x12f0110482320,0x128010c48231f,0x11e010347231e,0x11700fe47231d,0x10c00f546231c,0x10600f046231b,0xff00eb46231a,0xfa00e645231a,0xf400e1452319,0xf300e0452219,0xe700d6442218,0xe000d0442217,0xda00cb442216,0xcd00c0432215,0xc600ba432214,0xbf00b4432213,0xb200a8422212,0xab00a2422211,0xaa00a1422111,0xa3009b422110,0x9c009542210f,0x94008c41210f,0x8c008641210e,0x85007f41210d,0x7e007941210c,0x62005f40210a,0x5a0057402109,0x5a0057402009,0x51004f402008,0x490047402007,0x61005d401e0a,0x690065401e0b,0x71006c401e0c,0x790073401e0d,0x800079401d0e,0x870080401d0f,0x8f0086401d10,0x9f0095411d11,0xa6009b411d12,0xad00a1411d13,0xb400a6411d14,0xc200b3421d15,0xc700b7421c16,0xce00bc421c17,0xd500c1421c18,0xdb00c7431c18,0xe100cc431c19,0xe800d0431c1a,0xf400da441c1b,0xfa00df441c1c,0x10000e3441c1d,0x10400e5451b1d]
  | 65 => #[0x10a00e9451b1e,0x11000ed451b1f,0x11500f2461b1f,0x11b00f5461b20,0x12100f9461b21,0x12c0100471b22,0x1320104471b23,0x1360107481b23,0x13c010b481b24,0x13a0107481a24,0x144010d491a25,0x14a0110491a26,0x15401154a1a27,0x15a01184a1a28,0x15d011a4b1a28,0x163011d4b1a29,0x16c01214c1a2a,0x170011d4c192b,0x174011f4d192b,0x17901214d192c,0x17d01234e192c,0x18201244e192d,0x18b01274f192e,0x194012950192f,0x19a012a501930,0x19d012b511930,0x19a0123511830,0x1a30125521831,0x1a80125521832,0x1ab0126531832,0x1b00126531833,0x1b30126541833,0x1b90126541834,0x1bc0127551834,0x1c10127551835,0x1c1011e561735,0x1c6011e561736,0x1c9011e571736,0x1d1011e581737,0x1d8011e591738,0x1d50118591638,0x1e0011e5a1739,0x1dd011d5a1639,0x1df01235b1639,0x1e401235b163a,0x1e701285c163a,0x1ec01285c163b,0x1ee012d5d163b,0x1ea012d5d153b,0x1ed01325e153b,0x1f201325e153c,0x1f401385f153c,0x1fb013d60153d,0x1fd014161153d,0x1f9014161143d,0x200014662143e,0x202014b63143e,0x209015064143f,0x206015465133f,0x208015966133f,0x203015966123f,0x20a015e67133f,0x206015e67123f,0x208016268123f]
  | 66 => #[0x202016268113f,0x1ff016268113e,0x1fb016268113d,0x1f6016268103d,0x1f2016268103c,0x1e90162680f3b,0x1ef016268103b,0x1e60162680f3a,0x1e4015e670f3a,0x1e0015e670f39,0x1dd015e670f38,0x1d7015e670e38,0x1d20159660e37,0x1ce0159660e36,0x1ba0150640d33,0x15a0118590a25,0x1530112580a24,0x149010c570a22,0x1410106560a21,0x13a0100550a20,0x12c00fa54091e,0x12400f453091d,0x11000e751091a,0x10600e0500819,0xfd00d94f0818,0xf100d14e0816,0xe500ca4d0814,0xdc00c24c0813,0xc700b14a0711,0xa1009447070c,0xa0009447060c,0x84007d450609,0x770070440608,0x3b0406,0x3a0408,0x3a0308,0x39030a,0x38030c,0x37030d,0x37020d,0x37030e,0x36030f,0x360210,0x350211,0x350212,0x340213,0x340214,0x340215,0x330115,0x330116,0x330117,0x330118,0x320119,0x32011a,0x32001a,0x32011b,0x31011c,0x31001c,0x31001d,0x31001e,0x31001f,0x310020,0x300021,0x300022]
  | 67 => #[0x300023,0x300024,0x300025,0x300026,0x300027,0x300028,0x300029,0x30002a,0x30002b,0x30002c,0x30002d,0x31002d,0x31002e,0x31002f,0x310030,0x310031,0x320031,0x320032,0x320033,0x330034,0x330035,0x340035,0x340036,0x350037,0x350038,0x360038,0x370039,0xa9000e3f013e,0xab000e40013e,0xab000e40013f,0xac003841013f,0xad004f42013f,0xe9006143023f,0xeb007044023f,0xec007d45023f,0xee008946023f,0x114008946033f,0xef009447023f,0x116009447033f,0x118009e48033f,0x11900a849033f,0x11800a849033e,0x13600b14a043e,0x13800b94b043e,0x13800c24c043d,0x13a00ca4d043d,0x13900ca4d043c,0x14d00ca4d053c,0x15000d14e053c,0x15000d94f053b,0x16000d94f063b,0x16000e050063a,0x16000e7510639,0x15e00e7510638,0x16100ed520638,0x15e00ed520637,0x16a00ed520737,0x16700ed520736,0x16700f4530735,0x16400f4530734,0x16e00f4530834,0x16a00f4530833,0x16200f4530733,0x16a00fa540832]
  | 68 => #[0x16700fa540831,0x16400fa540830,0x16100fa54082f,0x16700fa54092f,0x16400fa54092e,0x16000fa54092d,0x15d00fa54092c,0x15900fa54092b,0x15e00fa540a2b,0x15b00fa540a2a,0x15600fa54092a,0x15300f4530a29,0x15700fa540a29,0x15000f4530a28,0x14c00f4530a27,0x14800f4530a26,0x14400f4530a25,0x14800f4530b25,0x14000ed520b24,0x13c00ed520b23,0x13800ed520b22,0x13000e7510b21,0x12c00e7510b20,0x12800e7510b1f,0x12300e0500c1e,0x11f00e0500c1d,0x11a00e0500c1c,0x11200d94f0c1b,0x10e00d94f0c1a,0x10500d14e0c19,0x10700d14e0d19,0x10300d14e0d18,0xf800ca4d0c17,0xf900ca4d0d17,0xf500ca4d0d16,0xf100ca4d0d15,0xe800c24c0d14,0xde00b94b0d13,0xda00b94b0d12,0xcd00b44a0e10,0xbe00ac490e0e,0xb300a4480e0d,0xaf00a2480e0c,0xa40099470e0b,0x94008d460f09,0x83007f450f07,0x98005e191834,0xa30068181935,0xb20073181936,0xbf007d181937,0xb70076171937,0xc4007f171938,0xd00088171939,0xd6008e171a39,0xe20097171a3a,0xed009f171a3b,0xf800a6171a3c,0xfe00ac171b3c,0x10800b3171b3d,0x10e00b8181b3d,0x11900bf181b3e,0x11d00c5181c3e,0x12300c9191c3e,0x12d00cf191c3f]
  | 69 => #[0x13200d31a1c3f,0x13700d71b1c3f,0x13b00dd1b1d3f,0x14000e11c1d3f,0x14500e51d1d3f,0x14a00e91e1d3f,0x14e00ee1e1e3f,0x15300f21f1e3f,0x15700f6201e3f,0x15300f4211e3e,0x15700f8221e3e,0x15b00fd221f3e,0x1600100231f3e,0x15700fb231f3d,0x15c00ff241f3d,0x1600103251f3d,0x15700fe251f3c,0x15c0101261f3c,0x1600105271f3c,0x164010a27203c,0x15b010527203b,0x160010828203b,0x164010c29203b,0x15c010729203a,0x160010b2a203a,0x15c01092b2039,0x16401122c2139,0x15c010d2c2138,0x16001102d2138,0x158010b2d2137,0x15c010f2e2137,0x159010e2f2136,0x15d0112302136,0x155010d302135,0x1540110312234,0x1590113322234,0x151010f322233,0x1550112332233,0x14e010d332232,0x1460108332231,0x14a010c342231,0x147010b352230,0x141010a35232f,0x146010e36232f,0x13e010936232e,0x143010d37232e,0x13b010837232d,0x139010738232c,0x131010138232b,0x136010639232b,0x12e010139232a,0x130010339242a,0x12d01023a2429,0x12600fd3a2428,0x12b01023b2428,0x12300fc3b2427,0x11c00f73b2426,0x12100fc3c2426,0x11900f63c2425,0x11200f03c2424,0x11700f63d2424,0x11000f03d2423,0x11100f23d2523,0x10a00ec3d2522]
  | 70 => #[0x10700ea3e2421,0x10800ec3e2521,0x10000e63e2520,0xf900e03e251f,0xff00e63f251f,0xf800e03f251e,0xf000da3f251d,0xe900d43f251c,0xef00da40251c,0xe800d440251b,0xe000ce40251a,0xe200d040261a,0xda00ca402619,0xd300c4402618,0xcb00bd402617,0xd200c3412617,0xca00bd412616,0xc300b7412615,0xbc00b1412614,0xb400aa412613,0xad00a4412612,0xae00a5412712,0xa6009e412711,0x9f0098412710,0x97009141270f,0x90008a41270e,0x88008341270d,0x81007c41270c,0x79007541270b,0x71006e41270a,0x6a0068412809,0x630060412808,0x620060412708,0x5b0059412807,0x540052412806,0x4c004b412805,0x3e2902,0x3d2904,0x3c2907,0x3b2a09,0x3b290a,0x3b2a0a,0x3a2a0b,0x3a2a0c,0x392a0d,0x392a0e,0x382a0f,0x372a10,0x372a11,0x280021372a12,0x362b12,0x270020362b13,0x25001d352b14,0x410038352b15,0x24001c342b15,0x410037342b16,0x420038332b17,0x440038322b18,0x59004c322b19,0x46003a312b19,0x5b004d312b1a,0x5d004f302b1b,0x6f005f302b1c,0x6300542f2c1c]
  | 71 => #[0x7400642f2c1d,0x7700662e2c1e,0x7b00682d2c1f,0x7e006b2c2c20,0x8d00792c2c21,0x91007c2b2c22,0x95007f2a2c23,0x9a0082292c24,0xa8008e292c25,0x9e0085282c25,0xa10088282d25,0xa5008b272d26,0xb30097272d27,0xaa008f262d27,0xb7009b262d28,0xaf0092252d28,0xbc009e252d29,0xb40096242d29,0xc100a2242d2a,0xb9009a232d2a,0xc600a5232d2b,0xbe009e222d2b,0xcb00a9222d2c,0xc300a1212d2c,0xd000ad212d2d,0xc900a5202d2d,0xd800b3202e2e,0xd100ac1f2e2e,0xdd00b71f2e2f,0xd600b01e2e2f,0xe300bb1e2e30,0xe800bf1d2e31,0xe200b81c2e31,0xee00c31c2e32,0xe700bd1b2e32,0xf400c71b2e33,0xed00c11a2e33,0xf900cb1a2e34,0xf300c5192e34,0xf600c8192f34,0xfc00cc182f35,0x10800d6182f36,0x10200d0172f36,0x10e00da172f37,0x10800d5162f37,0x10e00d9152f38,0x11400dd142f39,0x11a00e1132f3a,0xf900d0193533,0xf300cb1a3532,0xec00c61b3531,0xe600c21c3530,0xe000bd1d352f,0xd300b21d352e,0xda00b91e352e,0xcd00ad1e352d,0xd500b41f352d,0xcf00b020352c,0xc900ab21352b,0xbb009f21352a,0xbd00a221362a,0xb8009d223629,0xc000a5233629,0xb20099233628]
  | 72 => #[0xac0094243627,0xb5009c253627,0xa70090253626,0xa1008b263625,0xaa0094273625,0x9c0087273624,0x960083283623,0x91007f293622,0x810070293621,0x8c007b2a3621,0x8800772b3620,0x7700672b361f,0x7200632c361e,0x7f006f2d361e,0x6d005f2d361d,0x5c004f2d371c,0x6b005e2e371c,0x57004b2e371b,0x5200472f371a,0x4e0044303719,0x4b0041313718,0x2e0025313717,0x47003e323717,0x2a0022323716,0x27001f333715,0x24001e343714,0x20001343713,0x353712,0x363710,0x39380c,0x3a380a,0x3b3809,0x3c3807,0x3d3805,0x3e3803,0x1c001c403802,0x570056413906,0x570056413806,0x5f005e413907,0x7a0078423909,0x82007f42390a,0x8a008742390b,0x91008e42390c,0x99009542390d,0xa0009c42390e,0xa800a342390f,0xb000aa423910,0xbf00b8433911,0xc600bf433912,0xcd00c6433913,0xd500cd433914,0xdc00d3433915,0xe400da433916,0xe600db423917,0xed00e2423918,0xf500e9423919,0xfd00f0423a1a,0x10500f7423a1b,0x10400f642391b,0x10c00fd423a1c,0x1140104423a1d,0x1170106413a1e,0x11f010c413a1f,0x1260113413a20]
  | 73 => #[0x12e0119413a21,0x1290115403a21,0x131011c403a22,0x1390122403a23,0x1410128403a24,0x13c01243f3a24,0x144012a3f3a25,0x14c01313f3a26,0x14f01333e3a27,0x15701393e3a28,0x15f013f3e3a29,0x15a013b3d3a29,0x16201423d3a2a,0x16601443c3a2b,0x16a01463b3a2c,0x172014c3b3a2d,0x176014f3a3a2e,0x17e01553a3a2f,0x17a0151393a2f,0x1830159393b30,0x186015a383a31,0x187015c383b31,0x1900162383b32,0x18c015e373b32,0x1940165373b33,0x1900161363b33,0x1990167363b34,0x1950164353b34,0x19d016a353b35,0x1990167343b35,0x1a2016d343b36,0x19e0169333b36,0x1a6016f333b37,0x1a3016c323b37,0x1a8016f313b38,0x1a4016b303b38,0x1ac0172303b39,0x1a9016e2f3b39,0x1b101752f3b3a,0x1ae01712e3b3a,0x1b301742d3b3b,0x1af01712c3b3b,0x1b801772c3b3c,0x1b401742b3b3c,0x1b101712a3b3c,0x1b60174293b3d,0x1b20170283b3d,0x1bb0177283b3e,0x1b80174273b3e,0x1b40170263b3e,0x1b0016d253b3e,0x1b20170253c3e,0x1ad0169213c3f,0x1a90166203c3f,0x1a501621f3c3f,0x1a1015f1e3c3f,0x19d015b1d3c3f,0x19301541d3c3e,0x18f01501c3c3e,0x18501491c3c3d,0x18101451b3c3d,0x177013d1b3c3c,0x17201391a3c3c,0x16801311a3c3b]
  | 74 => #[0x15d01281a3c3a,0x15301201a3c39,0x14801171a3c38,0x13d010e1a3c37,0x12000f71b3c34,0x11d01134e3b16,0x13401274f3b19,0x1450136503b1b,0x14f013f513b1c,0x1550144513b1d,0x15f014d523b1e,0x1660152523b1f,0x170015a533b20,0x176015f533b21,0x17c0164533b22,0x1800168543b22,0x186016d543b23,0x18d0172543b24,0x196017a553b25,0x19d017e553b26,0x1a30183553b27,0x1aa0188553b28,0x1ad018b563b28,0x1b30190563b29,0x1ba0194563b2a,0x1c00199563b2b,0x1c7019d563b2c,0x1ca01a0573b2c,0x1d001a5573b2d,0x1d701a9573b2e,0x1de01ae573b2f,0x1e401b2573b30,0x1eb01b6573b31,0x1f201ba573b32,0x1f901bf573b33,0x1ff01c3573b34,0x1fe01c1573a34,0x20401c5563b35,0x20201c3563a35,0x20901c7563a36,0x21001ca563a37,0x21701ce563a38,0x21401cc553a38,0x21b01d0553a39,0x22001d2543a3a,0x22701d6543a3b,0x22401d4533a3b,0x22b01d7533a3c,0x22901d5523a3c,0x23001d9523a3d,0x22d01d7513a3d,0x23201d9503a3e,0x23001d74f3a3e,0x22e01d44f393e,0x22d01d54e3a3e,0x22b01d24e393e,0x22901ce4a393f,0x22601cc49393f,0x22401ca48393f,0x22101c847393f,0x21f01c646393f,0x21701c246393e,0x21501c045393e,0x21201be44393e]
  | 75 => #[0x21001bb44383e,0x20f01bc43393e,0x20e01b943383e,0x20301b342383d,0x20101b141383d,0x1fe01ae40383d,0x1f601aa40383c,0x1f301a73f383c,0x1e801a03e383b,0x1e5019d3d383b,0x1dd01983d383a,0x1da01953c383a,0x1d201903c3839,0x1cf018d3b3839,0x1c701883b3838,0x1c301853a3838,0x1c201823a3738,0x1bb01803a3837,0x1b6017a393737,0x1ae0174393736,0x1aa0171383736,0x1a2016c383735,0x19f0168373735,0x1960162373734,0x18e015c373733,0x18a0159363733,0x1820153363732,0x17a014c363731,0x16d0142353730,0x165013c35372f,0x15c013535372e,0x158013134372e,0x14f012a34372d,0x14e012834362d,0x145012134362c,0x13c011a34362b,0x137011633362b,0x12e010e33362a,0x1250107333629,0x11c00ff333628,0x11300f8333627,0x10a00f0333626,0x10000e8333625,0xf700df333624,0xed00d7333623,0xe300ce333622,0xd900c5333621,0xce00bc333620,0xcd00bb333520,0xc200b133351f,0xb700a733351e,0xac009d33351d,0xa0009233351c,0x9d009034351b,0x91008534351a,0x840078343519,0x76006b343518,0x74006a353517,0x65005c353516,0x53004b353515,0x3e0036353514,0x3e0037363513,0x3c0035363413,0x1e0019363512]
  | 76 => #[0x363411,0x373410,0x37340f,0x37340e,0x38340e,0x38340d,0x38340c,0x39340a,0x3a3409,0x3a3408,0x3b3406,0x3b3306,0x3c3404,0x3d3302,0x3e3300]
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
  k < 4879 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4864 : ∀ i : Fin 15, validPacked (4864+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4879) : validPacked i := by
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
def localPhase0 : Phase := ⟨439,36,1280,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x16001500150014001400130012001200110010000f000e000d000c000c000b,0x230022002100210020001f001f001e001d001d001c001b001a001900180017,0x2e002e002d002d002c002b002b002a00290028002700260026002500250024,0x3a00390038003700350036003500340034003300330032003100300030002f,0x43004200410041004000400040003f003f003e003e003e003d003c003c003b,0x4c004b004a004a004a00490049004900480047004700470046004500440044,0x5200520051005100510051005100510050004f004f004f004f004e004e004d,0x57005700570056005700570056005600560055005500550055005400530053,0x5a005a00590059005900590059005900590058005800580058005800570057,0x60005f005f005e005e005d005d005d005d005c005c005c005c005b005a005a,0x68006800670066006600650065006400630063006300620062006200610060,0x73007200720071007100700070006f006e006e006d006c006c006b006a0069,0x7d007c007b007a007a00790079007800780077007700760075007500740074,0x87008600850085008400840083008200820081008100800080007f007f007e,0x9400930093009200910090008f008e008d008c008c008b008a008900890088,0xa100a100a0009f009e009d009c009b009a009a009900980098009700960095,0xae00ae00ad00ac00ab00aa00aa00a900a800a700a600a500a400a400a300a2,0xbb00ba00b900b900b800b700b700b600b500b400b400b300b200b100b000af,0xc700c600c500c400c400c300c200c200c100c000c000bf00be00bd00bc00bb,0xd300d200d100d100d000cf00ce00cd00cd00cc00cb00cb00ca00c900c900c8,0xdc00db00db00da00da00d900d900d800d700d700d600d600d500d400d400d3,0xe700e700e600e600e500e400e300e300e200e200e100e000df00de00dd00dd,0xf000f000ef00ef00ef00ee00ed00ec00ec00eb00eb00eb00ea00e900e900e8,0xfa00fa00fa00f900f800f700f700f600f500f400f300f200f200f100f100f1,0x104010401030102010101000100010000ff00fe00fe00fd00fd00fc00fb00fb,0x10b010b010b010a010a01090108010701070106010601060106010501050105,0x110010f010f010f010f010f010f010e010e010e010d010d010c010c010c010c,0x116011601160115011301140113011301130112011201120111011101100110,0x11a011a01190119011901190118011801180118011701170117011701170116,0x124012301220121012101210120011f011e011e011e011d011d011c011b011a,0x12f012f012e012d012c012b012b012a012a0129012801270126012601250125,0x13c013b013a0139013801370137013601350134013401330132013201310130,0x14a0149014801470146014501440143014201410140013f013e013d013d013c,0x158015701560155015401530153015201510150014f014e014e014d014c014b,0x1660166016501640163016201610160015f015e015d015c015b015a015a0159,0x1730172017101700170016f016f016f016e016d016c016b016a016901680167,0x180017f017f017e017e017d017c017b017a0179017801770176017501750174,0x18e018d018c018b018a01890188018701870186018501850184018301820181,0x198019801970197019601950195019401940193019201910190018f018f018e,0x1a301a201a201a101a101a0019f019e019e019d019d019c019c019b019a0199,0x1ac01ab01aa01aa01aa01a901a901a801a801a701a601a501a501a401a401a4,0x1b401b401b301b301b301b201b101b101b001b001b001af01af01ae01ae01ad,0x1bd01bd01bd01bd01bc01bc01bc01bb01ba01ba01b901b801b701b601b501b4,0x1c501c401c401c401c401c301c301c201c201c101c001c001c001bf01bf01be,0x1cb01ca01ca01ca01c901c901c901c801c801c701c701c701c601c601c601c5,0x1d101d101d101d001d001d001cf01cf01ce01cd01cd01cd01cc01cc01cb01cb,0x1d901d801d801d801d701d601d601d501d501d501d401d301d301d201d201d2,0x1e401e301e201e101e001df01df01de01dd01dd01dc01dc01db01da01da01da,0x1ee01ed01ed01ec01eb01ea01ea01e901e901e801e701e701e601e501e501e4,0x1f701f701f601f601f501f501f401f401f301f301f201f201f101f101f001ef,0x20102010200020001ff01fe01fe01fd01fd01fc01fb01fa01f901f901f901f8,0x20e020e020d020c020b020a0209020802070207020602050204020302030202,0x21b021a0219021802170217021602150215021402130212021102100210020f,0x2280227022702260225022402230222022202210220021f021e021d021d021c,0x2370236023502340233023202310230022f022e022d022c022b0171022a0229,0x24402430243024202410240023f023e023e023d023c023b023a023902390238,0x25202510250024f024e024d024d024c024b024a024a02490248024702460245,0x2610260025f025e025d025d025c025b025a0259025802570256025502540253,0x26d026c026b026b026a02690269026802680267026602650264026302620261,0x277027602760276027502750274027302730272027202710270026f026f026e,0x27e027e027d027d027c027c027c027b027a027a027a02790279027802770277,0x282028202820282028202810280028002800280027f027f027f027f027f027e,0x287028702860285028502850285028502830283028402830283028202820282,0x28d028d028d028c028b028b028a028902890289028902880288028802880287,0x2960295029402940294029302920292029102910290028f028f028e028e028e,0x2a202a102a0029f029e029d029d029d029c029b029b029a0299029802970297,0x2ac02ac02ab02aa02a902a802a702a602a602a502a402a402a302a302a302a2,0x2b702b602b602b502b502b402b402b302b202b102b002af02af02ae02ad02ad,0x2c502c402c302c202c102c102c002bf02be02bd02bc02bc02bb02ba02b902b8,0x2d102d002d002cf02ce02cd02cc02cb02ca02ca02ca02c902c802c702c702c6,0x2dd02dc02dc02db02da02da02d902d802d802d702d602d502d402d302d302d2,0xb102e902e802e702e602e602e502e402e302e302e202e202e102e002df02de,0x2f102f002ef02ee02ed02ec02ec02eb00b700b600b500b500b400b400b402ea,0x2ff02fe02fd02fc02fb02fa02f902f802f702f602f502f502f402f302f302f2,0x30d030c030b030a030903090308030703060305030403030302030203010300,0x31b031a031903190318031703160315031503140313031203110310030f030e,0x32a0329032803270326032503240323032203210320031f031e031d031c031c,0x33603350334033303320331033103300330032f032f032f032e032d032c032b,0x340033f033e033d033d033d033c033c033c033b033b033a0339033903380337,0x348034803470346034603450345034403440344034303420342034103410340,0x34d034d034c034c034c034c034c034c034b034b034a034a034a034a034a0349,0x34e034e034d034d034d034d034d034d034d034d034d034d034d034d034d034d,0x353035203510351035103500350034f034f034f034f034f034f034f034f034e,0x359035803580358035703570357035703560355035503550354035403530353,0x361036103610360035f035e035e035d035c035c035c035b035b035b035a0359,0x36c036c036b036a036903680368036703670366036603650364036303620362,0x37703760376037503750374037403730373037203710370036f036e036e036d,0x38403830383038203810380037f037e037e037d037d037c037b037a03790378,0x39203910390038f038e038d038c038b038a0389038903880387038603850384,0x39f039e039e039d039c039b039a039903980397039603950395039403940393,0x603a403a40004000300020002000100000000000003a303a203a103a003a0,0x3b103b003b003af03ae03ad03ac03ab03aa03aa03a903a803a703a603a503a5,0x3bb03ba03ba03b903b903b803b703b703b603b503b503b403b303b303b203b2,0x3c703c603c503c403c303c303c203c203c103c003bf03be03be03bd03bc03bc,0x3d003cf03cf03cf03ce03cd03cc03cc03cb03ca03ca03c903c903c803c803c7,0x3d903d903d803d803d803d703d603d503d503d403d403d403d303d103d203d1,0x3e303e203e203e203e103e003e003df03de03dd03dc03dc03dc03db03db03da,0x3ec03eb03eb03eb03ea03ea03e903e803e803e703e603e603e503e503e403e3,0x3f403f303f303f303f203f103f103f003f003f003ef03ef03ee03ed03ed03ec,0x3fa03fa03f903f903f903f703f803f703f703f603f603f603f503f503f403f4,0x4010400040003ff03ff03fe03fe03fe03fe03fd03fd03fc03fc03fb03fb03fa,0x406040604060404040504040404040404030403040204020401040104010401,0x40d040c040c040b040b040a040a040904090408040804080407040704070407,0x4150415041504140413041304130412041204110411041004100410040f040e,0x41f041f041f041e041d041d041c041b041a041a041904180417041704160416,0x42a042904290428042704270426042604250424042404230422042104210420,0x4360435043504340433043204310430042f042e042e042d042c042c042b042a,0x4430442044204410440043f043f043e043d043c043b043a0439043804380437,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0x45e045d045c045c045b045a045a045904580457045604550454045304520452,0x46b046a046a046904680467046604660465046404640463046204610460045f,0x4770476047604750474047304730472047104700470046f046e046d046d046c,0x48104800480047f047f047e047e047d047d047c047b047b047a047904780478,0x489048904880488048804870487048604860485048504840484048304830482,0x4910490048f048e048e048d048d048d048d048c048c048b048b048a048a048a,0x499049804980498049804970497049604960495049504940494049304930492,0x49d049d049d049c049c049c049c049b049b049b049b049b049a049904990499,0x4a304a304a204a204a204a104a104a104a104a004a004a0049f049f049e049d,0x4aa04a904a904a904a904a804a804a704a704a604a504a504a504a404a404a4,0x4b304b204b204b104b004b004b004af04ae04ad04ad04ad04ad04ac04ab04aa,0x4be04bd04bc04bb04ba04ba04b904b904b804b704b704b604b504b504b404b3,0x4c704c704c604c504c404c304c303d903d904c204c204c204c104c004c004bf,0x4d204d104d004cf04ce04cd04cd04cc04cc04cb04cb04cb04ca04c904c804c8,0x4dc04db04db04da04da04d904d904d804d704d704d704d604d504d504d404d3,0x4e704e604e604e504e404e304e204e204e104e004e004df04de04de04dd04dd,0x4f204f104f104f004ef04ee04ee04ed04ec04ec04eb04ea04ea04e904e904e8,0x3a203a203a104fb04fb04fa04f904f804f704f604f504f504f404f3]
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

def localPhase1 : Phase := ⟨475,37,1280,64⟩
def refs1 : Array ℕ := #[0xb04fc00090009000800070007000600050004000400030002000200010000,0x16050200150501001405000012001204ff00100010000e04fe000c000c04fd,0x50a002305090021050805070507001e0506001d0505001b0504001900180503,0x512002e051105110510002b002b050f0029050e0027050d0026050c0025050b,0x3a003a0517003705160036003505150034051400330032051300310031002f,0x44004200410041051b00400040051a003f05190519003e0518003c003c003c,0x4c004b004a004a004a00490049004900480047004700470046004500440044,0x520052005100510051005100510051004f004f004f004f004f004e004e004d,0x57005700570057005700570057005700570054005400540054005400520052,0x51e051e051d051d051d051d051d0059005900590059005900590059051c0057,0x52205220060052105210521005e005e005e0520051f051f051f051f051e051e,0x528052705270526052605260066052505250064006405240524052405230522,0x531053100730530052f052e052d052c052c006f006f052b052b052a05290529,0x53e053d053c053b053b053a0539053805370536053505340534007605330532,0x549054905480548054705460545054405440543054205410540053f053f053e,0x5550554055405530092055205510550054f054e054d054c054c054b054b054a,0x55d055d00a000a0055c055b009c055a05590559009905580558055700970556,0xae00ae00ad00ac00ac0561056100a900a800a700a60560055f00a400a3055e,0xbb00ba00b900b900b800b700b700b600b500b400b400b300b200b100b000af,0x2d802d905630562056200c300c200c200c100c000c000bf00be00bd00bc00bb,0x56d056c056b056b056a056905680567056705660565056500ca0564056402d7,0x57905780577057605760575057405730572057105700570056f056e056e056d,0x5850584058305830582058205810580057f057e057d057d057c057b057a057a,0x58f058f058e058e058d058c058b058a058a0589058905890588058705860586,0x599059905990598059705960596059505940593059205920592059105910590,0x5a005a0059f059f059e059d059d059d059c059c059c00ff00ff059b059a059a,0x10d010d010c010c010c05a305a205a205a2010801080108010705a105a105a1,0x5a505a505a505a501100110011001100110010f05a405a405a405a4010d010d,0x5ab05ab05ab05aa05a805a905a805a805a805a805a805a805a705a605a505a5,0x5af05af05ae05ae05ae05ae05ad05ad05ad05ad05ac05ac05ac05ac05ac05ab,0x1230123012205b105b105b1011f011f011e05b005b0011c011c011c011b05af,0x12f012f012e012d012b012b012b012a05b301290128012601260126012505b2,0x13c05b4013a0139013801370137013601350134013401330132013201310130,0x14a014a014801470146014501450143014201410140013f013e013d013d013c,0x15801570156015501540153015305b801510151014f05b7014e05b6014c05b5,0x1660166016501640164016201610160015f015e015d015c015b015a015a0159,0x1730172017101700170016f016f016f016e016d016c016b016a016905b90167,0x18005bd05bd017e05bc017d017c05bb017a05ba017801770176017501750174,0x5c805c705c6018b05c505c405c3018705c205c1018505c005bf0183018205be,0x5d105d105d005d005cf05ce05ce05cd05cd05cc019105cb05ca05c905c9018e,0x5de05dd05dc05db05db05da05d905d805d805d705d605d505d505d405d305d2,0x5e805e705e605e605e605e505e505e405e405e305e205e105e105df05e005df,0x5f205f205f105f105f005ef05ee05ee05ed05ed05ed05ec05ec05eb05ea05e9,0x5fc05fc05fb05fb05fa05f905f905f905f805f705f705f605f405f505f405f3,0x1c80601060106000600060005ff05ff05ff05fe05fe05fe05fd05fd05fd05fc,0x1cd01cd01cd01cc01cc01cc01cb01cb01cb01ca01ca01c901c901c901c801c8,0x606060606050605060506040604060406030603060206020602060201ce01ce,0x60d060c060c060c060c060b060b060b060a060a060a06090608060806070607,0x61606150614061306120611061106100610060f060e060e060e060d060d060d,0x61f061e061e061d061c061c061c061b061b061a061906190618061706170616,0x62a062a06290629062806280627062606250625062406230622062206210620,0x63406340633063306320631063106300630062f062e062d062c062c062c062b,0x20e063d020c020c063c063b063a063906380638020506370636063506350202,0x644021a021906430217064206410215064002140213063f02110210063e020f,0x2280227022702260225022402230222022202200220021f021e021d021d021c,0x2370236023502340233023202310230022f022e022d022c022b0171022a0229,0x24402430243024202410240023f023e023e023d023c023b023a023902390238,0x25202510250024f024e024d024d024c024b024a024a02490248024702460245,0x2610260025f025e025d025d025c025b025a0259025802570256025502540253,0x26d026c026b026b026a02690269026802680267026602650264026302620261,0x649027602760648064706470646027306450271027102710270026e026e026e,0x64f064f064e064e064d064d064d027a064c064c027a064b064b064a06490649,0x65506540654065406540653065206520652065206500651065006500650064f,0x289028906570657065706570286028602860286065602850285065506550655,0x28f028f028f0659065906590658065806580658028a028a028a028a02890289,0x6610660065f065f065f0295065e065e065d065d065c065b065b065a065a065a,0x66d066c066b066a066906680667066706670666066606650664066306620662,0x67706770676067506740673067206710671067106700670066f066f066e066d,0x6830682068106800680067f067f067e067d067c067b067a067a067906780678,0x690068f068e068d068c068b068a068a06890688068706870686068506840683,0x69a069a02d10699069806970696069506940694069406930692069106910690,0x6a406a306a306a206a106a106a002d802d802d7069f069e069d069c069c069b,0xb102e902e802e702e602e602e502e406aa06aa06a906a906a806a706a606a5,0x6ad02f002ef06ac06ab02ec02ec02eb02eb00b600b500b500b400b400b402ea,0x6b402fe02fe06b302fb06b206b102f802f806b002f502f506af02f302f306ae,0x6be06bd030c06bc06bb06bb06ba030806b906b806b706b606b506b503010301,0x6c906c8031a031a06c706c606c606c506c506c406c306c206c106c006bf06bf,0x6d206d106d0032806cf032606ce032406cd06cd06cc06cc06cb06cb06ca06ca,0x6dd06dc06db033406da06da033206d906d806d706d606d606d506d406d3032d,0x6e6034006e506e406e306e306e206e106e106e006df06df06de06de06de06dd,0x6ea06ea06e90347034706e806e8034503450345034506e706e706e7034206e6,0x34d034d034c034c034c034c034c034c034b034b034b034b034b034b034b034a,0x34e034e034d034d034d034d034d034d034d034d034d034d034d034d034d034d,0x353035203510351035103500350034f034f034f034f034f034f034f034f034e,0x359035803580358035703570357035703560355035503550354035403530353,0x6eb06eb036103600360035e035e035e035c035c035c035b035b035b035a0359,0x6f0036c036c06ef036a0368036806ee036706ed036603650365036406ec06ec,0x6f806f706f706f606f606f506f506f406f406f306f20370037006f106f1036d,0x38406fd038306fc03810381037f06fb037e06fa037d06f9037b037b03790379,0x70403910703038f0702038d07010700038b0389038906ff03870387038506fe,0x39f039e039e039d039c039b039b039903980397039607060395070503940393,0x70803a403a40004000300020002000100000000000003a303a203a1070703a0,0x3b103b003b003af070b070a070903ab03aa03aa03a903a703a703a603a503a5,0x71507140714071307130712071107110710070f070f070e070d070d070c070c,0x720071f071f071e071d071d071c071c071b071a071907180718071707160716,0x729072807280728072707260726072607250724072307220722072107210720,0x7330733073204c404c404c5073107300730072f072e072e072d072c072b072a,0x73c073b073a073a073a07390738073807370737073607360736073507340734,0x3ee074307430742074207420741074107400740073f073f073f073f073e073d,0x3f603f603f603f50747074707460746074603f203f203f10745074507440744,0x74b03fc03fc03fb03fb03fb074a03fa03fa0749074807480748074803f803f8,0x7500750074f074e074e074e074d074d074d074d03ff074c074c074c074b074b,0x755075507540753075307530753075307520752075107510750075007500750,0x75c075b075b075a075a07590759075807580757075707570756075607560756,0x766076607660765076407630763076207620761076107600760075f075e075d,0x76c076c076c041e076b076b041b076a07690769041804180768076807670767,0x7710429042907700427076f04260426076e0424042404220422076d076d0420,0x4360435043504340433043204310430042f042e042e042d042c042c0772042a,0x4430442044204410440043f043f043e043d043c043b043a0439043804380437,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0x45e045d045c045c045b045a045a045904580456045604550454045304520452,0x46b046a046a046804680774046604660773046404640463046204610460045f,0x7790778077804740474077707770472077604700470046e046e07750775046c,0x780077f077f077e077e077d077d077c077c047c047b077b047904790478077a,0x787078707860786078607850785078407840783078307820782078107810481,0x78d078e078d078c078c078b078b078b078b078a078a07890789078807880788,0x79807970796079607960795079507940794079307930792079207910790078f,0x79c079c079b079b079b049e049e079a07990799079907990799079807980798,0x4a704a704a504a504a404a404a404a304a304a304a204a204a204a2079c079c,0x7a207a107a104ab04ab04ab04aa07a007a0079f079e079d079d079d04a704a7,0x7a707a707a707a607a607a607a507a507a407a407a407a307a307a307a207a2,0x7b107b007af07af07ae07ae07ae07ad07ac07ac07ab07aa07aa07aa07a907a8,0x7b807b807b707b607b507b507320733073307b403db03db07b307b307b207b1,0x7c207c107c007c007bf07be07be07bd07bc07bb07bb07bb07ba07ba07b907b9,0x7ce07cd07cc07cb07cb07ca07c907c807c707c707c707c607c507c507c407c3,0x7d904e604e607d807d707d607d507d507d407d307d307d207d107d007cf07cf,0x4f204f104f107e107e004ee04ee07df07de07de07dd04ea07dc07db07db07da,0x3a203a203a104fb04fb04fa07e304f804f707e204f504f504f404f2]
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

def localPhase2 : Phase := ⟨439,73,1344,64⟩
def refs2 : Array ℕ := #[0x7f107f007ef07ee07ed07ec07eb07ea07e907e807e807e707e607e607e507e4,0x7fd07fc07fb07fa07fa07f907f807f707f607f507f507f407f307f207f207f1,0x80b080a08090808080708060806080508040803080208020801080007ff07fe,0x8180817081608150814081308130813081208110810080f080e080d080d080c,0x8240824082308230822082108210820081f081e081d081c081b081b081a0819,0x82d082c082c082c082b082b082b082a082a0829082808280827082608250825,0x836083508350835083408330833083308320831083108310830082f082e082e,0x83b083b083a083a083a083a0839083908380838083808380838083708360836,0x83d083d083d083d083d083d083d083d083d083c083c083c083c083c083b083b,0x842084108400840084008400840083f083f083f083f083f083f083f083e083e,0x84a084908480847084608460846084608450844084408440843084308430842,0x853085308520851084f0850084f084e084d084d084d084c084c084b084b084a,0x85e085e085e085d085d085c085b085a08590859085808570856085508550854,0x86b086a086a08690868086708660865086408630862086108610860085f085f,0x8790879087808770876087508740873087208710870086f086e086d086c086b,0x88708860885088408830882088208810880087f087e087d087d087c087b087a,0x8920892089108910890088f088e088d088c088c088b088a088a088908890888,0x89f089f089e089d089d089c089c089b089a0899089808970896089508940893,0x8ab08aa08a908a908a808a708a708a608a508a408a408a408a308a208a108a0,0x8b508b408b408b308b308b208b108b108b008af08af08ae08ad08ac08ac08ab,0x8c108c008bf08bf08be08bd08bd08bc08bc08bb08ba08ba08b908b808b708b6,0x8cd08cc08cb08ca08c908c808c808c708c608c608c508c508c408c308c208c1,0x8d708d708d608d608d508d508d408d408d308d308d208d108d008cf08ce08ce,0x8e108e108e008e008df08de08de08dd08dd08dc08db08db08da08d908d908d8,0x8ee08ee08ed08ec08eb08ea08e908e808e708e608e508e508e508e408e308e2,0x8f508f508f408f408f308f208f208f208f108f108f008f008f008ef08ef08ef,0x8fc08fc08fb08fb08fb08fa08fa08fa08f908f908f908f908f808f708f608f5,0x90109010901090109000900090008ff08ff08fe08fd08fd08fd08fd08fc08fc,0x905090509040904090309030903090309030903090309030902090209010901,0x90c090c090b090b090b090b090a090909080907090609060906090609060905,0x9150915091409130913091209110911091009100910090f090e090e090d090c,0x92109200920091f091e091d091d091c091b091a091909180917091709160916,0x92f092e092d092c092b092a0929092809270926092609250924092409230922,0x93a09390938093709370936093609350934093309320932093109300930092f,0x9480948094709460945094409430942094109410940093f093e093d093c093b,0x9560955095409530953095209510950094f094e094d094c094b094a094a0949,0x96409630962096109610960095f095f095e095d095c095b095a095909580957,0x9710970096f096e096e096d096c096c096b096a096909680967096609660965,0x97e097d097c097c097b097a0979097809780977097609750974097309730972,0x98a098a0989098909880987098709860986098509840983098209810980097f,0x993099209920991099109900990098f098f098e098e098d098d098c098c098b,0x99b099b099a099a099909980998099709970996099609950995099409940994,0x9a309a309a209a209a209a109a109a0099f099f099f099e099d099c099c099c,0x1bd01bd01bd01bd01bc01bc01bc01bb01ba01ba01b901b901b601b609a409a3,0x9a809a701c409a609a501c301c301c201c201c101c001c001c001bf01bf01be,0x9ae09ad09ad09ad09ac09ac09ac09ab09ab09ab09aa09aa09a909a909a909a8,0x9b509b509b509b409b409b409b309b309b209b109b109b109b009b009af09ae,0x9be09bd09bc09bb09bb09ba09ba09b909b909b909b809b709b709b609b609b6,0x9c709c609c509c509c409c409c309c209c209c209c109c109c009bf09bf09bf,0x9d009d009cf09ce09cd09cd09cd09cc09cc09ca09cb09ca09c909c809c809c7,0x9da09da09d909d909d809d809d709d609d509d409d309d309d209d209d109d1,0x9e509e509e409e409e309e209e209e109e109e009e009df09de09dd09dc09db,0x9f309f309f209f109f009ef09ee09ed09ec09eb09ea09e909e809e709e709e6,0xa0009ff09fe09fd09fc09fc09fb09fa09fa09f909f909f809f709f609f509f4,0xa0e0a0d0a0d0a0c0a0b0a0a0a090a080a070a060a050a040a030a020a020a01,0xa1e0a1d0a1c0a1b0a1a0a190a180a170a160a150a140a130a120a110a100a0f,0xa2b0a2a0a2a0a290a280a270a260a250a250a240a230a220a210a200a200a1f,0xa390a380a370a360a350a340a340a330a320a310a310a300a2f0a2e0a2d0a2c,0xa480a470a460a450a440a440a430a420a410a400a3f0a3e0a3d0a3c0a3b0a3a,0xa530a520a510a510a500a4f0a4f0a4e0a4e0a4d0a4c0a4b0a4a0a490a490a48,0xa5d0a5c0a5c0a5c0a5b0a5b0a5a0a5a0a590a580a580a570a560a550a550a54,0xa630a630a630a630a620a620a620a610a610a610a600a5f0a5f0a5e0a5e0a5e,0xa690a690a680a680a680a670a670a670a670a670a650a660a650a650a640a63,0xa6e0a6d0a6d0a6d0a6d0a6d0a6c0a6c0a6c0a6c0a6b0a6b0a6b0a6a0a6a0a6a,0xa740a740a730a720a720a720a710a710a710a700a6f0a6f0a6f0a6e0a6e0a6e,0xa7e0a7d0a7c0a7c0a7b0a7b0a7a0a790a790a790a780a770a760a760a750a74,0xa870a870a870a860a860a850a840a840a830a820a810a810a800a7f0a7f0a7e,0xa910a910a900a8f0a8e0a8e0a8e0a8d0a8d0a8c0a8b0a8b0a8a0a8a0a890a88,0xa9c0a9b0a9a0a990a990a980a980a970a960a950a950a940a940a930a920a92,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10aa10aa00aa00a9f0a9e0a9e0a9d,0xab50ab50ab40ab30ab20ab10ab00aaf0aae0aae0aae0aad0aac0aab0aab0aaa,0xac10ac00ac00abf0abe0abe0abd0abc0abc0abb0aba0ab90ab80ab70ab70ab6,0xacd0acc0acc0acb0aca0aca0ac90ac80ac70ac70ac60ac50ac40ac30ac30ac2,0xad80ad70ad70ad60ad50ad40ad40ad30ad30ad20ad10ad10ad00ad00acf0ace,0xae50ae40ae30ae20ae10ae00ae00adf0adf0ade0add0add0adc0adb0ada0ad9,0xaf20af10af00aef0aee0aee0aed0aec0aeb0aea0aea0ae90ae80ae80ae70ae6,0xafe0afd0afc0afb0afa0af90af90af80af80af70af70af60af50af40af30af3,0xb070b070b060b060b050b050b040b040b030b030b020b020b010b010b000aff,0xb100b0f0b0e0b0e0b0d0b0d0b0d0b0c0b0c0b0b0b0b0b0a0b090b080b080b08,0xb1b0b1b0b1a0b190b190b180b170b170b160b150b150b140b130b120b120b11,0xb200b1f035203520352035303530354035403540b1e035603560b1d0b1d0b1c,0xb230b230b230b230b230b230b230b230b210b210b210b210b210b210b220b21,0xb240b240b240b240b240b240b240b240b240b240b240b240b240b240b230b23,0xb290b280b280b280b280b270b270b260b260b260b250b260b260b250b250b24,0xb300b2f0b2f0b2f0b2d0b2d0b2e0b2d0b2c0b2b0b2b0b2b0b2a0b2a0b290b29,0xb390b390b380b370b360b350b350b340b330b330b330b320b320b320b310b30,0xb430b420b420b410b410b400b400b3f0b3f0b3e0b3d0b3c0b3c0b3b0b3a0b3a,0xb530b520b510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b460b450b44,0xb600b5f0b5e0b5d0b5c0b5c0b5b0b5a0b590b580b570b560b550b550b540b54,0xb6d0b6c0b6c0b6b0b6a0b6a0b690b680b670b660b650b640b630b630b620b61,0xb790b780b780b770b760b750b740b730b720b720b710b700b700b6f0b6f0b6e,0xb840b830b830b820b810b800b800b7f0b7e0b7e0b7e0b7d0b7c0b7b0b7a0b7a,0xb900b8f0b8f0b8e0b8d0b8c0b8c0b8b0b8a0b8a0b890b880b880b870b860b85,0xb9a0b990b990b980b980b970b960b960b950b940b940b930b920b920b910b91,0xba50ba40ba40ba30ba20ba20ba10ba10ba00b9f0b9f0b9e0b9e0b9d0b9c0b9b,0xbae0bad0bad0bad0bac0bab0bab0bab0baa0ba90ba90ba80ba80ba70ba70ba6,0xbb70bb70bb60bb60bb50bb40bb30bb20bb20bb10bb10bb10bb00baf0baf0baf,0xbbf0bbe0bbe0bbd0bbd0bbc0bbc0bbc0bbb0bbb0bba0bb90bb90bb80bb80bb8,0xbc90bc80bc80bc70bc70bc60bc50bc50bc40bc40bc30bc20bc20bc10bc00bc0,0xbd00bd10bd10bd00bcf0bce0bcd0bcd0bcc0bcc0bcc0bcc0bcb0bcb0bca0bca,0xbd70bd60bd60bd60bd50bd50bd50bd50bd40bd40bd40bd30bd30bd203f70bd2,0xbdc0bdc0bdb0bda0bda0bda0bda0bd90bd90bd90bd90bd80bd80bd80bd70bd7,0xbe00be00be00bdf0bdf0bde0bde0bde0bdd0bdd0bdd0bdd0bdc0bdc0bdc0bdc,0x75c075c075c075a075a075a075a0be30be30be20be20be20be10be10be10be1,0x76607660be60be5076307630763076207620be40be4075f075f075f075d075d,0x76c076c0bed0bec076b0beb076a076a07690bea0be90be907680be80be70be7,0x7710429042907700427076f04260bf1076e0bf00bf004220bef076d076d0bee,0x4360435043504340433043204310430042f042e042e042d042c042c0772042a,0x4430442044204410440043f043f043e043d043c043b043a0439043804380437,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0x45e045d045c0bf4045b045a045a0bf3045804560456045504540bf204520452,0xbf80bf7046a04680468077404660bf6077304640bf50463046104610460045f,0xc020c010c010c000bff0bfe0bfe0bfd0bfc0bfb0bfa046e046e0bf90bf9046c,0xc0d0c0c0c0c0c0b0c0a0c090c090c080c080c070c060c060c050c040c030c03,0xc150c150c140c140c140c130c130c120c120c110c110c100c100c0f0c0e0c0d,0xc1f0c1f0c1e0c1d0c1c0c1b0c1b0c1a0c1a0c190c180c170c170c160c160c16,0xc260c250c250c240c240c230c230c230c220c210c210c210c210c200c200c20,0xc2c0c2b0c2a0c2a0c2a0c290c290c280c280c270c270c270c270c260c260c26,0xc320c310c310c310c300c300c300c300c2f0c2f0c2f0c2e0c2e0c2e0c2d0c2c,0xc380c390c380c380c370c370c360c350c350c340c340c340c330c330c330c32,0xc400c400c400c3f0c3f0c3e0c3e0c3e0c3d0c3d0c3d0c3d0c3c0c3c0c3b0c3a,0xc4b0c4a0c490c480c460c470c460c460c450c450c440c430c430c420c420c41,0xc550c550c540c530c520c520c510c500c500c4f0c4e0c4e0c4d0c4c0c4c0c4b,0xc600c5f0c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5a0c590c590c580c570c560c56,0xc6b0c6a0c690c680c670c660c660c650c640c640c640c630c620c620c610c61,0xc770c760c750c740c730c730c720c720c710c700c700c6f0c6e0c6e0c6d0c6c,0xc850c840c830c820c810c800c800c7f0c7e0c7e0c7d0c7c0c7b0c7a0c790c78,0x7e407e40c8f0c8f0c8e0c8d0c8d0c8c0c8b0c8a0c890c880c870c870c860c85]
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

def localPhase3 : Phase := ⟨512,74,1280,64⟩
def refs3 : Array ℕ := #[0xb04fc000900090c9200070007000600050c91000400030c90000200010000,0x16050200150501050105000c93001204ff00100010000e04fe000c000c04fd,0x50a0023050900210508050705070c960506001d05050c9505040c9400180503,0x512002e051105110510002b002b050f0029050e0027050d0026050c050c050b,0x3a00390038003700350036003500340034003300330032003100310031002f,0x430c9a0c990c9900400c980c98003f0c97003e003e003e003d003c003c003b,0xca10ca00c9f0c9e0c9e0c9d0c9d0c9d0c9c0c9c0c9c0c9c00450c9b00430043,0xca60ca60ca50ca50ca50ca50ca50ca50ca40ca30ca30ca30ca30ca20ca20ca1,0xca90ca90ca90ca90ca90ca90ca80ca80ca80ca70ca70ca70ca70ca70ca60ca6,0xcad0cad0cac0cac0cac0cac0cac0cab0cab0cab0cab0cab0cab0caa0ca90ca9,0xcb20cb20cb20cb10cb10cb10cb10cb00cb00caf0cae0cae0cae0cae0cad0cad,0xcbc0cbc0cbb0cba0cba0cb90cb90cb80cb80cb80cb70cb60cb60cb50cb40cb3,0xcc60cc60cc60cc50cc50cc40cc40cc30cc20cc20cc10cc00cc00cbf0cbe0cbd,0xcd10cd00ccf0cce0ccd0ccc0ccb0cca0cca0cc90cc90cc80cc80cc80cc70cc7,0xcdb0cda0cd90cd90cd80cd80cd70cd60cd60cd50cd50cd40cd30cd20cd20cd1,0xce80ce70ce70ce60ce50ce40ce30ce20ce10ce00ce00cdf0cdf0cde0cdd0cdc,0xcf40cf40cf30cf20cf10cf00cef0cee0ced0ced0cec0ceb0ceb0cea0cea0ce9,0xae00ae00ad00ac00ac056105610cfb0cfa0cf90cf80cf7055f055f0cf60cf5,0xbb00ba00b900b900b800b700b700b600b500b400b400b300b300b100b000af,0xd0002d90563056205620cff0cfe0cfe0cfd0cfc0cfc02e000be00bd00bc00bb,0xd0c0d0b0d0a0d0a0d090d080d070d060d060d050d040d040d030d020d020d01,0xd180d170d170d160d150d140d140d130d120d120d110d100d0f0d0e0d0d0d0c,0xd240d240d230d220d210d200d1f0d1f0d1e0d1e0d1d0d1c0d1b0d1a0d190d19,0xd2f0d2e0d2d0d2d0d2c0d2b0d2a0d290d290d280d280d270d260d250d250d25,0xd380d370d370d370d360d360d360d350d350d340d330d330d320d310d300d30,0x5a105a10d3f0d3f0d3e0d3e059e059e0d3d0d3c0d3c0d3c059c0d3b0d3a0d39,0x5a4010d010d010d010d0d420d410d410d4105a205a205a205a20d400d400d40,0xd4405a505a505a505a505a505a505a5011001100d430d430d4305a405a405a4,0x5ab05ab05ab05aa05a805a905a805a805a805a805a805a805a705a70d440d44,0x11a011a011905ae05ae05ae05ad05ad05ad05ad05ac05ac05ac05ac05ac05ab,0x12401240d450121012101210120011f011e011e011e011d011c011c011b011a,0xd4a012f012f0d49012c012c012c012a012a0d480d470127012701270d460125,0xd550d540d530d5201390d510d510d500d4f013501350d4e0d4d0d4d0d4c0d4b,0xd600d600d5f0d5e01470d5d0d5d0d5c0d5b0d5a0d5901400d580d570d570d56,0xd6a01580d6901560d680d670d6705b80d6601510d650d6405b70d630d620d61,0xd73016601650d7201640d7101610d70015f0d6f0d6e0d6d015b0d6c0d6c0d6b,0x1720172017101700170016f016f016f016e016d016c016b016a016905b90167,0xd7405bd05bd05bc05bc017d017c05bb017a05ba017801770176017501750174,0x5c80d7a0d790d7805c505c40d7705c205c205c105c005c005bf0d760d7505be,0xd820d820d810d810d800d7f0d7f0d7e0d7e0d7d05cb05cb0d7c0d7b0d7b05c8,0xd8d0d8c0d8c0d8b0d8b0d8a0d890d880d880d870d870d860d860d850d840d83,0xd980d970d960d960d950d940d940d930d930d920d910d900d8f0d8e0d8e0d8e,0xda20da10da00da00da00d9f0d9e0d9e0d9d0d9c0d9c0d9b0d9b0d9a0d9a0d99,0xdac0dab0dab0dab0daa0daa0daa0da90da80da80da70da60da50da40da30da2,0x1ca0db20db10db10db10db00db00db006010daf0daf0dae0dae0dad0dad0dac,0x603060306020602060201ce01ce01ce01cd01cd01cc01cc01cc01cb01cb01cb,0xdb70db70db70db70db60db6060606060db50db40db40db40db30db30db30603,0xdbd0dbc0dbc0dbc0dbc0dbb0dbb0dbb0dbb0dba0dba0db90db90db80db80db8,0xdc50dc30dc40dc30dc20dc10dc10dc00dc00dbf0dbe0dbe0dbe0dbd0dbd0dbd,0xdcd0dcc0dcc0dcb0dca0dca0dca0dc90dc90dc80dc70dc70dc60dc60dc60dc5,0xdd70dd70dd60dd60dd50dd40dd30dd30dd20dd20dd10dd10dd00dd00dcf0dce,0x63406340ddd0ddd0632063106310ddc0ddc0ddb0dda062d0dd90dd90dd90dd8,0x63d063d020c0de0063c063b063a0639063806380637063706360ddf0ddf0dde,0x644021a021906430217064206410215064002140213063f0211063e063e020f,0x2280227022702260225022402230222022202200220021f021e021d0de1021c,0x2370236023502340233023202310230022f022e022d022c022b0171022a0229,0x24402430243024202410240023f023e023e023d023c023b023a023902390238,0x25202510250024f024e024d024d024c024b024a024a02490248024702460245,0x2610260025f025e025d025d025c025b025a0259025802570256025502540253,0x26d026c026b026b026a02690269026802680267026602650264026302620261,0xde2064806480648064706470646027306450271027102710270026f026e026e,0xde50de50de40de40de30de30de3064c064c064c064c064b064b064a06490649,0xde806550655065506550de70de60de60de60652065106510651065106510de5,0x28a028a0deb0deb0dea0dea0dea0dea065706570de9065702860de80de80de8,0x65b065b065b0def0def0dee0ded0ded0ded0dec0dec0dec0dec065806580658,0xdf70df60df60df50df506600df40df40df30df30df20df10df10df00df00df0,0xe030e020e010e000dff0dfe0dfd0dfd0dfd0dfc0dfc0dfb0dfa0df90df80df8,0xe0e0e0e0e0d0e0c0e0b0e0a0e090e080e070e070e060e060e050e040e040e03,0xe190e180e180e170e160e150e150e140e140e130e120e110e110e100e0f0e0f,0xe260e250e240e230e220e220e210e200e1f0e1f0e1e0e1d0e1c0e1b0e1a0e19,0xe32069a069a0e310e300e2f0e2e0e2d0e2c0e2b0e2b0e2a0e290e280e270e26,0x6a406a306a306a206a106a106a00d000d000d010e370e360e350e340e340e33,0xb102e902e802e702e602e60e390e3806aa06aa06a906a906a806a706a606a5,0x6ad0e3d0e3c06ac06ab0e3b0e3b02eb02eb0e3a00b500b500b400b400b402ea,0xe4a0e490e480e470e460e450e440e430e430e420e410e410e400e3f0e3f0e3e,0xe580e570e560e550e540e540e530e520e510e500e4f0e4e0e4d0e4c0e4b0e4b,0xe640e630e630e620e610e600e600e5f0e5f0e5e0e5d0e5c0e5b0e5a0e590e59,0xe740e730e720e710e700e6f0e6e0e6d0e6c0e6b0e6a0e690e680e670e660e65,0xe820e810e800e7f0e7e0e7d0e7d0e7c0e7b0e7a0e790e790e780e770e760e75,0xe8a0e8a0e890e880e880e880e870e870e870e860e860e850e840e840e830e82,0xe8d0e8d06e906e906e90e8c0e8c0e8c06e806e806e80e8b0e8b0e8b0e8b0e8a,0x34d034d034c034c034c034c034c034c034b034b034b034b034b034b034b034b,0x34e034e034d034d034d034d034d034d034d034d034d034d034d034d034d034d,0x353035203510351035103500350034f034f034f034f034f034f034f034f034e,0x359035803580358035703570357035703560355035503550354035403530353,0x6eb036103610360035f035e035e035d035c035c035c035b035b035b035a0359,0x6f006f0036c06ef036a0e8e036806ee06ee06ed06ed03650365036406ec06ec,0x6f806f706f70e9206f606f506f50e9106f406f306f20e90037006f106f10e8f,0x6fe06fd06fd06fc0e9803810e970e9606fb06fa06fa0e950e94037b0e930e93,0x704039107030e9d07020e9c0701070007000e9b0e9b06ff0e9a03870e9906fe,0x39f0ea0039e039d0e9f039b039b0e9e03980398039607060706070507050393,0x70803a403a400040ea100020002000100000000000003a303a203a1070703a0,0xeac0eab0eab0eaa0ea90ea80ea70ea60ea50ea50ea403a703a70ea30ea20ea2,0xeb60eb50eb50eb40eb40eb30eb20eb20eb10eb00eb00eaf0eae0eae0ead0ead,0xec20ec10ec10ec00ebf0ebe0ebd0ebd0ebc0ebb0eba0eb90eb90eb80eb70eb7,0xecc0ecb0ecb0ecb0eca0ec90ec90ec80ec70ec60ec60ec50ec50ec40ec40ec3,0xed40ed30ed20ed20ed10ed00ed007b807b807b90ecf0ecf04ca0ecd0ece0ecd,0xedf0ede0edd0edd0edd0edc0edc0edb0eda0ed90ed80ed80ed70ed60ed60ed5,0xee80ee70ee70ee60ee60ee50ee40ee40ee30ee30ee20ee20ee20ee10ee00edf,0xeee0eee0eee074a0eed0eed0eec0eec0eec0eeb0eeb0eea0ee90ee90ee80ee8,0xef40ef40ef40ef30ef30ef30ef20ef10ef10ef00ef00ef00ef00eef0eef0eef,0xefa0efa0ef90ef80ef80ef80ef80ef70ef70ef70ef70ef60ef50ef50ef50ef4,0xefe0efe0efe0efd0efd0efd0efd0efd0efc0efc0efc0efb0efa0efa0efa0efa,0xf050f040f040f030f030f020f020f010f010f000f000f000eff0eff0eff0eff,0xf0e0f0e0f0e0f0d0f0c0f0c0f0c0f0b0f0a0f090f090f080f080f080f070f06,0xbed0bed0bed0f170beb0f160f150f150f140f140f130f120f110f110f100f0f,0x7710429042907700427076f04260bf1076e0bf00bf004220bef0f180f180bee,0x4360435043504340433043204310430042f042e042e042d042c042c0772042a,0x4430442044204410440043f043f043e043d043c043b043a0439043804380437,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0xf19045d045c0bf4045b045a045a0bf3045804560456045504540bf204520452,0xf1e0f1d0f1d0f1c0f1c07740bf60bf607730bf50bf50f1b04610f1a045f045f,0xf290f280f280f270f270f260f260f250f240f230f220f210f210f200f200f1f,0xf340f330f330f320f310f300f300f2f0f2f0f2e0f2d0f2d0f2c0f2c0f2b0f2a,0xf3c0f3c0f3b0f3b0f3b0f3a0f3a0f390f390f380f380f370f360f350f350f34,0xf420f430f420f410f410f400f400f400f400f3f0f3f0f3e0f3e0f3d0f3d0f3d,0xf4c0f4b0f4b0f4b0f4a0f490f490f490f490f480f480f470f470f460f450f44,0xf520f510f510f510f500f500f500f4f0f4f0f4f0f4f0f4e0f4e0f4d0f4d0f4c,0xf540f540f530f530f5307a007a0079e079e079e079d079d079d04a70f520f52,0xf5c0f5b0f5b0f5b0f5a0f5a0f590f580f580f570f560f560f550f550f550f54,0xf630f620f620f610f610f610f600f600f5f0f5e0f5e0f5e0f5d0f5d0f5c0f5c,0xf6d0f6c0f6b0f6a0f690f690f690f680f670f670f660f650f650f640f640f63,0xf740f740f740f730f720f720f720ed40ed30f710f710f710f700f6f0f6f0f6e,0xf7f0f7e0f7d0f7d0f7c0f7b0f7a0f790f790f780f780f780f770f760f750f75,0xf890f880f880f870f870f860f860f850f840f840f840f830f820f820f810f80,0xf940f930f930f920f910f900f8f0f8f0f8e0f8d0f8d0f8c0f8b0f8b0f8a0f8a,0xf9e0b710b710f9d0f9c0f9b0b6e0f9a0f990f990f980f970f970f960f960f95,0xfa503a203a20fa404fb04fb0fa307e30fa20fa107e20fa00fa00f9f04f2]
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

def localPhase4 : Phase := ⟨512,74,1344,64⟩
def refs4 : Array ℕ := #[0x7f10fa907ef07ee0fa807ec07eb07ea07e90fa707e807e70fa607e607e507e4,0xfb20fb107fb0fb00fb00faf0fae07f80fad0fac0fac07f40fab07f207f20faa,0xfbd0fbc0fbb08090fba0fb90fb90fb80fb708040fb60fb60fb50fb408000fb3,0xfc608180fc50fc50fc40fc30fc30fc30fc20fc108110fc0080f0fbf0fbf0fbe,0xfcc08240fcb0fcb08220822082208200820081e081e0fca0fc90fc90fc80fc7,0x82e082c082c082c0fd0082b082b0fcf082a08290829082908270fce0fcd0825,0x836083508350834083408330833083308310831083108310830082f082e082e,0xfd30fd308390839083908390839083908380fd20fd20fd20fd20fd108360836,0xfd50fd50fd50fd50fd50fd5083e083e083e0fd40fd40fd40fd40fd40fd30fd3,0xfd90fd80fd70fd70fd70fd70fd70fd60fd60fd60fd60fd60fd608400fd50fd5,0xfdf0fdf0fde0fdd0fdd0fdd0fdd0fdc0fdc0fdb0fda0fda0fda0fda0fd80fd9,0xfe90fe90fe80fe70fe70fe60fe50fe40fe40fe40fe30fe20fe20fe10fe10fe0,0xff30ff30ff30ff20ff20ff10ff00fef0fee0fee0fed0fec0fec0feb0feb0fea,0xffe0ffd0ffd0ffc0ffb0ffa0ff90ff80ff80ff70ff60ff50ff50ff50ff40ff4,0x100910081007100710061006100510041004100310031002100110000fff0ffe,0x10161015101410131012101110111010100f100e100e100d100d100c100b100a,0x1022102210211020101f101e101d101c101b101b101a10191019101810181017,0x89f089f089e089d089d089c089c102910281027102610250896089610241023,0x8ab08aa08a908a908a808a708a708a608a508a408a408a408a408a208a108a0,0x103110301030102f102f102e102d102d102c102b102b102a08ad08ac08ac08ab,0x103d103c103b103b103a10391038103710371036103510351034103310331032,0x104a104910481047104610451045104410431043104210411040103f103e103d,0x10551055105410531052105110501050104f104f104e104d104c104b104b104b,0x10611060105f105f105e105d105c105b105b105a105910581057105610561056,0x106b106a106a1069106710681067106610661065106510651064106310621062,0x1074107410741074107310731072107210711070106f106f106e106d106d106c,0x107a08ff10791079107910781078107810781077107710771077107610751075,0x107f107e107e107e107e107e107e107d107b107c107b107b107b107a107a107a,0x10831083108210821081108110811081108110811081108110801080107f107f,0x1089108910881087108710871085108610861085108410841084108410841083,0x915091509140912091209120911108d108c108c108c090e108b108b108a1089,0x92109200920091f091d091d091d091b091b091a09190917091709170916108e,0x92f108f092d092c092b092a092a092809270926092609250924092409230922,0x93a093a09381095093710941094093510930933109209321091093009301090,0x109c0948063e0946109b0944109a09421099094109401098093f1097093c1096,0x9560955095410a00953109f09510951094f109e109d094c094b021302130949,0x96309630962096109610960095f095f095e095d095c095b095a095909580957,0x10a810a710a610a510a5096d096c10a4096b10a310a2096810a1096609660965,0x10b410b310b210b210b110b010af10ae10ae10ad10ac10ac10ab10aa10aa10a9,0x10bf10bf10be10be10bd10bc10bc10bb10bb10ba10b910b810b710b610b510b4,0x10c810c710c710c610c610c510c510c410c410c310c310c210c210c110c110c0,0x10d110d110d010d010cf10ce10ce10cd10cd10cc10cc10cb10ca10c910c910c9,0x10d910d810d710d710d710d610d610d610d510d410d410d310d310d210d210d2,0xdac0dab0dab0dab0daa0daa0daa0da90da80da80da70da710da0da40da410d9,0x10dd10dc0db110db10db0db00db00db006010daf0daf0dae0dae0dad0dad0dac,0x10e410e310e210e210e210e110e110e110e010e010df10df10df10de10de10de,0x10eb10eb10eb10eb10ea10ea10e910e910e810e710e710e710e610e610e510e4,0x10f310f210f110f110f110f010f010f010f010ef10ee10ed10ed10ec10ec10ec,0x10fa10f910f910f910f810f810f710f610f610f510f410f410f410f310f310f3,0x110311031102110111001100110010ff10ff10fd10fe10fd10fc10fb10fb10fa,0x110e110e110d110d110c110b110a110911081107110611061105110511041104,0x111811181117111711161115111511141114111311131112111111111110110f,0x1124112409f11123112211211120111f111e111d111c111c111b111a111a1119,0x112c09ff09fe112b09fc112a112909fa112809f909f9112709f70d6911261125,0xa0e0a0d0a0d0a0c0a0b0a0a0a090a070a070a050a050a040a030a02112d0a01,0xa1e0a1d0a1c0a1b0a1a0a190a180a170a160a150a140a130a120a110a100a0f,0xa2b0a2a0a2a0a290a280a270a260a250a250a240a230a220a210a200a200a1f,0xa390a380a370a360a350a340a340a330a320a310a310a300a2f0a2e0a2d0a2c,0xa480a470a460a450a440a440a430a420a410a400a3f0a3e0a3d0a3c0a3b0a3a,0xa530a520a510a510a500a4f0a4f0a4e0a4e0a4d0a4c0a4b0a4a0a490a490a48,0x1131113011301130112f112f0a590a59112e0a570a570a570a560a550a540a54,0x1137113711371137113611361136113511351135113411331133113211321132,0x113e113d113c113c113c113b113b113b113b113a113911391139113911381137,0x114311431143114311421142114111411140114011401140113f113e113e113e,0x1149114911491148114811471147114711471146114511451145114411441144,0x115411531152115111511150114f114f114e114e114d114c114c114b114a114a,0x115e115d115d115c115b115a1159115911591158115811571156115511551155,0x1168116811671166116511641164116311621162116111611160115f115f115e,0x11741173117211711170116f116f116e116e116d116c116b116b116a11691169,0x118211811180117f117e117d117c117b117a117a117911781177117611751174,0x118f118e118e118d118c118b118a118911881187118711861185118411831182,0x119b119a119a1199119811981197119611961195119411931192119111911190,0xacd0acc0acc0acb0aca0aca11a311a211a111a111a0119f119e119d119d119c,0xad811a611a60ad60ad511a511a50ad30ad311a40ad10ad10ad00ad00acf0ace,0x11b311b211b111b011af11ae11ae11ad11ad11ac11ab11ab11aa11a911a811a7,0x11c011bf11be11bd11bc11bc11bb11ba11b911b811b811b711b611b511b411b4,0x11cb11ca11c911c811c711c611c611c511c511c411c411c311c211c211c111c1,0x11db11da11d911d811d711d611d511d411d311d211d111d011cf11ce11cd11cc,0x11e811e711e611e511e411e311e311e211e111e011df11df11de11dd11dc11dc,0x357035711ef11ee11ee11ee11ed11ed11ed11ec11ec11eb11ea11ea11e911e8,0xb200b1f03520352035203530353035303540354035403550355035503550357,0xb230b230b230b230b230b230b230b230b210b210b210b210b210b210b220b21,0xb240b240b240b240b240b240b240b240b240b240b240b240b240b240b230b23,0xb290b280b280b280b280b270b270b260b260b260b250b260b260b250b250b24,0xb300b2f0b2f0b2f0b2d0b2d0b2e0b2d0b2c0b2b0b2b0b2b0b2a0b2a0b290b29,0x11f00b390b380b370b360b350b350b340b330b330b330b320b320b320b310b30,0x11f911f90b4311f811f711f611f511f411f411f311f311f211f20b3c11f111f1,0x12061205120512041203120212021201120011ff11ff11fe11fd11fc11fb11fa,0x12131212121212111210120f120e120d120c120b120b120a1209120812071207,0xf9a121c121c0f98121b121b121a121912191218121812171216121512141213,0xb7912210b780b7712200b750b75121f121e121e0b71121d121d0f9c0f9c0b6e,0xb840b830b830b8212230b800b800b7f0b7e0b7e0b7e0b7d0b7c0b7b12220b7a,0x122e122d122d122c122b122a122a12291228122812270b880b88122612251224,0x12381237123712361236123512341234123312321232123112301230122f122f,0x124412431243124212411240123f123f123e123d123d123c123c123b123a1239,0x124e124d124d124d124c124b124b124a12491248124812471247124612461245,0x1259125812571257125612551254125312531252125112511250124f124f124f,0x12641263126212621262126112611260125f125e125d125d125c125b125b125a,0x126d126c126c126b126b126a1269126912681268126712671267126612651264,0xbd603fc03fc0bd51273127212711271127112701270126f126e126e126d126d,0x1276127612761275127512751274127412740bd80bd80bd80bd80bd7074b0bd7,0x127c127c127b127a127a127a127a127912791279127912781277127712771276,0x128012801280127f127f127f127f127f127e127e127e127d127c127c127c127c,0xf050f050f050f030f030f030f03128312831282128212821281128112811281,0xf0e0f0e0f0e0f0d0f0c0f0c0f0c0f0b0f0a0f090f090f080f080f0812840f06,0xbed0bed0bed0f170beb0f160f150f150f140f140f130f120f110f110f100f0f,0x7710429042907700427076f04260bf1076e0bf00bf004220bef0f180f180bee,0x4360435043504340433043204310430042f042e042e042d042c042c0772042a,0x4430442044204410440043f043f043e043d043c043b043a0439043804380437,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0xf19045d045c0bf4045b045a045a0bf3045804560456045504540bf204520452,0xf1e12850f1d0f1c0f1c07740bf60bf607730bf50bf50f1b04610f1a045f045f,0x128d128c128c128b128b128a128a128912880bfa12870f210f21128612860f1f,0x12981297129712961295129412941293129312921291129112901290128f128e,0x12a012a0129f129f129f129e129e129d129d129c129c129b129a129912991298,0x12a812a812a812a712a712a612a612a512a512a412a312a212a212a112a112a1,0x12af12ae12ae12ae12ad12ac12ac12ac12ac12ab12ab12ab12ab12aa12a912a9,0x12b612b512b412b412b312b312b312b212b212b212b212b112b112b012b012af,0x12b912b912b812b812b80c350c350c340c340c340c330c330c330c3212b712b6,0x12c112c012bf12bf12be12be12bd12bc12bc12bb12bb12bb12ba12ba12ba12b9,0x12c912c812c812c712c712c712c612c612c512c412c412c412c312c312c212c1,0x12d312d312d212d112cf12d012cf12ce12cd12cd12cc12cb12cb12ca12ca12c9,0x12dc12dc12dc12db12da12da12da12d912d812d712d712d712d612d512d512d4,0x12e712e612e612e612e512e412e312e212e212e112e012e012df12de12dd12dd,0x12f112f012ef12ee12ee12ed12ed12ec12eb12eb12eb12ea12e912e912e812e8,0x12fb12fa12fa12f912f812f812f712f712f612f512f512f412f312f312f212f2,0x13070c830c831306130513041303130213011301130012ff12ff12fe12fd12fc,0x7e4130e0c8f0c8f130d0c8d0c8d130c0c8b130b130a0c881309130913080c85]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  by_cases hcut0 : φ ≤ ((512:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((475:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR2_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1344:ℝ)*(Real.pi/2048)) ((1408:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1344:ℝ)*(Real.pi/2048)) ((1408:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR0_p hR1_g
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
