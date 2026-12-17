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
  | 0 => #[0x3f3000,0x403000,0xf000f402f01,0x3a0039412f02,0x40003f412f03,0x570056422f04,0x5d005c422f05,0x70006e432f06,0x760074432f07,0x860084442f08,0x8c008a442f09,0x9b0098452f0a,0xa900a5462f0b,0xa900a5462e0b,0xae00aa462e0c,0xbc00b7472e0d,0xc100bc472e0e,0xce00c8482e0f,0xd400cd482e10,0xda00d3492e10,0xe000d8492e11,0xeb00e34a2e12,0xf700ed4b2e13,0xfc00f24b2e14,0x10700fc4c2e15,0x10d01014c2e16,0x11201054d2d16,0x117010a4d2d17,0x12201134e2d18,0x12801184e2d19,0x12c011c4f2d19,0x13201204f2d1a,0x13c0129502d1b,0x1460131512d1c,0x14c0136512d1d,0x150013a522d1d,0x156013e522d1e,0x1590142532d1e,0x15f0146532d1f,0x169014d542d20,0x168014c542c20,0x16e0150542c21,0x1710153552c21,0x1770157552c22,0x17b015b562c22,0x180015f562c23,0x18a0165572c24,0x193016c582c25,0x1990170582c26,0x19c0173592c26,0x1a20176592c27,0x1a501795a2c27,0x1ab017c5a2c28,0x1b301825b2c29,0x1b201805b2b29,0x1bb01865c2b2a,0x1c101895c2b2b,0x1c4018b5d2b2b,0x1ca018e5d2b2c,0x1cd01905e2b2c,0x1d201935e2b2d,0x1d501955f2b2d,0x1db01985f2b2e,0x1e4019d602b2f]
  | 1 => #[0x1ec01a1612b30,0x1eb019d612a30,0x1f301a1622a31,0x1f901a3622a32,0x1fc01a5632a32,0x20101a7632a33,0x20a01aa642a34,0x21201ad652a35,0x21001a8652935,0x21801ae652a36,0x21a01b0662a36,0x21901ab662936,0x21e01ac662937,0x22101ad672937,0x22701ae672938,0x22901af682938,0x22f01b0682939,0x23401b068293a,0x23701b169293a,0x23501ab69283a,0x23a01ac69283b,0x23d01ac6a283b,0x24201ad6a283c,0x24801ad6a283d,0x24801a76b273d,0x24a01ae6b283d,0x24e01a76b273e,0x25301a76b273f,0x25101a06b263f,0x24f01a06a263f,0x24c01996a253f,0x24a019969253f,0x245019869253e,0x242019868253e,0x240019168243e,0x240019867253e,0x23e019167243e,0x238019067243d,0x236019066243d,0x234019065243d,0x22e018f65243c,0x22c018f64243c,0x226018f64243b,0x224018864233b,0x222018763233b,0x21a018662233a,0x217018661233a,0x2120185612339,0x20f0185602339,0x20a0184602338,0x205017d5f2238,0x1ff017c5f2237,0x1fd017b5e2237,0x1f7017b5e2236,0x1f5017a5d2236,0x1ef01795d2235,0x1ec01785c2235,0x1ea01775b2235,0x1e401765b2234,0x1e201705b2134,0x1d9016d5a2133,0x1d1016b592132,0x1c80168582131,0x1c30167582130]
  | 2 => #[0x1c00165572130,0x1b7016256212f,0x1b5015d56202f,0x1b0015b56202e,0x1ad015955202e,0x1a7015755202d,0x1a4015554202d,0x19e015354202c,0x19b015153202c,0x195014f53202b,0x18c014a52202a,0x1830145512029,0x1810142511f29,0x17c013f511f28,0x178013d501f28,0x173013a501f27,0x16f01374f1f27,0x16901344f1f26,0x16601314e1f26,0x160012e4e1f25,0x15a012b4e1f24,0x15601284d1f24,0x15001254d1f23,0x14c01224c1f23,0x145011b4c1e22,0x13b01154b1e21,0x13601114b1e20,0x12b010a4a1e1f,0x12601064a1e1e,0x1210102491e1e,0x11b00fe491e1d,0x11500fa491e1c,0x10b00f1481e1b,0x10900ef481d1b,0x10400eb481d1a,0xfe00e7471d1a,0xf900e2471d19,0xed00d9461d18,0xe700d4461d17,0xe100d0461d16,0xd500c6451d15,0xcf00c1451d14,0xc100b4441c13,0xbb00af441c12,0xb500aa441c11,0xae00a3431c11,0xa7009e431c10,0xa10099431c0f,0x92008b421c0e,0x8c0085421c0d,0x85007f421c0c,0x7e0079421b0b,0x73006e411b0b,0x6c0068411b0a,0x650062411b09,0x5e005b411b08,0x570055411b07,0x3e003c401b06,0x350034401b05,0x2c002b401b04,0x220022401a03,0x180018401a02,0xd000d401a01,0x401a00]
  | 3 => #[0x3f1a00,0x3f1a01,0x3f1a02,0x3f1a03,0x3f1903,0x3f1904,0x3f1905,0x1d001b3f1906,0x2c002a3f1907,0x3800353f1908,0x43003f3f1909,0x4d00493f190a,0x5600513f190b,0x5500503f180b,0x5e00583f180c,0x6700603f180d,0x6f00673f180e,0x77006f3f180f,0x7f00753f1810,0x87007c3f1811,0x8f00823f1812,0x9600893f1813,0x9f0090401713,0xa60096401714,0xad009b401715,0xb400a1401716,0xba00a6401717,0xc800b1411718,0xc600af411618,0xce00b6411719,0xd500ba41171a,0xd300b841161a,0xda00bc41161b,0xe600c642161c,0xec00ca42161d,0xf300cd42161e,0xfe00d543161f,0x10200d5431520,0x10d00dc441521,0x11300df441522,0x11900e2441523,0x11e00e5451523,0x12400e8451524,0x12e00ed461525,0x13300ef461526,0x13500ec471426,0x13b00ee471427,0x14100ef471428,0x14500f1481428,0x14a00f2481429,0x15400f549142a,0x15900f649142b,0x16200f84a142c,0x16800f14b132d,0x16e00f24b132e,0x17100f24c132e,0x17700f34c132f,0x17f00f34d1330,0x17f00e94e1230,0x18800f44e1331,0x18d00ea4f1232,0x19200ea4f1233,0x19500ea501233,0x19d00ea511234]
  | 4 => #[0x1a200ea511235,0x1a500ed521235,0x1a100ed521135,0x1a800f4531136,0x1ab00fa541136,0x1b000fa541137,0x1b30100551137,0x1b70100551138,0x1ba0106561138,0x1bf0106561139,0x1bd010c571039,0x1c4011258103a,0x1cb011859103b,0x1c8011d5a0f3b,0x1cd011d5a103b,0x1d401235b103c,0x1cf01235b0f3c,0x1d101285c0f3c,0x1d501285c0f3d,0x1d7012d5d0f3d,0x1da01325e0f3d,0x1d401325e0e3d,0x1d701325e0e3e,0x1da01385f0e3e,0x1dc013d600e3e,0x1e10141610e3f,0x1dd0146620d3f,0x1df014b630d3f,0x1d7014b630c3f,0x1e10150640d3f,0x1d90150640c3f,0x1db0154650c3f,0x1d40159660b3f,0x1d20159660b3e,0x1cf0159660b3d,0x1c8015e670a3d,0x1c6015e670a3c,0x1b9015e67093b,0x1c3015e670a3b,0x1c10159660a3b,0x1b7015966093b,0x1b5015966093a,0x1b30159660939,0x1b10159660938,0x1a60159660838,0x1a40154650838,0x1a20154650837,0x1a00154650836,0x1930154650735,0x19c0150640835,0x18f0150640734,0x18b014b630733,0x189014b630732,0x1870146620732,0x1850146620731,0x1790146620631,0x1770146620630,0x1750141610630,0x173014161062f,0x171013d60062f,0x16f013d60062e,0x16d013d60062d,0x16b01385f062d,0x16901385f062c]
  | 5 => #[0x16401325e062b,0x15801325e052b,0x154012d5d052a,0x152012d5d0529,0x14f01285c0529,0x14e01285c0528,0x14c01285c0527,0x13c01235b0427,0x13b01235b0426,0x138011d5a0426,0x136011d5a0425,0x1320118590424,0x12d0112580423,0x12b0112580422,0x126010c570421,0x1140106560320,0x10f010055031f,0x10e010055031e,0x10800fa54031d,0x10300f453031c,0xf400f453021b,0xfd00ed52031b,0xfb00ed52031a,0xe800e7510219,0xe700e7510218,0xe300e0500218,0xdd00d94f0217,0xdc00d94f0216,0xd500d14e0215,0xd400d14e0214,0xca00ca4d0114,0xca00ca4d0113,0xc200c24c0112,0xb900b94b0111,0xb100b14a0110,0xb100b14a010f,0xb100b14a000f,0xa800a849010e,0x9e009e48010d,0x9e009e48000c,0x94009447000b,0x94009447000a,0x89008946000a,0x890089460009,0x7d007d450008,0x700070440007,0x700070440006,0x610061430006,0x610061430005,0x4f004f420004,0x4f004f420003,0x380038410002,0x380038410001,0x400001,0x400000,0x3f0000,0x3e0001,0x3d0002,0x3d0003,0x3c0003,0x3c0004,0x3b0005,0x3a0006,0x3a0007]
  | 6 => #[0x390008,0x390009,0x38000a,0x38000b,0x37000c,0x36000d,0x36000e,0x35000f,0x350010,0x340011,0x340012,0x330012,0x330013,0x330014,0x320015,0x320016,0x310017,0x310018,0x310019,0x300019,0x30001a,0x30001b,0x30001c,0x2f001c,0x2f001d,0x2f001e,0x2e001f,0x2e0020,0x2e0021,0x2e0022,0x2e0023,0x2d0024,0x2d0025,0x2d0026,0x2d0027,0x2d0028,0x2d0129,0x2d002a,0x2d012a,0x2d012b,0x2d012c,0x2d012d,0x2d012e,0x2d022e,0x2d022f,0x2d0230,0x2d0231,0x1e00012e0231,0x3100042e0232,0x6300122e0332,0x6b00152e0333,0x3f00062e0233,0x7400172e0334,0x7e001a2f0334,0x85001c2f0335,0x8c001d2f0336,0x94001f300336,0xac002d300436,0xb2002e300437,0xbe0031310438,0xc40032310439,0xca0033320439,0xcf003432043a,0xe6004233053a]
  | 7 => #[0xeb004333053b,0xf1004434053b,0xfa004535053c,0x109005235063c,0x10e005336063c,0x112005336063d,0x117005437063d,0x11b005438063d,0x11f005438063e,0x124005539063e,0x131006239073e,0x13500633a073e,0x13900633b073e,0x13d00633b073f,0x14100633c073f,0x14c00703c083f,0x15000703d083f,0x14400633d073f,0x15400713e083f,0x15700713f083f,0x15b007140083f,0x165007e40093f,0x168007e41093f,0x16b007e42093f,0x16e007e43093f,0x17a008b440a3f,0x176008b440a3e,0x16d007e44093e,0x179008b450a3e,0x17c008b460a3e,0x17b0094470a3d,0x1830097470b3d,0x186009e480b3d,0x182009e480b3c,0x18500a8490b3c,0x18800b14a0b3c,0x18400b14a0b3b,0x18700b94b0b3b,0x18d00b94b0c3b,0x18900b94b0c3a,0x18c00c24c0c3a,0x18800c24c0c39,0x18b00ca4d0c39,0x18700ca4d0c38,0x18d00ca4d0d38,0x18600d14e0c37,0x18b00d14e0d37,0x18700d14e0d36,0x18a00d94f0d36,0x18600d94f0d35,0x18100d94f0d34,0x18600d94f0e34,0x18500e0500e33,0x18000e0500e32,0x17c00e0500e31,0x17b00e7510e30,0x17600e7510e2f,0x17a00e7510f2f,0x17500e7510f2e,0x17100e7510f2d,0x16c00e7510f2c,0x16800e7510f2b,0x16b00e751102b,0x16600e751102a]
  | 8 => #[0x16300e7510f2a,0x16200e7511029,0x15d00e7511028,0x15800e7511027,0x15400e7511026,0x14b00e0501025,0x15200e7511125,0x14e00e0501125,0x14900e0501124,0x14400e0501123,0x14000e0501122,0x13b00e0501121,0x13200de4f1120,0x12d00de4f111f,0x12b00e74f121e,0x12100e44e121d,0x11d00e44e121c,0x11800e34e121b,0x11300e24e121a,0x10f00df4d121a,0x10a00de4d1219,0x10b00e34d1319,0x10700e14d1318,0xfc00d84c1217,0xfd00dc4c1317,0xf800da4c1316,0xf300d84c1315,0xee00d34b1315,0xe900d14b1314,0xdf00c94a1313,0xda00c74a1312,0xdb00c94a1412,0xd700c64a1411,0xcc00bd491410,0xc700ba49140f,0xbc00b148140e,0xb000a647140d,0xab00a347140c,0x9f009846140b,0x9a009446140a,0x9b009546150a,0x8d0089451509,0x890085451508,0x7a0078441507,0x760074441506,0x660064431505,0x620061431504,0x540052421504,0x4f004f421503,0x3d003c411503,0x380038411502,0x380038411601,0xd000d401601,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1703,0x3c1704,0x3b1604,0x3b1705,0x3a1706,0x3a1707]
  | 9 => #[0x391707,0x391708,0x381708,0x381709,0x37170a,0x37180a,0x36180b,0x36180c,0x35180d,0x34180e,0x34180f,0x33180f,0x331810,0x321811,0x311812,0x311912,0x301913,0x301914,0x2f1915,0x2e1916,0x2e1917,0x2d1917,0x2c1918,0x2c1919,0x2b191a,0x2b1a1a,0x2a1a1b,0x2a1a1c,0x291a1c,0x291a1d,0x281a1e,0x271a1f,0x271a20,0x261a20,0x261a21,0x251b21,0x251b22,0x251b23,0x241b23,0x241b24,0x231b24,0x231b25,0x221b25,0x221b26,0x211b27,0x180006211b28,0x201c28,0x340019201c29,0x3d00201f1c2a,0x5900371f1c2b,0x4600261e1c2b,0x60003b1e1c2c,0x4e002c1d1c2c,0x6600401d1c2d,0x6d00441c1c2e,0x73004b1c1d2e,0x85005a1c1d2f,0x79004f1b1d2f,0x8b005e1b1d30,0x8000541a1d30,0x9100621a1d31,0x860058191d31,0x970066191d32,0xa60072191d33]
  | 10 => #[0x9d0069181d33,0xa2006f181e33,0xb1007b181e34,0xa80073171e34,0xb6007e171e35,0xbc0082161e36,0xca008c161e37,0xc20085151e37,0xc7008b151f37,0xd40095151f38,0xe1009f151f39,0xed00a8151f3a,0xf200ab141f3b,0xf700b014203b,0x10200b814203c,0x10800be15203c,0x11300c515203d,0x11800ca15213d,0x12200d215213e,0x12800d716213e,0x13200de16213f,0x13b00e717223f,0x14000eb18223f,0x14500ef19223f,0x14900f419233f,0x14e00f81a233f,0x15200fc1b233f,0x15701001c233f,0x14e00fa1c233e,0x15601021d243e,0x15a01061e243e,0x15f010a1f243e,0x15601041f243d,0x15a010820243d,0x15f010b21243d,0x156010621243c,0x159010a21253c,0x15d010e22253c,0x15a010a22243c,0x162011223253c,0x159010c23253b,0x15d011024253b,0x162011325253b,0x159010e25253a,0x15d011126253a,0x154010c262539,0x1590110272539,0x15c0113272639,0x1570111282638,0x1530110292637,0x15801142a2637,0x14f010e2a2636,0x15401122b2636,0x15001102c2635,0x149010d2c2734,0x14e01122d2734,0x14a01102e2733,0x146010e2f2732,0x13e01082f2731,0x143010c302731,0x13f010b312730,0x137010531272f,0x13d010c32282f,0x138010733272e]
  | 11 => #[0x13a010a33282e,0x132010433282d,0x137010934282d,0x12e010334282c,0x12b010135282b,0x128010036282a,0x12000f9362829,0x12500fe372829,0x11d00f8372828,0x11e00fa372928,0x11c00f9382927,0x11300f3382926,0x11100f1392925,0x10800eb392924,0x10e00f03a2924,0x10600ea3a2923,0xfe00e33a2922,0xfc00e33b2921,0xf500de3b2a20,0xfb00e33c2a20,0xf200db3c291f,0xf300dd3c2a1f,0xeb00d63c2a1e,0xe900d63d2a1d,0xe100cf3d2a1c,0xd900c83d2a1b,0xd800c83e2a1a,0xd000c13e2a19,0xc800ba3e2a18,0xc000b33e2a17,0xc800bc3f2b17,0xc000b53f2b16,0xb800ae3f2b15,0xb000a63f2b14,0xa8009f3f2b13,0xa000983f2b12,0xa900a1402b12,0xa10099402b11,0x990092402b10,0x91008b402b0f,0x890083402b0e,0x80007c402b0d,0x81007c402c0d,0x780075402c0c,0x70006d402c0b,0x670065402c0a,0x5f005c402c09,0x560054402c08,0x4d004b402c07,0x430042402c06,0x3a0039402c05,0x30002f402c04,0x260025402c03,0x1b001a402c02,0x1b001b402d02,0xf000f402d01,0x402d00,0x3f2d00,0x3f2d01,0x3f2d02,0x3e2d03,0x3e2d04,0x3d2d05,0x3d2d06]
  | 12 => #[0x3d2d07,0x3d2e07,0x3c2e08,0x3c2e09,0x3c2e0a,0x3b2e0b,0x500023b2e0c,0x3a2e0d,0x2500213a2e0e,0x1c0017392e0f,0x380033392e10,0x35002f382e11,0x4a0043382e12,0x4b0044382f12,0x4a0042372f13,0x5b0053372f14,0x490041362f14,0x5b0052362f15,0x5c0052352f16,0x6c0061352f17,0x6d0062342f18,0x7c006f342f19,0x6f0063332f19,0x7e0071332f1a,0x800072322f1b,0x8e007f322f1c,0x84007631301c,0x92008231301d,0x95008430301e,0xa2009030301f,0x9800872f301f,0x9c00892e3020,0xa900952e3021,0xac00972d3022,0xb0009a2c3023,0xb4009d2b3024,0xc100a82b3025,0xb800a02a3025,0xc700ad2a3126,0xcb00b0293127,0xc100a7283027,0xd000b4283128,0xd400b7273129,0xd900ba26312a,0xde00be25312b,0xe300c124312c,0xe800c523312d,0xed00c922312e,0xf200cc21312f,0xf400cf21322f,0xfa00d3203230,0x10500dc203231,0xff00d71f3231,0x10500da1e3232,0x10a00de1d3233,0x11000e21c3234,0x10a00dd1b3234,0x11500e61b3235,0x11000e11a3235,0x11b00ea1a3236,0x11800e8193336,0x12300f1193337,0x11b00e9183237,0x11e00ec183337]
  | 13 => #[0x12900f5183338,0x12400f0173338,0x12f00f9173339,0x12a00f4163339,0x13000f815333a,0x12b00f414333a,0x13600fd14333b,0x13100f813333b,0x13d010113333c,0x13700fc12333c,0x13a00ff12343c,0x13200f711333c,0x13500fb11343c,0x140010411343d,0x13b00ff10343d,0x147010810343e,0x152011110343f,0x155011410353f,0x14a010b10353e,0x14c010e10363e,0x141010510363d,0x146010a11363d,0x13a010111363c,0x13f010612363c,0x13400fc12363b,0x139010113363b,0x12d00f813363a,0x13000fb13373a,0x12900f6143739,0x11d00ec143738,0x12300f2153738,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0x10400da183734,0xf700cf183733,0xf100ca193732,0xe400bf193731,0xed00c81a3831,0xdd00ba1a3730,0xe600c31b3830,0xd900b81b382f,0xd300b31c382e,0xcc00ae1d382d,0xc600a91e382c,0xce00b01f382c,0xc000a41f382b,0xba009f20382a,0xab0091203829,0xb3009a213829,0xa4008c213828,0xad0095223828,0x9e0087223827,0xa70090233827,0x980082233826,0xa1008b243826,0x91007c243825,0x9c0086253825,0x8b0077253824,0x960082263824,0x870075263923,0x81006f273922]
  | 14 => #[0x7f006d273822,0x7b006b283921,0x760066293920,0x61005329391f,0x7000612a391f,0x5b004d2a391e,0x6a005c2b391e,0x5500482b391d,0x4f00432c391c,0x49003d2d391b,0x3000212d391a,0x4300382e391a,0x2c001e2e3919,0x3e00342f3919,0x28001b2f3918,0x230018303917,0x1f0015313916,0x1a0012313915,0x1a0012323915,0x15000e323914,0x15000e333914,0x10000b333913,0xa0007343912,0x40003353911,0x353910,0x363a0f,0x373a0e,0x37390d,0x373a0d,0x383a0c,0x393a0b,0x393a0a,0x3a3a09,0x3a3a08,0x3b3a08,0x3b3a07,0x3c3a06,0x3c3a05,0x3d3a04,0x3d3a03,0x3e3a02,0x3e3a01,0x3f3a01,0x3f3a00,0x403a00,0xf000f403a01,0x3a003a413a02,0x400040413a03,0x470047413a04,0x4f004e413a05,0x650064423a06,0x6c006b423a07,0x730072423a08,0x850083433a09,0x8c0089433a0a,0x8c008a433b0a,0x930090433b0b,0x9a0097433a0c,0x9a0097433b0c,0xa2009e433b0d,0xa900a5433b0e,0xb800b3443b0f,0xbf00ba443b10,0xc600c0443b11]
  | 15 => #[0xcd00c7443b12,0xd500cd443b13,0xdc00d4443b14,0xe300db443b15,0xeb00e1443b16,0xf200e8443b17,0xf900ee443b18,0x10100f5443b19,0x10800fb443b1a,0x10f0101443b1b,0x1170108443b1c,0x11e010e443b1d,0x1260114443b1e,0x12d011b443b1f,0x1340121443b20,0x1380123433b21,0x13f0129433b22,0x147012f433b23,0x14e0136433b24,0x14a0132423b24,0x1520138423b25,0x159013e423b26,0x1610144423b27,0x1640147413b28,0x16c014d413b29,0x1710151403c2a,0x1790157403c2b,0x1780155403b2b,0x17d01593f3c2c,0x184015f3f3c2d,0x183015d3f3b2d,0x18801613e3c2e,0x19001673e3c2f,0x194016a3d3c30,0x198016c3c3c31,0x1a001723c3c32,0x19d016f3b3c32,0x1a501753b3c33,0x1a901773a3c34,0x1ad017a393c35,0x1aa0176383c35,0x1b2017c383c36,0x1b7017f373c37,0x1bb0182363c38,0x1b8017e353c38,0x1c00184353c39,0x1bd0181343c39,0x1c50187343c3a,0x1c20184333c3a,0x1be0181323c3a,0x1c60187323c3b,0x1c30184313c3b,0x1cc0189313c3c,0x1c80186303c3c,0x1c501832f3c3c,0x1cd01892f3c3d,0x1ca01862e3c3d,0x1c601832d3c3d,0x1cb01862c3c3e,0x1c801832b3c3e,0x1c401802a3c3e,0x1ca0183293c3f,0x1c60180283c3f,0x1c3017d273c3f]
  | 16 => #[0x1bf0179263c3f,0x1bb0176253c3f,0x1b80173243c3f,0x1b40170233c3f,0x1b0016c223c3f,0x1a30162213c3e,0x19f015f203c3e,0x1950157203c3d,0x19101541f3c3d,0x18301491e3c3c,0x17901411e3c3b,0x175013d1d3c3b,0x16b01351d3c3a,0x161012d1d3c39,0x15601251d3c38,0x14b011c1d3c37,0x14101131d3c36,0x136010a1d3c35,0x12b01011d3c34,0x11f00f81d3c33,0x11400ee1d3c32,0x10e00e91e3c31,0x10200df1e3c30,0xf600d51e3c2f,0xe900ca1e3c2e,0xf000d01f3c2e,0xe300c51f3c2d,0xd600b91f3c2c,0xdd00c0203c2c,0xd000b4203c2b,0xc200a8203c2a,0xca00af213c2a,0xbc00a3213c29,0xad0095213c28,0xb5009e223c28,0xa60090223c27,0x960081223c26,0xa0008b233c26,0x8f007b233c25,0x890076243c24,0x760064243c23,0x820070253c23,0x6f005e253c22,0x670057263c21,0x560040263c20,0x600051273c20,0x53003b273c1f,0x59004b283c1f,0x500039283c1e,0x4d0036293c1d,0x490034293c1c,0x4900342a3c1c,0x4600312a3c1b,0x42002f2b3c1a,0x3e002c2c3c19,0x3a00292c3c18,0x3600262d3c17,0x3600262e3c17,0x3100232e3c16,0x2d00202e3c15,0x2d00202f3c15,0x28001c303c14,0x230018303c13,0x1c0014303b13]
  | 17 => #[0x1d0015313c12,0x170010323c11,0xb0007323b10,0xa0007333c0f,0xa0007343c0f,0x343b0e,0x343b0d,0x353b0d,0x363b0c,0x363b0b,0x373b0a,0x383b09,0x383b08,0x393b07,0x3a3b07,0x3a3b06,0x3a3b05,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x380038413b01,0x3a003a413b02,0x520052423b03,0x580057423b04,0x6b006a433b05,0x770076443b05,0x7c007b443b06,0x8c008a453b07,0x910090453b08,0xa0009e463b09,0xad00ab473b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xcd00c9493b0d,0xd300ce493b0e,0xd900d44a3b0e,0xdf00da4a3b0f,0xea00e54b3b10,0xf000ea4b3b11,0xf500ef4c3a11,0xfc00f44c3b12,0x10200fa4c3b13,0x10600fe4d3a13,0x10c01034d3a14,0x117010d4e3a15,0x12201174f3a16,0x128011c4f3a17,0x1320126503a18,0x138012b503a19,0x1420134513a1a,0x1480139513a1b,0x14c013d523a1b,0x1520142523a1c,0x1590147523a1d,0x1630150533a1e,0x1690154533a1f,0x16c0158543a1f]
  | 18 => #[0x173015d543a20,0x17c0165553a21,0x183016a553a22,0x189016f553a23,0x18c0172563a23,0x1920177563a24,0x199017b563a25,0x1a20183573a26,0x1a90188573a27,0x1af018c573a28,0x1b2018f583a28,0x1b90194583a29,0x1b80192583929,0x1bf0198583a2a,0x1c4019b58392b,0x1c7019e59392b,0x1ce01a259392c,0x1d401a659392d,0x1db01ab59392e,0x1e101af59392f,0x1eb01b55a3930,0x1f101b95a3931,0x1f801bd5a3932,0x1fe01c15a3933,0x20501c55a3934,0x20c01c95a3935,0x21201cd5a3936,0x21001cb593936,0x21901d05a3937,0x21501cc593837,0x21601ce593937,0x21d01d2593938,0x21c01cf593838,0x22201d3593839,0x22901d659383a,0x22701d458383a,0x22e01d858383b,0x22b01d657383b,0x23201d957383c,0x23601db56383d,0x23401d955383d,0x23b01dc55383e,0x23901d955373e,0x23901da54383e,0x23701d754373e,0x23401d553373e,0x23901d752373f,0x23701d551373f,0x23401d350373f,0x23201d24f373f,0x22f01d04e373f,0x22d01ce4d373f,0x22a01cc4c373f,0x22901c94c363f,0x22601c74b363f,0x21f01c34b363e,0x21c01c24a363e,0x21a01c049363e,0x21701be48363e,0x20d01b847363d,0x20b01b646363d,0x20101af45363c,0x1fe01ad44363c,0x1f401a743363b]
  | 19 => #[0x1f201a443353b,0x1ef01a242353b,0x1e8019d42353a,0x1e5019b41353a,0x1dd0196413539,0x1da0194403539,0x1cf018c3f3538,0x1c401853e3537,0x1bd01803e3536,0x1b9017c3d3536,0x1b201773d3535,0x1b001753d3435,0x1ae01743c3535,0x1a6016f3c3534,0x1a5016c3c3434,0x1a101693b3434,0x19901643b3433,0x191015e3b3432,0x18d015b3a3432,0x18501553a3431,0x17d014f3a3430,0x179014c393430,0x171014639342f,0x169014039342e,0x165013c38342e,0x15d013538342d,0x15b013338332d,0x155012f38342c,0x150012b37342c,0x146012237332b,0x13e011c37332a,0x1360115373329,0x1280109363328,0x11f0102363327,0x11700fb363326,0x10e00f4363325,0x10500ec363324,0xfc00e4363323,0xf300dd363322,0xf100db363222,0xe900d4363321,0xe300ce353321,0xdf00cb363220,0xd500c236321f,0xc400b235321e,0xcb00ba36321e,0xc100b136321d,0xb700a836321c,0xac009e36321b,0xa1009436321a,0x960089363219,0x89007e363218,0x7d0072363217,0x6f0065363216,0x7a0071373116,0x6d0064373115,0x5e0056373114,0x4d0045373113,0x380031373112,0x4e0047383112,0x3a0034383111,0x1b0016383110,0x38310f,0x39310e]
  | 20 => #[0x39310d,0x39310c,0x39310b,0x3a300b,0x3a310a,0x3b3009,0x3b3008,0x3b3007,0x3c3006,0x3c3005,0x3d3004,0x3d3003,0x3e3002,0x3e3001,0x3f2c00,0x402c00,0xf000f402b01,0x390039412b02,0x3f003f412b03,0x560056422b04,0x5c005b422b05,0x6f006e432b06,0x750073432b07,0x850083442b08,0x8b0088442b09,0x9a0097452b0a,0xa800a4462b0b,0xa700a4462a0b,0xad00a9462a0c,0xba00b5472a0d,0xc000ba472a0e,0xcc00c6482a0f,0xd200cb482a10,0xd800d1492a10,0xde00d6492a11,0xe900e04a2a12,0xf500eb4b2a13,0xf400ea4b2913,0xfa00ef4b2a14,0x10500f94c2a15,0x10a00fd4c2916,0x10f01014d2916,0x11501064d2917,0x11f010f4e2918,0x12501134e2919,0x12901184f2919,0x12f011c4f291a,0x139012450291b,0x143012d51291c,0x149013151291d,0x14d013452291d,0x151013752281e,0x155013b53281e,0x15b013f53281f,0x1640146542820,0x16a014a542821,0x16e014d552821,0x1730150552822,0x1770154562822,0x17c0157562823,0x185015e572824,0x184015c572724,0x18f0164582825,0x1940167582826]
  | 21 => #[0x1960168592726,0x19c016b592727,0x19f016d5a2727,0x1a501705a2728,0x1ae01765b2729,0x1b6017b5c272a,0x1bc017d5c272b,0x1bf017f5d272b,0x1c401825d272c,0x1c701845e272c,0x1cd01865e272d,0x1cc01825e262d,0x1ce01845f262d,0x1d401865f262e,0x1dc018a60262f,0x1e5018d612630,0x1ed0190622631,0x1f30192622632,0x1f4018e632532,0x1f9018f632533,0x2010191642534,0x2090193652535,0x20f0193652536,0x2110194662536,0x215018e662437,0x2190195672537,0x21f0196672538,0x21d018f672438,0x21f0190682438,0x2250190682439,0x22a019068243a,0x22d019069243a,0x232019169243b,0x23201896a233b,0x23701896a233c,0x23d01896a233d,0x23f01896b233d,0x24201816b223e,0x24701826b223f,0x24401796b213f,0x24201796a213f,0x23f01716a203f,0x23d017169203f,0x238017169203e,0x236017168203e,0x2330168681f3e,0x2310168671f3e,0x22c0168671f3d,0x22a0168661f3d,0x2270168651f3d,0x2220168651f3c,0x21f0160651e3c,0x21d0160641e3c,0x2180160641e3b,0x215015f631e3b,0x20e015f621e3a,0x20b015f611e3a,0x206015f611e39,0x2030157611d39,0x2010156601d39,0x1fc0156601d38,0x1f901565f1d38,0x1f401565f1d37,0x1f101565e1d37]
  | 22 => #[0x1ec01565e1d36,0x1e901555d1d36,0x1e401555d1d35,0x1df014d5c1c35,0x1dc014c5b1c35,0x1d7014c5b1c34,0x1cf014b5a1c33,0x1c7014a591c32,0x1be0149581c31,0x1b70141581b30,0x1b40140571b30,0x1ab013e561b2f,0x1a6013e561b2e,0x1a3013d551b2e,0x19e013c551b2d,0x19a013a541b2d,0x1950139541b2c,0x1920138531b2c,0x18c0136531b2b,0x18a0130531a2b,0x182012e521a2a,0x179012a511a29,0x1730129511a28,0x1700127501a28,0x16a0125501a27,0x16701234f1a27,0x16101214f1a26,0x15d011e4e1a26,0x158011c4e1a25,0x15101164e1924,0x14d01134d1924,0x14701114d1923,0x143010d4c1923,0x13e010b4c1922,0x13401054b1921,0x12f01024b1920,0x12500fc4a191f,0x11f00f94a191e,0x11900f249181e,0x11300ef49181d,0x10e00ec49181c,0x10300e448181b,0xfe00e148181a,0xf900dc47181a,0xf300d8471819,0xe800d0461818,0xe200cc461817,0xdc00c8461816,0xdb00c6461716,0xcf00bc451715,0xc900b8451714,0xbd00ad441713,0xb700a9441712,0xb100a4441711,0xa9009c431611,0xa30098431710,0x9d009343170f,0x9d009243160f,0x8e008542160e,0x87008042160d,0x81007a42160c,0x7b007542160b,0x70006a41160b,0x69006441160a]
  | 23 => #[0x62005e411609,0x62005e411509,0x5b0058411508,0x550052411507,0x3b0039401506,0x330032401505,0x2a0029401504,0x210021401503,0x170017401502,0xd000d401501,0xd000d401401,0x401400,0x3f1400,0x3f1401,0x3f1402,0x3f1403,0x3f1404,0x3f1405,0x1600143f1306,0x2700243f1307,0x3300303f1308,0x3e003a3f1309,0x4700423f130a,0x51004b3f130b,0x5000493f120b,0x5900523f130c,0x62005a3f130d,0x6100583f120d,0x69005f3f120e,0x7000663f120f,0x78006c3f1210,0x8000723f1211,0x8700783f1212,0x8e007d3f1213,0x970084401113,0x9d0089401114,0xa4008e401115,0xaa0092401116,0xb10097401117,0xbe00a1411118,0xc500a5411119,0xcb00a841111a,0xcf00a741101b,0xdb00af42101c,0xe100b242101d,0xe600b442101e,0xf200bb43101f,0xf500b6430f20,0xf700bd431020,0x10200c2441021,0x10500bc440f22,0x10b00bd440f23,0x10f00bf450f23,0x11500c0450f24,0x11f00c3460f25,0x12400c3460f26,0x12500ba470e26,0x12a00bb470e27,0x12f00bb470e28,0x13400bb480e28,0x13900bb480e29,0x14200bc490e2a,0x14600bc490e2b,0x14f00bc4a0e2c]
  | 24 => #[0x15400b94b0d2d,0x15800b94b0d2e,0x15c00c24c0d2e,0x16100c24c0d2f,0x16900ca4d0d30,0x16800d14e0c30,0x17100d14e0d31,0x17300d94f0c32,0x17800d94f0c33,0x17b00e0500c33,0x18200e7510c34,0x18600e7510c35,0x18900ed520c35,0x18400ed520b35,0x18a00f4530b36,0x18d00fa540b36,0x19100fa540b37,0x1940100550b37,0x1970100550b38,0x19a0106560b38,0x19e0106560b39,0x199010c570a39,0x19f0112580a3a,0x1a40118590a3b,0x19e011d5a093b,0x1a7011d5a0a3b,0x1ac01235b0a3c,0x1a301235b093c,0x1a501285c093c,0x1a801285c093d,0x1aa012d5d093d,0x1ac01325e093d,0x1a001325e083d,0x1a201325e083e,0x1a401385f083e,0x1a6013d60083e,0x197013d60073e,0x1a9014161083f,0x19a014161073f,0x19c014662073f,0x19d014b63073f,0x189014b63063f,0x18a015064063f,0x18b015465063f,0x171015966053f,0x171015966053e,0x159015966043e,0x159015966043d,0x15e015e67043d,0x15e015e67043c,0x15e015e67033b,0x159015966033b,0x159015966033a,0x1590159660239,0x1590159660339,0x1590159660238,0x1540154650238,0x1540154650237,0x1540154650236,0x1540154650135,0x1500150640135,0x1500150640134,0x14b014b630133,0x14b014b630032]
  | 25 => #[0x14b014b630132,0x1460146620132,0x1460146620031,0x1460146620030,0x1410141610030,0x141014161002f,0x13d013d60002f,0x13d013d60002e,0x13d013d60002d,0x13801385f002d,0x13801385f002c,0x13201325e002b,0x12d012d5d002a,0x12d012d5d0029,0x12801285c0029,0x12801285c0028,0x12801285c0027,0x12301235b0027,0x12301235b0026,0x11d011d5a0026,0x11d011d5a0025,0x1180118590024,0x1120112580023,0x1120112580022,0x10c010c570021,0x1060106560020,0x100010055001f,0x100010055001e,0xfa00fa54001d,0xf400f453001c,0xf400f453001b,0xed00ed52001b,0xed00ed52001a,0xe700e7510019,0xe700e7510018,0xe000e0500018,0xd900d94f0017,0xd900d94f0016,0xd100d14e0015,0xd100d14e0014,0xca00ca4d0014,0xca00ca4d0013,0xc200c24c0012,0xb900b94b0011,0xb100b14a0010,0xa800a849000e,0x9e009e48000d,0x3e0101,0x3d0103,0x3c0103,0x3c0104,0x3b0105,0x3a0106,0x3a0107,0x390108,0x390208,0x390209,0x38020a,0x38020b,0x37020c,0x36020d,0x36030e,0x35030f,0x350210]
  | 26 => #[0x350310,0x340311,0x340312,0x330312,0x330313,0x330314,0x320315,0x320415,0x320416,0x310417,0x310418,0x310419,0x300419,0x30041a,0x30041b,0x30041c,0x2f041c,0x2f051d,0x2f051e,0x2e051f,0x2e0520,0x2e0521,0x2e0622,0x2e0623,0x2d0624,0x2d0625,0x2d0626,0x2d0627,0x2d0628,0x32000c2d0728,0x4600152d0729,0x56001d2d072a,0x6300242d072b,0x6f002a2d072c,0x87003a2d082d,0x8400342d072e,0x91003f2d082e,0x9a00432d082f,0xa300472d0830,0xab004a2d0831,0xb3004e2e0831,0xc5005c2e0932,0xcc005f2e0933,0xd400612e0934,0xda00642f0934,0xe100662f0935,0xea00712f0a35,0xf100732f0a36,0xee006b300936,0xf70076300a36,0xfd0077300a37,0x109007b310a38,0x10f007c310a39,0x11d0089320b39,0x123008a320b3a,0x128008c330b3a,0x12e008d330b3b,0x132008e340b3b,0x13c0090350b3c,0x144009b350c3c,0x148009d360c3c,0x14e009d360c3d,0x152009e370c3d,0x156009f380c3d]
  | 27 => #[0x16300ab380d3e,0x15f00a0390c3e,0x16600ac390d3e,0x16a00ac3a0d3e,0x16e00ad3b0d3e,0x17300ad3b0d3f,0x17700ae3c0d3f,0x17e00b93c0e3f,0x18100ba3d0e3f,0x18500ba3e0e3f,0x18800bb3f0e3f,0x18c00bb400e3f,0x19200c6400f3f,0x19500c7410f3f,0x19800c7420f3f,0x19b00c7430f3f,0x1a400d244103f,0x19f00d244103e,0x19900c7440f3e,0x1a200d345103e,0x1a400d346103e,0x1a200d347103d,0x1a800de47113d,0x1aa00de48113d,0x1a500de48113c,0x1a800de49113c,0x1ab00de4a113c,0x1a600de4a113b,0x1a900de4b113b,0x1ae00e94b123b,0x1a900e94b123a,0x1ac00e94c123a,0x1a700e94c1239,0x1a900e94d1239,0x1a400e94d1238,0x1a800f44d1338,0x1a200ea4e1237,0x1a600f44e1337,0x1a100f44e1336,0x1a400f44f1336,0x19f00f44f1335,0x19a00f44f1334,0x19e00ff4f1434,0x19c00ff501433,0x19600ff501432,0x19100ff501431,0x18f00ff511430,0x18a00ff51142f,0x18d010951152f,0x188010851152e,0x183010851152d,0x17e010851152c,0x179010851152b,0x173010751152a,0x171010f511629,0x16b010f511628,0x166010e511627,0x161010e511626,0x158010b501625,0x15c010d511625,0x15a0112501725,0x1550110501724,0x14e0109501623,0x150010f501723]
  | 28 => #[0x14b010e501722,0x146010c501721,0x13d01084f1720,0x13701064f171f,0x13401084f181e,0x12a01024e181d,0x12501004e181c,0x12000fd4e181b,0x11b00fb4e181a,0x11600f74d181a,0x11100f44d1819,0x10c00f14d1818,0x10200ea4c1817,0x10300ec4c1917,0xfe00e94c1916,0xf900e54c1915,0xf400e04b1915,0xef00dd4b1914,0xe400d44a1913,0xdf00d14a1912,0xda00cd4a1911,0xcf00c4491910,0xca00c049190f,0xcb00c1491a0f,0xbf00b7481a0e,0xb300ac471a0d,0xae00a8471a0c,0xa2009c461a0b,0x9d0098461a0a,0x8f008b451a09,0x8b0087451a08,0x7c0079441a07,0x7c007a441b07,0x770076441b06,0x670066431b05,0x630062431b04,0x540054421b04,0x50004f421b03,0x3e003d411b03,0x380038411b02,0x380038411b01,0xe000d401b01,0x401b00,0x3f1b00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x3b1c04,0x3b1c05,0x3a1c06,0x3a1c07,0x391c07,0x391d08,0x381d08,0x381d09,0x371d0a,0x361d0b,0x361d0c,0x351d0d,0x341d0e,0x341d0f]
  | 29 => #[0x331d0f,0x331e10,0x321e11,0x311e12,0x301e13,0x301e14,0x2f1e15,0x2e1e16,0x2e1e17,0x2d1e17,0x2d1f17,0x2c1f18,0x2c1f19,0x2b1f1a,0x2a1f1b,0x2a1f1c,0x291f1c,0x291f1d,0x281f1e,0x271f1f,0x27201f,0x272020,0x262020,0x262021,0x252021,0x252022,0x252023,0x242023,0x242024,0x232024,0x232025,0x222025,0x2b0016222126,0x36001e212127,0x540038212128,0x400026202128,0x5b003d202129,0x6200431f212a,0x7700541f212b,0x6900481e212b,0x7d00591e212c,0x7500521d222c,0x8800621d222d,0x8e00661c222e,0x9e00741c222f,0x94006b1b222f,0xa400781b2230,0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xa40078192331,0xb30085192332,0xc20090192333,0xb90089182333,0xc70094182334,0xbf008d172334,0xcd0098172335,0xd3009b162336,0xd700a0162436,0xe400aa162437,0xdd00a4152437,0xe900ae152438,0xf600b7152439,0x10100c015243a]
  | 30 => #[0x10500c515253a,0x10b00c814253b,0x10700c314243b,0x11600d014253c,0x11c00d515253c,0x12700dd15253d,0x12b00e215263d,0x13500e915263e,0x13a00ee16263e,0x14500f516263f,0x14d00fe17273f,0x152010218273f,0x157010619273f,0x15e010e1a283f,0x15b010a1a273f,0x16301121b283f,0x16701161c283f,0x15e010f1c283e,0x16201131d283e,0x16701171e283e,0x16a011b1e293e,0x16e011f1f293e,0x16501181f293d,0x169011c20293d,0x16e012021293d,0x164011a21293c,0x169011e22293c,0x16d012123293c,0x167011f232a3b,0x168011f24293b,0x16b0123242a3b,0x16f0126252a3b,0x1660120252a3a,0x16b0124262a3a,0x162011e262a39,0x1660122272a39,0x1620120282a38,0x15d011d292a37,0x15f0121292b37,0x16401252a2b37,0x15b011e2a2b36,0x15f01222b2b36,0x15b01202c2b35,0x152011a2c2b34,0x157011e2d2b34,0x153011c2e2b33,0x14f011a2f2b32,0x14601142f2b31,0x14d011b302c31,0x1490119312c30,0x1400112312c2f,0x1450117322c2f,0x1410115332c2e,0x139010e332c2d,0x13e0113342c2d,0x135010c342c2c,0x132010b352c2b,0x12f0109362c2a,0x130010b362d2a,0x1280105362d29,0x12d0109372d29,0x1250103372d28,0x1220101382d27,0x11900fb382d26]
  | 31 => #[0x11600f9392d25,0x10e00f2392d24,0x11400f83a2d24,0x10b00f13a2d23,0x10300ea3a2d22,0x10100e93b2d21,0x10200eb3b2e21,0xfa00e43b2e20,0x10000ea3c2e20,0xf800e33c2e1f,0xef00dc3c2e1e,0xee00db3d2e1d,0xe500d43d2e1c,0xdd00cd3d2e1b,0xdc00cd3e2e1a,0xd400c63e2e19,0xcc00bf3e2e18,0xc300b73e2e17,0xcc00c03f2f17,0xc300b93f2f16,0xbb00b13f2f15,0xb300aa3f2f14,0xab00a23f2f13,0xa2009b3f2f12,0xab00a4402f12,0xa3009c402f11,0x9b0095402f10,0x93008d402f0f,0x8b0086402f0e,0x82007e402f0d,0x83007e40300d,0x7a007740300c,0x72006e40300b,0x69006640300a,0x60005e403009,0x570055403008,0x4e004c403007,0x440043403006,0x3b003a403005,0x310030403004,0x260026403003,0x1b001b403002,0xf000f403101,0x403100,0x3f3100,0x3f3101,0x3f3102,0x3e3103,0x3e3104,0x3d3105,0x3d3106,0x3d3107,0x3c3108,0x3c3109,0x3c310a,0x3c320a,0x3b320b,0x1500113b320c,0x3a320d,0x2c00273a320e,0x25002039320f,0x3e0039393210,0x3b0035383211,0x4f0048383212]
  | 32 => #[0x4e0047373213,0x5f0057373214,0x4e0046363214,0x600057363215,0x610058363315,0x620059353316,0x700066353217,0x710067353317,0x730068343318,0x810076343319,0x75006a333319,0x84007733331a,0x86007932331b,0x94008532331c,0x89007b31331c,0x97008731331d,0x9a008a30331e,0xa7009530331f,0x9d008c2f331f,0xa1008f2e3320,0xae009a2e3321,0xb3009f2d3422,0xb600a02c3323,0xb700a22c3423,0xbb00a52b3424,0xc800b02b3425,0xc000a92a3425,0xcc00b32a3426,0xd100b7293427,0xc900af283427,0xd500ba283428,0xda00be273429,0xdf00c126342a,0xe400c525342b,0xe900c924342c,0xeb00cb24352c,0xf000cf23352d,0xee00cc23342d,0xf500d322352e,0xfb00d621352f,0x10000da203530,0x10c00e4203531,0x10600de1f3531,0x10b00e21e3532,0x11100e61d3533,0x11700eb1c3534,0x11100e51b3534,0x11c00ef1b3535,0x11700e91a3535,0x12200f31a3536,0x12500f61a3636,0x11f00f0193636,0x12b00fa193637,0x12500f5183637,0x13100fe183638,0x12b00f9173638,0x1370102173639,0x13100fd163639,0x138010215363a,0x13200fd14363a,0x13e010614363b,0x144010a13363c,0x13d010411373c,0x148010d11373d]
  | 33 => #[0x143010810373d,0x14f011110373e,0x15a011a10373f,0x15d011d10383f,0x151011510383e,0x146010b10383d,0x14b011011383d,0x142010a11393c,0x13f010711383c,0x147010e12393c,0x13b010512393b,0x140010a13393b,0x134010113393a,0x12e00fc143939,0x12200f2143938,0x12800f7153938,0x11c00ed153937,0x11500e9163936,0x10900de163935,0x10f00e4173935,0x10200d9173934,0x10800df183934,0xfc00d4183933,0xfe00d7183a33,0xf800d2193a32,0xf500d0193932,0xea00c7193a31,0xf100cd1a3a31,0xe400c21a3a30,0xeb00c81b3a30,0xdd00bd1b3a2f,0xd700b81c3a2e,0xd100b21d3a2d,0xca00ad1e3a2c,0xd200b51f3a2c,0xc400a81f3a2b,0xbe00a3203a2a,0xaf0096203a29,0xb8009e213a29,0xa90091213a28,0xb10099223a28,0xa2008b223a27,0xab0094233a27,0x9c0086233a26,0xa50090243a26,0x960081243a25,0xa0008b253a25,0x8f007c253a24,0x9a0086263a24,0x890077263a23,0x830072273a22,0x7d006d283a21,0x780068293a20,0x640055293a1f,0x7200632a3a1f,0x6000522a3b1e,0x6e00602b3b1e,0x57004a2b3a1d,0x5400472c3b1c,0x4e00422d3b1b,0x3c002a2d3b1a,0x48003d2e3b1a,0x3800282e3b19,0x4200392f3b19]
  | 34 => #[0x3400252f3b18,0x300022303b17,0x2b001e313b16,0x27001b313b15,0x27001b323b15,0x220018323b14,0x220018333b14,0x1c0014333b13,0x170010343b12,0x11000c353b11,0xb0007353b10,0x40003363b0f,0x373b0e,0x373b0d,0x383b0c,0x393b0b,0x393b0a,0x3a3b09,0x3a3b08,0x3b3b08,0x3b3b07,0x3c3b06,0x3c3b05,0x3d3b04,0x3d3b03,0x3e3b02,0x3f3b01,0x3a003a413c02,0x400040413c03,0x480047413b04,0x4f004f413c05,0x650064423c06,0x650064423b06,0x6c006b423c07,0x740072423c08,0x850083433c09,0x8c008a433c0a,0x940091433c0b,0x9b0098433c0c,0xa2009e433c0d,0xaa00a5433c0e,0xb800b3443c0f,0xbf00ba443c10,0xc700c1443c11,0xce00c7443c12,0xd500ce443c13,0xdd00d5443c14,0xe400db443c15,0xeb00e2443c16,0xf300e8443c17,0xfa00ef443c18,0x10100f5443c19,0x10900fc443c1a,0x1100102443c1b,0x1180109443c1c,0x11f010f443c1d,0x1260115443c1e,0x12e011c443c1f,0x1350122443c20,0x1380124433c21,0x140012a433c22,0x1470131433c23,0x14f0137433c24,0x14b0133423c24]
  | 35 => #[0x1520139423c25,0x15a013f423c26,0x1620146423c27,0x1660148413c28,0x16d014e413c29,0x13401081d3b35,0x12900ff1d3b34,0x11d00f51d3b33,0x11200ec1d3b32,0x10c00e71e3b31,0x10000dd1e3b30,0xf400d21e3b2f,0xe700c71e3b2e,0xee00ce1f3b2e,0xe100c31f3b2d,0xd400b71f3b2c,0xdb00be203b2c,0xce00b2203b2b,0xc000a6203b2a,0xc800ad213b2a,0xba00a1213b29,0xab0093213b28,0xb3009c223b28,0xa4008e223b27,0x94007f223b26,0x9e0089233b26,0x8d0079233b25,0x870073243b24,0x740062243b23,0x80006e253b23,0x6c005b253b22,0x650055263b21,0x50003d263b20,0x5d004e273b20,0x4d0037273b1f,0x560048283b1f,0x4a0034283b1e,0x470032293b1d,0x430030293b1c,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282c3b19,0x3400252c3b18,0x2e00202c3a18,0x3000222d3b17,0x3000222e3b17,0x25001a2e3a16,0x2000172e3a15,0x2000172f3a15,0x1b0013303a14,0x16000f303a13,0x11000b313a12,0xb0007323a11,0x40003323a10,0x333a0f,0x343a0f,0x343a0e,0x343a0d,0x353a0d,0x363a0c,0x363a0b,0x373a0a,0x383a09]
  | 36 => #[0x383a08,0x393a07,0x3a3a07,0x3a3a06,0x3a3a05,0x3b3a05,0x3c3a04,0x3c3a03,0x3d3a02,0x3e3a00,0x380038413901,0x520052423a03,0x520052423903,0x580057423904,0x6b006a433905,0x770076443905,0x7c007b443906,0x8b008a453907,0x91008f453908,0x9f009d463909,0xad00ab47390a,0xb300b047390b,0xba00b748390b,0xc000bc48390c,0xcc00c849390d,0xd200cd49390e,0xd800d44a390e,0xde00d94a390f,0xea00e44b3910,0xef00e94b3911,0xf500ee4c3911,0xfb00f44c3912,0x10100f94c3913,0x10600fe4d3913,0x10c01034d3914,0x117010d4e3915,0x12101174f3916,0x12101164f3816,0x127011c4f3917,0x1310125503918,0x1370129503819,0x141013251381a,0x147013751381b,0x14b013b52381b,0x151014052381c,0x157014552381d,0x161014e53381e,0x167015253381f,0x16b015654381f,0x171015b543820,0x17b0163553821,0x1810168553822,0x187016c553823,0x18b0170563823,0x1910174563824,0x1970179563825,0x1a10180573826,0x1a70185573827,0x1a60184573727,0x1ad0189573828,0x1b0018c583828,0x1b6018f583729,0x1bc019358372a,0x1c2019858372b]
  | 37 => #[0x1c5019a59372b,0x1cc019f59372c,0x1d201a359372d,0x1d901a759372e,0x1df01ab59372f,0x1e801b15a3730,0x1ef01b55a3731,0x1f501b95a3732,0x1fc01bd5a3733,0x20201c05a3734,0x20101be5a3634,0x20801c25a3635,0x20e01c55a3636,0x20c01c3593636,0x21501c85a3637,0x21201c6593637,0x21901ca593638,0x22001cd593639,0x22601d059363a,0x22401cf58363a,0x22a01d258363b,0x22801d057363b,0x22601cd57353b,0x22d01d057353c,0x23201d156353d,0x22f01cf55353d,0x23601d255353e,0x23401d154353e,0x23101cf53353e,0x23401cd52343f,0x23601d052353f,0x23101cb51343f,0x22f01c950343f,0x22c01c84f343f,0x22a01c64e343f,0x22701c44d343f,0x22501c24c343f,0x22301bf4c333f,0x22201c04b343f,0x21a01ba4b333e,0x21701b84a333e,0x21401b649333e,0x21201b448333e,0x20801ae47333d,0x20501ac46333d,0x1fb01a645333c,0x1fa01a345323c,0x1f901a444333c,0x1ed019b43323b,0x1ea019942323b,0x1e3019542323a,0x1e0019241323a,0x1d8018e413239,0x1d5018c403239,0x1ca01843f3238,0x1bf017d3e3237,0x1b601753e3136,0x1b301723d3136,0x1ab016d3d3135,0x1a7016a3c3135,0x1a001653c3134,0x19c01623b3134,0x194015d3b3133,0x18d01573b3132]
  | 38 => #[0x18901543a3132,0x181014e3a3131,0x17901493a3130,0x1730143393030,0x1750145393130,0x16d013f39312f,0x16b013d39302f,0x163013739302e,0x15f013338302e,0x157012d38302d,0x14f012738302c,0x14a012337302c,0x142011c37302b,0x13a011637302a,0x131010f373029,0x1240104363028,0x11b00fd363027,0x11100f4362f26,0x10800ed362f25,0xff00e5362f24,0xf600de362f23,0xed00d6362f22,0xe400ce362f21,0xdd00c8352f21,0xdb00c6362f20,0xd100be362f1f,0xc000ae352f1e,0xc700b5362f1e,0xbc00ab362e1d,0xb200a2362e1c,0xa70098362e1b,0x9c008e362e1a,0x910084362e19,0x840079362e18,0x78006d362e17,0x69005f362e16,0x77006d372e16,0x690060372e15,0x5a0051372e14,0x480041372e13,0x47003f372d13,0x2f0029372d12,0x480041382d12,0x33002d382d11,0x90005382d10,0x382d0f,0x392d0e,0x392d0d,0x392d0c,0x392d0b,0x3a2d0b,0x3a2d0a,0x3b2d09,0x3b2c08,0x3b2c07,0x3c2c06,0x3c2c05,0x3d2c04,0x3d2c03,0x3e2c02,0x3e2c01,0x380038412f01,0x510051422f03,0x80007f442f07]
  | 39 => #[0x950093452f09,0xa300a0462f0a,0xb600b2472e0c,0xc800c3482e0e,0xd400ce492e0f,0xe000d94a2e10,0xe600de4a2e11,0xf100e84b2e12,0xfc00f24c2e13,0x10200f74c2e14,0x10c01014d2e15,0x11201064d2e16,0x116010a4e2d16,0x11c010e4e2d17,0x12601174f2d18,0x1300120502d19,0x13a0129512d1a,0x140012d512d1b,0x14a0135522d1c,0x154013d532d1d,0x15d0145542d1e,0x1630149542d1f,0x16c0151552d20,0x16c014f552c20,0x1750157562c21,0x17e015e572c22,0x1840162572c23,0x18d0169582c24,0x196016f592c25,0x19f01765a2c26,0x1a8017c5b2c27,0x1ae017f5b2c28,0x1b701855c2c29,0x1b501835c2b29,0x1be01885d2b2a,0x1de019a602b2e,0x1e6019f612b2f,0x1ef01a3622b30,0x1ee019f622a30,0x20401a8642a33,0x20c01ab652a34,0x24001ac69283c,0x24601a76a273d,0x24b01a76a273e,0x25101a76a273f,0x24d01a069263f,0x24a019f68263f,0x248019868253f,0x246019867253f,0x23e019766253e,0x239019065243e,0x23c019765253e,0x237019064243e,0x231018f64243d,0x22f018f63243d,0x227018e62243c,0x225018d61243c,0x21f018d61243b,0x21d018661233b,0x21a018660233b,0x215018560233a,0x21201845f233a,0x20a01835e2339,0x20801825d2339]
  | 40 => #[0x20201815d2338,0x1fd017a5c2238,0x1f801795c2237,0x1f501785b2237,0x1ed01765a2236,0x1e701755a2235,0x1e40174592235,0x1e10173582235,0x1dc0172582234,0x1da016c582134,0x1d10169572133,0x1c80166562132,0x1c00163552131,0x1b70160542130,0x1ae015c53212f,0x1ac015753202f,0x1a3015352202e,0x19d015152202d,0x19a014f51202d,0x194014d51202c,0x191014a50202c,0x18b014850202b,0x18201434f202a,0x179013d4e2029,0x177013a4e1f29,0x17101374e1f28,0x16e01344d1f28,0x16801314d1f27,0x15e012b4c1f26,0x15401254b1f25,0x14e01214b1f24,0x144011b4a1f23,0x13d01144a1e22,0x1390111491e22,0x133010d491e21,0x12d0109491e20,0x1280105481e20,0x1220101481e1f,0x11800f9471e1e,0x11200f5471e1d,0x10700ec461e1c,0x10000e8461e1b,0xff00e6461d1b,0xf900e2461d1a,0xf400dd451d1a,0xee00d8451d19,0xe200ce441d18,0xdb00c9441d17,0xd500c4441d16,0xc800b9431d15,0xc200b4431d14,0xbb00ae431c13,0xad00a1421c12,0xa6009c421c11,0x9f0096421c10,0x990090421c0f,0x900088411c0f,0x890082411c0e,0x82007b411c0d,0x7b0075411c0c,0x5f005b401b0a,0x570054401b09,0x4f004c401b08,0x470044401b07]
  | 41 => #[0x5e005a40190a,0x66006140190b,0x65006040180b,0x6d006740180c,0x74006d40180d,0x7c007440180e,0x83007a40180f,0x8a0080401810,0x9a008f411811,0xa10094411812,0xa8009a411813,0xa70098411713,0xad009d411714,0xbb00a9421715,0xc200ae421716,0xc800b3421717,0xce00b7421718,0xd300bb431618,0xdb00c1431719,0xe100c543171a,0xe000c343161a,0xeb00cc44161b,0xf100cf44161c,0xf700d344161d,0xfc00d845161d,0x10200db45161e,0x10800de45161f,0x10d00e246161f,0x11100e1461520,0x11700e4461521,0x12100ea471522,0x12700ec471523,0x12b00ef481523,0x13100f1481524,0x13b00f5491525,0x14000f7491526,0x13e00f1491426,0x14700f44a1427,0x14d00f54a1428,0x15100f74b1428,0x15600f84b1429,0x15f00fa4c142a,0x16400fa4c142b,0x16800fb4d142b,0x16d00fc4d142c,0x17100fd4e142c,0x17300f34e132d,0x17c00f44f132e,0x18400f450132f,0x18900f4501330,0x18c00f4511330,0x18900ea511230,0x19500f4521331,0x19600ed521232,0x19900f4531232,0x19e00f4531233,0x1a100fa541233,0x1a600fa541234,0x1a90100551234,0x1ae0100551235,0x1ad0106561135,0x1b10106561136,0x1b4010c571136,0x1bb0112581137]
  | 42 => #[0x1c20118591138,0x1c9011d5a1139,0x1c5011d5a1039,0x1c801235b1039,0x1cc01235b103a,0x1ce01285c103a,0x1d201285c103b,0x1d5012d5d103b,0x1d0012d5d0f3b,0x1d701325e103b,0x1db01325e103c,0x1d601325e0f3c,0x1d801385f0f3c,0x1de013d600f3d,0x1e10141610f3d,0x1db0141610e3d,0x1e00146620e3e,0x1e2014b630e3e,0x1e80150640e3f,0x1e30154650d3f,0x1e50159660d3f,0x1dd0159660c3f,0x1e7015e670d3f,0x1df015e670c3f,0x1e10162680c3f,0x1d80162680b3f,0x1d60162680b3e,0x1d30162680b3d,0x1ca0162680a3d,0x1c70162680a3c,0x1bb016268093b,0x1c50162680a3b,0x1b9016268093a,0x1b7015e67093a,0x1b5015e670939,0x1b3015e670938,0x1a8015e670838,0x1a40159660837,0x1a20159660836,0x19e0154650835,0x18d0150640733,0x14901235b0527,0x1330118590425,0x12e0112580424,0x127010c570422,0x1220106560421,0x1110100550320,0x10a00fa54031e,0x10400f453031d,0xed00ed52021b,0xf600e751031a,0xe400e0500219,0xdf00d94f0218,0xd700d14e0216,0xcf00ca4d0214,0xc200c24c0113,0xb900b94b0112,0xb100b14a0111,0xa800a849010f,0xa800a849000f,0x94009447000c,0x7d007d450009,0x700070440008,0x3b0006]
  | 43 => #[0x3a0008,0x39000a,0x38000c,0x37000d,0x37000e,0x36000f,0x360010,0x350011,0x350012,0x340013,0x340014,0x340015,0x330015,0x330016,0x330017,0x330018,0x320019,0x32001a,0x32001b,0x31001c,0x31001d,0x31001e,0x31001f,0x310020,0x300021,0x300022,0x300023,0x300024,0x300025,0x300026,0x300027,0x300028,0x300129,0x30002a,0x30012a,0x30012b,0x30012c,0x30012d,0x31012d,0x31012e,0x3e000731022e,0x49000931022f,0x52000b310230,0x5b000d310231,0x670010320231,0x6e0011320232,0x8d001f320332,0x930020320333,0x740012320233,0xa10023330334,0xa60024330335,0xad0026340335,0xb20026340336,0xc70034340436,0xd20036350437,0xd70036350438,0xdc0037360438,0xe10037360439,0xe60038370439,0xea003837043a,0x100004638053a,0x104004738053b,0x109004739053b,0x11100473a053c]
  | 44 => #[0x12000553a063c,0x12400553b063c,0x12800553b063d,0x12c00563c063d,0x13000563d063d,0x13300563d063e,0x13700563e063e,0x14400633e073e,0x14800633f073e,0x14c006340073e,0x14f006340073f,0x152006341073f,0x161007142083f,0x155006342073f,0x164007143083f,0x167007144083f,0x16a007d45083f,0x177008946093f,0x17a009447093f,0x17d009e48093f,0x18900a8490a3f,0x18500a8490a3e,0x17c00a849093e,0x18800b14a0a3e,0x18a00b94b0a3e,0x18900c24c0a3d,0x19100c24c0b3d,0x19400ca4d0b3d,0x19000ca4d0b3c,0x19300d14e0b3c,0x19200d94f0b3b,0x19900d94f0c3b,0x19800e0500c3a,0x19700e7510c39,0x19300e7510c38,0x19b00ed520d38,0x19100ed520c37,0x19700ed520d37,0x19300ed520d36,0x19200f4530d35,0x18e00f4530d34,0x19200f4530e34,0x18e00f4530e33,0x18d00fa540e32,0x18900fa540e31,0x18400fa540e30,0x18000fa540e2f,0x18400fa540f2f,0x17f00fa540f2e,0x17b00fa540f2d,0x17700fa540f2c,0x17200fa540f2b,0x17500fa54102b,0x17100fa54102a,0x16e00fa540f2a,0x16900f4531029,0x16c00fa541029,0x16400f4531028,0x16000f4531027,0x15b00f4531026,0x15700f4531025,0x15900f4531125,0x15100ed521124,0x14c00ed521123]
  | 45 => #[0x14800ed521122,0x13f00e7511121,0x13a00e7511120,0x13600e751111f,0x12f00e850121e,0x12a00e850121d,0x12600e750121c,0x11d00e54f121b,0x11800e44f121a,0x10f00e14e1219,0x11000e64e1319,0x10b00e54e1318,0x10100db4d1217,0x10200e04d1317,0xfd00de4d1316,0xf900dc4d1315,0xef00d64c1314,0xe500ce4b1313,0xe000cc4b1312,0xe100ce4b1412,0xd200c34a1410,0xc300b749140e,0xb700ae48140d,0xb300aa48140c,0xa700a047140b,0x960092461509,0x850082451507,0xab0077191e33,0xb90083191e34,0xbf0086181e35,0xcc0090181e36,0xd9009a181e37,0xd10093171e37,0xd60098171f37,0xe200a2171f38,0xee00ab171f39,0xfa00b3171f3a,0x10500bb171f3b,0x10900c017203b,0x11400c817203c,0x11f00cf17203d,0x12400d418203d,0x12800d918213d,0x13200df18213e,0x13800e419213e,0x14100ea19213f,0x14600ee1a213f,0x14a00f31a223f,0x14f00f71b223f,0x15400fb1c223f,0x15800ff1d223f,0x15c01041d233f,0x16001071e233f,0x165010b1f233f,0x169010f20233f,0x165010d21233e,0x168011121243e,0x16c011522243e,0x170011823243e,0x168011323243d,0x16c011624243d,0x170011a25243d,0x168011525243c,0x16f011c26253c]
  | 46 => #[0x170011c27243c,0x173012027253c,0x16a011b27253b,0x16f011e28253b,0x173012229253b,0x16a011d29253a,0x16f01202a253a,0x16b011f2b2539,0x17201262c2639,0x16901212c2638,0x16d01242d2638,0x165011f2d2637,0x16901232e2637,0x16601212f2636,0x16a0125302636,0x1620120302635,0x1600121312734,0x1650125322734,0x15c0120322733,0x1610124332733,0x159011e332732,0x1510119332731,0x155011d342731,0x152011b352730,0x14a011635272f,0x150011d36282f,0x146011536272e,0x14d011b37282e,0x145011637282d,0x142011538282c,0x13a010f38282b,0x13f011339282b,0x137010e39282a,0x134010c3a2829,0x12c01073a2828,0x133010e3b2928,0x12b01083b2927,0x12301023b2926,0x12901073c2926,0x12101013c2925,0x11900fb3c2924,0x11e01003d2924,0x11700fa3d2923,0x10f00f43d2922,0x10d00f33e2921,0x10700ef3e2a20,0xfe00e73e291f,0x10500ee3f2a1f,0xfd00e83f2a1e,0xf600e23f2a1d,0xee00db3f2a1c,0xf400e2402a1c,0xed00db402a1b,0xe500d5402a1a,0xde00cf402a19,0xd600c8402a18,0xcf00c2402a17,0xd000c3402b17,0xd600c9412b17,0xce00c3412b16,0xc700bc412b15,0xbf00b5412b14,0xb800af412b13,0xb000a8412b12]
  | 47 => #[0xa900a1412b11,0xa1009a412b10,0x9a0094412b0f,0x92008d412b0e,0x8a0086412b0d,0x8b0086412c0d,0x83007f412c0c,0x7b0078412c0b,0x730070412c0a,0x6c0069412c09,0x640062412c08,0x5c005a412c07,0x540053412c06,0x4d004c412c05,0x3e2d02,0x3d2d04,0x3c2d07,0x3c2e07,0x3b2e09,0x3b2e0a,0x3a2e0b,0x3a2e0c,0x392e0d,0x392e0e,0x382e0f,0x372e10,0x372e11,0x32002b372e12,0x362f12,0x32002b362f13,0x310029352f14,0x490040352f15,0x310029342f15,0x4a0041342f16,0x4b0041332f17,0x4d0042322f18,0x610055322f19,0x500044312f19,0x630056312f1a,0x660058302f1b,0x770068302f1c,0x6b005d2f301c,0x7c006c2f301d,0x7f006f2e301e,0x8300722d301f,0x8700752c3020,0x9600822c3021,0x9a00852b3022,0x9e00882a3023,0xa3008c293024,0xb00098293025,0xa7008f283025,0xae0095273126,0xbb00a1273127,0xb10097263027,0xc000a5263128,0xb8009d253128,0xc500a8253129,0xbd00a1243129,0xca00ac24312a,0xc200a523312a,0xcf00b023312b,0xc800a922312b,0xd500b422312c]
  | 48 => #[0xcd00ad21312c,0xda00b821312d,0xd300b120312d,0xdf00bc20312e,0xd800b51f312e,0xe500c01f312f,0xe000bc1e322f,0xed00c71e3230,0xf200cb1d3231,0xec00c41c3231,0xf800cf1c3232,0xf200c91b3232,0xfe00d31b3233,0xf800cd1a3233,0x10400d71a3234,0xfe00d1193234,0x10400d6183235,0x11000df183236,0x10a00da173236,0x10c00dd173336,0x11800e7173337,0x11000de163237,0x11300e1163337,0x11900e6153338,0x11f00ea143339,0x12500ef13333a,0x12c00f312333b,0xfd00d5193733,0xf700d01a3732,0xea00c51a3731,0xf300ce1b3831,0xeb00c71c3730,0xed00ca1c3830,0xe700c51d382f,0xda00ba1d382e,0xe100c01e382e,0xd400b51e382d,0xdb00bc1f382d,0xd500b720382c,0xcf00b321382b,0xc200a721382a,0xbc00a2223829,0xc400aa233829,0xb6009d233828,0xb00099243827,0xb900a1253827,0xab0094253826,0xa50090263825,0xae0098273825,0xa0008b273824,0x9c0089283923,0x970085293922,0x950083293822,0x870076293921,0x9200812a3921,0x8d007d2b3920,0x7d006d2b391f,0x7800692c391e,0x8400752d391e,0x7300652d391d,0x6000532d391c,0x6f00622e391c,0x5b004f2e391b,0x57004b2f391a]
  | 49 => #[0x520048303919,0x4e0045313918,0x34002b313917,0x4b0042323917,0x300028323916,0x2c0025333915,0x2a0023343914,0x10000b343913,0xa0007353912,0x40003363911,0x363910,0x373a0f,0x38390d,0x383a0d,0x393a0c,0x3a3a0a,0x3b3a09,0x3c3a07,0x3d3a05,0x3e3a03,0x1c001c403a02,0x570056413a06,0x5f005e413a07,0x7b0079423a09,0x820080423a0a,0x820080423b0a,0x8a0087423b0b,0x91008e423a0c,0x92008f423b0c,0x990096423b0d,0xa1009d423b0e,0xa900a4423b0f,0xb100ab423b10,0xbf00b9433b11,0xc700c0433b12,0xce00c7433b13,0xd600ce433b14,0xdd00d5433b15,0xe500db433b16,0xe700dd423b17,0xef00e3423b18,0xf600ea423b19,0xfe00f1423b1a,0x10500f8423b1b,0x10d00fe423b1c,0x1150105423b1d,0x1180107413b1e,0x11f010d413b1f,0x1270114413b20,0x12f011b413b21,0x12a0116403b21,0x132011d403b22,0x13a0123403b23,0x142012a403b24,0x13d01253f3b24,0x145012c3f3b25,0x14d01323f3b26,0x15001343e3b27,0x158013b3e3b28,0x16001413e3b29,0x15b013d3d3b29,0x16401453d3c2a,0x16801473c3c2b,0x16701453c3b2b]
  | 50 => #[0x16c01493b3c2c,0x17401503b3c2d,0x173014e3b3b2d,0x17801523a3c2e,0x18001593a3c2f,0x17c0155393c2f,0x185015b393c30,0x189015e383c31,0x1910164383c32,0x18d0160373c32,0x1960167373c33,0x1920163363c33,0x19a0169363c34,0x1960166353c34,0x19f016c353c35,0x19b0169343c35,0x1a3016f343c36,0x19f016b333c36,0x1a80172333c37,0x1a4016e323c37,0x1a90171313c38,0x1a5016e303c38,0x1ae0174303c39,0x1aa01712f3c39,0x1b301772f3c3a,0x1af01742e3c3a,0x1b501772d3c3b,0x1b101732c3c3b,0x1ba017a2c3c3c,0x1b601762b3c3c,0x1b201732a3c3c,0x1b80176293c3d,0x1b40173283c3d,0x1bd0179283c3e,0x1ba0176273c3e,0x1b60173263c3e,0x1b20170253c3e,0x1ad0169213c3f,0x1a90166203c3f,0x1a501621f3c3f,0x1a1015f1e3c3f,0x19d015b1d3c3f,0x19301541d3c3e,0x18f01501c3c3e,0x18501491c3c3d,0x18101451b3c3d,0x177013d1b3c3c,0x17201391a3c3c,0x16801311a3c3b,0x15d01281a3c3a,0x15301201a3c39,0x14801171a3c38,0x13d010e1a3c37,0x13101051a3c36,0x12600fb1a3c35,0x11a00f21a3c34,0x12000f71b3c34,0x11400ed1b3c33,0x10800e31b3c32,0xfc00d81b3c31,0x10200de1c3c31,0xf500d31c3c30,0xe900c81c3c2f,0xe200c31d3c2e]
  | 51 => #[0xd500b71d3c2d,0xdc00be1e3c2d,0xce00b21e3c2c,0xc000a51e3c2b,0xc800ad1f3c2b,0xba00a01f3c2a,0xb3009b203c29,0xa4008c203c28,0x9d0087213c27,0x7d006a233c24,0xc600c2483b0d,0xd900d4493b0f,0xe500df4a3b10,0xf000e94b3a11,0x10100f94c3a13,0x11201094d3a15,0x11d01134e3a16,0x12301184e3a17,0x12e01214f3a18,0x13401274f3a19,0x13e0130503a1a,0x1440135503a1b,0x14f013e513a1c,0x1550143513a1d,0x15f014c523a1e,0x1650151523a1f,0x16f0159533a20,0x175015e533a21,0x17c0163533a22,0x17f0167543a22,0x185016b543a23,0x18c0170543a24,0x1950178553a25,0x19c017d553a26,0x1a20182553a27,0x1a90187553a28,0x1ac0189563a28,0x1b2018e563a29,0x1b1018d563929,0x1b90193563a2a,0x1be019656392b,0x1c5019a56392c,0x1c8019d57392c,0x1ce01a157392d,0x1d501a657392e,0x1dc01aa57392f,0x1e201ae573930,0x1e901b2573931,0x1ef01b6573932,0x1f601ba573933,0x1fd01be573934,0x20101c0563935,0x20801c4563936,0x20f01c8563937,0x20d01c6563837,0x21501cc563938,0x21401c9563838,0x21101c7553838,0x21801cb553839,0x21d01cd54383a,0x22401d054383b,0x22101ce53383b,0x22801d253383c,0x22601d052383c]
  | 52 => #[0x22d01d352383d,0x22a01d151383d,0x22f01d350383e,0x22d01d050373e,0x22c01d14f383e,0x22b01ce4f373e,0x22801cc4e373e,0x22801ca4b373f,0x22501c84a373f,0x22301c649373f,0x22001c448373f,0x21e01c247373f,0x21c01bf47363f,0x21901bd46363f,0x21201ba46363e,0x20f01b745363e,0x20d01b544363e,0x20a01b343363e,0x20001ad42363d,0x1fd01ab41363d,0x1fa01a940363d,0x1f301a440363c,0x1f001a23f363c,0x1e5019a3e363b,0x1e301983e353b,0x1e001953d353b,0x1d801903d353a,0x1d5018d3c353a,0x1cd01883c3539,0x1ca01863b3539,0x1c201813b3538,0x1be017d3a3538,0x1b601783a3537,0x1b30175393537,0x1ab0170393536,0x1a7016c383536,0x19f0167383535,0x19d0165383435,0x19b0164373535,0x193015e373534,0x192015b373434,0x18a0156373433,0x1860152363433,0x17d014c363432,0x1750146363431,0x169013c353430,0x160013635342f,0x158012f35342e,0x153012b34342e,0x14b012434342d,0x149012234332d,0x142011d34342c,0x138011534332b,0x133011033332b,0x12a010933332a,0x1210101333329,0x11800fa333328,0x10f00f2333327,0x10600eb333326,0xfc00e3333325,0xf300da333324,0xe900d2333323,0xdf00ca333322,0xde00c8333222]
  | 53 => #[0xd500c1333321,0xc900b6333220,0xbe00ac33321f,0xb300a333321e,0xa8009833321d,0x9c008d33321c,0x9a008c34321b,0x8d008034321a,0x800074343219,0x720067343218,0x600057353216,0x5f0056353116,0x4d0044353115,0x36002e353114,0x36002f363113,0xc0007363112,0x363111,0x373110,0x37310f,0x37310e,0x38310e,0x38310d,0x38310c,0x39300b,0x39310a,0x3a3009,0x3a3008,0x3b3006,0x3c3004,0x3d3002,0x3e3000,0x380038412b01,0x510051422b03,0x7f007e442b07,0x940092452b09,0xa2009f462b0a,0xb500b0472a0c,0xc700c1482a0e,0xd300cc492a0f,0xde00d74a2a10,0xe400dc4a2a11,0xef00e64b2a12,0xf900ef4c2913,0x10000f44c2a14,0x10a00fe4d2a15,0x11401064e2916,0x11a010b4e2917,0x12401134f2918,0x12e011c502919,0x138012451291a,0x13d012851291b,0x147013052291c,0x150013853291d,0x159013e54281e,0x15f014254281f,0x1680149552820,0x1710150562821,0x17a0157572822,0x180015a572823,0x1890161582824,0x188015f582724,0x1920167592825,0x19b016d5a2826,0x19a016a5a2726]
  | 54 => #[0x1a201705b2727,0x1a801735b2728,0x1b101785c2729,0x1b9017d5d272a,0x1d001885f272d,0x1d7018860262e,0x1df018c61262f,0x1e8018f622630,0x1f50193632632,0x1fc0190642533,0x2040192652534,0x230018969233b,0x235018969233c,0x24001816a223e,0x24501816a223f,0x240017969213f,0x23e017968213f,0x23b017168203f,0x239017167203f,0x231017166203e,0x22c0168651f3e,0x22a0168641f3e,0x2250168641f3d,0x2230168631f3d,0x21b0168621f3c,0x218015f621e3c,0x216015f611e3c,0x211015f611e3b,0x20e015f601e3b,0x209015f601e3a,0x206015f5f1e3a,0x1fe015e5e1e39,0x1fc01565e1d39,0x1f901565d1d39,0x1f401565d1d38,0x1f101555c1d38,0x1ec01555c1d37,0x1e901555b1d37,0x1e101545a1d36,0x1dc01545a1d35,0x1d7014b591c35,0x1d4014b581c35,0x1cf014a581c34,0x1c60149571c33,0x1be0148561c32,0x1b50146551c31,0x1ab013d541b30,0x1a2013b531b2f,0x1990138521b2e,0x1940137521b2d,0x1910136511b2d,0x18b0134511b2c,0x1880132501b2c,0x1820131501b2b,0x180012b501a2b,0x17701284f1a2a,0x16e01244e1a29,0x16901224e1a28,0x16501204d1a28,0x15f011e4d1a27,0x15601194c1a26,0x14c01134b1a25,0x145010d4b1924,0x13b01074a1923]
  | 55 => #[0x13501044a1922,0x1310101491922,0x12b00fe491921,0x12600fb491920,0x12100f7481920,0x11b00f448191f,0x11100ed47191e,0x10f00ea47181e,0x10a00e747181d,0xff00df46181c,0xf900db46181b,0xf300d746181a,0xee00d245181a,0xe800ce451819,0xdc00c5441818,0xd600c1441817,0xd000bc441816,0xcf00ba441716,0xc200b0431715,0xbc00ab431714,0xb600a7431713,0xa8009b421712,0xa20095421711,0xa10094421611,0x9b0090421710,0x95008b42170f,0x8b008141160f,0x84007b41160e,0x7d007641160d,0x77007041160c,0x5c005740160a,0x540050401609,0x54004f401509,0x4c0048401508,0x440041401507,0x5a005440130a,0x61005b40130b,0x60005a40120b,0x69006140130c,0x70006740130d,0x6f006640120d,0x76006c40120e,0x7d007240120f,0x840077401210,0x940085411211,0x9a008a411212,0xa1008f411213,0x9f008c411113,0xa50091411114,0xb3009c421115,0xb900a0421116,0xbf00a3421117,0xc500a7421118,0xcc00ac431118,0xd100b0431119,0xd700b343111a,0xe100b644101b,0xe600b844101c,0xec00ba44101d,0xf100be45101d,0xf700c045101e,0xfc00c245101f,0x10100c546101f,0x10400bf460f20]
  | 56 => #[0x10700c6461020,0x10c00c7461021,0x11400c3470f22,0x11900c3470f23,0x11d00c5480f23,0x12200c5480f24,0x12c00c6490f25,0x13100c6490f26,0x12e00bc490e26,0x13700bc4a0e27,0x13c00bc4a0e28,0x14000bc4b0e28,0x14500bc4b0e29,0x14d00c24c0e2a,0x15200c24c0e2b,0x15600ca4d0e2b,0x15a00ca4d0e2c,0x15e00d14e0e2c,0x15f00d14e0d2d,0x16700d94f0d2e,0x16f00e0500d2f,0x17300e0500d30,0x17600e7510d30,0x17200e7510c30,0x17e00ed520d31,0x17d00ed520c32,0x18000f4530c32,0x18400f4530c33,0x18700fa540c33,0x18b00fa540c34,0x18e0100550c34,0x1920100550c35,0x18f0106560b35,0x1930106560b36,0x196010c570b36,0x19c0112580b37,0x1a20118590b38,0x1a8011d5a0b39,0x1a1011d5a0a39,0x1a301235b0a39,0x1a601235b0a3a,0x1a901285c0a3a,0x1ac01285c0a3b,0x1ae012d5d0a3b,0x1a5012d5d093b,0x1b001325e0a3b,0x1b301325e0a3c,0x1a901325e093c,0x1ab01385f093c,0x1b0013d60093d,0x1b2014161093d,0x1a6014161083d,0x1a9014662083e,0x1ab014b63083e,0x19c014b63073e,0x1ae015064083f,0x19e015064073f,0x19f015465073f,0x1a1015966073f,0x18c015966063f,0x18c015e67063f,0x18d016268063f,0x171016268053f,0x171016268053e]
  | 57 => #[0x162016268043e,0x162016268043d,0x162016268043c,0x162016268033b,0x162016268033a,0x15e015e67033a,0x15e015e670239,0x15e015e670339,0x15e015e670238,0x1590159660237,0x1590159660236,0x1500150640133,0x1180118590025,0x1120112580024,0x10c010c570022,0x1060106560021,0x1000100550020,0xfa00fa54001e,0xf400f453001d,0xe700e751001a,0xe000e0500019,0xd900d94f0018,0xd100d14e0016,0xc200c24c0013,0xb900b94b0012,0xb100b14a0011,0x3b0106,0x3a0108,0x3a0208,0x39020a,0x38020c,0x37020d,0x37030e,0x36030f,0x360210,0x360310,0x350311,0x350312,0x340313,0x340314,0x340315,0x330415,0x330416,0x330417,0x330418,0x320419,0x32041a,0x32041b,0x31041c,0x31051d,0x31051e,0x31051f,0x310520,0x300521,0x300622,0x300623,0x300624,0x290008300625,0x3e0011300626,0x4d0019300627,0x5a001f300628,0x69002b300728,0x740030300729,0x7e003530072a]
  | 58 => #[0x88003930072b,0x90003d30072c,0xa4004b30082d,0xac005031082d,0xaa004831072e,0xb4005331082e,0xbb005531082f,0xc20058310830,0xca005a310831,0xd0005d320831,0xe0006a320932,0xe7006b320933,0xf3006f330934,0xf90070330935,0x107007e340a35,0x10d007f340a36,0x1050073340936,0x1180081350a37,0x11e0082350a38,0x1230083360a38,0x1280084360a39,0x1300090360b39,0x1340091370b39,0x13a0091370b3a,0x13e0092380b3a,0x1440093380b3b,0x1480094390b3b,0x15100953a0b3c,0x15900a03a0c3c,0x15d00a13b0c3c,0x16200a13b0c3d,0x16600a23c0c3d,0x16a00a23d0c3d,0x17600ae3d0d3e,0x17900af3e0d3e,0x17200a33e0c3e,0x17d00af3f0d3e,0x18000af400d3e,0x18500af400d3f,0x18800b0410d3f,0x18f00bb410e3f,0x19200bb420e3f,0x19500bc430e3f,0x19800bc440e3f,0x19b00bc450e3f,0x1a400c8460f3f,0x1a700c8470f3f,0x1a900c8480f3f,0x1b200d349103f,0x1ad00d349103e,0x1a800c8490f3e,0x1b000d34a103e,0x1b300d34b103e,0x1b100d34c103d,0x1b600df4c113d,0x1b900df4d113d,0x1b400df4d113c,0x1b700df4e113c,0x1b500df4f113b,0x1b900ea4f123b,0x1b700ea50123a,0x1b500ea511239,0x1b000ea511238,0x1b700f5521338]
  | 59 => #[0x1ae00ed521237,0x1b200f5521337,0x1ad00f5521336,0x1ab00f5531335,0x1a600f5531334,0x1aa00ff531434,0x1a500ff531433,0x1a300ff541432,0x19e00ff541431,0x19900ff541430,0x19400ff54142f,0x197010954152f,0x192010954152e,0x18d010954152d,0x188010954152c,0x183010954152b,0x17e010954152a,0x1780111531629,0x17b0112541629,0x1730111531628,0x16e0111531627,0x1690110531626,0x1640110531625,0x1650117531725,0x15d0114521724,0x156010d521623,0x1580113521723,0x1530112521722,0x14a010f511721,0x145010d511720,0x140010c51171f,0x138010b50181e,0x133010950181d,0x12e010750181c,0x12501014f181b,0x12000fe4f181a,0x11600f84e1819,0x11100f54e1818,0x10700ee4d1817,0x10800f04d1917,0x10300ed4d1916,0xfe00ea4d1915,0xf400e24c1914,0xea00da4b1913,0xe500d64b1912,0xd500ca4a1910,0xc600bd491a0e,0xbb00b3481a0d,0xb600af481a0c,0xaa00a4471a0b,0x980094461a09,0x860083451a07,0xcf009b192334,0xd4009e182335,0xe100a8182336,0xe500ad182436,0xf100b6182437,0xea00b0172437,0xf600ba172438,0x10200c2172439,0x10e00cb17243a,0x11100cf17253a,0x11c00d717253b,0x11900d317243b]
  | 60 => #[0x12700df17253c,0x13200e717253d,0x13700eb18253d,0x13a00ef18263d,0x14400f718263e,0x14900fb19263e,0x153010119263f,0x15801051a263f,0x160010e1b273f,0x16401111c273f,0x16901151d273f,0x170011d1e283f,0x16d01191e273f,0x17401211f283f,0x179012420283f,0x174012221283e,0x178012622283e,0x17b012922293e,0x17f012d23293e,0x176012723293d,0x17a012b24293d,0x17f012e25293d,0x176012925293c,0x17a012c26293c,0x17e013027293c,0x178012e272a3b,0x17c0131282a3b,0x179012e28293b,0x1800135292a3b,0x177012f292a3a,0x17c01332a2a3a,0x17701312b2a39,0x17b01342c2a39,0x173012f2c2a38,0x17701322d2a38,0x16f012d2d2a37,0x17101302d2b37,0x17501342e2b37,0x17101322f2b36,0x1750135302b36,0x16d0130302b35,0x169012e312b34,0x16d0132322b34,0x165012c322b33,0x1690130332b33,0x161012a332b32,0x1590124332b31,0x15f012b342c31,0x15b0129352c30,0x1530123352c2f,0x1580127362c2f,0x14f0122362c2e,0x1540126372c2e,0x14c0120372c2d,0x149011e382c2c,0x1410118382c2b,0x145011d392c2b,0x13d0117392c2a,0x13f0119392d2a,0x13c01173a2d29,0x13401113a2d28,0x13901163b2d28,0x13101103b2d27,0x129010a3b2d26]
  | 61 => #[0x12e010e3c2d26,0x12601083c2d25,0x11e01023c2d24,0x12401073d2d24,0x11c01013d2d23,0x11400fb3d2d22,0x11200fa3e2d21,0x11300fb3e2e21,0x10b00f53e2e20,0x10300ee3e2e1f,0x10900f43f2e1f,0x10200ee3f2e1e,0xfa00e73f2e1d,0xf200e13f2e1c,0xf800e7402e1c,0xf100e0402e1b,0xe900da402e1a,0xe100d3402e19,0xda00cd402e18,0xd200c6402e17,0xd300c7402f17,0xd900cd412f17,0xd100c6412f16,0xca00c0412f15,0xc200b9412f14,0xba00b2412f13,0xb300ab412f12,0xab00a4412f11,0xa3009d412f10,0x9c0096412f0f,0x94008f412f0e,0x8c0088412f0d,0x8c008841300d,0x85008141300c,0x7d007941300b,0x75007241300a,0x6d006a413009,0x650063413008,0x5d005c413007,0x550054413006,0x4e004d413005,0x3e3102,0x3d3104,0x3c3107,0x3b3109,0x3b310a,0x3b320a,0x3a320b,0x3a320c,0x39320d,0x39320e,0x38320f,0x373210,0x180013373211,0x390033373212,0x13000d363212,0x380031363213,0x380030353214,0x4e0046353215,0x3b0033343315,0x510048343316,0x510047333217,0x530049333317,0x55004b323318]
  | 62 => #[0x68005c323319,0x58004d313319,0x6a005e31331a,0x6e006130331b,0x7e007030331c,0x7100632f331c,0x8100722f331d,0x8500752e331e,0x8900782d331f,0x8d007b2c3320,0x9b00882c3321,0xa1008e2b3422,0xa4008f2a3323,0xa600912a3423,0xaa0095293424,0xb800a1293425,0xaf0098283425,0xb4009c273426,0xc100a8273427,0xb900a0263427,0xc600ac263428,0xbe00a4253428,0xcb00b0253429,0xc400a8243429,0xd000b324342a,0xc900ac23342a,0xd600b723342b,0xce00b022342b,0xdb00bb22342c,0xd600b721352c,0xe300c221352d,0xda00b920342d,0xe800c620352e,0xe100c01f352e,0xee00ca1f352f,0xe700c41e352f,0xf400ce1e3530,0xf900d31d3531,0xf300cd1c3531,0xff00d71c3532,0xf900d11b3532,0x10500db1b3533,0xff00d61a3533,0x10b00e01a3534,0x10500da193534,0x10b00de183535,0x11700e8183536,0x11400e6173636,0x12000f0173637,0x11a00ea163637,0x12000ef153638,0x12700f3143639,0x10400dd193a33,0xfe00d81a3a32,0xfc00d61a3932,0xf800d31b3a31,0xf100cf1c3a30,0xeb00ca1d3a2f,0xde00be1d3a2e,0xe500c51e3a2e,0xd800ba1e3a2d,0xdf00c01f3a2d,0xd900bc203a2c,0xd300b7213a2b]
  | 63 => #[0xc600ab213a2a,0xc000a6223a29,0xc800ae233a29,0xba00a2233a28,0xb4009d243a27,0xbc00a5253a27,0xae0098253a26,0xa90094263a25,0xb2009c273a25,0xa3008f273a24,0x9e008b283a23,0x990087293a22,0x890078293a21,0x9400832a3a21,0x8f007e2b3a20,0x7f006f2b3a1f,0x7b006d2c3b1e,0x8700792d3b1e,0x7500672d3a1d,0x6400582d3b1c,0x7200652e3b1c,0x5f00532e3b1b,0x5a00502f3b1a,0x56004c303b19,0x520049313b18,0x390030313b17,0x4f0046323b17,0x35002d323b16,0x31002a333b15,0x2f0028343b14,0x1c0014343b13,0x170010353b12,0x11000c363b11,0xb0007363b10,0x40003373b0f,0x383b0d,0x393b0c,0x3a3b0a,0x3b3b09,0x3c3b07,0x3d3b05,0x3e3b03,0x1c001c403c02,0x570056413c06,0x570056413b06,0x60005e413c07,0x7b0079423c09,0x830080423c0a,0x8a0088423c0b,0x92008f423c0c,0x9a0096423c0d,0xa2009d423c0e,0xa900a5423c0f,0xb100ac423c10,0xc000ba433c11,0xc700c1433c12,0xcf00c8433c13,0xd600cf433c14,0xde00d5433c15,0xe600dc433c16,0xe700dd423c17,0xef00e4423c18,0xf700eb423c19,0xff00f2423c1a]
  | 64 => #[0x10600f8423c1b,0x10e00ff423c1c,0x1150106423c1d,0x1180108413c1e,0x120010e413c1f,0x1280115413c20,0x130011c413c21,0x12b0117403c21,0x133011e403c22,0x13b0124403c23,0x143012b403c24,0x13e01263f3c24,0x146012d3f3c25,0x14e01333f3c26,0x15101363e3c27,0x159013c3e3c28,0x16101423e3c29,0x15c013e3d3c29,0x12400f91a3b35,0x11e00f51b3b34,0x11200eb1b3b33,0x10600e01b3b32,0xfa00d61b3b31,0x10000dc1c3b31,0xf300d11c3b30,0xe700c61c3b2f,0xe000c11d3b2e,0xd300b51d3b2d,0xda00bc1e3b2d,0xcc00b01e3b2c,0xbe00a31e3b2b,0xc600ab1f3b2b,0xb8009e1f3b2a,0xb10098203b29,0xa1008a203b28,0x9b0084213b27,0x7b0068233b24,0xc600c248390d,0xd800d349390f,0xe400de4a3910,0x11201084d3915,0x11d01124e3916,0x11c01114e3816,0x12301174e3917,0x12d01214f3918,0x13301254f3819,0x13d012e50381a,0x143013350381b,0x14d013c51381c,0x153014151381d,0x15d014a52381e,0x164014f52381f,0x16e0157533820,0x174015c533821,0x17a0161533822,0x17e0164543822,0x1840169543823,0x18a016e543824,0x1940176553825,0x19a017a553826,0x1a0017f553827,0x1a0017e553727,0x1a70184553828,0x1aa0187563828]
  | 65 => #[0x1b00189563729,0x1b6018e56372a,0x1bc019256372b,0x1c3019756372c,0x1c6019957372c,0x1cc019e57372d,0x1d301a257372e,0x1d901a657372f,0x1e001aa573730,0x1e601ae573731,0x1ed01b2573732,0x1f401b6573733,0x1fa01ba573734,0x1f901b7573634,0x1fd01b9563635,0x20401bd563636,0x20a01c0563637,0x21101c4563638,0x20f01c2553638,0x21501c5553639,0x21a01c754363a,0x22101ca54363b,0x21e01c853363b,0x21c01c553353b,0x22301c953353c,0x22101c752353c,0x22801ca52353d,0x22501c851353d,0x22a01ca50353e,0x22701c84f353e,0x22501c64e353e,0x22901c74d353f,0x22001bf4a343f,0x21d01bd49343f,0x21b01bb48343f,0x21801b947343f,0x21601b647333f,0x21601b746343f,0x20d01b046333e,0x20a01ae45333e,0x20701ac44333e,0x20501aa43333e,0x1fa01a442333d,0x1f801a241333d,0x1f501a040333d,0x1ed019b40333c,0x1e801963f323c,0x1ea01993f333c,0x1de018f3e323b,0x1da018c3d323b,0x1d301883d323a,0x1cf01853c323a,0x1c801803c3239,0x1c4017d3b3239,0x1bd01793b3238,0x1b901753a3238,0x1b101713a3237,0x1ae016d393237,0x1a40166393136,0x1a00162383136,0x198015d383135,0x195015a373135,0x18d0154373134,0x185014f373133]
  | 66 => #[0x181014b363133,0x1780145363132,0x170013f363131,0x1640135353130,0x1620133353030,0x15b012f35312f,0x15a012d35302f,0x152012735302e,0x14d012234302e,0x144011c34302d,0x13c011534302c,0x133010f34302b,0x12e010a33302b,0x125010333302a,0x11d00fc333029,0x11400f4333028,0x10a00ed333027,0x10000e3332f26,0xf600dc332f25,0xed00d4332f24,0xe300cb332f23,0xd900c3332f22,0xcf00ba332f21,0xc500b1332f20,0xba00a8332f1f,0xaf009e332f1e,0xa20092332e1d,0x960087332e1c,0x940086342e1b,0x88007a342e1a,0x7a006e342e19,0x6c0060342e18,0x6a0060352e17,0x5a0050352e16,0x47003e352e15,0x2e0026352e14,0x300028362e13,0x2d0026362d13,0x362d12,0x362d11,0x372d10,0x372d0f,0x372d0e,0x382d0e,0x382d0d,0x382d0c,0x392d0a,0x3a2d09,0x3a2c08,0x3b2c06,0x3c2c04,0x3d2c02,0x3e2c00]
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
  k < 4277 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 21, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4277) : validPacked i := by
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
  have hh := validCert_4256 ⟨i-4256,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,1408,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x170016001600150015001400130012001100100010000f000e000d000c000b,0x25002400230022002100200020001f001e001d001c001c001b001a00190018,0x33003200310030002f002e002e002e002d002c002b002a0029002800270026,0x3f003f003e003e003d003c003c003b003a0039003800370036003600350034,0x49004800470047004600460046004500450044004300430042004100400040,0x540053005200520051005000500050004f004e004e004e004d004c004b004a,0x5a005a00580059005900580057005700560056005600560056005500540054,0x5c005c005c005c005c005c005b005b005b005a005a005a005a005a005a005a,0x610060005f005f005f005f005f005e005e005e005d005d005d005d005d005d,0x69006800680067006600660066006600650064006400630061006200610061,0x72007200710070006f006f006f006e006d006d006d006c006c006b006a0069,0x7d007d007d007c007c007b007a007900780078007700760075007400740073,0x8a008900890088008700860085008400830082008100800080007f007e007e,0x98009800970096009500940093009200910090008f008e008d008c008b008a,0xa500a400a400a300a200a100a0009f009e009d009c009b009b009a009a0099,0xb000b000af00af00ae00ad00ac00ab00aa00aa00a900a800a800a700a700a6,0xbc00bc00bb00ba00ba00b900b900b800b700b600b600b500b400b300b200b1,0xc800c700c600c600c500c400c300c200c100c000c000c000bf00be00be00bd,0xd300d200d200d100d100d000cf00cf00ce00cd00cc00cb00ca00c900c900c8,0xe100e000df00de00dd00dc00db00da00da00d900d800d800d700d600d500d4,0xeb00ea00ea00e900e800e700e700e600e500e500e400e400e300e200e200e1,0xf500f500f400f400f300f300f200f200f100f100f000ef00ee00ed00ec00ec,0xff00ff00fe00fe00fd00fc00fc00fb00fb00fa00f900f900f800f700f700f6,0x10a010a01090109010801070107010601050104010301030103010201010100,0x113011301120112011101100110010f010e010d010c010c010c010b010b010b,0x11a011a01190119011901180118011801170117011701170116011501140113,0x11f011f011f011f011e011e011e011d011d011c011b011b011b011b011a011a,0x1230123012201220121012101210121012101210121012101200120011f011f,0x12a012a01290129012901290128012701260125012401240124012401240123,0x13201320132013101310130012f012f012e012e012e012d012c012c012b012a,0x13e013d013d013c013b013a013a013901380137013601350134013401330133,0x14b014a014a014901480147014601450144014301430142014101410140013f,0x1550154015301520152015101510150014f014f014e014e014d014c014c014b,0x161016101600160015f015e015d015c015b015b015a01590158015701570156,0x16f016e016d016c016c016b016a016901680167016701660165016401630162,0x17b017a01790178017801770177017701760175017401730172017101710170,0x1860185018501840184018301820182018101800180017f017e017d017d017c,0x192019101900190018f018e018e018d018d018c018b018a0189018801880187,0x19d019d019c019c019b019a019a019901990198019701960195019401940193,0x1a701a601a501a401a401a301a301a201a201a101a101a001a0019f019f019e,0x1b101b001af01af01ae01ad01ad01ac01ac01ab01aa01a901a901a801a801a8,0x1bb01bb01ba01ba01ba01b901b801b701b601b601b601b501b401b201b301b2,0x1c301c301c201c201c101c101c101c001bf01bf01be01be01bd01bd01bc01bb,0x1cd01cc01cb01cb01ca01ca01c901c801c801c701c601c601c601c501c501c4,0x1d601d501d401d401d301d301d301d201d201d201d101d001cf01ce01ce01cd,0x1dd01dd01dd01dc01dc01dc01db01da01d901d801d801d801d701d701d701d6,0x1e701e601e501e401e401e301e301e201e201e201e101e001e001df01de01de,0x1f101f001ef01ef01ee01ee01ed01ec01ec01eb01ea01ea01e901e801e801e8,0x1f901f901f801f701f601f601f601f501f501f401f401f401f301f301f201f1,0x20302030202020202010201020001ff01fe01fd01fc01fc01fb01fb01fa01fa,0x20e020e020d020d020c020b020b020a020a0209020902080207020602050204,0x21c021c021b021a02190218021702160215021402130212021102100210020f,0x229022802270226022502250224022302230222022202210220021f021e021d,0x23702360236023502340233023202310230022f022e022d022c022b022b022a,0x246024502440243024202410240023f023e023d023c023b023a023902390238,0x2530252025202510250024f024e024d024d024c024b024a0249024802480247,0x260025f025f025e025d025c025c025b025a0259025802570256025502550254,0x26f026e026d026c026b026b026a026902680267026602650264026302620261,0x27b027a0279027902780277027602750275027402730272027102700270026f,0x2860285028502850284028402830283028202810280027f027e027d027d027c,0x28d028d028c028c028b028b028b028a028a028a028a02890289028802870287,0x292029202920292029202910290029002900290028e028f028e028e028e028d,0x297029602960296029602960295029502950295029402940294029302930293,0x29d029d029c029b029b029b029a029a029a0299029902990299029802970297,0x2a802a702a602a502a402a302a202a102a102a102a0029f029e029e029e029d,0x2b102b102b102b002b002af02ae02ae02ad02ac02ab02ab02aa02a902a902a8,0x2bb02bb02ba02b902b802b802b802b702b702b602b502b502b402b402b302b2,0x2c602c502c502c402c402c302c302c202c102c002bf02be02be02bd02bc02bc,0x2d202d102d102d002cf02cf02ce02cd02cc02cc02cb02cb02ca02c902c802c7,0x2de02de02dd02dc02db02da02da02d902d802d802d802d702d602d502d402d3,0x2eb02ea02e902e802e702e702e602e502e502e402e302e202e102e002e002df,0x2f702f602f502f402f302f302f202f102f002f002ef02ef02ee02ed02ed02ec,0x3020301030002ff02fe02fd02fd02fc02fc02fb02fa02fa02f902f902f902f8,0x30e030d030c030b030a03090309030803080307030603060305030403040303,0x31b031a0319031803170317031603150314031303130312031103110310030f,0x3260325032503240323032203220321032103200320031f031e031d031c031c,0x32f032f032e032e032d032d032c032c032b032b032a032a0329032903280327,0x339033803370337033603360336033503350334033403330332033103300330,0x34403440344034303430342034103410340033f033e033d033c033b033b033a,0x34e034e034d034d034d034c034b034a034a0349034803470347034603460345,0x3510351035003510351035003500350034f034f034f034f034f034f034f034f,0x351035103510351035103510351035103510351035103510351035103510351,0x356035503550355035503540354035303530353035303530353035303520351,0x35d035c035c035c035b035b035a035a03590358035803580357035703560356,0x3650365036503640363036203620361036003600360035f035f035f035e035d,0x36f036e036e036d036d036c036c036b036b036a036903680368036703660366,0x37e037d037c037b037a03790378037703760375037403730372037103710370,0x38c038b038a038903880388038703860385038403830382038103810380037f,0x39903980398039703960396039503940393039203910390038f038f038e038d,0x3a603a503a503a403a303a203a103a0039f039f039e039d039d039c039b039a,0x3b103b003b003af03ae03ad03ad03ac03ab03ab03ab03aa03a903a803a703a7,0x3be03bd03bd03bc03bb03ba03b903b803b703b603b503b403b403b303b203b2,0x3c803c703c703c603c603c503c403c403c303c203c203c103c003c003bf03bf,0x3d203d103d103d003cf03cf03ce03ce03cd03cc03cc03cb03cb03ca03c903c9,0x3dc03db03db03da03d903d803d803d803d703d603d603d503d503d403d403d3,0x3e503e503e403e403e303e203e203e103e103e003e003e003df03dd03de03dd,0x3ed03ec03ec03eb03eb03ea03ea03ea03e903e903e803e703e703e603e603e6,0x3f703f603f603f503f503f403f303f303f203f203f103f003f003ef03ee03ee,0x3fd03fd03fd03fd03fc03fc03fb03fb03fa03fa03fa03fa03f903f903f803f8,0x403040204020402040104010401040104000400040003ff03ff03fe03fe03fe,0x408040804070406040604060406040504050405040504040404040404030403,0x40c040c040c040b040b040a040a040a04090409040904090408040804080408,0x411041104110410041004100410040f040f040e040e040e040d040d040d040d,0x419041904180417041604160416041504150414041404130413041304120412,0x4250425042404230422042104200420041f041e041d041d041c041b041a041a,0x432043104310430042f042e042d042c042b042a042a04290428042704270426,0x440043f043e043d043c043b043a043904380437043704360435043504340433,0x44d044c044c044b044a04490449044804470446044504440443044204420441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x4680467046604650464046304630462046104600460045f045e045d045c045c,0x4750474047404730473047204710470046f046e046d046c046b046b046a0469,0x48104800480047f047e047d047d047c047b047a047904780478047704770476,0x48d048c048b048a048904880488048704870486048504850484048304820482,0x495049504940494049404930493049204920491049104900490048f048e048d,0x49e049d049c049b049a04990499049904990498049804970497049604960496,0x4a604a504a504a404a404a304a304a304a204a104a104a104a104a004a0049f,0x4ad04ac04ac04ab04ab04aa04a904a804a804a704a704a704a704a604a604a6,0x4b204b104b104b104b004b004b004b004af04af04af04ae04ae04ae04ad04ad,0x4b904b904b904b904b804b804b704b604b604b504b404b404b304b304b304b2,0x4c004c004bf04be04be04bd04bd04bd04bc04bc04bc04bc04bb04bb04ba04ba,0x4c904c804c704c704c604c604c604c604c504c504c404c304c304c204c204c1,0x4d504d504d404d304d204d204d104d004d004cf04ce04cd04cc04cb04ca04c9,0x4e004df04df04df04de04dd04dd04dc04db04da04d904d904d804d704d604d6,0x4eb04ea04ea04e904e804e704e604e504e404e404e404e304e204e204e104e1,0x4f704f604f504f404f304f304f204f204f104f004f004ef04ee04ee04ed04ec,0x504050305020501050004ff04ff04fe04fd04fd04fc04fb04fa04f904f904f8,0x50d050d050c050b050b050a05090508050805070506050605050504]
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

def localPhase1 : Phase := ⟨439,73,1472,64⟩
def refs1 : Array ℕ := #[0x5190518051705170516051505150514051305120512051105100510050f050e,0x5260525052405230523052205210520051f051e051e051d051c051b051a0519,0x5340533053205310530052f052f052e052d052c052b052b052a052905280527,0x54205410540053f053e053d053c053c053b053a053905380537053605360535,0x54e054e054d054d054c054b054a054905480547054605450544054405440543,0x556055505550555055405540554055305530552055105510550054f054f054f,0x560055f055f055f055e055d055d055d055c055b055b055a0559055805570557,0x565056505640564056405640563056305620562056205620562056105600560,0x567056705670567056705670566056605660565056505650565056505650565,0x56c056b056a056a056a056a056a056905690569056805680568056805680568,0x5740573057205710570057005700570056f056e056e056e056d056d056c056c,0x57d057d057c057b057a057a0579057805770577057705760576057505750574,0x587058705870586058605850585058405830583058205810580057f057f057e,0x5940593059205910590058f058e058d058c058b058b058a058a058905880588,0x5a105a105a0059f059e059d059c059b059a0599059805970596059505950594,0x5ad05ac05ac05ab05aa05a905a905a805a705a605a505a405a405a305a305a2,0x5ba05ba05b905b805b705b605b505b405b305b305b205b105b105b005af05ae,0x5c705c705c605c505c505c405c405c305c205c105c005bf05be05bd05bc05bb,0x5d305d205d105d105d005cf05cf05ce05cd05cc05cc05cc05cb05ca05c905c8,0x5df05de05de05dd05dd05dc05db05da05d905d805d705d605d505d405d405d3,0x5eb05ea05e905e905e805e705e705e605e605e505e405e405e305e205e105e0,0x5f605f505f505f405f305f205f205f105f005ef05ee05ee05ed05ec05ec05eb,0x600060005ff05ff05fe05fe05fd05fd05fc05fc05fb05fa05f905f805f705f7,0x60a060a06090609060806070607060606060605060406040603060206020601,0x61506150614061406130612061206110610060f060e060e060e060d060c060b,0x61e061e061d061d061c061b061b061a06190618061706170617061606160616,0x6270627062606250625062406230623062206220622062206210620061f061e,0x62b062b062b062b062a062a062a062a062a0629062806280628062806270627,0x6300630062f062f062e062e062d062d062d062d062d062d062c062c062b062b,0x636063506340634063406340633063306320632063106310631063106310630,0x63d063d063d063c063c063b063a063a06390639063906380637063706370636,0x649064806480647064606450645064406430642064206410640063f063e063e,0x655065406540653065206510650064f064e064d064d064c064b064b064b064a,0x65f065e065d065c065c065b065b065a06590659065806580657065606560655,0x66b066b066a066a066906680667066606650665066406630662066106610660,0x16f016e016d016c016c016b016a0169016801670167066e066d01640164066c,0x67106700179066f066f01770177017701760175017401730172017101710170,0x67d067c067c067b067b067a0679067906780677067606750674067306730672,0x68b068a068906890688068706860685068506840683068206810680067f067e,0x6960696069506950694069306930692069206910690068f068e068d068d068c,0x6a0069f069f069e069e069d069c069b069b069a069a06990699069806980697,0x6a906a906a806a806a706a606a606a506a506a406a306a206a206a106a106a1,0x6b306b306b206b206b206b106b006af06ae06ad06ad06ac06ab06aa06aa06aa,0x6bb06bb06ba06ba06b906b906b906b806b706b706b606b606b506b506b406b3,0x6c506c406c306c306c206c206c106c006c006bf06be06be06be06bd06bd06bc,0x6cd06cc06cb06cb06ca06ca06ca06c906c906c906c806c806c706c706c606c5,0x6d406d406d406d306d306d306d206d106d006cf06cf06cf06ce06ce06ce06cd,0x6de06dd06dc06db06db06da06da06d906d906d906d806d706d706d606d506d5,0x6e806e706e606e606e506e506e406e306e306e206e106e106e006df06df06df,0x6f006f006ef06ee06ed06ed06ed06ec06ec06eb06eb06eb06ea06ea06e906e8,0x6f806f806f706f706f606f606f506f506f406f406f306f306f206f206f106f1,0x7040704070307030702070107010700070006ff06fe06fd06fc06fb06fa06f9,0x71107110710070f070e070d070c070b070a070a070907080707070607060705,0x71d071c071c071b071a071a0719071807180717071607150714071307130712,0x72d072c072b072a0729072807270726072507240723072207210720071f071e,0x73b073a073a0739073807370736073507340733073207310730072f072f072e,0x7470746074607450744074307430742074207410740073f073e073d073d073c,0x755075407530752075107500750074f074e074d074d074c074b074a07490748,0x76407630762076107600760075f075e075d075c075b075a0759075807570756,0x76f076e076d076d076c076b076b076a076a0769076807670766076507650764,0x77b077a07790779077807780777077707760775077507740773077207710770,0x7810781078207810780077f077f077e077e077e077e077d077d077c077c077c,0x787078707870787078707860785078507850785078307840783078307830781,0x78c078b078b078b078b078b078a078a078a078a078907890789078807880788,0x79207920791079007900790078f078f078f078d078e078d078d078c078c078c,0x79c079b079a079a079907990798079707970797079607950794079407930792,0x7a607a607a507a407a407a307a307a307a207a107a007a0079f079e079d079c,0x7b007b007af07ae07ad07ad07ad07ac07ac07ab07aa07aa07a907a907a807a7,0x7bb07ba07b907b807b807b707b707b607b507b407b407b307b307b207b107b1,0x7c707c607c507c407c307c307c207c107c007c007bf07bf07be07bd07bd07bc,0x7d207d207d107d007cf07ce07ce07cd07cc07cc07cc07cb07ca07c907c907c8,0x7df07de07dd07dc07db07db07da07d907d907d807d707d607d507d407d407d3,0x7ea07e907e907e807e707e707e607e507e407e407e307e307e207e107e107e0,0x7f407f307f307f207f107f007f007ef07ef07ee07ed07ed07ec07ec000007eb,0x80007ff07ff07fe07fd07fc07fc07fb07fb07fa07f907f907f807f707f607f5,0x80f080e080d080c080b080b080a080908080807080608050804080308020801,0x81b081a081a0819081808170816081508150814081408130812081108100810,0x826082608250824082308220821082108200820081f081f081e081e081d081c,0x82f082e082d082d082c082c082c082b082b082a082a08290828082708270827,0x83a083a083a0839083908380837083708360835083508340833083208310830,0x8400840083f083f083f083e0356035703570357083d03590359083c083c083b,0x842084208420842084208420842084208410841084108410841084108410841,0x843084308430843084308430843084308430843084208430843084208420842,0x847084608460846084608450845084408440844084408440844084408440843,0x84e084d084d084d084c084c084c084c084b084a084a084a0849084908480847,0x8570856085608550854085308530852085108510851085008500850084f084e,0x8620861086108600860085f085f085e085e085d085c085b085b085a08590858,0x8710870086f086e086d086c086b086a08690868086708660865086408640863,0x87e087d087c087b087a087a0879087808770876087508740873087308720872,0x88b088a088a088908880888088708860885088408830882088108810880087f,0x897089608960895089408930892089108900890088f088e088e088d088d088c,0x89e089d089d089c089b045904590458045704570457089a0455089908980898,0x8aa08a908a908a808a708a608a608a508a408a408a308a208a208a108a0089f,0x8b408b308b308b208b208b108b008b008af08ae08ae08ad08ac08ac08ab08ab,0x8be08bd08bd08bc08bb08bb08ba08ba08b908b808b808b708b708b608b508b5,0x3dc03da03da03da03d908c408c408c408c308c208c208c108c108c008c008bf,0x3e503e503e403e403e303e203e203e103e103e003e003e003df03dd03dd03dd,0x3ed03ec03ec03eb03eb03ea03ea03ea03e903e903e803e703e703e603e603e6,0x3f703f603f603f503f503f403f303f303f203f203f103f003f003ef03ee03ee,0x3fd03fd03fd03fd03fc03fc03fb03fb03fa03fa03fa03fa03f903f903f803f8,0x403040204020402040104010401040104000400040003ff03ff03fe03fe03fe,0x408040804070406040604060406040504050405040504040404040404030403,0x40c040c040c040b040b040a040a040a04090409040904090408040804080408,0x41108c504110410041004100410040f040f040e040e040e040d040d040d040d,0x8cd08cd08cc08cb08ca08ca08ca08c908c908c808c80413041308c708c60412,0x8d908d908d808d708d608d508d408d408d308d208d108d108d008cf08ce08ce,0x8e608e508e508e408e308e208e108e008df08de08de08dd08dc08db08db08da,0x8f408f308f308f208f108f008ef08ee08ed08ec08eb08ea08e908e908e808e7,0x9010900090008ff08fe08fd08fd08fc08fb08fa08f908f808f708f608f608f5,0x3ae090a03ad03ac03ab03ab090903a909080907090709060905090409030902,0x9180917091609150914091309130912091109100910090f090e090d090c090b,0x9260925092409230923092209210920091f091e091d091c091b091b091a0919,0x932093109310930092f092e092e092d092c092b092a09290929092809280927,0x93e093d093d093c093b093a0939093809380937093609360935093409330933,0x9460946094509450945094409440943094309420942094109410940093f093e,0x94f094f094e094d094c094b094b094b094b094a094909480948094709470947,0x957095609550954095409530953095309520951095109510951095009500950,0x95c095b095b095b095b095a095a095909590958095809580958095709570957,0x9620961096109610960096009600960095f095f095f095e095e095d095c095c,0x969096909690969096809680967096609660965096409640963096309630962,0x97009700970096f096f096e096d096d096c096c096c096c096b096b096a096a,0x979097809770977097609760976097609750975097409730973097209720971,0x98409830982098109800980097f097e097e097d097c097c097b097a097a0979,0x98f098e098e098e098d098c098c098b098a0989098909890988098709860985,0x999099809980997099609950995099409930993099309920991099109900990,0x9a509a409a309a209a109a109a009a0099f099e099e099d099c099c099b099a,0x9b309b209b109b009af09ae09ae09ad09ac09ac09ab09aa09a909a809a709a6,0x50e050e09bc09bc09bb09ba09ba09b909b809b709b709b609b509b509b409b3]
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

def localPhase2 : Phase := ⟨512,74,1408,64⟩
def refs2 : Array ℕ := #[0xb09c00009000909bf000700070006000509be0004000309bd000200010000,0x9c909c8001609c709c709c609c5001309c409c309c3000f09c2000d000c09c1,0x9d4002509d3002309d209d109d109d009cf001e09ce09ce09cd09cc09cb09ca,0x9de003309dd09dd09dc09db09db09db09da09d9002c09d8002a09d709d609d5,0x9e4003f09e309e3003d003d003d003b003b0039003909e209e109e109e009df,0x4a00480047004709e80046004609e70045004400440044004209e609e50040,0x540053005200510051005000500050004e004e004e004e004d004c004b004a,0x9eb09eb09ea0057005709ea00570057005609e909e909e909e9005400540054,0x9ed09ed09ed09ed09ed09ed09ec09ec09ec09eb09eb09eb09eb09eb09eb09eb,0x9f109f109f009f009f009f009f009ef09ef09ef09ee09ee09ee09ed09ed09ed,0x9f709f709f709f609f609f609f609f509f509f409f209f309f309f209f109f1,0xa010a010a0009ff09ff09fe09fe09fd09fd09fd09fc09fb09fb09fa09f909f8,0xa0b0a0b0a0b0a0a0a0a0a090a080a070a060a060a050a040a040a030a030a02,0xa160a150a150a140a130a120a110a100a100a0f0a0e0a0d0a0d0a0d0a0c0a0c,0xa210a200a1f0a1f0a1e0a1e0a1d0a1c0a1c0a1b0a1b0a1a0a190a180a170a16,0xa2e0a2d0a2d0a2c0a2b0a2a0a290a280a270a260a260a250a250a240a230a22,0xa390a390a380a370a360a350a350a340a330a330a320a310a310a300a300a2f,0xbc00bc00bb00ba00ba00b900b90a3f0a3e0a3d0a3d0a3c00b400b40a3b0a3a,0xc800c700c600c600c500c400c300c200c100c000c000c000c000be00be00bd,0xa480a470a470a460a460a450a440a440a430a420a410a4000ca00c900c900c8,0xa560a550a540a530a520a510a500a4f0a4f0a4e0a4d0a4d0a4c0a4b0a4a0a49,0xa620a610a610a600a5f0a5e0a5e0a5d0a5c0a5c0a5b0a5a0a590a580a570a56,0xa6e0a6e0a6d0a6c0a6b0a6a0a690a690a680a680a670a660a650a640a630a63,0xa7a0a790a780a780a770a760a750a740a740a730a720a710a700a6f0a6f0a6f,0xa830a820a810a810a800a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7c0a7b0a7b,0xa8d0a8d0a8d0a8d0a8c0a8c0a8b0a8a0a890a880a870a870a860a850a850a84,0xa93011d0a920a920a920a910a910a910a910a900a900a900a900a8f0a8e0a8e,0xa980a970a970a970a970a970a970a960a940a950a940a940a940a930a930a93,0xa9c0a9c0a9b0a9b0a9a0a9a0a9a0a9a0a9a0a9a0a9a0a9a0a990a990a980a98,0xaa20aa20aa10aa00aa00aa00a9e0a9f0a9f0a9e0a9d0a9d0a9d0a9d0a9d0a9c,0x132013201320aa70aa70130012f0aa60aa50aa50aa5012c0aa40aa40aa30aa2,0x13e013d013d013c013a013a013a013801380137013601340134013401330aa8,0x14b0aaa014a0149014801470aa901450144014301430142014101410140013f,0x1550ab101530ab001520aaf0aaf01500aae014f0aad014e0aac014c014c0aab,0xab901610ab801600ab7015e0ab6015c0ab5015b015a0ab401590ab301570ab2,0x16f016e016d0abe016c0abd016a016a01680abc0abc016601650abb0aba0162,0x17a017a01790178017801770177017701760175017401730172017101710170,0xac40ac30ac30ac20ac2018301820ac101810ac00ac0017f0abf017d017d017c,0xad00acf0ace0ace0acd0acc0acb0aca0aca0ac90ac80ac80ac70ac60ac60ac5,0xad90ad90ad80ad80ad70ad60ad60ad50ad50ad40ad30ad30ad20ad10ad10ad0,0xae30ae20ae10ae00ae00adf0adf0ade0ade0add0add0adc0adc0adb0adb0ada,0xaee0aed0aec0aec0aeb0aea0aea0ae90ae90ae80ae70ae60ae50ae40ae40ae4,0xaf80af70af60af60af60af50af40af40af30af20af20af10af10aef0af00aef,0xb010b000aff0aff0afe0afe0afe0afd0afc0afc0afb0afb0afa0af90af90af8,0xb0a0b090b080b080b080b070b060b060b050b040b040b030b030b020b020b01,0xb110b110b100b100b100b0f0b0f0b0f0b0e0b0e0b0d0b0c0b0c0b0b0b0b0b0b,0xb180b180b180b180b170b170b160b150b140b130b130b130b120b120b120b11,0xb200b1f0b1e0b1e0b1e0b1d0b1d0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b190b19,0xb270b260b260b260b250b250b240b230b230b220b210b210b210b200b200b20,0xb2f0b2f0b2e0b2d0b2c0b2c0b2c0b2b0b2b0b2a0b2a0b2a0b290b290b280b27,0xb3a0b3a0b390b390b380b370b360b350b340b330b320b320b310b310b300b30,0xb440b440b430b430b420b410b410b400b400b3f0b3f0b3e0b3d0b3d0b3c0b3b,0xb500b50021a0b4f0b4e0b4d0b4c0b4b0b4a0b490b480b480b470b460b460b45,0xb59022802270b5802250b570b5602230b55022202220b5402200b530b520b51,0x23702360236023502340233023202300230022e022e022d022c022b0b5a022a,0x246024502440243024202410240023f023e023d023c023b023a023902390238,0x2530252025202510250024f024e024d024d024c024b024a0249024802480247,0x260025f025f025e025d025c025c025b025a0259025802570256025502550254,0x26f026e026d026c026b026b026a026902680267026602650264026302620261,0x27b027a0279027902780277027602750275027402730272027102700270026f,0xb5f0b5e0b5e0b5e0b5d0b5d028202820b5c0b5b027f027f027e027d027c027c,0xb660b660b650b650b640b640b640b630b630b630b630b620b620b610b600b60,0xb6c0b6b0b6b0b6b0b6b0b6a0b690b690b690b680b670b670b670b670b670b66,0xb710b710b710b710b700b700b700b700b6f0b6f0b6e0b6e0b6d0b6c0b6c0b6c,0xb780b780b770b760b760b750b750b750b750b740b740b740b740b730b720b72,0xb820b810b800b7f0b7f0b7e0b7d0b7d0b7c0b7c0b7b0b7a0b7a0b790b790b79,0xb8c0b8b0b8b0b8a0b890b880b870b870b870b860b860b850b840b830b830b83,0xb960b960b950b940b930b920b920b910b900b900b8f0b8f0b8e0b8d0b8d0b8c,0xba10ba00ba00b9f0b9e0b9d0b9d0b9c0b9c0b9b0b9a0b990b990b980b970b97,0xbad0bac0bac0bab0baa0baa0ba90ba80ba70ba70ba60ba50ba40ba30ba20ba1,0xbba0bb90bb80bb70bb60bb50bb50bb40bb30bb20bb20bb10bb00baf0bae0bad,0xbc60bc50bc40bc30bc20bc20bc10bc00bc00bbf0bbf0bbe0bbd0bbc0bbc0bbb,0x2f702f602f502f402f302f30bcd0bcc0bcb0bcb0bca0bca0bc90bc80bc80bc7,0x3020bd10bd002ff02fe0bcf0bcf02fc02fc0bce02fa02fa02f902f902f902f8,0xbdd0bdc0bdb0bda0bd90bd80bd80bd70bd70bd60bd50bd50bd40bd30bd30bd2,0xbea0be90be80be70be60be60be50be40be30be20be20be10be00bdf0bde0bde,0xbf40bf30bf30bf20bf10bf00bf00bef0bef0bee0bee0bed0bec0bec0beb0beb,0xc040c030c020c010c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf80bf70bf60bf5,0xc100c0f0c0f0c0e0c0d0c0c0c0c0c0b0c0a0c090c080c080c070c060c050c05,0xc190c190c190c180c180c180c170c170c170c160c150c140c130c120c110c10,0x34e034e034d034d034d034c034b034c034a034903490c1a0c1a0c1a0c1a0c19,0x3510351035003510351035003500350034f034f034f034f034f034f034f034f,0x351035103510351035103510351035103510351035103510351035103510351,0x356035503550355035503540354035303530353035303530353035303520351,0x35d035c035c035c035b035b035a035a03590358035803580357035703560356,0xc1b0365036503640363036203620361036003600360035f035f035f035e035d,0xc260c26036f0c250c240c230c220c210c210c200c1f0c1e0c1e0c1d0c1c0c1c,0xc320c310c310c300c2f0c2e0c2e0c2d0c2c0c2b0c2b0c2a0c290c280c280c27,0xc400c3f0c3f0c3e0c3d0c3c0c3b0c3a0c390c380c380c370c360c350c340c33,0xc4b0c4a0c4a0c490c480c480c470c460c460c450c450c440c430c420c410c40,0x3a60c5203a503a40c5103a203a20c500c4f0c4f039e0c4e0c4e0c4d0c4c039a,0x3b103b003b003af0c5403ad03ad03ac03ab03ab03ab03aa03a903a80c5303a7,0xc600c5f0c5f0c5e0c5d0c5c0c5b0c5a0c590c580c5703b403b40c560c550c55,0xc6a0c690c690c680c680c670c660c660c650c640c640c630c620c620c610c61,0xc750c740c740c730c720c710c700c700c6f0c6e0c6e0c6d0c6d0c6c0c6b0c6b,0xc800c7f0c7f0c7e0c7d0c7c0c7c0c7b0c7a0c790c790c780c780c770c770c76,0xc8b0c8a0c890c890c880c870c870c860c860c850c840c840c830c810c820c81,0xc960c950c940c940c940c930c930c920c910c900c8f0c8f0c8e0c8d0c8d0c8c,0xc9f0c9e0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c9a0c990c990c990c980c970c96,0x4020402040204010ca40ca40ca30ca30ca30ca20ca20ca10ca00ca00c9f0c9f,0xca70ca70ca70ca60ca60ca60ca50ca50ca50404040404040404040304030403,0xcad0cad0cac0cab0cab0cab0cab0caa0caa0caa0caa0ca90ca80ca80ca80ca7,0xcb10cb10cb10cb00cb00cb00cb00cb00caf0caf0caf0cae0cad0cad0cad0cad,0xcb60cb60cb60cb50cb50cb50cb50cb40cb40cb30cb30cb30cb20cb20cb20cb2,0xcbf0cbf0cbf0cbe0cbd0cbd0cbd0cbc0cbb0cba0cba0cb90cb90cb90cb80cb7,0x424042404240cc804210cc70cc60cc60cc50cc50cc40cc30cc20cc20cc10cc0,0x432043104310430042f042e042d042c042b042a042a042904280cc90cc90426,0x440043f043e043d043c043b043a043904380437043704360435043504340433,0x44d044c044c044b044a04490449044804470446044504440443044204420441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0xcca0467046604650464046304630462046104600460045f045e045d045c045c,0xcd10cd00cd00ccf0ccf04720cce0470046f0ccd046d0ccc046b0ccb04690469,0xcdb0cda0cda0cd90cd90cd80cd80cd70cd604790cd50cd40cd40cd30cd30cd2,0xce70ce60ce50ce40ce30ce20ce20ce10ce10ce00cdf0cdf0cde0cde0cdd0cdc,0xcef0cef0cee0cee0cee0ced0ced0cec0cec0ceb0ceb0cea0ce90ce80ce80ce7,0xcf50cf60cf50cf40cf40cf30cf30cf30cf30cf20cf20cf10cf10cf00cf00cf0,0xcfe0cfd0cfd0cfd0cfc0cfb0cfb0cfb0cfb0cfa0cfa0cfa0cfa0cf90cf80cf7,0xd060d050d050d040d020d030d020d010d010d010d010d000d000cff0cff0cfe,0xd090d090d080d080d080d070d0704b404b404b404b304b304b304b20d060d06,0xd110d100d100d100d0f0d0f0d0e0d0d0d0d0d0c0d0b0d0b0d0a0d0a0d0a0d09,0xd190d180d170d160d160d160d150d150d140d130d130d130d120d120d110d11,0xd220d220d210d200d1f0d1f0d1f0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a0d19,0xd2d0d2d0d2d0d2c0d2b0d2b0d2b0d2a0d290d280d280d270d260d250d240d23,0xd380d370d370d370d360d350d340d330d330d320d310d310d300d2f0d2e0d2e,0xd420d410d410d400d400d3f0d3e0d3d0d3c0d3c0d3c0d3b0d3a0d3a0d390d39,0xd4c0d4b0d4a08060d490d490d480d480d470d460d460d450d440d440d430d43,0xd580d5705020d560d550d540d530d520d510d510d500d4f0d4f0d4e0d4e0d4d,0xd5e050d050d0d5d050b050b0d5c05090d5b0d5b05070d5a0d5a0d590504]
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

def localPhase3 : Phase := ⟨512,74,1472,64⟩
def refs3 : Array ℕ := #[0x5190d62051705170d6105150515051405130d60051205110d5f0510050f050e,0xd6b0d6a05240d690d690d680d6705210d660d650d65051d0d64051b051a0d63,0xd7505340d7405320d730d720d720d710d70052d0d6f0d6f0d6e0d6d05290d6c,0xd8005420d7f0d7e0d7d0d7c0d7b0d7b0d7a0d79053a0d7805380d770d770d76,0xd86054e0d850d85054c054c0d8405490549054705470d830d820d820d820d81,0x5570555055505550d8a055405540d89055305520d880d8805500d870d87054f,0x560055f055f055e055e055d055d055d055b055b055b055a0559055805570557,0xd8d0d8d05630563056305630563056305620d8c0d8c0d8c0d8c0d8b05600560,0xd8f0d8f0d8f0d8f0d8f0d8f0d8e0d8e0d8e0d8d0d8d0d8d0d8d0d8d0d8d0d8d,0xd930d930d920d920d920d920d920d910d910d910d900d900d900d8f0d8f0d8f,0xd990d990d980d970d970d970d970d960d960d950d940d940d940d940d930d93,0xda30da30da20da10da10da00d9f0d9e0d9e0d9e0d9d0d9c0d9c0d9b0d9b0d9a,0xdac0dac0dac0dab0dab0daa0daa0da90da80da80da70da60da60da50da50da4,0xdb70db60db50db40db30db20db10db00db00daf0daf0dae0dae0dae0dad0dad,0xdc10dc00dbf0dbf0dbe0dbe0dbd0dbc0dbc0dbb0dbb0dba0db90db80db80db7,0xdce0dcd0dcd0dcc0dcb0dca0dca0dc90dc80dc70dc60dc50dc50dc40dc30dc2,0xddb0ddb0dda0dd90dd80dd70dd60dd50dd40dd40dd30dd20dd20dd10dd00dcf,0x5c705c705c605c505c505c405c40de20de10de00ddf0dde05be05be0ddd0ddc,0x5d305d205d105d105d005cf05cf05ce05cd05cc05cc05cc05cc05ca05c905c8,0xdec0deb0deb0dea0dea0de90de80de70de60de50de40de305d505d405d405d3,0xdf90df80df70df70df60df50df40df30df30df20df10df10df00def0dee0ded,0xe060e050e050e040e030e020e020e010e000dff0dfe0dfd0dfc0dfb0dfa0df9,0xe120e120e110e100e0f0e0e0e0d0e0d0e0c0e0c0e0b0e0a0e090e080e070e07,0xe1e0e1d0e1c0e1c0e1b0e1a0e190e180e180e170e160e150e140e130e130e13,0xe270e260e250e250e240e240e240e230e230e220e220e220e210e200e1f0e1f,0xe310e310e310e310e300e300e2f0e2e0e2d0e2c0e2b0e2b0e2a0e290e290e28,0xe390e380e380e370e370e360e350e350e350e340e340e340e340e330e320e32,0xe3d0e3c0e3c0e3c0e3c0e3c0e3c0e3c0e3b0e3b0e3a0e3a0e3a0e390e390e39,0xe410e410e410e410e400e400e3f0e3f0e3f0e3f0e3f0e3f0e3e0e3e0e3d0e3d,0xe470e460e450e440e440e440e430e430e430e430e420e420e420e420e420e41,0x63d063d063d063b063b063b063a0e4a0e490e490e4906370e480e480e480e47,0x649064806480647064506450645064306430642064206400640063f063e0e4b,0x6550e4c06540653065206510651064f064e064d064d064c064b064b064b064a,0x65f065f065d0e52065c0e510e51065a0e5006590e4f06580e4e065606560e4d,0xe59066b0e58066a0e570668066806660e56066506640e5506630e5406610e53,0x16f016e016d0abe016c0abd016a016a01680abc0abc066e066d0abb0abb066c,0x67006700179066f066f01770177017701760175017401730172017101710170,0xe600e5f0e5f0e5e0e5e067a06790e5d06780e5c0e5b06750e5a067306730672,0xe6d0e6c0e6b0e6b0e6a0e690e680e670e670e660e650e650e640e630e620e61,0xe760e760e750e750e740e730e730e720e720e710e700e700e6f0e6e0e6e0e6d,0xe800e7f0e7f0e7e0e7e0e7d0e7c0e7b0e7b0e7a0e7a0e790e790e780e780e77,0xe8a0e8a0e890e890e880e870e870e860e860e850e840e830e820e810e810e81,0xe930e920e910e910e910e8f0e900e8f0e8e0e8d0e8d0e8c0e8c0e8b0e8b0e8b,0xe9d0e9c0e9b0e9b0e9a0e9a0e9a0e990e980e980e970e970e960e950e940e93,0xea60ea50ea40ea40ea40ea20ea30ea20ea10ea00ea00e9f0e9f0e9e0e9e0e9d,0xead0ead0eac0eac0eac0eab0eab0eab0eaa0eaa0ea90ea90ea90ea80ea70ea7,0xeb40eb40eb40eb40eb30eb30eb20eb10eb00eaf0eaf0eaf0eae0eae0eae0ead,0xebc0ebb0eba0eba0eba0eb90eb90eb90eb90eb80eb80eb70eb70eb60eb50eb5,0xec30ec20ec20ec20ec10ec10ec00ebf0ebf0ebe0ebd0ebd0ebd0ebc0ebc0ebc,0xecb0ecb0eca0ec90ec80ec80ec80ec70ec70ec60ec60ec60ec50ec50ec40ec3,0xed40ed40ed30ed30ed20ed10ed00ed00ecf0ecf0ece0ece0ecd0ecd0ecc0ecc,0xedf0edf0ede0ede0edd0edc0edc0edb0edb0eda0ed90ed80ed70ed60ed60ed5,0xeea0eea070f0ee90ee80ee70ee60ee50ee40ee40ee30ee30ee20ee10ee10ee0,0xef2071c071c0ef1071a0ef00eef07180eee071707160eed07140eec0eec0eeb,0x72d072c072b072a07290728072707250725072307230722072107200ef3071e,0x73b073a073a0739073807370736073507340733073207310730072f072f072e,0x7470746074607450744074307430742074207410740073f073e073d073d073c,0x755075407530752075107500750074f074e074d074d074c074b074a07490748,0x76407630762076107600760075f075e075d075c075b075a0759075807570756,0x76f076e076d076d076c076b076b076a076a0769076807670766076507650764,0xef80ef70ef60ef60ef50ef5077607760ef40774077407740773077207700770,0xefe0efe0eff0efe0efd0efc0efc0efb0efb0efb0efb0efa0efa0ef90ef90ef9,0xf050f040f040f040f040f030f020f020f020f010f000f000f000f000f000efe,0xf090f090f090f090f080f080f080f08078e078e0f070f070f060f050f050f05,0xf0f0f0f0f0f0f0e0f0e0f0d0f0d0f0d0f0d0f0b0f0c0f0b0f0b0f0a0f0a0f0a,0xf190f180f180f170f170f160f150f150f140f140f130f120f120f110f100f10,0xf250f240f230f220f210f200f1f0f1f0f1f0f1e0f1e0f1d0f1c0f1a0f1b0f1a,0xf2f0f2f0f2e0f2d0f2c0f2b0f2b0f2a0f290f290f280f280f270f260f260f25,0xf3b0f3a0f390f380f370f360f360f350f350f340f330f320f320f310f300f30,0xf480f470f460f450f440f440f430f420f410f410f400f3f0f3e0f3d0f3c0f3b,0xf550f540f530f520f510f500f500f4f0f4e0f4d0f4d0f4c0f4b0f4a0f490f48,0xf610f600f5f0f5e0f5d0f5d0f5c0f5b0f5b0f5a0f5a0f590f580f570f570f56,0x7ea07e907e907e807e707e70f680f670f660f660f650f650f640f630f630f62,0x7f40f6b0f6b07f207f10f6a0f6a07ef07ef0f6907ed07ed07ec07ec000007eb,0xf780f770f760f750f740f730f730f720f720f710f700f700f6f0f6e0f6d0f6c,0xf860f850f840f830f820f820f810f800f7f0f7e0f7d0f7c0f7b0f7a0f790f79,0xf910f900f900f8f0f8e0f8d0f8c0f8b0f8b0f8a0f8a0f890f880f880f870f87,0xfa10fa00f9f0f9e0f9d0f9c0f9b0f9a0f990f980f970f960f950f940f930f92,0xfad0fac0fac0fab0faa0fa90fa90fa80fa70fa60fa50fa50fa40fa30fa20fa2,0x35a035a035a0fb30fb30fb30fb20fb20fb20fb10fb10fb00faf0faf0fae0fad,0x8400840083f083f083f083e035603560357035703570358035803580358035a,0x842084208420842084208420842084208410841084108410841084108410841,0x843084308430843084308430843084308430843084208430843084208420842,0x847084608460846084608450845084408440844084408440844084408440843,0x84e084d084d084d084c084c084c084c084b084a084a084a0849084908480847,0xfb40856085608550854085308530852085108510851085008500850084f084e,0xfbe0fbe08620fbd0fbc0fbb0fba0fb90fb90fb80fb80fb70fb7085b0fb60fb5,0xfca0fc90fc90fc80fc70fc60fc60fc50fc40fc30fc30fc20fc10fc00fc00fbf,0xfd70fd60fd60fd50fd40fd30fd20fd10fd00fcf0fcf0fce0fcd0fcc0fcb0fcb,0xfe20fe10fe10fe00fdf0fdf0fde0fdd0fdd0fdc0fdc0fdb0fda0fd90fd80fd7,0x8970fe8089608950fe7089308930fe60fe50fe5088f0fe40fe40fe30fe3088c,0x89e089d089d089c0fea045904590458045704570457089a045508990fe90898,0xff50ff40ff40ff30ff20ff10ff10ff00fef0fef0fee08a208a20fed0fec0feb,0xfff0ffe0ffe0ffd0ffd0ffc0ffb0ffb0ffa0ff90ff90ff80ff70ff70ff60ff6,0x100a100910091008100710061005100510041003100310021002100110001000,0xc800c7e0c7e0c7e0c7d101110111010100f100e100e100d100d100c100c100b,0xc8b0c8a0c890c890c880c870c870c860c860c850c840c840c830c810c810c81,0xc960c950c940c940c940c930c930c920c910c900c8f0c8f0c8e0c8d0c8d0c8c,0xc9f0c9e0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c9a0c990c990c990c980c970c96,0x4020402040204010ca40ca40ca30ca30ca30ca20ca20ca10ca00ca00c9f0c9f,0xca70ca70ca70ca60ca60ca60ca50ca50ca50404040404040404040304030403,0xcad0cad0cac0cab0cab0cab0cab0caa0caa0caa0caa0ca90ca80ca80ca80ca7,0xcb10cb10cb10cb00cb00cb00cb00cb00caf0caf0caf0cae0cad0cad0cad0cad,0xcb610120cb60cb50cb50cb50cb50cb40cb40cb30cb30cb30cb20cb20cb20cb2,0x101a101a101a101910181018101810171016101510150cb90cb9101410130cb7,0x8d808d808d8102308d510221021102110201020101f101e101d101d101c101b,0x8e608e508e508e408e308e208e108e008df08de08de08dd08dc1024102408da,0x8f408f308f308f208f108f008ef08ee08ed08ec08eb08ea08e908e908e808e7,0x9010900090008ff08fe08fd08fd08fc08fb08fa08f908f808f708f608f608f5,0x3ae090a03ad03ac03ab03ab090903a909080907090709060905090409030902,0x10250917091609150914091309130912091109100910090f090e090d090c090b,0x102b102a102910281028092209200920091f091d091d1027091b102609190919,0x103510341034103310331032103210311030092a102f102e102e102d102d102c,0x104110401040103f103e103d103c103b103b103a103910391038103810371036,0x1049104910481048104810471047104610461045104510441043104210421041,0x105010501050104f104f104e104e104e104e104d104c104b104b104a104a104a,0x1058105710561056105510541054105410541053105310531053105210511051,0x105e105d105d105d105c105c105c105b105b105b105b105a105a105910591058,0x10611061106010601060096609660964096409640963105f105f0962105e105e,0x1069106810681068106710671066106510651064106310631062106210621061,0x107110701070106f106f106e106d106d106c106b106b106b106a106a10691069,0x107a107a10791078107710771077107610751075107410731073107210721071,0x10831084108310821081108110811080107f107e107e107e107d107c107c107b,0x108f108e108e108e108d108c108b108a108a1089108910891088108710861085,0x1098109710971096109610951095109410931093109310921091109110901090,0x10a210a110a110a0109f109f109e109e109d109c109c109b109a109a10991099,0x10ae09b109b110ad10ac10ab10aa10a910a810a810a710a610a610a510a410a3,0x50e10b409bc09bc10b309ba09ba10b209b810b110b109b610b010b010af09b3]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
    by_cases hcut1 : γ ≤ ((1472:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1408:ℝ)*(Real.pi/2048)) ((1472:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1472:ℝ)*(Real.pi/2048)) ((1536:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1472:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1408:ℝ)*(Real.pi/2048)) ((1472:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1472:ℝ)*(Real.pi/2048)) ((1536:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR0_p hR1_g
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
