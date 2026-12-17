import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
  | 0 => #[0x3f2200,0x402200,0xe000e402101,0x390039412102,0x3e003e412103,0x550055422104,0x5b005a422105,0x6d006c432106,0x730071432107,0x830080442108,0x880085442009,0x96009345200a,0xa4009f46200b,0xa900a446200c,0xb600b047200d,0xbc00b447200e,0xc800c048200f,0xcd00c4482010,0xd300ca492010,0xd800ce491f11,0xe400d84a2012,0xee00e14b1f13,0xf300e54b1f14,0xfe00ee4c1f15,0x10300f24c1f16,0x10800f74d1f16,0x10e00fa4d1f17,0x11801034e1f18,0x11d01064e1f19,0x122010a4f1f19,0x127010e4f1f1a,0x1300115501f1b,0x1300113501e1b,0x139011a511e1c,0x13e011e511e1d,0x1420121521e1d,0x1480124521e1e,0x14c0128531e1e,0x151012a531e1f,0x15a0130541e20,0x15f0133541e21,0x1630136551e21,0x1680138551e22,0x16a0138561d22,0x16f013a561d23,0x178013e571d24,0x1810142581d25,0x1860144581d26,0x1890146591d26,0x18e0147591d27,0x19201495a1d27,0x197014a5a1d28,0x19f014d5b1d29,0x19e01475b1c29,0x1a601495c1c2a,0x1ab01495c1c2b,0x1ae014a5d1c2b,0x1b3014b5d1c2c,0x1b6014b5e1c2c,0x1bb014c5e1c2d,0x1be014c5f1c2d,0x1c3014c5f1c2e,0x1c90144601b2f,0x1d10144611b30]
  | 1 => #[0x1d90146621b31,0x1de0146621b32,0x1e0014b631b32,0x1e5014b631b33,0x1ed0150641b34,0x1ea0150641a34,0x1f20154651a35,0x1f70154651a36,0x1f90159661a36,0x1fe0159661a37,0x200015e671a37,0x205015e671a38,0x202015e671938,0x2050162681938,0x2090162681939,0x20e016268193a,0x210016669193a,0x215016669193b,0x214016b6a183b,0x219016b6a183c,0x21d016b6a183d,0x21f016f6b183d,0x220016f6b173e,0x21c016f6b163e,0x224016f6b173f,0x220016f6b163f,0x21e016b6a163f,0x21a016b6a153f,0x218016669153f,0x20f016669143e,0x20d016268143e,0x20b015e67143e,0x207015e67143d,0x205015966143d,0x200015966133d,0x1fe015465133d,0x1fa015465133c,0x1f8015064133c,0x1f4015064133b,0x1f1014b63133b,0x1eb014662133a,0x1e6014662123a,0x1e4014161123a,0x1e00141611239,0x1dd013d601239,0x1d9013d601238,0x1d601385f1238,0x1d201385f1237,0x1cf01325e1237,0x1cb01325e1137,0x1c701325e1136,0x1c5012d5d1136,0x1c0012d5d1135,0x1be01285c1135,0x1bb01235b1135,0x1b601235b1134,0x1b201235b1034,0x1af011d5a1133,0x1a40118591032,0x19d0112581031,0x1980112581030,0x195010c571030,0x18e010656102f,0x18a0106560f2f]
  | 2 => #[0x1860106560f2e,0x1830100550f2e,0x17e0100550f2d,0x17b00fa540f2d,0x17700fa540f2c,0x17300f4530f2c,0x16f00f4530f2b,0x16700ed520f2a,0x15f00e7510f29,0x15b00e7510e29,0x15700e7510e28,0x15300e0500e28,0x14f00e0500e27,0x14b00d94f0e27,0x14600d94f0e26,0x14200d14e0e26,0x13e00d14e0e25,0x13600d14e0d24,0x13500ca4d0e24,0x13100ca4d0e23,0x12900c24c0d23,0x12500c24c0d22,0x11c00b94b0d21,0x11700b94b0d20,0x10e00b14a0d1f,0x10900b14a0d1e,0x10200a8490c1e,0xfd00a8490c1d,0xf900a8490c1c,0xef00a3480c1b,0xea00a3480c1a,0xe400a2470c1a,0xe000a2470c19,0xd5009f460c18,0xd0009f460c17,0xcb009e460c16,0xc90095460b16,0xbe0092450b15,0xb90091450b14,0xad008b440b13,0xa8008a440b12,0xa30088440b11,0x99007d430a11,0x96007f430b10,0x91007d430b0f,0x8f0079430a0f,0x81006e420a0e,0x7b006b420a0d,0x760068420a0c,0x710065420a0b,0x65005a410a0b,0x5f0056410a0a,0x5a0052410a09,0x580050410909,0x53004c410908,0x4e0048410907,0x340030400906,0x2c0029400905,0x250023400904,0x1d001c400903,0x140014400902,0xb000b400901,0xb000b400801,0x400800]
  | 3 => #[0x3f0800,0x3f0801,0x3f0802,0x3f0803,0x3f0703,0x3f0804,0x3f0805,0x3f0705,0x3f0706,0x10000b3f0707,0x20001a3f0708,0x2b00233f0709,0x35002b3f070a,0x3e00323f070b,0x3b002e3f060b,0x4300333f060c,0x4a00383f060d,0x51003c3f060e,0x5800403f060f,0x5f00433f0610,0x6500463f0611,0x6b00483f0612,0x72004a3f0613,0x7a0046400513,0x7f0046400514,0x840047400515,0x890047400516,0x8e0047400517,0x9c0048410518,0x96003a410418,0x9a003a410419,0x9f003a41041a,0xa3003a41041b,0xaf004f42041c,0xb3004f42041d,0xb7004f42041e,0xc1006143041f,0xbc0061430320,0xc50070440321,0xc80070440322,0xcb0070440323,0xd1007d450323,0xd4007d450324,0xc4007d450224,0xdc0089460325,0xdf0089460326,0xcd0089460226,0xd20094470226,0xd30094470227,0xd50094470228,0xd9009e480228,0xdb009e480229,0xe000a849022a,0xaf00a849012b,0xb100b14a012c,0xb900b94b012d,0xb900b94b012e,0xc200c24c012e,0xc200c24c002e,0xc200c24c012f,0xca00ca4d0130,0xca00ca4d0030,0xd100d14e0030,0xd100d14e0031]
  | 4 => #[0xd900d94f0032,0xd900d94f0033,0xe000e0500033,0xe700e7510034,0xe700e7510035,0xed00ed520035,0xf400f4530036,0xfa00fa540036,0xfa00fa540037,0x1000100550037,0x1000100550038,0x1060106560038,0x1060106560039,0x10c010c570039,0x112011258003a,0x118011859003b,0x11d011d5a003b,0x12301235b003c,0x12801285c003c,0x12801285c003d,0x12d012d5d003d,0x13201325e003d,0x13201325e003e,0x13801385f003e,0x13d013d60003e,0x141014161003f,0x146014662003f,0x14b014b63003f,0x150015064003f,0x154015465003f,0x159015966003f,0x159015966003e,0x159015966003d,0x15e015e67003d,0x15e015e67003c,0x15e015e67003b,0x159015966003b,0x159015966003a,0x1590159660039,0x1590159660038,0x1540154650038,0x1540154650037,0x1540154650036,0x1540154650035,0x1500150640035,0x1500150640034,0x14b014b630033,0x14b014b630032,0x1460146620032,0x1460146620031,0x1460146620030,0x1410141610030,0x141014161002f,0x13d013d60002f,0x13d013d60002e,0x13d013d60002d,0x13801385f002d,0x13801385f002c,0x13201325e002b,0x12d012d5d002a,0x12d012d5d0029,0x12801285c0029,0x12801285c0028,0x12801285c0027]
  | 5 => #[0x12301235b0027,0x12301235b0126,0x11d011d5a0126,0x11d011d5a0025,0x11d011d5a0125,0x1180118590124,0x1120112580123,0x1120112580122,0x10c010c570121,0x1060106560220,0x100010055021f,0x100010055021e,0xfa00fa54021d,0xf400f453021c,0xf400f453021b,0xfd00ed52031b,0xfb00ed52031a,0xe800e7510219,0xf500e7510319,0xf300e7510318,0xee00e0500318,0xe700d94f0317,0xe500d94f0316,0xdd00d14e0315,0xdb00d14e0314,0xda00ca4d0414,0xd800ca4d0413,0xcf00c24c0412,0xc600b94b0411,0xbd00b14a0410,0xbb00b14a040f,0xb100a849040e,0xa7009e48040d,0xa4009e48040c,0xa6009e48050c,0x9b009447050b,0x98009447050a,0x90008946050a,0x8d0089460509,0x80007d450508,0x730070440507,0x710070440606,0x640061430606,0x610061430605,0x50004f420604,0x4f004f420603,0x380038410602,0x380038410601,0xa000a400601,0x400600,0x3f0600,0x3f0700,0x3e0701,0x3d0702,0x3d0703,0x3c0703,0x3c0704,0x3b0705,0x3a0806,0x3a0807,0x390708,0x390808,0x390809,0x38080a]
  | 6 => #[0x38080b,0x37080c,0x36080d,0x36090d,0x36090e,0x35090f,0x350910,0x340911,0x340912,0x330912,0x330913,0x330914,0x320915,0x320a15,0x320a16,0x310a17,0x310a18,0x310a19,0x300a19,0x300a1a,0x300b1b,0x300b1c,0x2f0a1c,0x2f0b1d,0x2f0b1e,0x2e0b1f,0x2e0b20,0x2e0b21,0x1500042e0c22,0x3700172e0c23,0x3500152d0c24,0x4b00232d0c25,0x5b002f2d0c26,0x6a00382d0c27,0x7700412d0c28,0x7f00492d0d28,0x8a00512d0d29,0x9500582d0d2a,0x9f005e2d0d2b,0xa900642d0d2c,0xb900712d0e2d,0xbc006e2d0d2e,0xc200762d0e2e,0xcb007b2d0e2f,0xd3007f2d0e30,0xdb00832d0e31,0xe200872e0e31,0xf000932e0f32,0xf800972e0f33,0xff009a2e0f34,0x105009d2f0f34,0x10c00a02f0f35,0x11300a32f0f36,0x11900a6300f36,0x11e00ae301036,0x12500b1301037,0x13100b6311038,0x13800b8311039,0x13d00ba321039,0x14200c3321139,0x14900c532113a,0x14300bc32103a,0x14d00c733113a,0x15400c933113b]
  | 7 => #[0x15800cb34113b,0x16200ce35113c,0x16800d735123c,0x16c00d936123c,0x17200da36123d,0x17600db37123d,0x17a00dd38123d,0x18000de38123e,0x18400df39123e,0x18800e839133e,0x18c00ea3a133e,0x19000eb3b133e,0x19600ec3b133f,0x19900ed3c133f,0x19d00ee3d133f,0x1a500f83e143f,0x1a800f93f143f,0x1ac00fa40143f,0x1af00fa41143f,0x1b200fb42143f,0x1b6010542153f,0x1b9010543153f,0x1bc010644153f,0x1b6010544153e,0x1b9010645153e,0x1bd010f45163e,0x1bc010746153e,0x1c0011046163e,0x1bd011047163d,0x1c0011148163d,0x1bb011048163c,0x1be011149163c,0x1c1011a49173c,0x1c001114a163c,0x1c4011b4a173c,0x1bf011a4a173b,0x1c1011b4b173b,0x1bc011b4b173a,0x1bf011b4c173a,0x1c201244c183a,0x1bd01234c1839,0x1bf01244d1839,0x1ba01244d1838,0x1b701244e1837,0x1b201244e1836,0x1b8012d4f1936,0x1b2012c4f1935,0x1ad012c4f1934,0x1aa012c501933,0x1a5012b501932,0x19f012b501931,0x1a10132501a31,0x19f0132511a30,0x19a0131511a2f,0x1940130511a2e,0x18f012f511a2d,0x189012e511a2c,0x1860133511b2b,0x1800131511b2a,0x17b0130511b29,0x175012e511b28,0x170012c511b27,0x16a012a511b26,0x1610126501b25]
  | 8 => #[0x166012d511c25,0x163012a501c25,0x15d0127501c24,0x1580125501c23,0x1520123501c22,0x14d0120501c21,0x144011a4f1c20,0x13e01174f1c1f,0x13a01174f1d1e,0x13001104e1d1d,0x12b010d4e1d1c,0x12601094e1d1b,0x12001064e1d1a,0x11c01024d1d1a,0x11600fe4d1d19,0x11100fb4d1d18,0x10700f34c1d17,0x10800f44c1e17,0x10300f14c1e16,0xfd00ed4c1e15,0xf800e84b1e15,0xf300e44b1e14,0xe800db4a1e13,0xe300d74a1e12,0xde00d34a1e11,0xd200c9491e10,0xcd00c4491e0f,0xce00c5491f0f,0xc200bb481f0e,0xb600af471f0d,0xb100ab471f0c,0xa4009f461f0b,0x9f009b461f0a,0x91008e451f09,0x8c0089451f08,0x7d007b441f07,0x780077442006,0x680067432005,0x630062431f04,0x550054422004,0x500050422003,0x3e003e412003,0x390039412002,0x380038412001,0xe000e402001,0x402000,0x3f2000,0x3e2000,0x3e2001,0x3d2002,0x3d2102,0x3c2103,0x3c2104,0x3b2104,0x3b2105,0x3a2106,0x3a2107,0x392107,0x392108,0x382108,0x382109,0x37210a,0x37220a,0x36220b]
  | 9 => #[0x36220c,0x35220d,0x34220e,0x34220f,0x33220f,0x332210,0x322211,0x312212,0x312312,0x302313,0x302314,0x2f2315,0x2e2316,0x2e2317,0x2d2317,0x2c2318,0x2c2319,0x2b231a,0x2a241b,0x2a241c,0x29231c,0x29241c,0x29241d,0x28241e,0x27241f,0x272420,0x262420,0x262421,0x252421,0x252422,0x260014252423,0x242423,0x390024242524,0xe0003232524,0x41002b232525,0x240011222525,0x4a0032222526,0x520038212527,0x69004d212528,0x5a003e202528,0x700052202529,0x7600571f252a,0x8c006b1f262b,0x8100601e262b,0x8f006b1e252c,0x8800651d262c,0x9800741d262d,0x9e00781c262e,0xae00851c262f,0xa5007d1b262f,0xb4008a1b2630,0xab00811a2630,0xb9008e1a2631,0xb10086192631,0xb5008a192731,0xc30096192732,0xd100a1192733,0xc9009a182733,0xd600a5182734,0xcf009e172734,0xdc00a9172735,0xe200ad162736,0xef00b7162737,0xe800b1152737]
  | 10 => #[0xeb00b5152837,0xf800bf152838,0x10400c8152839,0x11000d115283a,0x11600d514283b,0x11900d914293b,0x12100dd14283c,0x12400e114293c,0x12a00e615293c,0x13500ee15293d,0x13f00f615293e,0x14300fa152a3e,0x14800fe162a3e,0x14400fa16293e,0x1520106162a3f,0x157010a172a3f,0x15b010e182a3f,0x1630116192b3f,0x1600112192a3f,0x167011a1a2b3f,0x16c011e1b2b3f,0x17001211c2b3f,0x167011b1c2b3e,0x16b011f1d2b3e,0x16e01221d2c3e,0x16f01221e2b3e,0x17201261e2c3e,0x176012a1f2c3e,0x16d01231f2c3d,0x1710127202c3d,0x176012b212c3d,0x16c0125212c3c,0x1710128222c3c,0x175012c232c3c,0x16e0129232d3b,0x170012a242c3b,0x172012d242d3b,0x1770131252d3b,0x16e012a252d3a,0x172012e262d3a,0x1690128262d39,0x16d012c272d39,0x1690129282d38,0x1640127292d37,0x168012b2a2d37,0x15f01242a2d36,0x166012b2b2e36,0x16201292c2e35,0x15901232c2e34,0x15d01272d2e34,0x15901242e2e33,0x15501222f2e32,0x14c011c2f2e31,0x1510120302e31,0x14d011e312e30,0x1440117312e2f,0x14a011e322f2f,0x1450119332e2e,0x147011c332f2e,0x13e0115332f2d,0x143011a342f2d,0x13a0113342f2c,0x1370111352f2b,0x133010f362f2a]
  | 11 => #[0x12b0109362f29,0x130010d372f29,0x1280107372f28,0x1240105382f27,0x11c00fe382f26,0x11a00fe393025,0x11200f8393024,0x11700fd3a3024,0x10f00f63a3023,0x10700ef3a3022,0x10400ee3b3021,0xfc00e73b3020,0x10200ed3c3020,0xfa00e63c301f,0xf100df3c301e,0xf000de3d301d,0xe700d73d301c,0xdf00d03d301b,0xde00cf3e301a,0xde00d03e311a,0xd600c93e3119,0xce00c23e3118,0xc600ba3e3117,0xcd00c23f3117,0xc500ba3f3116,0xbd00b33f3115,0xb500ac3f3114,0xac00a43f3113,0xa4009c3f3112,0xad00a5403112,0xa4009e403111,0x9c0096403110,0x94008f40310f,0x8c008740310e,0x83007f40310d,0x7b007740320c,0x72006f40320b,0x69006740310a,0x6a006740320a,0x61005e403209,0x580056403208,0x4e004d403207,0x450044403206,0x3b003a403205,0x310030403204,0x260026403203,0x1b001b403202,0xf000f403201,0x403200,0x3f3200,0x3f3201,0x3f3302,0x3e3303,0x3e3304,0x3d3305,0x3d3306,0x3d3307,0x3c3308,0x3c3309,0x3c330a,0x3b330b,0x1700143b330c,0x3a330d,0x2d00293a330e]
  | 12 => #[0x27002239330f,0x3f003a393310,0x3d0037383311,0x50004a383312,0x51004b383412,0x51004a373413,0x62005a373414,0x510049363414,0x62005a363415,0x63005a353416,0x730069353417,0x74006a343418,0x830077343419,0x77006b333419,0x85007933341a,0x88007a32341b,0x95008732341c,0x8b007d31341c,0x98008931341d,0x9b008b30341e,0xa8009730341f,0x9f008e2f341f,0xa300912e3420,0xaf009c2e3421,0xb500a12d3522,0xb700a22c3423,0xb900a42c3523,0xbd00a72b3524,0xc900b22b3525,0xc200ab2a3525,0xce00b52a3526,0xd200b9293527,0xcb00b2283527,0xd700bc283528,0xdc00c0273529,0xe100c326352a,0xe600c725352b,0xeb00cb24352c,0xf000cf23352d,0xf500d322352e,0xfb00d621352f,0x10200dd203630,0x10e00e6203631,0x10600de1f3531,0x10800e11f3631,0x10d00e51e3632,0x11300e91d3633,0x11900ed1c3634,0x11300e81b3634,0x11f00f11b3635,0x11900ec1a3635,0x12500f61a3636,0x11f00f0193636,0x12b00fa193637,0x12500f5183637,0x13100fe183638,0x12b00f9173638,0x1370102173639,0x13100fd163639,0x138010215363a,0x13200fd14363a,0x13e010614363b,0x139010113363b,0x144010a13363c]
  | 13 => #[0x13f010612363c,0x142010912373c,0x13a010111363c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x15a011a10373f,0x15d011d10383f,0x151011510383e,0x146010b10383d,0x14b011011383d,0x13f010711383c,0x144010c12383c,0x139010212383b,0x13e010713383b,0x13200fe13383a,0x12c00f9143839,0x12000ef143838,0x12500f5153838,0x11900eb153837,0x11300e6163836,0x10600db163835,0x10c00e1173835,0x10000d7173834,0x10600dc183834,0xf900d2183833,0xf300cd193832,0xe600c2193831,0xed00c81a3831,0xdf00bd1a3830,0xe600c31b3830,0xdb00ba1b392f,0xd300b31c382e,0xce00b01d392d,0xc600a91e382c,0xc800ab1e392c,0xd000b21f392c,0xc200a61f392b,0xbc00a120392a,0xad0094203929,0xb6009c213929,0xa6008e213928,0xaf0097223928,0xa00089223927,0xa90092233927,0x9a0084233926,0xa3008d243926,0x94007f243925,0x9e0089253925,0x8d007a253924,0x980084263924,0x870075263923,0x81006f273922,0x7b006b283921,0x760066293920,0x61005329391f,0x7000612a391f,0x5b004d2a391e,0x6a005c2b391e,0x5500482b391d,0x4f00432c391c,0x49003d2d391b,0x3000212d391a]
  | 14 => #[0x4300382e391a,0x2c001e2e3919,0x3e00342f3919,0x28001b2f3918,0x230018303917,0x1f0015313916,0x1a0012313915,0x1a0012323915,0x15000e323914,0x15000e333914,0x10000b333913,0xa0007343912,0x40003353911,0x353910,0x36390f,0x37390e,0x37390d,0x38390c,0x39390b,0x39390a,0x3a3909,0x3a3908,0x3b3908,0x3b3907,0x3c3906,0x3c3905,0x3d3904,0x3d3903,0x3e3902,0x3e3901,0x3f3901,0x3f3900,0x403900,0xf000f403901,0x3a003a413902,0x400040413903,0x470047413904,0x4f004e413905,0x650064423906,0x6c006a423907,0x730071423908,0x850083433909,0x8c008943390a,0x93009043390b,0x9a009743390c,0xa1009d43390d,0xa800a443390e,0xb700b244390f,0xbe00b9443910,0xc500bf443911,0xcd00c6443912,0xd400cc443913,0xdb00d3443914,0xe200d9443915,0xea00e0443916,0xf100e6443917,0xf800ed443918,0xff00f3443919,0x10700f944391a,0x10e010044391b,0x115010644391c,0x11d010c44391d,0x124011244391e,0x12b011944391f]
  | 15 => #[0x133011f443920,0x1360121433921,0x13d0127433922,0x145012d433923,0x14c0133433924,0x148012f423924,0x1500135423925,0x157013b423926,0x15f0141423927,0x1620144413928,0x16a014a413929,0x16e014c40392a,0x176015240392b,0x17901543f392c,0x181015a3f392d,0x185015c3e392e,0x18c01623e392f,0x19001643d3930,0x19401673c3931,0x19c016c3c3932,0x19901693b3932,0x1a0016f3b3933,0x1a501713a3934,0x1a3016f3a3834,0x1a90173393935,0x1a4016e383835,0x1ac0174383836,0x1ae0176383936,0x1b20178373937,0x1b00176373837,0x1b50178363838,0x1b10175353838,0x1ba017b353839,0x1b60178343839,0x1be017d34383a,0x1bb017a33383a,0x1b7017732383a,0x1c0017d32383b,0x1bc017a31383b,0x1c4017f31383c,0x1c1017c30383c,0x1bd01792f383c,0x1c6017f2f383d,0x1c2017c2e383d,0x1bf01792d383d,0x1c4017b2c383e,0x1c001782b383e,0x1bd01752a383e,0x1c2017829383f,0x1be017528383f,0x1bb017227383f,0x1b7016f26383f,0x1b4016b25383f,0x1b0016824383f,0x1ae016524373f,0x1ac016523383f,0x1aa016223373f,0x1a6015f22373f,0x199015421373e,0x195015120373e,0x18b014a20373d,0x18701461f373d,0x179013b1e373c,0x16f01341e373b]
  | 16 => #[0x16b01301d373b,0x16101281d373a,0x15601201d3739,0x14c01181d3738,0x14a01151d3638,0x14101101d3737,0x13401041d3636,0x12a00fc1d3635,0x11e00f21d3634,0x10700df1d3632,0x10200db1e3631,0xf600d11e3630,0xe900c61e362f,0xdd00bb1e362e,0xe400c21f362e,0xd700b71f362d,0xc900ab1f362c,0xd100b220362c,0xc300a620362b,0xb5009a20362a,0xbd00a221362a,0xaf0095213629,0x9d0084213528,0xa90090223628,0x990082223627,0x86006f223526,0x91007a233526,0x7f006a233525,0x780064243524,0x630051243523,0x72005f253523,0x5c004a253522,0x540043263521,0x350026263520,0x4c003c273520,0x28001b27351f,0x44003528351f,0x24001828351e,0x20001529351d,0x1c001329351c,0x1c00132a351c,0x1900102a351b,0x15000e2b351a,0x11000b2c3519,0xc00082c3518,0x500032c3418,0x800052d3517,0x800052e3517,0x2e3416,0x2e3415,0x2f3415,0x303414,0x303413,0x313412,0x323411,0x323410,0x33340f,0x34340f,0x34340e,0x34340d,0x35340d,0x36340c,0x36340b,0x37340a]
  | 17 => #[0x383409,0x383408,0x393407,0x3a3407,0x3a3406,0x3a3305,0x3b3305,0x3c3304,0x3c3303,0x3d3302,0x3e3301,0x3e3300,0x3f3300,0x403300,0xf000f403301,0x380038413301,0x3a003a413302,0x520051423303,0x570057423304,0x6a006a433305,0x760075443305,0x7b007a443306,0x8b0089453307,0x90008e453308,0x9e009c463309,0x9e009c463209,0xac00a947320a,0xb100ae47320b,0xb800b548320b,0xbe00ba48320c,0xca00c649320d,0xd000cb49320e,0xd600d14a320e,0xdc00d64a320f,0xe700e14b3210,0xed00e64b3211,0xf200eb4c3211,0xf800f04c3212,0xfe00f54c3213,0x10300fa4d3213,0x10900ff4d3214,0x11301094e3215,0x11e01124f3216,0x11d01114f3116,0x12301174f3217,0x12e0120503218,0x1330124503119,0x13d012c51311a,0x143013151311b,0x147013552311b,0x14d013a52311c,0x153013e52311d,0x15c014653311e,0x162014b53311f,0x166014e54311f,0x16c0153543120,0x176015b553121,0x17b015f553122,0x1810163553123,0x1850166563123,0x18b016b563124,0x190016d563025,0x1990174573026,0x19f0178573027]
  | 18 => #[0x1a5017c573028,0x1a9017f583028,0x1af0183583029,0x1b5018758302a,0x1bb018a58302b,0x1be018d59302b,0x1c4019159302c,0x1ca019459302d,0x1d0019859302e,0x1d7019b59302f,0x1d50199592f2f,0x1de019e5a2f30,0x1e501a25a2f31,0x1eb01a55a2f32,0x1f101a85a2f33,0x1f701ab5a2f34,0x1fe01ae5a2f35,0x1fc01aa5a2e35,0x20401b05a2f36,0x20101ae592f36,0x20901b05a2e37,0x20601ae592e37,0x20c01b0592e38,0x21301b3592e39,0x21901b5592e3a,0x21701b4582e3a,0x21d01b6582e3b,0x21b01b4572e3b,0x21901b0572d3b,0x21f01b3572d3c,0x22301b3562d3d,0x22101b2552d3d,0x22701b4552d3e,0x22501b2542d3e,0x22301ae542c3e,0x22201b1532d3e,0x22001ac532c3e,0x22401ad522c3f,0x22201ac512c3f,0x21f01aa502c3f,0x21d01a94f2c3f,0x21b01a44f2b3f,0x21a01a74e2c3f,0x21601a14d2b3f,0x21301a04c2b3f,0x211019e4b2b3f,0x20a019b4b2b3e,0x207019a4a2b3e,0x2050198492b3e,0x2020194492a3e,0x2020196482b3e,0x2000192482a3e,0x1f6018e472a3d,0x1f3018c462a3d,0x1ea0187452a3c,0x1e70185442a3c,0x1dd0180432a3b,0x1db017c43293b,0x1da017d422a3b,0x1d1017642293a,0x1ce017441293a,0x1c70171412939,0x1c4016e402939,0x1ba01683f2938]
  | 19 => #[0x1af01613e2937,0x1a6015a3e2836,0x1a4015a3d2936,0x19b01533d2835,0x19701503c2835,0x190014b3c2834,0x18c01483b2834,0x18401443b2833,0x17d013f3b2832,0x179013b3a2832,0x17101373a2831,0x16a01323a2830,0x163012b392730,0x15c012639272f,0x154012139272e,0x150011d38272e,0x148011738272d,0x140011238272c,0x13b010e37272c,0x133010837272b,0x12b010237272a,0x12300fc372729,0x12100f9372629,0x11400ee362628,0x10c00e8362627,0x10300e1362626,0xfb00db362625,0xf200d4362624,0xe900cd362623,0xe000c5362622,0xdf00c3362522,0xd700be362621,0xd000b7352621,0xcc00b4362520,0xc300ac36251f,0xb1009c35251e,0xb900a436251e,0xaf009c36251d,0xa5009336251c,0x9a008936251b,0x8f007f36251a,0x840075362519,0x750068362418,0x68005b362417,0x59004d362416,0x68005c372416,0x5a004f372415,0x49003f372414,0x34002c372413,0xe0008372412,0x380030382412,0x1b0014382411,0x382310,0x382410,0x38240f,0x39230e,0x39230d,0x39230c,0x39230b,0x3a230b,0x3a230a,0x3b2309,0x3b2308,0x3b2307]
  | 20 => #[0x3c2306,0x3c2206,0x3c2205,0x3d2204,0x3d2203,0x3e2202,0x3e2201,0x380038412101,0x500050422103,0x7e007b442107,0x91008e452009,0x9f009b46200a,0xb100ac47200c,0xc200bb48200e,0xce00c649200f,0xda00d04a2010,0xde00d34a1f11,0xea00de4b2012,0xf400e64c1f13,0xf900ea4c1f14,0x10300f34d1f15,0x10d00fb4e1f16,0x11200ff4e1f17,0x11c01074f1f18,0x126010f501f19,0x1300116511f1a,0x1350119511f1b,0x1340117511e1b,0x13d011e521e1c,0x1460125531e1d,0x14f012b541e1e,0x155012e541e1f,0x15e0133551e20,0x1660139561e21,0x16c013b561e22,0x16e013a571d22,0x173013c571d23,0x17c0140581d24,0x1840144591d25,0x18d01485a1d26,0x195014b5b1d27,0x19a014c5b1d28,0x1a2014e5c1d29,0x1a101485c1c29,0x1a9014a5d1c2a,0x1c6014d601c2e,0x1cc0144611b2f,0x1d40146621b30,0x1e80150641b33,0x1ed0154651a34,0x212016669183b,0x216016669183c,0x21e016b6a173e,0x21a016b6a163e,0x222016b6a173f,0x21c016669163f,0x21a016268163f,0x216016268153f,0x214015e67153f,0x209015966143e,0x207015465143e,0x204015064143e,0x200015064143d,0x1fe014b63143d]
  | 21 => #[0x1f9014b63133d,0x1f3014662133c,0x1f1014161133c,0x1ec014161133b,0x1ea013d60133b,0x1e6013d60133a,0x1df01385f123a,0x1d801325e1239,0x1d6012d5d1239,0x1d1012d5d1238,0x1cf01285c1238,0x1ca01285c1237,0x1c801235b1237,0x1c301235b1137,0x1bc011d5a1136,0x1b8011d5a1135,0x1b50118591135,0x1b20112581135,0x1ae0112581134,0x1aa0112581034,0x1a6010c571133,0x19b0106561032,0x1940100551031,0x18c00fa541030,0x18400f453102f,0x18100f4530f2f,0x17900ed520f2e,0x17400ed520f2d,0x17100e7510f2d,0x16c00e7510f2c,0x16900e0500f2c,0x16400e0500f2b,0x15c00d94f0f2a,0x15300d14e0f29,0x15000d14e0e29,0x14c00d14e0e28,0x14800ca4d0e28,0x14300ca4d0e27,0x13a00c24c0e26,0x13100bc4b0e25,0x12a00b94b0d24,0x12d00bc4b0e24,0x12400bc4a0e23,0x12100b14a0d23,0x11c00b14a0d22,0x11700b0490d22,0x11300b0490d21,0x10e00b0490d20,0x10900af480d20,0x10400af480d1f,0xfa00ae470d1e,0xf800a3470c1e,0xf300a3470c1d,0xe800a2460c1c,0xe300a1460c1b,0xdf00a1460c1a,0xd9009e450c1a,0xd4009e450c19,0xc80099440c18,0xc30098440c17,0xbe0096440c16,0xbc008f440b16,0xb0008a430b15,0xab0088430b14]
  | 22 => #[0xa50086430b13,0x98007d420b12,0x92007a420b11,0x910076420a11,0x8d0078420b10,0x880075420b0f,0x7c0068410a0f,0x760065410a0e,0x700062410a0d,0x6b005e410a0c,0x500048400a0a,0x4a0043400a09,0x480041400909,0x42003b400908,0x3b0036400907,0x4c004040070a,0x52004440070b,0x50004040060b,0x56004340060c,0x5c004640060d,0x62004840060e,0x67004b40060f,0x6d004d400610,0x7d0053410611,0x820054410612,0x880054410613,0x840048410513,0x890048410514,0x96004f420515,0x9b004f420516,0x9f004f420517,0xa4004f420518,0xa60061430418,0xaa0061430419,0xae006143041a,0xb9007044041b,0xbc007044041c,0xc0007044041d,0xc6007d45041d,0xca007d45041e,0xce007d45041f,0xd3008946041f,0xcd0089460320,0xd00089460321,0xd90094470322,0xdb0094470323,0xe0009e480323,0xe3009e480324,0xd2009e480224,0xea00a8490325,0xed00a8490326,0xda00a8490226,0xdf00b14a0227,0xe100b14a0228,0xe400b94b0228,0xe500b94b0229,0xe900c24c022a,0xc200c24c012b,0xca00ca4d012b,0xca00ca4d012c,0xd100d14e012c,0xd100d14e012d,0xd900d94f012e,0xd900d94f002e]
  | 23 => #[0xe000e050012f,0xe000e0500130,0xe700e7510030,0xed00ed520031,0xed00ed520032,0xf400f4530032,0xf400f4530033,0xfa00fa540033,0xfa00fa540034,0x1000100550034,0x1000100550035,0x1060106560035,0x1060106560036,0x10c010c570036,0x1120112580037,0x1180118590038,0x11d011d5a0039,0x12301235b0039,0x12301235b003a,0x12801285c003a,0x12801285c003b,0x12d012d5d003b,0x13201325e003b,0x13201325e003c,0x13801385f003c,0x13d013d60003d,0x141014161003d,0x146014662003e,0x14b014b63003e,0x15e015e67003f,0x162016268003f,0x162016268003e,0x162016268003d,0x162016268003c,0x162016268003b,0x162016268003a,0x15e015e67003a,0x15e015e670039,0x15e015e670038,0x1590159660037,0x1590159660036,0x1500150640033,0x1180118590125,0x1120112580124,0x10c010c570122,0x1060106560121,0x1000100550220,0xfa00fa54021e,0xf400f453021d,0xed00ed52021b,0xf600e751031a,0xf000e0500319,0xe900d94f0318,0xdf00d14e0316,0xd600ca4d0314,0xd200c24c0413,0xc900b94b0412,0xc000b14a0411,0xb400a849040f,0x9c009447040c,0x9e009447050c,0x83007d450509,0x760070440508,0x3b0806]
  | 24 => #[0x3a0708,0x3a0808,0x39080a,0x38080c,0x37080d,0x37090d,0x37090e,0x36090f,0x360910,0x350911,0x350912,0x340913,0x340914,0x340915,0x330a15,0x330a16,0x330a17,0x330a18,0x320a19,0x320a1a,0x320b1b,0x310b1c,0x310a1c,0x310b1d,0x310b1e,0x120003310b1f,0x340016310b20,0x300012300b21,0x4f002a300c22,0x5f0035300c23,0x6c003e300c24,0x780046300c25,0x83004d300c26,0x8e0054300c27,0x98005a300c28,0x9e0062300d28,0xa70067300d29,0xb0006c300d2a,0xb90071300d2b,0xc20075300d2c,0xd00081300e2d,0xd70086310e2d,0xd90082310d2e,0xde008a310e2e,0xe6008e310e2f,0xee0091310e30,0xf50094310e31,0xfb0097320e31,0x10700a2320f32,0x10e00a5320f33,0x11b00aa330f34,0x12100ac330f35,0x12600af340f35,0x12d00b1340f36,0x13200ba341036,0x13d00be351037,0x14400bf351038,0x14800c1361038,0x14f00c3361039,0x15800ce371139,0x15e00cf37113a,0x15900c637103a,0x16200d138113a,0x16900d238113b]
  | 25 => #[0x16d00d339113b,0x17600d53a113c,0x17b00df3a123c,0x17f00e03b123c,0x18500e13b123d,0x18900e23c123d,0x18c00e33d123d,0x19200e33d123e,0x19600e43e123e,0x19b00ee3e133e,0x19e00ef3f133e,0x1a200f040133e,0x1a700f040133f,0x1aa00f141133f,0x1ad00f142133f,0x1b500fc43143f,0x1b800fc44143f,0x1ba00fd45143f,0x1bd00fd46143f,0x1c000fd47143f,0x1c4010747153f,0x1c7010848153f,0x1ca010849153f,0x1c5010849153e,0x1c701084a153e,0x1cb01124a163e,0x1ce01124b163e,0x1ca01094b153e,0x1cc01124c163d,0x1ce01134d163d,0x1c901134d163c,0x1cf011c4e173c,0x1cc01134e163c,0x1cd011d4f173b,0x1ca011d50173a,0x1cd012650183a,0x1cb0126511839,0x1c50126511838,0x1c80126521838,0x1c30126521837,0x1be0126521836,0x1c0012f521936,0x1be012f531935,0x1b9012f531934,0x1b3012e531933,0x1b1012f541932,0x1ab012e541931,0x1ae0136541a31,0x1a80136541a30,0x1a30135541a2f,0x19e0134541a2e,0x1980134541a2d,0x1930133541a2c,0x1900138541b2b,0x18a0137541b2a,0x1820134531b29,0x1850136541b29,0x17c0132531b28,0x1770131531b27,0x171012f531b26,0x16c012d531b25,0x16e0132531c25,0x165012d521c24,0x15f012b521c23]
  | 26 => #[0x15a0129521c22,0x1510123511c21,0x14c0121511c20,0x146011e511c1f,0x13e011a501d1e,0x1390118501d1d,0x1340114501d1c,0x12a010d4f1d1b,0x125010a4f1d1a,0x11b01034e1d19,0x11600ff4e1d18,0x10c00f74d1d17,0x10d00f94d1e17,0x10800f54d1e16,0x10200f24d1e15,0xf800e94c1e14,0xee00e04b1e13,0xe800dc4b1e12,0xd800cf4a1e10,0xc900c1491f0e,0xbd00b6481f0d,0xb800b2481f0c,0xac00a7471f0b,0x9a0096461f09,0x870085451f07,0x630062432004,0xde00ac192734,0xe300af182735,0xf000b9182736,0xfc00c3182737,0xf500bd172737,0xf900c1172837,0x10400ca172838,0x11000d3172839,0x11b00dc17283a,0x12600e417283b,0x12900e817293b,0x13100ec17283c,0x13400f017293c,0x13f00f717293d,0x14400fc18293d,0x14e010318293e,0x156010b192a3e,0x153010719293e,0x16401161a2a3f,0x169011a1b2a3f,0x16d011e1c2a3f,0x17501251d2b3f,0x17201211d2a3f,0x17901291e2b3f,0x17d012c1f2b3f,0x1810130202b3f,0x17c012e212b3e,0x17f0131212c3e,0x1830135222c3e,0x1800131222b3e,0x1870138232c3e,0x17e0132232c3d,0x1820136242c3d,0x1860139252c3d,0x17d0133252c3c,0x1810137262c3c,0x186013a272c3c,0x17f0138272d3b]
  | 27 => #[0x183013c282d3b,0x1810138282c3b,0x187013f292d3b,0x17f0139292d3a,0x183013d2a2d3a,0x17e013b2b2d39,0x182013e2c2d39,0x17a01382c2d38,0x17e013c2d2d38,0x17501362d2d37,0x179013a2e2d37,0x17501382f2d36,0x177013b2f2e36,0x17b013e302e36,0x1730138302e35,0x16f0136312e34,0x173013a322e34,0x16b0134322e33,0x16f0138332e33,0x1670132332e32,0x15e012c332e31,0x1630130342e31,0x15f012e352e30,0x1570128352e2f,0x15d012f362f2f,0x1530126362e2e,0x159012d372f2e,0x1510127372f2d,0x14d0125382f2c,0x145011f382f2b,0x14a0123392f2b,0x142011d392f2a,0x13f011b3a2f29,0x13701153a2f28,0x13c011a3b2f28,0x13401143b2f27,0x12c010d3b2f26,0x13101123c2f26,0x12a010d3c3025,0x12201073c3024,0x127010c3d3024,0x11f01063d3023,0x11800ff3d3022,0x11500fe3e3021,0x10d00f83e3020,0x10600f13e301f,0x10b00f73f301f,0x10400f03f301e,0xfc00ea3f301d,0xf400e33f301c,0xfa00e940301c,0xf200e240301b,0xeb00dc40301a,0xec00dd40311a,0xe400d6403119,0xdc00cf403118,0xd400c9403117,0xda00cf413117,0xd300c8413116,0xcb00c1413115,0xc300ba413114,0xbc00b3413113,0xb400ac413112,0xac00a5413111]
  | 28 => #[0xa4009e413110,0x9d009741310f,0x95009041310e,0x8d008941310d,0x85008241320c,0x7d007a41320b,0x75007241310a,0x75007341320a,0x6d006b413209,0x650064413208,0x5d005c413207,0x560055413206,0x4e004d413205,0x3e3302,0x3d3304,0x3c3307,0x3b3309,0x3b330a,0x3a330b,0x3a330c,0x39330d,0x39330e,0x38330f,0x373310,0x1c0016373311,0x3b0035373312,0x1b0015363412,0x3c0035363413,0x3c0034353414,0x520049353415,0x3d0035343415,0x53004a343416,0x55004b333417,0x57004d323418,0x69005e323419,0x5a004f313419,0x6c006031341a,0x6f006330341b,0x7f007130341c,0x7300652f341c,0x8300742f341d,0x8700772e341e,0x8a007a2d341f,0x8f007d2c3420,0x9d008a2c3421,0xa300902b3522,0xa600912a3423,0xa800932a3523,0xac0097293524,0xba00a3293525,0xb1009b283525,0xb6009e273526,0xc300aa273527,0xbb00a2263527,0xc800ae263528,0xc000a6253528,0xcd00b2253529,0xc600aa243529,0xd300b624352a,0xcb00af23352a,0xd800ba23352b,0xd100b322352b,0xdd00be22352c,0xd600b721352c]
  | 29 => #[0xe300c221352d,0xdc00bb20352d,0xe800c620352e,0xe100c01f352e,0xee00ca1f352f,0xe700c41e352f,0xfc00d51d3631,0xf900d31d3531,0xf500cf1c3631,0x10100da1c3632,0xfb00d41b3632,0x10700de1b3633,0x10100d81a3633,0x10d00e21a3634,0x10700dd193634,0x10e00e1183635,0x11a00eb183636,0x11400e6173636,0x12000f0173637,0x11a00ea163637,0x12000ef153638,0x12700f3143639,0x12d00f813363a,0x13400fc12363b,0x10000d8193833,0xf900d31a3832,0xf300ce1b3831,0xed00ca1c3830,0xe900c71d392f,0xda00ba1d382e,0xe100c01e382e,0xd600b71e392d,0xdd00be1f392d,0xce00b01f382c,0xd700b920392c,0xd100b521392b,0xc400a921392a,0xbe00a4223929,0xc600ac233929,0xb8009f233928,0xb2009b243927,0xbb00a3253927,0xad0096253926,0xa70092263925,0xb0009a273925,0xa2008d273924,0x9c0089283923,0x970085293922,0x870076293921,0x9200812a3921,0x8d007d2b3920,0x7d006d2b391f,0x7800692c391e,0x8400752d391e,0x7300652d391d,0x6000532d391c,0x6f00622e391c,0x5b004f2e391b,0x57004b2f391a,0x520048303919,0x4e0045313918,0x34002b313917,0x4b0042323917,0x300028323916]
  | 30 => #[0x2c0025333915,0x2a0023343914,0x10000b343913,0xa0007353912,0x40003363911,0x363910,0x37390f,0x38390d,0x39390c,0x3a390a,0x3b3909,0x3c3907,0x3d3905,0x3e3903,0x1c001c403902,0x570056413906,0x5f005e413907,0x7a0078423909,0x82007f42390a,0x8a008742390b,0x91008e42390c,0x99009542390d,0xa0009c42390e,0xa800a342390f,0xb000aa423910,0xbf00b8433911,0xc600bf433912,0xcd00c6433913,0xd500cd433914,0xdc00d3433915,0xe400da433916,0xe600db423917,0xed00e2423918,0xf500e9423919,0xfc00ef42391a,0x10400f642391b,0x10c00fc42391c,0x113010342391d,0x116010541391e,0x11e010b41391f,0x1250112413920,0x12d0118413921,0x1290114403921,0x130011a403922,0x1380121403923,0x1400127403924,0x13b01233f3924,0x14301293f3925,0x14b012f3f3926,0x14e01313e3927,0x15601383e3928,0x15e013e3e3929,0x159013a3d3929,0x16101403d392a,0x16501423c392b,0x16801443b392c,0x170014b3b392d,0x174014d3a392e,0x17c01533a392f,0x178014f39392f,0x1810156393930,0x1850158383931,0x18d015e383932,0x189015a373932]
  | 31 => #[0x1910161373933,0x18d015d363933,0x1960163363934,0x1920160353934,0x190015d353834,0x19a0166353935,0x1960162343935,0x1950160343835,0x19d0166343836,0x19b0165333936,0x1a3016b333937,0x19e0165323837,0x1a30168313838,0x19f0164303838,0x1a7016b303839,0x1a401672f3839,0x1ac016d2f383a,0x1a8016a2e383a,0x1ad016d2d383b,0x1aa01692c383b,0x1b201702c383c,0x1af016c2b383c,0x1ab01692a383c,0x1b0016c29383d,0x1ad016928383d,0x1b6016f28383e,0x1b2016c27383e,0x1ae016826383e,0x1aa016525383e,0x1a8016122383f,0x1a4015e21383f,0x1a1015b20383f,0x19d01571f383f,0x19b01541f373f,0x19701511e373f,0x193014d1d373f,0x18901461d373e,0x18501421c373e,0x17b013b1c373d,0x17601371b373d,0x16c012f1b373c,0x168012b1a373c,0x15d01231a373b,0x153011b1a373a,0x14801131a3739,0x13d010a1a3738,0x13b01071a3638,0x13201011a3737,0xef00c91b3631,0xe900c51c3630,0xdc00b91c362f,0xd500b41d362e,0xc800a81d362d,0xcf00b01e362d,0xc100a31e362c,0xb300961e362b,0xbb009f1f362b,0xac00911f362a,0xa6008c203629,0x93007a203528,0xa00087213628,0x8f0078213627,0x6b0057233524,0xc400bf48320d]
  | 32 => #[0xd600d049320f,0xe100db4a3210,0x10e01044d3215,0x119010d4e3216,0x119010d4e3116,0x11f01124e3217,0x129011c4f3218,0x12f011f4f3119,0x139012850311a,0x13f012d50311b,0x149013651311c,0x14f013a51311d,0x159014352311e,0x15f014752311f,0x168014f533120,0x16e0154533121,0x1740158533122,0x178015c543122,0x17e0160543123,0x1840164543124,0x18d016a553025,0x193016e553026,0x1990172553027,0x19f0176553028,0x1a20179563028,0x1a8017d563029,0x1af018156302a,0x1b5018556302b,0x1bb018956302c,0x1be018c57302c,0x1c4018f57302d,0x1ca019357302e,0x1d1019657302f,0x1cf0194572f2f,0x1d60197572f30,0x1dc019b572f31,0x1e2019e572f32,0x1e901a1572f33,0x1ef01a4572f34,0x1f301a5562f35,0x1f101a2562e35,0x1f901a9562f36,0x1fe01a8562e37,0x20501ab562e38,0x20201a9552e38,0x20801ac552e39,0x20c01ad542e3a,0x21301af542e3b,0x21001ae532e3b,0x20f01aa532d3b,0x21501ac532d3c,0x21301aa522d3c,0x21901ad522d3d,0x21701ab512d3d,0x21b01ac502d3e,0x21801ab4f2d3e,0x21601a64f2c3e,0x21601a94e2d3e,0x21401a54e2c3e,0x21801a64d2c3f,0x21501a44c2c3f,0x21301a24b2c3f,0x21001a14a2c3f,0x20b019b492b3f]
  | 33 => #[0x20e019f492c3f,0x2090199482b3f,0x2060197472b3f,0x2030195462b3f,0x1fd0193462b3e,0x1fa0191452b3e,0x1f7018f442b3e,0x1f5018b442a3e,0x1f4018d432b3e,0x1f20189432a3e,0x1e80184422a3d,0x1e60182412a3d,0x1e30180402a3d,0x1dc017d402a3c,0x1d8017a3f2a3c,0x1ce01743e2a3b,0x1cc01703e293b,0x1ca01713d2a3b,0x1c1016a3d293a,0x1be01673c293a,0x1b601633c2939,0x1b301613b2939,0x1ab015d3b2938,0x1a8015a3a2938,0x1a001553a2937,0x19c0152392937,0x193014a392836,0x195014e392936,0x191014b382936,0x1870143382835,0x183013f372835,0x17c013b372834,0x1740136372833,0x1700132362833,0x168012d362832,0x1600128362831,0x154011e352830,0x152011b352730,0x14a011635272f,0x142011035272e,0x13d010c34272e,0x135010634272d,0x12c010034272c,0x12400fa34272b,0x11f00f533272b,0x11600ee33272a,0x10d00e8332729,0x10c00e5332629,0x10300de332628,0xfa00d7332627,0xf100d0332626,0xe800c9332625,0xde00c1332624,0xd500b9332623,0xcb00b1332622,0xc900af332522,0xc100a9332621,0xb5009e332520,0xaa009433251f,0x9f008b33251e,0x93008033251d,0x87007533251c,0x86007534251b,0x79006934251a]
  | 34 => #[0x6b005c342519,0x59004b342418,0x58004c352417,0x46003b352416,0x2e0024352415,0x352414,0x362413,0x362412,0x362411,0x372310,0x372410,0x37240f,0x37230e,0x38230e,0x38230d,0x38230c,0x39230a,0x3a2309,0x3a2308,0x3b2306,0x3b2206,0x3c2204,0x3d2202,0x3e2200,0x3f1700,0x401700,0xd000d401701,0x380038411702,0x3d003c411703,0x3d003c411603,0x540053421704,0x590057421705,0x6b0069431606,0x70006d431607,0x7f007c441608,0x840080441609,0x93008d45160a,0xa0009a46160b,0x9f009946150b,0xa5009d46160c,0xb100a947160d,0xb500ab47150e,0xc100b548150f,0xc600b9481510,0xcc00bf491510,0xd100c2491511,0xdc00cb4a1512,0xe700d34b1513,0xe600d14b1413,0xea00d34b1414,0xf500db4c1415,0xf900dd4c1416,0xfe00e14d1416,0x10300e34d1417,0x10d00e94e1418,0x11100eb4e1419,0x11600ee4f1419,0x11b00f04f141a,0x12400f450141b,0x12300ee50131b,0x12c00f151131c,0x13000f151131d,0x13400f352131d,0x13900f352131e]
  | 35 => #[0x13d00f453131e,0x14200f453131f,0x14a00fa541320,0x14f00fa541321,0x1530100551321,0x1570100551322,0x1590106561222,0x15d0106561223,0x166010c571224,0x16e0112581225,0x1720112581226,0x1750118591226,0x17a0118591227,0x17d011d5a1227,0x182011d5a1228,0x18901235b1229,0x18701235b1129,0x18e01285c112a,0x19201285c112b,0x196012d5d112b,0x19a012d5d112c,0x19d01325e112c,0x1a101325e112d,0x19e01325e102d,0x1a401385f112d,0x1a801385f112e,0x1a501385f102e,0x1ac013d60102f,0x1b30141611030,0x1ba0146621031,0x1be0146621032,0x1bc014b630f32,0x1c0014b630f33,0x1c70150640f34,0x1cd0154650f35,0x1d10154650f36,0x1d30159660f36,0x1d20159660e37,0x1d4015e670e37,0x1d7015e670e38,0x1da0162680e38,0x1dd0162680e39,0x1d70162680d39,0x1e00162680e3a,0x1e30166690e3a,0x1dc0166690d3a,0x1df0166690d3b,0x1e1016b6a0d3b,0x1e4016b6a0d3c,0x1dd016b6a0c3c,0x1df016b6a0c3d,0x1e1016f6b0c3d,0x1e4016f6b0c3e,0x1db016f6b0b3e,0x1dd016f6b0b3f,0x1d3016f6b0a3f,0x1d1016b6a0a3f,0x1c5016b6a093f,0x1c3016669093f,0x1c2016669093e,0x1c0016268093e,0x1b3016268083e,0x1b1015e67083e,0x1b0015e67083d]
  | 36 => #[0x1ae015966083d,0x19f015966073d,0x1ad015465083d,0x19c015465073c,0x19b015064073c,0x19a015064073b,0x198014b63073b,0x195014662073a,0x184014662063a,0x183014161063a,0x1820141610639,0x180013d600639,0x17f013d600638,0x17d01385f0638,0x17c01385f0637,0x17a01325e0637,0x16701325e0537,0x16601325e0536,0x165012d5d0536,0x164012d5d0535,0x16201285c0535,0x16001235b0535,0x15f01235b0534,0x14901235b0434,0x147011d5a0433,0x1440118590432,0x1410112580431,0x1400112580430,0x13e010c570430,0x13a010656042f,0x122010656032f,0x121010656032e,0x11f010055032e,0x11f010055032d,0x11d00fa54032d,0x11c00fa54032c,0x11a00f453032c,0x11800f453032b,0xf400f453022b,0x11500ed52032a,0xf200e7510229,0xf200e7510228,0xf000e0500228,0xf000e0500227,0xee00d94f0227,0xed00d94f0226,0xeb00d14e0226,0xea00d14e0225,0xd100d14e0124,0xca00ca4d0124,0xca00ca4d0123,0xc200c24c0123,0xc200c24c0122,0xb900b94b0121,0xb900b94b0120,0xb900b94b0020,0xb100b14a011f,0xb100b14a001e,0xa800a849001e,0xa800a849001d,0xa800a849001c,0x9e009e48001b,0x9e009e48001a,0x94009447001a]
  | 37 => #[0x940094470019,0x890089460018,0x890089460017,0x890089460016,0x7d007d450015,0x7d007d450014,0x700070440013,0x700070440012,0x700070440011,0x610061430011,0x610061430010,0x61006143000f,0x4f004f42000e,0x4f004f42000d,0x4f004f42000c,0x4f004f42000b,0x38003841000b,0x38003841000a,0x380038410009,0x380038410008,0x380038410007,0x400006,0x400005,0x400004,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x3f0001,0x3f0002,0x3f0003,0x3f0004,0x3f0005,0x3f0006,0x3f0007,0x3f0008,0x3f0009,0x3f000a,0x3f000b,0x3f000c,0x3f000d,0x3f000e,0x3f000f,0x3f0010,0x3f0011,0x3f0012,0x3f0013,0x400013,0x400014,0x400015,0x400016,0x400017,0x380038410018,0x380038410019,0x38003841001a,0x38003841001b,0x4f004f42001c,0x4f004f42001d,0x4f004f42001e,0x61006143001f,0x610061430020,0x700070440021,0x700070440022]
  | 38 => #[0x700070440023,0x7d007d450023,0x7d007d450024,0x890089460025,0x890089460026,0x940094470026,0x940094470027,0x940094470028,0x9e009e480028,0x9e009e480029,0xa800a849002a,0xa800a849002b,0xb100b14a002c,0xb900b94b002d,0xb900b94b002e,0xc200c24c002f,0x1060106560138,0x1060106560139,0x10c010c570139,0x112011258013a,0x118011859013b,0x11d011d5a023b,0x12301235b023c,0x12801285c023c,0x12801285c023d,0x12d012d5d023d,0x12d012d5d033d,0x13201325e023d,0x13201325e033d,0x13201325e033e,0x13801385f033e,0x13d013d60033e,0x14f013d60043e,0x14f014161043f,0x14f014662043f,0x14f014b63043f,0x170014b63053f,0x170015064053f,0x171015465053f,0x18b015465063f,0x18c015966063f,0x18b015966063e,0x1a0015966073e,0x1a0015e67073d,0x19f015e67073c,0x1ae015e67083c,0x1ad015e67083b,0x1ab015966083b,0x1aa015966083a,0x1b30159660939,0x1b10159660938,0x1af0154650938,0x1ad0154650937,0x1aa0154650936,0x1b00154650a35,0x1ae0150640a35,0x1ab0150640a34,0x1a6014b630a33,0x1a3014b630a32,0x1a9014b630b32,0x1a60146620b32,0x19d0146620a31,0x1a30146620b31,0x1a00146620b30]
  | 39 => #[0x19d0141610b30,0x19a0141610b2f,0x197013d600b2f,0x194013d600b2e,0x190013d600b2d,0x195013d600c2d,0x19201385f0c2d,0x18f01385f0c2c,0x18801325e0c2b,0x181012d5d0c2a,0x17e012d5d0c29,0x17a01285c0c29,0x17701285c0c28,0x17301285c0c27,0x17301235b0d27,0x16f01235b0d26,0x16c011d5a0d26,0x168011d5a0d25,0x1610118590d24,0x1590112580d23,0x1580112580e22,0x150010c570e21,0x14e010c570d21,0x1480106560e20,0x1400100550e1f,0x13c0100550e1e,0x13400fa540e1d,0x12c00f4530e1c,0x12a00f4530f1b,0x12500ed520f1b,0x12100ed520f1a,0x11800e7510f19,0x11400e7510f18,0x11000e0500f18,0x10700d94f0f17,0x10300d94f0f16,0xf900d14e0f15,0xf500d14e0f14,0xf100cd4d1014,0xed00cd4d1013,0xe300c84c1012,0xd900c24b1011,0xcf00bb4a1010,0xcb00b94a100f,0xc100b349110e,0xb500aa48110d,0xb000a648100c,0xb100a748110c,0xa5009d47110b,0xa1009a47110a,0x99009246110a,0x95008f461109,0x870083451108,0x790076441107,0x750073441206,0x6a0067431206,0x650064431205,0x530052421204,0x4f004f421203,0x380038411202,0x380038411201,0xd000d401201,0x401200,0x3f1200]
  | 40 => #[0x3f1300,0x3e1301,0x3d1302,0x3d1303,0x3c1303,0x3c1304,0x3b1305,0x3a1306,0x3a1307,0x391308,0x391408,0x391409,0x38140a,0x38140b,0x37140c,0x36140d,0x36140e,0x35140f,0x351410,0x351510,0x341511,0x341512,0x331512,0x331513,0x331514,0x321515,0x321616,0x311617,0x311517,0x311618,0x311619,0x301619,0x30161a,0x30161b,0xf000430161c,0x2f161c,0xb00022f161d,0x3e00282f171e,0x3800212e161f,0x3f00282e171f,0x54003a2e1720,0x6500492e1721,0x7500562e1722,0x8200612e1723,0x8400612d1724,0x8800662d1824,0x9400702d1825,0xa000792d1826,0xab00822d1827,0xb6008a2d1828,0xc000922d1829,0xca00992d182a,0xce009e2d192a,0xd700a52d192b,0xe100ab2d192c,0xea00b22d192d,0xf300b82d192e,0xfc00be2d192f,0x10500c32d1930,0x10800c82d1a30,0x11100cd2d1a31,0x11600d22e1a31,0x11e00d72e1a32,0x12700dc2e1a33]
  | 41 => #[0x12f00e12e1a34,0x13400e52f1a34,0x13c00e92f1a35,0x13f00ee2f1b35,0x14700f22f1b36,0x14b00f6301b36,0x15300fa301b37,0x15f0101311b38,0x1670105311b39,0x16e010d321c39,0x1750110321c3a,0x17a0113331c3a,0x1810117331c3b,0x1850119341c3b,0x190011f351c3c,0x1930124351d3c,0x1970127361d3c,0x19e012a361d3d,0x1a2012c371d3d,0x1a5012e381d3d,0x1ac0131381d3e,0x1b00133391d3e,0x1b30139391e3e,0x1b6013b3a1e3e,0x1ba013d3b1e3e,0x1c1013f3b1e3f,0x1c401413c1e3f,0x1c701433d1e3f,0x1ce014b3e1f3f,0x1d1014d3f1f3f,0x1d4014e401f3f,0x1d70150411f3f,0x1da0151421f3f,0x1dd015742203f,0x1e0015943203f,0x1dd0153431f3f,0x1e2015a44203f,0x1dc015944203e,0x1df015a45203e,0x1e1015b46203e,0x1de015b47203d,0x1e1016147213d,0x1e3016348213d,0x1dd016148213c,0x1e0016249213c,0x1e301644a213c,0x1dc01624a213b,0x1df01644b213b,0x1e201694b223b,0x1db01684b223a,0x1de01694c223a,0x1d801674c2239,0x1db01694d2239,0x1d401674d2238,0x1d101674e2237,0x1d3016c4e2337,0x1cd016a4e2336,0x1d0016c4f2336,0x1ca016a4f2335,0x1c401684f2334,0x1c10167502333,0x1bc0169502432,0x1b40163502331,0x1b60167502431]
  | 42 => #[0x1b30166512430,0x1ad016451242f,0x1a7016151242e,0x1a1015e51242d,0x19b015c51242c,0x196015c51252b,0x190015951252a,0x18a0156512529,0x1850152512528,0x17f014f512527,0x179014c512526,0x16f0145502525,0x1730148512525,0x1700147502625,0x16a0144502624,0x163013e502523,0x1650140502623,0x15f013c502622,0x1590138502621,0x14f01314f2620,0x149012d4f261f,0x14401294f261e,0x13a01214e261d,0x134011d4e261c,0x135011e4e271c,0x12f011a4e271b,0x12901154e271a,0x12501114d271a,0x11f010d4d2719,0x11901084d2718,0x10f00ff4c2717,0x10900fb4c2716,0x10300f64c2715,0xfe00f14b2715,0xf900ed4b2714,0xee00e34a2713,0xe800de4a2712,0xe800df4a2812,0xe300da4a2811,0xd700d0492810,0xd200cb49280f,0xc600c048280e,0xb900b447280d,0xb400af47280c,0xa700a346280b,0xa1009e46280a,0x940091452909,0x8e008c452908,0x7f007d442807,0x7f007d442907,0x7a0079442906,0x690068432905,0x640064432904,0x560056422904,0x510051422903,0x3f003f412903,0x390039412902,0x380038412901,0xf000e402901,0x402900,0x3f2900,0x3e2a00,0x3e2a01,0x3d2902]
  | 43 => #[0x3d2a02,0x3c2a03,0x3c2a04,0x3b2a04,0x3b2a05,0x3a2a06,0x3a2a07,0x392a07,0x392a08,0x382a08,0x382a09,0x372a0a,0x362b0b,0x362b0c,0x352a0d,0x352b0d,0x342b0e,0x342b0f,0x332b0f,0x332b10,0x322b11,0x312b12,0x302b13,0x302b14,0x2f2b15,0x2e2c16,0x2e2c17,0x2d2b17,0x2d2c17,0x2c2c18,0x2c2c19,0x2b2c1a,0x2a2c1b,0x2a2c1c,0x292c1c,0x292c1d,0x282c1e,0x272c1f,0x260018272d20,0x262d20,0x2c001b262c21,0x252d21,0x3c002a252d22,0x590044252d23,0x450032242d23,0x60004a242d24,0x4e003a232d24,0x670050232d25,0x570041222d25,0x6e0056222d26,0x74005b212d27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a,0x97007a1f2e2a,0xa700881f2e2b,0x9d007f1e2e2b,0xad008d1e2e2c,0xa400841d2e2c,0xb300911d2e2d,0xb900961c2e2e,0xc700a21c2e2f,0xbf009b1b2e2f]
  | 44 => #[0xcd00a71b2e30,0xc6009f1a2e30,0xd300ab1a2e31,0xcc00a4192e31,0xdc00b3192f32,0xe900be192f33,0xe000b4182e33,0xe200b7182f33,0xef00c2182f34,0xe900bc172f34,0xf500c6172f35,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0x10e00d9152f38,0x11a00e2152f39,0x11d00e6153039,0x12800ef15303a,0x12e00f314303b,0x13900fb14303c,0x13f010015303c,0x14a010815303d,0x14c010c15313d,0x157011415313e,0x15c011816313e,0x166012016313f,0x16b012417313f,0x16f012818313f,0x176012f19323f,0x173012b19313f,0x17a01331a323f,0x17f01361b323f,0x183013a1c323f,0x17901331c323e,0x17d01371d323e,0x181013b1e323e,0x186013e1f323e,0x17c01371f323d,0x182013e20333d,0x187014221333d,0x17d013b21333c,0x181013f22333c,0x185014323333c,0x17c013c23333b,0x180014024333b,0x184014325333b,0x17b013d25333a,0x17f014026333a,0x176013a263339,0x17a013e273339,0x175013b283338,0x1700138293337,0x172013b293437,0x177013e2a3437,0x16e01382a3436,0x172013c2b3436,0x16d01392c3435,0x16401322c3434,0x16901362d3434,0x16401332e3433,0x16001312f3432,0x157012a2f3431,0x15b012e303431,0x157012c313430]
  | 45 => #[0x14e012531342f,0x153012932342f,0x14f012733342e,0x147012233352d,0x14c012634352d,0x142011d34342c,0x143011f34352c,0x140011d35352b,0x13c011b36352a,0x1330114363529,0x1380119373529,0x1300112373528,0x12c010f383527,0x1240108383526,0x1210106393525,0x11800ff393524,0x11d01053a3524,0x11500fe3a3523,0x10d00f63a3522,0x10a00f53b3521,0x10100ee3b3520,0x10700f33c3520,0xff00ec3c351f,0xf700e63c361e,0xf500e53d361d,0xec00dc3d351c,0xed00de3d361c,0xe400d63d361b,0xe300d53e361a,0xda00ce3e3619,0xd200c63e3618,0xc900bf3e3617,0xd100c63f3617,0xc900bf3f3616,0xc000b73f3615,0xb800af3f3614,0xaf00a83f3613,0xa700a03f3612,0xaf00a8403612,0xa700a1403611,0x9f0099403610,0x96009140360f,0x8e008940360e,0x85008140360d,0x7d007940360c,0x74007140360b,0x6b006940360a,0x620060403609,0x590057403608,0x4f004e403607,0x50004e403707,0x460045403706,0x3c003b403605,0x320031403704,0x270027403703,0x1c001c403702,0xf000f403701,0x403700,0x3f3700,0x3f3701,0x3f3702,0x3e3703,0x3e3704,0x3d3705]
  | 46 => #[0x3d3706,0x3d3707,0x3c3708,0x3c3709,0x3c370a,0x3b370b,0x1e001b3b370c,0xe000b3a370d,0x32002e3a370e,0x2d002939370f,0x44003f393710,0x42003d383711,0x55004f383712,0x56004f373813,0x66005f373814,0x55004e363714,0x67005f363815,0x690060353816,0x78006e353817,0x7a006f343818,0x88007d343819,0x7c0071333819,0x8a007e33381a,0x8d008132381b,0x9a008d32381c,0x90008331381c,0x9e008f31381d,0xa1009230381e,0xae009d30381f,0xa500952f381f,0xa900982e3820,0xb500a32e3821,0xb900a62d3822,0xbe00a92c3823,0xc200ad2b3824,0xce00b82b3825,0xc700b02a3825,0xd300bb2a3826,0xd700bf293827,0xd000b8283827,0xdc00c2283828,0xe100c6273829,0xe600ca26382a,0xeb00ce25382b,0xf000d124382c,0xf600d523382d,0xfb00d922382e,0x10100de21382f,0x10600e2203830,0x11200eb203831,0x10c00e61f3831,0x11400ec1e3932,0x11700ee1d3833,0x11900f11d3933,0x11f00f51c3934,0x11d00f21c3834,0x11a00f01b3934,0x12500f91b3935,0x12000f41a3935,0x12b00fd1a3936,0x12600f8193936,0x1310102193937,0x12c00fd183937,0x1370106183938]
  | 47 => #[0x1320101173938,0x13e010a173939,0x1380106163939,0x13f010a15393a,0x13a010514393a,0x145010f14393b,0x140010a13393b,0x14c011313393c,0x147010e12393c,0x142010a11393c,0x14d011311393d,0x148010e10393d,0x154011810393e,0x15f012010393f,0x13b010512393b,0x134010113393a,0x12e00fc143939,0x12200f2143938,0x12800f7153938,0x11c00ed153937,0x11500e9163936,0x10900de163935,0x10f00e4173935,0x10200d9173934,0x10800df183934,0xfc00d4183933,0xf500d0193932,0xe800c4193931,0xef00cb1a3931,0xe200bf1a3930,0xe900c61b3930,0xd500b51c392e,0x1d0014303817,0x13000d313815,0x13000d323815,0x90006333813,0x30002343812,0x353811,0x353810,0x36380f,0x37380e,0x37380d,0x38380c,0x39380b,0x39380a,0x3a3809,0x3a3808,0x3b3808,0x3b3807,0x3c3806,0x3c3805,0x3d3804,0x3d3803,0x3e3802,0x3e3801,0x3f3801,0x3f3800,0x403800,0xf000f403801,0x3a003a413802,0x400040413803,0x470047413804,0x4f004e413805,0x650064423806]
  | 48 => #[0x6c006a423807,0x730071423808,0x840082433809,0x8b008943380a,0x92009043380b,0x9a009643380c,0xa1009d43380d,0xa800a443380e,0xb700b244380f,0xb600b144370f,0xbe00b8443810,0xc500bf443811,0xc500be443711,0xcc00c5443712,0xd300cb443713,0xda00d1443714,0xe100d8443715,0xe800de443716,0xf000e5443717,0xf700eb443718,0xfe00f1443719,0x10500f844371a,0x10d00fe44371b,0x114010444371c,0x11b010a44371d,0x122011044371e,0x12a011744371f,0x131011d443720,0x134011e433721,0x13b0125433722,0x143012b433723,0x14a0131433724,0x146012d423724,0x14e0133423725,0x1550139423726,0x15d013e423727,0x15b013d423627,0x1600141413728,0x1680147413729,0x1670145413629,0x16a014740362a,0x172014d40362b,0x175014f3f362c,0x17d01553f362d,0x18101573e362e,0x188015c3e362f,0x18c015e3d3630,0x19001603c3631,0x19801663c3632,0x19401633b3632,0x19c01683b3633,0x1a0016a3a3634,0x1a4016d393635,0x1a10169383635,0x1a9016f383636,0x1ad0171373637,0x1ab016f373537,0x1b20173363638,0x1ac016e353538,0x1b40173353539,0x1b10170343539,0x1b9017634353a,0x1b5017233353a,0x1b2016f32353a]
  | 49 => #[0x1ba017532353b,0x1b7017231353b,0x1bf017731353c,0x1bb017430353c,0x1b801712f353c,0x1c001762f353d,0x1bd01732e353d,0x1b901702d353d,0x1be01732c353e,0x1bc01702c343e,0x1ba01702b353e,0x1b8016d2b343e,0x1b5016a2a343e,0x1ba016c29343f,0x1b6016928343f,0x1b2016627343f,0x1af016326343f,0x1ab016025343f,0x1a7015c24343f,0x1a3015923343f,0x19d015222333f,0x190014921333e,0x18c014520333e,0x17e013b1f333d,0x17001301e333c,0x16601281e333b,0x16401251e323b,0x16001211d323b,0x155011a1d323a,0x14b01121d3239,0x141010a1d3238,0x13601021d3237,0x12c00f91d3236,0x12100f11d3235,0x11e00ee1d3135,0x11500e81d3234,0x11300e51d3134,0x10800db1d3133,0xfc00d21d3132,0xf600ce1e3131,0xea00c41e3130,0xde00b91e312f,0xd100ae1e312e,0xd800b51f312e,0xcb00aa1f312d,0xbd009e1f312c,0xc500a520312c,0xb8009920312b,0xa6008920302a,0xaf009221302a,0xa00085213029,0x900076213028,0x9a0080223028,0x8a0071223027,0x770060223026,0x84006c233026,0x71005b233025,0x6a0055243024,0x52003f243023,0x63004f253023,0x4a0038253022,0x410030263021,0xc0003263020,0x380028273020]
  | 50 => #[0x272f1f,0x28001a282f1f,0x282f1e,0x292f1d,0x292f1c,0x2a2f1c,0x2a2f1b,0x2b2f1a,0x2c2f19,0x2c2f18,0x2d2f17,0x2e2f17,0x2e2f16,0x2e2e15,0x2f2f15,0x302f14,0x302e13,0x312e12,0x322e11,0x322e10,0x332e0f,0x342e0f,0x342e0e,0x342e0d,0x352e0d,0x362e0c,0x362e0b,0x372e0a,0x382e09,0x382e08,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05,0x3b2d05,0x3c2d04,0x3c2d03,0x3d2d02,0x3e2d01,0x3e2d00,0x3f2d00,0x402d00,0xf000f402d01,0x380038412c01,0x390039412d02,0x510051422d03,0x510051422c03,0x570056422c04,0x6a0069432c05,0x750074442c05,0x7a0079442c06,0x8a0088452c07,0x8f008d452c08,0x9d009a462c09,0xaa00a7472c0a,0xb000ac472c0b,0xb700b3482c0b,0xbc00b8482b0c,0xc800c3492c0d,0xce00c8492c0e,0xd400ce4a2b0e,0xd900d34a2b0f,0xe400dd4b2b10]
  | 51 => #[0xea00e24b2b11,0xef00e74c2b11,0xf500ec4c2b12,0xfa00f04c2b13,0x10000f64d2b13,0x10500fa4d2b14,0x11001034e2b15,0x11a010d4f2b16,0x119010c4f2a16,0x11f01114f2b17,0x12a011a502b18,0x12e011d502a19,0x1380125512a1a,0x13e012a512a1b,0x142012e522a1b,0x1480132522a1c,0x14d0136522a1d,0x157013e532a1e,0x15d0142532a1f,0x1600145542a1f,0x1660149542a20,0x1650147542920,0x16f0150552a21,0x1750154552a22,0x1740152552922,0x17a0156552923,0x17d0159562923,0x183015d562924,0x1890160562925,0x1920167572926,0x198016a572927,0x19e016d572928,0x1a10170582928,0x1a70173582929,0x1a50171582829,0x1ac017658292a,0x1b1017758282b,0x1b4017959282b,0x1ba017c59282c,0x1c0017f59282d,0x1c6018159282e,0x1cc018459282f,0x1d401895a2830,0x1d901875a2731,0x1df01895a2732,0x1e4018b5a2733,0x1ea018d5a2734,0x1f0018f5a2735,0x1f601915a2736,0x1f4018f592736,0x1fc01935a2737,0x1f8018c592637,0x1fe018e592638,0x204018f592639,0x20a019159263a,0x207018f58263a,0x205018a58253a,0x20d019158263b,0x209018a57253b,0x20f018b57253c,0x212018b56253d,0x210018a55253d,0x216018b55253e,0x213018655243e]
  | 52 => #[0x211018454243e,0x20e018353243e,0x212018452243f,0x20f018251243f,0x20d017c51233f,0x20d018150243f,0x20a017b50233f,0x208017a4f233f,0x20501794e233f,0x20301784d233f,0x20001774c233f,0x1fd01714c223f,0x1fb01704b223f,0x1f5016e4b223e,0x1f2016d4a223e,0x1ef016b49223e,0x1ec016a48223e,0x1de016046213d,0x1d5015c45213c,0x1d2015b44213c,0x1c8015743213b,0x1c6015143203b,0x1c3015042203b,0x1bc014d42203a,0x1b9014b41203a,0x1b20149412039,0x1af0147402039,0x1a501423f2038,0x1a2013d3f1f38,0x19b013d3e2037,0x19801383e1f37,0x19101353e1f36,0x18d01323d1f36,0x187012f3d1f35,0x183012c3c1f35,0x17c01293c1f34,0x17801263b1f34,0x17101223b1f33,0x16a011f3b1f32,0x16301173a1e32,0x15c01133a1e31,0x15501103a1e30,0x150010c391e30,0x1490108391e2f,0x1420103391e2e,0x13d0100381e2e,0x13500fb381e2d,0x13300f7381d2d,0x12c00f3381d2c,0x12700ee371d2c,0x11f00e9371d2b,0x11700e4371d2a,0x10f00df371d29,0x10200d5361d28,0xfa00cf361d27,0xef00c6361c26,0xe700c0361c25,0xdf00ba361c24,0xd600b3361c23,0xce00ad361c22,0xc500a6361c21,0xbd009f351c21,0xbc009f361c20,0xb9009c361b20]
  | 53 => #[0xb00095361b1f,0x9d0084351b1e,0xa7008d361b1e,0x9d0085361b1d,0x92007c361b1c,0x880073361b1b,0x7c0069361b1a,0x70005e361b19,0x600050361a18,0x510042361a17,0x3f0032361a16,0x540045371a16,0x430036371a15,0x2d0022371a14,0x371a13,0x371a12,0x14000c381a12,0x381a11,0x381910,0x38190f,0x39190e,0x39190d,0x39190c,0x39190b,0x3a190b,0x3a190a,0x3b1909,0x3b1808,0x3b1807,0x3c1806,0x3c1805,0x3d1804,0x3d1803,0x3e1802,0x3e1801,0x380038411701,0x4f004f421603,0x7b0078441607,0x8e0089451609,0x9b009646160a,0xac00a547160c,0xbc00b248150e,0xc800bc49150f,0xd300c54a1510,0xd700c84a1511,0xe200d04b1512,0xeb00d64c1413,0xf000d84c1414,0xfa00df4d1415,0x10300e54e1416,0x10800e74e1417,0x11100ed4f1418,0x11b00f2501419,0x12400f651141a,0x12800f751141b,0x12700f051131b,0x13000f252131c,0x13900f453131d,0x14100fa54131e,0x14600fa54131f,0x14e0100551320,0x1560106561321,0x15b0106561322,0x15d010c571222]
  | 54 => #[0x161010c571223,0x1690112581224,0x1710118591225,0x179011d5a1226,0x18101235b1227,0x18501235b1228,0x18d01285c1229,0x18a01285c1129,0x191012d5d112a,0x1a101385f102d,0x1ab013d60112e,0x1a8013d60102e,0x1af014161102f,0x1b60146621030,0x1c0014b631032,0x1c30150640f33,0x1c90154650f34,0x1e20166690d3c,0x1db0166690c3c,0x1e2016b6a0c3e,0x1d9016b6a0b3e,0x1db016b6a0b3f,0x1cf0166690a3f,0x1da0166690b3f,0x1ce0162680a3f,0x1c2016268093f,0x1c0015e67093f,0x1bd015966093e,0x1ae015465083e,0x1ad015064083e,0x1ab015064083d,0x1a9014b63083d,0x19b014b63073d,0x198014662073c,0x196014161073c,0x195014161073b,0x193013d60073b,0x191013d60073a,0x18001385f063a,0x17d01325e0639,0x17b012d5d0639,0x179012d5d0638,0x17701285c0638,0x17601285c0637,0x17401235b0637,0x16301235b0537,0x15f011d5a0536,0x15e011d5a0535,0x15c0118590535,0x15a0112580535,0x1580112580534,0x1440112580434,0x142010c570433,0x13e0106560432,0x13b0100550431,0x13700fa540430,0x13300f453042f,0x11c00f453032f,0x11900ed52032e,0x11800ed52032d,0x11600e751032d,0x11500e751032c,0x11200e050032c,0x11000e050032b]
  | 55 => #[0xf200e050022b,0x10c00d94f032a,0xed00d14e0229,0xec00d14e0228,0xea00ca4d0228,0xe900ca4d0227,0xe500c24c0226,0xe000b94b0225,0xb900b94b0124,0xb100b14a0123,0xb100b14a0122,0xae00a8490122,0xae00a8490121,0xae00a8490120,0x9e009e480020,0xab009e48011f,0x94009447001e,0x94009447001d,0x89008946001c,0x89008946001b,0x89008946001a,0x7d007d45001a,0x7d007d450019,0x700070440018,0x700070440017,0x700070440016,0x610061430015,0x610061430014,0x610061430013,0x4f004f420012,0x4f004f420011,0x4f004f420010,0x4f004f42000f,0x38003841000f,0x38003841000e,0x38003841000d,0x38003841000c,0x40000a,0x400009,0x400008,0x400007,0x40000b,0x40000c,0x40000d,0x40000e,0x40000f,0x400010,0x380038410011,0x380038410012,0x380038410013,0x380038410014,0x4f004f420015,0x4f004f420016,0x4f004f420017,0x4f004f420018,0x610061430018,0x610061430019,0x61006143001a,0x70007044001b,0x70007044001c,0x70007044001d,0x7d007d45001d,0x7d007d45001e,0x7d007d45001f]
  | 56 => #[0x89008946001f,0x890089460020,0x890089460021,0x940094470022,0x940094470023,0x9e009e480023,0x9e009e480024,0xa800a8490025,0xa800a8490026,0xb100b14a0027,0xb100b14a0028,0xb900b94b0028,0xb900b94b0029,0xc200c24c002a,0xc200c24c002b,0xca00ca4d002b,0xca00ca4d002c,0xd100d14e002c,0xd100d14e002d,0xe000e050002f,0xe000e0500030,0x1180118590138,0x11d011d5a0139,0x12301235b0139,0x12301235b013a,0x12801285c013a,0x12801285c013b,0x12d012d5d013b,0x12d012d5d023b,0x13201325e023b,0x13201325e023c,0x13801385f023c,0x13d013d60023d,0x13d013d60033d,0x141014161033d,0x141014161023d,0x146014662033e,0x14b014b63033e,0x14f014b63043e,0x150015064043f,0x154015465043f,0x159015966043f,0x171015966053f,0x171015e67053f,0x18c015e67063f,0x18d016268063f,0x18d016268063e,0x1a2016268073e,0x1a1016268073d,0x1a0016268073c,0x1b0016268083c,0x1ae016268083b,0x1ad016268083a,0x1ab015e67083a,0x1b5015e670939,0x1b3015e670938,0x1af0159660937,0x1ac0159660936,0x1a80150640a33,0x17001235b0c27,0x1640118590d25,0x15d0112580d24,0x154010c570e22,0x14a0106560d21]
  | 57 => #[0x1440100550e20,0x13800fa540e1e,0x13000f4530e1d,0x11d00e7510f1a,0x11400e0500f19,0x10b00d94f0f18,0xfd00d14e0f16,0xf000ca4d0f14,0xe700c94c1013,0xdd00c34b1012,0xd300bd4a1011,0xc400b349100f,0xa9009e47100c,0xaa00a047110c,0x8c0086451109,0x7d0079441108,0x3b1306,0x3a1308,0x3a1408,0x39140a,0x38140c,0x37140d,0x37140e,0x36140f,0x361410,0x361510,0x351511,0x351512,0x341513,0x341514,0x341515,0x331515,0x331616,0x331617,0x331517,0x331618,0x321619,0x19000b32161a,0x3a002732161b,0x38002431161c,0x4e003731161d,0x63004a31171e,0x6e005231161f,0x71005731171f,0x7f0062311720,0x800061301721,0x8c006b301722,0x970075301723,0xa2007d301724,0xa60081301824,0xb00089301825,0xba0091301826,0xc40098301827,0xcd009f301828,0xd700a6301829,0xe000ac30182a,0xe300b030192a,0xec00b630192b,0xf400bc30192c,0xfd00c230192d,0x10300c731192d,0x10b00cc31192e,0x11300d131192f,0x11b00d6311930]
  | 58 => #[0x11e00db311a30,0x12600df311a31,0x12b00e3321a31,0x13300e8321a32,0x13b00ec321a33,0x14700f4331a34,0x14e00f7331a35,0x15200fd331b35,0x1560100341b35,0x15d0104341b36,0x169010a351b37,0x170010d351b38,0x1740110361b38,0x17b0113361b39,0x17e0119361c39,0x182011b371c39,0x189011e371c3a,0x18d0121381c3a,0x1940123381c3b,0x1980126391c3b,0x1a2012a3a1c3c,0x1a601303a1d3c,0x1a901333b1d3c,0x1b001353b1d3d,0x1b301373c1d3d,0x1b701393d1d3d,0x1bd013b3d1d3e,0x1c1013c3e1d3e,0x1c401433e1e3e,0x1c701453f1e3e,0x1cb0146401e3e,0x1d10148401e3f,0x1d40149411e3f,0x1d7014b421e3f,0x1df0154441f3f,0x1e20155451f3f,0x1e50157461f3f,0x1e80158471f3f,0x1eb015e47203f,0x1ed015f48203f,0x1ea0159481f3f,0x1f0016149203f,0x1ea015f49203e,0x1ec01614a203e,0x1ef01624b203e,0x1ec01624c203d,0x1ee01684c213d,0x1f101694d213d,0x1eb01684d213c,0x1ee01694e213c,0x1ea01694f213b,0x1ed016f4f223b,0x1e9016f50223a,0x1e6016f512239,0x1e0016d512238,0x1e3016f522238,0x1dc016d522237,0x1df0173522337,0x1d90171522336,0x1d50171532335,0x1cf016f532334,0x1c9016d532333,0x1c80171542432,0x1c0016b542331]
  | 59 => #[0x1c2016f542431,0x1bc016d542430,0x1b6016b54242f,0x1b0016854242e,0x1aa016654242d,0x1a5016354242c,0x1a0016454252b,0x19a016154252a,0x191015b532529,0x195015e542529,0x18b0158532528,0x1860155532527,0x1800152532526,0x17a014e532525,0x17b0151532625,0x172014a522624,0x16b0144522523,0x16c0146522623,0x1660143522622,0x15d013c512621,0x1570138512620,0x151013451261f,0x148012c50261e,0x142012950261d,0x13c012550261c,0x13d012650271c,0x133011e4f271b,0x12e011a4f271a,0x12301114e2719,0x11e010d4e2718,0x11401044d2717,0x10e01004d2716,0x10800fb4d2715,0xfe00f24c2714,0xf300e84b2713,0xee00e44b2712,0xee00e44b2812,0xdd00d64a2810,0xcc00c649280e,0xc000bb48280d,0xbb00b648280c,0xae00ab47280b,0x9c009a462909,0x890087452807,0xe600ba192e33,0xf600c8192f34,0xfc00cc182f35,0x10800d6182f36,0x11400e0182f37,0x10e00da172f37,0x11900e3172f38,0x12500ec172f39,0x12800f0173039,0x13300f817303a,0x13e010117303b,0x149010917303c,0x153011117303d,0x158011518303d,0x15a011918313d,0x165012018313e,0x169012419313e,0x178012f1a313f,0x17c01331b313f,0x18001371c313f]
  | 60 => #[0x187013e1d323f,0x184013a1d313f,0x18b01411e323f,0x18f01451f323f,0x193014820323f,0x18e014521323e,0x192014922323e,0x196014c23323e,0x18c014623323d,0x193014d24333d,0x197015025333d,0x18e014a25333c,0x192014d26333c,0x196015127333c,0x18c014b27333b,0x190014e28333b,0x194015229333b,0x18c014b29333a,0x190014f2a333a,0x18b014c2b3339,0x18f01502c3339,0x186014a2c3338,0x18a014d2d3338,0x18101472d3337,0x183014a2d3437,0x187014d2e3437,0x182014b2f3436,0x187014e303436,0x17e0148303435,0x17a0146313434,0x17e0149323434,0x1750143323433,0x1790147333433,0x1710141333432,0x168013a333431,0x16d013e343431,0x169013c353430,0x160013635342f,0x165013a36342f,0x15c013336342e,0x161013737342e,0x15a013337352d,0x155012f38342c,0x156013138352c,0x14e012a38352b,0x152012f39352b,0x14a012839352a,0x14701263a3529,0x13e01203a3528,0x14301243b3528,0x13b011e3b3527,0x13301173b3526,0x138011c3c3526,0x13001153c3525,0x128010f3c3524,0x12d01143d3524,0x125010d3d3523,0x11d01063d3522,0x11a01053e3521,0x11200fe3e3520,0x10a00f73e351f,0x11000fd3f351f,0x10900f73f361e,0x10100f13f361d]
  | 61 => #[0xf800e93f351c,0xf900ea3f361c,0xff00ef40361c,0xf700e940361b,0xf000e240361a,0xe800db403619,0xe000d4403618,0xd800cd403617,0xde00d3413617,0xd600cc413616,0xce00c5413615,0xc600be413614,0xbf00b7413613,0xb700b0413612,0xaf00a8413611,0xa700a1413610,0x9f009a41360f,0x97009241360e,0x8f008b41360d,0x87008341360c,0x7f007c41360b,0x77007441360a,0x6e006c413609,0x660065413608,0x5e005d413607,0x5f005d413707,0x570055413706,0x4f004e413605,0x3e3702,0x3d3704,0x3c3707,0x3b3709,0x3b370a,0x3a370b,0x3a370c,0x39370d,0x39370e,0x38370f,0x373710,0x260021373711,0x41003b373712,0x24001e363712,0x42003c363813,0x43003c353814,0x41003a353714,0x580050353815,0x44003d343815,0x590051343816,0x5b0052333817,0x5e0054323818,0x6f0065323819,0x610057313819,0x73006731381a,0x76006a30381b,0x86007830381c,0x7a006d2f381c,0x89007b2f381d,0x8d007e2e381e,0x9100812d381f,0x9600852c3820,0xa400922c3821,0xa800952b3822,0xad00992a3823,0xb2009d293824]
  | 62 => #[0xbf00a9293825,0xb700a1283825,0xbc00a5273826,0xc900b0273827,0xc100a9263827,0xce00b4263828,0xc600ad253828,0xd300b8253829,0xcc00b1243829,0xd800bc24382a,0xd100b523382a,0xde00c123382b,0xd700ba22382b,0xe300c522382c,0xdc00be21382c,0xe900c921382d,0xe200c220382d,0xee00cd20382e,0xe800c71f382e,0xf400d21f382f,0xee00cb1e382f,0xfa00d61e3830,0x10000da1d3831,0xfa00d41c3831,0x10800e11c3932,0x10200db1b3932,0x10c00e31b3833,0x10800e01a3933,0x11400ea1a3934,0x10c00e2193834,0x10e00e5193934,0x11400e9183935,0x12000f3183936,0x11b00ee173936,0x12700f8173937,0x12100f3163937,0x10200da193933,0xfc00d61a3932,0xf500d11b3931,0xef00cc1c3930,0xdc00bc1d392e,0xe300c31e392e,0x310028313817,0x2a0022333815,0x90006343813,0x30002353812,0x363811,0x363810,0x37380f,0x38380d,0x39380c,0x3a380a,0x3b3809,0x3c3807,0x3d3805,0x3e3803,0x1c001c403802,0x570056413806,0x5f005d413807,0x7a0078423809,0x82007f42380a,0x89008642380b,0x91008d42380c,0x98009542380d]
  | 63 => #[0xa0009c42380e,0xa800a342380f,0xa700a242370f,0xaf00aa423810,0xbe00b8433811,0xbe00b7433711,0xc500be433712,0xcc00c5433713,0xd400cb433714,0xdb00d2433715,0xe300d9433716,0xe400da423717,0xec00e0423718,0xf300e7423719,0xfb00ed42371a,0x10300f442371b,0x10a00fa42371c,0x112010142371d,0x114010341371e,0x11c010941371f,0x1240110413720,0x12b0116413721,0x1270112403721,0x12e0118403722,0x136011e403723,0x13e0125403724,0x13901203f3724,0x14101263f3725,0x148012d3f3726,0x14c012e3e3727,0x14b012d3e3627,0x15301353e3728,0x15b013b3e3729,0x15601353d3629,0x15d013b3d362a,0x161013d3c362b,0x165013f3b362c,0x16d01453b362d,0x17001473a362e,0x178014d3a362f,0x174014a39362f,0x17c0150393630,0x1800152383631,0x1880158383632,0x1840154373632,0x18d015a373633,0x1890157363633,0x191015d363634,0x18d0159353634,0x195015f353635,0x191015b343635,0x19a0161343636,0x196015e333636,0x19e0164333637,0x19a0160323637,0x199015e323537,0x19f0163313638,0x19d0160313538,0x199015d303538,0x1a20163303539,0x19e01602f3539,0x1a701652f353a,0x1a301622e353a,0x1a801652d353b]
  | 64 => #[0x1a401612c353b,0x1ad01672c353c,0x1a901642b353c,0x1a501612a353c,0x1aa016329353d,0x1a7016028353d,0x1af016628353e,0x1ac016327353e,0x1aa016027343e,0x1a8016026353e,0x1a6015d26343e,0x1a2015925343e,0x1a0015622343f,0x19c015221343f,0x198014f20343f,0x194014b1f343f,0x19001481e343f,0x18d01451e333f,0x18901411d333f,0x180013a1d333e,0x17b01361c333e,0x171012f1c333d,0x16d012b1b333d,0x16301241b333c,0x15e01201a333c,0x15401181a333b,0x15201151a323b,0x147010d1a323a,0x13c01041a3239,0x13200fc1a3238,0x12600f31a3237,0x11b00ea1a3236,0x11000e11a3235,0x10d00de1a3135,0x10400d71a3234,0x10700da1b3134,0xfc00d01b3133,0xef00c61b3132,0xe300bb1b3131,0xe900c21c3131,0xdd00b71c3130,0xcf00ab1c312f,0xc900a71d312e,0xbb009a1d312d,0xc300a21e312d,0xb500961e312c,0xa600881e312b,0xaf00911f312b,0x9d00801f302a,0x96007b203029,0x85006b203028,0x7e0066213027,0x5a0046233024,0xc200bd482c0d,0xcd00c8492b0e,0xd300cd492b0f,0xdf00d74a2b10,0x10b00ff4d2b15,0x11501084e2b16,0x11501074e2a16,0x11b010c4e2b17,0x12501154f2b18,0x12a01194f2a19,0x1340121502a1a]
  | 65 => #[0x13a0126502a1b,0x144012e512a1c,0x1490132512a1d,0x153013a522a1e,0x159013e522a1f,0x1620146532a20,0x1610144532920,0x168014a532a21,0x16e014d532a22,0x171014f542922,0x1760153542923,0x17c0157542924,0x185015d552925,0x18b0161552926,0x1910164552927,0x1970168552928,0x19a016b562928,0x1a0016e562929,0x19f016b562829,0x1a6017156292a,0x1ab017256282b,0x1b1017556282c,0x1b4017757282c,0x1ba017a57282d,0x1c0017d57282e,0x1c6018057282f,0x1cc0182572830,0x1d00181572731,0x1d60184572732,0x1dc0186572733,0x1e20188572734,0x1e50188562735,0x1ec018a562736,0x1f2018c562737,0x1f00188562637,0x1f6018a562638,0x1f30188552638,0x1f9018a552639,0x1fd018a54263a,0x1fb018554253a,0x203018c54263b,0x200018a53263b,0x1fe018553253b,0x204018753253c,0x202018552253c,0x208018752253d,0x205018551253d,0x209018650253e,0x207018050243e,0x204017f4f243e,0x202017e4e243e,0x208017f4e243f,0x205017e4d243f,0x203017d4c243f,0x1fd01754b233f,0x1fb01744a233f,0x1f8017349233f,0x1f6017148233f,0x1f3017047233f,0x1f0016a47223f,0x1ed016946223f,0x1e7016746223e,0x1e4016645223e,0x1e1016444223e]
  | 66 => #[0x1df016343223e,0x1d2015942213d,0x1d0015841213d,0x1cd015640213d,0x1c6015440213c,0x1c301513f213c,0x1b8014d3e213b,0x1b601483e203b,0x1b201453d203b,0x1ab01433d203a,0x1a801403c203a,0x1a1013d3c2039,0x19d013b3b2039,0x19601383b2038,0x19201353a2038,0x19001303a1f38,0x18b01323a2037,0x185012a391f37,0x17e0127391f36,0x17a0124381f36,0x1720120381f35,0x16e011d371f35,0x1670119371f34,0x1600115371f33,0x15b0112361f33,0x154010d361f32,0x1510109361e32,0x14a0105361e31,0x13d00fc351e30,0x13600f8351e2f,0x12e00f3351e2e,0x12900ef341e2e,0x12100e9341e2d,0x11f00e6341d2d,0x11700e1341d2c,0x10f00db341d2b,0x10900d6331d2b,0x10100d0331d2a,0xf800ca331d29,0xf000c4331d28,0xe700be331d27,0xdc00b4331c26,0xd300ad331c25,0xc900a6331c24,0xc0009f331c23,0xb60097331c22,0xac008f331c21,0xa20086331c20,0x9f0083331b20,0x95007a331b1f,0x890071331b1e,0x7d0066331b1d,0x70005b331b1c,0x70005c341b1b,0x61004f341b1a,0x510041341b19,0x3a002b341a18,0x3c002e351a17,0x210015351a16,0x351a15,0x351a14,0x361a13,0x361a12,0x361a11]
  | 67 => #[0x371910,0x37190f,0x37190e,0x38190e,0x38190d,0x38190c,0x39190a,0x3a1909,0x3a1808,0x3b1806,0x3c1804,0x3d1802,0x3e1700]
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
  k < 4301 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4288 : ∀ i : Fin 13, validPacked (4288+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4301) : validPacked i := by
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
  have hh := validCert_4288 ⟨i-4288,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,1536,128⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150015001400140013001200110010000f000f000e000d000c000c000b,0x2500240023002200210020001f001e001d001c001b001b001a001900180017,0x3200310030002f002e002d002d002d002c002b002a00290028002700270026,0x3e003e003d003d003c003b003b003a00390038003700360035003500340033,0x47004600460046004500450044004300430042004100410040003f003f003f,0x51005000500050004f004e004e004e004d004c004b004b004a004900480048,0x56005600550055005500550054005400530053005300530053005200510051,0x59005900590059005900590059005800580057005600560056005600560056,0x5e005d005c005c005c005c005c005b005b005b005b005a005a005b005a005a,0x6500640064006300620062006100610060005f005f005f005e005e005e005e,0x6e006e006d006c006b006b006b006a00690069006800670067006600660065,0x7a007a007a007900790078007700760075007500740073007200710070006f,0x8700860086008500840083008200810080007f007e007d007d007c007b007b,0x95009500940093009200910090008f008e008d008c008b008a008900880087,0xa100a000a0009f009e009d009d009c009b009a009900980098009700970096,0xae00ae00ad00ac00ab00aa00a900a800a700a700a600a500a500a400a300a2,0xbb00bb00ba00b900b900b800b800b700b600b500b400b300b200b100b000af,0xc900c800c700c600c500c400c300c200c100c000c000c000bf00be00bd00bc,0xd400d300d300d200d200d100d000d000cf00ce00cd00cc00cb00ca00ca00c9,0xe100e000df00df00de00dd00dc00db00db00da00d900d900d800d700d600d5,0xec00eb00ea00e900e800e700e700e600e500e500e400e400e300e200e200e1,0xf700f700f600f600f500f500f400f400f300f300f200f100f000ef00ee00ed,0x10301030102010201010100010000ff00ff00fe00fd00fc00fb00fa00f900f8,0x10d010d010c010c010b010a010a010901080107010601060106010501050104,0x114011401130113011201110111011101100110010f010f010f010e010e010e,0x11a011a01190119011901180118011801170117011701170116011501150114,0x11d011d011d011d011c011c011c011c011c011b011b011b011b011b011a011a,0x121012101200120011f011f011f011f011f011f011f011f011e011e011d011d,0x126012601250125012501250124012401230123012201220122012201220121,0x12d012d012d012c012c012b012a012a01290129012901280127012701270126,0x13801370137013601350134013401330132013101310130012f012f012e012e,0x14501440143014201410140013f013e013d013c013c013b013a013a013a0139,0x14f014e014d014c014c014b014b014a01490149014801480147014601460145,0x15c015c015b015b015a01590158015701560156015501540153015201510150,0x16a01690168016701670166016501640163016201610160015f015e015e015d,0x177017601750174017401730172017201710170016f016e016d016c016c016b,0x18401830182018101810180017f017f017e017d017c017b017a017901790178,0x1910190018f018f018e018d018c018b018b018a018901880187018601860185,0x19c019c019b019b019a01990199019801980197019601950194019301930192,0x1a601a501a501a401a401a301a201a101a101a001a0019f019f019e019e019d,0x1af01af01ae01ae01ad01ac01ac01ab01ab01aa01a901a801a801a701a701a7,0x1b801b801b701b701b701b601b501b401b301b301b301b201b101b001b001b0,0x1c201c201c101c101c001c001c001bf01be01be01bd01bc01bb01ba01b901b8,0x1cc01cb01ca01ca01c901c901c801c701c701c601c501c501c501c401c401c3,0x1d201d101d101d101d001d001d001cf01cf01cf01ce01ce01cd01cd01cd01cc,0x1db01db01da01d901d901d801d701d701d601d501d501d501d401d401d301d2,0x1e501e401e401e301e301e201e101e001e001df01de01dd01dd01dc01dc01dc,0x1ee01ed01ec01ec01eb01eb01eb01ea01ea01ea01e901e901e801e701e601e6,0x1f501f501f501f401f301f301f201f101f101f001f001f001ef01ef01ef01ee,0x1fd01fd01fc01fc01fb01fb01fa01fa01f901f901f801f801f701f701f601f6,0x208020802070207020602050205020402040203020302020201020001ff01fe,0x215021502140213021202110210020f020e020e020d020c020b020a020a0209,0x22102200220021f021e021e021d021c021c021b021a02190218021702170216,0x22f022e022e022d022c022b022a022902280227022602250224022302230222,0x23f023e023d023c023b023a0239023802370236023502340233023202310230,0x24c024b024b024a024902480247024602460245024402430242024102410240,0x25902580258025702560255025402530252025102510250024f024e024e024d,0x268026702660265026402640263026202610260025f025e025d025c025b025a,0x2730272027102710270026f026f026e026e026d026c026b026a026902690268,0x27e027d027d027d027c027c027b027b027a0279027902780277027602750274,0x2850284028402840283028302830282028202820282028102810280027f027f,0x28b028a028a028a028a02890289028902890289028702880287028702860285,0x29102900290029002900290028f028f028f028f028e028e028e028c028d028c,0x298029702960295029502950294029402940293029302930293029102920291,0x2a202a102a002a0029f029f029e029d029d029d029c029b029a029a02990298,0x2ab02ab02ab02aa02aa02a902a902a902a802a702a602a602a502a402a302a2,0x2b502b502b402b302b202b202b202b102b102b002af02af02ae02ae02ad02ac,0x2c002bf02bf02be02be02bd02bd02bc02bb02ba02b902b802b802b702b602b6,0x2cb02ca02ca02c902c802c802c702c602c502c502c402c402c302c202c202c1,0x2d702d702d602d502d402d302d202d102d002d002d002cf02ce02cd02cd02cc,0x2e302e202e202e102e002e002df02de02de02dd02dc02db02da02d902d902d8,0x2ef02ee02ee02ed02ec02ec02eb02ea02e902e902e802e802e702e602e502e4,0x2f902f802f802f702f602f502f502f402f402f302f202f202f102f102f102f0,0x30503040303030203010300030002ff02ff02fe02fd02fd02fc02fb02fb02fa,0x31203110310030f030e030e030d030c030b030a030a03090308030803070306,0x31e031d031d031c031b031a0319031803180317031703160315031403130313,0x32703270326032603250325032403240323032303220322032103210320031f,0x3310330032f032f032e032e032e032d032d032c032b032a0329032803280328,0x33b033b033b033a033a03390338033803370336033603350334033303330332,0x345034503440344034403430342034103410340033f033e033e033d033d033c,0x347034703470347034703470347034703460346034603460346034603460346,0x348034703470347034703470347034703470347034703470347034703470347,0x34c034b034b034b034b034a034a034903490349034903490349034903460348,0x3520351035103510350035003500350034f034e034e034e034d034d034c034c,0x35a035a035a0359035803570357035603550355035503540354035403530352,0x36503640363036203620361036103600360035f035e035d035d035c035b035b,0x3740373037203710370036f036e036d036c036b036a03690368036703670366,0x3810380037f037e037d037d037c037b037a0379037803770376037603750375,0x38e038d038d038c038b038b038a038903880387038603850384038403830382,0x39a03990399039803970396039503940393039303920391039103900390038f,0x3a503a403a403a303a203a103a103a0039f039f039f039e039d039c039b039b,0x3b003af03af03ae03ad03ac03ac03ab03aa03aa03a903a803a803a703a603a6,0x3ba03b903b903b803b803b703b603b603b503b403b403b303b203b203b103b1,0x3c403c303c303c203c103c103c003c003bf03be03be03bd03bd03bc03bb03bb,0x3cd03cc03cc03cc03cb03ca03ca03ca03c903c803c803c703c703c603c603c5,0x3d503d503d403d403d303d203d203d103d103d003d003d003cf03ce03ce03ce,0x3e003df03df03de03de03dd03dd03dc03db03da03d903d803d803d703d603d6,0x3ea03e903e903e803e803e703e603e603e503e503e403e303e303e203e103e1,0x3f003f003f003f003ef03ef03ee03ee03ed03ed03ed03ed03ec03ec03eb03eb,0x3f703f603f503f503f403f403f403f403f303f303f303f203f203f103f103f1,0x3fd03fd03fc03fb03fb03fb03fb03fa03fa03fa03fa03f903f903f903f803f7,0x401040104010400040003ff03ff03ff03fe03fe03fe03fe03fd03fd03fd03fd,0x407040704070406040604060406040504050404040304030402040204020402,0x40e040e040d040c040b040b040b040a040a04090409032e032e032e04080408,0x41a041a041904180417041604150415041404130412041204110410040f040f,0x42704260426042504240423042204210420041f041f041e041d041c041c041b,0x435043404340433043204310430042f042e042d042c042b042a042a04290428,0x442044104410440043f043e043e043d043c043b043a04390438043704370436,0x450044f044e044d044c044c044b044a04490448044804470446044504440443,0x45e045d045c045b045a04590458045704560455045504540453045204510451,0x46c046b046a046904690468046704660465046404630462046104610460045f,0x4780477047704760475047404740473047204710470046f046f046e046e046d,0x4830482048204810480047f047f047e047e047d047c047c047b047a04790479,0x48c048c048b048b048b048a0489048804880487048704860486048504840483,0x49504950494049304920491049004900490048f048f048e048e048d048d048d,0x49d049c049b049a049a04990499049904980497049704970497049604960496,0x4a304a204a104a104a104a004a0049f049f049e049e049e049e049d049d049d,0x4aa04a904a804a804a704a704a704a704a604a604a604a504a504a504a404a3,0x4b004b104b004b004af04af04ae04ad04ad04ac04ac04ac04ab04ab04ab04aa,0x4b804b904b804b704b704b604b604b604b504b504b504b504b404b404b304b2,0x4c204c104c004c004bf04bf04bf04bf04be04be04bd04bc04bc04bb04bb04ba,0x4cc04cc04cb04ca04c904c904c804c704c704c604c504c504c404c304c304c2,0x4d704d604d504d504d404d304d304d204d104d004d004d004cf04ce04cd04cd,0x4e204e104e104e004df04de04dd04dc04db04db04db04da04d904d904d804d8,0x4ee04ed04ec04eb04ea04ea04e904e904e804e704e704e604e504e504e404e3,0x4fc04fb04fa04f904f804f704f704f604f504f404f304f204f104f004f004ef,0x5060506050505040504050305020501050004ff04fe04fe04fd04fc]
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

def localPhase1 : Phase := ⟨512,74,1536,128⟩
def refs1 : Array ℕ := #[0xb050a00090009050900070007000600050508000400030507000200010000,0x51305120015051105110510050f0012050e050d050d000e050c000c000c050b,0x51e0025051d0023051c051b051a05190518001d051705170516051500190514,0x52800320527052705260525052505250524052305220521002905200520051f,0x52e003e052d052d003c003c003c003a003a00380038052c052b052b052a0529,0x48004600460046053100450044053000430042004200420040052f052f003f,0x5100500050004f004f004e004e004e004c004c004b004b004a004900480048,0x534053400540054005400540054005400530533053305330533053200510051,0x53705370537053705370537005a053605360535053405340534053405340534,0x53b053b053a053a053a053a053a053905390539053905380538005c05370537,0x54105410541054005400540053f053e053e053d053c053c053c053c053b053b,0x54a054a05490548054805470547054605460546054505440544054305430542,0x555055505550554055405530552055105500550054f054e054e054d054c054b,0x560055f055f055e055d055c055b055a055a0559055805570557055705560556,0x56d056c056b056a056905680567056605660565056505640563056205610560,0x57a0579057905780577057605760575057405730572057105710570056f056e,0x587058705860585058405830582058105800580057f057e057e057d057c057b,0xbb00bb00ba00b900b900b800b8058e058d058c058b058a00b200b205890588,0xc900c800c700c600c500c400c300c200c100c000c000c000c000be00bd00bc,0x5970596059605950595059405930593059205910590058f00cb00ca00ca00c9,0x5a405a305a205a205a105a0059f059e059e059d059c059c059b059a05990598,0x5b105b005af05ae05ad05ac05ac05ab05aa05aa05a905a805a705a605a505a4,0x5bd05bd05bc05bb05ba05b905b805b805b705b705b605b505b405b305b305b2,0x5c905c805c705c705c605c505c405c305c305c205c205c105c005bf05be05be,0x5d105d005d005d005cf05cf05cf05ce05ce05cd05cd05cd05cc05cb05ca05ca,0x5d905d905d905d905d805d805d705d705d605d505d505d505d405d305d305d2,0x11d011c011c011c011c05dc05dc05dc05dc05db05db05db05db05da05da05da,0x5de05dd05dd05dd05dd05dd05dd05dd011e011e011e011e011e011d011d011d,0x5e005e005e005e005df05df05df05df05df05df05df05df05de05de05de05de,0x5e505e505e405e305e305e305e205e205e205e205e105e105e105e105e105e0,0x12d012d012d012b012b012b012a05e805e705e705e7012705e605e605e605e5,0x1380137013701360134013401340132013201310131012f012f012f012e05e9,0x14505ea01430142014101400140013e013d013c013c013b013a013a013a0139,0x14f05f1014d05f0014c05ef05ef014a05ee014905ed014805ec0146014605eb,0x5f9015c05f8015b05f7015905f6015705f50156015505f4015405f3015105f2,0x16a0169016805fe016705fd01650165016305fc05fb0160015f05fa05fa015d,0x176017601750174017401730172017201710170016f016e016d016c016c016b,0x60606050604060306030180017f0602017e06010600017b05ff017901790178,0x612061106100610060f060e060d060c060c060b060a060a0609060806080607,0x61c061c061b061b061a06190619061806180617061606150614061306130612,0x6260625062506240624062306220621062106200620061f061f061e061e061d,0x6300630062f062f062e062d062d062c062c062b062a06290628062706270627,0x639063806370637063706360635063506340633063306320632063106310631,0x643064206410641064006400640063f063e063e063d063c063b063a063a0639,0x64c064b064a064a064a06490648064806470646064606450645064406440643,0x6520652065106510651065006500650064f064f064e064e064e064d064d064d,0x65a065a065b065a065906580657065706560655065506550654065406530652,0x6620661066106610661065f0660065f065f065e065e065d065d065c065c065c,0x66a066906680668066706670667066606660665066406640664066306620662,0x671067106710670066f066f066e066d066d066c066c066c066b066b066b066a,0x67a067a06790679067806770676067606750675067406740673067306720672,0x68406840683068306820681068106800680067f067f067e067d067d067c067b,0x68f068f0213068e068d068c068b068a06890689068806880687068606860685,0x697022002200696021e06950694021c0693021b021a06920218069106910690,0x22f022e022e022d022c022b022a022802280699022602250224022306980222,0x23f023e023d023c023b023a0239023802370236023502340233023202310230,0x24c024b024b024a024902480247024602460245024402430242024102410240,0x25902580258025702560255025402530252025102510250024f024e024e024d,0x268026702660265026402640263026202610260025f025e025d025c025b025a,0x2730272027102710270026f026f026e026e026d026c026b026a026902690268,0x69d069c069c069c069b069b027a027a069a0278027802780277027602740274,0x6a406a306a306a306a206a206a206a106a106a106a106a006a0069f069e069e,0x6aa06a906a906a906a906a806a806a806a806a706a606a606a606a606a506a4,0x29506ae06ae06ae06ad06ad06ad06ad06ac06ac06ac06ac029206aa06ab06aa,0x6b506b406b406b306b306b206b206b206b206b106b106b106b106af06b006af,0x6bf06be06be06bd06bd06bc06bb06bb06ba06ba06b906b806b806b606b706b6,0x6ca06c906c906c806c706c606c506c506c506c406c406c306c206c006c106c0,0x6d506d506d406d306d206d106d106d006cf06cf06ce06ce06cd06cc06cb06ca,0x6e006df06df06de06dd06dc06dc06db06db06da06d906d806d806d706d606d6,0x6ec06eb06eb06ea06e906e906e806e706e606e606e506e406e306e206e106e0,0x6f906f806f806f706f606f506f406f306f206f106f106f006ef06ee06ed06ec,0x70407030703070207010701070006ff06ff06fe06fe06fd06fc06fb06fb06fa,0x2ef02ee02ee02ed02ec02ec070c070b070a070a070907090708070707060705,0x2f9070f070f02f702f6070e070e02f402f4070d02f202f202f102f102f102f0,0x71b071a07190718071707160716071507150714071307130712071107110710,0x7280727072607250724072407230722072107200720071f071e071d071c071c,0x7330732073207310730072f072e072d072d072c072c072b072a072a07290729,0x743074207410740073f073e073d073c073b073a073907380737073607350734,0x74f074e074e074d074c074b074b074a0749074807470746040b074507440744,0x75607560756075507550755075407540754075307530752075107510750074f,0x345034503440344034403430342034303410340034007570757075707570756,0x347034703470347034703470347034703460346034603460346034603460346,0x348034703470347034703470347034703470347034703470347034703470347,0x34c034b034b034b034b034a034a034903490349034903490349034903460348,0x3520351035103510350035003500350034f034e034e034e034d034d034c034c,0x758035a035a0359035803570357035603550355035503540354035403530352,0x762076207610760075f075e075d075c075c075b075b075a075a035d07590759,0x76e076d076d076c076b076a076a076907680767076707660765076407640763,0x77b077a077a07790778077707760775077407730773077207710770076f076f,0x7860785078507840783078307820781078107800780077f077e077d077c077b,0x39a078c03990398078b03960396078a0789078903920788078807870787038f,0x3a503a403a403a3078e03a103a103a0039f039f039f039e039d039c078d039b,0x798079707970796079507940794079307920792079103a803a80790078f078f,0x7a207a107a107a007a0079f079e079e079d079c079c079b079a079a07990799,0x7ad07ac07ac07ab07aa07a907a807a807a707a607a607a507a507a407a307a3,0x7b707b607b607b607b507b407b407b307b207b107b107b007b007af07af07ae,0x7c107c007bf07bf07be07bd07bd07bc07bc07bb07ba07ba07b907b807b807b8,0x7ce07cd07cc07cc07cc07cb07cb07ca07c907c807c707c607c507c407c307c2,0x7d707d607d607d507d507d407d307d307d207d207d107d107d107d007cf07ce,0x3f503f503f503f407dc07dc07db07db07db07da07da07d907d807d807d707d7,0x7e007e107e007df07df07df07de07de07de07dd07dd07dd07dd03f703f703f7,0x7e707e707e607e507e507e507e507e407e407e407e407e307e207e207e207e0,0x7eb07eb07eb07ea07ea07ea07ea07ea07e907e907e907e807e707e707e707e7,0x33203320332033303330333033307ef07ef07ee07ed07ed07ec07ec07ec07ec,0x7f307f307f307f207f107f107f1074807f0074a074a074b074b074b0330074d,0x4190419041907fd07fc07fb07fa07fa07f907f907f807f707f607f607f507f4,0x42704260426042504240423042204210420041f041f041e041d07fe07fe041b,0x435043404340433043204310430042f042e042d042c042b042a042a04290428,0x442044104410440043f043e043e043d043c043b043a04390438043704370436,0x450044f044e044d044c044c044b044a04490448044804470446044504440443,0x7ff045d045c045b045a04590458045704560455045504540453045204510451,0x8050804080308020802046804660466046504630463080104610800045f045f,0x80f080e080e080d080d080c080c080b080a0470080908080808080708070806,0x81a081908190818081708160816081508150814081308130812081208110810,0x823082308220822082208210820081f081f081e081e081d081c081b081b081a,0x82a082a082a0829082908280827082708270826082608250825082408240824,0x832083108300830082f082e082e082e082e082d082d082d082d082c082b082b,0x839083808370837083608360836083508350835083508340834083308330832,0x840083f083e083e083e083d083d083c083c083c083b083b083b04aa083a0839,0x848084708460846084508450844084308430842084208420841084108410840,0x8510850084f084e084e084e084d084d084c084b084b084b084a084a08490848,0x85b085a08590858085708570857085608550855085408530853085208520851,0x86508650864086308620862086208610860085f085f085f085e085d085d085c,0x870086f086e086e086d086c086b086a086a0869086908690868086708660866,0x87a087908790878087808770876087508740874087408730872087208710871,0x8840883088308820881088108800880087f087e087e087d087c087c087b087b,0x89004fa04fa088f088e088d088c088b088a0889088808870887088608860885,0x89705060506089605040504089505020894089304ff08920892089104fc]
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

def localPhase2 : Phase := ⟨439,73,1664,128⟩
def refs2 : Array ℕ := #[0x8a408a308a208a208a108a008a0089f089e089d089c089b089a089a08990898,0x8b108b008af08ae08ae08ad08ac08ab08aa08a908a908a808a708a608a508a4,0x8c008bf08be08bd08bc08bb08ba08b908b808b708b608b608b508b408b308b2,0x8cd08cc08cb08ca08c908c808c808c808c708c608c508c408c308c208c208c1,0x8db08db08da08d908d808d708d608d508d408d308d208d108d008d008cf08ce,0x8e308e208e208e208e108e108e108e008e008df08de08de08dd08dc08dc08dc,0x8ee08ed08ed08ec08eb08ea08e908e908e808e708e708e708e608e508e408e4,0x8f408f408f308f308f308f308f208f208f108f108f008f008f008ef08ee08ee,0x8f708f708f708f608f608f708f608f608f608f508f508f508f508f508f408f4,0x8fc08fb08fa08fa08fa08fa08fa08f908f908f908f808f808f808f808f808f8,0x904090309030902090009010900090008ff08fe08fe08fe08fd08fd08fc08fc,0x90d090d090c090b090a090a090a090909080908090709060906090509050904,0x9190919091909180918091709160915091409140913091209110910090f090e,0x9270926092509240923092209210920091f091e091d091c091c091b091a091a,0x93409340933093209310930092f092e092d092c092b092a0929092809280927,0x94109400940093f093e093d093d093c093b093a093909380938093709360935,0x94c094c094b094b094a09490948094709460946094509440944094309430942,0x958095809570956095609550955095409530952095209510950094f094e094d,0x9630962096109610960095f095f095e095d095c095c095c095b095a095a0959,0x96d096c096c096b096b096a0969096909680967096709660965096409640963,0x9790978097709770976097509750974097409730972097209710970096f096e,0x9830982098209810980097f097f097e097d097d097c097c097b097a097a0979,0x98d098d098c098c098b098b098a098a09890989098809870986098509840984,0x10301030102010201010100010000ff00ff00fe00fd00fd098f00fa00fa098e,0x9920992010c09910990010a010a010901080107010601060106010501050104,0x99a099909980998099709960996099609950995099409940994099309930993,0x9a209a209a109a109a109a0099f099f099e099e099e099e099d099c099b099a,0x9a709a709a609a609a509a509a509a509a509a409a309a309a309a309a209a2,0x9ab09ab0901090109aa09aa09a909a909a909a909a909a909a809a809a709a7,0x9b109b109b009b009b009b009af09af09ae09ae09ac09ad09ad09ac09ac09ab,0x9b809b809b809b709b709b609b509b509b409b409b409b309b209b209b209b1,0x9c609c509c409c309c209c109c109c009bf09be09bd09bc09bb09ba09b909b9,0x9d209d109d109d009cf09ce09cd09cc09cb09ca09ca09c909c809c809c809c7,0x9dd09dc09db09da09da09d909d909d809d709d709d609d509d409d309d309d2,0x9e909e909e809e809e709e609e509e409e309e309e209e109e009df09df09de,0x9f709f609f509f409f409f309f209f109f009ef09ee09ed09ec09eb09eb09ea,0xa040a030a020a010a010a0009ff09ff09fe09fd09fc09fb09fa09f909f909f8,0xa100a0f0a0f0a0e0a0e0a0d0a0c0a0c0a0b0a0a0a090a080a070a060a060a05,0xa1e0a1d0a1c0a1b0a1a0a190a190a180a180a170a160a150a140a130a120a11,0xa2a0a2a0a290a290a280a270a260a250a250a240a230a220a210a200a200a1f,0xa350a340a330a320a320a310a310a300a300a2f0a2f0a2e0a2e0a2d0a2c0a2b,0xa3e0a3e0a3d0a3d0a3c0a3b0a3a0a390a390a380a380a370a370a360a360a36,0xa470a470a460a460a460a450a450a440a430a430a420a410a400a3f0a3f0a3f,0xa4f0a4f0a4e0a4e0a4d0a4d0a4d0a4c0a4b0a4b0a4a0a4a0a490a490a480a47,0xa590a580a570a570a560a560a550a540a540a530a520a520a520a510a510a50,0xa5f0a5e0a5e0a5e0a5d0a5d0a5d0a5c0a5c0a5c0a5b0a5b0a5a0a5a0a5a0a59,0xa670a670a670a660a660a660a650a650a640a620a630a620a610a600a600a5f,0xa710a700a6f0a6e0a6e0a6d0a6d0a6c0a6c0a6c0a6b0a6a0a6a0a690a680a68,0xa7a0a790a780a780a770a770a760a750a750a750a740a740a730a720a720a72,0xa810a810a810a800a7f0a7f0a7e0a7d0a7d0a7c0a7c0a7c0a7b0a7b0a7b0a7a,0xa890a890a880a880a870a870a860a860a850a850a840a840a830a830a820a82,0xa950a950a940a940a930a920a920a910a910a900a8f0a8e0a8d0a8c0a8b0a8a,0xaa20aa20aa10aa00a9f0a9e0a9e0a9d0a9c0a9c0a9b0a9a0a990a980a970a96,0xaae0aad0aad0aac0aab0aab0aaa0aa90aa90aa80aa80aa70aa60aa50aa40aa3,0xabd0abc0abc0abb0aba0ab90ab80ab70ab60ab50ab40ab30ab20ab10ab00aaf,0xacc0acb0acb0aca0ac90ac80ac70ac60ac50ac40ac30ac20ac10ac00abf0abe,0xad90ad80ad80ad70ad60ad50ad50ad40ad40ad30ad20ad10ad00acf0ace0acd,0xae60ae50ae50ae40ae30ae20ae20ae10ae00adf0adf0ade0add0adc0adb0ada,0xaf50af40af30af20af10af10af00aef0aee0aed0aec0aeb0aea0ae90ae80ae7,0xb010b000aff0aff0afe0afd0afd0afc0afc0afb0afa0af90af80af70af60af5,0xb0c0b0b0b0b0b0b0b0a0b0a0b090b090b080b070b060b050b040b030b030b02,0xb120b120b120b120b110b110b110b100b100b100b0f0b0e0b0e0b0d0b0d0b0d,0xb170b170b170b170b170b160b150b150b150b150b130b140b130b130b130b12,0xb1c0b1b0b1b0b1b0b1b0b1b0b1a0b1a0b1a0b1a0b190b190b190b180b180b18,0xb220b220b210b200b200b200b1f0b1f0b1f0b1e0b1e0b1e0b1e0b1c0b1d0b1c,0xb2b0b2a0b290b290b280b280b270b260b260b260b250b240b230b230b230b22,0xb340b340b330b320b320b310b310b310b300b2f0b2e0b2e0b2d0b2c0b2c0b2b,0xb3e0b3e0b3d0b3c0b3b0b3b0b3b0b3a0b3a0b390b380b380b370b370b360b35,0xb490b480b480b470b470b460b450b440b430b420b420b410b410b400b3f0b3f,0xb540b530b530b520b510b510b500b4f0b4e0b4e0b4d0b4d0b4c0b4b0b4b0b4a,0xb600b600b5f0b5e0b5d0b5c0b5c0b5b0b5a0b5a0b590b580b570b560b560b55,0xb6c0b6b0b6b0b6a0b690b690b680b670b670b660b650b640b630b620b620b61,0xb780b770b770b760b750b750b740b730b720b710b700b700b6f0b6e0b6e0b6d,0xb820b810b810b800b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7b0b7a0b7a0b7a0b79,0xb8d0b8c0b8c0b8b0b8a0b890b890b880b880b870b860b860b850b840b840b83,0xb9a0b990b980b970b960b960b950b940b930b920b920b910b900b900b8f0b8e,0xba50ba40ba40ba30ba20ba10ba10ba00ba00b9f0b9f0b9e0b9d0b9c0b9b0b9b,0xbae0bae0bad0bad0bac0bac0bab0bab0baa0baa0ba90ba90ba80ba80ba70ba6,0xbb90bb80bb70bb60bb50bb40bb40bb30bb30bb20bb20bb10bb00baf0baf0baf,0xbc30bc30bc30bc20bc20bc10bc00bc00bbf0bbe0bbe0bbd0bbc0bbb0bbb0bba,0xbcb0bcb0bca0bca0bca0bc90bc90bc80bc80bc80bc70bc60bc60bc50bc50bc4,0xbcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcc0bcc0bcc0bcc0bcc0bcc0bcc0bcc,0xbcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd,0xbc90bca0bca0bca0bca0bcb0bcb0bcc0bcc0bcc0bcc0bcc0bcc0bcc0bcc0bcd,0xbd10bd00bd00bd00bcf0bcf0bcf0bcf0bc60bce0bce0bce0bc80bc80bc90bc9,0xbd90bd90bd90bd80bd70bd60bd60bd50bd40bd40bd40bd30bd30bd30bd20bd1,0x36503640364036203620bdf0bdf036003600bde0bdd0bdc0bdc0bdb0bda0bda,0x3740373037203710370036f036e036d036c036b036a03690368036703670366,0x3810380037f037e037d037d037c037b037a0379037803770376037603750375,0xbe70be60be60be50be40be40be3038903880be20be1038503840be003830382,0xbf30bf20bf20bf10bf00bef0bee0bed0bec0bec0beb0bea0bea0be90be90be8,0xbfe0bfd0bfd0bfc0bfb0bfa0bfa0bf90bf80bf80bf80bf70bf60bf50bf40bf4,0xc0a0c090c080c070c060c050c050c040c030c030c020c010c010c000bff0bff,0xc150c140c140c130c130c120c110c110c100c0f0c0f0c0e0c0d0c0d0c0c0c0b,0xc1f0c1e0c1e0c1d0c1c0c1c0c1b0c1b0c1a0c190c190c180c180c170c160c16,0xc2a0c290c290c290c280c270c270c260c250c240c230c220c220c210c210c20,0xc320c320c310c310c300c2f0c2f0c2e0c2e0c2d0c2d0c2d0c2c0c2b0c2b0c2b,0xc3b0c3a0c3a0c390c390c380c370c370c360c360c350c340c340c330c330c33,0xc450c440c440c430c430c420c410c410c400c400c3f0c3e0c3e0c3d0c3c0c3c,0xc4d0c4d0c4d0c4d0c4c0c4c0c4b0c4a0c480c490c480c480c470c470c460c46,0xc530c520c520c520c510c510c510c510c500c500c500c4f0c4f0c4e0c4e0c4e,0xc570c570b260c560c560c560c560c550c550c550c550c540c540c540c530c53,0xc5c0c5c0c5c0c5b0c5b0c5a0c590c590c580c580c580c580c570c570c570c57,0xc610c620c610c600c600c600c600c5f0c5f0c5e0c5e0c5e0c5d0c5d0c5d0c5d,0xc6b0c6b0c6a0c690c680c680c680c670c670c660c660c650c650c650c640c63,0xc770c770c760c750c740c730c720c720c710c700c6f0c6f0c6e0c6d0c6c0c6c,0xc840c830c830c820c810c800c7f0c7e0c7d0c7c0c7c0c7b0c7a0c790c790c78,0xc910c900c900c8f0c8e0c8d0c8c0c8b0c8a0c890c890c880c870c870c860c85,0xc9f0c9e0c9d0c9c0c9b0c9a0c9a0c990c980c970c960c950c940c930c930c92,0xcad0cac0cab0caa0ca90ca90ca80ca70ca60ca50ca50ca40ca30ca20ca10ca0,0xcbb0cba0cb90cb80cb70cb60cb60cb50cb40cb30cb30cb20cb10cb00caf0cae,0xcc90cc80cc70cc60cc60cc50cc40cc30cc20cc10cc00cbf0cbe0cbe0cbd0cbc,0xcd60cd50cd40cd30cd20cd10cd10cd00ccf0cce0ccd0ccc0ccc0ccb0ccb0cca,0xce30ce20ce10ce00cdf0cde0cde0cdd0cdd0cdc0cdb0cdb0cda0cd90cd80cd7,0xceb0ceb0cea0cea0cea0ce90ce90ce80ce80ce70ce70ce60ce60ce50ce40ce3,0xcf30cf30cf20cf10cf00cef0cef0cef0cef0cee0cee0ced0ced0cec0cec0cec,0xcfb0cfa0cfa0cf90cf90cf80cf70cf70cf60cf50cf50cf50cf50cf40cf40cf4,0xd010d000d000d000d000cff0cfe0cfd0cfd0cfc0cfc0cfc0cfc0cfb0cfb0cfb,0xd080d070d070d070d060d060d060d050d030d040d030d020d020d020d010d01,0xd0f0d0f0d0f0d0f0d0e0d0e0d0d0d0c0d0c0d0b0d0a0d0a0d090d090d090d08,0xd150d150d140d130d130d120d120d120d110d110d110d110a690a690d100d10,0xd200d1f0d1e0d1d0d1b0d1c0d1b0d1b0d1a0d1a0d190d180d180d170d170d16,0xd2a0d2a0d290d280d270d270d260d250d250d240d230d230d220d210d210d20,0xd350d340d340d340d330d320d320d310d300d2f0d2e0d2e0d2d0d2c0d2b0d2b,0xd400d3f0d3e0d3d0d3c0d3b0d3b0d3a0d390d390d390d380d370d370d360d36,0xd4c0d4b0d4a0d490d480d480d470d470d460d450d450d440d430d430d420d41,0xd590d580d570d560d550d540d540d530d520d520d510d500d4f0d4e0d4e0d4d,0x89808980d620d620d610d600d600d5f0d5e0d5d0d5d0d5c0d5b0d5b0d5a0d59]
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

def localPhase3 : Phase := ⟨512,74,1664,128⟩
def refs3 : Array ℕ := #[0x8a40d6608a208a20d6508a008a0089f089e0d64089c089b0d63089a08990898,0xd6f0d6e08af0d6d0d6d0d6c0d6b08ac0d6a0d690d6908a80d6808a608a50d67,0xd7a08c00d7908be0d780d770d760d750d7408b80d730d730d720d7108b40d70,0xd8408cd0d830d830d820d810d810d810d800d7f0d7e0d7d08c40d7c0d7c0d7b,0xd8c08db0d8b0d8a08d80d8908d808d508d508d308d30d880d870d870d860d85,0x8e408e208e208e20d9008e108e10d8f08e008df0d8e0d8e08dd0d8d0d8d08dc,0x8ee08ed08ed08eb08eb08ea08e908e908e708e708e708e708e608e508e408e4,0xd930d9308f208f208f208f208f208f208f10d920d910d910d9108ee08ee08ee,0xd960d960d960d970d970d960d950d950d950d940d940d940d940d940d930d93,0xd9b0d9b0d9a0d9a0d9a0d9a0d9a0d990d990d990d980d980d980d960d960d96,0xda10da10da10d9f0d9f0da00d9f0d9e0d9e0d9d0d9c0d9c0d9c0d9c0d9b0d9b,0xdaa0daa0da90da80da80da70da70da60da60da60da50da40da40da30da30da2,0xdb50db50db50db40db40db30db20db10db00db00daf0dae0dae0dad0dac0dab,0xdc10dc00dbf0dbe0dbd0dbc0dbb0dba0dba0db90db80db70db70db70db60db6,0xdcb0dca0dc90dc90dc80dc80dc70dc60dc60dc50dc50dc40dc30dc20dc20dc1,0xdd70dd60dd60dd50dd40dd30dd30dd20dd10dd00dd00dcf0dcf0dce0dcd0dcc,0xde20de20de10de00ddf0dde0dde0ddd0ddc0ddc0ddb0dda0dda0dd90dd90dd8,0x9580958095709560956095509550de80de70de60de60de5095009500de40de3,0x9630962096109610960095f095f095e095d095c095c095c095c095a095a0959,0xdef0dee0dee0ded0ded0dec0deb0deb0dea0de90de90de50965096409640963,0xdfb0dfa0df90df90df80df70df60df50df50df40df30df30df20df10df10df0,0xe070e060e060e050e040e030e030e020e010e010e000dff0dfe0dfd0dfc0dfb,0xe120e120e110e100e0f0e0e0e0d0e0d0e0c0e0c0e0b0e0a0e090e080e080e08,0x5c905c805c705c705c605c505c405c305c305c205c20e140e1305bf05bf05bf,0xe170e1605d00e160e1505cf05cf05ce05ce05cd05cd05cd05cc05cb05ca05ca,0xe210e200e200e200e1f0e1f0e1e0e1e0e1d0e1c0e1b0e1b0e1a0e190e190e18,0xe280e270e270e270e270e260e250e250e250e240e240e240e240e220e230e22,0xe2d0e2c0e2b0e2b0e2b0e2b0e2b0e2b0e2a0e2a0e290e290e290e280e280e28,0xe300e300e300e300e2f0e2f0e2e0e2e0e2e0e2e0e2e0e2e0e2d0e2d0e2d0e2d,0xe360e360e350e340e340e340e330e330e330e330e310e320e320e310e310e30,0x9b809b809b809b609b609b609b50e390e380e380e3809b20e370e370e370e36,0x9c609c509c409c309c109c109c109bf09bf09be09bd09bb09bb09ba09b90e3a,0x9d20e3c09d109d009cf09ce0e3b09cc09cb09ca09ca09c909c809c809c809c7,0x9dd09dd09db0e4209da0e410e4109d80e4009d70e3f09d50e3e09d309d30e3d,0xe4a09e90e4909e80e4809e60e4709e40e4609e309e20e4509e10e4409df0e43,0x9f709f609f50e4f09f40e4e09f209f209f00e4d0e4c09ed09ec0e4b0e4b09ea,0xa030a030a020a010a010a0009ff09ff09fe09fd09fc09fb09fa09f909f909f8,0xe560e550e550e540e540a0d0a0c0e530a0b0e520e510a080e500a060a060a05,0xe640e630e620e610e600e5f0e5e0e5d0e5d0e5c0e5b0e5b0e5a0e590e580e57,0xe6e0e6e0e6d0e6d0e6c0e6b0e6a0e690e690e680e670e670e660e650e650e64,0xe790e780e770e760e760e750e750e740e740e730e730e720e720e710e700e6f,0xe830e830e820e820e810e800e7f0e7e0e7e0e7d0e7d0e7c0e7b0e7a0e7a0e7a,0xe8c0e8b0e8a0e8a0e8a0e890e890e890e880e870e860e850e850e840e840e84,0xe960e950e940e940e930e930e930e920e910e910e900e900e8f0e8e0e8d0e8c,0xe9f0e9e0e9d0e9d0e9d0e9c0e9b0e9b0e9a0e990e990e980e980e970e970e96,0xea40ea40ea30ea30ea30ea20ea20ea20a630a630ea10ea10ea10ea00ea00ea0,0xeac0eac0eac0eac0eab0eab0eaa0eaa0ea90ea70ea80ea70ea60ea50ea50ea4,0xeb40eb30eb20eb20eb20eb10eb10eb10eb10eb00eb00eaf0eaf0eae0ead0ead,0xebb0eba0eba0eba0eb90eb90eb80eb70eb70eb60eb50eb50eb50eb40eb40eb4,0xec20ec20ec20ec10ec00ec00ebf0ebe0ebe0ebd0ebd0ebd0ebc0ebc0ebc0ebb,0xecb0ecb0eca0eca0ec90ec80ec70ec70ec60ec60ec50ec50ec40ec40ec30ec3,0xed60ed60ed50ed50ed40ed30ed30ed20ed20ed10ed00ecf0ece0ecd0ecd0ecc,0xee10ee10aa00ee00edf0ede0ede0edd0edc0edc0edb0edb0eda0ed90ed80ed7,0xeea0aad0aad0ee90aab0ee80ee70aa90ee60aa80aa80ee50aa60ee40ee30ee2,0xabd0abc0abc0abb0aba0ab90ab80ab60ab60ab40ab40ab30ab20ab10eeb0aaf,0xacc0acb0acb0aca0ac90ac80ac70ac60ac50ac40ac30ac20ac10ac00abf0abe,0xad90ad80ad80ad70ad60ad50ad50ad40ad40ad30ad20ad10ad00acf0ace0acd,0xae60ae50ae50ae40ae30ae20ae20ae10ae00adf0adf0ade0add0adc0adb0ada,0xaf50af40af30af20af10af10af00aef0aee0aed0aec0aeb0aea0ae90ae80ae7,0xb010b000aff0aff0afe0afd0afd0afc0afc0afb0afa0af90af80af70af60af5,0xef00eef0eef0eef0eee0eee0b080b080eed0b050eec0b050b040b030b020b02,0xef60ef60ef60ef60ef50ef50ef50ef40ef40ef40ef30ef20ef20ef10ef10ef1,0xefc0efb0efb0efb0efb0efa0ef90ef90ef90ef80ef70ef70ef70ef70ef70ef6,0xb200eff0eff0eff0efe0efe0efe0efe0efd0efd0efd0efd0b1d0efc0efc0efc,0xf050f050f050f040f040f030f030f030f030f020f020f020f020f000f010f00,0xf0e0f0d0f0d0f0c0f0c0f0b0f0a0f0a0f090f090f080f070f070f060f060f06,0xf190f180f170f160f150f140f130f130f130f120f120f110f100f0f0f0f0f0f,0xf230f230f220f210f200f1f0f1f0f1e0f1d0f1d0f1c0f1c0f1b0f1a0f1a0f19,0xf2f0f2e0f2e0f2d0f2c0f2b0f2a0f290f290f280f270f260f260f250f240f24,0xf3b0f3a0f3a0f390f380f380f370f360f350f350f340f330f320f310f300f2f,0xf480f470f470f460f450f440f440f430f420f410f400f3f0f3e0f3d0f3c0f3b,0xf530f520f520f510f500f500f4f0f4e0f4e0f4d0f4d0f4c0f4b0f4a0f4a0f49,0xb780b770b770b760b750b750f5b0f5a0f590f580f570f570f560f550f550f54,0xb820f5e0f5e0b800b7f0f5d0f5d0b7d0b7d0f5c0b7b0b7b0b7a0b7a0b7a0b79,0xf6a0f690f680f670f660f650f650f640f640f630f620f620f610f600f600f5f,0xf780f770f760f750f740f740f730f720f710f700f700f6f0f6e0f6d0f6c0f6b,0xf820f810f810f800f7f0f7e0f7e0f7d0f7d0f7c0f7c0f7b0f7a0f7a0f790f79,0xf920f910f900f8f0f8e0f8d0f8c0f8b0f8a0f890f880f870f860f850f840f83,0xf9f0f9e0f9d0f9c0f9b0f9a0f9a0f990f980f970f960f960f950f940f930f93,0xbcf0bcf0bcf0bd00bd00bd00bd20bd20bd20fa30fa30fa20fa10fa10fa00f9f,0xbcb0bcb0bca0bca0bca0bc90bc90bc90bc80bc80bc80bce0bce0bce0bce0bcf,0xbcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcc0bcc0bcc0bcc0bcc0bcc0bcc0bcc,0xbcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd0bcd,0xbc90bca0bca0bca0bca0bcb0bcb0bcc0bcc0bcc0bcc0bcc0bcc0bcc0bcc0bcd,0xbd10bd00bd00bd00bcf0bcf0bcf0bcf0bc60bce0bce0bce0bc80bc80bc90bc9,0xfa40bd90bd90bd80bd70bd60bd60bd50bd40bd40bd40bd30bd30bd30bd20bd1,0x762076203650760075f0fa90fa8075c075c0fa70fa70fa60fa60bdc0fa50fa5,0x76e076d076d076c076b076a076a076907680767076707660765076407640763,0x77b077a077a07790778077707760775077407730773077207710770076f076f,0xfb00faf0faf0fae0fad0fad0fac078107810fab0fab077f077e0faa077c077b,0xbf30fb60bf20bf10fb50bef0bef0fb40fb30fb30beb0fb20fb20fb10fb10be8,0xbfe0bfd0bfd0bfc0fb80bfa0bfa0bf90bf80bf80bf80bf70bf60bf50fb70bf4,0xfc30fc20fc10fc00fbf0fbe0fbe0fbd0fbc0fbc0fbb0c010c010fba0fb90fb9,0xfce0fcd0fcd0fcc0fcc0fcb0fca0fca0fc90fc80fc80fc70fc60fc60fc50fc4,0xfd90fd80fd80fd70fd60fd50fd40fd40fd30fd20fd20fd10fd10fd00fcf0fcf,0xfe40fe30fe30fe30fe20fe10fe10fe00fdf0fde0fdd0fdc0fdc0fdb0fdb0fda,0xfee0fed0fec0fec0feb0fea0fea0fe90fe90fe80fe70fe70fe60fe50fe50fe5,0xffb0ffa0ff90ff80ff80ff70ff60ff50ff40ff30ff20ff20ff10ff00ff00fef,0x100410031003100210021001100010000fff0fff0ffe0ffe0ffe0ffd0ffc0ffb,0xc520c520c520c51100b100b100a100910091008100710061005100510041004,0x100f100f100f100e100e100e100d100d100d100c100c100c100c0c530c530c53,0x101610161015101410141014101410131013101310131012101110111010100f,0x101b101b101b101a101a101a1019101910181018101810171016101610161016,0x102010211020101f101f101f101f101e101e101d101d101d101c101c101c101c,0x102a102a102a1029102810281028102710261025102510241024102410231022,0xc760c760c7610330c7310321031103110301030102f102e102d102d102c102b,0xc840c830c830c820c810c800c7f0c7e0c7d0c7c0c7c0c7b0c7a103410340c78,0xc910c900c900c8f0c8e0c8d0c8c0c8b0c8a0c890c890c880c870c870c860c85,0xc9f0c9e0c9d0c9c0c9b0c9a0c9a0c990c980c970c960c950c940c930c930c92,0xcad0cac0cab0caa0ca90ca90ca80ca70ca60ca50ca50ca40ca30ca20ca10ca0,0x10350cba0cb90cb80cb70cb60cb60cb50cb40cb30cb30cb20cb10cb00caf0cae,0x103c103b103a103910390cc50cc30cc30cc20cc00cc010380cbe103710360cbc,0x1047104610451044104410431043104210410ccd1040103f103f103e103e103d,0x1053105210511050104f104e104e104d104d104c104b104b104a104a10491048,0x105b105b105a105a105a10591059105810581057105710561055105410541053,0x10621062106110601060105f105f105f105f105e105e105d105d105c105c105c,0x106b106a106a1069106810671066106610661065106510651065106410631063,0x107210711071107110701070106f106e106e106e106e106d106d106c106c106b,0x1078107810771077107710761076107510750d0a107410741074107310721072,0x1080107f107f107f107e107e107d107c107c107b107a107a1079107910791078,0x1088108710861085108510851084108410831082108210821081108110801080,0x1092109210911090108e108f108e108d108c108c108b108a108a108910891088,0x109c109c109c109b109a109a1099109810971096109610961095109410941093,0x10a710a610a610a610a510a410a310a210a210a110a010a0109f109e109d109d,0x10b110b010af10ae10ae10ad10ad10ac10ab10ab10ab10aa10a910a910a810a8,0x10bb10ba10ba10b910b810b810b710b710b610b510b510b410b310b310b210b2,0x10c60d570d5710c510c410c310c210c110c010c010bf10be10be10bd10bd10bc,0x89810cc0d620d6210cb0d600d6010ca0d5e10c910c90d5c10c810c810c70d59]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((1664:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((1536:ℝ)*(Real.pi/2048)) ((1664:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((512:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
  · have hR0_g : γ ∈ Icc ((1664:ℝ)*(Real.pi/2048)) ((1792:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((512:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hR0_g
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
