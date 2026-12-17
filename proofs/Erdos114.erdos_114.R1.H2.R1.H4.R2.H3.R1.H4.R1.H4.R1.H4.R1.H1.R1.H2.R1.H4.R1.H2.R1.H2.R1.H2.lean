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
  | 0 => #[0x3f0c00,0x400c00,0xc000b400b01,0x380038410b02,0x3b003a410b03,0x510050420b04,0x550053420b05,0x670063430b06,0x670062430a06,0x6b0066430b07,0x7a0074440b08,0x7a0072440a08,0x7e0074440a09,0x8c007f450a0a,0x980089460a0b,0x9c0089460a0c,0xa80094470a0d,0xac0094470a0e,0xab009447090e,0xb6009e48090f,0xb9009e480910,0xc000a8490910,0xc400a8490911,0xce00b14a0912,0xd800b94b0913,0xdc00b94b0914,0xe500c24c0915,0xe900c24c0916,0xec00ca4d0816,0xef00ca4d0817,0xf800d14e0818,0xfc00d14e0819,0x10100d94f0819,0x10400d94f081a,0x10c00e050081b,0x10900e050071b,0x11400e751081c,0x11800e751081d,0x11900ed52071d,0x11c00ed52071e,0x12000f453071e,0x12300f453071f,0x12b00fa540720,0x12e00fa540721,0x1320100550721,0x1350100550722,0x1330106560622,0x1360106560623,0x13c010c570624,0x1430112580625,0x1450112580626,0x1490118590626,0x14b0118590627,0x14e011d5a0627,0x151011d5a0628,0x15601235b0629,0x14d01235b0529,0x15101285c052a,0x15301285c052b,0x156012d5d052b,0x157012d5d052c,0x15a01325e052c,0x15b01325e052d,0x14801325e042d]
  | 1 => #[0x14a01385f042d,0x14a01385f042e,0x14c013d60042f,0x14d0141610430,0x14e0146620431,0x14e0146620432,0x14b014b630332,0x14b014b630333,0x1500150640334,0x1540154650335,0x1540154650235,0x1540154650336,0x1590159660336,0x1590159660236,0x1590159660237,0x15e015e670237,0x15e015e670238,0x1620162680238,0x1620162680239,0x1620162680139,0x162016268013a,0x166016669013a,0x166016669013b,0x16b016b6a003b,0x16b016b6a013c,0x16b016b6a003c,0x16b016b6a003d,0x16f016f6b003d,0x16f016f6b003e,0x16f016f6b003f,0x16b016b6a003f,0x166016669003f,0x166016669003e,0x162016268003e,0x15e015e67003e,0x15e015e67003d,0x159015966003d,0x154015465003d,0x154015465003c,0x150015064003c,0x150015064003b,0x14b014b63003b,0x146014662003a,0x141014161003a,0x1410141610039,0x13d013d600039,0x13d013d600038,0x13801385f0038,0x13801385f0037,0x13201325e0037,0x13201325e0036,0x12d012d5d0036,0x12d012d5d0035,0x12801285c0035,0x12301235b0035,0x12301235b0034,0x11d011d5a0033,0x1180118590032,0x1120112580031,0x1120112580030,0x10c010c570030,0x106010656002f,0x106010656002e,0x100010055002e]
  | 2 => #[0x100010055002d,0xfa00fa54002d,0xfa00fa54002c,0xf400f453002c,0xf400f453002b,0xed00ed52002a,0xe700e7510029,0xe700e7510028,0xe000e0500028,0xe000e0500027,0xd900d94f0027,0xd900d94f0026,0xd100d14e0026,0xd100d14e0025,0xd100d14e0024,0xca00ca4d0024,0xca00ca4d0023,0xc200c24c0023,0xc200c24c0022,0xb900b94b0021,0xb900b94b0020,0xb100b14a001f,0xb100b14a001e,0xa800a849001e,0xa800a849001d,0xa800a849001c,0x9e009e48001b,0x9e009e48001a,0x94009447001a,0x940094470019,0x890089460018,0x890089460017,0x890089460016,0x7d007d450015,0x7d007d450014,0x700070440013,0x700070440012,0x700070440011,0x610061430011,0x740061430110,0x72006143010f,0x61006143000f,0x64004f42010e,0x61004f42010d,0x5e004f42010c,0x5c004f42010b,0x4d003841010b,0x4a003841010a,0x470038410109,0x4b0038410209,0x480038410208,0x440038410207,0x28001b400206,0x220019400205,0x1c0016400204,0x160013400203,0x180015400303,0x110010400302,0x90008400201,0x90009400301,0x400300,0x3f0300,0x3f0301,0x3f0302]
  | 3 => #[0x3f0303,0x3f0403,0x3f0404,0x3f0405,0x3f0406,0x3f0407,0x13000b3f0408,0x2100163f0409,0x2b001d3f040a,0x3300233f040b,0x3700293f050b,0x3f002e3f050c,0x4700323f050d,0x4e00363f050e,0x5400393f050f,0x5b003b3f0510,0x5f00433f0610,0x6500463f0611,0x6b00483f0612,0x72004a3f0613,0x7e0051400613,0x830051400614,0x890052400615,0x8e0053400616,0x930053400617,0xa10055410618,0xa50062410718,0xaa0062410719,0xaf006241071a,0xb4006241071b,0xc0006342071c,0xc4006342071d,0xce007042081e,0xd9007143081f,0xd4006343071f,0xdd0071430820,0xe80071440821,0xec0071440822,0xf10071440823,0xf6007d450823,0xfb007d450824,0xff007e450924,0x1090089460925,0x10d0089460926,0x1120094470926,0x1160094470927,0x11b0094470928,0x11f009e480928,0x123009e480929,0x12c00a849092a,0x13500a8490a2b,0x13e00b14a0a2c,0x14600b94b0a2d,0x14a00b94b0a2e,0x14e00c24c0a2e,0x15700c24c0b2f,0x15f00ca4d0b30,0x15a00ca4d0a30,0x16200d14e0b30,0x16700d14e0b31,0x16e00d94f0b32,0x17200d94f0b33,0x17500e0500b33,0x18200e7510c34]
  | 4 => #[0x18600e7510c35,0x18900ed520c35,0x19000f4530c36,0x19300fa540c36,0x19700fa540c37,0x19a0100550c37,0x19e0100550c38,0x1a40100550d38,0x1a70106560d38,0x1ab0106560d39,0x1ad010c570d39,0x1b40112580d3a,0x1c00118590e3b,0x1ba0118590d3b,0x1c3011d5a0e3b,0x1c901235b0e3c,0x1cb01285c0e3c,0x1cf01285c0e3d,0x1d7012d5d0f3d,0x1da01325e0f3d,0x1dd01325e0f3e,0x1e001385f0f3e,0x1e2013d600f3e,0x1e8013d60103e,0x1ee014161103f,0x1f0014662103f,0x1f2014b63103f,0x1f8014b63113f,0x1fa015064113f,0x1fc015465113f,0x201015465123f,0x203015966123f,0x200015966123e,0x204015966133e,0x200015966133d,0x203015e67133d,0x1ff015e67133c,0x1ff015e67143b,0x1fc015966143b,0x1f8015966143a,0x1f40159661439,0x1f00159661438,0x1f30159661538,0x1f10154651538,0x1ec0154651537,0x1e80154651536,0x1e40154651535,0x1e40150641635,0x1dd0150641534,0x1e00150641634,0x1d8014b631633,0x1d4014b631632,0x1d10146621632,0x1cc0146621631,0x1ca0146621730,0x1c80141611730,0x1c0014161162f,0x1c3014161172f,0x1c0013d60172f,0x1bb013d60172e,0x1b7013d60172d,0x1b401385f172d,0x1af01385f172c,0x1a701325e172b]
  | 5 => #[0x1a901325e182b,0x1a2012d5d182a,0x19d012d5d1829,0x19a01285c1829,0x19501285c1828,0x19001285c1827,0x18d01275b1827,0x18801275b1826,0x18501275a1826,0x18001275a1825,0x182012e5a1925,0x179012d591924,0x171012b581923,0x16c012a581922,0x1640127571921,0x15b0123561920,0x152011f55191f,0x14e011e55191e,0x14f0122551a1e,0x146011d541a1d,0x13d0117531a1c,0x1380115531a1b,0x1340112521a1b,0x12f010f521a1a,0x1260109511a19,0x1210106511a18,0x11d0102501a18,0x11300fb4f1a17,0x10f00fa4f1b16,0x10500f24e1b15,0x10000ef4e1b14,0xfb00ea4d1b14,0xf600e74d1b13,0xec00de4c1b12,0xe200d54b1b11,0xd700cc4a1b10,0xd200c84a1b0f,0xd200c94a1c0f,0xc700bf491c0e,0xbb00b4481c0d,0xb700b0481c0c,0xaa00a5471c0b,0xa600a1471c0a,0x9e0099461c0a,0x990095461c09,0x8b0088451c08,0x7c007a441c07,0x780076441d06,0x6c006b431d06,0x670066431d05,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0xe000e401d01,0x401d00,0x3f1d00,0x3f1e00,0x3e1e01,0x3d1e02,0x3d1e03,0x3c1e03,0x3c1e04,0x3b1e05]
  | 6 => #[0x3a1e06,0x3a1e07,0x391e08,0x391f08,0x391f09,0x381f0a,0x381f0b,0x371f0c,0x361f0d,0x361f0e,0x351f0f,0x351f10,0x342011,0x342012,0x331f12,0x332013,0x332014,0x322015,0x322016,0x312017,0x312018,0xf0006312019,0x302019,0x11000730201a,0x1c001030211a,0x3e002f30211b,0x54004330211c,0x4000302f211c,0x5600442f211d,0x6800542f211e,0x6b00562e211f,0x7a00632e2120,0x8800702e2121,0x98007e2e2222,0xa400892e2223,0xa7008a2d2224,0xb300942d2225,0xbe009e2d2226,0xc900a62d2227,0xd300af2d2228,0xd600b22d2328,0xe000ba2d2329,0xea00c22d232a,0xf400ca2d232b,0xfd00d12d232c,0x10600d82d232d,0x11000df2d232e,0x11b00e92d242f,0x12200ec2d2330,0x12400ef2d2430,0x12d00f52d2431,0x13200fa2e2431,0x13b01002e2432,0x14301062e2433,0x14b010b2e2434,0x150010f2f2434,0x15801152f2435,0x15b01182f2535,0x163011e2f2536,0x1670121302536,0x1700126302537,0x17c012f312538,0x1840133312539,0x1880136322539]
  | 7 => #[0x18a013a322639,0x192013f32263a,0x18f013b32253a,0x196014233263a,0x19e014633263b,0x1a1014934263b,0x1ad015035263c,0x1b0015336263c,0x1b8015636263d,0x1ba015b36273d,0x1be015d37273d,0x1c1016038273d,0x1c9016438273e,0x1cc016639273e,0x1cf01683a273e,0x1d3016b3b273e,0x1da016e3b273f,0x1dd01703c273f,0x1e001753c283f,0x1e301773d283f,0x1e601793e283f,0x1e9017b3f283f,0x1ec017d40283f,0x1f1018441293f,0x1f2018142283f,0x1f4018642293f,0x1f7018743293f,0x1fa018944293f,0x1f3018644293e,0x1f5018845293e,0x1f8018a46293e,0x1fa018e462a3e,0x1f6018e472a3d,0x1f4018947293d,0x1f9018f482a3d,0x1f2018d482a3c,0x1f5018e492a3c,0x1f801904a2a3c,0x1f1018e4a2a3b,0x1f4018f4b2a3b,0x1ef01914b2b3a,0x1f201924c2b3a,0x1f0018f4c2a3a,0x1eb01904c2b39,0x1ee01924d2b39,0x1e7018f4d2b38,0x1e3018e4e2b37,0x1dd018b4e2b36,0x1df018d4f2b36,0x1db018d4f2c35,0x1d201864f2b34,0x1d4018a4f2c34,0x1d00189502c33,0x1ca0185502c32,0x1c30182502c31,0x1c00181512c30,0x1b9017d512c2f,0x1bb0180512d2f,0x1b4017c512d2e,0x1b3017a512c2e,0x1ae0178512d2d,0x1a80175512d2c,0x1a10171512d2b,0x19b016d512d2a]
  | 8 => #[0x1950169512d29,0x18e0165512d28,0x1880161512d27,0x182015d512d26,0x1780155502d25,0x17d015a512e25,0x1790157502e25,0x1730152502e24,0x16d014e502e23,0x167014a502e22,0x1610145502e21,0x157013d4f2e20,0x15101384f2e1f,0x14a01344f2e1e,0x140012b4e2e1d,0x13a01274e2e1c,0x13501234e2f1b,0x12f011e4e2f1a,0x12a01194d2e1a,0x12401154d2f19,0x11e01104d2f18,0x11401074c2f17,0x10e01024c2f16,0x10800fd4c2f15,0x10300f84b2f15,0xfd00f34b2f14,0xf200e94a2f13,0xec00e44a2f12,0xe600de4a2f11,0xda00d4492f10,0xd500cf492f0f,0xd500cf49300f,0xc900c448300e,0xbc00b847300d,0xb600b247300c,0xa900a646300b,0xa300a046300a,0x950093453009,0x90008e453008,0x80007f443007,0x7b007a443006,0x6a0069433005,0x650064433004,0x570056423004,0x520051423003,0x40003f413003,0x3a0039413002,0x380038413101,0xf000f403101,0x403100,0x3f3100,0x3e3100,0x3e3101,0x3d3102,0x3c3103,0x3c3104,0x3b3104,0x3b3105,0x3a3106,0x3a3107,0x393107,0x393108,0x383108,0x383109]
  | 9 => #[0x37310a,0x36320b,0x36320c,0x35310d,0x35320d,0x34320e,0x34320f,0x33320f,0x333210,0x323211,0x313212,0x303213,0x303214,0x2f3215,0x2e3216,0x2e3217,0x2d3217,0x2c3218,0x2c3219,0x2b321a,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x11000b29331d,0x15000e28331e,0x19001027331f,0x450035273320,0x2a001b263320,0x4d003c263321,0x360026253321,0x550043253322,0x6c0059253323,0x5d004a243323,0x73005e243324,0x650051233324,0x7a0064233325,0x6c0057223325,0x80006a223326,0x87006f213327,0x98007f213328,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb400961d342c,0xc300a31d342d,0xc900a81c342e,0xd700b41c342f,0xcf00ad1b342f,0xdd00b91b3430,0xd600b21a3430,0xe300bd1a3431,0xdc00b7193431,0xea00c2193432,0xf600cd193433,0xf000c7183433,0xff00d4183534,0xf900ce173534,0xf600cb173434,0x10500d9173535,0x10c00dd163536]
  | 10 => #[0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x12a00f5153539,0x13500ff15353a,0x13b010314353b,0x147010c14353c,0x149010f14363c,0x14e011315363c,0x159011c15363d,0x164012415363e,0x168012816363e,0x173013016363f,0x177013417363f,0x17c013818363f,0x180013b19363f,0x184013f1a363f,0x18a01461b373f,0x18801431b363f,0x18e014a1c373f,0x18501421c373e,0x18901461d373e,0x18d014a1e373e,0x191014d1f373e,0x18701461f373d,0x18b014a20373d,0x18f014e21373d,0x186014721373c,0x18a014a22373c,0x18e014e23373c,0x184014723373b,0x189014b24373b,0x18d014e25373b,0x183014825373a,0x187014b26373a,0x17e0144263739,0x1820148273739,0x17d0145283738,0x1780142293737,0x17a0145293837,0x17e01482a3837,0x173013f2a3736,0x17901452b3836,0x17401422c3835,0x16b013b2c3834,0x16f013f2d3834,0x16b013c2e3833,0x166013a2f3832,0x15d01332f3831,0x1620137303831,0x15d0134313830,0x154012d31382f,0x159013132382f,0x155012f33382e,0x14c012833382d,0x150012c34382d,0x148012534382c,0x144012235382b,0x140012036382a,0x1370119363829,0x13c011e373829,0x1330116373828,0x1300114383827,0x127010d383826]
  | 11 => #[0x124010b393825,0x11b0104393824,0x12101093a3824,0x11801023a3823,0x11000fa3a3822,0x10d00f93b3821,0x10400f13b3820,0x10a00f73c3820,0x10200f03c381f,0xf900e83c381e,0xf700e73d381d,0xef00e03d381c,0xef00e13d391c,0xe700d93d391b,0xe400d73e381a,0xdd00d13e3919,0xd400c93e3918,0xcb00c13e3817,0xd300c83f3917,0xca00c13f3916,0xc200b93f3915,0xba00b23f3914,0xb100aa3f3913,0xa800a23f3912,0xb100aa403912,0xa900a3403911,0xa0009b403910,0x98009340390f,0x8f008b40390e,0x87008340390d,0x7e007b40390c,0x75007240390b,0x6c006a40390a,0x630061403909,0x5a0058403908,0x50004f403907,0x460045403906,0x3c003c403905,0x320031403904,0x270027403903,0x1c001c403902,0xf000f403901,0x403900,0x3f3900,0x3f3901,0x3f3902,0x3e3903,0x3e3904,0x3d3905,0x3d3906,0x3d3907,0x3c3908,0x3c3909,0x3c390a,0x3b390b,0x21001e3b390c,0x1400113a390d,0x3500313a390e,0x30002c39390f,0x460041393910,0x45003f383911,0x570051383912,0x570050373913,0x670060373914]
  | 12 => #[0x580050363914,0x680060363915,0x6a0061353916,0x79006f353917,0x7b0071343918,0x89007e343919,0x7d0073333919,0x8c008033391a,0x8e008232391b,0x9c008e32391c,0x92008431391c,0x9f009131391d,0xa2009330391e,0xaf009f30391f,0xa600962f391f,0xaa00992e3920,0xb700a52e3921,0xbb00a82d3922,0xbf00ab2c3923,0xc400af2b3924,0xd000b92b3925,0xc800b22a3925,0xd400bd2a3926,0xd900c1293927,0xd200ba283927,0xde00c4283928,0xe300c8273929,0xe800cc26392a,0xed00d025392b,0xf200d424392c,0xf800d823392d,0xfd00dc22392e,0x10300e021392f,0x10800e4203930,0x11400ee203931,0x10e00e81f3931,0x11400ec1e3932,0x11900f11d3933,0x11f00f51c3934,0x11a00f01b3934,0x12500f91b3935,0x12000f41a3935,0x12b00fd1a3936,0x12600f8193936,0x1310102193937,0x12c00fd183937,0x1370106183938,0x1320101173938,0x13e010a173939,0x1380106163939,0x13f010a15393a,0x13a010514393a,0x145010f14393b,0x140010a13393b,0x14c011313393c,0x147010e12393c,0x142010a11393c,0x14d011311393d,0x148010e10393d,0x154011810393e,0x151011510383e,0x15f012010393f,0x15d011d10383f,0x146010b10383d]
  | 13 => #[0x14b011011383d,0x13f010711383c,0x144010c12383c,0x139010212383b,0x13e010713383b,0x13200fe13383a,0x12c00f9143839,0x12900f6143739,0x12000ef143838,0x12300f2153738,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0x10400da183734,0xf700cf183733,0xf100ca193732,0xe400bf193731,0xea00c51a3731,0xdd00ba1a3730,0xe400c11b3730,0xd700b51b372f,0xd000b01c372e,0xca00ab1d372d,0xc400a61e372c,0xcc00ae1f372c,0xbe00a11f372b,0xb7009c20372a,0xa8008f203729,0xb10097213729,0xa20089213728,0xa90090223628,0x9c0084223727,0xa5008e233727,0x93007d233626,0x9d0086243626,0x8d0077243625,0x970082253625,0x870072253624,0x92007d263624,0x81006d263623,0x7b0068273622,0x750063283621,0x6f005f293620,0x5a004b29361f,0x69005a2a361f,0x5400452a361e,0x6400552b361e,0x4d00402b361d,0x47003a2c361c,0x4100352d361b,0x1c00132d361a,0x3b00302e361a,0x1800102e3619,0x35002b2f3619,0x14000d2f3618,0xf000a303617,0xa0007313616,0x50004313615,0x50004323615,0x323614,0x333614,0x333613]
  | 14 => #[0x343512,0x343612,0x353611,0x353510,0x36350f,0x37350e,0x37350d,0x38350c,0x39350b,0x39350a,0x3a3509,0x3a3508,0x3b3508,0x3b3507,0x3c3506,0x3c3505,0x3d3504,0x3d3503,0x3e3502,0x3e3501,0x3f3501,0x3f3500,0x3f3400,0x403500,0xf000f403401,0x3a003a413402,0x400040413403,0x470046413404,0x4e004d413405,0x640063423406,0x6b0069423407,0x720070423408,0x840081433409,0x8a008843340a,0x91008e43340b,0x98009543340c,0x9f009b43340d,0xa700a243340e,0xb500b044340f,0xbc00b6443410,0xc300bd443411,0xca00c2443312,0xd100c9443313,0xd800cf443314,0xdf00d5443315,0xe600db443316,0xed00e2443317,0xf400e8443318,0xfb00ee443319,0x10300f444331a,0x10a00fa44331b,0x111010044331c,0x118010644331d,0x11f010c44331e,0x126011244331f,0x12e0118443320,0x12f0118433221,0x137011e433222,0x13e0124433223,0x145012a433224,0x1410126423224,0x148012b423225,0x1500131423226,0x1570137423227]
  | 15 => #[0x15a0139413228,0x162013e413229,0x166014040322a,0x16d014640322b,0x16c014440312b,0x17001473f322c,0x178014d3f322d,0x176014b3f312d,0x17a014d3e312e,0x18101523e312f,0x18501543d3130,0x18901553c3131,0x190015b3c3132,0x18d01573b3132,0x194015d3b3133,0x198015e3a3134,0x19c0160393135,0x198015d383135,0x19f0160383036,0x1a30161373037,0x1a70163363038,0x1a30160353038,0x1ab0165353039,0x1a70162343039,0x1b0016734303a,0x1ac016433303a,0x1a8016132303a,0x1b0016632303b,0x1ad016331303b,0x1b30165312f3c,0x1af0162302f3c,0x1ab015f2f2f3c,0x1b401642f2f3d,0x1b001612e2f3d,0x1ac015e2d2f3d,0x1b101602c2f3e,0x1ad015d2b2f3e,0x1a701562a2e3e,0x1aa015a2a2f3e,0x1af015c292f3f,0x1ac0159292e3f,0x1a90155282e3f,0x1a50152272e3f,0x1a1014f262e3f,0x19d014c252e3f,0x1990149242e3f,0x1970145242d3f,0x1930142232d3f,0x18f013e222d3f,0x1810135212d3e,0x17d0131202d3e,0x174012b202d3d,0x16d01231f2c3d,0x17001271f2d3d,0x15f01191e2c3c,0x15501121e2c3b,0x150010e1d2c3b,0x14601061d2c3a,0x14401031d2b3a,0x13c00ff1d2c39,0x13900fb1d2b39,0x12f00f41d2b38,0x12500ec1d2b37,0x11a00e41d2b36]
  | 16 => #[0x10f00db1d2b35,0x10c00d81d2a35,0x10400d21d2b34,0x10100cf1d2a34,0xf600c61d2a33,0xea00bc1d2a32,0xe400b81e2a31,0xd800ae1e2a30,0xcb00a41e2a2f,0xbe00981e2a2e,0xc3009c1f292e,0xc600a01f2a2e,0xb800941f2a2d,0xb500911f292d,0xa700841f292c,0xb0008d20292c,0xa1008020292b,0x91007220292a,0x9c007c21292a,0x8b006e212929,0x7a005e212928,0x860069222928,0x730059222927,0x5e0046222926,0x690050232826,0x6d0054232926,0x570040232925,0x4a0035242824,0x250014242823,0x42002e252823,0x130007252822,0x262821,0x262820,0x272820,0x27281f,0x28281f,0x28281e,0x29281d,0x29271d,0x29271c,0x2a271c,0x2a271b,0x2b271a,0x2c2719,0x2c2718,0x2d2717,0x2e2717,0x2e2716,0x2e2715,0x2f2715,0x302714,0x302713,0x302613,0x312612,0x322611,0x322610,0x33260f,0x34260f,0x34260e,0x34260d,0x35260d,0x36260c,0x36260b,0x36250b]
  | 17 => #[0x37260a,0x382609,0x382508,0x392507,0x3a2507,0x3a2506,0x3a2505,0x3b2505,0x3c2504,0x3c2503,0x3d2502,0x3e2501,0x3e2500,0x3f2400,0x402400,0xe000e402401,0x380038412401,0x390039412402,0x510050422403,0x560055422404,0x690067432405,0x740073442405,0x790078442406,0x790077442306,0x880086452407,0x8d008b452408,0x9b0098462309,0xa800a447230a,0xad00a947230b,0xb400b048230b,0xb900b448230c,0xc500bf49230d,0xca00c449230e,0xd100ca4a230e,0xd600ce4a230f,0xe100d84b2310,0xe600dc4b2311,0xeb00e14c2211,0xf000e54c2212,0xf600e94c2213,0xfb00ee4d2213,0x10000f24d2214,0x10a00fb4e2215,0x11401044f2216,0x11901074f2217,0x1230110502218,0x1290113502219,0x1280112502119,0x131011951211a,0x137011d51211b,0x13b012152211b,0x140012452211c,0x145012752211d,0x14f012e53211e,0x154013253211f,0x158013554211f,0x15d0138542120,0x15c0136542020,0x165013c552021,0x16a013e552022,0x1700141552023,0x1730144562023,0x1790146562024,0x17e0149562025]
  | 18 => #[0x187014e572026,0x18c0150572027,0x18b014c571f27,0x1920152572028,0x1950154582028,0x1990152581f29,0x19e0153581f2a,0x1a40155581f2b,0x1a70157591f2b,0x1ac0158591f2c,0x1b2015a591f2d,0x1b7015b591f2e,0x1bd015c591f2f,0x1bb0156591e2f,0x1c301585a1e30,0x1c801595a1e31,0x1ce01595a1e32,0x1d3015a5a1e33,0x1d9015b5a1e34,0x1d601535a1d34,0x1dc01545a1d35,0x1e101545a1d36,0x1df0153591d36,0x1e701545a1d37,0x1e40154591d37,0x1ea0154591d38,0x1e7014c591c38,0x1ec014c591c39,0x1f2014c591c3a,0x1ef014c581c3a,0x1f5014c581c3b,0x1f2014c571c3b,0x1ef0143571b3b,0x1f40143571b3c,0x1f70143561b3d,0x1f50143551b3d,0x1fa0143551b3e,0x1f7013a551a3e,0x1f4013a541a3e,0x1f2013a531a3e,0x1f5013a521a3f,0x1f20139511a3f,0x1ef013051193f,0x1ec013050193f,0x1ea01304f193f,0x1e7012f4e193f,0x1e4012f4d193f,0x1e101264d183f,0x1de01264c183f,0x1db01254b183f,0x1d601254b183e,0x1d301244a183e,0x1d0012449183e,0x1cd011b49173e,0x1ca011a48173e,0x1c1011947173d,0x1be011846173d,0x1bb011046163d,0x1b6011745173c,0x1b2010e45163c,0x1af010e44163c,0x1a6010c43163b,0x1a3010b42163b,0x19d010a42163a]
  | 19 => #[0x199010242153a,0x19a010941163a,0x1900100411539,0x18d00ff401539,0x18300fc3f1538,0x17900f93e1537,0x16f00f03e1436,0x16b00ee3d1436,0x16500ed3d1435,0x16100eb3c1435,0x15b00e93c1434,0x15600e73b1434,0x15000e53b1433,0x14a00e33b1432,0x14100d93a1332,0x13b00d73a1331,0x13500d53a1330,0x13000d2391330,0x12900d039132f,0x12200cd39132e,0x11d00c938132e,0x11600c638132d,0x11300c038122d,0x10c00bd38122c,0x10600b937122c,0xff00b637122b,0xf800b237122a,0xf100af371229,0xe300a6361228,0xdb00a1361227,0xd00097361126,0xc80093361125,0xc0008e361124,0xb80089361123,0xb00083361122,0xac007e361022,0xa7007d361121,0x9e0075351121,0x9a0072361020,0x91006c36101f,0x7c005b35101e,0x87006536101e,0x7d005d36101d,0x73005536101c,0x67004c36101b,0x630047360f1b,0x56003c360f1a,0x470030360f19,0x340021360f18,0x18000a360f17,0x360f16,0x250015370f16,0x370f15,0x370f14,0x370f13,0x370e13,0x370e12,0x380e12,0x380e11,0x380e10,0x380e0f,0x390e0e,0x390d0e,0x390e0d]
  | 20 => #[0x390e0c,0x390d0b,0x3a0d0b,0x3a0d0a,0x3b0d09,0x3b0d08,0x3b0d07,0x3c0d06,0x3c0c06,0x3c0c05,0x3d0c04,0x3d0c03,0x3e0c02,0x3e0c01,0x380038410b01,0x4f004f420b03,0x770071440b07,0x88007d450a09,0x950089460a0a,0xa40094470a0c,0xb3009e480a0e,0xb2009e48090e,0xbd00a849090f,0xc700b14a0910,0xcb00b14a0911,0xd400b94b0912,0xde00c24c0913,0xe100c24c0914,0xeb00ca4d0915,0xee00ca4d0916,0xf100d14e0816,0xf500d14e0817,0xfd00d94f0818,0x10600e0500819,0x10e00e751081a,0x11100e751081b,0x10e00e751071b,0x11900ed52081c,0x11c00ed52081d,0x11d00f453071d,0x12400fa54071e,0x12800fa54071f,0x12f0100550720,0x1360106560721,0x1390106560722,0x137010c570622,0x13a010c570623,0x1400112580624,0x1460118590625,0x14c011d5a0626,0x15201235b0627,0x15401235b0628,0x15a01285c0629,0x14f01285c0529,0x154012d5d052a,0x15e01385f052d,0x14c013d60042e,0x14d014161042f,0x14e0146620430,0x14f014b630432,0x1500150640333,0x1540154650334,0x166016669003b,0x166016669013c]
  | 21 => #[0x166016669003c,0x16b016b6a003e,0x162016268003f,0x15e015e67003f,0x159015966003e,0x154015465003e,0x150015064003e,0x150015064003d,0x14b014b63003d,0x146014662003c,0x141014161003c,0x141014161003b,0x13d013d60003b,0x13d013d60003a,0x13801385f003a,0x13201325e0039,0x12d012d5d0039,0x12d012d5d0038,0x12801285c0038,0x12801285c0037,0x12301235b0037,0x11d011d5a0036,0x11d011d5a0035,0x1180118590035,0x1120112580035,0x1120112580034,0x10c010c570033,0x1060106560032,0x1000100550031,0xfa00fa540030,0xf400f453002f,0xed00ed52002e,0xed00ed52002d,0xe700e751002d,0xe700e751002c,0xe000e050002c,0xe000e050002b,0xd900d94f002a,0xd100d14e0029,0xd100d14e0028,0xca00ca4d0028,0xca00ca4d0027,0xc200c24c0026,0xb900b94b0025,0xb900b94b0024,0xb100b14a0023,0xb100b14a0022,0xa800a8490022,0xa800a8490021,0xa800a8490020,0x9e009e480020,0x9e009e48001f,0x94009447001e,0x94009447001d,0x89008946001c,0x89008946001b,0x89008946001a,0x7d007d45001a,0x7d007d450019,0x700070440018,0x700070440017,0x700070440016,0x610061430015,0x610061430014]
  | 22 => #[0x610061430013,0x4f004f420012,0x4f004f420011,0x69004f420110,0x66004f42010f,0x38003841000f,0x56003841010e,0x53003841010d,0x50003841010c,0x36000e40010a,0x31000e400109,0x38001d400209,0x33001c400208,0x2d001c400207,0x45003240040a,0x4a003440040b,0x4d003b40050b,0x53003d40050c,0x59003f40050d,0x5f004140050e,0x64004240050f,0x6a0044400510,0x6d004d400610,0x7d0053410611,0x820054410612,0x880054410613,0x8d0054410614,0x9a0056420615,0x9f0056420616,0xa40056420617,0xa80056420618,0xb40063430718,0xb80063430719,0xbd006343071a,0xc8007044071b,0xcc007044071c,0xd1007044071d,0xd7007d45071d,0xdf007d45081e,0xe4007d45081f,0xe5008946071f,0xee0089460820,0xf20089460821,0xfc0094470822,0x1000094470823,0x105009e480823,0x109009e480824,0x10e009e480924,0x11700a8490925,0x11b00a8490926,0x12300b14a0927,0x12800b14a0928,0x12c00b94b0928,0x13000b94b0929,0x13800c24c092a,0x14100c24c0a2b,0x14500ca4d0a2b,0x14900ca4d0a2c,0x14d00d14e0a2c,0x15100d14e0a2d,0x15800d94f0a2e,0x16500e0500b2f,0x16900e0500b30,0x16700e7510a30]
  | 23 => #[0x16d00e7510b30,0x17400ed520b31,0x17800ed520b32,0x17b00f4530b32,0x17f00f4530b33,0x18200fa540b33,0x18b00fa540c34,0x18e0100550c34,0x1920100550c35,0x1950106560c35,0x1990106560c36,0x19c010c570c36,0x1a20112580c37,0x1a90118590c38,0x1af0118590d38,0x1b5011d5a0d39,0x1b801235b0d39,0x1bb01235b0d3a,0x1be01285c0d3a,0x1c801285c0e3b,0x1ca012d5d0e3b,0x1c4012d5d0d3b,0x1cc01325e0e3b,0x1d001325e0e3c,0x1d201385f0e3c,0x1d8013d600e3d,0x1de013d600f3d,0x1e10141610f3d,0x1e60146620f3e,0x1e9014b630f3e,0x1ee014b63103e,0x1f4015064103f,0x1f6015465103f,0x1fe015966113f,0x1f9015966103f,0x200015e67113f,0x206015e67123f,0x208016268123f,0x204016268123e,0x209016268133e,0x205016268133d,0x201016268133c,0x201016268143b,0x1fd016268143a,0x1fa015e67143a,0x1f6015e671439,0x1f2015e671438,0x1f6015e671538,0x1ef0159661537,0x1ea0159661536,0x1e70154651635,0x1db0150641633,0x17e012d591925,0x176012b581924,0x1680128571922,0x1600125561921,0x1570121551920,0x14a011b54191e,0x14b011f541a1e,0x142011a531a1d,0x12b010c511a1a,0x1210105501a19,0x11800fe4f1a18,0x10a00f54e1b16]
  | 24 => #[0xf100e24c1b13,0xe600d94b1b12,0xdc00d04a1b11,0xcc00c2491b0f,0xcc00c3491c0f,0xaf00a9471c0c,0x90008c451c09,0x81007e441c08,0x3b1e06,0x3a1e08,0x3a1f08,0x391f0a,0x381f0c,0x371f0d,0x371f0e,0x361f0f,0x361f10,0x352011,0x352012,0x351f12,0x342013,0x342014,0x342015,0x332015,0x332016,0x13000a332017,0x39002b332018,0x38002a322019,0x4f003f32201a,0x52004232211a,0x63005232211b,0x65005331211c,0x74006131211d,0x82006d31211e,0x8f007831211f,0x9b0083312120,0x9d0084302121,0xab0090302222,0xb60099302223,0xc000a2302224,0xcb00ab302225,0xd500b3302226,0xde00bb302227,0xe800c2302228,0xea00c5302328,0xf400cc302329,0xfd00d330232a,0x10600da30232b,0x10f00e130232c,0x11700e730232d,0x11d00ec31232d,0x12500f231232e,0x13000fb31242f,0x13600fe312330,0x1380101312430,0x1410107312431,0x145010b322431,0x14e0111322432,0x1560116322433,0x162011f332434,0x16a0123332435,0x16c0127332535,0x171012b342535,0x178012f342536]
  | 25 => #[0x1840137352537,0x18c013c352538,0x190013f362538,0x1970143362539,0x19d014a372639,0x1a5014e37263a,0x1a2014a37253a,0x1a8015138263a,0x1b0015438263b,0x1b3015739263b,0x1be015d3a263c,0x1c201603b263c,0x1c901633b263d,0x1cb01683b273d,0x1cf016a3c273d,0x1d2016c3d273d,0x1d9016f3d273e,0x1dc01723e273e,0x1e001743f273e,0x1e3017640273e,0x1ea017940273f,0x1ed017b41273f,0x1ef017f41283f,0x1f5018343283f,0x1f7018544283f,0x1fa018645283f,0x1fd018846283f,0x1ff018d46293f,0x1ff018a47283f,0x202018e47293f,0x204019048293f,0x207019249293f,0x200018f49293e,0x20301914a293e,0x20501934b293e,0x20801974b2a3e,0x20401964c2a3d,0x20101924c293d,0x20601984d2a3d,0x20001964d2a3c,0x20201974e2a3c,0x1fe01974f2a3b,0x1fc019a502b3a,0x1fa0196502a3a,0x1f80199512b39,0x1f20196512b38,0x1f50198522b38,0x1ee0196522b37,0x1e80193522b36,0x1e60196532c35,0x1de018f532b34,0x1df0193532c34,0x1d9018f532c33,0x1d5018f542c32,0x1cf018b542c31,0x1c90188542c30,0x1c30185542c2f,0x1c40187542d2f,0x1be0184542d2e,0x1bc0181542c2e,0x1b70180542d2d,0x1b1017d542d2c,0x1ab0179542d2b,0x1a50175542d2a]
  | 26 => #[0x19b016f532d29,0x19f0172542d29,0x195016b532d28,0x18f0167532d27,0x1890163532d26,0x183015f532d25,0x1840160532e25,0x17a0159522e24,0x1740155522e23,0x16e0151522e22,0x1640149512e21,0x15e0144512e20,0x1580140512e1f,0x14e0138502e1e,0x1480133502e1d,0x143012f502e1c,0x13901274f2f1b,0x13301224f2f1a,0x13301214f2e1a,0x12901194e2f19,0x12301154e2f18,0x119010b4d2f17,0x11301064d2f16,0x10d01024d2f15,0x10200f84c2f14,0xf700ee4b2f13,0xf100e94b2f12,0xe000da4a2f10,0xcf00ca49300e,0xc300be48300d,0xbd00b948300c,0xb100ad47300b,0x9e009b463009,0x8a0089453007,0x10500da193534,0xfc00d1183434,0x10b00de183535,0x11700e8183536,0x12300f2183537,0x11d00ed173537,0x12900f6173538,0x13400ff173539,0x13f010817353a,0x14a011117353b,0x155011917353c,0x158011c17363c,0x162012417363d,0x167012818363d,0x171013018363e,0x176013419363e,0x18c01471c363f,0x190014a1d363f,0x194014e1e363f,0x19b01541f373f,0x19801511f363f,0x19e015820373f,0x199015421373e,0x19d015822373e,0x1a1015b23373e,0x197015523373d,0x19b015824373d,0x19f015c25373d,0x196015525373c,0x19a015926373c]
  | 27 => #[0x19e015c27373c,0x195015627373b,0x199015928373b,0x19c015d29373b,0x193015629373a,0x197015a2a373a,0x19201572b3739,0x196015a2c3739,0x18d01542c3738,0x19101582d3738,0x18901512d3737,0x18e01572e3837,0x18801522f3736,0x18901542f3836,0x18d0158303836,0x1850152303835,0x180014f313834,0x1840153323834,0x17c014c323833,0x1800150333833,0x1770149333832,0x16f0143333831,0x1730147343831,0x16f0144353830,0x166013e35382f,0x16a014236382f,0x162013b36382e,0x166013f37382e,0x15e013937382d,0x15a013638382c,0x152013038382b,0x156013439382b,0x14e012d39382a,0x14a012b3a3829,0x14201243a3828,0x14701293b3828,0x13f01223b3827,0x136011c3b3826,0x13b01203c3826,0x133011a3c3825,0x12b01133c3824,0x13001183d3824,0x12801113d3823,0x120010a3d3822,0x11d01093e3821,0x11501023e3820,0x10d00fb3e381f,0x11301003f381f,0x10b00fa3f381e,0x10300f33f381d,0xfb00ec3f381c,0x10200f240391c,0xfa00ec40391b,0xf100e440381a,0xea00de403919,0xe200d7403918,0xd900cf403817,0xda00cf403917,0xe000d5413917,0xd800ce413916,0xd000c7413915,0xc800c0413914,0xc000b9413913,0xb800b2413912]
  | 28 => #[0xb000aa413911,0xa800a3413910,0xa0009b41390f,0x98009441390e,0x90008c41390d,0x88008541390c,0x80007d41390b,0x77007541390a,0x6f006d413909,0x670065413908,0x5f005e413907,0x570056413906,0x4f004e413905,0x3e3902,0x3d3904,0x3c3907,0x3b3909,0x3b390a,0x3a390b,0x3a390c,0x39390d,0x39390e,0x38390f,0x373910,0x2a0025373911,0x44003e373912,0x290023363912,0x44003d363913,0x45003e353914,0x590051353915,0x46003e343915,0x5b0052343916,0x5d0054333917,0x600056323918,0x710066323919,0x630058313919,0x74006931391a,0x78006b30391b,0x87007a30391c,0x7b006e2f391c,0x8b007d2f391d,0x8f00802e391e,0x9300832d391f,0x9700872c3920,0xa500942c3921,0xaa00972b3922,0xaf009b2a3923,0xb3009f293924,0xc000ab293925,0xb800a3283925,0xbd00a7273926,0xca00b2273927,0xc300ab263927,0xd000b6263928,0xc800af253928,0xd500ba253929,0xcd00b3243929,0xda00bf24392a,0xd300b823392a,0xe000c323392b,0xd900bc22392b,0xe500c722392c,0xde00c021392c,0xeb00cb21392d]
  | 29 => #[0xe400c520392d,0xf000d020392e,0xea00c91f392e,0xf600d41f392f,0xf000ce1e392f,0xfc00d81e3930,0x10200dd1d3931,0xfc00d71c3931,0x10800e11c3932,0x10200db1b3932,0x10e00e61b3933,0x10800e01a3933,0x11400ea1a3934,0x10e00e5193934,0x11400e9183935,0x12000f3183936,0x11b00ee173936,0x12700f8173937,0x12100f3163937,0x12800f7153938,0x12e00fc143939,0x134010113393a,0x13b010512393b,0xfd00d5193733,0xf700d01a3732,0xf100cc1b3731,0xeb00c71c3730,0xe500c21d372f,0xd800b71d372e,0xdf00be1e372e,0xd200b21e372d,0xd900b91f372d,0xd300b520372c,0xcd00b021372b,0xc000a421372a,0xba009f223729,0xc200a7233729,0xb4009b233728,0xb20099233628,0xae0096243727,0xb7009f253727,0xa70090253626,0xa1008b263625,0xaa0094273625,0x9c0087273624,0x960083283623,0x91007f293622,0x810070293621,0x8c007b2a3621,0x8800772b3620,0x7700672b361f,0x7200632c361e,0x7f006f2d361e,0x6d005f2d361d,0x5a004d2d361c,0x69005c2e361c,0x5500492e361b,0x5000452f361a,0x4c0042303619,0x48003f313618,0x2b0022313617,0x45003c323617,0x27001f323616,0x23001c333615]
  | 30 => #[0x21001a343614,0x343613,0x353512,0x353612,0x363611,0x363510,0x37350f,0x38350d,0x39350c,0x3a350a,0x3b3509,0x3c3507,0x3d3505,0x3e3503,0x1b001b403402,0x560055413406,0x5e005c413407,0x790077423409,0x81007e42340a,0x88008542340b,0x8f008c42340c,0x97009342340d,0x9f009a42340e,0xa600a142340f,0xae00a8423410,0xbc00b6433411,0xc300bc433312,0xca00c2433313,0xd200c9433314,0xd900cf433315,0xe000d6433316,0xe200d6423317,0xe900dd423318,0xf100e3423319,0xf800ea42331a,0x10000f042331b,0x10700f642331c,0x10e00fd42331d,0x11100fe41331e,0x118010441331f,0x120010b413320,0x1260110413221,0x122010b403221,0x1290111403222,0x1310117403223,0x139011d403224,0x13401193f3224,0x13b011f3f3225,0x14301253f3226,0x14601263e3227,0x14e012c3e3228,0x15501323e3229,0x151012e3d3229,0x15801343d322a,0x15c01363c322b,0x15a01343c312b,0x15f01383b322c,0x167013d3b322d,0x166013b3b312d,0x169013d3a312e,0x17101433a312f,0x16d013f39312f,0x1750145393130,0x1790147383131]
  | 31 => #[0x181014d383132,0x17d0149373132,0x185014f373133,0x181014b363133,0x1890151363134,0x185014d353134,0x18d0153353135,0x189014f343135,0x18f0152343036,0x18b014f333036,0x1930154333037,0x1900151323037,0x1940153313038,0x190014f303038,0x1980155303039,0x19401522f3039,0x19d01572f303a,0x19901542e303a,0x19e01562d303b,0x19a01532c303b,0x1a001552c2f3c,0x19c01522b2f3c,0x199014f2a2f3c,0x19d0151292f3d,0x199014e282f3d,0x1a20153282f3e,0x19e0150272f3e,0x19a014d262f3e,0x1940146252e3e,0x197014a252f3e,0x1a0014f252f3f,0x1950145232e3f,0x1910142222e3f,0x18d013e212e3f,0x189013b202e3f,0x18501371f2e3f,0x18201341f2d3f,0x17e01301e2d3f,0x17a012d1d2d3f,0x17001261d2d3e,0x16c01221c2d3e,0x162011b1c2d3d,0x15b01141b2c3d,0x15e01171b2d3d,0x151010d1b2c3c,0x14c01081a2c3c,0x14201011a2c3b,0x13700f91a2c3a,0x13500f51a2b3a,0x12d00f11a2c39,0x12a00ed1a2b39,0x11f00e51a2b38,0x11400dd1a2b37,0x10900d41a2b36,0xfd00ca1a2b35,0xfa00c71a2a35,0xf100c11a2b34,0xf500c31b2a34,0xe800b91b2a33,0xdc00af1b2a32,0xcf00a41b2a31,0xd600ab1c2a31,0xc900a01c2a30,0xbb00951c2a2f]
  | 32 => #[0xb500901d2a2e,0xb2008d1d292e,0xa700841d2a2d,0xad00891e292d,0x9d007b1e292c,0x8d006d1e292b,0x9700771f292b,0x8600681f292a,0x800063202929,0x6c0051202928,0x65004c212927,0x590041222826,0x32001e232824,0xbe00b948230d,0xd000c849230f,0xdb00d24a2310,0xe600dc4b2211,0x10500f64d2215,0x10f00ff4e2216,0x11501034e2217,0x11f010b4f2218,0x124010f4f2219,0x123010e4f2119,0x12d011550211a,0x132011950211b,0x13c012051211c,0x141012451211d,0x14b012b52211e,0x150012e52211f,0x1590135532120,0x1580132532020,0x15e0135532021,0x1630138532022,0x167013b542022,0x16c013e542023,0x1720141542024,0x17b0146552025,0x1800148552026,0x186014b552027,0x1840147551f27,0x18b014d552028,0x18e0150562028,0x192014e561f29,0x198014f561f2a,0x19d0151561f2b,0x1a30153561f2c,0x1a60155571f2c,0x1ab0156571f2d,0x1b10158571f2e,0x1b70159571f2f,0x1b50153571e2f,0x1ba0154571e30,0x1c00155571e31,0x1c50156571e32,0x1cb0157571e33,0x1d00158571e34,0x1ce0151571d34,0x1d10151561d35,0x1d60151561d36,0x1dc0152561d37,0x1e10152561d38,0x1dc014a551c38,0x1e2014a551c39,0x1e5014a541c3a]
  | 33 => #[0x1ea014a541c3b,0x1e7014a531c3b,0x1e50142531b3b,0x1ea0142531b3c,0x1e70142521b3c,0x1ed0142521b3d,0x1ea0141511b3d,0x1ed0141501b3e,0x1ea0139501a3e,0x1e701384f1a3e,0x1e501384e1a3e,0x1ea01384e1a3f,0x1e801384d1a3f,0x1e2012e4c193f,0x1df012e4b193f,0x1dc012d4a193f,0x1da012d49193f,0x1d7012c48193f,0x1d3012348183f,0x1d0012347183f,0x1ce012246183f,0x1c8012246183e,0x1c5012145183e,0x1c2012044183e,0x1be011744173e,0x1bb011743173e,0x1b3011542173d,0x1b0011441173d,0x1ac010b41163d,0x1ad011340173d,0x1a6011240173c,0x1a3010a40163c,0x19f01083f163c,0x19501063e163b,0x19201043d163b,0x18c01033d163a,0x18800fb3d153a,0x18801013c163a,0x17e00f83c1539,0x17a00f63b1539,0x17400f53b1538,0x17000f33a1538,0x16900f13a1537,0x16500ef391537,0x15b00e6391436,0x15600e3381436,0x15000e1381435,0x14b00df371435,0x14500dc371434,0x13e00da371433,0x13900d7361433,0x13200d4361432,0x12e00ce361332,0x12700cb361331,0x11b00c4351330,0x11400c135132f,0x10d00be35132e,0x10700ba34132e,0x10000b634132d,0xfc00b034122d,0xf500ac34122c,0xed00a834122b,0xe700a333122b,0xdf009f33122a]
  | 34 => #[0xd7009a331229,0xce0095331228,0xc60090331227,0xb90085331126,0xb1007f331125,0xa70079331124,0x9e0072331123,0x94006b331122,0x900066331022,0x8a0064331121,0x7a0056331020,0x6e004d33101f,0x61004333101e,0x53003733101d,0x41002933101c,0x45002d34101b,0x3e0026340f1b,0x260013340f1a,0x340f19,0x340f18,0x350f17,0x350f16,0x350f15,0x350f14,0x360f13,0x360e13,0x360e12,0x360e11,0x370e10,0x370e0f,0x370e0e,0x380d0e,0x380e0d,0x380e0c,0x390d0a,0x3a0d09,0x3a0d08,0x3b0d06,0x3b0c06,0x3c0c04,0x3d0c02,0x3e0c00,0x3f0000,0x400000,0x400001,0x380038410002,0x380038410003,0x4f004f420004,0x4f004f420005,0x610061430006,0x610061430007,0x700070440008,0x700070440009,0x7d007d45000a,0x89008946000b,0x89008946000c,0x94009447000d,0x94009447000e,0x9e009e48000f,0x9e009e480010,0xa800a8490010,0xa800a8490011,0xb100b14a0012,0xb900b94b0013]
  | 35 => #[0xb900b94b0014,0xc200c24c0015,0xc200c24c0016,0xca00ca4d0016,0xca00ca4d0017,0xd100d14e0018,0xd100d14e0019,0xd900d94f0019,0xd900d94f001a,0xe000e050001b,0xe700e751001c,0xe700e751001d,0xed00ed52001d,0xed00ed52001e,0xf400f453001e,0xf400f453001f,0xfa00fa540020,0xfa00fa540021,0x1000100550021,0x1000100550022,0x1060106560022,0x1060106560023,0x10c010c570024,0x1120112580025,0x1120112580026,0x1180118590026,0x1180118590027,0x11d011d5a0027,0x11d011d5a0028,0x12301235b0029,0x12801285c002a,0x12801285c002b,0x12d012d5d002b,0x12d012d5d002c,0x13201325e002c,0x13201325e002d,0x13801385f002d,0x13801385f002e,0x13d013d60002f,0x1410141610030,0x1460146620031,0x1460146620032,0x14b014b630032,0x14b014b630033,0x1500150640034,0x1540154650035,0x1540154650036,0x1590159660036,0x1590159660037,0x15e015e670037,0x15e015e670038,0x1620162680038,0x1620162680039,0x162016268003a,0x166016669003a,0x16f016f6b013f,0x16b016b6a013f,0x16b016b6a023f,0x166016669023f,0x166016669023e,0x162016268033e,0x162016268023e,0x15e015e67033e,0x15e015e67033d]
  | 36 => #[0x159015966033d,0x159015966043d,0x154015465043d,0x154015465043c,0x150015064043c,0x150015064043b,0x14f014b63043b,0x14f014662043a,0x16e014662053a,0x16d014161053a,0x16c0141610539,0x16b013d600539,0x16b013d600538,0x17d01385f0638,0x17c01385f0637,0x17a01325e0637,0x17801325e0636,0x176012d5d0636,0x175012d5d0635,0x17201285c0635,0x17001235b0635,0x16e01235b0634,0x17a01235b0734,0x175011d5a0733,0x1700118590732,0x16b0112580731,0x1680112580730,0x16d010c570830,0x15f010656072f,0x167010656082f,0x164010656082e,0x161010055082e,0x15d010055082d,0x15a00fa54082d,0x15700fa54082c,0x15300f453082c,0x15000f453082b,0x15600f453092b,0x14f00ed52092a,0x14700e7510929,0x14300e7510928,0x14000e0500928,0x13c00e0500927,0x13800d94f0927,0x13400d94f0926,0x13000d14e0926,0x12c00d14e0925,0x12c00d14e0a24,0x12800ca4d0a24,0x12400ca4d0a23,0x12000c24c0a23,0x11b00c24c0a22,0x11300b94b0a21,0x10e00b94b0a20,0x10800b14a0b1f,0x10100b14a0a1e,0xff00a8490b1e,0xfa00a8490b1d,0xf600a8490b1c,0xec009e480b1b,0xe8009e480b1a,0xe20097470b1a,0xdd0097470b19,0xe000a2470c19]
  | 37 => #[0xd5009f460c18,0xd0009f460c17,0xcb009e460c16,0xc00099450c15,0xbb0098450c14,0xaf0091440c13,0xaa008f440c12,0xa5008c440c11,0x9e0089430d11,0x990086430d10,0x930083430d0f,0x850077420d0e,0x7f0073420d0d,0x7a006f420d0c,0x74006b420d0b,0x690061410e0b,0x63005c410e0a,0x5c0056410d09,0x5d0057410e09,0x570052410e08,0x51004d410e07,0x380035400e06,0x30002e400e05,0x270026400e04,0x1f001f400f03,0x160016400f02,0xc000c400f01,0x400f00,0x3f0f00,0x3f0f01,0x3f0f02,0x3f0f03,0x3f1003,0x3f1004,0x3f1005,0x11000f3f1006,0x2300203f1007,0x30002c3f1008,0x3c00373f1109,0x4500403f110a,0x4d00473f100b,0x4e00483f110b,0x5700503f110c,0x5f00573f110d,0x67005d3f110e,0x6f00643f110f,0x77006a3f1110,0x78006c3f1210,0x8000723f1211,0x8700783f1212,0x8e007d3f1213,0x980087401213,0x9f008c401214,0xa60090401215,0xac0095401216,0xb3009a401217,0xc000a4411218,0xc200a7411318,0xc800ab411319,0xce00af41131a,0xd500b341131b,0xe100bc42131c,0xe700bf42131d,0xed00c242131e]
  | 38 => #[0xf800ca43131f,0x10000d1431420,0x10b00d8441421,0x11100da441422,0x11700dd441423,0x11c00e0451423,0x12100e2451424,0x12c00e7461425,0x13100e9461426,0x13800f2471526,0x13d00f4471527,0x14300f5471528,0x14700f8481528,0x14d00f9481529,0x15600fd49152a,0x15c00fe49152b,0x15e010549162b,0x16801084a162c,0x16501004a152c,0x171010a4b162d,0x176010b4b162e,0x17a010d4c162e,0x17f010d4c162f,0x188010f4d1630,0x18b01104e1630,0x19301194e1731,0x19901114f1632,0x19c011a4f1732,0x1a1011b4f1733,0x1a5011b501733,0x1ad011c511734,0x1b2011c511735,0x1b5011d521735,0x1b80126521835,0x1c00126531836,0x1c30127541836,0x1c90127541837,0x1cb0127551837,0x1d10127551838,0x1d30128561838,0x1d90128561839,0x1de0131571939,0x1e6013158193a,0x1ee013159193b,0x1f101325a193b,0x1f801325b193c,0x1fc013b5b1a3c,0x1fe013b5c1a3c,0x203013b5c1a3d,0x206013b5d1a3d,0x208013b5e1a3d,0x20d013b5e1a3e,0x20f013b5f1a3e,0x21301455f1b3e,0x2150145601b3e,0x21c0145611b3f,0x21f0146621b3f,0x224014e631c3f,0x2260150641c3f,0x2290154651c3f,0x22c0157651d3f,0x22e0159661d3f,0x2290159661d3e,0x22c0160661e3e]
  | 39 => #[0x2270160661e3d,0x2290160671e3d,0x2240160671e3c,0x2210168671f3b,0x21f0168661f3b,0x21a0168661f3a,0x2150168661f39,0x2100168661f38,0x2120170662038,0x20f0170652038,0x2080168651f37,0x20a0170652037,0x2050170652036,0x2000170652035,0x1fd0170642035,0x1f8016f642034,0x1f0016f632033,0x1ed0176632132,0x1ea0175622132,0x1e50174622131,0x1df0174622130,0x1dc0173612130,0x1d7017261212f,0x1d4017160212f,0x1cf017060212e,0x1ca016f60212d,0x1cb017460222d,0x1c801735f222d,0x1c301715f222c,0x1bb016e5e222b,0x1b2016b5d222a,0x1ad01695d2229,0x1aa01675c2229,0x1a501655c2228,0x19f01635c2227,0x19d01645b2327,0x19801625b2326,0x195015f5a2326,0x18f015d5a2325,0x1870158592324,0x17e0152582323,0x179014f582322,0x1700149572321,0x1670143562320,0x1680145562420,0x15f013f55241f,0x158013955231e,0x159013b55241e,0x150013454241d,0x147012d53241c,0x142012953241b,0x13d012652241b,0x138012252241a,0x12f011a512419,0x1290116512418,0x1250112502418,0x11b010a4f2417,0x11601074f2516,0x10c00fe4e2515,0x10700fa4e2514,0x10200f54d2514,0xfd00f14d2513,0xf200e84c2512,0xe700de4b2511]
  | 40 => #[0xdc00d44a2510,0xd700cf4a250f,0xcc00c549260e,0xc000ba48260d,0xba00b548250c,0xba00b648260c,0xae00aa47260b,0xa900a547260a,0xa1009d46260a,0x9b0099462609,0x8e008b452608,0x7f007d442607,0x790078442606,0x6e006d432606,0x690068432605,0x560055422604,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0xe000e402701,0x402700,0x3f2700,0x3e2701,0x3d2702,0x3d2703,0x3c2703,0x3c2704,0x3b2705,0x3b2805,0x3a2806,0x3a2807,0x392808,0x392809,0x38280a,0x38280b,0x37280c,0x36280d,0x36290e,0x35290f,0x352810,0x352910,0x342911,0x342912,0x332912,0x332913,0x332914,0x322915,0x322916,0x312917,0x1e0014312918,0x430037312a19,0x27001c302a19,0x42003530291a,0x450038302a1a,0x5b004c302a1b,0x6c005d302a1c,0x5e004e2f2a1c,0x6f005f2f2a1d,0x7f006d2f2a1e,0x82006f2e2a1f,0x90007c2e2a20,0x9d00882e2a21,0xaa00932e2a22]
  | 41 => #[0xac00952e2b22,0xb800a02e2b23,0xb900a02d2a24,0xbb00a22d2b24,0xc700ac2d2b25,0xd200b52d2b26,0xdc00be2d2b27,0xe700c72d2b28,0xf100d02d2b29,0xfb00d82d2b2a,0x10700e22d2c2b,0x11000ea2d2c2c,0x10e00e72d2b2c,0x11a00f12d2c2d,0x12300f92d2c2e,0x12c01002d2c2f,0x13601072d2c30,0x13f010e2d2c31,0x14301122e2c31,0x14c01182e2c32,0x14e011b2e2d32,0x15701222e2d33,0x155011f2e2c33,0x16001282e2d34,0x164012c2f2d34,0x16d01322f2d35,0x17501382f2d36,0x179013b302d36,0x1820141302d37,0x18e014a312d38,0x196014f312d39,0x19c0156322e39,0x1a4015b322e3a,0x1a8015e332e3a,0x1b00163332e3b,0x1b30166342e3b,0x1bf016e352e3c,0x1c20171362e3c,0x1ca0175362e3d,0x1d0017b372f3d,0x1ce0178372e3d,0x1d3017e382f3d,0x1db0182382f3e,0x1de0185392f3e,0x1e101873a2f3e,0x1e5018a3b2f3e,0x1ec018e3b2f3f,0x1ef01903c2f3f,0x1f301933d2f3f,0x1f801993e303f,0x1fb019b3f303f,0x1fe019d40303f,0x201019f41303f,0x20301a142303f,0x20601a343303f,0x20901a544303f,0x20101a244303e,0x20601a745313e,0x20901a946313e,0x20401a847313d,0x20701aa48313d,0x20001a648313c,0x20201a849313c,0x20501aa4a313c]
  | 42 => #[0x1fe01a74a313b,0x20101a94b313b,0x1fc01a94b323a,0x1fe01ab4c323a,0x1fd01a84c313a,0x1f701a74c3239,0x1fa01a94d3239,0x1f301a64d3238,0x1ef01a44e3237,0x1e801a04e3236,0x1eb01a34f3236,0x1e4019f4f3235,0x1dd019b4f3234,0x1d90199503233,0x1db019c503333,0x1d40198503332,0x1cd0194503331,0x1ca0192513330,0x1c3018e51332f,0x1bc018a51332e,0x1b6018651332d,0x1af018151332c,0x1a8017d51332b,0x1a2017951332a,0x19b0174513329,0x1950170513328,0x190016d513427,0x1890168513426,0x17f0160503425,0x1830163513425,0x179015b503424,0x1720157503423,0x16c0152503422,0x166014d503421,0x15c01454f3420,0x15501404f341f,0x14f013b4f341e,0x14501324e341d,0x13e012d4e341c,0x13801284e341b,0x13201234e341a,0x12e011e4d341a,0x12801194d3419,0x128011a4d3519,0x12201154d3518,0x117010b4c3417,0x117010b4c3517,0x11101064c3516,0x10b01014c3515,0x10600fc4b3515,0x10000f74b3514,0xf500ec4a3513,0xee00e74a3512,0xe800e24a3511,0xdd00d7493510,0xd700d149350f,0xca00c648350e,0xbe00ba47350d,0xb800b447350c,0xaa00a746350b,0xa400a246350a,0x960094453509,0x90008f453508,0x810080443507]
  | 43 => #[0x7c007b443606,0x6b006a433605,0x650065433504,0x570057423604,0x520052423603,0x400040413603,0x3a003a413602,0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3e3600,0x3e3601,0x3d3602,0x3c3603,0x3c3604,0x3b3604,0x3b3605,0x3a3606,0x3a3607,0x393607,0x393608,0x383608,0x383609,0x37360a,0x36360b,0x36360c,0x35360d,0x34360e,0x34360f,0x33360f,0x333610,0x323711,0x313612,0x313712,0x20001303713,0x70005303714,0xd00082f3715,0x11000c2e3716,0x16000f2e3717,0x16000f2d3717,0x1a00122c3718,0x1f00152c3719,0x2300182b371a,0x27001a2a371b,0x2a001d2a371c,0x2a001d29371c,0x2e001f29371d,0x31002228371e,0x35002527371f,0x520043273720,0x3d002f263720,0x5a004a263721,0x470038253721,0x620050253722,0x770064253723,0x690057243723,0x7d006a243724,0x71005d233724,0x84006f233725,0x780063223725,0x8b0075223726,0x91007a213727,0x980080203728]
  | 44 => #[0xab0091203829,0xaf00941f372a,0xb100961f382a,0xc000a41f382b,0xb7009c1e382b,0xc600a91e382c,0xbe00a11d382c,0xcc00ae1d382d,0xd300b31c382e,0xe000be1c382f,0xd900b81b382f,0xe600c31b3830,0xdf00bd1a3830,0xed00c81a3831,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x13100fe153839,0x13c010715383a,0x143010c14383b,0x14e011514383c,0x153011915383c,0x15e012215383d,0x160012415393d,0x16b012d15393e,0x169012a15383e,0x16f013116393e,0x17a013916393f,0x17e013d17393f,0x182014118393f,0x187014419393f,0x18b01481a393f,0x18f014c1b393f,0x193014f1c393f,0x18901481c393e,0x18d014c1d393e,0x191014f1e393e,0x19501531f393e,0x18b014c1f393d,0x18f015020393d,0x193015321393d,0x18a014c21393c,0x18e015022393c,0x192015323393c,0x188014c23393b,0x18d015024393b,0x191015425393b,0x187014d25393a,0x18b015026393a,0x1820149263939,0x186014d273939,0x181014a283938,0x17c0147293937,0x180014b2a3937,0x17701442a3936,0x17b01482b3936]
  | 45 => #[0x17601452c3935,0x16d013e2c3934,0x17101422d3934,0x16c013f2e3933,0x168013c2f3932,0x15f01352f3931,0x1630139303931,0x15f0136313930,0x156012f31392f,0x15a013332392f,0x156013033392e,0x14d012933392d,0x152012e34392d,0x149012734392c,0x145012435392b,0x141012236392a,0x138011a363929,0x13d011f373929,0x1350118373928,0x1310116383927,0x128010f383926,0x125010c393925,0x11d0105393924,0x122010a3a3924,0x11901033a3923,0x11100fc3a3922,0x10e00fa3b3921,0x10500f33b3920,0x10b00f83c3920,0x10300f13c391f,0xfa00e93c391e,0xf800e83d391d,0xe500d83e391a,0xcc00c13e3917,0x3f3800,0x3f3801,0x3f3802,0x3e3804,0x3d3805,0x3d3806,0x3d3807,0x3c3808,0x3c3809,0x3c380a,0x3b380b,0x20001d3b380c,0x12000e3a380d,0x3400303a380e,0x2f002b39380f,0x450040393810,0x44003e383811,0x560050383812,0x56004f373813,0x66005f373814,0x56004f363814,0x67005f363815,0x690060353816,0x78006e353817,0x7a006f343818,0x88007d343819,0x7c0071333819,0x8a007e33381a,0x8d008132381b,0x9a008d32381c]
  | 46 => #[0x90008331381c,0x9e008f31381d,0xa1009230381e,0xae009d30381f,0xa500952f381f,0xa900982e3820,0xb500a32e3821,0xb900a62d3822,0xbe00a92c3823,0xc200ad2b3824,0xce00b82b3825,0xc700b02a3825,0xc500ae2a3725,0xd300bb2a3826,0xd700bf293827,0xce00b6283727,0xdb00c0283728,0xdf00c4273729,0xe400c826372a,0xe900cb25372b,0xef00cf24372c,0xf400d323372d,0xf900d722372e,0xff00db21372f,0x10400df203730,0x11000e9203731,0x10a00e31f3731,0x10f00e71e3732,0x11500ec1d3733,0x11b00f01c3734,0x11500ea1b3734,0x12100f41b3735,0x11b00ef1a3735,0x12700f81a3736,0x12100f3193736,0x12d00fc193737,0x12700f7183737,0x12500f5183637,0x1330101183738,0x12e00fc173738,0x12b00f9173638,0x1370102173639,0x13100fd163639,0x138010215363a,0x13200fd14363a,0x13e010614363b,0x139010113363b,0x144010a13363c,0x13f010612363c,0x13a010111363c,0x146010a11363d,0x141010510363d,0x14c010e10363e,0x157011710363f,0x155011410353f,0x14a010b10353e,0x147010810343e,0x13b00ff10343d,0x140010411343d,0x13500fb11343c,0x13a00ff12343c,0x12e00f612343b,0x13400fb13343b,0x12800f213343a]
  | 47 => #[0x12200ed143439,0x11600e4143438,0x11b00e9153438,0x10d00dc153337,0x10600d7163336,0xfa00cd163335,0x10000d3173335,0xf400c8173334,0xfa00ce183334,0xed00c4183333,0xe700bf193332,0xda00b4193331,0xe100ba1a3331,0xd300af1a3330,0xdb00b61b3330,0xcd00aa1b332f,0xc700a51c332e,0xc400a21c322e,0xbe009d1d322d,0xb800991e322c,0xc000a01f322c,0xb200941f322b,0xac008f20322a,0x9c0081203229,0xa5008a213229,0x96007c213228,0xa00086223228,0x8f0077223227,0x9a0081233227,0x890072233226,0x94007c243226,0x83006d243225,0x8e0078253225,0x7d0068253224,0x860070263124,0x770063263223,0x71005e273222,0x6e005b273122,0x680056283121,0x630051293120,0x4b003b29311f,0x5d004d2a311f,0x4400362a311e,0x5700482b311e,0x3d00302b311d,0x36002a2c311c,0x2f00242d311b,0x2d311a,0x28001e2e311a,0x2e3119,0x2100182f3119,0x2f3118,0x303117,0x313116,0x313115,0x323015,0x323014,0x333014,0x333013,0x343012,0x353011,0x353010,0x36300f,0x37300e]
  | 48 => #[0x37300d,0x38300c,0x39300b,0x39300a,0x3a3009,0x3a3008,0x3b2f08,0x3b2f07,0x3c2f06,0x3c2f05,0x3d2f04,0x3d2f03,0x3e2f02,0x3e2f01,0x3f2f01,0x3f2f00,0x402f00,0xf000f402f01,0xf000f402e01,0x3a0039412f02,0x40003f412f03,0x460046412e04,0x4d004d412e05,0x630062422e06,0x6a0068422e07,0x71006f422e08,0x820080432e09,0x890086432e0a,0x8f008c432e0b,0x960092432e0c,0x9d0099432e0d,0xa4009f432e0e,0xb300ad442e0f,0xb200ac442d0f,0xb900b2442d10,0xc000b8442d11,0xc700be442d12,0xcd00c4442d13,0xd400ca442d14,0xdb00d0442d15,0xe200d6442d16,0xe900dc442d17,0xf000e2442d18,0xf700e8442d19,0xf600e7442c19,0xfe00ee442d1a,0x10500f4442d1b,0x10400f2442c1b,0x10b00f8442c1c,0x11200fe442c1d,0x1190103442c1e,0x1200109442c1f,0x127010e442c20,0x1290110432c21,0x1300115432c22,0x137011b432c23,0x1360119432b23,0x13f0120432c24,0x13a011c422c24,0x1400120422b25,0x1470125422b26,0x14e012a422b27,0x152012c412b28,0x1590131412b29]
  | 49 => #[0x15c0132402b2a,0x1630137402b2b,0x1620135402a2b,0x16601383f2b2c,0x16e013e3f2b2d,0x16c013b3f2a2d,0x16f013c3e2a2e,0x17601413e2a2f,0x17a01423d2a30,0x17d01443c2a31,0x18501483c2a32,0x18101453b2a32,0x18601473b2933,0x188014a3b2a33,0x18c014b3a2a34,0x18a01483a2934,0x18d0149392935,0x1890146382935,0x191014b382936,0x195014c372937,0x199014d362938,0x195014a352938,0x1930147352838,0x19d014f352939,0x199014c342939,0x1970148342839,0x19e014d34283a,0x19b014a33283a,0x197014632283a,0x19f014b32283b,0x19b014831283b,0x1a3014c31283c,0x19f014930283c,0x19b01462f283c,0x19901422f273c,0x1a101472f273d,0x19d01442e273d,0x19901412d273d,0x19d01422c273e,0x19a013f2b273e,0x196013c2a273e,0x19a013e29273f,0x197013a29263f,0x193013728263f,0x190013327263f,0x18c013026263f,0x188012d25263f,0x185012925253f,0x183012a24263f,0x180012524253f,0x17c012223253f,0x178011f22253f,0x16b011621253e,0x167011220253e,0x163010d20243e,0x15a010820243d,0x15601041f243d,0x14700fa1e243c,0x14400f51e233c,0x13e00f31e243b,0x13a00ef1e233b,0x13500ea1d233b,0x12b00e41d233a,0x12100dd1d2339]
  | 50 => #[0x11700d51d2338,0x11400d11d2238,0x10900c91d2237,0xfe00c11d2236,0xf300b91d2235,0xe800b01d2234,0xd800a31d2133,0xcc00991d2132,0xc700961e2131,0xba008c1e2130,0xac00811e212f,0x9e00751e212e,0xa300791f202e,0x94006c1f202d,0x84005e1f202c,0x8f006920202c,0x7e005b20202b,0x6c004a20202a,0x79005721202a,0x660046212029,0x47002b211f28,0x5f0041222028,0x46002c222027,0x221f26,0x36001e231f26,0x231f25,0x241f24,0x241f23,0x251f23,0x251f22,0x261f21,0x261f20,0x271f20,0x271e1f,0x281e1f,0x281e1e,0x291e1d,0x291e1c,0x2a1e1c,0x2a1e1b,0x2b1e1a,0x2c1e19,0x2c1e18,0x2c1d18,0x2d1d17,0x2e1d17,0x2e1d16,0x2e1d15,0x2f1d15,0x301d14,0x301d13,0x311d12,0x321d11,0x321d10,0x321c10,0x331c0f,0x341c0f,0x341c0e,0x341c0d,0x351c0d,0x361c0c,0x361c0b,0x371c0a,0x381c09]
  | 51 => #[0x381c08,0x381b08,0x391b07,0x3a1b07,0x3a1b06,0x3a1b05,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b02,0x3e1b01,0x3e1b00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a01,0x380038411a02,0x50004f421a03,0x540053421a04,0x670066431a05,0x730072441a05,0x770075441a06,0x770075441906,0x860083451907,0x8a0087451908,0x980094461909,0xa500a047190a,0xa900a347190b,0xb100ab48190b,0xb500ae48190c,0xc100b949190d,0xc600bc49190e,0xcc00c34a190e,0xd000c54a180f,0xdb00ce4b1810,0xe000d24b1811,0xe500d74c1811,0xea00da4c1812,0xef00dd4c1813,0xf400e24d1813,0xf900e54d1814,0x10300ed4e1815,0x10c00f44f1816,0x10b00f24f1716,0x11000f44f1717,0x11a00fb501718,0x11e00fd501719,0x127010351171a,0x12c010551171b,0x12f010452161b,0x135010a52171c,0x13a010b52171d,0x142010a53161e,0x146010b53161f,0x14a010d54161f,0x14f010e541620,0x1580110551621,0x15c0111551622,0x15f0109551523,0x1650112561623,0x16a0112561624,0x1680109561524,0x16d0109561525,0x175010c571526]
  | 52 => #[0x17a010c571527,0x17e010c571528,0x1820112581528,0x1860112581529,0x1840112581429,0x189011258142a,0x18e011258142b,0x191011859142b,0x195011859142c,0x19a011859142d,0x19f011859142e,0x1a4011859142f,0x1a1011859132f,0x1a8011d5a1330,0x1ad011d5a1331,0x1b2011d5a1332,0x1b6011d5a1333,0x1bb011d5a1334,0x1b7011d5a1234,0x1bc011d5a1235,0x1c0011d5a1236,0x1be0118591236,0x1c5011d5a1237,0x1c20118591237,0x1c70118591238,0x1c20118591138,0x1c70118591139,0x1cb011859113a,0x1c9011258113a,0x1c4011258103a,0x1cd011258113b,0x1c5010c57103b,0x1ca010c57103c,0x1cb010656103d,0x1c60106560f3d,0x1c30100550f3d,0x1c80100550f3e,0x1c500fa540f3e,0x1c300f4530f3e,0x1be00ed520e3f,0x1bc00e7510e3f,0x1b900e0500e3f,0x1b200e0500d3f,0x1b600d94f0e3f,0x1b000d94f0d3f,0x1ad00d14e0d3f,0x1ab00ca4d0d3f,0x1a800c24c0d3f,0x1a100c24c0c3f,0x19e00b94b0c3f,0x19a00b94b0c3e,0x19700b14a0c3e,0x19400a8490c3e,0x19200a4480c3e,0x1830097470b3d,0x1800097460b3d,0x1790097450b3c,0x171008b450a3c,0x1760097440b3c,0x166008b430a3b,0x163008b420a3b,0x15f008b420a3a,0x15b008b410a3a,0x157008b410a39]
  | 53 => #[0x14b007e400939,0x143007e3f0938,0x13a007d3e0937,0x135007d3e0936,0x131007d3d0936,0x12c007d3d0935,0x12400703d0835,0x11f006f3c0835,0x11a006f3c0834,0x115006f3b0834,0x110006e3b0833,0x10b006e3b0832,0xfd00613a0732,0x106006d3a0832,0x101006d3a0831,0xf300603a0730,0xed005f390730,0xe8005e39072f,0xe2005e39072e,0xdc005c38072e,0xd6005b38072d,0xcd004f38062d,0xc7004e38062c,0xc0004c37062c,0xba004b37062b,0xb4004a37062a,0xae0049370629,0x9f0043360628,0x980041360627,0x850033360526,0x7e0031360525,0x76002e360524,0x6d002b360523,0x640027360522,0x55001b360422,0x4a0017360421,0x34000c350421,0x3e0011360420,0x2f000b36041f,0x35041e,0x18000336041e,0x36041d,0x36041c,0x36041b,0x36031b,0x36031a,0x360319,0x360318,0x360317,0x360316,0x370216,0x370315,0x370314,0x370213,0x370212,0x380212,0x380211,0x380210,0x38020f,0x39020e,0x39010e,0x39010d,0x39010c,0x39010b]
  | 54 => #[0x3a010b,0x3a010a,0x3b0109,0x3b0008,0x3b0108,0x3b0107,0x3c0006,0x3c0005,0x3d0004,0x3d0003,0x3e0002,0x3e0001,0x380038410001,0x4f004f420003,0x700070440007,0x7d007d450009,0x89008946000a,0x94009447000c,0x9e009e48000e,0xa800a849000f,0xb100b14a0010,0xb100b14a0011,0xb900b94b0012,0xc200c24c0013,0xc200c24c0014,0xca00ca4d0015,0xd100d14e0016,0xd100d14e0017,0xd900d94f0018,0xe000e0500019,0xe700e751001a,0xe700e751001b,0xed00ed52001c,0xf400f453001d,0xfa00fa54001e,0xfa00fa54001f,0x1000100550020,0x1060106560021,0x10c010c570022,0x10c010c570023,0x1120112580024,0x1180118590025,0x11d011d5a0026,0x12301235b0027,0x12301235b0028,0x12801285c0029,0x12d012d5d002a,0x13d013d60002e,0x141014161002f,0x1460146620030,0x1500150640033,0x1540154650034,0x166016669013f,0x162016268013f,0x162016268023f,0x15e015e67023f,0x159015966023e,0x159015966033e,0x154015465033e,0x150015064033e,0x150015064033d,0x14b014b63033d,0x14f014b63043d,0x14f014662043c]
  | 55 => #[0x14f014161043c,0x14f014161043b,0x14e013d60043b,0x14e013d60043a,0x16b01385f053a,0x16901325e0539,0x168012d5d0539,0x167012d5d0538,0x17701285c0638,0x17601285c0637,0x17401235b0637,0x170011d5a0636,0x16e011d5a0635,0x16b0118590635,0x1690112580635,0x1670112580634,0x1720112580734,0x16d010c570733,0x1680106560732,0x1620100550731,0x15c00fa540730,0x16400fa540830,0x15600f453072f,0x15d00f453082f,0x15700ed52082e,0x15300ed52082d,0x15000e751082d,0x14c00e751082c,0x14900e050082c,0x14500e050082b,0x14b00e050092b,0x14300d94f092a,0x13c00d14e0929,0x13800d14e0928,0x13400ca4d0928,0x13000ca4d0927,0x12800c24c0926,0x11f00b94b0925,0x11f00b94b0a24,0x11700b14a0a23,0x11200b14a0a22,0x10e00a8490a22,0x10900a8490a21,0x10500a8490a20,0x100009e480a20,0xff009e480b1f,0xf20094470a1e,0xf50097470b1e,0xf00097470b1d,0xe60097460b1c,0xe10097460b1b,0xdc0096460b1a,0xd60095450b1a,0xd10095450b19,0xd4009e450c19,0xc80099440c18,0xc30098440c17,0xbe0096440c16,0xb2008f430c15,0xac008d430c14,0xa7008b430c13,0x9a0081420c12,0x94007e420c11,0x960081420d11]
  | 56 => #[0x90007e420d10,0x8a007a420d0f,0x810071410d0f,0x7b006d410d0e,0x750069410d0d,0x6e0064410d0c,0x680060410d0b,0x55004f400e0a,0x4d0047400d09,0x4e0049400e09,0x470042400e08,0x3f003c400e07,0x58005240110a,0x5e005740100b,0x5f005940110b,0x67005f40110c,0x6e006540110d,0x75006a40110e,0x7c007040110f,0x830075401110,0x840077401210,0x940085411211,0x9a008a411212,0xa1008f411213,0xa70093411214,0xb5009e421215,0xbb00a2421216,0xc100a6421217,0xc700aa421218,0xcf00b3431318,0xd500b6431319,0xdb00ba43131a,0xe600c244131b,0xec00c544131c,0xf200c844131d,0xf700cd45131d,0xfd00cf45131e,0x10300d245131f,0x10800d646131f,0x10f00dd461420,0x11500df461421,0x11f00e5471422,0x12500e7471423,0x12900ea481423,0x12f00eb481424,0x13800ef491425,0x13e00f1491426,0x14000f7491526,0x14a00fb4a1527,0x14f00fc4a1528,0x15300fe4b1528,0x15800ff4b1529,0x16101024c152a,0x16701024c152b,0x16d010c4d162b,0x172010c4d162c,0x17301054e152c,0x17b010e4e162d,0x18401104f162e,0x18d011150162f,0x1920111501630,0x1950112511630,0x1a0011c521731,0x1a30113521632]
  | 57 => #[0x1a8011d531732,0x1ae011d531733,0x1b1011d541733,0x1b6011d541734,0x1b9011e551734,0x1be011e551735,0x1c40127561835,0x1c90127561836,0x1cc0128571836,0x1d40128581837,0x1dc0128591838,0x1e301285a1839,0x1e601325a1939,0x1e901325b1939,0x1ee01325b193a,0x1f101325c193a,0x1f601325c193b,0x1f801325d193b,0x1fb01325e193b,0x20001325e193c,0x205013b5f1a3c,0x20d013d601a3d,0x20f0141611a3d,0x2160146621a3e,0x21a0146621b3e,0x21c014b631b3e,0x2230150641b3f,0x2250154651b3f,0x22b0159661c3f,0x22d015e671c3f,0x230015e671d3f,0x2320162681d3f,0x22d0162681d3e,0x2300162681e3e,0x22b0162681e3d,0x2260162681e3c,0x2240168681f3b,0x21f0168681f3a,0x21c0168671f3a,0x2170168671f39,0x2120168671f38,0x2140171672038,0x20a0168661f37,0x20d0170662037,0x2070170662036,0x1f3016f642033,0x19c01615b2227,0x18c015a592325,0x1830155582324,0x175014c572322,0x16c0146562321,0x1640142552420,0x155013654231e,0x156013854241e,0x14c013153241d,0x134011e51241a,0x12a0116502419,0x120010e4f2418,0x11101024e2516,0xf700ec4c2513,0xec00e24b2512,0xe100d84a2511,0xd100c949250f,0xb300ae47250c]
  | 58 => #[0xb300ae47260c,0x930090452609,0x840082442608,0x3b2806,0x3a2808,0x39280a,0x38280c,0x37280d,0x37290e,0x36290f,0x362810,0x362910,0x352911,0x352912,0x342913,0x342914,0x1b0013342915,0x332915,0x1a0011332916,0x3d0032332917,0x530047332918,0x56004a322a19,0x66005832291a,0x68005a322a1a,0x770068322a1b,0x79006a312a1c,0x880077312a1d,0x950082312a1e,0xa1008d312a1f,0xad0098312a20,0xb00099302a21,0xbb00a3302a22,0xbd00a5302b22,0xc800af302b23,0xd000b6302a24,0xd200b8302b24,0xdc00c1302b25,0xe600c9302b26,0xf000d1302b27,0xfa00d9302b28,0x10300e1302b29,0x10d00e8302b2a,0x11800f2302c2b,0x12100f9302c2c,0x11f00f7302b2c,0x12a0100302c2d,0x12f0105312c2d,0x138010c312c2e,0x1400112312c2f,0x1490119312c30,0x151011f312c31,0x1560123322c31,0x15e0129322c32,0x160012c322d32,0x1690132322d33,0x167012f322c33,0x175013b332d34,0x17d0141332d35,0x1810144342d35,0x189014a342d36,0x1950152352d37,0x19d0157352d38,0x1a1015a362d38,0x1a9015f362d39]
  | 59 => #[0x1ab0162362e39,0x1af0166372e39,0x1b6016a372e3a,0x1ba016d382e3a,0x1c20172382e3b,0x1c50175392e3b,0x1d0017c3a2e3c,0x1d4017e3b2e3c,0x1db01823b2e3d,0x1e001883c2f3d,0x1e201883d2e3d,0x1e4018b3d2f3d,0x1eb018f3d2f3e,0x1ee01913e2f3e,0x1f101943f2f3e,0x1f50196402f3e,0x1fc019a402f3f,0x1ff019c412f3f,0x201019e422f3f,0x20b01a745303f,0x20e01a946303f,0x21101ab47303f,0x21301ad48303f,0x21601af49303f,0x20f01ac49303e,0x21301b14a313e,0x21601b34b313e,0x21101b24c313d,0x21401b34d313d,0x20d01b04d313c,0x21001b24e313c,0x20b01b14f313b,0x20901b350323a,0x20701b050313a,0x20501b1513239,0x1fe01ae513238,0x20101b0523238,0x1fa01ad523237,0x1f301a9523236,0x1ef01a8533235,0x1e901a4533234,0x1e201a1533233,0x1e301a3533333,0x1df01a2543332,0x1d9019e543331,0x1d2019a543330,0x1cc019654332f,0x1c5019254332e,0x1bf018e54332d,0x1b8018a54332c,0x1b2018654332b,0x1ac018154332a,0x1a2017a533329,0x1a5017d543329,0x19c0176533328,0x1960173533427,0x190016e533426,0x18a016a533425,0x1800162523424,0x17a015d523423,0x1730159523422,0x1690151513421,0x163014c513420,0x15d014751341f]
  | 60 => #[0x153013f50341e,0x14d013a50341d,0x147013550341c,0x13d012c4f341b,0x13601274f341a,0x12c011e4e3419,0x12d011f4e3519,0x12701194e3518,0x11b010f4d3417,0x11c01104d3517,0x116010b4d3516,0x11001064d3515,0x10500fc4c3514,0xfa00f14b3513,0xf400ec4b3512,0xe300dc4a3510,0xd100cc49350e,0xc500c048350d,0xbf00bb48350c,0xb200af47350b,0x9f009d463509,0x8b0089453507,0x650065433604,0x10c00e2193834,0x11200e7183835,0x11e00f1183836,0x12a00fa183837,0x12400f5173837,0x13000ff173838,0x13b0108173839,0x146011117383a,0x151011917383b,0x15c012217383c,0x167012a17383d,0x16e013118393d,0x16b012e18383d,0x178013918393e,0x176013618383e,0x17c013d19393e,0x19701531d393f,0x19b01561e393f,0x19f015a1f393f,0x1a3015d20393f,0x19d015a21393e,0x1a1015e22393e,0x1a5016123393e,0x19b015a23393d,0x19f015e24393d,0x1a3016125393d,0x19a015b25393c,0x19e015e26393c,0x1a2016127393c,0x198015b27393b,0x19c015e28393b,0x1a0016229393b,0x197015b29393a,0x19b015f2a393a,0x196015c2b3939,0x19a015f2c3939,0x19101592c3938,0x195015c2d3938,0x18c01562d3937,0x19001592e3937,0x18b01572f3936]
  | 61 => #[0x18f015a303936,0x1860154303935,0x1820151313934,0x1860155323934,0x17d014e323933,0x1810152333933,0x179014b333932,0x1700145333931,0x1740149343931,0x1700146353930,0x167014035392f,0x16c014436392f,0x163013d36392e,0x168014137392e,0x15f013a37392d,0x15b013838392c,0x153013138392b,0x157013639392b,0x14f012f39392a,0x14c012d3a3929,0x14301263a3928,0x148012b3b3928,0x14001243b3927,0x138011d3b3926,0x13c01223c3926,0x134011b3c3925,0x12c01143c3924,0x13101193d3924,0x12901123d3923,0x121010c3d3922,0x11e010a3e3921,0x11601033e3920,0x10e00fc3e391f,0x11401013f391f,0x10c00fb3f391e,0x10400f43f391d,0xfc00ed3f391c,0xf200e540391a,0x3e3802,0x3d3804,0x3c3807,0x3b3809,0x3b380a,0x3a380b,0x3a380c,0x39380d,0x39380e,0x38380f,0x373810,0x280023373811,0x43003d373812,0x270021363812,0x42003c363813,0x43003c353814,0x580050353815,0x44003d343815,0x590051343816,0x5b0052333817,0x5e0054323818,0x6f0065323819,0x610057313819,0x73006731381a,0x76006a30381b,0x86007830381c]
  | 62 => #[0x7a006d2f381c,0x89007b2f381d,0x8d007e2e381e,0x9100812d381f,0x9600852c3820,0xa400922c3821,0xa800952b3822,0xad00992a3823,0xb2009d293824,0xbf00a9293825,0xb700a1283825,0xb5009f283725,0xbc00a5273826,0xc900b0273827,0xbf00a7263727,0xcc00b2263728,0xc400ab253728,0xd100b6253729,0xca00af243729,0xd600ba24372a,0xcf00b323372a,0xdc00be23372b,0xd500b722372b,0xe100c222372c,0xda00bc21372c,0xe700c721372d,0xe000c020372d,0xec00cb20372e,0xe600c41f372e,0xf200cf1f372f,0xec00c91e372f,0xf800d41e3730,0xfe00d81d3731,0xf700d21c3731,0x10400dc1c3732,0xfd00d61b3732,0x10a00e11b3733,0x10400db1a3733,0x11000e51a3734,0x10a00df193734,0x11000e4183735,0x11c00ee183736,0x11600e9173736,0x12200f2173737,0x11c00ed163737,0x11a00ea163637,0x12000ef153638,0x12700f3143639,0x12d00f813363a,0x13400fc12363b,0xf400ca193333,0xee00c51a3332,0xe800c11b3331,0xe200bc1c3330,0xdc00b81d332f,0xce00ac1d332e,0xd300b11e322e,0xc600a51e322d,0xce00ac1f322d,0xc800a820322c,0xc200a421322b,0xb4009721322a,0xaf0093223229,0xb7009b233229]
  | 63 => #[0xa9008f233228,0xa3008a243227,0xac0093253227,0x9e0086253226,0x980082263225,0xa2008b273225,0x93007e273224,0x91007b273124,0x8e0079283223,0x890076293222,0x870073293122,0x760063293121,0x82006f2a3121,0x7d006c2b3120,0x6c005b2b311f,0x6700582c311e,0x7500652d311e,0x6300542d311d,0x4d00402d311c,0x5f00512e311c,0x48003c2e311b,0x4400382f311a,0x400035303119,0x3c0032313118,0x13000b313117,0x3a0030323117,0xb0005323116,0x333115,0x333015,0x343014,0x343013,0x353012,0x363011,0x363010,0x37300f,0x38300d,0x39300c,0x3a300a,0x3b3009,0x3b3008,0x3c2f07,0x3d2f05,0x3e2f03,0x1b001b402f02,0x550054412e06,0x5d005b412e07,0x780075422e09,0x7f007c422e0a,0x860083422e0b,0x8d0089422e0c,0x950090422e0d,0x9c0097422e0e,0xa3009e422e0f,0xa3009d422d0f,0xaa00a4422d10,0xb900b1432d11,0xc000b8432d12,0xc700be432d13,0xce00c4432d14,0xd500ca432d15,0xdc00d1432d16,0xdd00d1422d17,0xe500d7422d18,0xec00dd422d19]
  | 64 => #[0xeb00dc422c19,0xf300e3422d1a,0xfb00ea422d1b,0xfa00e8422c1b,0x10100ee422c1c,0x10800f4422c1d,0x10a00f5412c1e,0x11200fb412c1f,0x1190101412c20,0x1200107412c21,0x11c0102402c21,0x1230108402c22,0x12a010e402c23,0x129010c402b23,0x1320114402c24,0x12d010f3f2c24,0x13301133f2b25,0x13a01193f2b26,0x13d011a3e2b27,0x144011f3e2b28,0x14c01253e2b29,0x14701203d2b29,0x14f01263d2b2a,0x15201273c2b2b,0x15001253c2a2b,0x15501293b2b2c,0x15c012e3b2b2d,0x15b012c3b2a2d,0x15e012d3a2a2e,0x16601323a2a2f,0x161012e392a2f,0x1690134392a30,0x16d0135382a31,0x174013a382a32,0x1700137372a32,0x1760139372933,0x1740138362a33,0x17c013d362a34,0x1760137352934,0x17d013c352935,0x1790138342935,0x181013d342936,0x17d013a332936,0x185013f332937,0x181013b322937,0x185013d312938,0x17f0136302838,0x189013f302939,0x18301382f2839,0x18b013d2f283a,0x18701392e283a,0x18b013b2d283b,0x18701382c283b,0x190013d2c283c,0x18c013a2b283c,0x18801362a283c,0x18501322a273c,0x189013429273d,0x185013128273d,0x18e013628273e,0x18a013327273e,0x186012f26273e,0x182012c25273e,0x18a013125273f]
  | 65 => #[0x186012e24273f,0x17f012623263f,0x17b012322263f,0x177011f21263f,0x170011820253f,0x173011c20263f,0x16b01141f253f,0x16701101e253f,0x162010d1d253f,0x15901071d253e,0x15401031c253e,0x15100fe1c243e,0x14700f81c243d,0x14200f41b243d,0x13800ed1b243c,0x13300e81a243c,0x13000e41a233c,0x12900e11a243b,0x12600dd1a233b,0x11b00d51a233a,0x11000ce1a2339,0x10500c61a2338,0x10200c11a2238,0xf700b91a2237,0xeb00b01a2236,0xdf00a71a2235,0xd3009d1a2234,0xda00a41b2234,0xc900951b2133,0xbc008b1b2132,0xae007f1b2131,0xb700871c2131,0xa9007c1c2130,0x9a006f1c212f,0x94006b1d212e,0x8f00661d202e,0x7e00581d202d,0x8a00621e202d,0x7800531e202c,0x6300421e202b,0x72004f1f202b,0x5c003d1f202a,0x550037202029,0x2d0015201f28,0x4e0032212028,0x2c0015212027,0x231f24,0xba00b248190d,0xca00bf49180f,0xd500c94a1810,0xfe00e84d1815,0x10700f04e1816,0x10700ee4e1716,0x10b00f04e1717,0x11500f74f1718,0x11a00f94f1719,0x12300ff50171a,0x128010150171b,0x12b010151161b,0x131010651171c,0x136010851171d,0x13e010852161e,0x142010952161f,0x14b010c531620]
  | 66 => #[0x150010d531621,0x155010e531622,0x159010f541622,0x15c0108541523,0x15d0110541623,0x1620110541624,0x1610108541524,0x1690109551525,0x16e0109551526,0x1730109551527,0x1770109551528,0x17b0109561528,0x1800109561529,0x17d0106561429,0x182010656142a,0x187010656142b,0x18c010656142c,0x18f010c57142c,0x194010c57142d,0x199010c57142e,0x19d010c57142f,0x19b010c57132f,0x19f010c571330,0x1a4010c571331,0x1a9010c571332,0x1ad010c571333,0x1b2010c571334,0x1af010c571234,0x1b00106561235,0x1b50106561236,0x1ba0106561237,0x1be0106561238,0x1b70100551138,0x1bc0100551139,0x1be00fa54113a,0x1b900fa54103a,0x1c200fa54113b,0x1c000f453113b,0x1bb00f453103b,0x1bf00f453103c,0x1bd00ed52103c,0x1c100ed52103d,0x1be00e751103d,0x1b900e7510f3d,0x1bb00e0500f3e,0x1b800d94f0f3e,0x1b500d14e0f3e,0x1b400d14e0e3f,0x1b100ca4d0e3f,0x1ae00c24c0e3f,0x1ac00bc4b0e3f,0x1a500b94b0d3f,0x1a900bc4a0e3f,0x1a200b14a0d3f,0x1a000b0490d3f,0x19d00b0480d3f,0x19a00b0470d3f,0x19300a4470c3f,0x19000a4460c3f,0x18c00a4460c3e,0x18900a4450c3e,0x18600a4440c3e,0x18300a4430c3e,0x1740097420b3d]
  | 67 => #[0x1710097410b3d,0x16d0097400b3d,0x1690097400b3c,0x15d008a3f0a3c,0x16500973f0b3c,0x155008a3e0a3b,0x151008a3d0a3b,0x14c008a3d0a3a,0x14800893c0a3a,0x14300893c0a39,0x136007c3b0939,0x132007c3b0938,0x12d007b3a0938,0x128007b3a0937,0x123007a390937,0x11e007a390936,0x1190079380936,0x1140079380935,0x10b006c380835,0x106006b370835,0x101006b370834,0xfb006a370833,0xf50068360833,0xf00068360832,0xe6005c360732,0xea0067360831,0xd40058350730,0xce005735072f,0xc8005535072e,0xc1005234072e,0xba005134072d,0xb0004534062d,0xa9004334062c,0xa2004134062b,0x99003d33062b,0x92003b33062a,0x8a0038330629,0x810035330628,0x780031330627,0x610021330526,0x56001c330525,0x490017330524,0x3b0010330523,0x280008330522,0x330422,0x330421,0x330420,0x33041f,0x33041e,0x33041d,0x33041c,0x34041b,0x34031b,0x34031a,0x340319,0x340318,0x350317,0x350316,0x350216,0x350315,0x350314,0x360213,0x360212,0x360211]
  | 68 => #[0x370210,0x37020f,0x37020e,0x38010e,0x38010d,0x38010c,0x39010a,0x3a0109,0x3a0008,0x3a0108,0x3b0006,0x3c0004,0x3d0002,0x3e0000]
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
  k < 4366 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4352 : ∀ i : Fin 14, validPacked (4352+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4366) : validPacked i := by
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
  have hh := validCert_4352 ⟨i-4352,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,1792,128⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1900180018001700170016001500140013001200110010000f000e000e000d,0x2800270026002500240023002200210020001f001e001e001d001c001b001a,0x350034003300320031003000300030002f002e002d002c002b002a002a0029,0x420042004100410040003f003e003d003c003b003a00390038003800370036,0x4b004a00490049004800480048004700470046004500450044004300430043,0x5600550055005500540053005200520051005000500050004f004e004d004c,0x5c005c005b005b005b005b005a005a00590059005900580058005700560056,0x5d005d005d005d005d005d005d005d005d005c005c005c005c005c005c005c,0x610060005f005f005f005f005f005e005e005e005e005e005e005e005e005e,0x67006600660065006400640064006400630062006200620061006100610061,0x6f006f006e006d006c006c006c006b006a006a006a00690069006800680067,0x79007900790078007800770077007600750075007400730072007100710070,0x85008400840083008200810080007f007e007d007d007c007c007b007a007a,0x92009200910090008f008e008d008c008b008a008900880087008600860085,0x9e009d009d009c009b009a009a009900980097009600950095009400940093,0xaa00aa00a900a800a700a600a500a400a300a300a200a100a100a000a0009f,0xb800b700b600b500b500b400b400b300b200b100b000af00ae00ad00ac00ab,0xc500c400c300c300c200c100c000bf00be00bd00bd00bd00bc00bb00ba00b9,0xd100d000cf00ce00ce00cd00cc00cc00cb00ca00c900c800c700c600c600c5,0xde00dd00dc00dc00db00da00d900d800d800d700d600d600d500d400d300d2,0xea00e900e800e700e600e500e500e400e300e300e200e100e000df00df00de,0xf400f400f300f300f200f200f100f100f000f000ef00ee00ed00ec00eb00eb,0xff00ff00fe00fe00fd00fc00fc00fb00fb00fa00f900f800f700f600f600f5,0x10a010a01090109010801070106010501040103010201020102010101010100,0x1120112011101110110010f010f010f010e010e010d010c010c010b010b010b,0x119011901180118011801170116011601150115011501150114011301130112,0x11e011e011d011d011c011c011c011c011c011b011a011b011b011a01190119,0x12301230122012201210121012001200120012001200120011f011f011e011e,0x128012801270127012701270126012601250125012401240124012401240123,0x13101310130012f012f012e012d012d012c012c012c012b012a012a01290128,0x13d013c013c013b013a01390138013701360135013501340133013301320132,0x14b014a014901480147014601450144014301420142014101400140013f013e,0x1560155015401530153015201510150014f014f014e014e014d014c014c014b,0x1620162016101610160015f015e015d015c015c015b015a0159015801580157,0x170016f016e016d016d016c016b016a01690168016801670166016501640163,0x17d017c017b017a017a01790178017801770176017501740173017201720171,0x189018801880187018701860185018501840183018201810180017f017f017e,0x19501940193019301920191019101900190018f018e018d018c018b018b018a,0x1a101a101a001a0019f019e019e019d019d019c019b019a0199019801970196,0x1ab01aa01aa01a901a901a801a701a601a601a501a501a401a401a301a301a2,0x1b401b401b301b301b201b101b001af01af01ae01ae01ad01ad01ac01ac01ac,0x1bd01bd01bc01bc01bc01bb01bb01ba01b901b901b801b701b601b501b501b5,0x1c601c601c601c601c501c501c501c401c301c301c201c101c001bf01be01bd,0x1d001cf01ce01ce01cd01cd01cd01cc01cc01cb01ca01ca01ca01c901c801c7,0x1d701d601d601d601d501d501d501d401d401d401d301d301d201d201d101d0,0x1df01de01de01dd01dd01dd01dc01dc01db01da01da01da01d901d901d801d7,0x1e801e701e701e601e601e501e501e401e401e401e301e201e201e001e101e0,0x1f101f001ef01ef01ee01ee01ee01ed01ed01ed01ec01ec01eb01e901ea01e9,0x1f901f801f801f701f601f601f601f501f501f401f401f401f301f301f201f1,0x2020202020102010200020001ff01ff01fe01fe01fd01fd01fc01fc01fb01fa,0x20d020d020c020c020b020a020a020902090208020802070206020502040203,0x219021902180217021602150215021402130213021202110210020f020f020e,0x22502240224022302220222022102200220021f021e021d021c021b021b021a,0x2330232023202310230022f022e022d022c022b022a02290228022702270226,0x24102400240023f023e023d023c023b023a0239023802370236023502350234,0x24e024d024d024c024b024a024a024902490248024702460245024402430242,0x25b025a025a025902580257025702560255025402530252025102500250024f,0x26a02690268026702660266026502640263026202610260025f025e025d025c,0x27502740273027302720271027102700270026f026e026d026c026b026b026a,0x280027f027f027f027e027e027d027c027b027a027a02790278027702770276,0x285028502850285028402840284028302830283028302820282028102810281,0x28a028a028a028a028a02890289028902890289028602880287028602860285,0x28f028e028e028e028e028e028d028d028d028d028c028c028c028b028b028b,0x295029502940293029302930292029102910290029002900290028f028f028f,0x29e029d029c029c029b029b029a029902990299029802970296029602960295,0x2a702a602a602a502a502a402a402a402a302a202a102a102a0029f029f029e,0x2b102b102b002af02ae02ae02ae02ad02ad02ac02ab02ab02aa02aa02a902a8,0x2bb02ba02ba02b902b902b802b802b702b602b502b502b402b402b302b202b2,0x2c602c502c502c402c302c302c202c102c002c002bf02bf02be02bd02bd02bc,0x2d202d202d102d002cf02ce02ce02cd02cc02cb02cb02ca02c902c802c802c7,0x2de02dd02dd02dc02db02db02da02d902d902d802d702d602d502d402d402d3,0x2e902e802e802e702e602e602e502e402e302e302e202e202e102e002e002df,0x2f302f202f202f102f002ef02ef02ee02ee02ed02ec02ec02eb02eb02eb02ea,0x2fe02fd02fd02fc02fb02fa02fa02f902f902f802f702f702f602f502f502f4,0x30b030a030903080307030703060305030403030303030203010301030002ff,0x3160315031503140313031203120311031103100310030f030e030d030c030c,0x31f031f031e031e031d031d031c031c031b031b031a031a0319031903180317,0x328032703260326032503250325032403240323032303220321032003200320,0x33203320332033103310330032f032f032e032d032d032c032b032a032a0329,0x33a033a03390339033903380338033703370337033603350335033403340333,0x33e033e033e033e033e033e033e033d033b033c033c033b033b033c033b033b,0x33e033e033e033e033e033e033e033e033e033e033e033e033e033e033e033e,0x3410340034003400340033f033f033c033c033c033c033c033c033c033c033e,0x348034703460346034503450345034503440343034303430342034203410341,0x35003500350034f034e034d034d034c034b034b034b034a034a034a03490348,0x35a035903590358035803570357035603560355035403530353035203510351,0x369036803670366036503640363036203610360035f035e035d035c035c035b,0x3760375037403730372037203710370036f036e036d036c036b036b036a036a,0x38403830383038203810380037f037e037d037c037b037a0379037903780377,0x390038f038f038e038d038c038b038a03890389038803870387038603860385,0x39c039b039b039a039903980398039703950396039503940393039203910391,0x3a703a603a603a503a403a303a303a203a103a103a0039f039f039e039d039d,0x3b103b003b003af03af03ae03ad03ad03ac03ab03ab03aa03a903a903a803a8,0x3bb03ba03ba03b903b803b803b703b703b603b503b503b403b403b303b203b2,0x3c503c403c303c303c203c103c103c103c003bf03bf03be03be03bd03bd03bc,0x3ce03ce03cd03cd03cc03cb03cb03ca03ca03c903c903c903c803c703c703c6,0x3d603d503d503d403d403d303d303d303d203d203d103d003d003cf03cf03cf,0x3e003df03df03de03de03dd03dc03dc03db03db03da03d903d903d803d703d7,0x3e803e803e803e703e603e503e403e403e303e303e303e303e203e203e103e1,0x3ef03ee03ed03ed03ec03ec03ec03ec03eb03eb03eb03ea03ea03e903e903e9,0x3f503f403f303f203f203f203f203f103f103f103f103f003f003f003ef03ef,0x3f903fa03f903f803f803f703f703f703f603f603f603f603f403f403f403f5,0x4000401040003ff03ff03ff03ff03fe03fe03fd03fd03fd03fc03fc03fc03fb,0x40b040a04090408040704070407040604060405040504040404040404030402,0x41904180417041604150414041304130412041104100410040f040e040d040c,0x4270426042504240423042204210420041f041e041e041d041c041b041b041a,0x43504340433043204310430042f042e042d042c042c042b042a042a04290428,0x4430442044204410440043f043e043d043c043b043a04390438043704370436,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0x45f045e045d045c045b045a045a045904580457045604550454045304520452,0x46c046b046b046a046a04690468046704660465046404630462046204610460,0x47a047904780477047604750475047404730472047104700470046f046e046d,0x48604850485048404830482048104800480047f047e047e047d047c047b047b,0x48f048f048e048e048e048d048c048b048b048a048a04890489048804870486,0x498049804970496049504940494049404940493049204910491049004900490,0x4a104a0049f049e049e049d049d049d049c049b049b049b049b049a04990499,0x4a704a604a604a604a604a504a404a304a304a204a204a204a204a104a104a1,0x4ad04ac04ac04ac04ab04ab04ab04ab04aa04aa04a904a804a804a804a704a7,0x4b504b504b404b404b304b304b204b104b104b004b004b004af04af04ae04ad,0x4bd04bd04bd04bc04bc04bb04bb04ba04b804b904b804b804b704b704b604b6,0x4c704c604c504c504c404c404c404c404c304c304c204c104c104c004bf04be,0x4d104d104d004cf04ce04ce04cd04cc04cc04cb04ca04ca04c904c804c804c7,0x4dc04db04db04db04da04d904d904d804d704d604d504d504d404d304d204d2,0x4e704e604e604e504e404e304e204e104e004e004e004df04de04de04dd04dd,0x4f404f304f204f104f004f004ef04ef04ee04ed04ec04eb04ea04ea04e904e8,0x50305020501050004ff04fe04fd04fc04fb04fb04fa04f904f804f704f604f5,0x50d050d050c050b050b050a05090508050705060505050505040503]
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

def localPhase1 : Phase := ⟨512,74,1792,128⟩
def refs1 : Array ℕ := #[0xd0511000b000a05100008000700060005050f00040003050e000200010000,0x51b051a00180519051905180517001505160515051400100513000e000e0512,0x52800280527052605250524052305220521002005200520051f051e051d051c,0x5320035053105310530052f052f052f052e052d052c052b002c052a052a0529,0x539004205380538004000400537003d003d003b003b05360535053505340533,0x4c004a00490049053d00480048053c00470046053b053b0044053a053a0043,0x5600550055005400540053005200520050005000500050004f004e004d004c,0x5410541005a005a005a005a005a005a005905400540053f053f053e00560056,0x5f005f005f005f005f005f005e005e005e0541054105410541054105410541,0x544054405430543054305430543054205420542054205420542005f005f005f,0x549054905490548054805480548054705470546054505450545054505440544,0x5520552055105500550054f054f054e054e054e054d054c054c054b054b054a,0x55b055b055b055a055a05590559055805570557055605550555055405540553,0x565056405640563056205610560055f055f055e055e055d055d055d055c055c,0x56f056e056d056d056c056c056b056a056a0569056905680567056605660565,0x57b057a057a0579057805770577057605750574057405730573057205710570,0x586058605850584058305820582058105800580057f057e057e057d057d057c,0xb800b700b600b500b500b400b4058d058c058b058a058900ae00ae05880587,0xc500c400c300c300c200c100c000bf00be00bd00bd00bd00bd00bb00ba00b9,0x597059605950594059405930592059205910590058f058e00c700c600c600c5,0x5a305a205a105a105a0059f059e059d059d059c059b059b059a059905990598,0x5b005af05ae05ad05ac05ab05ab05aa05a905a905a805a705a605a505a405a3,0x5bb05bb05ba05b905b805b705b605b605b505b505b405b305b205b105b105b1,0x5c705c605c505c505c405c305c205c105c105c005bf05be05bd05bc05bc05bc,0x5d005cf05cf05cf05ce05ce05cd05cc05cc05cb05cb05cb05ca05c905c805c8,0x5da05da05d905d905d805d805d705d705d605d405d505d405d305d205d205d1,0x5e005df05df05df05df05de05dd05dd05dd05dc05dc05dc05dc05db05db05db,0x5e505e405e305e305e305e305e305e305e105e105e205e105e105e005e005e0,0x5e805e805e805e805e705e705e605e605e605e605e605e605e505e505e505e5,0x5ed05ed05ec05eb05eb05eb05ea05ea05ea05ea05e905e905e905e905e905e8,0x1310131013005f205f2012e012d05f105f005f005f0012a05ef05ef05ee05ed,0x13d013c013c013b0139013901380136013601350135013301330133013205f3,0x14b05f4014901480147014601460144014301420142014101400140013f013e,0x1560156015405fb015305fa05f9015005f8014f05f7014e05f6014c014c05f5,0x6020162060101610600015f015f015d05ff015c015b05fe015a05fd015805fc,0x170016f016e0607016d0606016b016b01690605060501670166060406030163,0x17c017c017b017a017a01790178017801770176017501740173017201720171,0x60e060d060d060c060c01860185060b0184060a060901810608017f017f017e,0x61b061a0619061906180617061606150615061406130612061106100610060f,0x625062506240624062306220622062106210620061f061f061e061d061c061b,0x62f062e062e062d062d062c062b062a062a0629062906280628062706270626,0x639063906380638063706360635063406340633063306320631063006300630,0x6420641064006400640063f063f063f063e063d063c063b063b063a063a063a,0x64b064a064a064a064906490649064806470647064606450644064306430642,0x65406530652065206520651065106510650064f064f064e064e064d064c064b,0x65b065a0659065906590658065806580657065701d801d801d8065606550655,0x6630662066206620661066106600660065f065e065e065e065d065d065c065b,0x66a066906690669066906680668066806680667066706660666066406650664,0x671067006700670066f066f066f066e066e066d066c066c066c066a066b066a,0x679067806780677067606760676067506750674067406740673067306720671,0x68306830682068206810680067f067f067e067e067d067d067c067c067b067a,0x68d068d068c068c068b068a068a068906890688068806870686068606850684,0x698069802170697069606950695069406930693069206910690068f068f068e,0x6a002240224069f0222069e069d0220069c021f021e069b021c069a069a0699,0x2330232023202310230022f022e022c022c022a022a02290228022706a10226,0x24102400240023f023e023d023c023b023a0239023802370236023502350234,0x24e024d024d024c024b024a024a024902490248024702460245024402430242,0x25b025a025a025902580257025702560255025402530252025102500250024f,0x26a02690268026702660266026502640263026202610260025f025e025d025c,0x27502740273027302720271027102700270026f026e026d026c026b026b026a,0x6a606a506a506a506a406a406a3027b06a20279027902790278027702760276,0x6ab06ab06ab06ab06aa06aa06aa06a906a906a906a906a806a806a706a706a7,0x6b106b006b006b006b006af06af06af06af06ae06ac06ad06ad06ac06ac06ab,0x6b206b206b206b202920292029202920290029002900290028f06b106b106b1,0x6b806b806b806b706b706b506b606b506b506b406b406b406b406b306b306b3,0x6c106c006c006bf06bf06be06bd06bd06bc06bc06bb06ba06ba06b906b906b9,0x6cb06ca06ca06c906c806c706c606c606c606c506c506c406c306c206c206c2,0x6d606d606d506d406d306d206d206d106d006d006cf06cf06ce06cd06cc06cb,0x6e106e006e006df06de06dd06dd06dc06dc06db06da06d906d906d806d706d7,0x6ed06ec06ec06eb06ea06ea06e906e806e706e706e606e506e406e306e206e1,0x6fa06f906f806f706f606f506f506f406f306f206f206f106f006ef06ee06ed,0x7050704070407030702070207010700070006ff06ff06fe06fd06fc06fc06fb,0x2e902e802e802e702e602e6070c070b070a070a070907090708070707070706,0x2f3070f070f02f102f0070e070e02ee02ee070d02ec02ec02eb02eb02eb02ea,0x71b071a07190718071707160716071507150714071307130712071107110710,0x7280727072607250724072407230722072107200720071f071e071d071c071c,0x732073107310730072f072e072e072d072d072c072c072b072a072a07290729,0x74207410740073f073e073d073c073b073a0739073807370736073507340733,0x74e074d074d074c074b074a074a074907480747074607460745074407430743,0x7550755075507540754075407530753075307520752075107500750074f074e,0x33a033a03390339033903380338033803370337033707560756075607560755,0x33e033e033e033e033e033e033e033d033b033c033c033b033b033c033b033b,0x33e033e033e033e033e033e033e033e033e033e033e033e033e033e033e033e,0x3410340034003400340033f033f033c033c033c033c033c033c033c033c033e,0x348034703460346034503450345034503440343034303430342034203410341,0x75703500350034f034e034d034d034c034b034b034b034a034a034a03490348,0x7600760035a075f075e075d075c075b075b075a075a07590759035307580758,0x76d076c076c076b076a07690769076807670766076507640763076207620761,0x77a077907790778077707760775077407730772077207710770076f076e076e,0x78607850785078407830782078107800780077f077f077e077d077c077b077a,0x390078c038f038e078b038c038c078a07890789038807880788078707870385,0x39c039b039b039a078e039803980397039503960395039403930392078d0391,0x7980797079707960795079407940793079207920791039f039f0790078f078f,0x7a207a107a107a007a0079f079e079e079d079c079c079b079a079a07990799,0x7ad07ac07ac07ab07aa07a907a807a807a707a607a607a507a507a407a307a3,0x7b807b707b607b607b507b407b407b307b207b107b107b007b007af07af07ae,0x7c307c207c107c107c007bf07bf07be07be07bd07bc07bc07bb07ba07ba07b9,0x7ce07cd07cc07cc07cc07cb07cb07ca07c907c807c707c707c607c507c507c4,0x7d707d607d607d507d507d407d307d307d207d207d107d107d107d007cf07ce,0x3ed03ed03ed07de07dd07dc07db07db07db07da07da07d907d807d807d707d7,0x7e407e407e307e207e207e207e107e107e107e007e007e007e007df07df07df,0x7eb07ea07e907e807e807e807e807e707e707e707e707e607e507e507e507e4,0x7ef07f007ef07ee07ee07ee07ee07ee07ed07ed07ed07ec07ea07ea07ea07eb,0x7f607f707f607f507f507f507f507f407f407f307f307f307f207f207f207f1,0x8000801080007ff07fe07fe07fe07fd07fc07fb07fb07fa07fa07fa07f907f8,0x417080b0417080a041408090808080808070807080608050804080408030802,0x4270426042504240423042204210420041f041e041e041d041c080c080c041a,0x43504340433043204310430042f042e042d042c042c042b042a042a04290428,0x4430442044204410440043f043e043d043c043b043a04390438043704370436,0x4510450044f044e044d044d044c044b044a0449044904480447044604450444,0x80d045e045d045c045b045a045a045904580457045604550454045304520452,0x8130812081208110811046904670467046608100464080f0462080e04600460,0x81f081e081d081c081c081b081b081a08190471081808170817081608150814,0x82b082a082a0829082808270826082508250824082308230822082208210820,0x83408340833083308330832083108300830082f082f082e082d082c082c082b,0x83b083b083b083a083a08390839083908390838083708360836083508350835,0x8430842084108410840083f083f083f083f083e083e083e083e083d083c083c,0x84a084908490849084808480847084608460846084608450845084408440843,0x8500850084f084f084f084e084e084d084d084d084c084c084c084b084a084a,0x859085808570857085608560855085408540853085308530852085208510850,0x86208610861086008600860085f085e085d085c085b085b085a085a08590859,0x86c086c086b086a086908690869086808670867086608650865086408630862,0x87608760876087508740874087308720871087008700870086f086e086e086d,0x881088008800880087f087e087d087c087c087b087a087a0879087808770877,0x88b088a088a0889088908880887088608850885088508840883088308820882,0x896089508950894089308930892089208910890088f088e088d088d088c088c,0x8a20501050108a108a0089f089e089d089c089c089b089a089a089908980897,0x8a9050d050d08a8050b050b08a7050908a608a5050608a408a408a30503]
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

def localPhase2 : Phase := ⟨439,73,1920,128⟩
def refs2 : Array ℕ := #[0x8b508b408b308b308b208b108b108b008af08ae08ae08ad08ac08ac08ab08aa,0x8c008bf08bf08be08be08bd08bc08bb08ba08b908b908b808b708b608b608b5,0x8ce08cd08cc08cb08ca08c908c908c808c708c608c508c508c408c308c208c1,0x8db08da08d908d808d708d608d608d608d508d408d308d208d108d008d008cf,0x8e608e608e508e508e408e308e308e208e108e008df08de08dd08dd08dd08dc,0x8ee08ed08ed08ed08ec08ec08ec08eb08eb08ea08e908e908e808e708e708e7,0x53e08f608f608f608f508f408f408f408f308f208f208f208f108f008ef08ef,0x5c005c005b005b005b005b005a005a005900590059005900590057053e053e,0x8f708f7005d08f708f7005d005d005d005d005c005c005c005c005c005c005c,0x8fc08fb08fa08fa08fa08fa08fa08f908f908f908f808f808f808f808f808f8,0x904090309030902090109010900090008ff08fe08fe08fe08fc08fc08fd08fc,0x90d090d090c090b090a090a090a090909080908090709060906090509050904,0x918091809180917091709160915091409130913091209110910090f090f090e,0x926092509240923092209210920091f091e091d091c091b091b091a09190919,0x9330933093209310930092f092e092d092c092b092a09290928092709270926,0x940093f093e093d093c093b093b093a09390938093709360936093509350934,0x94b094b094a094a094909480947094609450945094409430943094209420941,0x95809580957095609560955095509540953095209510950094f094e094d094c,0x96409630962096209610960095f095e095d095c095c095c095b095a095a0959,0x970096f096e096d096d096c096b096b096a0969096809670966096509650964,0x97d097c097b097b097a09790978097709770976097509750974097309720971,0x98709860986098509840983098309820981098109800980097f097e097e097d,0x9930993099209910990098f098e098e098d098d098c098b098a098909880988,0x99e099e099d099d099c099b099a099909990998099709970996099509950994,0x9a909a909a809a809a709a609a609a509a409a309a209a209a209a109a0099f,0x9b109b109b009b009af09ae09ad09ad09ac09ac09ab09ab09ab09aa09aa09aa,0x9b809b809b709b709b709b609b609b609b509b509b409b409b309b209b209b1,0x9bc09bc09bb09bb09ba09ba09ba09ba09ba09b909b909b909b909b909b809b8,0x9c109c109c009c009bf09bf09be09be09be09be09be09be09bd09bd09bc09bc,0x9c609c609c509c509c509c509c409c409c309c309c209c209c209c209c209c1,0x9cf09cf09cf09ce09ce09cd09cc09cc09cb09cb09ca09c909c809c709c709c6,0x9db09da09d909d809d709d609d609d509d409d309d309d209d109d109d009d0,0x9e709e609e609e509e409e309e209e109e009df09df09de09dd09dd09dd09dc,0x9f309f209f109f009f009ef09ee09ed09ec09eb09ea09ea09e909e809e809e7,0x9ff09ff09fe09fe09fd09fc09fb09fa09f909f909f809f709f609f509f509f4,0xa0d0a0c0a0b0a0a0a0a0a090a080a070a060a050a040a030a020a010a010a00,0xa1a0a190a180a170a170a160a160a160a150a140a130a120a110a100a0f0a0e,0xa260a250a250a240a240a230a220a220a210a200a200a1f0a1e0a1d0a1c0a1b,0xa330a320a310a310a300a2f0a2f0a2e0a2e0a2d0a2c0a2b0a2a0a290a280a27,0xa400a3f0a3e0a3e0a3d0a3c0a3c0a3b0a3b0a3a0a390a380a370a360a350a34,0xa4a0a490a490a480a480a470a470a460a460a450a450a440a440a430a420a41,0xa540a530a520a520a510a500a500a4f0a4f0a4e0a4e0a4d0a4d0a4b0a4c0a4b,0xa5d0a5d0a5c0a5c0a5c0a5b0a5b0a5a0a590a590a590a580a570a550a560a55,0xa640a640a640a640a630a630a630a620a610a610a600a600a5f0a5f0a5e0a5d,0xa6e0a6d0a6c0a6c0a6b0a6b0a6b0a6a0a6a0a690a680a670a670a660a660a65,0xa740a730a730a730a720a720a720a710a710a710a700a700a6f0a6f0a6f0a6e,0xa7a0a7a0a7a0a790a790a790a780a780a770a760a760a760a750a750a750a74,0xa820a810a810a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7c0a7c0a7b0a7b0a7b,0xa8b0a8a0a890a890a880a880a880a870a870a870a860a860a850a830a840a83,0xa920a920a920a910a900a900a900a8f0a8f0a8e0a8d0a8d0a8c0a8c0a8c0a8b,0xa9a0a9a0a990a990a980a980a970a970a960a960a950a950a940a940a930a93,0xaa40aa40aa30aa30aa20aa10aa10aa00aa00a9f0a9f0a9e0a9c0a9d0a9c0a9b,0xab20ab20ab10ab00aaf0aae0aad0aac0aab0aaa0aa90aa80aa70aa60aa60aa5,0xabd0abc0abc0abb0aba0aba0ab90ab80ab80ab70ab70ab60ab50ab40ab40ab3,0xacb0aca0aca0ac90ac80ac70ac60ac50ac40ac30ac20ac10ac00abf0abf0abe,0xad90ad80ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acd0acc,0xae60ae50ae50ae40ae30ae20ae10ae00ae00adf0ade0add0adc0adb0adb0ada,0xaf20af10af10af00aef0aee0aee0aed0aec0aeb0aeb0aea0ae90ae80ae80ae7,0xb000aff035f0afe0afd0afd0afc0afb0afa0af90af80af70af60af50af40af3,0xb0c0b0b0b0a0b0a0b090b080b080b070b070b060b050b040b030b020b010b00,0xb160b150b150b150b140b140b130b130b120b110b110b100b0f0b0e0b0e0b0d,0xb1b0b1b0b1b0b1b0b1a0b1a0b1a0b190b190b190b190b180b180b170b170b17,0xb200b200b210b200b200b1e0b1e0b1f0b1f0b1e0b1c0b1d0b1c0b1c0b1c0b1b,0xb260b250b250b250b250b250b240b240b240b240b230b230b230b220b220b22,0xb2b0b2b0b2a0b290b290b290b280b280b280b270b270b270b270b260b260b26,0xb340b330b320b320b310b310b300b2f0b2f0b2f0b2e0b2d0b2c0b2c0b2c0b2b,0xb3c0b3c0b3c0b3b0b3b0b3a0b3a0b3a0b390b380b370b370b360b350b350b34,0xb460b460b450b440b430b430b430b420b420b410b400b400b3f0b3f0b3e0b3d,0xb500b4f0b4f0b4e0b4e0b4d0b4d0b4c0b4b0b4a0b4a0b490b490b480b470b47,0xb5b0b5a0b5a0b590b580b580b570b560b550b550b540b540b530b520b520b51,0x2d202d20b6102d002cf0b600b6002cd02cc02cc02cc0b5f0b5e0b5d0b5d0b5c,0x2de02dd02dd02dc02db02db02da02d902d902d802d702d602d502d402d402d3,0x2e902e802e802e702e602e602e502e402e302e302e202e202e102e002e002df,0xb690b680b680b670b660b650b6502ee02ee0b640b6302ec02eb0b6202eb02ea,0xb740b730b730b720b710b700b700b6f0b6f0b6e0b6d0b6d0b6c0b6b0b6b0b6a,0xb810b800b7f0b7e0b7d0b7d0b7c0b7b0b7a0b790b790b780b770b770b760b75,0xb8d0b8c0b8b0b8a0b890b880b880b870b870b860b860b850b840b830b820b82,0xb960b960b950b950b940b940b930b930b920b920b910b910b900b900b8f0b8e,0xb9f0b9e0b9d0b9d0b9c0b9c0b9c0b9b0b9b0b9a0b9a0b990b980b970b970b97,0xbab0bab0bab0baa0baa0ba90ba80ba70ba60ba50ba40ba30ba20ba10ba10ba0,0xbb30bb30bb20bb20bb20bb10bb10bb00bb00bb00baf0bae0bae0bad0bad0bac,0xbb60bb60bb60bb50bb50bb60bb50bb50bb40bb40bb40bb40bb40bb40bb40bb4,0xbb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb6,0xbbb0bba0bba0bba0bba0bb90bb90bb70bb70bb80bb70bb70bb70bb70bb70bb6,0xbc10bc00bc00bc00bbf0bbf0bbf0bbf0bbe0bbd0bbd0bbd0bbc0bbc0bbb0bbb,0xbc90bc90bc90bc80bc70bc60bc60bc50bc40bc40bc40bc30bc30bc30bc20bc1,0xbd40bd30bd30bd20bd20bd10bd00bcf0bcf0bce0bcd0bcc0bcc0bcb0bca0bca,0xbe30be20be10be00bdf0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd60bd5,0xbf10bf00bef0bee0bed0bed0bec0beb0bea0be90be80be70be60be60be50be4,0xbfe0bfd0bfd0bfc0bfb0bfb0bfa0bf90bf80bf70bf60bf50bf40bf40bf30bf2,0xc0a0c090c090c080c070c060c050c040c030c030c020c010c010c000c000bff,0xc160c150c150c140c130c120c110c100c0f0c0f0c0f0c0e0c0d0c0c0c0b0c0b,0xc220c210c200c1f0c1e0c1d0c1d0c1c0c1b0c1b0c1a0c190c190c180c170c17,0xc2d0c2c0c2b0c2a0c2a0c290c280c280c270c260c260c250c240c240c230c23,0xc390c380c370c360c350c350c340c340c330c320c320c310c310c300c2f0c2e,0xc430c420c410c410c400c3f0c3f0c3f0c3e0c3d0c3d0c3c0c3c0c3b0c3b0c3a,0xc4d0c4c0c4b0c4b0c4a0c490c490c480c480c470c470c470c460c450c450c44,0xc570c560c550c540c540c530c530c530c520c520c510c500c500c4f0c4f0c4e,0xc630c620c610c600c600c5f0c5e0c5e0c5d0c5d0c5c0c5b0c5b0c5a0c590c58,0xc6a0c6a0c690c690c680c680c670c670c660c660c660c660c650c650c640c64,0xc720c710c710c700c6e0c6f0c6e0c6e0c6d0c6d0c6d0c6c0c6c0c6b0c6b0c6b,0xc780c780c770c760c760c760c750c740c740c740c740c730c730c730c720c72,0xc7e0c7e0c7e0c7d0c7d0c7c0c7c0c7b0c790c7a0c790c790c780c780c780c78,0xc840c840c840c830c830c830c830c820c820c810c800c800c7f0c7f0c7f0c7f,0xc8c0c8c0c8b0c8a0c890c890c890c880c880c870c870c860c860c860c850c85,0xc980c980c970c960c950c940c930c930c920c910c900c900c8f0c8e0c8d0c8d,0xca50ca40ca40ca30ca20ca10ca00c9f0c9e0c9d0c9d0c9c0c9b0c9a0c9a0c99,0xcb30cb20cb20cb10cb00caf0cae0cad0cac0cab0caa0ca90ca80ca80ca70ca6,0xcc20cc10cc00cbf0cbe0cbd0cbd0cbc0cbb0cba0cb90cb80cb70cb60cb50cb4,0xcd00ccf0cce0ccd0ccc0ccc0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc3,0xcde0cdd0cdc0cdb0cda0cd90cd90cd80cd70cd60cd50cd40cd30cd20cd10cd1,0xcec0ceb0cea0ce90ce90ce80ce70ce60ce50ce40ce30ce20ce10ce10ce00cdf,0xcf80cf70cf70cf60cf50cf40cf40cf30cf20cf10cf00cef0cef0cee0cee0ced,0xd050d040d030d020d010d000d000cff0cff0cfe0cfd0cfc0cfb0cfa0cf90cf9,0xd0e0d0e0d0d0d0d0d0d0d0c0d0b0d0a0d0a0d090d090d080d080d070d060d05,0xd170d170d160d150d140d130d130d130d130d120d110d100d100d0f0d0f0d0f,0xd200d1f0d1f0d1e0d1e0d1d0d1c0d1c0d1b0d1a0d1a0d1a0d1a0d190d180d18,0xd260d250d250d250d250d240d240d230d230d220d210d210d210d200d200d20,0xd2d0d2c0d2c0d2b0d290d2a0d290d290d280d280d280d270d270d270d260d26,0xd340d340d340d340d330d330d320d310d310d300d2f0d2f0d2e0d2e0d2e0d2d,0xd3b0d3b0d3b0d3a0d3a0d390d380d380d370d370d370d370d360d360d350d35,0xd440d430d420d420d410d410d410d410d400d400d3f0d3e0d3e0d3d0d3d0d3c,0xd500d500d4f0d4e0d4d0d4c0d4b0d4a0d4a0d490d480d480d470d460d450d44,0xd5b0d5a0d5a0d5a0d590d580d580d570d560d550d540d540d530d520d510d51,0xd660d650d650d640d630d620d610d600d5f0d5f0d5f0d5e0d5d0d5d0d5c0d5c,0xd730d720d710d700d6f0d6f0d6e0d6e0d6d0d6c0d6b0d6a0d690d690d680d67,0xd810d800d7f0d7e0d7d0d7c0d7b0d7a0d790d790d780d770d760d750d750d74,0x8aa08aa0d8b0d8b0d8a0d890d890d880d870d860d860d850d840d830d820d81]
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

def localPhase3 : Phase := ⟨512,74,1920,128⟩
def refs3 : Array ℕ := #[0x8b50d8f08b308b30d8e08b108b108b008af0d8d08ae08ad0d8c08ac08ab08aa,0xd980d9708bf0d960d960d950d9408bc0d930d920d9208b80d9108b608b60d90,0xda208ce0da108cc0da00d9f0d9f0d9e0d9d08c70d9c0d9c0d9b0d9a08c30d99,0xdab08db0daa0daa0da90da80da80da80da70da608d40da508d20da40da40da3,0xdb008e60daf0daf08e408e408e408e208e208e008e00dae0dad0dad0dad0dac,0x8ef08ed08ed08ed0db308ec08ec0db208eb08ea08ea08ea08e80db10db108e7,0x53e08f608f608f508f508f408f408f408f208f208f208f208f108f008ef08ef,0x5410541005a005a005a005a005a005a00590540054005400540053e053e053e,0xdb40db4005f0db40db4005f005e005e005e0541054105410541054105410541,0xdb90db80db70db70db70db70db70db60db60db60db50db50db50db40db40db4,0xdbf0dbf0dbf0dbe0dbe0dbe0dbd0dbc0dbc0dbb0dba0dba0dba0dba0db80db9,0xdc80dc80dc70dc60dc60dc50dc50dc40dc40dc40dc30dc20dc20dc10dc10dc0,0xdd20dd20dd20dd10dd10dd00dcf0dce0dcd0dcd0dcc0dcb0dcb0dca0dca0dc9,0xddf0dde0ddd0ddc0ddb0dda0dd90dd80dd80dd70dd60dd50dd50dd40dd30dd3,0xde90de80de70de70de60de60de50de40de40de30de30de20de10de00de00ddf,0xdf70df60df50df40df30df20df20df10df00def0dee0ded0ded0dec0deb0dea,0xe030e030e020e010e000dff0dfe0dfd0dfc0dfc0dfb0dfa0dfa0df90df90df8,0x9580958095709560956095509550e0b0e0a0e090e080e07094f0e060e050e04,0x96409630962096209610960095f095e095d095c095c095c095c095a095a0959,0xe150e140e130e120e120e110e100e100e0f0e0e0e0d0e0c0966096509650964,0xe210e200e1f0e1f0e1e0e1d0e1c0e1b0e1b0e1a0e190e190e180e170e170e16,0xe2d0e2c0e2c0e2b0e2a0e290e290e280e270e270e260e250e240e230e220e21,0xe390e390e380e370e360e350e340e340e330e330e320e310e300e2f0e2e0e2e,0xe440e430e420e420e410e400e3f0e3e0e3e0e3d0e3d0e3c0e3b0e3a0e3a0e3a,0xe4d0e4c0e4b0e4b0e4a0e4a0e4a0e490e490e480e480e480e470e460e450e45,0xe550e550e550e550e540e540e530e530e520e510e510e510e500e4f0e4f0e4e,0xe5b0e5a0e5a0e5a0e5a0e590e590e590e590e580e570e570e570e560e560e56,0xe5f0e5e0e5d0e5d0e5d0e5d0e5d0e5d0e5c0e5c0e5c0e5c0e5c09bb0e5b0e5b,0xe620e620e620e620e610e610e600e600e600e600e600e600e5f0e5f0e5f0e5f,0xe670e670e660e650e650e650e640e640e640e640e630e630e630e630e630e62,0x9cf09cf09cf09cd09cd09cd09cc0e6c0e6b0e6b0e6a09c80e690e680e680e67,0x9db09da09d909d809d609d609d609d409d409d309d309d109d109d109d00e6d,0x9e70e6f09e609e509e409e30e6e09e109e009df09df09de09dd09dd09dd09dc,0x9f309f309f10e7609f00e750e7409ed0e7309eb0e7209ea0e7109e809e80e70,0xe7d09ff0e7c09fe0e7b09fc09fc09fa0e7a09f909f80e7909f70e7809f50e77,0xa0d0a0c0a0b0e820a0a0e810a080a080a060e800e7f0a030a020e7e0e7e0a00,0xa190a190a180a170a170a160a160a160a150a140a130a120a110a100a0f0a0e,0xe880e870e870e860e860a230a220e850a210e840e840a1f0e830a1d0a1c0a1b,0xe950e940e930e930e920e910e900e8f0e8f0e8e0e8d0e8d0e8c0e8b0e8a0e89,0xea00e9f0e9e0e9e0e9d0e9c0e9c0e9b0e9b0e9a0e990e990e980e970e960e95,0xeaa0ea90ea90ea80ea80ea70ea70ea60ea60ea50ea50ea40ea40ea30ea20ea1,0xeb50eb40eb30eb30eb20eb10eb10eb00eb00eaf0eaf0eae0ead0eab0eac0eab,0xebe0ebd0ebc0ebc0ebc0ebb0ebb0ebb0eba0eb90eb90eb80eb80eb60eb70eb6,0xec70ec60ec60ec60ec50ec50ec50ec40ec30ec30ec20ec20ec10ec00ebf0ebe,0xed00ecf0ece0ece0ece0ecd0ecd0ecd0ecc0ecb0eca0ec90ec90ec80ec80ec7,0xed40ed40ed30ed30ed30a770a770a770a760a760ed20ed20ed20ed10ed10ed1,0xeda0eda0eda0eda0ed90ed90ed80ed80ed70ed60ed60ed60ed50ed50ed50ed4,0xee00edf0edf0edf0edf0ede0ede0ede0ede0edd0edd0edc0edc0edb0edb0edb,0xee70ee60ee60ee60ee50ee50ee50ee40ee40ee30ee20ee20ee20ee00ee10ee0,0xeee0eee0eee0eed0eec0eec0eec0eeb0eeb0eea0ee90ee90ee80ee80ee80ee7,0xef70ef70ef60ef60ef50ef40ef30ef30ef20ef20ef10ef10ef00ef00eef0eef,0xf000f000eff0eff0efe0efd0efd0efc0efc0efb0efb0efa0ef90ef90ef90ef8,0xf0c0f0c0ab00f0b0f0a0f090f080f070f060f050f040f040f030f020f020f01,0xf140abc0abc0f130aba0f120f110ab80f100ab70ab70f0f0ab50f0e0f0e0f0d,0xacb0aca0aca0ac90ac80ac70ac60ac40ac40f160ac20ac10ac00abf0f150abe,0xad90ad80ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acd0acc,0xae60ae50ae50ae40ae30ae20ae10ae00ae00adf0ade0add0adc0adb0adb0ada,0xaf20af10af10af00aef0aee0aee0aed0aec0aeb0aeb0aea0ae90ae80ae80ae7,0xb000aff035f0afe0afd0afd0afc0afb0afa0af90af80af70af60af50af40af3,0xb0c0b0b0b0a0b0a0b090b080b080b070b070b060b050b040b030b020b010b00,0xf1a0f190f190f190f180f180b120b120f170b100b100b100b0f0b0e0b0d0b0d,0xf1f0f1f0f1f0f1f0f1e0f1e0f1e0f1d0f1d0f1d0f1d0f1c0f1c0f1b0f1b0f1b,0xf260f240f250f240f240f230f230f220f220f210f200f200f200f200f200f1f,0xb290b290b290b290b280b280b280b280b270b270b270b270b260f260f260f26,0xf2b0f2b0f2b0f2a0f2a0f290f290f290f290f280f280f280f280f270f270f27,0xf340f330f330f320f320f310f300f300f2f0f2f0f2e0f2d0f2d0f2c0f2c0f2c,0xf3e0f3d0f3d0f3c0f3b0f3a0f390f390f390f380f380f370f360f350f350f35,0xf480f480f470f460f450f440f440f430f420f420f410f410f400f3f0f3f0f3e,0xf530f520f520f510f500f4f0f4f0f4e0f4e0f4d0f4c0f4b0f4b0f4a0f490f49,0xf5f0f5e0f5e0f5d0f5c0f5c0f5b0f5a0f590f590f580f570f560f550f540f53,0x6fa06f906f906f706f60f650f6506f406f30f640f640f630f620f610f600f5f,0x7050704070407030702070207010700070006ff06ff06fe06fd06fc06fc06fb,0x2e902e802e802e702e602e6070c070b070a070a070907090708070707070706,0xb690f680f680b670b660f670f6702ee02ee0f660b6302ec02eb0b6202eb02ea,0xf740f730f720f710f700f6f0f6f0f6e0f6e0f6d0f6c0f6c0f6b0f6a0f6a0f69,0xf810f800f7f0f7e0f7d0f7d0f7c0f7b0f7a0f790f790f780f770f760f750f75,0xf8c0f8b0f8a0f890f880f870f870f860f860f850f850f840f830f830f820f82,0xf9c0f9b0f9a0f990f980f970f960f950f940f930f920f910f900f8f0f8e0f8d,0xfa80fa70fa70fa60fa50fa40fa40fa30fa20fa10fa00fa00f9f0f9e0f9d0f9d,0xfb00fb00fb00faf0faf0faf0fae034903490fad0fac0fab0faa0faa0fa90fa8,0xbb30bb30bb20bb20bb20bb10bb10bb10bb00bb00bb00fb10fb10fb10fb10fb0,0xbb60bb60bb60bb50bb50bb60bb50bb50bb40bb40bb40bb40bb40bb40bb40bb4,0xbb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb60bb6,0xbbb0bba0bba0bba0bba0bb90bb90bb70bb70bb80bb70bb70bb70bb70bb70bb6,0xbc10bc00bc00bc00bbf0bbf0bbf0bbf0bbe0bbd0bbd0bbd0bbc0bbc0bbb0bbb,0xfb20bc90bc90bc80bc70bc60bc60bc50bc40bc40bc40bc30bc30bc30bc20bc1,0xfbb0fbb0bd40fba0fb90fb80fb70fb60fb60fb50fb50fb40fb40bcc0fb30fb3,0xfc80fc70fc60fc50fc40fc30fc30fc20fc10fc00fc00fbf0fbe0fbd0fbd0fbc,0xfd60fd50fd50fd40fd30fd20fd10fd00fcf0fce0fce0fcd0fcc0fcb0fca0fc9,0xfe20fe10fe10fe00fdf0fdf0fde0fdd0fdd0fdc0fdb0fda0fd90fd80fd70fd6,0xc0a0fe90c090c080fe80c060fe70fe60fe50fe50c020fe40fe40fe30fe30bff,0xc160c150c150c140feb0c120c110c100c0f0c0f0c0f0c0e0c0d0c0c0fea0c0b,0xff60ff50ff40ff30ff20ff10ff10ff00fef0fef0fee0c190c190fed0fec0fec,0x100110000fff0ffe0ffe0ffd0ffc0ffc0ffb0ffa0ffa0ff90ff80ff80ff70ff7,0x100e100d100c100b100a10091008100810071006100610051005100410031002,0x101910181017101710161015101510141013101210121011101110101010100f,0x1024102310221022102110201020101f101f101e101d101d101c101b101b101a,0x102f102e102d102d102d102c102c102b102a1029102810281027102610261025,0x103910381037103610361035103410341033103310321032103210311030102f,0xc700c701040103f103e103e103d103d103d103c103c103b103a103a10391039,0x1046104610461045104510441043104310431042104210421042104110411041,0x104d104d104c104b104b104b104a104910491049104910481047104710471046,0x10531053105310521052105210521051104f1050104f104e104d104d104d104d,0x1059105910591058105810581058105710571056105510551054105410541054,0x1063106310621061106010601060105f105e105d105d105c105c105c105b105a,0xc970c970c97106d106c106b106a106a10691069106810671066106610651064,0xca50ca40ca40ca30ca20ca10ca00c9f0c9e0c9d0c9d0c9c0c9b106e106e0c99,0xcb30cb20cb20cb10cb00caf0cae0cad0cac0cab0caa0ca90ca80ca80ca70ca6,0xcc20cc10cc00cbf0cbe0cbd0cbd0cbc0cbb0cba0cb90cb80cb70cb60cb50cb4,0xcd00ccf0cce0ccd0ccc0ccc0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc3,0x106f0cdd0cdc0cdb0cda0cd90cd90cd80cd70cd60cd50cd40cd30cd20cd10cd1,0x107510741073107210720ce80ce60ce60ce50ce30ce310710ce110700cdf0cdf,0x1080107f107f107e107e107d107d107c107b107a107910781078107710771076,0x108e108d108c108b108a10891089108810881087108610851084108310821081,0x1097109710961096109610951094109310931092109210911090108f108f108e,0x109e109e109e109d109d109c109c109c109c109b109a10991099109810981098,0x10a710a610a610a510a410a310a210a210a210a110a110a110a110a0109f109f,0x10ae10ad10ad10ad10ac10ac10ac10ab10ab10ab10aa10a910a910a810a810a7,0x10b610b610b510b410b410b310b210b110b110b110b010b010b010af10ae10ae,0x10be10bd10bd10bd10bc10bc10bb10ba10ba10b910b810b810b710b710b710b6,0x10c610c510c510c410c410c310c210c210c110c010c010c010bf10bf10be10be,0x10cf10cf10ce10cd10cc10cc10cc10cb10ca10ca10c910c810c810c710c710c6,0x10da10da10da10d910d710d810d710d610d510d410d410d410d310d210d110d0,0x10e510e410e410e410e310e210e110e010e010df10de10de10dd10dc10db10db,0x10ef10ee10ee10ed10ed10ec10eb10ea10e910e910e910e810e710e710e610e6,0x10fb10fa10f910f810f710f710f610f610f510f410f310f210f110f110f010f0,0x11060d7f0d7f110511041103110211011100110010ff10fe10fe10fd10fd10fc,0x8aa110d0d8b0d8b110c0d890d89110b0d87110a110a0d851109110811070d81]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((1920:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((1792:ℝ)*(Real.pi/2048)) ((1920:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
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
  · have hR0_g : γ ∈ Icc ((1920:ℝ)*(Real.pi/2048)) ((2048:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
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
