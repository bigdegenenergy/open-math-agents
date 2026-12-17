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
  | 0 => #[0x3f3a00,0x403a00,0xf000f403a01,0x1c001c403a02,0x270027403a03,0x320032403a04,0x3d003c403a05,0x470046403a06,0x5f005e413a07,0x670066413a08,0x70006e413a09,0x780075413a0a,0x8a0087423a0b,0x91008e423a0c,0x990095423a0d,0xa1009d423a0e,0xa900a4433a0e,0xb000ab433a0f,0xb800b2433a10,0xbf00b9433a11,0xcd00c6443a12,0xd400cd443a13,0xd400cc443913,0xe100d9453a14,0xe900e0453a15,0xef00e5453916,0xf500eb463916,0xfc00f1463917,0x10300f7463918,0x10800fc473918,0x10f0102473919,0x115010847391a,0x121011248391b,0x128011848391c,0x133012249391d,0x13e012c4a391e,0x14501324a391f,0x150013b4b3920,0x15701414b3921,0x15b01444c3921,0x161014a4c3922,0x16c01534d3923,0x17201584d3924,0x176015b4e3924,0x17d01604e3925,0x18701694f3926,0x1900170503827,0x1910171503927,0x1980176503928,0x1a1017c513829,0x1a4017f523829,0x1aa018452382a,0x1b4018c53382b,0x1bb019053382c,0x1be019354382c,0x1c4019754382d,0x1c7019a55382d,0x1ce019e55382e,0x1d101a156382e,0x1d801a556382f,0x1da01a857382f,0x1e101ac573830,0x1e401af583830,0x1ea01b3583831]
  | 1 => #[0x1f401b9593832,0x1f601bb5a3832,0x1fd01bf5a3833,0x20601c55b3834,0x20501c35b3734,0x20901c75c3834,0x20f01cb5c3835,0x21101ca5d3735,0x21701ce5d3736,0x21a01d05e3736,0x22001d35e3737,0x22301d55f3737,0x22901d85f3738,0x22c01da603738,0x23501df613739,0x23e01e362373a,0x24001e563373a,0x24601e863373b,0x24901e964373b,0x25101ed65373c,0x25001ea65363c,0x25201eb66363c,0x25901ed66363d,0x25b01ef67363d,0x26301f268363e,0x26601f369363e,0x26801f56a363e,0x26e01f66a363f,0x27001f86b363f,0x26f01f36b353f,0x27101f56c353f,0x26a01f36c353e,0x26901ef6c343e,0x26301ed6c343d,0x26001ec6b343d,0x25a01ea6b343c,0x25401e96b343b,0x25201e76a343b,0x24c01e56a343a,0x24a01e26a333a,0x24201de693339,0x23c01dc693338,0x23901db683338,0x23301d8683337,0x23101d7673337,0x22b01d4673336,0x22201d0663335,0x21901cc653334,0x21801c9653234,0x21301c9653333,0x21101c7643333,0x20901c2643232,0x20101bd633231,0x1f801b8623230,0x1ef01b361322f,0x1e901af61322e,0x1e701ad60322e,0x1e101aa60322d,0x1de01a75f322d,0x1d801a45f322c,0x1cf019e5e322b,0x1ce019c5e312b,0x1c501965d312a,0x1bc01905c3129]
  | 2 => #[0x1b6018c5c3128,0x1b301895b3128,0x1ad01855b3127,0x1aa01835a3127,0x1a4017f5a3126,0x1a1017c593126,0x19b0178593125,0x1920171583124,0x18c016d583123,0x188016a573123,0x1820164573022,0x17f0162563122,0x179015e563121,0x16f0155553020,0x165014d54301f,0x15c014553301e,0x156014153301d,0x14c013952301c,0x142013051301b,0x13c012c51301a,0x138012750301a,0x12e011f4f3019,0x128011a4f3018,0x11e01114e3017,0x118010c4e3016,0x11301064d2f16,0x10d01024d2f15,0x10800fd4c2f15,0x10200f84c2f14,0xfc00f34c2f13,0xf700ee4b2f13,0xf100e94b2f12,0xe600de4a2f11,0xda00d4492f10,0xd500cf492f0f,0xce00c8482f0f,0xc800c3482f0e,0xbc00b7472f0d,0xaf00ab462f0c,0xa900a5462e0b,0x9b0098452e0a,0x950092452e09,0x860084442e08,0x80007e442e07,0x6f006e432e06,0x6a0069432e05,0x5d005c422e05,0x570056422e04,0x3f003f412e03,0x3a0039412e02,0xf000f402e01,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d01,0x3e2d02,0x3d2d03,0x3d2d04,0x3d2d05,0x3c2d05,0x3c2d06,0x3c2d07,0x3b2d07,0x3b2d08]
  | 3 => #[0x3b2c08,0x3a2c09,0x3a2c0a,0x3a2c0b,0x392c0c,0x392c0d,0x392c0e,0x150010392c0f,0x382c0f,0x382c10,0x31002b382c11,0x2d0026372c12,0x45003d372c13,0x43003b372b13,0x55004d372b14,0x65005b372b15,0x730068372b16,0x800074372b17,0x730068362b17,0x800074362b18,0x8d007f362b19,0x98008a362b1a,0xa30094362b1b,0xae009d362b1c,0xb800a6362b1d,0xb700a5362a1d,0xc100ad362a1e,0xca00b6362a1f,0xd400be362a20,0xdd00c6362a21,0xe600cd362a22,0xef00d5362a23,0xf800dc362a24,0xf700da362924,0x10100e3362a25,0x10a00ea362a26,0x10800e8362926,0x11100ef362927,0x11900f5362928,0x1270101372929,0x12f010737292a,0x137010d37292b,0x13f011337292c,0x144011738292c,0x14a011a38282d,0x152012038282e,0x156012439282e,0x15e012939282f,0x165012e392830,0x16a01323a2830,0x17101373a2831,0x179013b3a2832,0x17701383a2732,0x18401443b2833,0x18201403b2733,0x18e01483c2734,0x195014c3c2735,0x199014f3d2735,0x1a001533d2736,0x1a401563e2736,0x1ab015a3e2737,0x1b501603f2738,0x1b3015d3f2638,0x1be0163402639]
  | 4 => #[0x1c10165412639,0x1c8016841263a,0x1cb016a42263a,0x1d2016d42263b,0x1d4016f43263b,0x1d2016b43253b,0x1d5016c44253b,0x1dc016f44253c,0x1df017145253c,0x1e5017345253d,0x1e8017546253d,0x1eb017747253d,0x1eb017348243d,0x1f4017a48253e,0x1f4017749243e,0x1f701784a243e,0x1fa017a4b243e,0x200017b4b243f,0x203017d4c243f,0x205017e4d243f,0x20301784d233f,0x20501794e233f,0x208017a4f233f,0x20a017b50233f,0x20d017c51233f,0x20a017651223f,0x20d017752223f,0x20f017853223f,0x209017753223e,0x20c017854223e,0x20e017955223e,0x20c017255213e,0x206017155213d,0x208017256213d,0x205017257213c,0x1ff016b58203b,0x1fa016b58203a,0x1fc016c59203a,0x1f7016b592039,0x1f1016a592038,0x1ee0163591f38,0x1f101645a1f38,0x1ec01635a1f37,0x1e601635a1f36,0x1e001625a1f35,0x1db01625a1f34,0x1d9015b5a1e34,0x1d3015a5a1e33,0x1ce01595a1e32,0x1c801595a1e31,0x1c301585a1e30,0x1be01575a1e2f,0x1bc01515a1d2f,0x1b601505a1d2e,0x1ae014e591d2d,0x1a9014d591d2c,0x1a3014c591d2b,0x19e014b591d2a,0x1960148581d29,0x1940142581c29,0x18f0141581c28,0x18a0140581c27,0x181013d571c26,0x17c013b571c25]
  | 5 => #[0x1730137561c24,0x16e0136561c23,0x16d0131561b23,0x164012d551b22,0x15f012b551b21,0x15a0129551b20,0x1560127541b20,0x1510124541b1f,0x148011f531b1e,0x143011d531b1d,0x13a0117521b1c,0x1340112521a1b,0x12b010c511a1a,0x1260109511a19,0x11d0102501a18,0x11300fb4f1a17,0x10e00f84f1a16,0x10400f14e1a15,0x10000ee4e1a14,0xfa00e74d1914,0xf500e44d1913,0xf000e14d1912,0xeb00dc4c1912,0xe600d84c1911,0xe000d34b1911,0xdc00d04b1910,0xd100c64a190f,0xcc00c34a190e,0xc100b949190d,0xb500ae48190c,0xb500ae48180c,0xb000aa48180b,0xa4009f47180a,0x970093461809,0x930090461808,0x8a0087451808,0x850083451807,0x770075441806,0x670065431805,0x620061431804,0x620061431704,0x50004f421703,0x380038411702,0x380038411701,0x401700,0x3f1700,0x3f1600,0x3e1701,0x3d1701,0x3d1602,0x3c1603,0x3b1604,0x3b1605,0x3a1605,0x3a1606,0x391607,0x391608,0x381508,0x381509,0x37150a,0x36150b,0x36150c,0x35150c,0x35150d]
  | 6 => #[0x34150d,0x34150e,0x33150f,0x331510,0x321410,0x321411,0x311412,0x301413,0x301414,0x2f1414,0x2f1415,0x2e1415,0x2e1416,0x2d1417,0x2c1318,0x2c1319,0x2b1319,0x2b131a,0x2a131b,0x2a131c,0x29131c,0x29121d,0x28131e,0x27121f,0x271220,0x261221,0x261222,0x251222,0x251223,0x241224,0x241124,0x241125,0x231126,0x231127,0x221127,0x221128,0x221129,0x211129,0x21112a,0x21102a,0x21102b,0x20102c,0x20102d,0x1f102d,0xe00011f102e,0x1f0f2e,0x3e00161f102f,0x2f000d1e0f30,0x4d001d1e0f31,0x62002b1e0f32,0x7400371e0f33,0x67002c1e0e33,0x6b002e1d0e34,0x7b00381d0e35,0x8a00411d0e36,0x97004a1d0e37,0x9900471d0d38,0xa6004e1d0d39,0xb100551d0d3a,0xaf00501e0c3a,0xb9005a1e0d3a,0xc400601e0d3b,0xb900561e0c3b,0xc4005b1e0c3c]
  | 7 => #[0xcb005f1f0c3c,0xd500641f0c3d,0xca00591f0b3d,0xd1005d200b3d,0xda0061200b3e,0xe10065210b3e,0xdc005e220a3e,0xe40061220a3f,0xea0064230a3f,0xf00067240a3f,0xe5005c24093f,0xeb005e25093f,0xf1006126093f,0xf7006427093f,0xfc006628093f,0xf0005a28083f,0xf6005d29083f,0xf5005d2a083e,0xee00532b073e,0xfb005f2b083e,0xf300552c073e,0xf300562d073d,0xf800572e073d,0xf800582f073c,0xea004b2f063c,0xf0004d30063c,0xf5004e31063c,0xf0004e31063b,0xf5004f32063b,0xf5005033063a,0xec004334053a,0xe70043340539,0xec0044350539,0xe80044350538,0xed0045360538,0xee0045370537,0xdd0037370437,0xd90037370436,0xdf0038380436,0xe00038390435,0xdc0038390434,0xe100393a0434,0xdd00393a0433,0xe200393b0433,0xd0002b3b0333,0xcc002b3b0332,0xd2002b3c0332,0xce002b3c0331,0xd4002b3d0331,0xd0002b3d0330,0xcd002b3d032f,0xbc001d3e022f,0xd3002c3e032f,0xcf002c3e032e,0xbe001d3f022e,0xbc001d3f022d,0xb9001d3f022c,0xbf001d40022c,0xbc001d40022b,0xb9001d40022a,0xbe003841022a,0x9a0038410129,0x990038410128,0x9c004f420127]
  | 8 => #[0x9a004f420126,0x99004f420125,0x4f004f420025,0x9e0061430125,0x9c0061430124,0x610061430023,0x610061430022,0x610061430021,0x700070440021,0x700070440020,0x70007044001f,0x70007044001e,0x70007044001d,0x70007044001c,0x70007044001b,0x70007044001a,0x700070440019,0x700070440018,0x700070440017,0x700070440016,0x700070440015,0x700070440014,0x700070440013,0x700070440012,0x700070440011,0x700070440010,0x70007044000f,0x70007044000e,0x61006143000e,0x61006143000d,0x61006143000c,0x61006143000b,0x61006143000a,0x610061430009,0x4f004f420008,0x4f004f420007,0x4f004f420006,0x4f004f420005,0x380038410004,0x380038410003,0x400002,0x400001,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3d0003,0x3d0004,0x3c0005,0x3c0006,0x3c0007,0x3b0007,0x3b0008,0x3a0009,0x3a000a,0x39000a,0x39000b,0x39000c,0x38000d,0x37000e,0x37000f,0x36000f,0x360010,0x360011]
  | 9 => #[0x350011,0x350012,0x340012,0x340113,0x330114,0x330015,0x320115,0x320116,0x310117,0x300118,0x300119,0x2f011a,0x2f021a,0x2e021b,0x2e021c,0x2d021c,0x2c021d,0x2c021e,0x2b021f,0x2a0320,0x290221,0x290321,0x280322,0x280323,0x270323,0x270324,0x260324,0x260325,0x250325,0x250426,0x240426,0x240427,0x230428,0x230429,0x220429,0x21042a,0x21042b,0x20042b,0x20042c,0x1f052c,0x1f052d,0x1e052d,0x1e052e,0x1d052f,0x1c052f,0x1c0630,0x1b0630,0x1b0631,0x1a0631,0x1a0632,0x190633,0x180634,0x170634,0x170735,0x160736,0x160737,0x150737,0x150838,0x140838,0x140739,0x140839,0x130839,0x13083a,0x13083b]
  | 10 => #[0x12083b,0x12093b,0x12093c,0x11093c,0x11093d,0x110a3d,0x10093d,0x100a3d,0x100a3e,0x30000100b3e,0x3e000c100b3f,0x5b0019100c3f,0x700026100d3f,0x5b001b100d3e,0x6f0027100e3e,0x7c002f110e3e,0x690025110e3d,0x77002d120e3d,0x630022120e3c,0x72002b130e3c,0x810036130f3c,0x7c0034140f3b,0x87003c150f3b,0x770031150f3a,0x83003a160f3a,0x7f003a161039,0x8a0042171039,0x7f0038170f39,0x860040181038,0x760035181037,0x82003e191037,0x7e003c1a1036,0x8800451a1136,0x93004e1b1136,0x8400441b1135,0x8f004c1c1135,0x8000421c1134,0x8b004a1d1134,0x7c00401d1133,0x8800491e1133,0x78003e1e1132,0x74003c1f1131,0x7e00451f1231,0x89004e201231,0x7a0043201230,0x86004d211230,0x76004221122f,0x83004c22122f,0x80004a23122e,0x78004723132d,0x84005124132d,0x6d003e24122c,0x81004f25132c,0x72004425132b,0x7e004f26132b,0x6f004326132a,0x7c004e27132a,0x6c0042271329,0x79004d281329,0x6a0041281328,0x700048281428,0x6e0047291427,0x5d003a291426,0x6c00462a1426]
  | 11 => #[0x5b00392a1425,0x6a00462b1425,0x5900382b1424,0x6900462c1424,0x5800382c1423,0x6700462d1423,0x5700382d1422,0x5600392e1421,0x5b003e2e1521,0x48002f2e1520,0x5b003f2f1520,0x48002f2f151f,0x5a004030151f,0x48003030151e,0x48003231151d,0x31001e31151c,0x49003332151c,0x33002032151b,0x36002433151a,0x3c002933161a,0x3e002c341619,0x230015341618,0x341617,0x29001b351617,0x2f0021361616,0x361615,0x1e0013371714,0x371713,0x381612,0x381712,0x381711,0x11000a391711,0x391710,0x39170f,0x3a170f,0x3a170e,0x3a170d,0x3a180d,0x3b180c,0x3b180b,0x3b180a,0x3c180a,0x3c1809,0x3c1808,0x3d1808,0x3d1807,0x3d1806,0x3e1805,0x3e1904,0x3e1903,0x3e1902,0x3f1902,0x3f1901,0x3f1900,0x401900,0xd000d401901,0x180018401a02,0x220022401a03,0x2c002b401a04,0x350034401a05,0x3e003c401a06,0x570054411a07,0x5e005b411a08,0x650061411a09]
  | 12 => #[0x6b0067411a0a,0x6c0068411b0a,0x73006e411b0b,0x7a0074411b0c,0x81007b411b0d,0x880081411b0e,0x8f0087411b0f,0x96008d411b10,0x95008a401b11,0x9c0090401b12,0x9d0092401c12,0xa40098401c13,0xab009e401c14,0xb300a4401c15,0xba00aa401c16,0xc100af401c17,0xb900a83f1c17,0xc000ae3f1c18,0xc800b33f1c19,0xd000bb3f1d1a,0xd700c03f1d1b,0xd800bf3e1d1c,0xdf00c53e1d1d,0xe600cb3e1d1e,0xe000c43d1d1e,0xe700ca3d1d1f,0xef00cf3d1d20,0xf000cf3c1d21,0xf200d23c1e21,0xf900d73c1e22,0xfb00d73b1e23,0x10200dc3b1e24,0x10a00e23b1e25,0x10400dc3a1e25,0x10b00e23a1e26,0x11300e73a1e27,0x10d00e2391e27,0x11700ea391f28,0x11900eb381f29,0x12100f0381f2a,0x11c00eb371f2a,0x12300f0371f2b,0x11e00ec361f2b,0x12600f1361f2c,0x12900f2351f2d,0x13300fa35202e,0x12e00f634202e,0x13600fb34202f,0x13100f733202f,0x13900fc332030,0x1410101332031,0x13c00fd322031,0x13f00fe312032,0x14200ff302033,0x1450103302133,0x14801042f2134,0x14401002e2134,0x14c01052e2135,0x15001062d2136,0x15301082c2137,0x14f01042b2137,0x15201082b2237,0x15a010d2b2238,0x15501092a2238]
  | 13 => #[0x15e010f2a2239,0x159010b292239,0x15d010c28223a,0x159010927223a,0x162010e27223b,0x160010f26233b,0x164011025233c,0x160010d24233c,0x15c010923233c,0x164010e23233d,0x160010b22233d,0x163010f22243d,0x15f010b21243d,0x168011121243e,0x163010d20243e,0x15f010a1f243e,0x164010c1e243f,0x162010d1d253f,0x15f01081d243f,0x15e01091c253f,0x15901051b253f,0x15501011a253f,0x15801051a263f,0x153010119263f,0x14f00fd18263f,0x14400f718263e,0x13f00f217263e,0x14300f717273e,0x13800ef17273d,0x12e00e817273c,0x12800e316273c,0x12c00e716283c,0x12100df16283b,0x11d00db16273b,0x11600d716283a,0x11000d3172839,0x10a00ce162839,0x10400ca172838,0xfc00c5172937,0xf000bb172936,0xf600c1182936,0xea00b7182935,0xdd00ad182934,0xd700a9192933,0xda00ad192a33,0xcd00a1192a32,0xca009e192932,0xc7009d1a2a31,0xb900911a2a30,0xc100991b2a30,0xb3008d1b2a2f,0xad00881c2a2e,0x9d007a1c2a2d,0xa700841d2a2d,0x9700761d2a2c,0x9a00791d2b2c,0xa400831e2b2c,0x9400741e2b2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26]
  | 14 => #[0x5f0048232b25,0x450030232b24,0x5c0046242c24,0x40002d242c23,0x370025252c22,0x252c21,0x2c001b262c21,0x1e0010272c20,0x272c1f,0x282c1e,0x292c1d,0x292c1c,0x2a2c1c,0x2a2c1b,0x2b2c1a,0x2b2d1a,0x2b2d19,0x2c2d19,0x2c2d18,0x2d2d17,0x2e2d16,0x2e2d15,0x2f2d15,0x2f2d14,0x302d14,0x302d13,0x312d12,0x322d11,0x322d10,0x332e10,0x332e0f,0x342e0e,0x342e0d,0x352e0d,0x352e0c,0x362e0c,0x362e0b,0x372e0a,0x382e09,0x382e08,0x392e08,0x392e07,0x3a2e06,0x3a2e05,0x3b2f05,0x3b2f04,0x3c2f03,0x3d2f03,0x3d2f02,0x3d2f01,0x3e2f01,0x3f2f00,0x402f00,0xf000f402f01,0x380038412f01,0x3a0039412f02,0x510051422f03,0x570056422f04,0x650064433004,0x6a0069433005,0x7b007a443006,0x80007f443007,0x90008e453008,0x9e009b463009]
  | 15 => #[0xa300a046300a,0xb100ad47300b,0xb600b247300c,0xbd00b948300c,0xc300be48300d,0xc900c448300e,0xd500cf49300f,0xe100db4a3110,0xe700e04a3111,0xe600df4a3011,0xed00e54a3112,0xf200ea4b3112,0xf800ef4b3113,0x10300f94c3114,0x10900fe4c3115,0x11401084d3116,0x11a010d4d3117,0x12001124d3118,0x12401164e3118,0x12a011b4e3119,0x13001204e311a,0x13b01294f311b,0x141012f4f321c,0x14701344f321d,0x14b013850321d,0x152013c50321e,0x158014150321f,0x15e0146503220,0x1620149513220,0x168014e513221,0x16e0153513222,0x1740157513223,0x17e015f523224,0x1840164523225,0x18c016a523326,0x191016d523227,0x192016e523327,0x1980173523328,0x19f0177523329,0x1a8017e53332a,0x1af018353332b,0x1b5018753332c,0x1bc018b53332d,0x1c2018f53332e,0x1c9019353332f,0x1c6019152332f,0x1ce0197523430,0x1d30199523331,0x1d4019b523431,0x1db019f523432,0x1e201a3523433,0x1e901a7523434,0x1e601a5513434,0x1ed01a9513435,0x1f301ad513436,0x1f701ae503437,0x20001b5503538,0x1fc01b04f3438,0x1fd01b24f3538,0x20401b64f3539,0x20201b44e3539,0x20901b84e353a,0x20601b64d353a,0x20d01b94d353b]
  | 16 => #[0x20a01b74c353b,0x21101bb4c353c,0x20f01b94b353c,0x21601bd4b353d,0x21301bb4a353d,0x21501be4a363d,0x21a01c049363e,0x21701be48363e,0x21501bc47363e,0x21c01bf47363f,0x21901bd46363f,0x21701bb45363f,0x21401b944363f,0x21201b743363f,0x20f01b542363f,0x20e01b641373f,0x20b01b440373f,0x20801b23f373f,0x20501af3e373f,0x1fb01a83d373e,0x1f701a63c373e,0x1f401a33b373e,0x1e9019c3a373d,0x1e6019939373d,0x1e8019c39383d,0x1dc019438383c,0x1db019138373c,0x1d9019137383c,0x1d1018c37383b,0x1ce018936383b,0x1c2018035383a,0x1ba017b353839,0x1b60178343839,0x1ae0172343838,0x1aa016f333838,0x1a20169333837,0x195015f323836,0x1890155313835,0x18a0157313935,0x1820151313934,0x180014f313834,0x1750146303933,0x16c0140303932,0x1630139303931,0x156012d2f3930,0x14c01262f392f,0x143011f2f392e,0x13a01172f392d,0x131010f2f392c,0x12701082f392b,0x12201032e392b,0x11800fa2e392a,0x11e01002f392a,0x11400f72f3929,0x10e00f22e3929,0x10400e92e3928,0x10a00ef2f3928,0x10000e62f3927,0xef00d72e3926,0xf600dd2f3926,0xf700df2f3a26,0xed00d62f3a25,0xe100cb2f3924,0xe200cd2f3a24]
  | 17 => #[0xd700c32f3a23,0xcc00b92f3a22,0xc000ae2f3a21,0xb400a32f3a20,0xbc00ab303a20,0xb000a0303a1f,0xa40095303a1e,0x970089303a1d,0x930086313a1c,0x850079313a1b,0x76006a313a1a,0x720068323a19,0x610057323a18,0x4d0044323a17,0x5e0055333a17,0x4a0042333a16,0x2f0028333a15,0x2c0026343a14,0x16000f343a13,0x11000b343a12,0xb0007353a11,0x40003353a10,0x363a0f,0x363a0e,0x373a0d,0x373b0d,0x373b0c,0x383a0b,0x383b0b,0x383b0a,0x393b09,0x393b08,0x3a3b08,0x3a3b07,0x3b3b07,0x3b3b06,0x3b3b05,0x3c3b05,0x3c3b04,0x3d3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x3a003a413b02,0x400040413b03,0x520052423b03,0x580057423b04,0x6b006a433b05,0x7c007b443b06,0x8c008a453b07,0x910090453b08,0xa0009e463b09,0xa600a3463b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xc600c2483b0d,0xd300ce493b0e,0xdf00da4a3b0f,0xea00e54b3b10,0xf000ea4b3b11]
  | 18 => #[0xf600ef4c3b11,0xfc00f44c3b12,0x10700ff4d3b13,0x11101094e3b14,0x118010f4e3c15,0x11c01134f3c15,0x12201184f3b16,0x127011c503b16,0x12d0122503c17,0x137012b513c18,0x13d0130513b19,0x13d0130513c19,0x1470139523c1a,0x14b013d533c1a,0x1510142533c1b,0x15b014b543c1c,0x1610150543c1d,0x16b0158553c1e,0x1750161563c1f,0x17f0169573c20,0x1880171583c21,0x18e0176583c22,0x198017e593c23,0x1a101855a3c24,0x1a7018a5a3c25,0x1b101925b3c26,0x1ba01995c3c27,0x1c301a05d3c28,0x1c901a55d3c29,0x1cc01a75e3c29,0x1d301ac5e3c2a,0x1d501ae5f3c2a,0x1dc01b25f3c2b,0x1e501b9603c2c,0x1eb01bd603c2d,0x1ee01c0613c2d,0x1f401c4613c2e,0x1fd01ca623c2f,0x20301ce623c30,0x20601d0633c30,0x20c01d4633c31,0x21501da643c32,0x21c01dd643c33,0x21e01e0653c33,0x22501e3653c34,0x22b01e7653c35,0x22e01e9663c35,0x23401ec663c36,0x23a01ef663c37,0x23d01f1673c37,0x24301f4673c38,0x24a01f7673c39,0x24c01f9683c39,0x25301fc683c3a,0x25901ff683c3b,0x2600202683c3c,0x2660204683c3d,0x26d0207683c3e,0x26b0205673c3e,0x2710208673c3f,0x26f0207663c3f,0x26d0205653c3f,0x26b0204643c3f,0x2680202633c3f]
  | 19 => #[0x26201ff633c3e,0x25f01fe623c3e,0x25d01fc613c3e,0x25b01fb603c3e,0x25401f8603c3d,0x25201f65f3c3d,0x25001f45e3c3d,0x24901f15e3c3c,0x24601ef5d3c3c,0x23d01ea5c3c3b,0x23b01e85b3c3b,0x23401e55b3c3a,0x23101e35a3c3a,0x22801dd593c39,0x21f01d7583c38,0x21c01d5573c38,0x21501d1573c37,0x21301cf563c37,0x20c01cb563c36,0x20901c9553c36,0x1ff01c2543c35,0x1f601bc533c34,0x1ec01b5523c33,0x1e201ae513c32,0x1d801a7503c31,0x1d101a2503c30,0x1ce019f4f3c30,0x1c7019a4f3c2f,0x1c401984e3c2f,0x1bd01934e3c2e,0x1ba01904d3c2e,0x1b3018b4d3c2d,0x1b001884c3c2d,0x1a901834c3c2c,0x19f017a4b3c2b,0x19801754b3c2a,0x18d016c4a3c29,0x1890168493b29,0x1830164493c28,0x17b015e493c27,0x1770159483b27,0x1700154483b26,0x1710155483c26,0x166014c473c25,0x15e0145473b24,0x15a0141463b24,0x153013b463b23,0x14b0135463b22,0x140012b453b21,0x1390125453b20,0x1340121443b20,0x12d011b443b1f,0x1260114443b1e,0x11a010a433b1d,0x1120103433b1c,0x10b00fd433b1b,0x10500f8423b1b,0xfe00f1423b1a,0xf600ea423b19,0xef00e3423b18,0xe900de413b18,0xe100d7413b17,0xd900d0413b16,0xd100c9413b15]
  | 20 => #[0xc900c1413b14,0xba00b3403b13,0xb200ac403b12,0xaa00a4403b11,0xa1009c403b10,0x990094403b0f,0x8500813f3b0e,0x7c00783f3b0d,0x72006f3f3b0c,0x6800663f3b0b,0x5e005c3f3b0a,0x5300513f3b09,0x4800463f3b08,0x3c003a3f3b07,0x2d002d3f3b06,0x2d002c3f3a06,0x1b001b3f3b05,0x3f3b04,0x3f3a03,0x3f3a02,0x3f3a01,0x570056413a06,0x820080423a0a,0xa1009e433a0d,0xbf00b9443a10,0xc600c0443a11,0xd300cc453a12,0xda00d3453a13,0xda00d2453913,0xe700df463a14,0xee00e5463a15,0x10100f6473917,0x10d0101483918,0x1130107483919,0x11f011149391a,0x126011749391b,0x12c011c49391c,0x13801264a391d,0x14201304b391e,0x14901364b391f,0x154013f4c3920,0x15e01484d3921,0x165014d4d3922,0x16901514e3922,0x16f01564e3923,0x17a015f4f3924,0x1840167503925,0x18a016c503926,0x18e016f513926,0x1930173513827,0x1940174513927,0x19e017c523928,0x1a70182533829,0x1b1018a54382a,0x1b7018e54382b,0x1c1019655382c,0x1ca019d56382d,0x1d401a457382e,0x1dd01aa58382f,0x1e701b1593830,0x1f001b75a3831,0x1f901be5b3832,0x20001c15b3833,0x20201c45c3833]
  | 21 => #[0x20a01c75d3734,0x20b01c95d3834,0x21501cf5e3835,0x21301cc5e3735,0x21c01d25f3736,0x21f01d4603736,0x22501d7603737,0x22e01dc613738,0x23101de623738,0x23701e0623739,0x23901e2633739,0x24201e764373a,0x24b01eb65373b,0x25401ef66373c,0x25401ed67363c,0x25d01f068363d,0x25f01f169363d,0x27301f66d353f,0x26d01f46d353e,0x26b01f06d343e,0x22001cf653335,0x20701c0633232,0x1fe01bb623231,0x1f501b6613230,0x1ed01b060322f,0x1d501a25e322c,0x1cc019b5d322b,0x1cb01995d312b,0x1c201935c312a,0x1b9018d5b3129,0x1b001865a3128,0x1980175583125,0x18e016e573124,0x1850166563123,0x17e0161563022,0x176015b553121,0x16b0152543020,0x162014a53301f,0x158014252301e,0x152013d52301d,0x148013551301c,0x13401234f301a,0x12401154e3018,0x11301074d3016,0xfd00f34b2f14,0xec00e44a2f12,0xe000d9492f11,0xc200bd472f0e,0x8c0089442e09,0x750074432e07,0x3e2d03,0x3b2c09,0x3b2c0a,0x3a2c0c,0x3a2c0d,0x35002f392c10,0x47003f382c12,0x580050382c13,0x56004e382b13,0x65005c382b14,0x730069382b15,0x7f0074382b16,0x8c007f372b18,0x970089372b19]
  | 22 => #[0xa20093372b1a,0xac009c372b1b,0xb600a5372b1c,0xc000ae372b1d,0xbf00ac372a1d,0xc800b5372a1e,0xd200bd372a1f,0xdb00c5372a20,0xe400cc372a21,0xed00d4372a22,0xf600db372a23,0xfe00e2372a24,0xfd00e0372924,0x10700e9372a25,0x11500f5382a26,0x11300f3382926,0x11c00f9382927,0x12400ff382928,0x12c0105382929,0x139011039292a,0x141011639292b,0x148011b39292c,0x14d01203a292c,0x15301223a282d,0x15b01283a282e,0x15f012c3b282e,0x16601313b282f,0x16e01353b2830,0x17201393c2830,0x179013e3c2831,0x18101423c2832,0x18301433d2732,0x18c014a3d2833,0x18a01473d2733,0x195014e3e2734,0x19c01523e2735,0x1a001553f2735,0x1a701593f2736,0x1ab015c402736,0x1b20160402737,0x1b50162412737,0x1bc0166412738,0x1bd0164422638,0x1c40167422639,0x1c70169432639,0x1d1016e44263a,0x1d7017144263b,0x1da017345263b,0x1db017046253b,0x1e1017346253c,0x1e4017447253c,0x1ee017848253d,0x1f0017a49253d,0x1f3017c4a253d,0x1f101764a243d,0x1f9017d4a253e,0x1fc017f4b253e,0x1fc017b4c243e,0x1ff017c4d243e,0x208017f4e243f,0x20a01804f243f,0x20d018150243f,0x20f017d52233f,0x212017e53233f]
  | 23 => #[0x214017f54233f,0x212017954223f,0x214017a55223f,0x211017a56223e,0x213017a57223e,0x211017357213e,0x20d017458213d,0x210017459213d,0x20a017459213c,0x204016d5a203b,0x1ff016c5a203a,0x201016d5b203a,0x1fc016c5b2039,0x1f6016c5b2038,0x1f401655b1f38,0x1ee01645b1f37,0x1f101655c1f37,0x1eb01645c1f36,0x1e601645c1f35,0x1e001635c1f34,0x1de015c5c1e34,0x1d9015c5c1e33,0x1d3015b5c1e32,0x1d1015a5b1e32,0x1cb015a5b1e31,0x1c601595b1e30,0x1c101585b1e2f,0x1bf01525b1d2f,0x1b901515b1d2e,0x1b401505b1d2d,0x1b1014f5a1d2d,0x1ac014e5a1d2c,0x1a6014d5a1d2b,0x1a1014c5a1d2a,0x199014a591d29,0x1970144591c29,0x1920143591c28,0x184013f581c26,0x17f013d581c25,0x177013a571c24,0x1680130561b22,0x163012e561b21,0x14c0122541b1e,0x13e011a531b1c,0x12f010f521a1a,0x1210106511a18,0x11800ff501a17,0xff00ec4e1914,0xbc00b549190c,0x81007f451806,0x2d1318,0x29131e,0x28121f,0x271221,0x251224,0x251124,0x251125,0x241126,0x231128,0x22112a,0x22102a,0x21102c,0x33001121102d,0x38001320102e]
  | 24 => #[0x210007200f2e,0x53002420102f,0x5b0028200f30,0x5e00291f0f31,0x7000351f0f32,0x8000401f0f33,0x7500361f0e33,0x84003f1f0e34,0x9200481f0e35,0x9e00501f0e36,0xaa00571f0e37,0xac00541f0d38,0xb7005a1f0d39,0xc1005f1f0d3a,0xb700551f0c3a,0xd20069200d3b,0xc9005f200c3b,0xd20064200c3c,0xd90068210c3c,0xe2006c210c3d,0xd80061210b3d,0xdf0065220b3d,0xe70069220b3e,0xed006c230b3e,0xf3006f240b3e,0xe90064240a3e,0xf6006a250a3f,0xfc006c260a3f,0x102006f270a3f,0x102006829093f,0x107006a2a093f,0xfb005f2a083f,0x10100612b083f,0x10600622c083f,0x10000612c083e,0x10500632d083e,0xf900572d073e,0x10a00652e083e,0xfe00582e073e,0x103005a2f073e,0xfe00592f073d,0x103005a30073d,0x108005c31073d,0x102005b31073c,0xfa004f32063c,0xff005133063c,0xfa005033063b,0xff005134063b,0x104005235063b,0x100005235063a,0x105005336063a,0xf6004536053a,0xf70046370539,0xf70046380538,0xf80046390537,0xe80039390437,0xe900393a0436,0xee00393b0436,0xea00393b0435,0xec003a3c0434,0xed003a3d0433,0xdb002c3d0333,0xd7002c3d0332,0xdd002c3e0332]
  | 25 => #[0xd9002c3e0331,0xde002c3f0331,0xdb002c3f0330,0xd8002c3f032f,0xc6001d40022f,0xdd002c40032f,0xda002c40032e,0xc4001d40022e,0xc6003841022d,0xc3003841022c,0xc6004f42022b,0xc3004f42022a,0xa30061430129,0xa10061430128,0xa00061430127,0xa30070440126,0xa20070440125,0x700070440025,0xa10070440124,0x700070440023,0x700070440022,0x7d007d450022,0x7d007d450021,0x7d007d450020,0x7d007d45001f,0x7d007d45001e,0x7d007d45001d,0x7d007d45001c,0x7d007d45001b,0x7d007d45001a,0x7d007d450019,0x7d007d450018,0x7d007d450017,0x7d007d450016,0x7d007d450015,0x7d007d450014,0x7d007d450013,0x7d007d450012,0x7d007d450011,0x7d007d450010,0x70007044000d,0x70007044000c,0x610061430008,0x3c0004,0x3a0008,0x38000c,0x37000d,0x330113,0x320015,0x310116,0x300117,0x2f0118,0x2f0119,0x2e011a,0x2e021a,0x2d021b,0x2c021c,0x2b021e,0x2a021f,0x290320,0x280221,0x280321,0x260323,0x240325]
  | 26 => #[0x230427,0x220428,0x210429,0x20042a,0x1f042b,0x1f042c,0x1d052e,0x1b052f,0x190632,0x180633,0x6b0023110d3e,0x880037120e3e,0x830035130e3d,0x7e0033140e3c,0x8c003d140f3c,0x920043160f3b,0x8e0041170f3a,0x950049181039,0x8a0040180f39,0x910048191038,0x8d00461a1037,0x98004e1b1037,0x8900451b1036,0x9d00551c1136,0x9900541d1135,0x9600521e1134,0x9200511f1133,0x8f0050201132,0x810046201131,0x940057211231,0x910056221230,0x8e005523122f,0x8b005424122e,0x8f005a25132d,0x86005226122c,0x8c005926132c,0x8a005827132b,0x87005828132a,0x850057291329,0x77004c291328,0x89005d2a1428,0x7b00522a1427,0x7900522b1426,0x7700522c1425,0x7600522d1424,0x7500522e1423,0x6600462e1422,0x6600472f1421,0x6a004c2f1521,0x6a004d301520,0x6a004e31151f,0x5a004131151e,0x5b004232151d,0x5b004433151c,0x4b003633151b,0x4d003834151a,0x51003d34161a,0x410030351618,0x440034361617,0x350027371615,0x28001d381713,0x23001b3a1710,0x3b170d,0x3b180d]
  | 27 => #[0x3c180b,0x3e1806,0x460044401a07,0x4e004c401a08,0x570053401a09,0x5f005a401a0a,0x5f005b401b0a,0x670062401b0b,0x6f0069401b0c,0x770070401b0d,0x7e0077401b0e,0x86007d401b0f,0x8d0084401b10,0x9b008f3f1c13,0xa300953f1c14,0xaa009b3f1c15,0xb200a23f1c16,0xb100a03e1c17,0xb800a63e1c18,0xc000ac3e1c19,0xc900b43e1d1a,0xc900b33d1d1b,0xd100b93d1d1c,0xd800bf3d1d1d,0xd900be3c1d1e,0xe100c43c1d1f,0xe200c33b1d20,0xe900c93b1d21,0xeb00cc3b1e21,0xf300d13b1e22,0xed00cc3a1e22,0xf400d13a1e23,0xf600d1391e24,0xfe00d7391e25,0x10000d7381e26,0x10800dd381e27,0x10200d8371e27,0x10c00e0371f28,0x10e00e1361f29,0x11600e6361f2a,0x11100e1351f2a,0x11900e7351f2b,0x11b00e8341f2c,0x11e00e8331f2d,0x12900f133202e,0x12400ed32202e,0x12c00f232202f,0x12700ee31202f,0x12f00f3312030,0x13200f4302031,0x13500f62f2032,0x13900f72e2033,0x13b00fb2e2133,0x13f00fc2d2134,0x13a00f82c2134,0x14300fd2c2135,0x13e00f92b2135,0x14600ff2b2136,0x14100fa2a2136,0x14a01002a2137,0x14500fc292137,0x1480100292237,0x1510106292238,0x14c0102282238]
  | 28 => #[0x1550107282239,0x1500103272239,0x14c00ff262239,0x154010526223a,0x150010125223a,0x154010324223b,0x157010724233b,0x153010323233b,0x157010522233c,0x152010121233c,0x15b010721233d,0x157010320233d,0x15a010820243d,0x15601041f243d,0x15a01061e243e,0x15601021d243e,0x15b01041c243f,0x15601001b243f,0x15000fd19253f,0x14b00f918253f,0x14a00f917263f,0x14500f516263f,0x13a00ee16263e,0x13e00f216273e,0x12e00e615273d,0x12300de15273c,0x12600e215283c,0x11b00da15283b,0x11800d615273b,0x11000d115283a,0x10400c8152839,0xfe00c5162838,0xf500bf162937,0xe900b5162936,0xe300b1172935,0xd000a2182933,0xd300a6182a33,0xbf0096192a31,0x3b2e05,0x3c2f04,0x570056423004,0x70006f433006,0x950093453009,0xcf00c948300f,0xdb00d5493110,0xe100da493111,0xfe00f44b3114,0x10f01034c3116,0x11501084c3117,0x12601174d3119,0x13601254e311b,0x13d012b4e321c,0x14e01394f321e,0x154013d4f321f,0x15a01424f3220,0x164014b503221,0x16a014f503222,0x1710154503223,0x1770159503224,0x1810161513225,0x1880167513326,0x18e016a513227,0x18f016b513327,0x1950170513328]
  | 29 => #[0x19b0174513329,0x1a2017951332a,0x1a8017d51332b,0x1af018151332c,0x1b6018651332d,0x1bc018a51332e,0x1c3018e51332f,0x1cb0195513430,0x1c80192503430,0x1cd0194503331,0x1cf0196503431,0x1d5019a503432,0x1dc019e503433,0x1e001a04f3434,0x1e701a44f3435,0x1ee01a84f3436,0x1f201aa4e3437,0x1fb01b04e3538,0x1f801ae4d3538,0x1f601ab4d3438,0x1ff01b24d3539,0x1fc01b04c3539,0x20301b44c353a,0x20101b24b353a,0x20801b54b353b,0x20501b34a353b,0x20c01b74a353c,0x20a01b549353c,0x20e01b748353d,0x20c01b547353d,0x20d01b847363d,0x21201ba46363e,0x20f01b745363e,0x20d01b544363e,0x20c01b341363f,0x20a01b140363f,0x20701af3f363f,0x20201ad3d373f,0x1ff01aa3c373f,0x1fc01a83b373f,0x1f101a13a373e,0x1ee019e39373e,0x1eb019b38373e,0x1e3019638373d,0x1df019437373d,0x1dc019136373d,0x1de019336383d,0x1d2018b35383c,0x1d1018935373c,0x1c7018334383b,0x1c3018033383b,0x1bb017a33383a,0x1b7017732383a,0x1af0171323839,0x1ab016e313839,0x1a30168313838,0x196015e303837,0x18d0158303836,0x18901542f3836,0x181014e2f3835,0x18201502f3935,0x17901492f3934,0x17401432e3834,0x16c013f2e3933]
  | 30 => #[0x16301382e3932,0x15a01302e3931,0x156012c2d3931,0x14c01252d3930,0x143011d2d392f,0x13a01152d392e,0x130010e2d392d,0x12601062d392c,0x11c00fd2d392b,0x11300f52d392a,0x10800ec2d3929,0xfe00e32d3928,0xf400da2d3927,0xe900d12d3926,0xea00d32d3a26,0xdf00c92d3a25,0xd300bd2d3924,0xdb00c62e3a24,0xd000bc2e3a23,0xc400b12e3a22,0xb800a62e3a21,0xac009b2e3a20,0xa800982f3a1f,0x9a008c2f3a1e,0x8c007e2f3a1d,0x88007b303a1c,0x79006d303a1b,0x68005d303a1a,0x64005a313a19,0x500047313a18,0x36002e313a17,0x32002a323a16,0x200017323a15,0x1b0013333a14,0x16000f333a13,0xb0007343a11,0x353a0f,0x363a0d,0x373a0b,0xad00ab473b0a,0xcd00c9493b0d,0xd900d44a3b0e,0xe400df4b3b0f,0x10c01044e3b13,0x1410134523c19,0x1550146543c1b,0x1650154553c1d,0x1920179593c22,0x1aa018d5b3c25,0x1fa01c8613c2f,0x21301d8633c32,0x22201e1643c34,0x24101f2663c38,0x25001fa673c3a,0x25701fd673c3b,0x25d0200673c3c,0x2640203673c3d,0x2680204663c3e,0x2660201623c3f,0x26401ff613c3f,0x25901f95f3c3e,0x25601f75e3c3e,0x24d01f35d3c3d,0x24401ee5c3c3c]
  | 31 => #[0x24201ec5b3c3c,0x23801e65a3c3b,0x23601e5593c3b,0x22f01e1593c3a,0x22d01df583c3a,0x22a01dd573c3a,0x22301d9573c39,0x21a01d3563c38,0x21701d1553c38,0x20d01cb543c37,0x20601c7543c36,0x20401c4533c36,0x1fa01be523c35,0x1f001b7513c34,0x1e601b0503c33,0x1dd01a94f3c32,0x1d301a14e3c31,0x1cb019c4e3c30,0x1c9019a4d3c30,0x1c101954d3c2f,0x1be01924c3c2f,0x1b7018d4c3c2e,0x1ad01854b3c2d,0x1a3017d4a3c2c,0x1980174493c2b,0x191016f493c2a,0x1860166483c29,0x1850165483b29,0x17c015d473c28,0x1740157473c27,0x1730156473b27,0x16c0150473b26,0x169014e463c26,0x1620148463c25,0x156013d453b24,0x14f0137453b23,0x143012d443b22,0x13c0127443b21,0x1380123433b21,0x130011d433b20,0x1290116433b1f,0x11c010b423b1e,0x1150105423b1d,0x10d00fe423b1c,0x10000f3413b1b,0xf900ec413b1a,0xf100e5413b19,0xe300d8403b18,0xdb00d1403b17,0xd300ca403b16,0xcb00c2403b15,0xc300bb403b14,0xb200ab3f3b13,0xa900a33f3b12,0xa1009b3f3b11,0x9800923f3b10,0x8f008a3f3b0f,0x175015a4e3824,0x17c015f4e3825,0x18601674f3826,0x1970174503828,0x1e301ac583730,0x1f301b7593732,0x1f501b95a3732]
  | 32 => #[0x1fc01bd5a3733,0x20801c55c3734,0x20e01c85c3735,0x23301dc613639,0x23c01e062363a,0x23e01e263363a,0x24501e463363b,0x24701e664363b,0x26201ee68353e,0x26401ef69353e,0x26601f16a353e,0x26c01f26a353f,0x26d01ef6b343f,0x26f01f06c343f,0x26701ea6c333e,0x26101e96c333d,0x25f01e86b333d,0x25901e66b333c,0x25301e56b333b,0x25001e36a333b,0x24001da693239,0x23a01d9693238,0x23801d7683238,0x23201d5683237,0x22f01d3673237,0x22901d1673236,0x22101cd663235,0x21701c6653134,0x21101c3653133,0x20e01c1643133,0x20801bf643132,0x20001ba633131,0x1f701b5623130,0x1ee01b061312f,0x1e801ad61312e,0x1e501ab60312e,0x1df01a760312d,0x1db01a35f302d,0x1d701a25f312c,0x1cd019a5e302b,0x1c401945d302a,0x1bb018e5c3029,0x1b5018a5c3028,0x1b201875b3028,0x1ac01845b3027,0x1a901815a3027,0x1a3017d5a3026,0x1a0017a593026,0x19a0176593025,0x190016e582f24,0x191016f583024,0x18b016b583023,0x1870167572f23,0x1810163572f22,0x17d015f562f22,0x177015b562f21,0x16e0154552f20,0x165014c542f1f,0x15b0144532f1e,0x1550140532f1d,0x14b0137522f1c,0x142012f512f1b,0x141012e512e1b,0x13c012b512f1a]
  | 33 => #[0x1380127502f1a,0x12d011d4f2e19,0x12701184f2e18,0x11d010f4e2e17,0x117010a4e2e16,0x11201064d2e16,0x10c01014d2e15,0x10700fc4c2e15,0x10200f74c2e14,0xfc00f24c2e13,0xf700ed4b2e13,0xf100e84b2e12,0xe600de4a2e11,0xe500dd4a2d11,0xda00d3492e10,0xd400ce492e0f,0xce00c7482d0f,0xc800c2482d0e,0xbb00b6472d0d,0xae00aa462d0c,0xa800a5462d0b,0x9a0097452d0a,0x950092452d09,0x860084442d08,0x80007e442d07,0x6f006e432d06,0x6f006e432c06,0x6a0069432c05,0x5c005b422c05,0x570056422c04,0x3f003f412c03,0x390039412c02,0xf000f402c01,0x402c00,0x3f2c00,0x3e2c01,0x3e2c02,0x3d2c03,0x3d2b03,0x3d2b04,0x3d2b05,0x3c2b05,0x3c2b06,0x3c2b07,0x3b2b07,0x3b2b08,0x3a2b09,0x3a2b0a,0x3a2b0b,0x3a2a0b,0x392b0c,0x392b0d,0x392a0d,0x392a0e,0xb0007392a0f,0x382a0f,0x382a10,0x2d0026382a11,0x280021372a12,0x410039372a13,0x54004b372a14,0x63005a372a15,0x700065372916,0x7d0071372917]
  | 34 => #[0x700065362917,0x7d0071362918,0x8a007c362919,0x95008636291a,0xa0009036291b,0xab009a36291c,0xb500a336291d,0xb400a136281d,0xbf00ab36291e,0xc900b436291f,0xc800b236281f,0xd100ba362820,0xda00c2362821,0xe300c9362822,0xec00d1362823,0xf500d8362824,0xfe00df362825,0x10600e6362826,0x10500e4362726,0x10d00ea362727,0x11600f1362728,0x12300fc372729,0x12b010237272a,0x133010837272b,0x13b010e37272c,0x140011238272c,0x146011538262d,0x14e011a38262e,0x152011e39262e,0x15a012339262f,0x1620128392630,0x166012c3a2630,0x16d01313a2631,0x17501353a2632,0x17301323a2532,0x180013d3b2633,0x17e013a3b2533,0x18901413c2534,0x19101453c2535,0x19401483d2535,0x19c014c3d2536,0x19f014f3e2536,0x19d014b3e2436,0x1a601523e2537,0x1af01543f2438,0x1b9015a402439,0x1bc015c412439,0x1c3015f41243a,0x1c6016142243a,0x1cd016442243b,0x1d0016643243b,0x1cd016143233b,0x1d0016344233b,0x1d7016544233c,0x1da016745233c,0x1e0016945233d,0x1e3016b46233d,0x1e6016c47233d,0x1e6016848223d,0x1ec016a48223e,0x1ef016b49223e,0x1f2016d4a223e,0x1f5016e4b223e,0x1fb01704b223f]
  | 35 => #[0x1fd01714c223f,0x1fb016a4c213f,0x1fd016c4d213f,0x200016d4e213f,0x202016e4f213f,0x205016f50213f,0x202016850203f,0x205016951203f,0x207016952203f,0x20a016a53203f,0x204016953203e,0x206016a54203e,0x2040163541f3e,0x2060164551f3e,0x2000163551f3d,0x2030164561f3d,0x2000164571f3c,0x1fd015c571e3c,0x1fa015c581e3b,0x1f5015c581e3a,0x1f7015d591e3a,0x1ef0154591d39,0x1ea0154591d38,0x1ec01555a1d38,0x1e701545a1d37,0x1e101545a1d36,0x1da014c5a1c35,0x1d4014b5a1c34,0x1cf014b5a1c33,0x1ca014b5a1c32,0x1c4014a5a1c31,0x1c201425a1b31,0x1bd01425a1b30,0x1b801425a1b2f,0x1b201425a1b2e,0x1aa0140591b2d,0x1a50140591b2c,0x1a0013f591b2b,0x19e0138591a2b,0x1990137591a2a,0x1900136581a29,0x18b0135581a28,0x1860134581a27,0x185012d581927,0x17e0132571a26,0x177012b571925,0x16f0128561924,0x16a0127561923,0x1610124551922,0x15c0122551921,0x156011c551820,0x152011a541820,0x14d011854181f,0x144011453181e,0x140011253181d,0x137010d52181c,0x132010c52181b,0x129010651181a,0x1240104511819,0x1230101511719,0x11a00fb501718,0x11000f44f1717,0x10b00f24f1716,0x10200eb4e1715]
  | 36 => #[0xfd00e84e1714,0xf800e44d1714,0xf300e14d1713,0xef00de4d1712,0xe900d94c1712,0xe400d44c1611,0xde00cf4b1611,0xda00cc4b1610,0xcf00c34a160f,0xca00c04a160e,0xbf00b649160d,0xb400ac48160c,0xb300ab48150c,0xaf00a948160b,0xa3009e47160a,0xa3009d47150a,0x960092461509,0x92008e461508,0x890085451508,0x850082451507,0x760074441506,0x660064431505,0x620061431504,0x620061431404,0x4f004f421403,0x380038411402,0x380038411401,0x401400,0x3f1400,0x3e1401,0x3d1401,0x3d1402,0x3c1303,0x3b1304,0x3b1305,0x3a1305,0x3a1306,0x391307,0x391308,0x381308,0x381309,0x37130a,0x36120b,0x36120c,0x35120c,0x35120d,0x34120d,0x34120e,0x33120f,0x331210,0x321110,0x321211,0x311212,0x311112,0x301113,0x301114,0x2f1114,0x2f1115,0x2e1115,0x2e1116,0x2d1117,0x2c1018,0x2c1019,0x2b1019]
  | 37 => #[0x2b101a,0x2a101b,0x2a101c,0x29101c,0x29101d,0x28101e,0x27101f,0x270f1f,0x270f20,0x260f21,0x260f22,0x250f22,0x250f23,0x240f24,0x240e24,0x240f25,0x230e26,0x230e27,0x220e27,0x220e28,0x220e29,0x210e29,0x210e2a,0x210d2a,0x210d2b,0x200d2c,0x200d2d,0x1f0d2d,0x1f0d2e,0x1f0d2f,0x1e0d30,0x1e0c30,0x1e0c31,0x2700071e0c32,0x4700161e0c33,0x2c00091e0b33,0x31000a1d0b34,0x4c00161d0b35,0x6000211d0b36,0x71002a1d0b37,0x7000261d0a38,0x7e002e1d0a39,0x8c00351d0a3a,0x86002f1e093a,0x96003b1e0a3a,0xa100401e0a3b,0x9200351e093b,0x9e003a1e093c,0xa7003f1f093c,0xb100431f093d,0xa100371f083d,0xaa003c20083d,0xb3003f20083e,0xbb004321083e,0xb3003b22073e,0xbb003d22073f,0xc2004123073f,0xc9004424073f,0xb8003724063f,0xbf003a25063f,0xc6003d26063f,0xcd003f27063f,0xd3004128063f,0xc1003428053f]
  | 38 => #[0xc7003629053f,0xc700372a053e,0xb8002c2b043e,0xbf002e2c043e,0xc0002e2d043d,0xc600302e043d,0xc700312f043c,0xae00232f033c,0xb5002430033c,0xbb002531033c,0xb6002531033b,0xbc002632033b,0x9d001832023b,0xbe002733033a,0x9f001933023a,0xa5001934023a,0xa20019340239,0xa8001a350239,0xa4001a350238,0xaa001b360238,0xad001b370237,0x7f000c370137,0x7d000c370136,0x83000d380136,0x87000d390135,0x84000d390134,0x3a0034,0x8a000e3a0134,0x88000e3a0133,0x3b0033,0x3b0032,0x3c0032,0x3c0031,0x3d0031,0x3d0030,0x3d002f,0x3e002f,0x3e002e,0x3f002e,0x3f002d,0x3f002c,0x40002c,0x40002b,0x40002a,0x38003841002a,0x380038410029,0x380038410028,0x4f004f420027,0x4f004f420026,0x610061430025,0x610061430024,0x8a0070440116,0x880070440115,0x860070440114,0x840070440113,0x820070440112,0x800070440111,0x7e0070440110,0x7c007044010f,0x83007044020f,0x81007044020e,0x76006143020e,0x73006143020d,0x70006143020c]
  | 39 => #[0x6e006143020b,0x6b006143020a,0x6a0061430309,0x5a004f420308,0x55004f420207,0x57004f420307,0x54004f420306,0x51004f420305,0x3b0038410304,0x380038410303,0x110010400302,0xa0009400401,0x400400,0x3f0400,0x3e0401,0x3e0402,0x3d0403,0x3d0404,0x3c0505,0x3c0506,0x3c0507,0x3b0507,0x3b0508,0x3a0509,0x3a050a,0x39060a,0x39060b,0x39060c,0x38060d,0x37060e,0x37060f,0x36060f,0x360610,0x360611,0x350611,0x350612,0x340712,0x340713,0x330714,0x330715,0x320715,0x320716,0x310717,0x310817,0x300818,0x300819,0x2f081a,0x2e081b,0x2e081c,0x2d081c,0x2c081d,0x2c081e,0x2b081f,0x2b091f,0x2a0920,0x290921,0x280922,0x280923,0x270923,0x270924,0x260a24,0x260a25,0x250925,0x250a26]
  | 40 => #[0x240a26,0x240a27,0x230a28,0x230a29,0x220a29,0x210a2a,0x210b2a,0x210b2b,0x200b2b,0x200b2c,0x1f0b2c,0x1f0b2d,0x1e0b2d,0x1e0b2e,0x1d0b2f,0x1c0b2f,0x1c0c30,0x1b0c30,0x1b0c31,0x1a0c31,0x1a0c32,0x190c33,0x190d33,0x180d34,0x170d34,0x170d35,0x160d36,0x160d37,0x150d37,0x150e37,0x34000c150e38,0x140e38,0x3d000f140e39,0x190003130e39,0x440012130e3a,0x59001f130f3a,0x6f002b130f3b,0x4c0016120e3b,0x600022120f3b,0x74002e120f3c,0x660025110f3c,0x87003b11103d,0x7b003310103d,0x8c003d10103e,0x98004710113e,0xa7005110113f,0xb1005a10123f,0xbb006310133f,0xad005a10133e,0xb6006310143e,0xbf006911143e,0xb1006011143d,0xba006712143d,0xac005e12143c,0xb5006513143c,0xbd006d13153c,0xb8006a14153b,0xc0007115153b,0xb3006815153a,0xbb006f16153a,0xb5006d161639,0xbe0074171639,0xb7006c171539,0xb90072181638]
  | 41 => #[0xac0068181637,0xb5006f191637,0xb0006d1a1636,0xb700741a1736,0xbf007b1b1736,0xb200721b1735,0xbb00791c1735,0xae00701c1734,0xb600771d1734,0xa9006d1d1733,0xb200751e1733,0xa5006b1e1732,0xa100691f1731,0xa7006f1f1831,0xb00077201831,0xa3006d201830,0xac0075211830,0x9f006b21182f,0xa8007322182f,0xa4007223182e,0x97006723182d,0xa1007024182d,0x93006624182c,0xa2007425192c,0x95006925192b,0x9f007226192b,0x91006726192a,0x9b007127192a,0x8e0066271929,0x98006f281929,0x8b0064281928,0x8c0068291a27,0x7e005c291a26,0x8500622a1926,0x7b005a2a1a25,0x8700652b1a25,0x7800592b1a24,0x8400642c1a24,0x7600582c1a23,0x8200632d1a23,0x7400572d1a22,0x7200572e1a21,0x76005b2e1b21,0x66004d2e1b20,0x74005a2f1b20,0x65004d2f1b1f,0x72005a301b1f,0x63004d301b1e,0x62004d311b1d,0x51003e311b1c,0x62004d321b1c,0x51003e321b1b,0x51003f331b1a,0x540043331c1a,0x550044341c19,0x420033341c18,0x28001c341c17,0x440036351c17,0x460039361c16,0x300025361c15,0x35002a371c14,0x13000b371c13,0x1f0017381c12,0x24001b381d12]
  | 42 => #[0x381d11,0x2c0024391d11,0x391d10,0x391d0f,0x1a00133a1d0f,0x3a1d0e,0x3a1d0d,0x3b1d0c,0x3b1d0b,0x3b1d0a,0x3c1e0a,0x3c1e09,0x3c1e08,0x3d1e08,0x3d1e07,0x3d1e06,0x3e1e05,0x3e1e04,0x3e1e03,0x3e1e02,0x3f1f02,0x3f1f01,0x3f1f00,0x401f00,0xe000e401f01,0x190019401f02,0x230023401f03,0x2d002c401f04,0x2d002d402004,0x370036402005,0x40003e402006,0x590057412007,0x60005d412008,0x670064412009,0x6e006b41200a,0x76007141200b,0x7d007841200c,0x85007f41210d,0x8c008641210e,0x94008c41210f,0x9b0093412110,0x9a0091402111,0xa10097402112,0xa9009e402113,0xb000a4402114,0xb900ac402215,0xc000b2402216,0xc700b8402217,0xc000b13f2217,0xc700b73f2218,0xcf00bd3f2219,0xd600c33f221a,0xde00c93f221b,0xdf00c93e221c,0xe000cb3e231c,0xe700d13e231d,0xef00d73e231e,0xe900d13d231e,0xf000d73d231f,0xf800dd3d2320,0xf900dd3c2321,0x10100e33c2322,0x10300e33b2323,0x10500e53b2423]
  | 43 => #[0x10c00eb3b2424,0x11400f13b2425,0x10e00ec3a2425,0x11600f23a2426,0x11e00f73a2427,0x11900f2392427,0x12000f8392428,0x12300f9382429,0x12b00ff38242a,0x12800fd37252a,0x130010337252b,0x12900fb36242b,0x133010436252c,0x136010535252d,0x13e010a35252e,0x139010634252e,0x141010c34252f,0x13c010733252f,0x1460110332630,0x14f0116332631,0x148010e322531,0x14a0112322631,0x14d0113312632,0x1510115302633,0x15501162f2634,0x15001122e2634,0x15901182e2635,0x15d011a2d2636,0x15f011d2d2736,0x163011f2c2737,0x15f011b2b2737,0x16701212b2738,0x163011d2a2738,0x16c01222a2739,0x167011f292739,0x16c012128273a,0x16e012428283a,0x16a012127283a,0x173012627283b,0x16e012326283b,0x173012525283c,0x16f012124283c,0x16a011e23283c,0x176012723293d,0x16f012022283d,0x172012422293d,0x16e012021293d,0x177012621293e,0x172012220293e,0x16e011f1f293e,0x17301211e293f,0x17601251e2a3f,0x17201211d2a3f,0x16d011e1c2a3f,0x169011a1b2a3f,0x167011a1a2b3f,0x16401161a2a3f,0x1630116192b3f,0x15e0112182b3f,0x154010b182b3e,0x14f0107172b3e,0x152010a172c3e,0x1480103172c3d,0x13d00fb172c3c]
  | 44 => #[0x13800f7162c3c,0x12d00ee162c3b,0x13000f2162d3b,0x12500e9162d3a,0x11f00e6172d39,0x11a00e1162d39,0x11400dd172d38,0x10800d3172d37,0x10b00d7172e37,0xfc00ca172d36,0xff00cd172e36,0x10500d3182e36,0xf900c9182e35,0xec00bf182e34,0xe600ba192e33,0xd900af192e32,0xd300ab1a2e31,0xd600ae1a2f31,0xc6009f1a2e30,0xd000aa1b2f30,0xc2009e1b2f2f,0xbc00991c2f2e,0xad008c1c2f2d,0xb600941d2f2d,0xa700871d2f2c,0xb000901e2f2c,0xa000821e2f2b,0x9a007d1f2f2a,0x8c00711f3029,0x96007b203029,0x820068202f28,0x85006b203028,0x7e0066213027,0x770060223026,0x71005b233025,0x5a0046233024,0x6a0055243024,0x52003f243023,0x4a0038253022,0x230015253021,0x450035263121,0x3d002d273120,0x27301f,0x8000527311f,0x5000328311e,0x1000129311d,0x29311c,0x2a311c,0x2a311b,0x2b311a,0x2b3119,0x2c3119,0x2c3118,0x2d3117,0x2e3116,0x2e3115,0x2f3215,0x2f3214,0x303214,0x303213,0x313212,0x323211,0x323210,0x333210]
  | 45 => #[0x33320f,0x34320e,0x34320d,0x35320d,0x35320c,0x36320c,0x36320b,0x37330a,0x383309,0x383308,0x393308,0x393307,0x3a3306,0x3a3305,0x3b3305,0x3b3304,0x3c3303,0x3d3303,0x3d3302,0x3d3301,0x3e3301,0x3f3300,0x403300,0xf000f403301,0x380038413401,0x3a003a413402,0x520051423403,0x570057423404,0x650065433404,0x6a006a433405,0x7b007a443406,0x810080443407,0x90008e453408,0x9f009c463409,0xa400a246340a,0xb200ae47340b,0xb700b447340c,0xbe00bb48340c,0xc500c048350d,0xca00c648350e,0xd600d149340f,0xd700d149350f,0xe300dc4a3510,0xe800e24a3511,0xee00e74a3512,0xf400ec4b3512,0xfa00f14b3513,0x10500fc4c3514,0x10b01014c3515,0x116010b4d3516,0x11c01104d3517,0x12201154d3518,0x12701194e3518,0x12d011f4e3519,0x13301244e361a,0x13e012e4f361b,0x13d012d4f351b,0x14401334f361c,0x14a01384f361d,0x14e013c50361d,0x154014150361e,0x15b014650361f,0x161014a503620,0x165014e513620]
  | 46 => #[0x16b0153513621,0x1710158513622,0x178015d513623,0x1820165523624,0x188016a523625,0x18e016e523626,0x1950173523627,0x1960174523727,0x19c0179523728,0x1a3017e523729,0x1ad018553372a,0x1b3018a53372b,0x1ba018e53372c,0x1c0019353372d,0x1c7019753372e,0x1ce019c53372f,0x1cb019952372f,0x1d1019d523730,0x1d801a2523731,0x1e001a8523832,0x1df01a6523732,0x1e701ac523833,0x1ee01b1523834,0x1eb01ae513834,0x1f201b3513835,0x1f901b7513836,0x1fd01b8503837,0x20401bd503838,0x20201ba4f3838,0x20901be4f3839,0x20601bc4e3839,0x20d01c04e383a,0x20b01be4d383a,0x21301c54d393b,0x21101c34c393b,0x21801c74c393c,0x21501c54b393c,0x21d01c94b393d,0x21a01c74a393d,0x21f01c849393e,0x21c01c648393e,0x21a01c447393e,0x22101c847393f,0x21f01c646393f,0x22001c9463a3f,0x21e01c7453a3f,0x21c01c445393f,0x21b01c5443a3f,0x21901c3433a3f,0x21601c1423a3f,0x21301bf413a3f,0x21101bd403a3f,0x20e01ba3f3a3f,0x20b01b83e3a3f,0x20001b13d3a3e,0x1fd01ae3c3a3e,0x1fa01ab3b3a3e,0x1ee01a43a3a3d,0x1f001a63a3b3d,0x1eb01a1393a3d,0x1ed01a4393b3d,0x1e2019c383b3c,0x1de0199373b3c,0x1d60193373b3b]
  | 47 => #[0x1d30190363b3b,0x1c70188353b3a,0x1bf0182353b39,0x1bb017f343b39,0x1b30179343b38,0x1af0176333b38,0x1a6016f333b37,0x19a0166323b36,0x18e015c313b35,0x18f015e313c35,0x1860157313c34,0x1850155313b34,0x179014d303c33,0x1710146303c32,0x168013f303c31,0x15a01332f3c30,0x151012c2f3c2f,0x14801242f3c2e,0x13e011d2f3c2d,0x13501152f3c2c,0x12b010d2f3c2b,0x12601082e3c2b,0x11c00ff2e3c2a,0x12201052f3c2a,0x11800fc2f3c29,0x11200f72e3c29,0x10800ee2e3c28,0x10e00f42f3c28,0x10400eb2f3c27,0xf400dc2e3c26,0xfa00e22f3c26,0xef00d92f3c25,0xe500d02f3c24,0xda00c62f3c23,0xce00bc2f3c22,0xc300b12f3c21,0xb700a62f3c20,0xbf00ae303c20,0xb300a3303c1f,0xb400a5303d1f,0xa80099303d1e,0x99008c303c1d,0x97008a313d1c,0x88007c313c1b,0x7a006f313d1a,0x76006c323d19,0x66005c323d18,0x520049323d17,0x63005a333d17,0x4f0047333d16,0x36002f333d15,0x33002c343d14,0x28001d343d13,0x230019343d12,0x1d0015353d11,0x170010353d10,0x11000c363d0f,0x90007363d0e,0x20001373d0d,0x373d0c,0x383d0b,0x383d0a,0x393d09,0x393d08]
  | 48 => #[0x3a3d08,0x3a3d07,0x3b3d07,0x3b3d06,0x3b3d05,0x3c3d05,0x3c3d04,0x3d3d03,0x3d3d02,0x3e3d01,0x3e3d00,0x3f3d00,0x403d00,0x100010403d01,0x3a003a413d02,0x410040413d03,0x520052423d03,0x580058423d04,0x6b006b433d05,0x7c007b443d06,0x8c008b453d07,0x920090453d08,0xa0009e463d09,0xa600a4463d0a,0xb400b1473d0b,0xbb00b8483d0b,0xc100bd483d0c,0xc700c3483e0d,0xd300cf493e0e,0xd300cf493d0e,0xdf00da4a3d0f,0xdf00db4a3e0f,0xeb00e64b3e10,0xf100eb4b3d11,0xf600f04c3d11,0xfd00f64c3e12,0x10801004d3e13,0x10701004d3d13,0x113010a4e3e14,0x11901104e3e15,0x11d01144f3e15,0x12301194f3e16,0x128011e503e16,0x12e0123503e17,0x138012c513e18,0x13e0132513e19,0x148013b523e1a,0x14c013f533e1a,0x1530144533e1b,0x15c014d543e1c,0x1630152543e1d,0x16c015a553e1e,0x1760163563e1f,0x180016b573e20,0x1890173583e21,0x1900178583e22,0x1990180593e23,0x1a301885a3e24,0x1a9018c5a3e25,0x1b201945b3e26,0x1bb019b5c3e27,0x1c501a35d3e28,0x1cb01a75d3e29,0x1ce01aa5e3e29]
  | 49 => #[0x1d401ae5e3e2a,0x1d701b15f3e2a,0x1dd01b55f3e2b,0x1e701bc603e2c,0x1ed01c0603e2d,0x1f001c3613e2d,0x1f601c7613e2e,0x1ff01ce623e2f,0x20501d2623e30,0x20801d4633e30,0x20f01d8633e31,0x21701de643e32,0x21e01e2643e33,0x22001e4653e33,0x22701e7653e34,0x22d01eb653e35,0x23001ed663e35,0x23601f1663e36,0x23d01f4663e37,0x23f01f6673e37,0x24601f9673e38,0x24c01fc673e39,0x24f01fe683e39,0x2550201683e3a,0x25c0204683e3b,0x2620207683e3c,0x269020a683e3d,0x270020d683e3e,0x26d020c673e3e,0x274020e673e3f,0x273020b673d3f,0x270020a663d3f,0x272020d663e3f,0x26e0208653d3f,0x270020b653e3f,0x26c0207643d3f,0x26a0205633d3f,0x2630202633d3e,0x2610201623d3e,0x25f01ff613d3e,0x25c01fe603d3e,0x25601fb603d3d,0x25301f95f3d3d,0x25101f75e3d3d,0x24a01f45e3d3c,0x24801f25d3d3c,0x23f01ed5c3d3b,0x23c01eb5b3d3b,0x23501e75b3d3a,0x23301e55a3d3a,0x22901e0593d39,0x22001da583d38,0x21d01d8573d38,0x21701d4573d37,0x21401d1563d37,0x20d01cd563d36,0x20a01cb553d36,0x20101c4543d35,0x1f701be533d34,0x1ed01b7523d33,0x1e301b0513d32,0x1da01a8503d31,0x1d301a4503d30,0x1d001a14f3d30]
  | 50 => #[0x1c9019c4f3d2f,0x1bb01914d3d2e,0x1b4018c4d3d2d,0x18a0169493c29,0x178015b483c27,0x15f0146473c24,0x15b0142463c24,0x153013c463c23,0x14c0136463c22,0x141012c453c21,0x1390126453c20,0x1350122443c20,0x12e011c443c1f,0x1260115443c1e,0x11a010a433c1d,0x1130104433c1c,0x10b00fd433c1b,0x10600f8423c1b,0xff00f2423c1a,0xf700eb423c19,0xef00e4423c18,0xea00df413c18,0xe200d8413c17,0xda00d0413c16,0xd200c9413c15,0xca00c2413c14,0x3f3b03,0x3f3b02,0x3f3b01,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x3c003c403905,0x460045403906,0x5f005e413907,0x670065413908,0x6f006d413909,0x77007541390a,0x8a008742390b,0x91008e42390c,0x99009542390d,0xa0009c42390e,0xa800a443390e,0xb000ab43390f,0xb700b2433910,0xbe00b8433811,0xcc00c5443812,0xd300cc443813,0xe000d8453814,0xe800de453815,0xef00e5453816,0xf400ea463816,0xfb00f0463817,0x10200f6463818,0x10700fb473818,0x10e0101473819,0x115010747381a,0x120011148381b,0x127011748381c,0x133012149381d,0x13e012b4a381e,0x14401314a381f]
  | 51 => #[0x14f013a4b3820,0x14e01394b3720,0x156013f4b3821,0x15a01434c3821,0x16001474c3722,0x16a01504d3723,0x17101554d3724,0x17401594e3724,0x17b015e4e3725,0x18501664f3726,0x18f016e503727,0x1960173503728,0x1a0017b513729,0x1a9018252372a,0x1bd019154372c,0x1c3019654372d,0x1c5019655362d,0x1cc019b55362e,0x1cf019d56362e,0x1d501a156362f,0x1d801a457362f,0x1df01a8573630,0x1e101aa583630,0x1e801ae583631,0x1f101b4593632,0x1f401b75a3632,0x1fb01ba5a3633,0x20401c05b3634,0x20601c25c3634,0x20d01c65c3635,0x20f01c85d3635,0x20e01c55d3535,0x21601cb5d3636,0x21801cd5e3636,0x21701ca5e3536,0x21d01cd5e3537,0x22001cf5f3537,0x22601d25f3538,0x22901d4603538,0x23201d9613539,0x23b01dd62353a,0x23d01de63353a,0x24301e163353b,0x24601e264353b,0x24401df64343b,0x24e01e665353c,0x24d01e365343c,0x24f01e466343c,0x25501e666343d,0x25801e767343d,0x26001ea68343e,0x26201eb69343e,0x26301e86a333e,0x26901ea6a333f,0x26b01eb6b333f,0x26d01ec6c333f,0x26b01e76c323f,0x26501e66c323e,0x25f01e56c323d,0x25e01e06c313d,0x25b01df6b313d,0x25501de6b313c,0x24f01dc6b313b,0x24d01db6a313b]
  | 52 => #[0x24701da6a313a,0x23f01d7693139,0x23d01d2693039,0x23701d1693038,0x23501cf683038,0x22f01ce683037,0x22c01cc673037,0x22601ca673036,0x21e01c6663035,0x21501c2653034,0x21401bf652f34,0x20f01c0653033,0x20d01be643033,0x20501b9642f32,0x1fd01b4632f31,0x1f401b0622f30,0x1ec01ab612f2f,0x1e601a8612f2e,0x1e301a6602f2e,0x1dd01a3602f2d,0x1d9019e5f2e2d,0x1d4019d5f2f2c,0x1ca01955e2e2b,0x1c2018f5d2e2a,0x1b9018a5c2e29,0x1b301865c2e28,0x1b001835b2e28,0x1aa01805b2e27,0x1a7017d5a2e27,0x1a101795a2e26,0x19e0177592e26,0x1980173592e25,0x18e016a582d24,0x18f016c582e24,0x1890168582e23,0x1850163572d23,0x17f0160572d22,0x17b015c562d22,0x1760158562d21,0x16c0151552d20,0x1630149542d1f,0x1590142532d1e,0x154013d532d1d,0x14a0135522d1c,0x140012d512d1b,0x13f012c512c1b,0x13a0128512c1a,0x1360123502c1a,0x12b011b4f2c19,0x12601164f2c18,0x11b010d4e2c17,0x11601094e2c16,0x11101044d2c16,0x10b00ff4d2c15,0x10600fb4c2c15,0x10100f64c2c14,0xfb00f14c2c13,0xf600ec4b2c13,0xf000e74b2c12,0xe500dd4a2c11,0xe400dc4a2b11,0xd900d1492b10,0xd300cd492b0f,0xcd00c6482b0f]
  | 53 => #[0xc700c1482b0e,0xbb00b6472b0d,0xad00a9462b0c,0xa800a4462b0b,0x9a0097452b0a,0x940092452b09,0x940091452a09,0x850083442b08,0x7f007e442b07,0x6f006e432a06,0x690068432a05,0x5c005b422a05,0x560056422a04,0x3f003f412a03,0x390039412a02,0xf000f402a01,0x402a00,0x3f2a00,0x3f2900,0x3e2901,0x3e2902,0x3d2903,0x3d2904,0x3d2905,0x3c2905,0x3c2906,0x3c2907,0x3b2907,0x3b2908,0x3b2808,0x3a2909,0x3a290a,0x3a280b,0x39280c,0x39280d,0x39280e,0x39280f,0x38280f,0x382810,0x280021382811,0x22001b372812,0x3d0035372813,0x3b0033372713,0x4f0045372714,0x5f0055372715,0x6d0062372716,0x7a006e372717,0x6d0061362717,0x7a006d362718,0x870079362719,0x92008336271a,0x9c008b36261b,0xa7009436261c,0xb1009d36261d,0xbb00a636261e,0xc400ae36261f,0xce00b6362620,0xd700be362621,0xe000c5362622,0xdf00c3362522,0xe900cd362623,0xf000d2362524,0xf900d8362525,0x10100df362526]
  | 54 => #[0x10a00e5362527,0x11200ec362528,0x11e00f4372429,0x12000f7372529,0x12600fa37242a,0x12e010037242b,0x136010537242c,0x13b010a38242c,0x142010f38242d,0x14a011438242e,0x14e011839242e,0x156011d39242f,0x15e0122392430,0x16001223a2330,0x16701273a2331,0x16f012b3a2332,0x17a01323b2333,0x185013a3c2334,0x18c013d3c2335,0x18e013c3d2235,0x19501403d2236,0x19901433e2236,0x19f01463e2237,0x1aa014c3f2238,0x1b40151402239,0x1b2014c402139,0x1b5014e412139,0x1bc015141213a,0x1bf015342213a,0x1c5015542213b,0x1c8015743213b,0x1cb015944213b,0x1d2015b44213c,0x1d2015745203c,0x1d8015845203d,0x1db015a46203d,0x1de015b47203d,0x1e1015d48203d,0x1e7015e48203e,0x1ea015f49203e,0x1e70159491f3e,0x1ea015a4a1f3e,0x1ec015b4b1f3e,0x1f2015c4b1f3f,0x1f5015d4c1f3f,0x1f8015e4d1f3f,0x1f501574d1e3f,0x1f701584e1e3f,0x1fa01594f1e3f,0x1fc0159501e3f,0x1ff015a511e3f,0x1fc0152511d3f,0x1fe0153521d3f,0x2010153531d3f,0x1fb0153531d3e,0x1fe0154541d3e,0x2000154551d3e,0x1fd014c551c3e,0x1f8014c551c3d,0x1fa014c561c3d,0x1f7014c571c3c,0x1f20144581b3b,0x1ec0143581b3a,0x1ef0144591b3a]
  | 55 => #[0x1ea0144591b39,0x1e40143591b38,0x1e1013b591a38,0x1e4013b5a1a38,0x1df013b5a1a37,0x1da013b5a1a36,0x1d201315a1935,0x1d4013b5a1a35,0x1cd01315a1934,0x1c801315a1933,0x1c201315a1932,0x1bd01315a1931,0x1bb01285a1831,0x1b601285a1830,0x1b101285a182f,0x1ac01285a182e,0x1a4012759182d,0x19f012759182c,0x19a012759182b,0x198011e59172b,0x193011e59172a,0x18b011d581729,0x186011d581728,0x181011d581727,0x179011c571726,0x174011c571725,0x1720113571625,0x16a0112561624,0x1650112561623,0x15c0111551622,0x1580110551621,0x1510108551520,0x14f010e541620,0x14a010d54161f,0x140010453151e,0x13c010353151d,0x133010052151c,0x12e00ff52151b,0x12500fb51151a,0x12100f9511519,0x11f00f5511419,0x11600f0501418,0x10d00eb4f1417,0x10800e94f1416,0xff00e34e1415,0xfb00e14e1414,0xf500dd4d1414,0xf100db4d1413,0xec00d84d1412,0xe700d34c1412,0xe200cf4c1311,0xdc00ca4b1311,0xd700c74b1310,0xcd00bf4a130f,0xc900bc4a130e,0xbe00b349130d,0xb200a948130c,0xae00a648130b,0xa2009c47130a,0x950090461209,0x91008d461208,0x880084451208,0x840080451207,0x750073441206]
  | 56 => #[0x650064431205,0x610061431204,0x610061431104,0x4f004f421203,0x380038411202,0x380038411101,0x401100,0x3f1100,0x3e1101,0x3d1101,0x3d1102,0x3c1003,0x3b1004,0x3b1005,0x3a1005,0x3a1006,0x391007,0x391008,0x381008,0x381009,0x37100a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x330f0f,0x330f10,0x320e10,0x320f11,0x310f12,0x310e12,0x300e13,0x300e14,0x2f0e14,0x2f0e15,0x2e0e15,0x2e0e16,0x2d0e17,0x2c0d18,0x2c0d19,0x2b0d19,0x2b0d1a,0x2a0d1b,0x2a0d1c,0x290d1c,0x290d1d,0x280d1e,0x270d1f,0x270c1f,0x270c20,0x260c21,0x260c22,0x250c22,0x250c23,0x240c24,0x240b24,0x240b25,0x230b26,0x230b27,0x220b27,0x220b28,0x220b29]
  | 57 => #[0x210b29,0x210a2b,0x200a2c,0x200a2d,0x1f0a2d,0x1f0a2e,0x1f092e,0x1f0a2f,0x1e0930,0x1e0931,0x1e0932,0x1e0933,0x1e0833,0x1d0834,0x1d0835,0x1d0836,0x2000031d0837,0x1d0738,0x3200071d0739,0x4a000f1d073a,0x3700081e063a,0x4d000e1e063b,0x5e00141e063c,0x6b00191f063c,0x78001e1f063d,0x5900101f053d,0x67001520053d,0x73001920053e,0x5d000f21043e,0x6a001322043e,0x74001622043f,0x7f001923043f,0x89001c24043f,0x63000e24033f,0x6f001125033f,0x79001426033f,0x52000827023f,0x83001627033f,0x5e000a28023f,0x69000d29023f,0x6c000d2a023e,0x2100012b013e,0x3700032c013e,0x3e00032d013d,0x2e003d,0x4c00052e013d,0x2f003c,0x30003c,0x31003c,0x31003b,0x32003b,0x33003a,0x34003a,0x340039,0x350039,0x350038,0x360038,0x370037,0x370036,0x380036,0x390035,0x390034,0x3a0033,0x9b0061430123]
  | 58 => #[0xb60061430223,0xb40061430222,0xb10061430221,0xb70070440221,0xb40070440220,0xb1007044021f,0xaf007044021e,0xbb007044031e,0xb8007044031d,0xa9007044021c,0xb4007044031c,0xb1007044031b,0xae007044031a,0xaa0070440319,0xa70070440318,0xa30070440317,0xa90070440417,0xa60070440416,0xa20070440415,0x9e0070440414,0x9a0070440413,0x970070440412,0x930070440411,0x8f0070440410,0x8c007044040f,0x8e007044050f,0x8b007044050e,0x81006143050e,0x7d006143050d,0x79006143050c,0x75006143050b,0x71006143050a,0x73006143060a,0x6f0061430609,0x5e0051420608,0x5a0050420607,0x57004f420606,0x53004f420605,0x3d003a410604,0x390038410603,0x130012400602,0xb000b400701,0x400700,0x3f0700,0x3e0701,0x3e0702,0x3e0802,0x3d0803,0x3d0804,0x3c0805,0x3c0806,0x3c0807,0x3b0807,0x3b0808,0x3a0809,0x3a080a,0x39090a,0x39090b,0x39090c,0x38090d,0x37090e,0x37090f,0x36090f,0x360910]
  | 59 => #[0x360a11,0x350a11,0x350912,0x340a12,0x340a13,0x330a14,0x330a15,0x320a15,0x320a16,0x310a17,0x310b17,0x300b18,0x300b19,0x2f0b1a,0x2e0b1b,0x2e0b1c,0x2d0b1c,0x2c0b1d,0x2c0b1e,0x2b0b1f,0x2b0c1f,0x2a0c20,0x290c21,0x280c22,0x280c23,0x270c23,0x270d24,0x260d24,0x260d25,0x250d25,0x250d26,0x240d26,0x240d27,0x230d28,0x230d29,0x220d29,0x210e2b,0x200e2b,0x200e2c,0x1f0e2c,0x1f0e2d,0x1e0e2d,0x1e0e2e,0x1d0f2f,0x1c0e2f,0x1c0f30,0x1b0f30,0x1b0f31,0x1a0f31,0x1a0f32,0x190f33,0x1d0004191033,0x290009181034,0x171034,0x33000d171035,0x3c0011161036,0x580021161037,0x440015151037,0x560021151137,0x6c002f151138,0x5d0025141138,0x720032141139,0x640028131139,0x78003513113a]
  | 60 => #[0x84003f13123a,0x94004a13123b,0x7d003812113b,0x89004212123b,0x99004c12123c,0x8f004411123c,0xa8005811133d,0x9e005110133d,0xc4006c10143f,0xcc007410153f,0xd3007c10163f,0xc6007310163e,0xce007b10173e,0xd5008111173e,0xc8007811173d,0xd0007e12173d,0xc3007512173c,0xcb007c13173c,0xd2008313183c,0xcd008014183b,0xd4008615183b,0xc8007e15183a,0xcf008416183a,0xc3007b161839,0xca0082171839,0xd00088171939,0xcc0086181938,0xbf007d181937,0xc70083191937,0xc200811a1936,0xcf008e1b1a36,0xc300851b1a35,0xc600851c1935,0xbe00821c1a34,0xc600891d1a34,0xba00801d1a33,0xc200871e1a33,0xb5007d1e1a32,0xb1007b1f1a31,0xb600801f1b31,0xbe0088201b31,0xb2007e201b30,0xba0086211b30,0xad007c211b2f,0xb60084221b2f,0xb20081231b2e,0xa50077231b2d,0xae0080241b2d,0xa20075241b2c,0xaf0082251c2c,0xa20078251c2b,0xab0080261c2b,0x9e0076261c2a,0xa8007f271c2a,0x9b0074271c29,0xa4007d281c29,0x970072281c28,0x940071291c27,0x860065291c26,0x91006f2a1c26,0x8700682a1d25,0x9200722b1d25,0x8400662b1d24,0x8f00702c1d24]
  | 61 => #[0x8100652c1d23,0x8c006f2d1d23,0x7f00632d1d22,0x7d00622e1d21,0x6e00552e1d20,0x7a00622f1d20,0x6c00552f1d1f,0x7c0064301e1f,0x6d0058301e1e,0x6c0057311e1d,0x5c0049311e1c,0x6b0057321e1c,0x5b0049321e1b,0x5a004a331e1a,0x5a004b341e19,0x49003a341e18,0x320025341e17,0x4c003f351f17,0x4e0041361f16,0x3a002f361f15,0x3d0033371f14,0x24001b371f13,0x2b0022381f12,0x381f11,0x32002a391f11,0x10000a391f10,0x39200f,0x24001d3a200f,0x3a200e,0x3a200d,0x3b200c,0x3b200b,0x3b200a,0x3c200a,0x3c2009,0x3c2008,0x3d2008,0x3d2107,0x3d2106,0x3e2105,0x3e2104,0x3e2103,0x3e2102,0x3f2102,0x3f2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x1a0019402202,0x240024402203,0x2e002d402204,0x370036402205,0x40003f402206,0x590057412207,0x5a0058412307,0x61005f412308,0x680066412309,0x70006c41230a,0x77007341230b,0x7f007a41230c,0x86008141230d,0x8d008741230e,0x95008e41230f]
  | 62 => #[0x95008f41240f,0x9d0095412410,0x9c0094402411,0xa4009a402412,0xab00a1402413,0xb300a8402414,0xba00ae402415,0xc200b5402416,0xc900bb402417,0xc200b33f2417,0xcb00bb3f2518,0xd200c23f2519,0xd100c03f2419,0xda00c83f251a,0xe100ce3f251b,0xe200ce3e251c,0xea00d43e251d,0xf100da3e251e,0xeb00d43d251e,0xf300da3d251f,0xf400dc3d261f,0xfc00e23d2620,0xfc00e13c2521,0xfe00e33c2621,0x10500e93c2622,0x10800ea3b2623,0x10f00f03b2624,0x11700f63b2625,0x11200f03a2625,0x11a00f63a2626,0x12100fc3a2627,0x11c00f7392627,0x1260100392728,0x1280101382729,0x130010738272a,0x12e010336272b,0x136010936272c,0x13a010a35272d,0x144011335282e,0x13f010f34282e,0x147011534282f,0x142011033282f,0x14b0116332830,0x153011c332831,0x14e0118322831,0x1520119312832,0x156011b302833,0x158011e302933,0x15c01202f2934,0x159011d2f2834,0x157011c2e2934,0x16001222e2935,0x16401242d2936,0x16801262c2937,0x16401222b2937,0x16c01282b2938,0x16801242a2938,0x173012d2a2a39,0x16f0129292a39,0x173012c282a3a,0x16f0128272a3a,0x178012e272a3b,0x174012a262a3b,0x178012c252a3c]
  | 63 => #[0x177012c242b3c,0x1700125232a3c,0x1720129232b3c,0x17b012f232b3d,0x177012b222b3d,0x1730127212b3d,0x17c012e212b3e,0x178012a202b3e,0x17401261f2b3e,0x176012a1f2c3e,0x17c012d1e2c3f,0x17701291d2c3f,0x17301251c2c3f,0x16f01211b2c3f,0x17101251b2d3f,0x16d01211a2d3f,0x169011d192d3f,0x1640119182d3f,0x15a0112182d3e,0x15d0116182e3e,0x155010e172d3e,0x1580112172e3e,0x14e010a172e3d,0x1430102172e3c,0x13e00fe162e3c,0x1410101162f3c,0x13600f9162f3b,0x13300f5162e3b,0x12b00f0162f3a,0x12500ec172f39,0x11f00e7162f39,0x11900e3172f38,0x10e00da172f37,0x11100dd173037,0x10200d0172f36,0x10500d4173036,0x10b00d9183036,0xfe00cf183035,0xf200c5183034,0xec00c1193033,0xdf00b6193032,0xd900b11a3031,0xdc00b41a3131,0xcb00a61a3030,0xd500b01b3130,0xc800a41b312f,0xc1009f1c312e,0xb300921c312d,0xbb009a1d312d,0xac008d1d312c,0xb500961e312c,0xa600881e312b,0xa000831f312a,0x8f00741f3129,0x99007e203129,0x88006f203128,0x8b0072203228,0x84006c213227,0x7d0067223226,0x770061233225,0x61004d233224,0x70005b243224,0x5a0047243223,0x520040253222]
  | 64 => #[0x310021253221,0x490039263221,0x410031273220,0x10000b27321f,0x19001027331f,0x15000e28331e,0x11000b29331d,0xe000929331c,0xe00092a331c,0xa00062a331b,0x600032b331a,0x100012b3319,0x100012c3319,0x2c3318,0x2d3317,0x2e3316,0x2e3315,0x2f3315,0x2f3314,0x303314,0x303313,0x313412,0x323411,0x323410,0x333410,0x33340f,0x34340e,0x34340d,0x35340d,0x35340c,0x36340c,0x36340b,0x37340a,0x383409,0x383408,0x393408,0x393507,0x3a3506,0x3a3405,0x3b3505,0x3b3504,0x3c3503,0x3d3503,0x3d3502,0x3d3501,0x3e3501,0x3f3500,0x403500,0xf000f403501,0x380038413501,0x3a003a413502,0x520051423503,0x570057423504,0x650065433504,0x6b006a433605,0x7c007b443606,0x7b007a443506,0x810080443607,0x91008f453608,0x9f009d463609,0xa500a246360a,0xb200af47360b,0xb800b447360c,0xbf00bb48360c]
  | 65 => #[0xc500c148360d,0xcb00c648360e,0xd700d249360f,0xe300dd4a3610,0xe900e24a3611,0xef00e74a3612,0xf400ed4b3612,0xfa00f24b3613,0x10500fc4c3614,0x10600fd4c3714,0x10c01024c3715,0x117010c4d3716,0x11d01114d3717,0x12301174d3718,0x128011b4e3718,0x12e01204e3719,0x13401254e371a,0x13e012e4f371b,0x14501344f371c,0x14b01394f371d,0x14f013d50371d,0x155014250371e,0x15b014750371f,0x162014c503720,0x165014f513720,0x16c0154513721,0x16d0155513821,0x173015a513822,0x179015e513723,0x179015f513823,0x1830167523824,0x18a016c523825,0x1900171523826,0x1970176523827,0x19d017b523828,0x1ae018753382a,0x1c1019553382d,0x1c8019953382e,0x1cf019e53382f,0x1cc019b52382f,0x1cd019d52392f,0x1d401a1523930,0x1db01a6523931,0x1e101aa523932,0x1e801af523933,0x1ef01b3523934,0x1ed01b1513934,0x1f301b5513935,0x1fa01b9513936,0x1ff01bb503937,0x20601bf503938,0x20301bd4f3938,0x20c01c34f3a39,0x20801bf4e3939,0x21001c54e3a3a,0x20e01c34d3a3a,0x21501c74d3a3b,0x21201c54c3a3b,0x21a01c94c3a3c,0x21701c74b3a3c,0x21e01cb4b3a3d,0x21c01c94a3a3d,0x22101cb493a3e,0x21e01c9483a3e]
  | 66 => #[0x21b01c7473a3e,0x22301cb473a3f,0x22201cc463b3f,0x21f01ca453b3f,0x21d01c8443b3f,0x21a01c6433b3f,0x21801c4423b3f,0x21501c2413b3f,0x21201c0403b3f,0x20f01bd3f3b3f,0x20c01bb3e3b3f,0x20101b33d3b3e,0x1fe01b13c3b3e,0x1fb01ae3b3b3e,0x1f201a93a3c3d,0x1ef01a6393c3d,0x1e3019e383c3c,0x1e0019b373c3c,0x1d80196373c3b,0x1d40193363c3b,0x1c9018a353c3a,0x1c00184353c39,0x1bd0181343c39,0x1b4017b343c38,0x1b10178333c38,0x1a80172333c37,0x19c0168323c36,0x15c01352f3d30,0x152012e2f3d2f,0x14901262f3d2e,0x140011e2f3d2d,0x13601162f3d2c,0x12d010e2f3d2b,0x12801092e3d2b,0x11e01012e3d2a,0x12301062f3d2a,0x11900fe2f3d29,0x11400f92e3d29,0x10a00f02e3d28,0x10f00f52f3d28,0x10500ed2f3d27,0xf500de2e3d26,0xfb00e42f3d26,0xf100db2f3d25,0xe600d12f3d24,0xdb00c72f3d23,0xd000bd2f3d22,0xc400b32f3d21,0xb800a82f3d20,0xc000b0303d20,0x9b008d303d1d,0x89007d313d1b,0x3a3e07,0x3b3e07,0x3c3e05,0x3c3e04,0x3d3e02,0x3e3e01,0x3f3e00,0x403e00,0x100010403e01,0x3a003a413e02,0x410040413e03,0x520052423e03]
  | 67 => #[0x580058423e04,0x6b006b433e05,0x7d007c443e06,0x8c008b453e07,0x920090453e08,0xa0009e463e09,0xa600a4463e0a,0xb400b1473e0b,0xbb00b8483e0b,0xc100be483e0c,0xf100eb4b3e11,0xf700f04c3e11,0x24d01fc683d39,0x25401ff683d3a,0x25a0202683d3b,0x2610205683d3c,0x2680207683d3d,0x26e020a683d3e,0x26c0209673d3e,0x165014b473b25,0xd900cf413a16,0xba00b3403a13,0xb200ab403a12,0xa900a3403a11,0xa1009b403a10,0x980093403a0f,0x8500813f3a0e,0x7c00783f3a0d,0x72006f3f3a0c,0x6800653f3a0b,0x5e005b3f3a0a,0x5300513f3a09,0x4800463f3a08,0x3b003a3f3a07,0x1b001a3f3a05,0x3f3a04,0x3f3900,0x179015d4f3824,0x1830166503825,0x189016b503826,0x18d016e513826,0x1e501af593730,0x1f801bb5b3732,0x1fe01bf5b3733,0x20101c15c3733,0x23801df633639,0x24101e364363a,0x24a01e765363b,0x27101f16d343f,0x21e01cb653235,0x20601bd633132,0x1fd01b8623131,0x1f401b3613130,0x1eb01ae60312f,0x1dd01a55f312d,0x1d4019f5e312c,0x1ca01975d302b,0x1c101915c302a,0x1b8018b5b3029,0x1af01855a3028,0x1970173583025,0x18d016c573024,0x1870168573023,0x1830163562f23]
  | 68 => #[0x1740158552f21,0x16a0150542f20,0x1610148532f1f,0x1570140522f1e,0x151013c522f1d,0x1470134512f1c,0x13301224f2f1a,0x12201144e2e18,0xfc00f24b2e14,0xeb00e34a2e12,0xdf00d8492d11,0xce00c8482e0f,0xc100bc472d0e,0x8b0089442d09,0x750074432d07,0x3e2c03,0x3b2b09,0x3b2b0a,0x3a2b0c,0x3a2b0d,0x32002c392a10,0x43003c382a12,0x55004d382a13,0x64005b382a14,0x710067382a15,0x7d0071382916,0x89007c372918,0x940086372919,0x9f009037291a,0xa9009937291b,0xb400a237291c,0xbd00ab37291d,0xbc00a937281d,0xc700b337291e,0xd000bb37291f,0xcf00b937281f,0xd800c1372820,0xe100c8372821,0xea00d0372822,0xf300d7372823,0xfb00de372824,0x10400e5372825,0x11200f1382826,0x11000ee382726,0x11800f5382727,0x12000fb382728,0x135010b39272a,0x13d011139272b,0x145011639272c,0x14a011a3a272c,0x14f011d3a262d,0x15701223a262e,0x15b01263b262e,0x163012b3b262f,0x16a01303b2630,0x16e01333c2630,0x17601383c2631,0x17d013c3c2632,0x17f013c3d2532,0x18801443d2633,0x18601403d2533,0x19101473e2534,0x198014b3e2535,0x19c014e3f2535]
  | 69 => #[0x1a301523f2536,0x1a70154402536,0x1a40151402436,0x1ae0158402537,0x1b1015a412537,0x1b50159412438,0x1b8015b422438,0x1bf015e422439,0x1c20160432439,0x1cc016544243a,0x1d3016844243b,0x1d6016a45243b,0x1d6016746233b,0x1dd016946233c,0x1df016a47233c,0x1e9016e48233d,0x1eb016f49233d,0x1ee01714a233d,0x1ec016b4a223d,0x1f7016f4c223e,0x1fa01714d223e,0x20001724d223f,0x20301734e223f,0x208016f51213f,0x20a017052213f,0x20c016b54203f,0x20f016c55203f,0x20b016c56203e,0x2090164561f3e,0x20b0165571f3e,0x2080165581f3d,0x20b0165591f3d,0x2050165591f3c,0x202015d591e3c,0x1ff015d5a1e3b,0x1fa015d5a1e3a,0x1fc015e5b1e3a,0x1f401555b1d39,0x1ef01555b1d38,0x1e901555b1d37,0x1ec01555c1d37,0x1e701555c1d36,0x1df014d5c1c35,0x1da014c5c1c34,0x1d4014c5c1c33,0x1cf014c5c1c32,0x1cc014b5b1c32,0x1c7014b5b1c31,0x1c501435b1b31,0x1c001435b1b30,0x1bb01425b1b2f,0x1b501425b1b2e,0x1b001425b1b2d,0x1ad01415a1b2d,0x1a801415a1b2c,0x1a301405a1b2b,0x1a101395a1a2b,0x19c01385a1a2a,0x1940137591a29,0x18f0136591a28,0x1810133581a26,0x17b012c581925,0x172012a571924,0x1650126561922]
  | 70 => #[0x1600125561921,0x148011754181e,0x13b011153181c,0x12d010952181a,0x11e00ff511718,0x11500f9501717,0xbb00b349160c,0x81007e451506,0x2d1018,0x29101e,0x28101f,0x280f1f,0x270f21,0x250f24,0x250e24,0x250f25,0x240e26,0x230e28,0x220e2a,0x220d2a,0x210d2c,0x210d2d,0x200d2e,0x200d2f,0x3a0011200d30,0x1b0004200c30,0x2100051f0c31,0x4300141f0c32,0x5900201f0c33,0x4600141f0b33,0x5b001f1f0b34,0x6c00291f0b35,0x7b00311f0b36,0x8900391f0b37,0x8800341f0a38,0x94003b1f0a39,0x9f00401f0a3a,0x9100351f093a,0xb2004a200a3b,0xa5003f20093b,0xaf004320093c,0xb7004821093c,0xc0004b21093d,0xb2004021083d,0xba004422083d,0xc2004722083e,0xc9004a23083e,0xd0004d24083e,0xc1004124073e,0xd0004725073f,0xd6004926073f,0xd9004429063f,0xdf00462a063f,0xcd00382a053f,0xd4003a2b053f,0xd9003c2c053f,0xd4003b2c053e,0xda003d2d053e,0xc5002f2d043e,0xcb00312e043e,0xd100322f043e,0xcc00312f043d,0xd2003330043d,0xd8003431043d]
  | 71 => #[0xd3003331043c,0xc1002732033c,0xc7002833033c,0xc2002733033b,0xc8002834033b,0xaf001b35023b,0xca002935033a,0xcf002936033a,0xb1001b36023a,0xb3001b370239,0xb6001c380238,0xb8001c390237,0x8b000e390137,0x8e000e3a0136,0x93000e3b0136,0x91000e3b0135,0x95000e3c0134,0x3c0034,0x97000e3d0133,0x3d0033,0x3d0032,0x3e0032,0x3e0031,0x3f0031,0x3f0030,0x3f002f,0x40002f,0x40002e,0x38003841002d,0x38003841002c,0x4f004f42002b,0x4f004f42002a,0x610061430029,0x610061430028,0x610061430027,0x700070440026,0x700070440024,0x91007d450116,0x90007d450115,0x8e007d450114,0x8c007d450113,0x8a007d450112,0x89007d450111,0x87007d450110,0x7e007044020d,0x7b007044020c,0x670061430308,0x3c0404,0x3a0508,0x39050a,0x38060c,0x37060d,0x340612,0x330713,0x310716,0x300717,0x300817,0x2f0818,0x2f0819,0x2e081a,0x2d081b,0x2c081c,0x2b081e,0x2a081f]
  | 72 => #[0x2a091f,0x290920,0x280921,0x260923,0x260924,0x250a25,0x240925,0x230a27,0x220a28,0x210a29,0x200b2a,0x1f0b2b,0x1d0b2e,0x1b0b2f,0x190c32,0x180c33,0x180d33,0xb6006111133e,0xc7006f12143e,0xc2006d13143d,0xbd006b14143c,0xc5007314153c,0xc8007716153b,0xc3007517153a,0xc6007a181639,0xbf0073181539,0xc10078191638,0xbd00761a1637,0xc5007d1b1637,0xb900741b1636,0xc700821c1736,0xc300801d1735,0xbf007e1e1734,0xbb007c1f1733,0xb7007a201732,0xaa0071201731,0xb8007f211831,0xb4007d221830,0xb1007b23182f,0xad007a24182e,0xaa007825182d,0xa7007726182c,0xab007c26192c,0xa8007a27192b,0xa5007928192a,0xa20078291929,0x95006e291928,0x9f00772a1928,0x9700712a1a27,0x9400702b1a26,0x90006c2b1926,0x92006f2c1a25,0x8f006e2d1a24,0x8d006e2e1a23,0x8000632e1a22,0x7e00622f1a21,0x8200662f1b21,0x800066301b20,0x7f0066311b1f,0x71005a311b1e,0x70005a321b1d,0x70005b331b1c,0x61004e331b1b,0x61004f341b1a]
  | 73 => #[0x640052341c1a,0x550046351c18,0x570048361c17,0x48003c371c15,0x39002f381c13,0x34002d3a1d10,0x3b1d0d,0x3c1d0b,0x3c1d0a,0x3e1e06,0x3f1e02,0x490047402007,0x51004f402008,0x5a0057402009,0x62005e40200a,0x6a006640200b,0x72006d40200c,0x7b007540210d,0x83007c40210e,0x8a008340210f,0x92008a402110,0xa000953f2113,0xa8009c3f2114,0xb000a43f2215,0xb800aa3f2216,0xb800a93e2217,0xc000b03e2218,0xc800b63e2219,0xcf00bd3e221a,0xd000bc3d221b,0xd800c23d221c,0xd900c43d231c,0xe100ca3d231d,0xe200ca3c231e,0xea00d13c231f,0xeb00d13b2320,0xf300d73b2321,0xfb00dd3b2322,0xf500d73a2322,0xfd00de3a2323,0xff00e03a2423,0x10100e0392424,0x10900e7392425,0x10b00e7382426,0x11300ed382427,0x10e00e8372427,0x11600ee372428,0x11800ef362429,0x12100f536242a,0x11d00f335252a,0x12500f935252b,0x12300f635242b,0x12800fa34252c,0x12c00fc33252d,0x134010233252e,0x12f00fd32252e,0x137010332252f,0x13200ff31252f,0x13d0108312630,0x1400109302631,0x13e0106302531,0x144010b2f2632,0x148010c2e2633,0x14c010e2d2634]
  | 74 => #[0x147010a2c2634,0x15001102c2635,0x14b010c2b2635,0x15401122b2636,0x15601152b2736,0x15201112a2736,0x15a01172a2737,0x1560113292737,0x15f0119292738,0x15a0115282738,0x163011b282739,0x15e0117272739,0x15a0113262739,0x163011926273a,0x165011d26283a,0x161011925283a,0x166011b24283b,0x161011723283b,0x166011a22283c,0x161011621283c,0x169011c20293d,0x166011820283d,0x16501181f293d,0x16a011b1e293e,0x16501171d293e,0x16a011a1c293f,0x1600112192a3f,0x15b010e182a3f,0x15a010e172b3f,0x155010a162b3f,0x14b0102162b3e,0x14e0106162c3e,0x13e00fa152c3d,0x13300f2152c3c,0x12800e9152c3b,0x12b00ed152d3b,0x12000e4152d3a,0x11400db152d39,0x10e00d7162d38,0x10200ce162d37,0x10500d1162e37,0xf600c4162d36,0xf300c3172e35,0xe000b4182e33,0xcc00a4192e31,0x3c3304,0x70006f433406,0x960094453409,0xd000cb48340f,0xdd00d7493510,0xe300dc493511,0x10000f74b3514,0x11101064c3516,0x117010b4c3517,0x128011a4d3519,0x13a012a4e361b,0x13901294e351b,0x140012f4e361c,0x150013d4f361e,0x15701424f361f,0x15d01474f3620,0x167014f503621,0x16e0154503622,0x1740159503623]
  | 75 => #[0x17b015e503624,0x1850166513625,0x18b016b513626,0x1910170513627,0x1920171513727,0x1990176513728,0x1a6018051372a,0x1ad018451372b,0x1b4018951372c,0x1ba018d51372d,0x1c1019251372e,0x1c8019651372f,0x1cf019b513730,0x1cc0198503730,0x1d2019d503731,0x1db01a3503832,0x1d901a1503732,0x1e101a8503833,0x1e601aa4f3834,0x1ed01ae4f3835,0x1f401b24f3836,0x1f801b44e3837,0x1ff01b84e3838,0x1fc01b64d3838,0x20301ba4d3839,0x20101b84c3839,0x20801bc4c383a,0x20501ba4b383a,0x20e01c04b393b,0x20b01be4a393b,0x21301c24a393c,0x21001c049393c,0x21501c248393d,0x21201c047393d,0x21701c246393e,0x21501c045393e,0x21201be44393e,0x21901c244393f,0x21701c043393f,0x21401be42393f,0x20801b53d3a3f,0x20501b33c3a3f,0x20201b03b3a3f,0x1f601a93a3a3e,0x1f301a6393a3e,0x1f001a3383a3e,0x1e8019e383a3d,0x1e6019e373b3d,0x1e5019c373a3d,0x1e3019b363b3d,0x1d80193353b3c,0x1cc018a343b3b,0x1c80187333b3b,0x1c00182333b3a,0x1bc017e323b3a,0x1b40178323b39,0x1b00175313b39,0x1a8016f313b38,0x19b0165303b37,0x192015f303b36,0x18e015b2f3b36,0x18601542f3b35,0x18701562f3c35,0x17e01502f3c34]
  | 76 => #[0x179014a2e3b34,0x17101452e3c33,0x168013e2e3c32,0x15f01362e3c31,0x15a01322d3c31,0x151012b2d3c30,0x14801232d3c2f,0x13e011b2d3c2e,0x13401132d3c2d,0x12b010b2d3c2c,0x12101032d3c2b,0x11700fa2d3c2a,0x10d00f12d3c29,0x10200e92d3c28,0xf800df2d3c27,0xed00d62d3c26,0xe200cc2d3c25,0xd700c22d3c24,0xde00c92e3c24,0xd300bf2e3c23,0xc700b42e3c22,0xbb00a92e3c21,0xae009e2e3c20,0xaa009b2f3c1f,0xac009c2f3d1f,0x9e00902f3d1e,0x8f00822f3c1d,0x8d0080303d1c,0x7c0070303c1b,0x6d0062303d1a,0x69005f313d19,0x56004c313d18,0x3d0035313d17,0x390031323d16,0x320024323d15,0x2e0021333d14,0x28001d333d13,0x1d0015343d11,0x11000c353d0f,0x20001363d0d,0x373d0b,0xae00ab473d0a,0xcd00ca493e0d,0xd900d54a3d0e,0xe500e04b3e0f,0x10c01054e3d13,0x1420136523e19,0x1560148543e1b,0x1660155553e1d,0x193017b593e22,0x1ac018f5b3e25,0x1fc01cb613e2f,0x21501dc633e32,0x22401e5643e34,0x24301f7663e38,0x2530200673e3a,0x25a0203673e3b,0x2600206673e3c,0x2670209673e3d,0x26b020a663e3e,0x26e020a643e3f,0x26b0208633e3f,0x2680204623d3f,0x2650202613d3f]
  | 77 => #[0x25a01fc5f3d3e,0x25801fa5e3d3e,0x24f01f55d3d3d,0x24501f05c3d3c,0x24301ee5b3d3c,0x23a01e95a3d3b,0x23701e7593d3b,0x23001e3593d3a,0x22e01e1583d3a,0x22b01e0573d3a,0x22401dc573d39,0x21b01d6563d38,0x21801d3553d38,0x20f01cd543d37,0x20801c9543d36,0x20501c7533d36,0x1fb01c0523d35,0x1f201b9513d34,0x1e801b2503d33,0x1de01ab4f3d32,0x1d401a34e3d31,0x1cd019e4e3d30,0x1ca019b4d3d30,0x1c301964d3d2f,0x1b8018f4c3d2e,0x1ae01864b3d2d,0x16d0152473c26,0x157013e453c24,0x14f0138453c23,0x144012e443c22,0x13d0128443c21,0x1380124433c21,0x131011e433c20,0x1290117433c1f,0x11d010c423c1e,0x1150106423c1d,0x10e00ff423c1c,0x10100f3413c1b,0xf900ed413c1a,0xf100e6413c19,0xe400d9403c18,0xdc00d2403c17,0xd400ca403c16,0xcb00c3403c15,0xc300bb403c14,0x570056413906,0x82007f42390a,0xa1009d43390d,0xbe00b9443910,0xc500bf443811,0xd200cb453812,0xd900d2453813,0xe600de463814,0xed00e4463815,0x10000f5473817,0x10c0100483818,0x1130106483819,0x11e011049381a,0x125011649381b,0x12c011c49381c,0x13701254a381d,0x142012f4b381e,0x14801354b381f,0x153013e4c3820]
  | 78 => #[0x152013d4c3720,0x15e01474d3821,0x163014b4d3722,0x167014f4e3722,0x16e01544e3723,0x178015c4f3724,0x1820164503725,0x1880169503726,0x18c016c513726,0x1a60181533729,0x1b0018854372a,0x1b6018d54372b,0x1c0019455372c,0x1c9019b56372d,0x1c8019956362d,0x1d201a057362e,0x1db01a658362f,0x1e401ad593630,0x1ee01b35a3631,0x1f701b95b3632,0x1fd01bd5b3633,0x20001bf5c3633,0x20901c45d3634,0x21201ca5e3635,0x21101c75e3535,0x21b01cf5f3636,0x21c01ce603536,0x22201d1603537,0x22b01d6613538,0x22e01d8623538,0x23401da623539,0x23701dc633539,0x23f01e064353a,0x24801e465353b,0x24601e065343b,0x25101e866353c,0x25101e567343c,0x25a01e868343d,0x25c01ea69343d,0x26401ed6a343e,0x26e01e86d323f,0x26801e76d323e,0x21b01c5653035,0x20301b7632f32,0x1fa01b2622f31,0x1f201ad612f30,0x1e901a9602f2f,0x1da01a05f2f2d,0x1d1019b5e2f2c,0x1c701935d2e2b,0x1bf018d5c2e2a,0x1b601875b2e29,0x1ad01815a2e28,0x1950170582e25,0x18b0169572e24,0x1860165572e23,0x1810160562d23,0x1720155552d21,0x169014d542d20,0x15f0146532d1f,0x156013e522d1e,0x150013a522d1d,0x1460131512d1c,0x131011f4f2c1a]
  | 79 => #[0x12101124e2c18,0xfb00f14b2c14,0xea00e24a2c12,0xde00d6492b11,0xc000bb472b0e,0x8b0088442a09,0x750073432b07,0x3e2903,0x3b2909,0x3b290a,0x3a280c,0x3a280d,0x2e0028392810,0x400038382812,0x52004a382813,0x500048382713,0x600056382714,0x6d0063382715,0x7a006e382716,0x860079372718,0x910083372719,0x9c008d37271a,0xa5009437261b,0xaf009d37261c,0xb900a537261d,0xc300ae37261e,0xcc00b537261f,0xd500bd372620,0xde00c5372621,0xe700cc372622,0xe500ca372522,0xef00d3372623,0xf600d7372524,0xff00de372525,0x10d00ea382526,0x11500f0382527,0x11d00f6382528,0x12500fc382529,0x132010639252a,0x130010339242a,0x138010939242b,0x13f010e39242c,0x14401123a242c,0x14c01173a242d,0x153011c3a242e,0x15801203b242e,0x15f01253b242f,0x16601293b2430,0x16801293c2330,0x170012e3c2331,0x17701323c2332,0x17b01353d2332,0x18201393d2333,0x18d01403e2334,0x19401433e2335,0x19801463f2335,0x19501423f2235,0x19c01453f2236,0x1a00148402236,0x1a7014b402237,0x1aa014d412237,0x1b10150412238,0x1b40152422238,0x1ba0155422239]
  | 80 => #[0x1be0157432239,0x1bb0152432139,0x1c5015644213a,0x1ce015a45213b,0x1d1015c46213b,0x1d7015e46213c,0x1da015f47213c,0x1d8015a47203c,0x1e3015e49203d,0x1e6015f4a203d,0x1ec01614a203e,0x1ef01624b203e,0x1ef015c4c1f3e,0x1f2015d4d1f3e,0x1fa015f4e1f3f,0x1fd01604f1f3f,0x1ff0161501f3f,0x202015b521e3f,0x204015b531e3f,0x207015c541e3f,0x2040154541d3f,0x2060154551d3f,0x2030154561d3e,0x2050155571d3e,0x202014c571c3e,0x1ff014d581c3d,0x202014d591c3d,0x1fd014d591c3c,0x1f701445a1b3b,0x1f201445a1b3a,0x1f401445b1b3a,0x1ef01445b1b39,0x1ea01445b1b38,0x1e7013b5b1a38,0x1e2013b5b1a37,0x1e4013b5c1a37,0x1df013b5c1a36,0x1d701325c1935,0x1da013b5c1a35,0x1d201325c1934,0x1cd01325c1933,0x1c801315c1932,0x1c501315b1932,0x1c001315b1931,0x1be01285b1831,0x1b901285b1830,0x1b401285b182f,0x1af01285b182e,0x1aa01285b182d,0x1a701285a182d,0x1a201285a182c,0x19d01275a182b,0x19b011e5a172b,0x196011e5a172a,0x18e011e591729,0x189011e591728,0x17c011d581726,0x177011d581725,0x16d0113571624,0x1600112561622,0x15b0111561621,0x1530110551620,0x144010654151e,0x137010253151c]
  | 81 => #[0x12a00fe52151a,0x11b00f3511418,0x11200ef501417,0xb900b049130c,0x80007d451206,0x2d0d18,0x290d1e,0x280d1f,0x280c1f,0x270c21,0x250c24,0x250b24,0x250b25,0x240b26,0x230b28,0x220b2a,0x220a2a,0x210a2c,0x210a2d,0x200a2e,0x20092e,0x200a2f,0x200930,0x1f0931,0x1f0932,0x1f0933,0x1f0833,0x1f0834,0x1a00021f0835,0x3d000c1f0836,0x5200151f0837,0x48000f1f0738,0x5b00161f0739,0x6a001c1f073a,0x4d000e1f063a,0x6b001920063b,0x78001e20063c,0x83002321063c,0x8d002721063d,0x74001921053d,0x7f001d22053d,0x89002122053e,0x92002423053e,0x75001623043e,0x80001a24043e,0x92001f25043f,0x9a002226043f,0x8c001928033f,0x94001b29033f,0x9c001d2a033f,0x73000f2a023f,0x7c00112b023f,0x8500122c023f,0x7f00112c023e,0x8700132d023e,0x4600042d013e,0x5200062e013e,0x5c00072f013e,0x5700072f013d,0x60000830013d,0x30003d,0x69000931013d,0x32003c,0x33003c]
  | 82 => #[0x33003b,0x34003b,0x35003b,0x35003a,0x36003a,0x370039,0x380038,0x390037,0x3a0036,0x3b0036,0x3b0035,0xa00070440123,0xbc0070440223,0xb90070440222,0xbf007d450222,0xbd007d450221,0xba007d450220,0xb8007d45021f,0xb5007d45021e,0xc1007d45031e,0xbe007d45031d,0xb0007d45021c,0xbb007d45031c,0xb8007d45031b,0xb4007d45031a,0xb1007d450319,0xae007d450318,0xab007d450317,0xb1007d450417,0xad007d450416,0xa9007d450415,0xa6007d450414,0xa2007d450413,0x9f007d450412,0x9b007d450411,0x98007d450410,0x87007044050d,0x83007044050c,0x6b0061430608,0x3c0804,0x3a0808,0x39080a,0x38090c,0x37090d,0x340912,0x330a13,0x310a16,0x300a17,0x300b17,0x2f0b18,0x2f0b19,0x2e0b1a,0x2d0b1b,0x2c0b1c,0x2b0b1e,0x2a0b1f,0x2a0c1f,0x290c20,0x280c21,0x260c23,0x240d25,0x230d27,0x220d28,0x210d29]
  | 83 => #[0x200e2a,0x1f0e2b,0x1d0e2e,0x1c0f2f,0x1b0e2f,0x190f32,0x180f33,0x181033,0xce007911163e,0xdc008612173e,0xd8008413173d,0xd3008214173c,0xd9008914183c,0xdb008c16183b,0xd7008a17183a,0xd20088181839,0xd8008e181939,0xd3008c191938,0xcf008a1a1937,0xd600901b1937,0xca00881b1936,0xd700941c1a36,0xcb008b1c1a35,0xcd008c1d1935,0xce00901e1a34,0xca008e1f1a33,0xc6008c201a32,0xba0082201a31,0xc6008f211b31,0xc2008d221b30,0xbe008b231b2f,0xbb0089241b2e,0xb70087251b2d,0xb30085261b2c,0xb7008a261c2c,0xb40088271c2b,0xb00087281c2a,0xad0085291c29,0xa1007b291c28,0xaa00842a1c28,0x9e007a2a1c27,0x9b00782b1c26,0x9c007b2c1d25,0x99007a2d1d24,0x9700792e1d23,0x8a006e2e1d22,0x88006d2f1d21,0x86006d301d20,0x790061301d1f,0x870070311e1f,0x7a0064311e1e,0x790064321e1d,0x780064331e1c,0x6a0058331e1b,0x6a0058341e1a,0x5b004c351e18,0x4a003c351e17,0x5e0050361f17,0x500044371f15,0x410037381f13,0x3800313a1f10,0xe000a3b200d,0x3c200b,0x3e2106]
  | 84 => #[0x490048402207,0x4a0048402307,0x520050402308,0x5b0058402309,0x63006040230a,0x6c006840230b,0x74006f40230c,0x7c007740230d,0x84007e40230e,0x8c008540230f,0x8c008640240f,0x94008d402410,0xa200983f2413,0xaa009f3f2414,0xb200a63f2415,0xba00ad3f2416,0xba00ac3e2417,0xc300b43e2518,0xcb00bb3e2519,0xca00b93e2419,0xd300c13e251a,0xd400c13d251b,0xdc00c73d251c,0xe300ce3d251d,0xe500ce3c251e,0xed00d43c251f,0xee00d63c261f,0xf000d73b2620,0xf600db3b2521,0xf800dd3b2621,0x10000e33b2622,0xfa00de3a2622,0x10200e43a2623,0x10400e5392624,0x10c00eb392625,0x10f00ec382626,0x11700f2382627,0x11100ed372627,0x11b00f6372728,0x11e00f7362729,0x12600fd36272a,0x12100f835272a,0x12900ff35272b,0x12c010034272c,0x130010133272d,0x13a010a33282e,0x135010632282e,0x13d010c32282f,0x139010731282f,0x141010e312830,0x145010f302831,0x14901112f2832,0x14c01132e2833,0x14f01162e2933,0x15301182d2934,0x15001152d2834,0x14e01142c2934,0x157011a2c2935,0x15201162b2935,0x15b011c2b2936,0x15601182a2936,0x15f011e2a2937,0x15b011a292937,0x1640120292938]
  | 85 => #[0x15f011c282938,0x16a0126282a39,0x1660122272a39,0x162011e262a39,0x16b0124262a3a,0x1660120252a3a,0x16b0123242a3b,0x167011f232a3b,0x16e0125222b3c,0x167011d212a3c,0x16a0121212b3c,0x16f0124202b3d,0x16a01201f2b3d,0x16f01221e2b3e,0x16b011f1d2b3e,0x16e01221d2c3e,0x16a011e1a2c3f,0x166011a192c3f,0x1600115172d3f,0x15b0111162d3f,0x151010a162d3e,0x153010e162e3e,0x1440101152e3d,0x13900f9152e3c,0x13c00fd152f3c,0x13100f4152f3b,0x12e00f1152e3b,0x12500eb152f3a,0x11a00e2152f39,0x11400de162f38,0x10800d5162f37,0x10b00d8163037,0xfc00cb162f36,0xf800ca173035,0xe500ba183033,0xd200aa193031,0x3b3405,0x3c3504,0x71006f433606,0x960094453609,0xd100cb48360f,0xdd00d7493610,0xe300dc493611,0x10000f74b3614,0x10100f84b3714,0x11201074c3716,0x118010d4c3717,0x129011c4d3719,0x13a012a4e371b,0x14001304e371c,0x151013e4f371e,0x15801434f371f,0x15e01484f3720,0x1680151503721,0x1690152503821,0x16f0157503822,0x175015b503723,0x176015c503823,0x17c0161503824,0x1860169513825,0x19a0178513828,0x1a7018151382a,0x1ae018651382b,0x1b5018b51382c]
  | 86 => #[0x1bb018f51382d,0x1c2019451382e,0x1c9019851382f,0x1ca019a51392f,0x1d1019f513930,0x1ce019c503930,0x1d501a1503931,0x1dc01a5503932,0x1e301aa503933,0x1e701ac4f3934,0x1ee01b04f3935,0x1f501b44f3936,0x1f901b64e3937,0x20001bb4e3938,0x1fe01b84d3938,0x20601bf4d3a39,0x20401bd4c3a39,0x20201ba4c3939,0x20b01c14c3a3a,0x20801bf4b3a3a,0x21001c34b3a3b,0x20d01c14a3a3b,0x21401c54a3a3c,0x21201c3493a3c,0x21701c5483a3d,0x21401c3473a3d,0x21901c5463a3e,0x21601c3453a3e,0x21401c1443a3e,0x20901b83d3b3f,0x20601b63c3b3f,0x20301b33b3b3f,0x1f801ab3a3b3e,0x1f501a9393b3e,0x1f201a6383b3e,0x1ea01a1383b3d,0x1e801a1373c3d,0x1e5019e363c3d,0x1d90195353c3c,0x1cd018d343c3b,0x1ca018a333c3b,0x1c20184333c3a,0x1be0181323c3a,0x1b5017b323c39,0x1b20177313c39,0x1a90171313c38,0x19d0167303c37,0x1940161303c36,0x190015d2f3c36,0x17a014c2e3c34,0x152012c2d3d30,0x14901252d3d2f,0x13f011d2d3d2e,0x13601152d3d2d,0x12c010d2d3d2c,0x12201042d3d2b,0x11800fc2d3d2a,0x10e00f32d3d29,0x10400ea2d3d28,0xf900e12d3d27,0xef00d82d3d26,0xe400ce2d3d25,0xd800c42d3d24,0xdf00cb2e3d24]
  | 87 => #[0xd400c02e3d23,0xc800b62e3d22,0xbc00ab2e3d21,0xb0009f2e3d20,0x9000832f3d1d,0x7d0072303d1b,0xae00ac473e0a,0xda00d54a3e0e,0x10d01054e3e13,0x24b01fa673d39,0x25201fd673d3a,0x2580200673d3b,0x25f0203673d3c,0x2650206673d3d,0x26a0207663d3e,0x168014d463b26,0x1610147463b25,0xd200c9403a16,0xb200aa3f3a13,0xa900a23f3a12,0xa0009a3f3a11,0x9700923f3a10,0x8e00893f3a0f]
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
  k < 5591 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5568 : ∀ i : Fin 23, validPacked (5568+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5591) : validPacked i := by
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
  have hh := validCert_5568 ⟨i-5568,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨73,36,1152,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x17001600150014001400130012001200110010000f000e000d000c000c000b,0x23002300220022002100200020001f001e001e001d001c001b001a00190018,0x2f002e002d002d002c002b002b002a00290028002800270026002500250024,0x3c003b003a0039003800380037003600350034003400330032003100310030,0x4800470047004600450044004300420042004100400040003f003e003e003d,0x5100500050004f004f004e004e004e004d004d004d004c004b004a00490049,0x58005800570057005700570056005600550054005300530053005200520052,0x5d005d005c005c005b005b005b005b005b005a005900590059005900580058,0x5f005f005e005e005e005e005e005e005e005e005e005e005e005d005d005d,0x630063006300620061006100610061006100600060005f005f0060005f005f,0x6a006a00690068006800680068006600660067006600650064006400640063,0x7300730073007200710070006f006e006e006e006e006d006d006c006b006b,0x7e007d007c007b007b007a0079007800770076007600750075007500740074,0x8b008a00890088008700870086008500840083008200810080007f007f007e,0x9600950095009400930092009200910090008f008f008e008e008d008d008c,0xa400a400a300a200a100a000a0009f009e009d009c009b009a009900980097,0xb000b000af00ae00ad00ac00ac00ab00aa00a900a900a800a700a700a600a5,0xbd00bc00bb00ba00b900b800b800b700b600b500b500b500b400b300b200b1,0xca00c900c900c800c700c600c500c500c400c300c300c200c100c000bf00be,0xd700d600d500d500d400d300d300d200d100d000cf00cf00ce00cd00cc00cb,0xe200e100e000df00df00de00de00dd00dc00dc00db00db00da00d900d800d7,0xec00ec00eb00ea00e900e900e800e800e700e700e600e600e500e400e400e3,0xf700f700f600f500f500f400f300f200f200f100f000f000ef00ee00ed00ed,0x10000ff00ff00ff00fe00fe00fd00fc00fc00fb00fb00fa00fa00f900f800f8,0x10a010a010a0109010801080107010701060105010401030103010201020101,0x11201120112011101110110010f010f010e010e010e010d010d010c010b010b,0x11a011901180118011701170117011601160116011501150115011401130113,0x121012101210120011f011f011e011d011d011d011d011c011b011b011a011a,0x126012601250125012501240123012301230123012201220122012201220121,0x12e012e012d012c012c012c012b012b012a012a012a01290129012801270126,0x1360136013601350134013401330132013201310131013001300130012f012f,0x140013f013f013e013e013d013d013c013b013b013a01390138013801380137,0x14b014b014a0149014901480148014701460145014401440143014201410140,0x158015701560155015401530152015101500150014f014e014e014d014d014c,0x1650165016401630162016101600160015f015e015d015c015b015a015a0159,0x172017201710170016f016e016d016d016c016b016b016a0169016801670166,0x1810180017f017e017d017c017b017b017a0179017801770176017501740173,0x18f018e018d018d018c018b018a018901880187018601860185018401830182,0x19b019a01990199019801970197019601960195019401930192019101910190,0x1a801a701a601a501a401a301a301a201a101a001a0019f019f019e019d019c,0x1b101b101b001b001b001af01af01ae01ae01ad01ac01ab01aa01a901a901a9,0x1b801b801b701b701b701b601b601b601b501b501b501b401b401b301b201b2,0x1c001bf01bf01bf01be01be01be01bd01bc01bb01ba01ba01b901b901b901b8,0x1c701c601c501c501c501c501c401c401c401c301c301c201c201c201c101c0,0x1cd01cd01cc01cc01cc01cb01cb01c901c901ca01c901c801c801c801c701c7,0x1d401d401d401d301d301d201d101d101d001d001d001cf01cf01cf01ce01cd,0x1dd01dc01dc01db01db01da01d901d901d901d801d701d601d601d601d501d5,0x1e701e601e601e501e401e401e301e201e201e101e001df01df01de01dd01dd,0x1f401f301f201f101f001ef01ef01ee01ed01ec01eb01ea01e901e901e801e7,0x1ff01ff01fe01fe01fd01fd01fc01fb01fa01fa01f901f801f701f701f601f5,0x20b020b020a020a020902080207020602060205020502040203020202010200,0x215021502140214021302120212021102100210020f020f020e020d020d020c,0x22102200220021f021e021e021d021c021b021a021a02190218021702170216,0x22b022b022b022a022902290228022702270226022602250224022302230222,0x238023702360235023402340233023202310230022f022f022e022d022d022c,0x2470246024502440243024202410240023f023e023d023c023b023a023a0239,0x2530252025202510250024f024f024e024d024c024b024a0249024802480248,0x26102600260025f025e025d025c025b025a0259025802570256025502540253,0x26e026d026c026b026b026a026a026902680267026602650264026302630262,0x27702760276027602750275027402730273027202720272027102700270026f,0x28102810280027f027e027e027e027d027c027c027b027a0279027802780278,0x288028802880288028802870286028502850284028302830283028202820281,0x28b028b028a028a028a028a028a028a028a028a028a028a028a028902880288,0x28d028d028d028c028c028c028b028c028c028b028b028b028b028b028b028b,0x2950294029302930293029202910291029102900290028f028f028e028d028d,0x29e029e029d029c029c029a029b029a02990298029802970296029602950295,0x2ab02aa02a902a802a702a702a602a502a402a402a302a202a102a0029f029e,0x2b902b802b702b602b502b402b302b202b102b002b002af02af02ae02ad02ac,0x2c902c802c702c602c502c402c302c202c102c002bf02be02bd02bc02bb02ba,0x2d702d702d602d502d402d302d202d102d002cf02cf02ce02cd02cc02cb02ca,0x2e602e502e402e302e202e102e002df02de02dd02dc02db02da02d902d902d8,0x2f402f302f202f102f002f002ef02ee02ed02ed02ec02eb02ea02e902e802e7,0x2fe02fd02fd02fc02fb02fa02fa02f902f902f802f702f702f602f502f502f5,0x30b030a030903080307030603060305030503040303030303020301030002ff,0x316031503150314031303130312031203110310030f030e030d030d030c030c,0x322032103210320031f031e031e031d031d031c031b031a0319031903180317,0x32e032d032c032c032b032b032a032903280327032603260325032503240323,0x33903380337033703360336033503340334033303330332033103300330032f,0x34203420342034103410340033f033f033e033d033c033b033a033a033a0339,0x34c034b034a0349034903480348034703470346034603450345034503440343,0x3530351035203510351035003500350034f034f034f034e034e034e034d034d,0x358035703570357035703560355035503550354035403540354035303530353,0x35d035c035c035c035c035c035c035b035b035b035a03590359035903590358,0x36503630364036303620362036203620360036003610360035f035e035e035d,0x36c036b036b036a036a03690369036903680367036703660366036603650365,0x3780377037603750374037303730372037203710370036f036f036f036e036d,0x3830382038103800380037f037f037e037e037d037d037c037b037a037a0379,0x390038f038e038d038c038b038a038903890388038803870386038503840384,0x39e039d039c039b039a039a0399039803970396039503940393039303920391,0x3ad03ac03ab03aa03a903a803a703a603a503a503a403a303a203a103a0039f,0x3bb03ba03b903b803b703b603b503b403b303b303b303b203b103b003af03ae,0x3c703c603c603c503c403c303c203c103c003c003bf03be03be03bd03bc03bc,0x3d403d303d303d203d103d003cf03cf03ce03cd03cd03cc03cb03ca03c903c8,0x3e003df03df03de03dd03dd03dc03db03da03d903d903d803d703d603d503d5,0x3e903e803e803e803e703e603e603e603e503e403e303e203e203e103e103e0,0x3f203f203f103f103f103f003ef03ee03ee03ed03ed03ec03eb03ea03ea03ea,0x3fb03fa03f903f803f803f703f703f703f603f603f503f503f503f403f403f3,0x40304020402040104010401040003ff03ff03ff03fe03fd03fd03fd03fc03fb,0x40a040a040a0409040804080408040704070407040604060405040504040404,0x41004100410040f040f040f040e040e040d040d040d040c040c040c040b040b,0x416041604160415041504140414041404130413041304120412041104110411,0x41e041e041e041d041d041d041d041c041b0419041a04190418041704170416,0x42604250425042404240424042404230423042204220421042004200420041f,0x42e042e042e042d042c042c042c042b042b042a042a04290429042904280427,0x43c043b043a04390438043704360435043404330432043104300430042f042f,0x448044704470446044504450444044304420441044104400440043f043e043d,0x45304520452045104500450044f044e044d044c044c044b044a044a04490448,0x4610460045f045e045d045c045b045a04590458045704560456045504550454,0x46e046d046d046c046b046b046a046904680467046704660465046404630462,0x47b047a0479047804770476047604750474047304730472047204710470046f,0x488048704860485048404830482048204810480047f047e047d047d047c047c,0x4940493049304920492049104910490048f048e048e048d048c048b048a0489,0x49e049d049c049b049b049a049a049904990498049704970496049604950495,0x4a804a804a704a704a604a504a504a404a404a304a204a104a104a004a0049f,0x4b104b104b004af04af04ae04ae04ae04ad04ac04ac04ab04aa04a904a904a9,0x4b704b604b604b604b604b504b504b504b504b404b404b404b304b204b204b2,0x4b904b904b904b904b904b904b904b804b804b804b804b804b804b704b704b7,0x4bd04bd04bd04bc04bc04bc04bc04bb04bb04bb04bb04bb04bb04bb04ba04b9,0x4c204c204c204c104c104c104c004bf04bf04be04be04be04be04bd04bd04bd,0x4c904c904c904c804c804c804c704c704c604c504c504c504c404c404c304c2,0x4d304d204d104d004cf04cf04ce04ce04cd04cd04cd04cc04cc04cc04cb04ca,0x4da04da04d904d804d704d704d704d604d604d504d504d504d404d404d404d3,0x4e604e504e404e404e304e204e204e104e104e004df04df04de04dd04dc04db,0x4f304f204f104f004f004ef04ef04ee04ed04ec04ec04eb04ea04e904e804e7,0x4ff04fe04fe04fd04fc04fb04fa04fa04f904f804f704f604f504f504f404f4,0x50a050905090508050705060506050505040504050305020502050105010500,0x514051405130512051205110510050f050e050d050c050c050b050a]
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

def localPhase1 : Phase := ⟨109,37,1152,64⟩
def refs1 : Array ℕ := #[0x516000a00090009000805150515000600050004000400030002000200010000,0x51d051c051b051a00140519051805180011001000100517000d000c000c0516,0x5260526052505250524052305230522052105210520001d051f001a001a051e,0x53205310530052f052e052d052d052d052c052b052a05290027052805280527,0x53a053a05390539053805380538053705370536053605350534053400320533,0x544054305430542054105400045053f053e053d053d0041053c053b053b053b,0x52054b054b054b0050054a0549054905480547054705470546054605450544,0x5900590550054f054f054f054f0057054e054e054d054d054d054c054c054c,0x5e005e005c005c005c005c005c005c005c005a005a005a005a005a00590059,0x55205520551055105510551005e005e005e005e005e005e005e005e005e005e,0x630063006300610061006100610061006100600060005f005f0553005f0552,0x6a006a006a0068006800680068006600660067006600650064006400640063,0x55505550073007200720070006f0554006e006e006e006d006d006c006c006b,0x7e055b055a05590559007a007a007800780558007605570075007505560074,0x8b05620561008905600087055f0085008500830083055e0081055d007f055c,0x56a009500950569009400920092056805670566008f0565008e056405640563,0x56f00a400a300a300a1056e00a0056d009e009e056c009b009b0099056b0097,0xb000b000af00ae00ae00ac00ac057100aa057000a900a800a700a700a600a5,0xbd00bc00bb00ba00b900b8057200b700b600b500b500b500b400b300b200b1,0xca0577057700c700c700c600c50576057500c300c30574057300c000bf00bd,0x582058105800580057f057e057e00d100d1057d057c057c057b057a05790578,0x58d058c058b058a058a05890589058805870587058605860585058405830582,0x597059705960595059405940593059305920592059105910590058f058f058e,0x5a205a205a105a005a0059f059e059d059d059c059b059b059a059905980598,0x5ac05ac05ac05ab05aa05aa05a905a805a705a605a605a605a505a405a405a3,0x5b405b405b305b305b205b205b205b105b005b005af05af05ae05ad05ad05ad,0x5bc05bb05bb05bb011305ba05ba05b905b905b9011005b805b705b605b505b4,0x5c105c105c005bf05bf05bf05be05be01180118011801180117011705bd05bc,0x5c605c605c605c605c505c505c405c405c305c305c305c305c205c205c205c1,0x5cc05cc05cb05cb05ca05ca05c905c905c905c905c805c805c805c805c805c7,0x5d405d405d305d205d205d205d105d105d005d005cf05ce05ce05ce05cd05cc,0x5de05dd05dd05dc05db05db05da05d905d905d805d805d705d605d605d505d5,0x5e7013f05e605e505e5013d013d05e405e305e305e205e105e005e005e005df,0x14b014b05eb0149014905ea05ea014701450145014405e905e80142014105e7,0x157015701560155015405ef015201510150015005ee014e05ed014d014d05ec,0x16505f1016401630162016101600160015f015e05f0015c015b015a015a0159,0x172017201710170016f016e016d016d016c016b016b016a0169016801670166,0x1810180017f017e017d017c017b017b017a0179017801770176017501740173,0x18f05f2018d018d018c018b018a018901880187018601860185018401830182,0x19a019a019905f5019805f405f4019605f3019501940193019201910191018f,0x1a805fc05fb01a401a405fa05fa01a101a105f905f9019f05f805f705f6019c,0x60406040603060306030602060206010601060005ff01aa05fe05fd05fd05fd,0x60b060b060a060a060a06090609060906080608060806070607060606050605,0x611061106110611061006100610060f060d060e060d060d060c060c060c060b,0x1c9061906180617061706170617061606160615061506140614061406130612,0x61d061d061d01ce01ce01ce01cd061c061b01cc061b061b061a061a061a01c9,0x62706270626062506230624062306220621062106200620061f061f061e061e,0x6310630062f062f062e062d062d062c062c062c062b062a0629062906290628,0x63a063906380638063706370636063506350635063406340634063306320632,0x645064406430642064106410640063f063e063d063c063c063b063b063b063a,0x64e064e064d064d064c064c064b064b064a064a064906490648064806470646,0x65906590658065806570656065606550654065306530652065006510650064f,0x663066306620662066106600660065f065e065e065d065d065c065b065b065a,0x22102200220021f066906690668021b021b021a021a06670666066506650664,0x22b022b022b022a02290229022802270227022602260225022402230223066a,0x238023702370235066c02340233023302310230066b022f022e022d022d022c,0x671024606700244066f0242024202400240023e023d023d023b066e023a066d,0x253067a067a0679025006780678024f06770676067506740673067206720248,0x262068102600680025e025e067f025c025a025a067e02580256067d067c067b,0x26e026e0687026c026c06860686026902690267068506840265068302630682,0x277027602760276027502750274027402730689068902720688027002700270,0x28102810280027f027e027e027e027d027c027c027b027a0279027802780278,0x288028802880288028802870286028502850284028302830283028202820281,0x28b028b028a028a028a028a028a028a028a028a028a028a028a028902880288,0x68a028d028d028c028c028c028b028c028c028b028b028b028b028b028b028b,0x296068e068d068d02930293068c068c029102910291068b028f028f068a068a,0x6940694069406930693069106920691029a069006900298068f068f02960296,0x69d069d069c069b069a069a02a70699069902a5069802a3069702a106960695,0x2ba06a502b806a402b606a306a206a106a106a006a0069f069f02af069e069e,0x2ca06b006af06ae06ad02c506ac02c306ab02c106aa06aa06a906a806a706a6,0x6ba06ba02d706b902d406b806b706b606b502d002d006b406b306b202cc06b1,0x2e606bf06be02e302e202e206bd02df02df02dd02dc06bc02da06bb06bb02d8,0x2f402f302f302f102f002f002ef06c102ed02ed02ec02ec02ea02e902e906c0,0x6c306c206c202fc02fb02fa02fa02f902f902f802f702f702f602f502f502f5,0x6cd030a0309030806cc06cb06cb06ca06ca06c906c806c806c706c606c506c4,0x6d706d606d606d506d406d406d306d306d206d1031006d006cf06cf06ce06ce,0x6e206e106e106e106e006df06df06de06dd06dc06db06da06d906d906d806d8,0x6ed06ec06eb06eb06ea06ea06e906e906e806e706e606e606e506e506e406e3,0x6f706f606f506f506f406f406f306f206f206f106f106f106f006ef06ee06ee,0x7040703070307020701070006ff06ff06fe06fd06fc06fb06fa06f906f906f8,0x70d070c070b070b070a07090709070807080348034807070706070607050704,0x3540354071103540353071007100710070f070f070f070f070e070e034f034f,0x714071407140714035803580713071307120712071207120355035503550355,0x719071807180718071807180718071707170717071607160716071607160715,0x71f0364071e071e071d071d071d071d071b071b071c071b071a071907190719,0x72407230723036a036a072207220722036703670721072007200720071f071f,0x3780377037603750374037303730372037203710370036f036f0725036e036d,0x3830382038103800380037f037f037e037e037d037d037c037b037a037a0379,0x390038f038e038d038c038b038a038903890388038803870386038503840384,0x39e039d039c039b039a039a0399039803970396039503940393039303920391,0x72703ac072603aa03a903a803a703a603a503a503a403a303a203a103a0039f,0x3bb072803b903b803b703b603b503b403b303b303b303b203b203b003af03ae,0x72c03c6072b03c503c403c203c203c103c003c0072a03be03be03bd03bc0729,0x3d40731073103d103d10730072f072f03ce072e072e03cc03ca03ca03c9072d,0x73a0739073907380737073703db073607350734073403d703d7073307320732,0x7430742074207420741074007400740073f073e073d073c073c073b073b073a,0x74c074c074b074b074b074a0749074807470746074607460745074407440744,0x7540752075307520751075007500750074f074f074e074e074e074d074d074d,0x75c075b075b075b075a075a0759075907580758075707570756075607550755,0x40d040d040d040c0761076007600760075f075f075f075f075e075e075d075c,0x765076504120412041204110764076407630763076207620762040e040e040e,0x76c076b076b076a076907690769076907680768041507670766076607660766,0x7740773077307720771077107710771076f076f0770076f076e076d076c076c,0x77c077b077b077a077907790779077807780777077707770776077507750775,0x7850785078507840783078307830782078107800780077f077f077f077e077d,0x78e078d078d078c078b078b078a078a07890789078807880787078707860786,0x79907980798079707960796079507950794079307930792079207910790078f,0x45307a207a207a1045007a0079f044d079e079d079d079c079b079b079a0799,0x461045f045f045e045d045c07a6045a045907a50457045607a40455045507a3,0x46e046d046d046c046b046b046a046904680467046704660465046404630461,0x7a8047a0479047807a704760476047504740473047304720472047104700470,0x4880487048604850484048307ab0482048104800480047e07aa047d07a9047c,0x49404930493049204920491049107ae048f07ad048e048d048c07ac048a0489,0x49e049d049c049b049b049a049a0499049907b0049704970496049607af0495,0x4a804a804a704a604a604a507b104a404a404a204a204a104a104a004a0049e,0x4b004b004b004af04af04ad04ad04ad04ad04ac07b304aa04aa04a904a907b2,0x7b707b607b607b607b607b507b507b507b504b304b304b304b304b207b407b4,0x7b904ba04ba04ba04ba04ba04ba07b807b807b807b807b807b807b707b707b7,0x4be04be04be04be04bd04bd04bd04bd04bd04bd04bc04bc04bc04bc07b907b9,0x7bc04c304c304c304c304c204c207bb07ba07ba07ba07ba04bf04bf04bf04bf,0x7c107c107c107c007c007c007bf07bf07be07be07be07be04c604c607bd07bc,0x7cb07ca07c907c907c807c807c707c707c607c607c607c507c407c407c307c2,0x7d207d107d107d007cf07cf07cf07ce07ce07cd07cd07cd07cc07cc07cc07cb,0x7dc07db07da07da07d907d807d807d707d707d607d607d607d507d507d407d3,0x7e807e707e707e607e507e407e407e307e207e207e207e107e007df07de07dd,0x7f207f107f107f007ef04fc07ee07ee07ed07ec07ec07eb07ea07ea07e907e9,0x50a05090509050805070506050607f807f707f707f607f507f507f4050107f3,0x514051405130512051205110510050f050e050d050c050c050b050a]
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

def localPhase2 : Phase := ⟨73,36,1216,32⟩
def refs2 : Array ℕ := #[0xb000a0009000900080007000700060005000400040003000200020001046b,0x17001600150014001400130012001200110010000f000e000d000c000c000b,0x23002300220022002100200020001f001e001e001d001c001b001a00190018,0x2e002e07fb07fb07fa07f9002b002a00290028002800270026002500250024,0x3c003b003a00390038003800370036003500340034003300320031003107fc,0x480047004708020801004400440800080007ff07fe0040003f07fd003e003d,0x80608050805080408040803004e004e004d004d004d004c004b004a00490049,0x58080800570057005700570056005600550054005400540054080708070807,0x5d005d005d005d080b080b080b080b080b080a080908090809080908080058,0x600060080d080d080d080d080d080d080d080d080d005e005e080c005d005d,0x811081108110810080f080f080f080f080f080e006000600060006000600060,0x816081608150814081408140068006700670067006708130812081208120811,0x81e081e081e081d081c081b0070081a081a081a081a08190819081808170817,0x8280827082708260826082508240823082208210821082008200820081f081f,0x836083508340833083208310830082f082e082d082c082b082a082908290828,0x842084108410840083f083e083d083c083b083a083a08390839083808380837,0x85108510850084f084e084d084c084b084a0849084808470846084508440843,0x85e085e085d085c085b085a0859085808570856085608550854085408530852,0x86b086a0869086808670866086508640863086208620862086108600860085f,0x8790878087808770876087508740873087208710870086f086e086d086d086c,0x8850884088308830882088108810880087f087e087d087d087c087b087b087a,0x890088f088f088e088e088d088d088c088b088b088a08890888088708860885,0x89a089a08990898089708970896089608950895089408940893089208910891,0x8a508a508a408a308a308a208a108a008a0089f089e089e089d089c089b089b,0x8ae08ad08ad08ad08ac08ac08ac08ab08ab08aa08a908a808a808a708a608a6,0x8b808b808b808b708b608b608b508b508b408b308b208b108b108b008b008af,0x8c108c108c008bf08bf08be08bd08bd08bc08bc08bc08bb08bb08ba08b908b9,0x8c808c708c708c708c608c608c508c408c408c408c308c308c308c208c208c2,0x8cf08cf08cf08ce08cd08cd08cd08cc08cc08cc08cb08ca08c908c908c808c8,0x8d508d508d408d408d408d308d208d208d208d208d108d108d108d108d008cf,0x8db08db08db08da08da08da08d908d908d808d808d808d708d708d608d608d5,0x8e308e308e308e208e108e108e108e008e008df08de08dd08dd08dd08dc08dc,0x8ee08ed08ed08ec08ec08eb08ea08e908e808e808e808e708e608e608e508e4,0x8f808f808f708f608f608f508f508f408f308f208f108f108f008ef08ef08ee,0x90609050904090309020901090008ff08fe08fe08fd08fc08fc08fb08fa08f9,0x91409140913091209110910090f090e090d090c090b090a0909090809080907,0x9200920091f091e091d091c091c091c091b091a091a09190918091709160915,0x92f092e092d092c092b092a0929092909280927092609250924092309220921,0x93e093d093c093c093b093a0939093809370936093509340933093209310930,0x94b094a0949094909480947094609450945094409430942094109400940093f,0x9580957095609550954095309530952095109500950094f094f094e094d094c,0x9610961096009600960095f095e095d095d095c095c095b095a095909590959,0x968096809670967096709660966096609650965096509640964096309620962,0x970096f096f096f096e096e096e096d096c096b096a096a0969096909690968,0x977097609750975097509750974097409740973097309720972097209710970,0x97d097d097c097c097c097b097b097a097a097a097909780978097809770977,0x9830983098309820982098209810981098009800980097f097f097f097e097d,0x98d098c098b098a098a09890988098809880987098609850985098509840984,0x998099709970996099509950994099309930992099109900990098f098e098d,0x9a409a409a309a209a109a009a0099f099e099d099d099c099b099a09990998,0x9af09af09ae09ae09ad09ad09ac09ab09aa09aa09a909a809a709a709a609a5,0x20b020b020a020a020902080207020602060205020509b209b10202020209b0,0x9b509b5021409b409b302120212021102100210020f020f020e020d020d020c,0x9c209c109c109c009bf09bf09be09bd09bc09bb09ba09b909b809b709b709b6,0x9cd09cd09cd09cc09cb09cb09ca09c909c909c809c809c709c609c509c409c3,0x9da09d909d809d709d609d609d509d409d309d209d109d109d009cf09cf09ce,0x9e909e809e709e609e509e409e309e209e109e009df09de09dd09dc09dc09db,0x9f609f509f409f309f209f109f109f009ef09ee09ee09ed09ec09eb09ea09ea,0xa030a020a020a010a0009ff09fe09fd09fc09fb09fa09f909f809f709f709f6,0xa110a100a0f0a0e0a0e0a0d0a0d0a0c0a0b0a0a0a090a080a070a060a050a04,0xa1b0a1a0a1a0a1a0a190a190a180a170a170a160a150a150a140a130a130a12,0xa260a260a250a240a230a220a220a210a200a200a200a1f0a1e0a1d0a1c0a1c,0xa2b0a2b0a2b0a2b0a2b0a2a0a2a0a290a290a290a280a280a280a270a270a26,0xa2e0a2e0a2d0a2e0a2e0a2d0a2d0a2d0a2d0a2d0a2d0a2d0a2d0a2c0a2b0a2b,0xa300a300a300a2f0a2f0a2f0a2f0a2f0a2f0a2f0a2e0a2e0a2e0a2e0a2e0a2e,0xa380a370a360a360a360a350a340a340a340a330a330a320a320a310a300a30,0xa410a410a400a3f0a3f0a3d0a3e0a3d0a3c0a3b0a3b0a3a0a390a390a380a38,0xa4e0a4d0a4c0a4b0a4a0a4a0a490a480a470a470a460a450a440a430a420a41,0xa5c0a5b0a5a0a590a580a570a560a550a540a530a530a520a520a510a500a4f,0xa6b0a6a0a690a680a670a660a650a640a630a620a610a600a5f0a5e0a5e0a5d,0xa790a790a780a770a760a750a740a730a720a710a710a700a6f0a6e0a6d0a6c,0xa870a860a860a850a840a830a820a810a800a7f0a7e0a7d0a7c0a7b0a7b0a7a,0xa950a940a930a920a910a910a900a8f0a8e0a8e0a8d0a8c0a8b0a8a0a890a88,0xaa00a9f0a9f0a9e0a9d0a9c0a9b0a9a0a9a0a990a980a980a970a960a960a96,0xaab0aaa0aaa0aa90aa80aa70aa70aa60aa60aa50aa40aa40aa30aa20aa20aa1,0xab70ab60ab50ab40ab30ab30ab20ab20ab10ab00aaf0aae0aad0aad0aac0aac,0xac30ac20ac20ac10ac00abf0abe0abd0abd0abc0abc0abb0aba0aba0ab90ab8,0xacf0ace0acd0acd0acc0acc0acb0aca0ac90ac80ac70ac70ac60ac60ac50ac4,0xada0ad90ad80ad80ad70ad70ad70ad60ad60ad50ad40ad30ad20ad10ad10ad0,0xae40ae40ae30ae20ae20ae10ae00ae00adf0ade0ade0add0adc0adc0adb0ada,0xaee0aed0aec0aeb0aeb0aea0aea0ae90ae90ae80ae80ae70ae70ae70ae60ae5,0xaf50af40af40af40af40af30af20af20af10af10af10af00af00af00aef0aef,0xafa0af90af90af90af90af70af80af70af70af60af60af60af60af50af50af5,0xaff0afe0afe0afe0afe0afe0afe0afd0afd0afd0afc0afb0afb0afb0afb0afa,0xb060b040b050b040b030b030b030b030b020b020b010b010b000b000b000aff,0xb0e0b0e0b0e0b0d0b0d0b0c0b0c0b0c0b0b0b0a0b090b080b080b070b060b06,0xb190b180b180b170b160b150b150b140b140b130b120b110b110b100b0f0b0f,0xb250b240b230b220b220b210b210b200b200b1f0b1e0b1d0b1c0b1b0b1b0b1a,0xb320b310b310b300b2f0b2e0b2d0b2c0b2c0b2b0b2a0b290b280b270b260b26,0xb400b3f0b3e0b3d0b3c0b3c0b3b0b3a0b390b380b370b360b350b350b340b33,0xb4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b470b460b450b440b430b420b41,0xb5d0b5c0b5b0b5a0b590b580b570b560b550b550b550b540b530b520b510b50,0xb6a0b690b680b670b660b650b640b630b620b620b610b600b600b5f0b5e0b5e,0xb760b750b750b740b730b720b710b710b700b6f0b6f0b6e0b6d0b6c0b6b0b6b,0xb830b820b820b810b800b800b7f0b7e0b7d0b7c0b7c0b7b0b7a0b790b780b77,0xb8c0b8b0b8b0b8b0b8a0b890b890b890b880b870b860b850b850b840b840b83,0xb950b950b940b930b930b920b920b910b910b900b900b8f0b8e0b8d0b8d0b8d,0xb9d0b9c0b9c0b9b0b9b0b9a0b9a0b9a0b990b990b980b980b980b970b970b96,0xba50ba40ba40ba30ba30ba30ba20ba10ba10ba10ba00b9f0b9f0b9f0b9e0b9d,0xbac0bab0bab0baa0ba90ba90ba90ba80ba80ba80ba70ba70ba60ba60ba60ba6,0xbb30bb30bb30bb20bb20bb20bb10bb10bb00bb00bb00baf0baf0baf0bae0bad,0xbba0bb90bb90bb80bb80bb70bb70bb70bb60bb60bb60bb50bb50bb40bb40bb4,0xbc10bc10bc10bc00bc00bc00bc00bbf0bbe0bbd0bbd0bbd0bbc0bbc0bbb0bba,0xbc90bc80bc80bc70bc70bc70bc70bc60bc60bc50bc50bc40bc30bc30bc30bc2,0xbd10bd10bd10bd00bcf0bcf0bcf0bce0bce0bcd0bcd0bcc0bcc0bcc0bcb0bca,0xbde0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd30bd30bd20bd2,0xbea0be90be90be80be70be60be50be40be30be20be20be10be10be00be00bdf,0xbf50bf40bf40bf30bf20bf20bf10bf00bef0bee0bee0bed0bec0bec0beb0bea,0xc010c000bff0bfe0bfd0bfc0bfc0bfb0bfa0bfa0bf90bf80bf80bf70bf70bf6,0xc0e0c0d0c0d0c0c0c0b0c0b0c0a0c090c080c070c070c060c050c040c030c02,0xc1b0c1a0c190c180c170c160c160c150c140c130c130c120c120c110c100c0f,0xc2b0c2a0c290c280c270c260c250c240c230c220c210c200c1f0c1e0c1d0c1c,0xc360c350c350c340c340c330c330c320c310c300c300c2f0c2e0c2d0c2d0c2c,0xc400c3f0c3e0c3d0c3d0c3c0c3c0c3b0c3b0c3a0c390c390c380c380c370c37,0xc4a0c4a0c490c490c480c470c470c460c460c450c440c430c430c420c420c41,0xc530c530c520c510c510c500c500c500c4f0c4e0c4e0c4d0c4c0c4b0c4b0c4b,0xc590c580c580c580c580c570c570c570c570c560c560c560c550c540c540c54,0xc5b0c5b0c5b0c5b0c5b0c5b0c5b0c5a0c5a0c5a0c5a0c5a0c5a0c590c590c59,0xc620c610c610c600c600c5f0c5f0c5d0c5d0c5e0c5d0c5d0c5d0c5d0c5c0c5b,0xc670c670c670c660c660c660c650c640c640c630c630c630c630c610c610c62,0xc6e0c6e0c6e0c6d0c6d0c6d0c6c0c6c0c6b0c6a0c6a0c6a0c690c690c680c67,0xc780c770c760c750c740c740c730c730c720c720c720c710c710c710c700c6f,0xc7f04da0c7e0c7d0c7c0c7c0c7c0c7b0c7b0c7a0c7a0c7a0c790c790c790c78,0x4e60c8304e404e404e304e204e204e104e104e004df0c820c8104dd04dc0c80,0xc8c0c8b0c8a0c890c890c880c880c870c860c850c8504eb04ea04ea0c8404e7,0xc9804fe0c970c960c950c940c930c930c920c910c900c8f0c8e0c8e0c8d0c8d,0x50a050905090508050705060506050505040504050305020502050105010c99,0x46b00000c9c0c9c0c9b0c9a0c9a05110510050e050e050d050c050c050b050a]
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

def localPhase3 : Phase := ⟨73,36,1248,32⟩
def refs3 : Array ℕ := #[0xca70ca60ca50ca50ca40ca30ca30ca20ca10ca00ca00c9f0c9e0c9e0c9d0000,0xcb20cb10cb10cb00cb00caf0cae0cae0cad0cac0cab0caa0ca90ca80ca80ca7,0xcbe0cbe0cbd0cbd0cbc0cbb0cbb0cba0cb90cb90cb80cb70cb60cb50cb40cb3,0xcca0cca0cc90cc90cc80cc70cc70cc60cc50cc40cc40cc30cc20cc10cc00cbf,0xcd40cd30cd20cd10cd00cd00ccf0cce0b8c0b8b0b8b0ccd0b890ccc0ccc0ccb,0xce00cdf0cde0cdd0cdc0cdb0cdb0cda0cda0cd90cd80cd80cd70cd60cd60cd5,0xcea0ce90ce90ce80ce80ce70ce70ce70ce60ce60ce60ce50ce40ce30ce20ce1,0xcf20cf20cf10cf10cf10cf10cf00cf00cef0cee0cee0ced0ced0cec0ceb0ceb,0xcf60cf60cf60cf60cf50cf50cf50cf50cf50cf40cf30cf30cf30cf30cf20cf2,0xcf90cf90cf80cf80cf80cf80cf70cf70cf70cf70cf70cf70cf70cf60cf60cf6,0xcfd0cfd0cfd0cfc0cfb0cfb0cfa0cfa0cfa0cf90cf90cf90cf90cf90cf90cf9,0xd040d040d030d010d010d020d010d000d000d000d000cff0cfe0cfe0cfe0cfd,0xd0d0d0d0d0d0d0c0d0b0d0a0d090d080d080d080d080d070d070d060d050d05,0xd170d160d160d150d150d140d130d120d110d100d100d0f0d0f0d0f0d0e0d0e,0xd250d240d230d220d210d200d1f0d1e0d1d0d1c0d1b0d1a0d190d180d180d17,0xd310d300d300d2f0d2e0d2d0d2c0d2b0d2a0d290d290d280d280d270d270d26,0xd400d400d3f0d3e0d3d0d3c0d3b0d3a0d390d380d370d360d350d340d330d32,0xd4d0d4d0d4c0d4b0d4a0d490d490d480d470d460d450d440d430d430d420d41,0xd5a0d590d580d570d560d550d550d540d530d520d510d510d500d4f0d4f0d4e,0xd670d660d660d650d640d630d620d620d610d600d600d5f0d5e0d5d0d5c0d5b,0xd740d730d720d720d710d700d700d6f0d6e0d6d0d6c0d6c0d6b0d6a0d690d68,0xd7e0d7d0d7d0d7c0d7c0d7b0d7a0d790d780d780d770d770d760d750d750d74,0xd880d880d870d860d850d850d840ac90d830d820d810d810d800d7f0d7f0d7f,0xd910d910d900d900d900d8f0d8f0d8e0d8e0d8d0d8c0d8c0d8b0d8a0d890d89,0xd9a0d990d980d980d970d970d970d960d960d950d950d940d940d930d920d92,0xda30da30da30da20da10da10da00da00d9f0d9e0d9e0d9d0d9d0d9c0d9c0d9b,0xdac0dac0dac0dab0dab0daa0da90da90da80da80da70da60da60da50da40da4,0xdb40db30db20db20db10db10db10db00db00db00daf0daf0daf0dae0dad0dad,0xdbb0dbb0dbb0dba0db90db90db80db70db70db70db70db60db50db50db40db4,0xdc00dc00dbf0dbf0dbf0dbe0dbd0dbd0dbd0dbd0dbc0dbc0dbc0dbc0dbc0dbb,0xdc80dc80dc80dc70dc70dc60dc50dc50dc40dc40dc40dc30dc30dc20dc10dc0,0xdd00dd00dd00dcf0dce0dce0dce0dcd0dcd0dcc0dcb0dca0dca0dca0dc90dc9,0xddb0dda0dd90dd80dd80dd70dd70dd60dd50dd50dd50dd40dd30dd30dd20dd1,0xde50de50de40de30de30de20de20de10de00ddf0dde0dde0ddd0ddc0ddc0ddb,0xdf30df20df10df00def0dee0ded0dec0deb0deb0dea0de90de90de80de70de6,0xdff0dff0dfe0dfd0dfc0dfb0dfa0dfa0df90df80df80df70df60df50df50df4,0xe0b0e0b0e0a0e090e080e070e070e070e060e050e050e040e030e020e010e00,0xe1a0e190e180e170e160e150e140e140e130e120e110e100e0f0e0e0e0d0e0c,0xe290e280e270e270e260e250e240e230e220e210e200e1f0e1e0e1d0e1c0e1b,0xe360e350e340e340e330e320e310e300e300e2f0e2e0e2d0e2c0e2b0e2b0e2a,0xe410a050a060e400e3f0e3e0e3e0e3d0e3c0e3b0e3b0e3a0e3a0e390e380e37,0xe4a0e4a0e490e490e490e480e480e470e470e460e450e440e430e420e420e42,0xe510e510e500e500e500e4f0e4f0e4f0e4e0e4e0e4e0e4d0e4d0e4c0e4b0e4b,0xe570e560e560e560e550e550e550e550e540e540e530e530e520e520e520e51,0xe5e0e5d0e5c0e5c0e5c0e5c0e5b0e5b0e5b0e5a0e5a0e590e590e590e580e57,0xe650e640e630e630e630e620e620e610e610e610e600e5f0e5f0e5f0e5e0e5e,0xe6a0e6a0e6a0e690e690e690e680e680e670e670e670e660e660e660e660e65,0xe730e720e720e710e710e700e6f0e6f0e6f0e6e0e6e0e6d0e6d0e6c0e6b0e6b,0xe7c0e7b0e7b0e7a0e790e790e790e780e780e770e760e750e750e740e730e73,0x9a409a409a309a209a109a009a0099f099e099d099d0e7e099a099a0e7d0e7c,0x1ff01ff09ae01fe01fd09ad09ac09ab09aa09aa09a909a809a709a709a609a5,0xe870e860e850e850e840e830e820e810e810e800e7f02040203020102010200,0xe930e930e920e920e910e900e8f0e8e0e8d0e8d0e8c0e8c0e8b0e8a0e890e88,0xea10ea00e9f0e9e0e9d0e9d0e9c0e9b0e9a0e990e980e970e960e950e950e94,0xeab0eab0eab0eaa0ea90ea90ea80ea70ea70ea60ea60ea50ea40ea30ea30ea2,0xeb90eb80eb70eb60eb50eb50eb40eb30eb20eb10eb00eb00eaf0eae0ead0eac,0xec80ec70ec60ec50ec40ec30ec20ec10ec00ebf0ebe0ebd0ebc0ebb0ebb0eba,0xed50ed40ed30ed20ed10ed00ed00ecf0ece0ecd0ecd0ecc0ecb0eca0ec90ec9,0xee20ee10ee10ee00edf0ede0edd0edc0edb0eda0ed90ed80ed70ed60ed60ed5,0xeee0eed0eec0eeb0eeb0eea0eea0ee90ee80ee70ee60ee50ee4095609570ee3,0xef80ef70ef70ef70ef60ef60ef50ef40ef40ef30ef20ef20ef10ef00ef00eef,0xf030f030f020f010f000eff0eff0efe0efd0efd0efd0efc0efb0efa0ef90ef9,0xa300a300a300a300a300f070f070f060f060f060f050f050f050f040f040f03,0xf090f090f080f080f080f080f080f080f080f080f080f080f080a310a300a30,0xf0b0f0b0f0b0f0a0f0a0f0a0f090f0a0f0a0f090f090f090f090f090f090f09,0xf130f120f110f110f110f100f0f0f0f0f0f0f0e0f0e0f0d0f0d0f0c0f0b0f0b,0xf1c0f1c0f1b0f1a0f1a0f190f180f180f170f160f160f150f140f140f130f13,0xf280f270f260f250f240f240f230f220f210f210f200f1f0f1e0f1d0f1d0f1c,0xf360f350f340f330f320f310f300f2f0f2e0f2d0f2d0f2c0f2c0f2b0f2a0f29,0xf440f430f430f420f410f400f3f0f3e0f3d0f3c0f3b0f3a0f390f380f380f37,0xf510f510f500f4f0f4e0f4d0f4d0f4c0f4b0f4a0f4a0f490f480f470f460f45,0xf5e0f5d0f5d0f5c0f5b0f5a0f590f580f570f560f560f550f540f530f530f52,0xf6c0f6b0f6a0f690f680f680f670f660f650f650f640f630f620f610f600f5f,0xf780f770f760f750f740f730f730f720f720f710f700f700f6f0f6e0f6d0f6d,0xf840f830f830f820f810f800f7f0f7e0f7e0f7d0f7c0f7c0f7b0f7a0f7a0f79,0xf900f8f0f8f0f8e0f8d0f8d0f8c0f8b0f8a0f890f880f870f860f860f850f85,0xf9d0f9c0f9c0f9b0f9a0f990f990f980f980f970f960f950f940f930f920f91,0xfa70fa60fa50fa50fa40fa40fa3089708960fa20fa10fa10fa00fa00f9f0f9e,0xfb30fb20fb10fb00faf0fae0fae0fad0fad0fac0fac0fab0faa0fa90fa90fa8,0xfbb0fbb0fbb0fba0fba0fb90fb80fb80fb70fb60fb60fb50fb40fb40fb40fb3,0xfc50fc40fc40fc30fc30fc20fc10fc00fc00fbf0fbf0fbe0fbe0fbe0fbd0fbc,0xfcc0fcb0fcb0fcb0fcb0fca0fca0fca0fc90fc90fc80fc70fc70fc70fc60fc6,0xfd10fd00fd00fd00fd00fcf0fcf0fcf0fcf0fce0fcd0fcd0fcd0fcc0fcc0fcc,0xfd70fd60fd60fd60fd60fd60fd60fd50fd50fd50fd40fd30fd30fd20fd20fd1,0xfdf0fdd0fde0fdd0fdc0fdc0fdc0fdc0fda0fda0fdb0fda0fd90fd80fd80fd7,0xfe70fe70fe70fe60fe60fe50fe50fe50fe40fe30fe20fe10fe10fe00fdf0fdf,0xff20ff10ff10ff00fef0fee0fee0fed0fed0fec0feb0fea0fea0fe90fe80fe8,0xffe0ffd0ffc0ffb0ffb0ffa0ffa0ff90ff90ff80ff70ff60ff50ff40ff40ff3,0x100b100a100a100910081007100610051005100410031002100110000fff0fff,0x10191018101710161015101510141013101210111010100f100e100e100d100c,0x1028102710261025102410231022102110201020101f101e101d101c101b101a,0x1036103510341033103210311030102f102e102e102e102d102c102b102a1029,0x10431042104210411040103f103e103d103c103c103b103a103a103910381037,0x1050104f104f104e104d104c104b104b104a1049104810471046104510441044,0x105e105d105c105b105a10591058105710561055105510541053105210511051,0x35003400340034106300320032003210621061106110601060105f105f105e,0x106c106c106b106b106b106a106a106910691068106710661065106410641064,0x1074107310731072107210711071107110701070106f106f106f106e106e106d,0x107c107b107b107a107a107a1079107810781078107710761076107610751074,0x10820bac0bac1081108010801080107f107f107f107e107e107d107d107d107d,0x108810881088108710871087108610861085108510851084108410840bad1083,0x108e0bba0bba108d108d108c108c108c108b108b108b108a108a108910891089,0x109410941094109310931093109310921091109010901090108f108f0bbc108e,0xbc90bc90bc9109a109a109a109a109910991098109810971096109610961095,0x109d0bd10bd1109c109b0bcf0bcf0bce0bce0bcd0bcd0bcc0bcc0bcc0bca0bca,0x10aa10aa10a910a810a710a610a510a410a310a210a110a0109f109f0bd2109e,0xbea10b210b20be80be70be710b110b010af10ae10ae10ad10ad10ac10ac10ab,0xbf50bf40bf40bf30bf20bf20bf10bf00bef0bee0bee0bed0bec0bec10b30bea,0x10b40c000bff0bfe0bfd0bfc0bfc0bfb0bfa0bfa0bf90bf80bf80bf70bf70bf6,0x10bd10bc10bc10bb10ba10ba0c0a10b910b80c070c0710b710b60c040c0310b5,0xc1b10c910c810c710c610c510c510c410c310c210c210c110c110c010bf10be,0xc2b0c2a0c290c280c270c260c240c240c2310cb10ca0c200c1f0c1f0c1c0c1c,0xc360c350c350c340c340c330c330c320c310c300c300c2f0c2e0c2d0c2d0c2c,0xc400c3f0c3e0c3d0c3d0c3c0c3c0c3b0c3b0c3a0c390c390c380c380c370c37,0xc4a0c4a0c490c490c480c470c470c460c460c450c440c430c430c420c420c41,0xc530c530c520c510c510c500c500c500c4f0c4e0c4e0c4d0c4c0c4b0c4b0c4b,0xc5910ce10ce0c580c5810cd10cd0c570c5710cc0c560c560c550c540c540c54,0x10d110d110d110d110d110d110d110d010d010d010d010d010d010cf10cf0c59,0xc610c610c610c5f0c5f0c5f0c5f0c5e0c5e0c5e0c5e0c5e0c5e0c5e10d210d1,0xc670c670c670c660c660c660c650c640c640c630c630c630c630c610c610c61,0xc6e04c90c6e0c6d0c6d0c6d0c6c0c6c0c6b0c6a0c6a0c6a0c690c690c680c67,0x4d304d204d104d004cf04cf04ce04ce04cd04cd04cd0c710c7104cc04cb0c6f,0x4da04da04d904d804d704d704d704d604d604d504d504d504d404d404d404d3,0x4e604e504e404e404e304e204e204e104e104e004df04df04de04dd04dc04db,0x4f304f204f104f004f004ef04ef04ee04ed04ec04ec10d304e904e904e804e7,0x4ff10d404fe04fd04fc04fb04fa04fa04f904f804f704f604f504f504f404f4,0x10de10dd10dd10dc10db10da10da10d910d810d810d710d610d610d510d50500,0x10e40514051405130512051210e310e2050f050f10e110e010e010df10de]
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

def localPhase4 : Phase := ⟨109,37,1216,32⟩
def refs4 : Array ℕ := #[0x516000a0009000900080515051500060005000400040003000200020001046b,0x51d051c051b051a00140519051805180011001000100517000d000c000c0516,0x5260526052505250524052305230522052105210520001d051f001a001a051e,0x531053110e810e710e610e5052d052d052c052b052a05290027052805280527,0x53a053a05390539053805380538053705370536053605350534053400321062,0x54405430543054305400540080110ec10eb10ea10ea0041053c10e9053b053b,0x80710ee10ee10ee080510ed0549054905480547054705470546054605450544,0x5908090550054f054f054f054f0057054e054e00550055005510ef10ef10ef,0x5e005e005d005d005d005d005d005d005d080a080a080a080a080a08090059,0x553055310f010f010f010f0080d080d080d080d080d005e005e080d005e005e,0x81108110811080f080f080f080f080f080f080e006000600060055300600553,0x816081608160814081408140068006700670067006708130812081208120811,0x10f210f2081e081d081d081b007010f1081a081a081a08190819081808180817,0x82810f810f810f710f7082510f60823082310f5082110f40820082010f3081f,0x836083610ff10fe10fd083110fc082f082f082d082d10fb082b10fa082910f9,0x11070841084111060840083e083d110511041103083a11020839110111011100,0x110c08510850110b084e110a084c1109084a084a110808470847084508450843,0x85e085e085d085c085c085a0859110e0857110d085608550854085408530852,0x86b086a0869086808670866110f08640863086208620862086108600860085f,0x879111411140876087608750874111311120871087011111110086d086d086b,0x111e111d111c111c111b111a111a087f087f1119111811181117111611161115,0x11291128112811271127112611261125112411241123112211211120111f111e,0x1132113211311130112f112f112e112e0fa10fa1112d112d112c112b112a112a,0x113d113d113c113b113b113a1139113811381137113611361135113411331133,0x1148114811481147114611461145114411431142114111411140113f113f113e,0x11501150114f114f114e114e114e114d114c114c114b114b114a114911491149,0x8c408c31156115611551154115411531153115308be08be08bd115211511150,0x11591159115908c908c908c911581158115711571157115708c508c508c508c4,0x115e115e115e115e115d115d115d115d115c115c115b115b115a115a115a1159,0x116511651164116411631163116211621162116211611161116111611160115f,0x116b116b116b116a116a116a1169116911681168116711661166116611661165,0x1175117411741173117211721172117111711170116f116e116d116d116c116c,0x117e08ed117d117c117c08eb08ea117b117a117a117a11791178117811771176,0x8f808f8118208f608f61181118108f408f208f208f11180117f08ef08ef117e,0x90509050904090309020900090008ff08fe08fe118508fc118408fb08fa1183,0x91411870913091209110910090f090e090d090c1186090a0909090809080907,0x9200920091f091e091d091c091c091c091b091a091a09190918091709160915,0x92f092e092d092c092b092a0929092909280927092609250924092309220921,0x93e1188093c093c093b093a0939093809370936093509340933093209310930,0x94a094a0949118c0948118b118a09451189094409430942094109400940093e,0x9581193119209540954119111910951095111901190094f118f118e118d094c,0x119b119b119a119a119a119911981197119711961196095a1195119411941194,0x11a211a211a111a111a111a011a011a0119f119f119f119e119e119d119c119c,0x11a811a811a811a811a711a711a711a611a411a511a411a411a311a311a311a2,0x97911b011af11ae11ae11ae11ae11ad11ad11ac11ac11ab11ab11ab11aa11a9,0x11b311b311b3097e097e097e097d097d097c097c11b211b211b111b111b10979,0x11bc11bc11bb11bb11ba11ba11b911b811b711b711b611b611b511b511b411b4,0x11c611c511c411c411c311c211c211c111c111c111c011bf11be11be11be11bd,0x11cf11ce11cd11cd11cc11cc11cb11ca11ca11ca11c911c911c911c811c811c7,0x11da11da11d911d811d711d711d611d511d411d311d311d211d011d111d011cf,0x11e211e211e111e111e011e011df11df11de11de11dd11dd11dc11dc11db11db,0x659065906580658065706560656065506540653065311e406510651065111e3,0x11e711e7066211e611e506600660065f065e065e065d065d065c065b065b065a,0x9c209c109c109c011ed11ed11ec09bc09bc09bb09ba11eb11ea11e911e911e8,0x9cd09cd09cd09cc09cb09cb09ca09c909c909c809c809c709c609c509c411ee,0x9da09d911f109d711f009d609d509d509d309d211ef09d109d009cf09cf09ce,0x11f609e809e809e611f509e411f409e209e209e009df09df09dd11f309dc11f2,0x9f6120011ff11fe09f211fd11fd09f111fc11fb11fb11fa11f911f811f709ea,0xa0412080a0212070a000a001206120509fc1204120309fa09f8120212021201,0xa110a11120d0a0f0a0f120c120c0a0c0a0c0a0a0a0a120b0a08120a0a051209,0xa1b0a1a0a1a0a1a0a190a190a180a180a171210120f0a15120e0a130a130a13,0xa260a260a250a240a230a220a220a210a200a200a200a1f0a1e0a1d0a1c0a1c,0xa2b0a2b0a2b0a2b0a2b0a2a0a2a0a290a290a290a280a280a280a270a270a26,0xa2e0a2e0a2d0a2e0a2e0a2d0a2d0a2d0a2d0a2d0a2d0a2d0a2d0a2c0a2b0a2b,0x12110a300a300a2f0a2f0a2f0a2f0a2f0a2f0a2f0a2e0a2e0a2e0a2e0a2e0a2e,0xa391215121412140a360a36121312130a340a340a3412120a320a3212111211,0x121b121b121b121a121a1218121912180a3d121712170a3b121612160a390a39,0x1224122412231222122112210a4a122012200a48121f0a46121e0a44121d121c,0xa5d122c0a5b122b0a59122a12291228122812271227122612260a5212251225,0xa6c12381237123612350a6712340a6512330a63123212311230122f122e122d,0x124212420a7912410a761240123f123e123d0a720a72123c123b123a0a6e1239,0xa87124612460a850a840a8412450a810a810a7f0a7e12440a7c124312430a7a,0xa950a94124a0a920a910a910a9012490a8e0a8e0a8d0a8d0a8b0a8a12481247,0x124c124b124b0a9e0a9d0a9c0a9b0a9a0a9a0a990a980a980a970a960a960a96,0x12550aaa0aaa0aa912541253125312521252125112501250124f124e124e124d,0x1260125f125e125d125c125c125b125b125a12590ab012581257125712561256,0x126b126a126a126a126912681267126612651264126412631262126212611261,0x1277127612751275127412741273127212711270126f126f126e126e126d126c,0x12811280127f127f127e127e127e127d127d127b127c127b127a127912781278,0x128f128e128d128c128b128a1289128912881287128712861285128412831282,0x12961294129512940aee12931293129212920aea0aea1291129012901290128f,0xaf60af60af60af60af50af5129912991298129812981298129712970af10af1,0x129c129c129c129c0afa0afa129b0afa0af9129a129a129a0af80af80af80af8,0x12a112a012a012a012a012a012a0129f129f129f129e129e129e129e129e129d,0x12a60b0512a512a512a412a412a412a412a312a312a212a212a112a112a112a1,0x12ab12ab12ab0b0d0b0d12aa12aa12aa0b0a0b0a12a912a812a812a712a612a6,0xb190b180b180b170b160b150b150b140b140b130b120b110b1112ac0b0f0b0f,0xb250b240b230b220b220b210b210b200b200b1f0b1e0b1d0b1c0b1b0b1b0b1a,0xb320b310b310b300b2f0b2e0b2d0b2c0b2c0b2b0b2a0b290b280b270b260b26,0xb400b3f0b3e0b3d0b3c0b3c0b3b0b3a0b390b380b370b360b350b350b340b33,0x12ad0b4e0b4e0b4c0b4b0b4a0b490b480b470b470b460b450b440b430b420b41,0xb5d0b5b0b5b0b5a0b590b580b570b560b550b550b550b540b540b520b510b50,0x12b10b6912b00b670b660b640b640b630b620b6212af0b600b600b5f0b5e12ae,0xb7612b612b60b730b7312b512b412b40b7012b312b30b6e0b6c0b6c0b6b12b2,0x12c012bf12bf12be12bd12bd0b7e12bc12bb12ba12ba0b7a0b7a12b912b812b7,0x12c812c712c712c712c60ccc0ccc0ccc12c512c412c312c212c212c112c112c0,0x12d112d112d012cf12cf12ce12ce12cd12cc12cb12cb12cb12ca12c912c912c9,0x12d812d712d712d712d612d512d512d512d412d412d312d312d312d212d212d2,0x12e012df12df12df12de12de12dd12dd12dc12dc12db12db12da12da12d912d9,0xbb012e612e612e512e412e312e312e312e212e212e212e212e112e112e112e0,0x12e812e80bb50bb50bb50bb40bb40bb40bb30bb30bb20bb20bb20bb112e70bb1,0x12ef12ee12ee12ed12ec12ec12ec12ec12eb12eb0bb812ea12e912e912e912e9,0x12f612f512f512f412f312f312f312f312f212f212f212f212f112f112f012ef,0x12fe12fd12fd12fc12fb12fb12fb12fa12fa12f912f912f912f812f712f712f7,0x13071307130713061305130513051304130313021302130113011301130012ff,0x130f130f130f130e130d130d130c130c130b130b130a130a1309130913081308,0x131b131a131a1319131813171316131613151314131413131313131213111310,0xbf51324132413230bf2132213210bef1320131f131f131e131d131d131c131b,0xc010bff0bff0bfe0bfd0bfc13280bfb0bfa13270bf90bf813260bf70bf71325,0xc0e0c0d0c0d0c0c0c0b0c0b0c0a0c090c080c070c070c060c050c040c030c01,0x132a0c1a0c190c1813290c160c160c150c140c130c130c120c120c110c100c10,0xc2b0c2a0c290c280c270c26132d0c240c230c220c220c20132c0c1e132b0c1c,0xc360c350c350c340c340c330c3313300c31132f0c300c2f0c2e132e0c2d0c2c,0xc400c3f0c3e0c3d0c3d0c3c0c3c0c3b0c3b13320c390c390c380c3813310c37,0xc4a0c4a0c490c480c480c4713330c460c460c440c440c430c430c420c420c40,0xc520c520c520c510c510c4f0c4f0c4f0c4f0c4e13350c4c0c4c0c4b0c4b1334,0x1339133813381338133813371337133713370c550c550c550c550c5413361336,0x133b0c5c0c5c0c5c0c5c0c5c0c5c133a133a133a133a133a133a133913391339,0x133c0c630c63133c0c620c610c610c620c620c610c600c600c600c60133b133b,0x13400c680c680c680c680c670c67133f133e133e133e133e0c640c640c64133d,0x1345134513451344134413441343134313421342134213420c6b0c6b13411340,0x134f134e134d134d134c134c134b134b134a134a134a13491348134813471346,0x135607d11355135413531353135313521352135113511351135013501350134f,0x7dc07da07da07da07d907d807d807d707d707d607d61359135807d507d41357,0x136113601360135f135e135d135d135c135b135b135b07e107e0135a07dd07dd,0x136b07f1136a136913680c951367136713661365136513641363136313621362,0x50a05090509050805070506050607f807f707f707f607f507f507f40501136c,0x46b00000c9c0c9c0c9b0c9a0c9a05110510050e050e050d050c050c050b050a]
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

def localPhase5 : Phase := ⟨109,37,1248,32⟩
def refs5 : Array ℕ := #[0x136e0ca60ca50ca50ca4136d136d0ca20ca10ca00ca00c9f0c9e0c9e0c9d0000,0x13741373137313720cb01371137013700cad0cac0cac136f0ca90ca80ca8136e,0x137d137d137c137c137b137a137a13791378137813770cb813760cb50cb51375,0x12c412c413881387138613851385138513841383138213810cc31380137f137e,0x13901390138f138f138e138e138d138c138c138b138b138a138913890b890b88,0x1399139813971397139613960cdc13951394139313930cd91392139113911391,0xceb13a013a013a00ce9139f139e139e139d139c139c139c139b139b139a1399,0xcf30cf313a613a513a513a513a50cf113a413a40cef13a313a313a213a113a1,0xcf70cf70cf60cf60cf60cf60cf60cf60cf60cf413a713a713a713a70cf30cf3,0x13a913a913a813a813a813a80cf70cf70cf70cf70cf70cf70cf70cf70cf70cf7,0xcfd0cfd0cfd0cfb0cfb0cfb0cfa0cfa0cfa0cf90cf90cf90cf913a90cf913a9,0xd040d040d040d010d010d020d010d000d000d000d000cff0cfe0cfe0cfe0cfd,0x13ab13ab0d0d0d0c0d0c0d0a0d0913aa0d080d080d080d070d070d060d060d05,0xd1713b113b113b013b00d1413af0d120d1213ae0d1013ad0d0f0d0f13ac0d0e,0xd250d2513b813b713b60d2013b50d1e0d1e0d1c0d1c13b40d1a13b30d1813b2,0x13c00d300d3013bf0d2f0d2d0d2c13be13bd13bc0d2913bb0d2813ba13ba13b9,0x13c40d400d3f0d3f0d3d13c30d3b13c20d390d3913c10d360d360d340d340d32,0xd4d0d4d0d4c0d4b0d4b0d490d4913c60d4713c50d450d440d430d430d420d41,0xd5a0d590d580d570d560d5513c70d540d530d520d510d510d500d4f0d4f0d4e,0xd6713cc13cc0d640d640d630d6213cb13ca0d600d6013c913c80d5d0d5c0d5a,0x13d713d613d513d513d413d313d30d6e0d6e13d213d113d113d013cf13ce13cd,0x13e113e013e013df13df13de13dd13dc13db13db13da13da13d913d813d813d7,0x13eb13eb13ea13e913e813e813e713e613e50ac713e413e413e313e213e213e2,0x13f513f513f413f413f413f313f213f113f113f013ef13ef13ee13ed13ec13ec,0x14011401140013ff13fe13fe13fd13fc13fb13fa13fa13fa13f913f813f713f6,0x140814080da50da5140714071406140514041404140314030d9f140214021402,0x140f140e140e140e0dad140d140d140c140c140c140b140b140a140914091408,0x141414141413141214121412141114110db20db20db20db20db10db11410140f,0x1419141914191419141814181417141714161416141614161415141514151414,0x141f141f141e141e141d141d141c141c141c141c141b141b141b141b141b141a,0x142714271427142614261425142414241423142314221421142114211420141f,0x143114301430142f142e142e142e142d142d142c142b142a1429142914281428,0x143a0dda1439143814380dd70dd7143714361436143614351434143414331432,0xde50de5143f0de30de3143e143e0de1143d0ddf0dde143c143b0ddc0ddc143a,0xdf20df20df10df00def0ded0ded0dec0deb0deb14420de914410de80de71440,0xdff14440dfe0dfd0dfc0dfb0dfa0dfa0df90df814430df70df60df50df50df4,0xe0b0e0b0e0a0e090e080e070e070e070e060e050e050e040e030e020e010e00,0xe1a0e190e180e170e160e150e140e140e130e120e110e100e0f0e0e0e0d0e0c,0xe2914450e270e270e260e250e240e230e220e210e200e1f0e1e0e1d0e1c0e1b,0xe350e350e3414490e33144814470e3014460e2f0e2e0e2d0e2c0e2b0e2b0e29,0xe411450144f0e3f0e3f144e144e0e3c0e3c144d144d0e3a144c144b144a0e37,0x145814581457145714571456145614551455145414530e431452145114511451,0x145f145f145e145e145e145d145d145d145c145c145c145b145b145a14591459,0x146414641464146414631463146314631462146214611461146014601460145f,0xe60146c146c146b146b146b146a146914691468146814671467146714661465,0x14700e671470146f146f146f0e650e650e630e63146e146e146d146d146d0e60,0x1479147914781478147714771476147514741474147314731472147214721471,0x14831482148114811480147f147f147e147e147e0e70147d147b147c147b147a,0x148a148914881488148714871487148614861486148514851485148414841484,0x11da11da11d911d811d711d711d611d511d411d311d311d311d111d111d1148a,0x64e064e11e1064d064c11e011df11df11de11de11dd11dd11dc11dc11db11db,0x14931492149114911490148f148f148e148d148c148b0652065006500650064f,0x149f149f149e149e149d149c149b149a14991499149814981497149614951494,0xea10ea00e9f0e9e14a514a514a40e9a0e9a0e990e9814a314a214a114a114a0,0xeab0eab0eab0eaa0ea90ea90ea80ea70ea70ea60ea60ea50ea40ea30ea314a6,0xeb90eb814a90eb614a80eb50eb40eb40eb20eb114a70eb00eaf0eae0ead0eac,0x14ae0ec70ec70ec514ad0ec314ac0ec10ec10ebf0ebe0ebe0ebc14ab0ebb14aa,0xed514b814b714b60ed114b514b50ed014b414b314b314b214b114b014af0ec9,0xee314be0ee114bd0edf0edf14bc0edd0edb0edb14bb0ed90ed714ba14ba14b9,0xeee0eee14c414c314c314c214c20ee90ee90ee70ee714c10ee514c0095714bf,0xef80ef70ef70ef70ef60ef60ef50ef50ef414c714c60ef214c50ef00ef00ef0,0xf030f030f020f010f000eff0eff0efe0efd0efd0efd0efc0efb0efa0ef90ef9,0xa300a300a300a300a300f070f070f060f060f060f050f050f050f040f040f03,0xf090f090f080f080f080f080f080f080f080f080f080f080f080a310a300a30,0x14c80f0b0f0b0f0a0f0a0f0a0f090f0a0f0a0f090f090f090f090f090f090f09,0xf1414cc14cb14cb0f110f1114ca14ca0f0f0f0f0f0f14c90f0d0f0d14c814c8,0x14d214d214d214d114d114d014cf14cf0f1814ce14ce0f1614cd14cd0f140f14,0x14dc14dc14db14da14d914d90f2414d814d80f2214d714d614d514d414d414d3,0xf3714e40f3514e30f3314e214e114e014e014df14df14de14de0f2c14dd14dd,0xf4514ee14ee14ed14ec0f4114eb0f3f14ea0f3d14e914e914e814e714e614e5,0x14f914f914f814f70f4e14f614f614f514f40f4b0f4b14f314f214f114f014ef,0xf5e14fd14fd0f5c0f5b0f5b14fc0f580f580f560f5614fb0f5414fa14fa0f52,0xf6c0f6b0f6b0f690f680f680f6714ff0f650f650f640f640f620f610f6114fe,0x1502150115000f750f740f730f730f720f720f710f700f700f6f0f6e0f6d0f6d,0x150c0f830f830f82150b150a1509150815081507150615061505150415041503,0x15171516151615151514151415131512151115100f89150f150e150e150d150d,0x1523152215221522152115201520151f151e151d151c151b151a151915181518,0x152e152d152c152c152b152b152a152a15291528152715271526152615251524,0x15391538153715361535153415341533153315321532153215311530152f152f,0x15451544154415431542154115401540153f153e153e153d153c153b153b153a,0x154c154b154b154b0fc5154a1549154815480fc10fc115471546154615461545,0xfcd0fcd0fcd0fcd0fcc0fcc0fcc0fcc154f154f154e154e154d154d0fc80fc8,0x15521552155215520fd10fd10fd10fd10fd00fd0155115511550155015501550,0x1557155615561556155615561556155515551555155415551555155415541553,0x155d0fde155c155c155b155b155b155b15591559155a15591558155715571557,0x1562156215620fe60fe61561156115610fe30fe31560155f155f155e155d155d,0xff20ff10ff10ff00fef0fee0fee0fed0fed0fec0feb0fea0fea15630fe80fe8,0xffe0ffd0ffc0ffb0ffb0ffa0ffa0ff90ff90ff80ff70ff60ff50ff40ff40ff3,0x100b100a100a100910081007100610051005100410031002100110000fff0fff,0x10191018101710161015101510141013101210111010100f100e100e100d100c,0x1565102715641025102410231022102110201020101f101e101d101c101b101a,0x1036103410341033103210311030102f102e102e102e102d102d102b102a1029,0x15691042156810411040103e103e103d103c103c1567103a103a103910381566,0x1050156f156f104d104d156e156d156d104a156c156b1047104510451044156a,0x157a157915781577157615751057157415731572157210531053157115701570,0x157f157e157e157e157d003100310031157c0531053110e810e8157b157b157a,0x1588158815871587158715861586158515841583158215821581158015801580,0x158f158e158e158e158d158c158c158c158b158b158a158a158a158915891589,0x1598159715971597159615961595159515941594159315931592159215911590,0x10850bb00bb00baf159c159b159b159b159a159a159a159a1599159915991598,0x159d159d108a108a108a1089108910891088108810871087108710860bb11086,0x15a415a315a315a215a115a115a115a115a015a0108d159f159e159e159e159e,0x15aa15a915a915a815a715a715a715a715a615a615a615a615a515a512ef15a4,0x12fe12fe12fe15b015af15af15af15ae15ae15ad15ad15ad15ac15ab15ab15ab,0x15b41307130715b315b213051305130413031302130213011301130115b112ff,0x15bc15bc15bc15bb15ba15ba15b915b915b815b815b715b715b615b6130815b5,0x131b15c415c413191318131815c315c315c215c115c115c015c015bf15be15bd,0xbf51324132413230bf2132213210bef1320131f131f131e131d131d15c5131b,0x10b40bff0bff0bfe0bfd0bfc13280bfb0bfa13270bf90bf813260bf70bf71325,0x10bd10bc10bc10bb10ba10ba0c0a10b910b80c070c0710b710b60c040c0310b4,0x132a10c910c810c715c610c510c510c410c310c210c210c110c110c010bf10bf,0xc2b0c2a0c290c280c270c2615c80c240c2310cb10cb0c20132c0c1f15c70c1c,0xc360c350c350c340c340c330c3313300c31132f0c300c2f0c2e132e0c2d0c2c,0xc400c3f0c3e0c3d0c3d0c3c0c3c0c3b0c3b13320c390c390c380c3813310c37,0xc4a0c4a0c490c480c480c4713330c460c460c440c440c430c430c420c420c40,0xc520c520c520c510c510c4f0c4f0c4f0c4f0c4e13350c4c0c4c0c4b0c4b1334,0x133915cb15cb1338133815ca15ca1337133715c90c550c550c550c5413361336,0x15ce10d210d210d210d210d210d215cd15cd15cd15cd15cd15cd15cc15cc1339,0xc630c630c630c630c610c610c610c610c610c610c5f0c5f0c5f0c5f15ce15ce,0x13400c680c680c680c680c670c67133f133e133e133e133e0c640c640c640c64,0x134507c113451344134413441343134313421342134213420c6b0c6b13411340,0x7cb07ca07c907c907c807c807c707c707c607c607c61349134807c407c31346,0x7d207d107d107d007cf07cf07cf07ce07ce07cd07cd07cd07cc07cc07cc07cb,0x7dc07db07da07da07d907d807d807d707d707d607d607d607d507d507d407d3,0x7e807e707e707e607e507e407e407e307e207e207e215d015cf07df07de07dd,0x7f215d107f107f007ef04fc07ee07ee07ed07ec07ec07eb07ea07ea07e907e9,0x10de10dd10dd10dc10db10da10da15d615d515d515d415d315d315d210d507f3,0x10e40514051405130512051210e310e2050f050f10e110e010e010df10de]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
    by_cases hcut1 : φ ≤ ((109:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((109:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
