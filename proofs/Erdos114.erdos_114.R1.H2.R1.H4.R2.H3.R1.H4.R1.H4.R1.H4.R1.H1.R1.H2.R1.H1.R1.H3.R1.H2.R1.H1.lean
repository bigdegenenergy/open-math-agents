import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
  | 0 => #[0x3f3a00,0x403900,0xf000f403a01,0x1c001c403a02,0x270027403a03,0x320032403a04,0x3d003c403a05,0x470046403a06,0x50004f403a07,0x5a0058403a08,0x630061403a09,0x6c006a403a0a,0x80007d413a0b,0x880085413a0c,0x90008d413a0d,0x980094413a0e,0xa900a4423a0f,0xb000ab423a10,0xb800b2423a11,0xc000b9423a12,0xce00c7433a13,0xd600ce433b14,0xdd00d5433b15,0xea00e0443a16,0xeb00e1443b16,0xf200e8443b17,0xf900ee443b18,0xff00f3453b18,0x10600fa453b19,0x10d0100453b1a,0x119010b463b1b,0x1200111463b1c,0x12c011b473b1d,0x1330121473b1e,0x1370126483b1e,0x13e012c483b1f,0x1450131483b20,0x1490135493b20,0x150013b493b21,0x15b01444a3b22,0x162014a4a3b23,0x16d01534b3b24,0x177015c4c3b25,0x17e01614c3b26,0x189016a4d3b27,0x189016b4d3c27,0x19401744e3c28,0x19a01784e3b29,0x19b01794e3c29,0x19e017c4f3c29,0x1a501814f3c2a,0x1af0189503c2b,0x1b6018e503c2c,0x1b90191513c2c,0x1c00196513c2d,0x1c30199523c2d,0x1c9019e523c2e,0x1cc01a0533c2e,0x1d301a5533c2f,0x1d601a8543c2f,0x1dd01ac543c30,0x1e001af553c30,0x1e701b3553c31,0x1f001ba563c32]
  | 1 => #[0x1f301bc573c32,0x1fa01c1573c33,0x20301c7583c34,0x20601ca593c34,0x20d01ce593c35,0x20f01d05a3c35,0x21601d45a3c36,0x21901d65b3c36,0x21f01da5b3c37,0x22201dc5c3c37,0x22901df5c3c38,0x22b01e15d3c38,0x23401e75e3c39,0x23f01ef5f3d3a,0x23e01ec5f3c3a,0x24001ee603c3a,0x24801f4603d3b,0x24a01f6613d3b,0x24901f3613c3b,0x25301fb623d3c,0x25601fc633d3c,0x25c01ff633d3d,0x25f0201643d3d,0x2610203653d3d,0x2680206653d3e,0x26a0207663d3e,0x26c0209673d3e,0x273020b673d3f,0x275020d683d3f,0x277020e693d3f,0x279020f6a3d3f,0x27b02116b3d3f,0x275020e6b3d3e,0x26e020c6b3d3d,0x26502086a3d3c,0x26802096b3d3c,0x269020c6b3e3c,0x267020b6a3e3c,0x25f02056a3d3b,0x26002086a3e3b,0x25802026a3d3a,0x25a02056a3e3a,0x2570203693e3a,0x25001fd693d39,0x2510200693e39,0x24801fb683e38,0x24201f8683e37,0x23f01f6673e37,0x23901f2673e36,0x23201ef673e35,0x23001ed663e35,0x22901e9663e34,0x22701e7653e34,0x22001e4653e33,0x21701de643e32,0x21101da643e31,0x20f01d8633e31,0x20801d4633e30,0x20501d2623e30,0x1ff01ce623e2f,0x1f601c7613e2e,0x1ed01c0603e2d,0x1e701bc603e2c,0x1e401ba5f3e2c]
  | 2 => #[0x1dd01b55f3e2b,0x1db01b35e3e2b,0x1d401ae5e3e2a,0x1cb01a75d3e29,0x1c201a05c3e28,0x1b801995b3e27,0x1b201945b3e26,0x1af01915a3e26,0x1a9018c5a3e25,0x19f0185593e24,0x1990180593e23,0x196017d583e23,0x1900178583e22,0x18c0175573e22,0x1860170573e21,0x17c0168563e20,0x173015f553e1f,0x1690157543e1e,0x15f014e533e1d,0x1590149533e1c,0x14f0140523e1b,0x148013b523e1a,0x1440137513e1a,0x13a012e503e19,0x1340128503e18,0x129011f4f3e17,0x12301194f3e16,0x11f01154e3e16,0x11901104e3e15,0x114010b4d3e15,0x10e01064d3e14,0x10300fb4c3e13,0xf700f14b3e12,0xf100eb4b3e11,0xec00e64a3e11,0xe600e04a3e10,0xdf00db4a3e0f,0xda00d5493e0f,0xd300cf493e0e,0xcd00c9483e0e,0xc700c3483e0d,0xba00b7473e0c,0xb400b1473e0b,0xad00aa463e0b,0xa600a4463e0a,0x980096453e09,0x920090453e08,0x820081443e07,0x7d007c443e06,0x720071433e06,0x6b006b433e05,0x5f005e423e05,0x580058423e04,0x520052423e03,0x410040413e03,0x3a003a413e02,0x100010403e01,0x403e00,0x3f3e00,0x3f3d00,0x3e3e01,0x3e3e02,0x3d3d03,0x3d3e04]
  | 3 => #[0x3c3e05,0x3c3d05,0x3c3d06,0x3b3e07,0x3a3d08,0x3a3d09,0x393d0a,0x393d0b,0x393d0c,0x20001383d0d,0x90007383d0e,0x11000c373d0f,0x170010373d10,0x1d0015363d11,0x31002b363d12,0x4a0043363d13,0x5c0055363d14,0x5e0056353d15,0x6e0066353d16,0x7d0074353d17,0x800076343d18,0x8d0083343d19,0x9a008f343d1a,0xa7009a343d1b,0xb200a5343d1c,0xb500a8333d1d,0xc100b2333d1e,0xcc00bc333d1f,0xd700c6333d20,0xe100cf333d21,0xeb00d8333d22,0xf500e1333d23,0xff00ea333d24,0x10900f2333d25,0x11200fa333d26,0x11c0103333d27,0x125010b333d28,0x12e0112333d29,0x138011a333d2a,0x1450126343d2b,0x14e012d343d2c,0x1560133343c2d,0x1570135343d2d,0x160013c343d2e,0x15f013a343c2e,0x163013e353c2e,0x16d0147353d2f,0x176014e353d30,0x174014c353c30,0x1810156363c31,0x189015d363c32,0x1920163363c33,0x1960167373c33,0x19e016d373c34,0x1aa0176383c35,0x1b2017c383c36,0x1b60180393c36,0x1be0185393c37,0x1c101893a3c37,0x1c9018e3a3c38,0x1cd01913b3c38,0x1d501973b3c39,0x1d8019a3c3c39,0x1e0019f3c3c3a]
  | 4 => #[0x1e301a23d3c3a,0x1eb01a73d3c3b,0x1ef01aa3e3c3b,0x1f201ac3f3c3b,0x1fa01b13f3c3c,0x1fd01b4403c3c,0x20501b9403c3d,0x20601b9413b3d,0x20701bb413c3d,0x20a01bd423c3d,0x20801bb423b3d,0x21301c2433b3e,0x21501c4443b3e,0x21801c6453b3e,0x22201cc463b3f,0x22501ce473b3f,0x22701d0483b3f,0x22a01d2493b3f,0x22c01d44a3b3f,0x22f01d64b3b3f,0x23101d84c3b3f,0x23201d74d3a3f,0x23401da4d3b3f,0x23401d94e3a3f,0x22d01d54e3a3e,0x23001d74f3a3e,0x23201d9503a3e,0x23501db513a3e,0x22d01d7513a3d,0x23001d9523a3d,0x22901d5523a3c,0x22b01d7533a3c,0x22401d4533a3b,0x22701d6543a3b,0x22001d2543a3a,0x22201d4553a3a,0x21a01ce553939,0x21b01d0553a39,0x21301ca553938,0x21501cc563938,0x20f01c8563937,0x20801c4563936,0x20401c2573935,0x1fd01be573934,0x1f601ba573933,0x1ef01b6573932,0x1e901b2573931,0x1e201ae573930,0x1dc01aa57392f,0x1da01a857382f,0x1d401a457382e,0x1cd019f57382d,0x1c7019b57382c,0x1c0019757382b,0x1b7019056382a,0x1b0018b563829,0x1aa0187563828,0x1a40182563827,0x19a017a553826,0x1940176553825,0x18e0171553824,0x18a016e543824,0x1840169543823,0x1830168543723]
  | 5 => #[0x17e0164543822,0x1770160543821,0x173015b533721,0x16d0156533720,0x167015153371f,0x15d014952371e,0x157014452371d,0x14d013b51371c,0x147013751371b,0x13c012e50371a,0x1360129503719,0x12c011f4f3718,0x12201164e3717,0x11c01114e3716,0x116010c4e3715,0x10b01024d3714,0x10a01014d3614,0xff00f74c3613,0xfa00f24c3612,0xf400ed4b3612,0xee00e84b3611,0xe300dd4a3610,0xdd00d84a360f,0xd100cc49360e,0xcb00c749360d,0xbf00bb48360c,0xb900b648360b,0xac00aa47360a,0xa500a246360a,0x9f009d463609,0x990098463608,0x91008f453608,0x8b008a453607,0x7b007a443506,0x7c007b443606,0x6b006a433605,0x650065433504,0x570057423504,0x520051423503,0x3a003a413502,0x380038413501,0x403500,0x3f3500,0x3e3501,0x3d3501,0x3d3502,0x3c3503,0x3b3504,0x3b3505,0x3a3405,0x3a3506,0x393507,0x393408,0x383408,0x383409,0x37340a,0x36340b,0x36340c,0x35340c,0x35340d,0x34340d,0x34340e,0x33340f,0x333410]
  | 6 => #[0x323410,0x323411,0x313412,0x303313,0x303314,0x2f3314,0x2f3315,0x2e3315,0x2e3316,0x2d3317,0x2c3318,0x100012c3319,0x100012b3319,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x11000b29331d,0x15000e28331e,0x19001027331f,0x10000b27321f,0x410031273220,0x490039263221,0x310021253221,0x520040253222,0x5a0047243223,0x70005b243224,0x61004d233224,0x770061233225,0x7d0067223226,0x8f0077223227,0x84006c213227,0x96007c213228,0x930079213128,0x99007e203129,0xa9008c20312a,0xa000831f312a,0xaf00911f312b,0xbd009e1f312c,0xb500961e312c,0xc300a21e312d,0xc900a71d312e,0xd700b21d312f,0xe400bd1d3130,0xe100ba1d3030,0xe900c21c3131,0xe700bf1c3031,0xf300c91c3032,0xf900cd1b3033,0x10500d71b3034,0x11100e01b3035,0x11c00e91b3036,0x11600e41a3036,0x11400e11a2f36,0x12100ed1a3037,0x11f00ea1a2f37,0x12a00f31a2f38,0x13500fb1a2f39,0x13f01031a2f3a,0x14a010b1a2f3b,0x14c010c1b2e3b,0x14f010f1b2f3b,0x15901171b2f3c,0x15601141b2e3c]
  | 7 => #[0x160011b1b2e3d,0x165011f1c2e3d,0x16f01261c2e3e,0x17001261d2d3e,0x173012a1d2e3e,0x175012a1e2d3e,0x17e01301e2d3f,0x18201341f2d3f,0x1870137202d3f,0x1880137212c3f,0x18c013b222c3f,0x190013e232c3f,0x1940141242c3f,0x1980145252c3f,0x18f013f252c3e,0x191013f262b3e,0x1950142272b3e,0x1980145282b3e,0x1900140282b3d,0x1940143292b3d,0x19801472a2b3d,0x18f01412a2b3c,0x18d013e2a2a3c,0x19301452b2b3c,0x19101412b2a3c,0x19501442c2a3c,0x18c013f2c2a3b,0x19001422d2a3b,0x19401462e2a3b,0x18c01412e2a3a,0x19001442f2a3a,0x18c0142302a39,0x185013d312938,0x181013b322937,0x185013f332937,0x17d013a332936,0x181013d342936,0x1790138342935,0x17d013c352935,0x1760137352934,0x1730133352834,0x17a013a362934,0x1720135362933,0x1700132362833,0x1740136372833,0x16c0131372832,0x169012f382831,0x16d0133392831,0x165012e392830,0x15e012939282f,0x162012d3a282f,0x15b01283a282e,0x15601243b272d,0x14e011f3b272c,0x15301233c272c,0x14b011e3c272b,0x148011d3d272a,0x14101173d2729,0x146011c3e2729,0x13e01163e2728,0x136010f3e2627,0x13a01133f2627,0x133010e3f2626,0x12c01093f2625]
  | 8 => #[0x12a0108402624,0x1230103402623,0x11c00fe402622,0x11400f8402621,0x11800fb412521,0x11200f7412620,0x10b00f241261f,0x10a00f041251f,0x10300eb41251e,0x10800f042251e,0x10100ea42251d,0xfa00e542251c,0xf300df42251b,0xec00da42251a,0xe400d3422419,0xe500d4422519,0xde00ce422518,0xd600c7422417,0xdc00cd432417,0xd500c7432416,0xcf00c2432415,0xc800bc432414,0xc100b6432413,0xba00b1432412,0xb300ab432411,0xad00a5432410,0x9e009742240f,0xa6009e43230f,0x96009042230e,0x8f008a42230d,0x89008442230c,0x82007e42230b,0x7b007742230a,0x740071422309,0x6e006b422308,0x5a0058412307,0x590057412207,0x520051412206,0x4b004a412205,0x450044412204,0x3e003e412203,0x240024402203,0x1a0019402202,0xe000e402201,0x402200,0x3f2200,0x3f2100,0x3f2101,0x3e2102,0x3e2103,0x3d2104,0x3d2105,0x3d2106,0x3c2107,0x3c2008,0x3b2008,0x3b2009,0x3a200a,0x3a200b,0x39200c,0x39200d,0x38200e,0x38200f,0x37200f]
  | 9 => #[0x371f10,0x371f11,0x361f11,0x361f12,0x351f12,0x351f13,0x351f14,0x341f15,0x331f16,0x331f17,0x321f17,0x321e17,0x321e18,0x311e19,0x2f0020311e1a,0x301e1a,0x300020301e1b,0x3100212f1e1c,0x2e1e1c,0x3400222e1e1d,0x3600242d1e1e,0x4f003b2d1e1f,0x3300202c1d1f,0x4e00372c1d20,0x3700232b1d20,0x5100392b1d21,0x3b00262a1d21,0x54003b2a1d22,0x67004c2a1d23,0x58003e291d23,0x6b004e291d24,0x5c0040281d24,0x6e0051281d25,0x600043271d25,0x6e004e271c26,0x5f0041261c26,0x710051261c27,0x760053251c28,0x7a0056241c29,0x7e0059231c2a,0x83005c221c2b,0x87005f211c2c,0x820059211b2c,0x920066211b2d,0x87005c201b2d,0x960068201b2e,0x8c005f1f1b2e,0x9b006b1f1b2f,0x9100621e1b2f,0x9500651d1b30,0xa400711d1b31,0x9a00681c1b31,0x9500621c1a31,0x9a00651b1a32,0xa800711b1a33,0x9f00681a1a33,0xad00731a1a34,0xa4006b191a34,0xa30068181935,0xa9006f181a35,0xb70079181a36,0xa9006b171936,0xb70076171937,0xae006e161937]
  | 10 => #[0xb30071151938,0xb80074141939,0xb2006d141839,0xb7007013183a,0xc5007a13183b,0xbd007312183b,0xca007d12183c,0xc3007512173c,0xbb006f11173c,0xc8007811173d,0xc0007210173d,0xce007b10173e,0xc6007310163e,0xd3007c10163f,0xcc007410153f,0xc4006c10143f,0xb6006310143e,0xad005a10133e,0x9e005110133d,0xa8005811133d,0x8f004411123c,0x99004c12123c,0x89004212123b,0x94004a13123b,0x89004013113b,0x8f004714123a,0x84003e14113a,0x720032141139,0x7f003b151139,0x7a0038161138,0x67002c161137,0x68002c171037,0x760035181037,0x630029181036,0x710033191036,0x5d0026191035,0x5800241a1034,0x68002f1b1034,0x5300211b1033,0x4200151b0f33,0x5600221c0f33,0x3c00131c0f32,0x3600101d0f31,0x4d001d1e0f31,0x2f000d1e0f30,0x1f0e2f,0x28000a1f0f2f,0x440019200f2f,0x200e2e,0x2b000b210e2e,0x210e2d,0x260009220e2d,0x220e2c,0x230e2b,0x240e2a,0x240d2a,0x250d29,0x260d28,0x270d27,0x270d26,0x280d26,0x280d25,0x290d25,0x290d24]
  | 11 => #[0x2a0d24,0x2a0c23,0x2b0c23,0x2b0c22,0x2b0c21,0x2c0c21,0x2c0c20,0x2d0c20,0x2d0c1f,0x2e0b1f,0x2e0b1e,0x2f0b1d,0x2f0b1c,0x300b1c,0x310b1b,0x310b1a,0x320b19,0x320b18,0x330b17,0x330a17,0x340a17,0x340a16,0x340a15,0x350a15,0x350a14,0x360a13,0x360a12,0x360912,0x370a11,0x380910,0x38090f,0x39090e,0x39090d,0x3a090c,0x3a090b,0x3b090a,0x3b080a,0x3b0809,0x3c0808,0x3c0807,0x3d0806,0x3d0805,0x3d0804,0x3e0804,0x3e0803,0x3e0802,0x3e0702,0x3f0701,0x3f0700,0x400700,0xb000b400701,0x130012400602,0x1b0019400603,0x3d003a410604,0x41003d410605,0x460040410606,0x4b0043410607,0x500045410608,0x550048410609,0x67005342060a,0x65004f42050a,0x6a004f42050b,0x6e004f42050c,0x72004f42050d]
  | 12 => #[0x77004f42050e,0x7b004f42050f,0x78004f42040f,0x7c004f420410,0x80004f420411,0x85004f420412,0x89004f420413,0x8d004f420414,0x91004f420415,0x96004f420416,0x9a004f420417,0x8b0038410317,0x8f0038410318,0x930038410319,0x97003841031a,0x9b003841031b,0x9f003841031c,0x8b001d40021c,0x9b002c40031d,0xa0002c40031e,0x93001d40021e,0x96001d40021f,0x9a001d400220,0x95001d3f0221,0x99001d3f0222,0x9c001d3f0223,0x79000e3e0123,0x7c000e3e0124,0x7f000e3e0125,0x76000e3d0125,0x79000e3d0126,0x7c000e3d0127,0x3c0028,0x77000e3c0128,0x7a000e3c0129,0x3b0029,0x3b002a,0x3b002b,0x3a002b,0x3a002c,0x39002d,0x38002e,0x38002f,0x37002f,0x370030,0x370031,0x360031,0x350032,0x350033,0x340033,0x340034,0x330034,0x320035,0x320036,0x310036,0x300037,0x2f0037,0x2f0038,0x2e0038,0x2e0039,0x2d0039,0x2d003a,0x2c003a,0x2b003b]
  | 13 => #[0x2a003b,0x2a003c,0x29003c,0x28003c,0x27013d,0x27003d,0x26013d,0x25013e,0x24013e,0x23023e,0x23023f,0x22023f,0x21023f,0x20033f,0x20023f,0x1f033f,0x1e033f,0x1600001d043f,0x1c043f,0x1c043e,0x1b043e,0x1b053e,0x1a053e,0x1a053d,0x19063d,0x19063c,0x19063b,0x19063a,0x19073a,0x190739,0x190738,0x190837,0x190836,0x1a0835,0x1a0834,0x1a0833,0x1a0933,0x1b0933,0x1b0932,0x1b0931,0x1c0931,0x1c0930,0x1c0a2f,0x1d092e,0x1d0a2e,0x1d0a2d,0x1e0a2c,0x1f0a2b,0x1f0a2a,0x1f0b2a,0x1f0b29,0x200b29,0x200b28,0x210b27,0x220b26,0x230b25,0x230b24,0x240c24,0x240c23,0x250c22,0x250c21,0x260c21,0x270c20,0x270c1f]
  | 14 => #[0x270d1f,0x280d1e,0x290d1d,0x290d1c,0x2a0d1c,0x2a0d1b,0x2b0d1a,0x2b0d19,0x2c0d19,0x2c0d18,0x2d0e17,0x2e0e16,0x2e0e15,0x2f0e15,0x2f0e14,0x300e14,0x300e13,0x310e12,0x310f12,0x320f11,0x320e10,0x330f10,0x330f0f,0x340f0e,0x340f0d,0x350f0d,0x350f0c,0x360f0c,0x360f0b,0x37100a,0x381009,0x381008,0x391008,0x391007,0x3a1006,0x3a1005,0x3b1005,0x3b1004,0x3c1003,0x3d1102,0x3d1101,0x3e1101,0x3f1100,0x401100,0x380038411101,0x380038411202,0x4f004f421203,0x530052421104,0x610061431204,0x650064431205,0x750073441206,0x790076441207,0x880084451208,0x91008d461208,0x950090461209,0x9a009446130a,0xa2009c47130a,0xa6009f47130b,0xb200a948130c,0xbe00b349130d,0xc200b649130e,0xc600b949130f,0xcd00bf4a130f,0xd100c14a1310]
  | 15 => #[0xdc00ca4b1311,0xe100ce4b1412,0xe700d34c1412,0xeb00d64c1413,0xf000d84c1414,0xf500dd4d1414,0xfa00df4d1415,0x10300e54e1416,0x10800e74e1417,0x10d00e94e1418,0x11100ed4f1418,0x11600ee4f1419,0x11700f24f1519,0x12100f850151a,0x12500f950151b,0x12a00fb50151c,0x13300ff51151d,0x138010051151e,0x142010952161f,0x147010a521620,0x1460104521520,0x14c010b521621,0x150010d531621,0x155010e531622,0x15a010e531623,0x1620110541624,0x1670111541625,0x1690118541725,0x16e0119541726,0x177011b551727,0x173011a541727,0x17c011b551728,0x181011c551729,0x186011c55172a,0x18b011c55172b,0x18d012455182b,0x192012555182c,0x19a012656182d,0x197012555182d,0x1a0012656182e,0x1a5012656182f,0x1a2012655182f,0x1aa0127561830,0x1af0127561831,0x1ae012f551931,0x1b70130561932,0x1b90130551933,0x1be0130551934,0x1c60139551a35,0x1c40130551935,0x1cc0139551a36,0x1ce0139541a37,0x1d40139541a38,0x1d40141531b38,0x1d90141531b39,0x1df0141531b3a,0x1dc0141521b3a,0x1e20141521b3b,0x1df0141511b3b,0x1e80149511c3c,0x1e50148501c3c,0x1eb0149501c3d,0x1e801484f1c3d,0x1e501474e1c3d]
  | 16 => #[0x1eb01484e1c3e,0x1ec014f4d1d3e,0x1e9014e4c1d3e,0x1ef014f4c1d3f,0x1ec014e4b1d3f,0x1ea014d4a1d3f,0x1ea0153491e3f,0x1e70152481e3f,0x1e50151471e3f,0x1e20150461e3f,0x1e20155451f3f,0x1df0154441f3f,0x1dd0153431f3f,0x1d60151431f3e,0x1d30150421f3e,0x1d0014e411f3e,0x1d3015441203e,0x1d1015240203e,0x1ca015040203d,0x1c7014e3f203d,0x1c3014c3e203d,0x1b901483d203c,0x1bc014d3d213c,0x1b8014b3c213c,0x1b101483c213b,0x1ae01463b213b,0x1a301403a213a,0x198013a392139,0x19b013f392239,0x1900138382238,0x1850132372237,0x17d012e372236,0x179012a362236,0x1720126362235,0x1700127352335,0x1680122352334,0x161011e352333,0x15c011a342333,0x1540115342332,0x14d0110342331,0x1400107332330,0x142010a332430,0x13a010433242f,0x13200ff33242e,0x12d00fa32242e,0x12400f432242d,0x11c00ee32242c,0x11300e832242b,0x10b00e132242a,0x10d00e432252a,0x10400dd322529,0x10200da322429,0xf500d0312528,0xfb00d6322528,0xf200cf322527,0xe900c8322526,0xe200c1312526,0xdf00c0322525,0xd600b8322524,0xce00b1312524,0xce00b2322623,0xc200a8322522,0xc300aa322622,0xb900a1322621]
  | 17 => #[0xae0098322620,0xa3008e32261f,0x97008432261e,0x8b007832261d,0x7e006d32261c,0x89007833261c,0x7c006c33261b,0x70006133271a,0x600053332719,0x4e0042332718,0x4d0042342717,0x37002c342716,0xb0005342715,0x37002e352715,0x11000a352714,0x352713,0x352813,0x362812,0x362811,0x362810,0x37280f,0x37280e,0x37280d,0x38280d,0x38280c,0x39280b,0x39290a,0x3a2909,0x3a2808,0x3a2908,0x3b2907,0x3b2906,0x3b2905,0x3c2905,0x3c2904,0x3d2903,0x3e2902,0x3e2901,0x3e2900,0x3f2a00,0x402a00,0xf000f402a01,0x390039412a02,0x3f003f412a03,0x510051422a03,0x560056422a04,0x690068432a05,0x6f006e432a06,0x7a0079442a06,0x7f007e442b07,0x8f008c452b08,0x940091452a09,0x9d009a462b09,0xa2009f462b0a,0xaf00ac472b0b,0xb500b1472b0c,0xc100bc482b0d,0xc700c1482b0e,0xcd00c8492b0e,0xd300cd492b0f,0xd900d34a2b0f,0xdf00d74a2b10,0xea00e24b2b11,0xea00e24b2c11]
  | 18 => #[0xf500ec4c2c12,0xfb00f14c2c13,0x10000f64d2c13,0x10600fb4d2c14,0x11001044e2c15,0x11a010d4f2c16,0x1250116502c17,0x12a011b502c18,0x130011f502c19,0x1340123512c19,0x13a0128512c1a,0x13e012c522c1a,0x1440130522c1b,0x1480135532d1b,0x14e0139532d1c,0x1580141542d1d,0x15d0145542d1e,0x1610149552d1e,0x167014d552d1f,0x16a0150562d1f,0x1700154562d20,0x179015c572d21,0x1820163582d22,0x1880167582d23,0x18c016b592e23,0x192016f592e24,0x19501705a2d24,0x19b01765a2e25,0x1a4017c5b2e26,0x1aa01805b2e27,0x1ad01835c2e27,0x1b301865c2e28,0x1b601895d2e28,0x1bc018c5d2e29,0x1c501925e2e2a,0x1cd01985f2e2b,0x1d7019f602f2c,0x1dc01a0602e2d,0x1dd01a3602f2d,0x1e601a8612f2e,0x1ee01ad622f2f,0x1f401b0622f30,0x1f701b2632f30,0x1fd01b4632f31,0x20001b6642f31,0x20501b9642f32,0x20f01c0653033,0x21401bf652f34,0x21501c2653034,0x21e01c6663035,0x22601ca673036,0x22c01cc673037,0x22f01ce683037,0x23501cf683038,0x23c01d5683139,0x23f01d7693139,0x23d01d2693039,0x24501d869313a,0x24d01db6a313b,0x25301dd6a313c,0x25901de6a313d,0x25b01e36a323d,0x26101e46a323e,0x26701e56a323f]
  | 19 => #[0x26501e469323f,0x26701e969333f,0x26501e868333f,0x26201e767333f,0x26001e566333f,0x25a01e466333e,0x25901e765343e,0x25701e564343e,0x24f01e263343d,0x24c01e062343d,0x24601de62343c,0x24301dd61343c,0x24501e061353c,0x24301df60353c,0x23b01d960343b,0x23a01db5f353b,0x23101d65e353a,0x22f01d45d353a,0x22801d25d3539,0x22601d05c3539,0x21f01cd5c3538,0x21c01cb5b3538,0x21301c65a3537,0x20a01c0593536,0x20c01c3593636,0x20101bb583535,0x20201bd583635,0x20001bb573635,0x1f901b7573634,0x1f601b5563634,0x1f001b1563633,0x1ed01af553633,0x1e601ab553632,0x1e301a9543632,0x1dd01a5543631,0x1d3019e533630,0x1d0019b523630,0x1ca019752362f,0x1c0019051362e,0x1b6018950362d,0x1b7018b50372d,0x1ad01834f372c,0x1a3017b4e372b,0x19c01774e372a,0x192016f4d3729,0x18f016b4c3729,0x18801664c3728,0x18101614c3727,0x17e015e4b3727,0x17701594b3726,0x16c01504a3725,0x166014b4a3724,0x1620147493724,0x15b0142493723,0x154013c493722,0x1500138483722,0x14a0134483821,0x13e0129473720,0x13f012a473820,0x138012447381f,0x12c011a46381e,0x125011446381d,0x119010a45381c,0x112010445381b]
  | 20 => #[0x10600f844381a,0xff00f2443819,0xf800ec443818,0xf200e6433818,0xeb00e0433817,0xe300d9433816,0xdc00d3433815,0xce00c6423814,0xc600bf423813,0xbf00b8423812,0xb000aa413811,0xa800a3413910,0xa0009b41390f,0x98009441390e,0x87008340390d,0x7e007b40390c,0x75007240390b,0x6c006a40390a,0x630061403909,0x5a0058403908,0x50004f403907,0x460045403906,0x3c003c403905,0x3f3904,0x3f3903,0x3f3902,0x3f3901,0x3f3900,0x3f3b00,0x403a00,0xf000f403b01,0x1c001c403b02,0x270027403b03,0x320032403b04,0x3d003c403b05,0x470046403b06,0x50004f403b07,0x5a0058403b08,0x630061403b09,0x6d006a403b0a,0x80007d413b0b,0x890085413b0c,0x91008d413b0d,0x990095413b0e,0xa900a4423b0f,0xb100ab423b10,0xb800b3423b11,0xc000ba423b12,0xce00c7433b13,0xd600cf433c14,0xde00d5433c15,0xeb00e2443c16,0xf300e8443c17,0xfa00ef443c18,0xff00f4453c18,0x10600fa453c19,0x10e0101453c1a,0x11a010c463c1b,0x1210112463c1c,0x12d011c473c1d,0x1340122473c1e,0x1380127483c1e,0x13f012c483c1f,0x1460132483c20]
  | 21 => #[0x14a0136493c20,0x151013c493c21,0x15c01464a3c22,0x163014b4a3c23,0x16e01544b3c24,0x178015d4c3c25,0x17f01634c3c26,0x1c4019a523d2d,0x1cb019f523d2e,0x1d701a9543d2f,0x1de01ae543d30,0x1e101b0553d30,0x1e801b5553d31,0x1f101bc563d32,0x1f401be573d32,0x1fb01c3573d33,0x20401c9583d34,0x20701cc593d34,0x20e01d0593d35,0x21101d25a3d35,0x21701d65a3d36,0x21a01d85b3d36,0x22101dc5b3d37,0x22301de5c3d37,0x22a01e25c3d38,0x22c01e45d3d38,0x23601e95e3d39,0x24101f1603d3a,0x2780211693e3f,0x27b02136a3e3f,0x27d02146b3e3f,0x27602116b3e3e,0x270020f6b3e3d,0x10200fb4c3d13,0xf100eb4b3d11,0xeb00e54a3d11,0xd900d4493d0f,0xd300cf493d0e,0xba00b7473d0c,0xb400b1473d0b,0xac00a9463d0b,0xa600a4463d0a,0x980096453d09,0x920090453d08,0x820081443d07,0x7c007b443d06,0x710070433d06,0x6b006b433d05,0x5e005e423d05,0x580058423d04,0x520052423d03,0x410040413d03,0x3a003a413d02,0x100010403d01,0x403d00,0x3e3d01,0x3e3d02,0x3d3d04,0x3b3d07,0xa50099343c1b,0xb400a6333c1d,0xcb00bb333c1f,0xd500c4333c20,0xe000ce333c21]
  | 22 => #[0xea00d7333c22,0xf400e0333c23,0xfe00e8333c24,0x10800f1333c25,0x11100f9333c26,0x11b0101333c27,0x1240109333c28,0x12d0111333c29,0x1360118333c2a,0x1440125343c2b,0x14d012c343c2c,0x16c0145353c2f,0x19c016b373b34,0x1a80174383b35,0x1b1017a383b36,0x1b4017d393b36,0x1bc0183393b37,0x1c001863a3b37,0x1c8018c3a3b38,0x1cb018f3b3b38,0x1d301943b3b39,0x1d701973c3b39,0x1df019d3c3b3a,0x1e2019f3d3b3a,0x1ea01a53d3b3b,0x1ed01a73e3b3b,0x1f001aa3f3b3b,0x1f801af3f3b3c,0x1fb01b2403b3c,0x20301b6403b3d,0x20401b6413a3d,0x20701b8423a3d,0x21101bf433a3e,0x21401c1443a3e,0x21601c3453a3e,0x22001c9463a3f,0x22301cb473a3f,0x22501cd483a3f,0x22801cf493a3f,0x22a01d14a3a3f,0x22d01d34b3a3f,0x22f01d54c3a3f,0x23001d44d393f,0x23301d64e393f,0x22b01d24e393e,0x22e01d44f393e,0x23001d650393e,0x23301d851393e,0x22c01d451393d,0x22e01d652393d,0x22701d352393c,0x22a01d553393c,0x22301d153393b,0x22501d354393b,0x21d01cd54383a,0x21f01ce55383a,0x21801cb553839,0x21101c7553838,0x21401c9563838,0x20d01c6563837,0x20601c2563836,0x20201c0573835,0x1fc01bc573834,0x1f501b8573833]
  | 23 => #[0x1ed01b2573732,0x1ee01b4573832,0x1e601ae573731,0x1e001aa573730,0x1d901a657372f,0x1d301a257372e,0x1cc019e57372d,0x1c6019957372c,0x1bf019557372b,0x1b6018e56372a,0x1b00189563729,0x1a90185563728,0x1a30181563727,0x1a2017f563627,0x1980178553626,0x1920173553625,0x18c016e553624,0x188016b543624,0x1820167543623,0x17c0162543622,0x176015d543621,0x172015a533621,0x16c0155533620,0x166015053361f,0x15c014852361e,0x156014352361d,0x14c013b51361c,0x145013551351b,0x146013651361b,0x13c012d50361a,0x1350127503519,0x12b011e4f3518,0x12101144e3517,0x11b010f4e3516,0x115010a4e3515,0x10a01014d3514,0xff00f74c3513,0xf900f24c3512,0xf400ec4b3512,0xee00e74b3511,0xe300dc4a3510,0xdd00d74a350f,0xdc00d74a340f,0xd100cc49350e,0xcb00c749350d,0xbe00bb48340c,0xb900b648340b,0xac00a947340a,0xa400a246340a,0x9f009c463409,0x990097463408,0x90008e453408,0x8b0089453407,0x7b007a443406,0x6a006a433405,0x650065433404,0x570057423404,0x520051423403,0x3a003a413402,0x380038413401,0x380038413301,0x403300,0x3f3300,0x3e3301]
  | 24 => #[0x3d3301,0x3d3302,0x3c3303,0x3b3304,0x3b3305,0x3a3305,0x3a3306,0x393307,0x393308,0x383308,0x383309,0x37330a,0x36320b,0x36320c,0x35320c,0x35320d,0x34320d,0x34320e,0x33320f,0x333210,0x323210,0x323211,0x313212,0x303213,0x303214,0x2f3214,0x2f3215,0x2e3115,0x2e3116,0x2d3117,0x2c3118,0x2c3119,0x2b3119,0x2b311a,0x2a311b,0x2a311c,0x29311c,0x1000129311d,0x5000328311e,0x8000527311f,0x27301f,0x3d002d273120,0x450035263121,0x230015253021,0x4a0038253022,0x52003f243023,0x6a0055243024,0x5a0046233024,0x71005b233025,0x770060223026,0x8a0071223027,0x7e0066213027,0x900076213028,0x8d0073212f28,0x96007b203029,0xa40086202f2a,0x9a007d1f2f2a,0xaa008b1f2f2b,0xb800981f2f2c,0xb000901e2f2c,0xbe009c1e2f2d,0xc400a11d2f2e,0xd200ac1d2f2f,0xdf00b71d2f30]
  | 25 => #[0xdc00b41d2e30,0xe400bc1c2f31,0xe200b81c2e31,0xee00c31c2e32,0xf400c71b2e33,0x10000d11b2e34,0x10b00da1b2e35,0x11700e31b2e36,0x11100de1a2e36,0x10e00da1a2d36,0x11c00e71a2e37,0x11a00e31a2d37,0x12500ec1a2d38,0x12f00f41a2d39,0x13a00fc1a2d3a,0x14501041a2d3b,0x14701051b2c3b,0x151010d1b2c3c,0x15b01141b2c3d,0x16001181c2c3d,0x169011f1c2c3e,0x16b011f1d2b3e,0x16f01221e2b3e,0x17901291e2b3f,0x17d012c1f2b3f,0x17e012c202a3f,0x1810130202b3f,0x1830130212a3f,0x1870133222a3f,0x18b0137232a3f,0x18f013a242a3f,0x18c013624293f,0x190013925293f,0x187013425293e,0x18b013726293e,0x18f013b27293e,0x193013e28293e,0x18b013928293d,0x18c013829283d,0x18f013c29293d,0x193013f2a293d,0x18801362a283c,0x18c013a2b283c,0x190013d2c283c,0x18701382c283b,0x18b013b2d283b,0x18f013e2e283b,0x18701392e283a,0x18b013d2f283a,0x18901392f273a,0x1850137302739,0x1810136312738,0x17d0134322737,0x1810138332737,0x1790133332736,0x17b0133342636,0x173012e342635,0x1770132352635,0x16f012d352634,0x1730130362634,0x16c012c362633,0x170012f372633,0x168012a372632,0x1650129382631]
  | 26 => #[0x1630126382531,0x169012d392631,0x1620128392630,0x158012039252f,0x15c01243a252f,0x155011f3a252e,0x152011e3b252d,0x14b01193b252c,0x14f011d3c252c,0x14601163c242b,0x14801183c252b,0x14501173d252a,0x14301153d242a,0x13c01103d2429,0x14101143e2429,0x13a010f3e2428,0x132010a3e2427,0x137010f3f2427,0x130010a3f2426,0x12901053f2425,0x1270104402424,0x12000ff402423,0x11f00fd402323,0x11800f8402322,0x11000f3402321,0x11500f7412321,0x10e00f2412320,0x10700ed41231f,0x10000e741231e,0x10500ec42231e,0xff00e742231d,0xf800e242231c,0xf700e042221c,0xf000db42221b,0xe900d542221a,0xe200d0422219,0xdb00ca422218,0xd400c5422217,0xda00cb432217,0xd400c5432216,0xcd00c0432215,0xc500b9432114,0xbf00b3432113,0xb800ae432112,0xb100a8432111,0xab00a3432110,0x9c009542210f,0xa4009d43210f,0x95008f42210e,0x8e008942210d,0x87008242200c,0x80007c42200b,0x7a007642200a,0x730070422009,0x6d006a422008,0x590057412007,0x520050412006,0x4b004a412005,0x440043412004,0x440043411f04,0x3e003e411f03,0x230023401f03,0x190019401f02,0xe000e401f01]
  | 27 => #[0x401f00,0x3f1f00,0x3f1f01,0x3e1f02,0x3e1e02,0x3e1e03,0x3d1e04,0x3d1e05,0x3d1e06,0x3c1e07,0x3c1e08,0x3b1e08,0x3b1e09,0x3a1e0a,0x3a1d0a,0x3a1d0b,0x391d0c,0x391d0d,0x381d0e,0x381d0f,0x371d0f,0x371d10,0x371d11,0x361d11,0x361d12,0x351c12,0x351c13,0x351c14,0x341c15,0x331c16,0x331c17,0x321c17,0x321c18,0x311c19,0x220014311c1a,0x301b1a,0x18000b301b1b,0x19000b2f1b1c,0x2e1b1c,0x1b000c2e1b1d,0x1e000e2d1b1e,0x40002b2d1b1f,0x2200112c1b1f,0x43002d2c1b20,0x2600142b1b20,0x46002e2b1b21,0x20000e2a1a21,0x43002a2a1a22,0x59003d2a1a23,0x46002c291a23,0x5c003f291a24,0x4a002f281a24,0x600041281a25,0x4e0032271a25,0x5d003e271926,0x530035261a26,0x670046261a27,0x650042251928,0x690045241929,0x6e004823192a,0x72004a22192b,0x77004d21192c,0x70004721182c,0x81005421182d]
  | 28 => #[0x75004a20182d,0x86005720182e,0x7a004c1f182e,0x8a00591f182f,0x7e004f1e182f,0x8300521d1830,0x93005f1d1831,0x8800551c1831,0x81004e1c1731,0x8600511b1732,0x96005d1b1733,0x8c00541a1733,0x9b00601a1734,0x910057191734,0x96005a181735,0xa50065181736,0x9b005d171736,0x940056171636,0xa30061171637,0x990059161637,0x9e005c151638,0xa3005e141639,0x9b0057141539,0xa1005913153a,0xaf006313153b,0xa6005c12153b,0xb4006612153c,0xac005e12143c,0xa3005711143c,0xb1006011143d,0xa8005910143d,0xbb006310133f,0xb1005a10123f,0xa7005110113f,0x98004710113e,0x8c003d10103e,0x7b003310103d,0x87003b11103d,0x660025110f3c,0x74002e120f3c,0x600022120f3b,0x6f002b130f3b,0x5e001f130e3b,0x690028140f3a,0x58001d140e3a,0x3d000f140e39,0x52001a150e39,0x4c0017160e38,0x2b0008160e37,0x290007170d37,0x440013180d37,0x1e0004180d36,0x3f0011190d36,0xf0001190d35,0x1a0d34,0x32000c1b0d34,0x1b0d33,0x1b0c33,0x1c0c33,0x1c0c32,0x1d0c31,0x1e0c31,0x1e0c30,0x1f0b2f]
  | 29 => #[0x200b2f,0x200b2e,0x210b2e,0x210b2d,0x220b2d,0x220b2c,0x230b2b,0x240b2a,0x240a2a,0x250a29,0x260a28,0x270a27,0x270a26,0x280a26,0x280925,0x290a25,0x290a24,0x2a0924,0x2a0923,0x2b0923,0x2b0922,0x2b0921,0x2c0921,0x2c0920,0x2d0920,0x2d091f,0x2e081f,0x2e081e,0x2f081d,0x2f081c,0x30081c,0x31081b,0x31081a,0x320819,0x320818,0x330817,0x330717,0x340717,0x340716,0x340715,0x350715,0x350714,0x360713,0x360712,0x360612,0x370611,0x380610,0x38060f,0x39060e,0x39060d,0x3a060c,0x3a060b,0x3b060a,0x3b050a,0x3b0509,0x3c0508,0x3c0507,0x3d0506,0x3d0505,0x3d0404,0x3e0404,0x3e0403,0x3e0402,0x3f0401]
  | 30 => #[0x3f0400,0x400400,0xa0009400401,0x110010400302,0x180015400303,0x3b0038410304,0x3f0038410305,0x420038410306,0x460038410307,0x440038410207,0x4a0038410308,0x4f0038410309,0x5e004f42020a,0x61004f42020b,0x65004f42020c,0x68004f42020d,0x6b004f42020e,0x6f004f42020f,0x66004f42010f,0x69004f420110,0x6c004f420111,0x6e004f420112,0x71004f420113,0x74004f420114,0x4f004f420015,0x76004f420115,0x79004f420116,0x4f004f420017,0x380038410017,0x380038410018,0x380038410019,0x38003841001a,0x38003841001b,0x38003841001c,0x40001c,0x40001d,0x40001e,0x40001f,0x400020,0x3f0021,0x3f0022,0x3f0023,0x3e0023,0x3e0024,0x3e0025,0x3d0025,0x3d0026,0x3d0027,0x3c0029,0x560008340133,0x5b0008340134,0x500007330134,0x490006320135,0x500006320136,0x420004310136,0x3a0003300137,0x6f00102f0237,0x7600112f0238,0x6c000f2e0238,0x7200102e0239,0x68000e2d0239,0x6f000f2d023a,0x64000d2c023a,0x8c001b2c033a]
  | 31 => #[0x61000c2b023b,0x8a001a2b033b,0x8100172a033b,0x8800192a033c,0x7f001729033c,0x75001428033c,0x94002228043c,0x93002127043d,0x8b001e26043d,0x8a001d25043e,0x80001a24043e,0x92002423053e,0x9b002723053f,0x92002322053f,0x89002021053f,0xa0002d21063f,0x98002a20063f,0x8e00261f063f,0x8400211e063f,0x91002a1d073f,0x8700251c073f,0x7b00211c073e,0x8500281b083e,0x7a00231a083e,0x6c001d1a083d,0x75002319093d,0x65001c19093c,0x53001419093b,0x6a0021190a3b,0x580018190a3a,0x3a000b19093a,0x41000e190a39,0x1b0002190a38,0x1e0003190b37,0x190b36,0x1a0b35,0x1a0b34,0x1a0b33,0x1a0c33,0x1b0c32,0x1b0c31,0x1c0c31,0x1c0c30,0x1c0d30,0x1c0d2f,0x1d0d2e,0x1d0d2d,0x1e0d2c,0x1f0d2b,0x1f0d2a,0x1f0e2a,0x1f0e29,0x200e29,0x200e28,0x210e27,0x220e26,0x230f25,0x230e24,0x240f24,0x240f23,0x250f22,0x250f21,0x260f21,0x270f20]
  | 32 => #[0x270f1f,0x27101f,0x28101e,0x29101d,0x29101c,0x2a101c,0x2a101b,0x2b101a,0x2b1019,0x2c1019,0x2c1018,0x2d1117,0x2e1116,0x2e1115,0x2f1115,0x2f1114,0x301114,0x301113,0x311112,0x311212,0x321211,0x321110,0x331210,0x33120f,0x34120e,0x34120d,0x35120d,0x35120c,0x36120c,0x36120b,0x37130a,0x381309,0x381308,0x391308,0x391307,0x3a1306,0x3a1305,0x3b1305,0x3b1304,0x3c1303,0x3d1402,0x3d1401,0x3e1401,0x3f1400,0x401400,0x380038411401,0x380038411402,0x4f004f421403,0x530052421404,0x620061431504,0x660064431505,0x760074441506,0x7a0078441507,0x890085451508,0x92008e461508,0x960092461509,0x9b009546150a,0xa3009e47160a,0xa800a147160b,0xb300ab48150c,0xb400ac48160c,0xbf00b649160d,0xc400ba49160e,0xc800bd49160f]
  | 33 => #[0xcf00c34a160f,0xd300c64a1610,0xde00cf4b1611,0xe400d34b1712,0xe900d94c1712,0xee00dc4c1713,0xf300df4c1714,0xf800e44d1714,0xfd00e64d1715,0x10700ee4e1716,0x10b00f04e1717,0x11000f34e1718,0x11500f74f1718,0x11a00f94f1719,0x11b00fc4f1819,0x124010250181a,0x129010550181b,0x12e010750181c,0x137010c51181d,0x13c010e51181e,0x145011352181f,0x14a0115521820,0x151011b521921,0x155011d531921,0x15a011f531922,0x15f0121531923,0x1670124541924,0x16d0125541925,0x173012c541a26,0x17a0129551927,0x179012e541a27,0x1810130551a28,0x1860131551a29,0x18c0132551a2a,0x1910133551a2b,0x193013a551b2b,0x198013b551b2c,0x1a1013d561b2d,0x19e013c551b2d,0x1a6013e561b2e,0x1ab013e561b2f,0x1a8013d551b2f,0x1b1013f561b30,0x1b60140561b31,0x1b50146551c31,0x1be0148561c32,0x1c00147551c33,0x1c60148551c34,0x1cc0148551c35,0x1d40150551d36,0x1d60150541d37,0x1dc0151541d38,0x1d90150531d38,0x1df0151531d39,0x1e70159531e3a,0x1e50158521e3a,0x1ea0158521e3b,0x1e80158511e3b,0x1ee0158511e3c,0x1eb0157501e3c,0x1ee015e501f3c,0x1f4015f501f3d,0x1f1015e4f1f3d,0x1ee015d4e1f3d]
  | 34 => #[0x1f4015e4e1f3e,0x1f2015d4d1f3e,0x1f201634c203e,0x1f801644c203f,0x1f501634b203f,0x1f301624a203f,0x1f0016149203f,0x1f0016648213f,0x1ed016447213f,0x1eb016346213f,0x1e8016245213f,0x1e5016044213f,0x1e8016644223f,0x1e5016443223f,0x1df016343223e,0x1dc016142223e,0x1d9015f41223e,0x1d6015d40223e,0x1cf015b40223d,0x1cf015e3f233d,0x1cb015c3e233d,0x1c101573d233c,0x1be01553c233c,0x1b701523c233b,0x1b601543b243b,0x1ab014e3a243a,0x1a00147392439,0x1950141382438,0x18c013e372537,0x1820136372436,0x1800136362536,0x1790132362535,0x175012e352535,0x16d0129352534,0x1650125352533,0x1630124342633,0x159011c342532,0x15b011f342632,0x153011a342631,0x1460110332630,0x13e010a33262f,0x136010533262e,0x131010032262e,0x12900fa32262d,0x12200f632272c,0x11900f032272b,0x11100e932272a,0x10800e2322729,0xf900d6312728,0xff00db322728,0xf600d4322727,0xec00cd322726,0xe800c9312826,0xe500c7322825,0xdb00bf322824,0xd400b8312824,0xd100b7322823,0xc700ae322822,0xbd00a5322821,0xb2009c322820,0xa7009232281f,0xa8009432291f,0x9d008a32291e,0x8f007d32281d]
  | 35 => #[0x90007f32291d,0x83007332291c,0x8e007e33291c,0x81007233291b,0x74006533291a,0x640057332919,0x530047332918,0x520046342917,0x3c0032342916,0x200017342a15,0x3f0036352a15,0x210019352a14,0x352a13,0x362a12,0x362a11,0x362a10,0x372a0f,0x372a0e,0x372a0d,0x382b0d,0x382b0c,0x392a0b,0x392b0b,0x392b0a,0x3a2b09,0x3a2b08,0x3b2b07,0x3b2b06,0x3b2b05,0x3c2b05,0x3c2b04,0x3d2b03,0x3d2c03,0x3e2c02,0x3e2c01,0x3e2c00,0x3f2c00,0x402c00,0xf000f402c01,0x390039412c02,0x3f003f412c03,0x510051422c03,0x570056422c04,0x6a0069432c05,0x6f006e432c06,0x7a0079442d06,0x80007e442d07,0x8f008d452d08,0x950092452d09,0x9d009b462d09,0xa300a0462d0a,0xb000ac472d0b,0xb500b1472d0c,0xc200bd482d0d,0xc800c2482d0e,0xce00c9492d0e,0xd400ce492d0f,0xda00d44a2e0f,0xe000d94a2e10,0xeb00e34b2d11,0xeb00e44b2e11,0xf600ee4c2e12,0xfc00f24c2e13,0x10100f84d2e13]
  | 36 => #[0x10700fc4d2e14,0x11101064e2e15,0x11c010f4f2e16,0x1260118502e17,0x12b011c502e18,0x1310121502e19,0x1350125512e19,0x13c012b512f1a,0x140012f522f1a,0x1450132522e1b,0x14a0137532f1b,0x14f013b532f1c,0x1590143542f1d,0x15f0148542f1e,0x162014b552f1e,0x168014f552f1f,0x16c0153562f1f,0x1720157562f20,0x17b015f572f21,0x1840166582f22,0x18a016a582f23,0x18e016e593023,0x1940172593024,0x19601745a2f24,0x19d01795a3025,0x1a601805b3026,0x1ac01845b3027,0x1af01865c3027,0x1b5018a5c3028,0x1b8018d5d3028,0x1be01905d3029,0x1c701965e302a,0x1d0019c5f302b,0x1d901a460312c,0x1de01a560302d,0x1df01a760312d,0x1e801ad61312e,0x1f101b262312f,0x1f701b5623130,0x1fa01b7633130,0x20001ba633131,0x20201bc643131,0x20801bf643132,0x21101c3653133,0x21701c6653134,0x21801c9653234,0x22101cd663235,0x22901d1673236,0x22f01d3673237,0x23201d5683237,0x23801d7683238,0x23e01d9683239,0x24001da693239,0x24201de693339,0x24801e069333a,0x25001e36a333b,0x25601e56a333c,0x25d01e76a333d,0x26301e86a333e,0x26401ed6a343e,0x26b01ee6a343f,0x26801ed69343f,0x26a01f169353f,0x26601ec68343f]
  | 37 => #[0x26801f068353f,0x26601ef67353f,0x26401ee66353f,0x25d01ec66353e,0x25b01ea65353e,0x25901e964353e,0x25a01ed64363e,0x25201e963363d,0x24f01e862363d,0x24901e562363c,0x24701e461363c,0x24401e260363c,0x23e01e060363b,0x23b01de5f363b,0x23201d95e363a,0x23001d85d363a,0x22901d55d3639,0x22801d65c3739,0x22201d25c3738,0x21f01d15b3738,0x21601cb5a3737,0x20d01c6593736,0x20401c0583735,0x20101be573735,0x1fa01ba573734,0x1f801b8563734,0x1f101b4563733,0x1ee01b1553733,0x1e701ad553732,0x1e501ab543732,0x1e601ad543832,0x1df01a9543831,0x1d401a0533730,0x1d601a2533830,0x1d3019f523830,0x1cc019b52382f,0x1c2019451382e,0x1b8018c50382d,0x1ae01854f382c,0x1a4017d4e382b,0x19e01784e382a,0x19301704d3829,0x190016d4c3829,0x18901684c3828,0x18201634c3827,0x17f015f4b3827,0x178015a4b3826,0x16d01514a3825,0x166014c4a3824,0x167014d4a3924,0x164014a493924,0x15d0144493923,0x156013e493922,0x152013b483922,0x14b0135483921,0x140012b473920,0x138012547391f,0x12d011b46391e,0x126011546391d,0x11a010b45391c,0x113010445391b,0x10700f944391a,0xff00f3443919,0xf800ed443918]
  | 38 => #[0xf300e7433918,0xeb00e1433917,0xe400da433916,0xdd00d4433a15,0xcf00c7423a14,0xc700bf423913,0xc700c0423a13,0xb100ab413a11,0xa900a3413a10,0xa1009c413a0f,0x870083403a0d,0x7e007b403a0c,0x750073403a0b,0x3f3a04,0x3f3a03,0x3f3a02,0x3f3a01,0x670066413a08,0x70006e413a09,0x780075413a0a,0x990095423a0d,0xa1009d423a0e,0xb800b2433a10,0xbf00b9433a11,0xc600c0433a12,0xd400cd443a13,0xdc00d4443b14,0xe300db443b15,0xf000e6453a16,0xf000e7453b16,0xf700ed453b17,0x10400f8463b18,0x10b00ff463b19,0x1120105463b1a,0x11e010f473b1b,0x1250115473b1c,0x1300120483b1d,0x13b012a493b1e,0x1420130493b1f,0x14d01394a3b20,0x154013f4a3b21,0x15f01484b3b22,0x16a01514c3b23,0x17001574c3b24,0x174015a4d3b24,0x17b01604d3b25,0x18201654d3b26,0x18501684e3b26,0x18c016d4e3b27,0x19001724f3c27,0x19701774f3c28,0x1a0017e503b29,0x1a1017f503c29,0x1ab0187513c2a,0x1b2018c513c2b,0x1bc0194523c2c,0x1c6019c533c2d,0x1c9019e543c2d,0x1cf01a3543c2e,0x1d901aa553c2f,0x1e301b1563c30,0x1ec01b8573c31,0x1f601bf583c32,0x1ff01c5593c33]
  | 39 => #[0x20901cc5a3c34,0x21201d25b3c35,0x21b01d85c3c36,0x21e01da5d3c36,0x22401de5d3c37,0x22e01e35e3c38,0x23001e55f3c38,0x23701e95f3c39,0x23901eb603c39,0x24401f3613d3a,0x24201f0613c3a,0x24d01f8623d3b,0x24b01f5623c3b,0x24f01f9633d3b,0x25801fe643d3c,0x25a0200653d3c,0x2630204663d3d,0x26e020a683d3e,0x27702106c3d3e,0x270020d6c3d3d,0x26102066b3d3b,0x1fc01cb613e2f,0x1f301c5603e2e,0x1d101ac5d3e2a,0x1c801a55c3e29,0x1a60189593e25,0x193017a573e23,0x183016d563e21,0x1790164553e20,0x16f015c543e1f,0x1650153533e1e,0x1550145523e1c,0x13001244f3e18,0x10901014c3e14,0xfe00f64b3e13,0xc000bd473e0d,0x890087443e08,0x3b3d08,0x3a3d0a,0x20001393d0d,0x11000c383d0f,0x31002c373d11,0x490043373d12,0x5b0055373d13,0x6d0065363d15,0x7b0073363d16,0x89007f363d17,0x8b0081353d18,0x98008d353d19,0xa40098353d1a,0xaf00a3353d1b,0xbb00ad353d1c,0xbe00b0343d1d,0xc500b7353d1d,0xc800b9343d1e,0xd300c3343d1f,0xdd00cc343d20,0xe800d6343d21,0xf200de343d22,0xfb00e7343d23,0x10500ef343d24,0x10f00f8343d25,0x1180100343d26,0x11d0105353d26]
  | 40 => #[0x126010d353d27,0x12f0114353d28,0x138011c353d29,0x1410123353d2a,0x14a012b353d2b,0x14f012f363d2b,0x1570136363d2c,0x15f013b363c2d,0x160013d363d2d,0x1690144363d2e,0x1670142363c2e,0x16c0146373c2e,0x175014f373d2f,0x17e0155373d30,0x17c0154373c30,0x189015e383c31,0x1910164383c32,0x19d016e393c33,0x1a50174393c34,0x1a901773a3c34,0x1b1017d3a3c35,0x1bd01863b3c36,0x1c001893c3c36,0x1c8018f3c3c37,0x1d001943c3c38,0x1d401973d3c38,0x1dc019d3d3c39,0x1df019f3e3c39,0x1ea01a73f3c3a,0x1f501af403c3b,0x1f801b2413c3b,0x1ff01b6413c3c,0x20201b9423c3c,0x20d01c0433c3d,0x20e01bf443b3d,0x20f01c2443c3d,0x21001c1453b3d,0x21a01c8463b3e,0x21d01ca473b3e,0x22001cc483b3e,0x23601dc4e3b3f,0x23801de4f3b3f,0x23701db4f3a3f,0x23b01e0503b3f,0x23901dd503a3f,0x23c01de513a3f,0x23701dd523a3e,0x23901df533a3e,0x23201db533a3d,0x23501dd543a3d,0x22e01d9543a3c,0x23001db553a3c,0x22c01da563a3b,0x22501d6563a3a,0x22701d8573a3a,0x21f01d2573939,0x22001d4573a39,0x21801ce573938,0x21b01d0583938,0x21401cc583937,0x20d01c8583936,0x20601c5583935,0x20001c1583934,0x20201c3593934]
  | 41 => #[0x1fc01bf593933,0x1f501bb593932,0x1ee01b7593931,0x1e801b3593930,0x1de01ac58392f,0x1e001ad59382f,0x1dd01aa58382f,0x1d701a658382e,0x1d001a258382d,0x1ca019e58382c,0x1c3019958382b,0x1ba019257382a,0x1b4018e573829,0x1ad0189573828,0x1a70185573827,0x19d017d563826,0x1970179563825,0x1910174563824,0x187016c553823,0x186016b553723,0x1810168553822,0x177015e543721,0x170015a543720,0x161014d53371e,0x151013f52371c,0x14b013a52371b,0x141013251371a,0x1300124503718,0x126011a4f3717,0x12001154f3716,0x10500fc4d3613,0xf400ed4c3611,0xe900e24b3610,0x890072233226,0xa30087213129,0xb8009920312b,0xcb00aa1f312d,0xd100ae1e312e,0xde00b91e312f,0xf000c81d3131,0xee00c51d3031,0xfa00cf1d3032,0xff00d31c3033,0x10b00dc1c3034,0x11600e61c3035,0x12100ee1c3036,0x11f00eb1c2f36,0x12c00f71c3037,0x12a00f41c2f37,0x13400fc1c2f38,0x13f01041c2f39,0x149010c1c2f3a,0x15401141c2f3b,0x15101101c2e3b,0x15e011b1c2f3c,0x15b01181c2e3c,0x160011c1d2e3c,0x16901231d2e3d,0x16e01271e2e3d,0x177012d1e2e3e,0x179012d1f2d3e,0x17c01311f2e3e,0x18b013b212d3f,0x18f013e222d3f]
  | 42 => #[0x1930142232d3f,0x19c0148262c3f,0x1a0014b272c3f,0x1970146272c3e,0x19b0149282c3e,0x19c0149292b3e,0x1a0014c2a2b3e,0x19c014a2b2b3d,0x19f014d2c2b3d,0x19701482c2b3c,0x19801472d2a3c,0x19b014b2d2b3c,0x19c014b2e2a3c,0x19801492f2a3b,0x19c014c302a3b,0x1940147302a3a,0x198014a312a3a,0x1930149322a39,0x197014c332a39,0x18d0144332938,0x1910147342938,0x1890142342937,0x18d0145352937,0x1850141352936,0x1890144362936,0x181013f362935,0x1850143372935,0x17e013e372934,0x17c013b372834,0x1820141382934,0x17a013c382933,0x17c013d392833,0x1750138392832,0x179013b3a2832,0x17101373a2831,0x175013a3b2831,0x16e01353b2830,0x16601313b282f,0x16b01343c282f,0x163012f3c282e,0x16801333d282e,0x15e012c3d272d,0x15701273d272c,0x15c012b3e272c,0x15401263e272b,0x14d01213e272a,0x15201253f272a,0x14a01203f2729,0x143011b3f2728,0x148011f402728,0x13f0118402627,0x1380113402626,0x1350112412625,0x12e010d412624,0x1270107412623,0x12c010c422623,0x1250106422622,0x11e0101422621,0x11d00ff422521,0x11700fc422620,0x11000f742261f,0x11400fa43251f,0x10d00f443251e,0x10600ef43251d]
  | 43 => #[0xff00ea43251c,0xf800e443251b,0xf100df43251a,0xea00d8432419,0xeb00d9432519,0xe400d4432518,0xa6009f43240f,0x9f009943230e,0x98009343230d,0x92008d43230c,0x8b008743230b,0x670065422307,0x670065422207,0x61005f422206,0x3c2106,0x3b2107,0x3a2009,0x39200b,0x38200d,0x341f13,0x341f14,0x331f15,0x311f17,0x311e17,0x311e18,0x301e19,0x2f1e1a,0x2f1e1b,0x2d1e1c,0x2d1e1d,0x200002c1e1e,0x3a00262c1e1f,0x400029291d22,0x44002c281d23,0x490030271d24,0x4e0033261d25,0x4d0031251c26,0x630044251c27,0x680047241c28,0x6d004a231c29,0x72004d221c2a,0x760051211c2b,0x7c0054201c2c,0x76004e201b2c,0x7b00511f1b2d,0x8000551e1b2e,0x8500581d1b2f,0x8b005c1c1b30,0x90005f1b1b31,0x8a00591b1a31,0x950060191a33,0x9a0063181a34,0xa00066171a35,0xaf0072171a36,0x9f0063161936,0xa50066151937,0xaa006a141938,0xa90066131839,0x94004814113b,0x9e005114123b,0x8f004615113a,0x8a0043161139,0x860041171138,0x750036171137]
  | 44 => #[0x7e003c1a1036,0x6c00311a1035,0x7600381c1034,0x63002c1c1033,0x66002d1d0f33,0x5100201d0f32,0x5e00291f0f31,0x48001b1f0f30,0x5b0028200f30,0x30000d200e2f,0x570026210f2f,0x46001a220e2e,0x430019230e2d,0x210007230e2c,0x400018240e2c,0x1c0005240e2b,0x3d0017250e2b,0x170004250e2a,0x250d2a,0x260d29,0x270d28,0x280d27,0x290d26,0x2a0d25,0x2b0d24,0x2c0c23,0x2c0c22,0x2d0c21,0x2e0c20,0x2e0c1f,0x2f0b1f,0x2f0b1e,0x300b1d,0x310b1c,0x320b1a,0x330b19,0x330b18,0x340b17,0x350a16,0x360a15,0x360a14,0x370a12,0x370912,0x380a11,0x39090f,0x3a090d,0x3b090b,0x3c0809,0x3d0807,0x220020400604,0x5a004a41060a,0x58004441050a,0x5d004541050b,0x61004641050c,0x66004641050d,0x6b004741050e,0x70004741050f,0x6d003a41040f,0x71003a410410,0x76003a410411,0x7b003a410412,0x7f003a410413,0x84003a410414,0x88003a410415]
  | 45 => #[0x8d003a410416,0x89003a400417,0x81002c400317,0x86002c400318,0x8a002c400319,0x8f002c40031a,0x93002c40031b,0x8e002b3f031c,0x81001d3f021c,0x92002b3f031d,0x97002b3f031e,0x89001d3f021e,0x8d001d3f021f,0x84001d3e021f,0x88001d3e0220,0x8c001d3e0221,0x90001d3e0222,0x87001c3d0222,0x8b001c3d0223,0x70000e3d0123,0x73000e3d0124,0x6d000d3c0125,0x66000c3b0126,0x6a000d3b0127,0x3a0028,0x64000c3a0128,0x68000c3a0129,0x390029,0x39002a,0x39002b,0x38002b,0x38002c,0x37002d,0x37002e,0x36002e,0x36002f,0x35002f,0x350030,0x340031,0x330032,0x320033,0x310034,0x300035,0x2f0036,0x2e0037,0x2d0037,0x2d0038,0x2c0038,0x2c0039,0x2b0039,0x2a003a,0x29003a,0x29003b,0x28003b,0x27003c,0x26003c,0x25003c,0x25013d,0x24003d,0x24013d,0x23013e,0x22013e,0x21013e,0x21023e]
  | 46 => #[0x1f023f,0x1e023f,0x1d033f,0x1c033f,0x1b033f,0x1b043f,0x1a043f,0x1a043e,0x19043e,0x19053e,0x18053d,0x18063d,0x18063c,0x18063b,0x17063b,0x18063a,0x17063a,0x17073a,0x18073a,0x180739,0x170739,0x180738,0x180837,0x180836,0x190835,0x190834,0x190833,0x190933,0x1a0932,0x1a0931,0x1b0930,0x1c092e,0x1c0a2e,0x1d0a2c,0x1e0a2b,0xb700ac48130d,0xd600c44a1311,0xfe00e14d1416,0x10300e34d1417,0x11100eb4e1419,0x11c00f44f151a,0x12100f64f151b,0x12f00fc50151d,0x13e010751161f,0x1430108511620,0x1420102511520,0x151010c521622,0x156010d521623,0x15f010f531624,0x1640110531625,0x1650117531725,0x16a0118531726,0x1700118531727,0x178011a541728,0x17d011b541729,0x182011b54172a,0x187011b54172b,0x18a012454182b,0x18f012454182c,0x194012454182d,0x199012554182e,0x19e012554182f,0x1a40126541830,0x1a90126541831]
  | 47 => #[0x1ab012e541931,0x1b1012f541932,0x1b6012f541933,0x1bb012f541934,0x1b9012f531934,0x1c10137531a35,0x1be012f531935,0x1c60138531a36,0x1c90137521a37,0x1ce0138521a38,0x1cb0137511a38,0x1ce013f511b38,0x1d40140511b39,0x1d70140501b3a,0x1da013f4f1b3b,0x1e001474e1c3c,0x1dd01464d1c3c,0x1e301474d1c3d,0x1e001464c1c3d,0x1e601474c1c3e,0x1e301464b1c3e,0x1e6014d4b1d3e,0x1e4014c4a1d3e,0x1e1014b491d3e,0x1e7014c491d3f,0x1e4014b481d3f,0x1e2014a471d3f,0x1df014f451e3f,0x1dc014d441e3f,0x1da014c431e3f,0x1da0151421f3f,0x1d70150411f3f,0x1ce014c401f3e,0x1ca014b3f1f3e,0x1c701493e1f3e,0x1ca014f3e203e,0x1c0014a3d203d,0x1bc01483c203d,0x1b901463b203d,0x1b201433b203c,0x1ae01413a203c,0x1b101463a213c,0x1a7014139213b,0x1a3013e38213b,0x19c013b38213a,0x198013837213a,0x1910135372139,0x18d0132362139,0x1900136362239,0x1880132362238,0x184012f352238,0x17d012b352237,0x1710124342236,0x165011c332235,0x1680120332335,0x160011b332334,0x1530112322333,0x14b010d322332,0x1430108322331,0x13600fe312330,0x1380101312430,0x13000fb31242f,0x12800f531242e,0x11f00ef31242d]
  | 48 => #[0x11a00ea30242d,0x11100e430242c,0x10800dd30242b,0xff00d630242a,0x10100d930252a,0xf800d2302529,0xf600cf302429,0xee00cb302528,0xe500c3302527,0xdb00bb302526,0xd100b3302525,0xc700aa302524,0xbe00a4302623,0xb10098302522,0xb3009a302622,0xb10099312621,0xa5008f312620,0x9a008531261f,0x8d007a31261e,0x80006e31261d,0x71006031261c,0x6f005f32261b,0x61005332271a,0x4f0042322719,0x38002c322718,0x37002c332717,0x70002332716,0x342714,0x342713,0x352812,0x352811,0x36280f,0x38280b,0x392909,0x3a2907,0xbc00b8482b0c,0xe400dd4b2b10,0x1480134532c1b,0x152013d542d1c,0x1740158572d20,0x18c016a592d23,0x19501725a2e24,0x1bf018f5e2e29,0x1c801945f2e2a,0x1e001a5612f2d,0x23b01d1683039,0x24b01da69313b,0x25101dc69313c,0x25701dd69313d,0x25901e169323d,0x25f01e369323e,0x26301e368323f,0x25e01e465333f,0x25501e164333e,0x25501e463343e,0x25301e362343e,0x24a01df61343d,0x24801de60343d,0x24101db60343c,0x23f01da5f343c,0x24001dd5f353c,0x23e01dc5e353c,0x23601d65e343b,0x23701d95e353b]
  | 49 => #[0x23501d75d353b,0x22c01d35c353a,0x22a01d15b353a,0x22301ce5b3539,0x22101cc5a3539,0x21a01c95a3538,0x21701c7593538,0x20e01c2583537,0x20501bc573536,0x20601bf573636,0x1fc01b6563535,0x1fd01b9563635,0x1f401b3553634,0x1f101b1543634,0x1ea01ad543633,0x1e101a6533632,0x1de01a4523632,0x1d701a0523631,0x1cd0199513630,0x1c4019250362f,0x1ba018b4f362e,0x1b301864f362d,0x1b001834e362d,0x1b101854e372d,0x1aa01804e372c,0x1a7017d4d372c,0x1a001784d372b,0x19d01754c372b,0x19601704c372a,0x18c01684b3729,0x18501634b3728,0x17a015b4a3727,0x17301554a3726,0x1700152493726,0x169014d493725,0x15e0143483724,0x157013e483723,0x14c0134473722,0x1460130473821,0x142012c463821,0x13a0125463720,0x13b0126463820,0x12f011c45381f,0x128011645381e,0x121011045381d,0x11c010b44381d,0x115010544381c,0x10d00ff44381b,0x10100f343381a,0xfa00ed433819,0xed00e1423818,0xe500da423817,0xdd00d4423816,0xd600cd423815,0xc800bf413814,0xc000b8413813,0xb800b1413812,0xa0009b403910,0x98009340390f,0x8f008b40390e,0x5300513f3909,0x4700463f3908,0x3b003a3f3907,0x2d002c3f3906]
  | 50 => #[0x1b001a3f3905,0x680066413b08,0x70006e413b09,0x780076413b0a,0x990096423b0d,0xa1009d423b0e,0xb800b3433b10,0xbf00b9433b11,0xc700c0433b12,0xd500cd443b13,0xdd00d5443c14,0xe400db443c15,0xf100e7453c16,0xf800ee453c17,0x10400f9463c18,0x10b00ff463c19,0x1130105463c1a,0x11e0110473c1b,0x1250116473c1c,0x1310121483c1d,0x13c012b493c1e,0x1430131493c1f,0x14e013a4a3c20,0x15501404a3c21,0x16001494b3c22,0x16a01524c3c23,0x17101584c3c24,0x175015b4d3c24,0x17c01614d3c25,0x18301664d3c26,0x18601694e3c26,0x18d016f4e3c27,0x1ca01a0543d2d,0x1d001a5543d2e,0x1da01ac553d2f,0x1e401b3563d30,0x1ed01ba573d31,0x1f701c1583d32,0x20001c7593d33,0x20a01ce5a3d34,0x21301d45b3d35,0x21c01da5c3d36,0x21f01dc5d3d36,0x22601e05d3d37,0x22f01e65e3d38,0x23101e85f3d38,0x23801eb5f3d39,0x23b01ed603d39,0x27802136c3e3e,0x27202106c3e3d,0x26202096b3e3b,0xcd00c9483d0e,0x890087443d08,0xae00a2353c1b,0xbc00ae343c1d,0xc400b6353c1d,0xd200c2343c1f,0xdc00cb343c20,0xe700d4343c21,0xf000dd343c22,0xfa00e6343c23,0x10400ee343c24,0x10d00f6343c25,0x11700fe343c26]
  | 51 => #[0x11c0104353c26,0x125010b353c27,0x12e0113353c28,0x137011a353c29,0x1400122353c2a,0x1490129353c2b,0x14e012e363c2b,0x1560135363c2c,0x174014d373c2f,0x1a40172393b34,0x1b0017b3a3b35,0x1bb01843b3b36,0x1bf01873c3b36,0x1c7018d3c3b37,0x1cf01923c3b38,0x1d201953d3b38,0x1da019a3d3b39,0x1dd019d3e3b39,0x1e801a53f3b3a,0x1f301ad403b3b,0x1f601af413b3b,0x1fe01b4413b3c,0x20101b6423b3c,0x20b01bd433b3d,0x20c01bd443a3d,0x20f01bf453a3d,0x21901c5463a3e,0x21b01c7473a3e,0x21e01c9483a3e,0x23501d84f393f,0x23801da50393f,0x23a01db51393f,0x23501da52393e,0x23801dc53393e,0x23101d853393d,0x23301da54393d,0x22c01d654393c,0x22f01d855393c,0x22a01d756393b,0x22201d056383a,0x22401d257383a,0x21d01cf573839,0x21701cb573838,0x21901cd583838,0x21201ca583837,0x20c01c6583836,0x20501c2583835,0x1fe01be583834,0x20101c1593834,0x1fa01bd593833,0x1f301b7593732,0x1f401b9593832,0x1ec01b3593731,0x1e501af593730,0x1dc01a858372f,0x1df01ab59372f,0x1d601a458372e,0x1cf01a058372d,0x1c9019c58372c,0x1c2019858372b,0x1b9019157372a,0x1b3018c573729,0x1ac0188573728,0x1a60184573727]
  | 52 => #[0x1a50182573627,0x19c017b563626,0x1950176563625,0x18f0172563624,0x186016a553623,0x1800165553622,0x1700159543620,0x160014c53361e,0x150013e52361c,0x149013952351b,0x140013151361a,0x12f0122503518,0x12501194f3517,0x11f01144f3516,0x10400fc4d3513,0xf300ed4c3511,0xe800e24b3510,0x84006c233026,0xa00085213029,0xb20093202f2b,0xc600a41f2f2d,0xcc00a81e2f2e,0xd900b31e2f2f,0xeb00c21d2f31,0xe800bf1d2e31,0xf500c91d2e32,0xfa00cd1c2e33,0x10600d61c2e34,0x11100df1c2e35,0x11c00e81c2e36,0x11a00e51c2d36,0x12700f11c2e37,0x12500ee1c2d37,0x12f00f61c2d38,0x13a00fe1c2d39,0x14401051c2d3a,0x14e010d1c2d3b,0x14c01091c2c3b,0x15601111c2c3c,0x15a01151d2c3c,0x164011c1d2c3d,0x16901201e2c3d,0x17201261e2c3e,0x17401261f2b3e,0x1850133212b3f,0x1890137222b3f,0x193013d252a3f,0x1970140262a3f,0x198014027293f,0x197014129293e,0x19b01442a293e,0x19701422b293d,0x194013f2b283d,0x19a01462c293d,0x19401402d283c,0x19701432e283c,0x19301422f283b,0x197014530283b,0x18f014030283a,0x193014331283a,0x190013f31273a,0x18c013e322739,0x1900141332739,0x189013d332738]
  | 53 => #[0x18c0140342738,0x185013b342737,0x189013f352737,0x181013a352736,0x185013d362736,0x183013a362636,0x17b0135362635,0x17f0139372635,0x1770134372634,0x17c0137382634,0x1740133382633,0x1780136392633,0x1710132392632,0x17501353a2632,0x16d01313a2631,0x16b012d3a2531,0x17201343b2631,0x16a01303b2630,0x16101283b252f,0x165012b3c252f,0x15e01273c252e,0x162012b3d252e,0x15b01263d252d,0x15401213d252c,0x15801253e252c,0x14f011e3e242b,0x15101203e252b,0x14a011c3e252a,0x14d011d3f242a,0x14601183f2429,0x13e01143f2428,0x1430118402428,0x13c0113402427,0x135010e402426,0x132010d412425,0x12c0108412424,0x1250103412423,0x1280105422323,0x1210100422322,0x11a00fc422321,0x11300f6422320,0x10c00f142231f,0x11100f643231f,0x10a00f143231e,0x10400ec43231d,0xfd00e743231c,0xfc00e543221c,0xf500e043221b,0xee00db43221a,0xe800d5432219,0xe100d0432218,0x9e009743210e,0x97009243210d,0x90008b43200c,0x8a008643200b,0x660064422007,0x60005f422006,0x3c1e06,0x3b1e07,0x3a1e09,0x391d0b,0x381d0d,0x351d12,0x341c13]
  | 54 => #[0x341c14,0x331c15,0x311c17,0x311c18,0x301c19,0x301c1a,0x2f1b1a,0x2f1b1b,0x2d1b1c,0x2d1b1d,0x2c1b1e,0x2b00172a1b21,0x260012291a22,0x2c0016281a23,0x32001a271a24,0x38001e261a25,0x4c002e261926,0x3e0023251a26,0x570038251a27,0x550034241928,0x5a0037231929,0x5f003b22192a,0x64003e21192b,0x69004120192c,0x62003a20182c,0x67003e1f182d,0x6c00411e182e,0x7200441d182f,0x7700481c1830,0x7d004b1b1831,0x7500441b1731,0x80004b191733,0x86004e181734,0x8b0051171735,0x910055161736,0x89004d161636,0x8e0050151637,0x940053141638,0x9a0057131639,0x6d0029140e3b,0x7c0034140f3b,0x680026150e3a,0x630024160e39,0x5e0022170e38,0x450014170e37,0x53001c1a0d36,0x39000e1a0d35,0x4a00181c0d34,0x2c00091c0d33,0x2d00091d0c33,0x1d0c32,0x2100051f0c31,0x1f0c30,0x1b0004200c30,0x210b2f,0x220b2e,0x230b2d,0x230b2c,0x240b2c,0x240b2b,0x250b2b,0x250b2a,0x250a2a,0x260a29]
  | 55 => #[0x270a28,0x280a27,0x290a26,0x290925,0x2a0a25,0x2a0a24,0x2b0924,0x2c0923,0x2c0922,0x2d0921,0x2e0920,0x2e091f,0x2f081f,0x2f081e,0x30081d,0x31081c,0x32081a,0x330819,0x330818,0x340817,0x350716,0x360715,0x360714,0x370712,0x370612,0x380611,0x39060f,0x3a060d,0x3b060b,0x3c0509,0x3d0507,0x1e001a400304,0x4f003841020a,0x53003841020b,0x57003841020c,0x5b003841020d,0x5f003841020e,0x63003841020f,0x5a003841010f,0x5d0038410110,0x600038410111,0x630038410112,0x660038410113,0x690038410114,0x380038410015,0x6c0038410115,0x6f0038410116,0x400017,0x400018,0x400019,0x40001a,0x40001b,0x3f001c,0x3f001d,0x3f001e,0x3f001f,0x3e001f,0x3e0020,0x3e0021,0x3e0022,0x3d0022,0x3d0023,0x3d0024,0x3c0025]
  | 56 => #[0x3b0026,0x3b0027,0x3a0029,0x3a0004320133,0x300002310134,0x240001300135,0x1100002f0136,0x2e0137,0x58000b2d0237,0x60000c2d0238,0x53000a2c0238,0x5c000b2c0239,0x4f00082b0239,0x4a00072a023a,0x7900162a033a,0x6f001329033a,0x45000629023b,0x6c001228033b,0x6a001127033c,0x5d000d26033c,0x78001825043c,0x81001b25043d,0x76001724043d,0x75001623043e,0x6a001322043e,0x5d000f21043e,0x7f001d21053e,0x7e001c20053f,0x7300181f053f,0x79001d1d063f,0x6d00181c063f,0x6000131b063f,0x7c00211b073f,0x70001b1a073f,0x6100161a073e,0x6e001d19083e,0x4c000f18083d,0x68001d18093d,0x56001518093c,0x3e000c18093b,0x1f000317093b,0x5b0019180a3b,0x45000f180a3a,0x17093a,0x2a0006170a3a,0x230004180a39,0x170a39,0x180a38,0x180b37,0x180b36,0x190b35,0x190b34,0x190b33,0x190c33,0x1a0c32,0x1a0c31,0x1b0c30,0x1b0d30,0x1c0d2e,0x1d0d2c,0x1e0d2b,0xb800b048160d,0xd800c94a1611,0x10100e94d1716]
  | 57 => #[0x10600ec4d1717,0x11500f54e1719,0x12000fe4f181a,0x12501014f181b,0x133010950181d,0x141011051181f,0x1460112511820,0x156011d521922,0x15b011e521923,0x1640122531924,0x1690123531925,0x170012a531a26,0x1730126531927,0x175012c531a27,0x17e012f541a28,0x1830130541a29,0x1880131541a2a,0x18e0132541a2b,0x1900138541b2b,0x1950139541b2c,0x19a013a541b2d,0x1a0013b541b2e,0x1a5013c541b2f,0x1ab013d541b30,0x1b0013e541b31,0x1b20145541c31,0x1b80145541c32,0x1be0146541c33,0x1c30147541c34,0x1c00146531c34,0x1c60147531c35,0x1ce014f531d36,0x1d1014e521d37,0x1d6014f521d38,0x1d4014e511d38,0x1d9014f511d39,0x1df0156501e3a,0x1e201564f1e3b,0x1e501554e1e3c,0x1e6015b4d1f3c,0x1ec015c4d1f3d,0x1e9015b4c1f3d,0x1ef015c4c1f3e,0x1ec015b4b1f3e,0x1ea015a4a1f3e,0x1ec01614a203e,0x1ea015f49203e,0x1ed015f48203f,0x1eb015e47203f,0x1e8015d46203f,0x1e2015f43213f,0x1e0015d42213f,0x1dd015c41213f,0x1e0016141223f,0x1d3015c3f223e,0x1d001593e223e,0x1c501553d223d,0x1c8015a3d233d,0x1c501583c233d,0x1c101553b233d,0x1ba01523b233c,0x1b701503a233c,0x1ac014a39233b,0x1af014f39243b]
  | 58 => #[0x1ab014c38243b,0x1a4014838243a,0x1a0014637243a,0x1980142372439,0x195013f362439,0x18d013b362438,0x1890138352438,0x1840137352537,0x176012c342436,0x178012f342536,0x16c0127332535,0x1640122332534,0x1580119322533,0x15a011d322633,0x1500114322532,0x1520117322632,0x14a0112322631,0x13d0108312630,0x134010231262f,0x12c00fb31262e,0x12300f531262d,0x11e00f030262d,0x11700ec30272c,0x10e00e630272b,0x10500de30272a,0xfc00d7302729,0xf200d0302728,0xe900c8302727,0xdf00c0302726,0xe100c2302826,0xd700ba302825,0xcd00b1302824,0xc200a8302823,0xb7009f302822,0xb4009d312821,0xa90094312820,0x9d008931281f,0x9f008b31291f,0x93008031291e,0x84007231281d,0x86007431291d,0x77006731291c,0x75006632291b,0x66005832291a,0x540047322919,0x3e0032322918,0x3d0032332917,0x1a0011332916,0x342a14,0x342a13,0x352a12,0x352a11,0x362a0f,0x372b0d,0x382a0b,0x382b0b,0x392b09,0x3a2b07,0x7a0079442c06,0xbd00b8482d0c,0xe600df4b2e10,0x1490136532e1b,0x153013f542f1c,0x175015a572f20]
  | 59 => #[0x18d016d592f23,0x19701755a3024,0x1c101935e3029,0x1ca01995f302a,0x1e201aa61312d,0x23f01dd683339,0x24e01e269333b,0x25401e469333c,0x25a01e669333d,0x26101e769333e,0x26201eb69343e,0x26401eb67343f,0x26101ec65353f,0x25701e863353e,0x25801eb63363e,0x25601ea62363e,0x25401e662353e,0x24d01e661363d,0x24b01e560363d,0x24201e15f363c,0x24001df5e363c,0x23901dc5e363b,0x23701db5d363b,0x22e01d65c363a,0x22b01d45b363a,0x22501d15b3639,0x22601d45b3739,0x22401d25a3739,0x21d01cf5a3738,0x21a01cd593738,0x21101c7583737,0x20801c1573736,0x1fe01bb563735,0x1f501b5553734,0x1f201b3543734,0x1eb01af543733,0x1e201a9533732,0x1e001a8523832,0x1d901a4523831,0x1cf019b513730,0x1d0019d513830,0x1c6019650382f,0x1bc018e4f382e,0x1b5018a4f382d,0x1b201874e382d,0x1ab01824e382c,0x1a8017f4d382c,0x1a1017a4d382b,0x19e01774c382b,0x19701724c382a,0x18d016a4b3829,0x18601654b3828,0x17b015c4a3827,0x17401574a3826,0x1710153493826,0x16a014e493825,0x15f0145483824,0x1600146483924,0x1590140483923,0x14e0137473922,0x1470131473921,0x143012d463921,0x13b0127463920,0x130011d45391f]
  | 60 => #[0x129011745391e,0x121011145391d,0x11d010c44391d,0x115010644391c,0x10e010044391b,0x10200f443391a,0xfa00ee433919,0xed00e2423918,0xe600db423917,0xde00d4423916,0xd700ce423a15,0xc900c1413a14,0xc000b9413913,0xc100b9413a13,0xb900b2413a12,0xa1009b403a10,0x980093403a0f,0x90008b403a0e,0x5300513f3a09,0x4800463f3a08,0x3b003a3f3a07,0x2d002c3f3a06,0x1b001a3f3a05,0x3f3c00,0x403b00,0x10000f403c01,0x1c001c403c02,0x280027403c03,0x320032403c04,0x3d003c403c05,0x470046403c06,0x51004f403c07,0x5a0059403c08,0x640062403c09,0x6d006b403c0a,0x81007e413c0b,0x890086413c0c,0x91008d413c0d,0x990095413c0e,0xa900a5423c0f,0xb100ac423c10,0xb900b3423c11,0xc100ba423c12,0xcf00c8433c13,0x1220113463d1c,0x12d011d473d1d,0x1390128483d1e,0x140012d483d1f,0x14b0137493d20,0x152013d493d21,0x15d01474a3d22,0x164014c4a3d23,0x16e01564b3d24,0x179015f4c3d25,0x18001644c3d26,0x18a016d4d3d27,0x19501754e3d28,0x19c017a4e3d29,0x19f017e4f3d29,0x1a601834f3d2a,0x1b0018b503d2b,0x1b70190503d2c,0x1ba0193513d2c,0x1c10198513d2d]
  | 61 => #[0x1ce01a2533d2e,0x1d401a7533d2f,0x24901f7603e3b,0x24c01f8613e3b,0x25501fe623e3c,0x25701ff633e3c,0x25e0202633e3d,0x2600204643e3d,0x2620206653e3d,0x2690209653e3e,0x26b020a663e3e,0x26d020c673e3e,0x274020e673e3f,0x2760210683e3f,0x1b801975b3d27,0x1a8018b5a3d25,0x19f0184593d24,0x195017c583d23,0x18f0177583d22,0x17c0167563d20,0x172015e553d1f,0x1680156543d1e,0x15e014d533d1d,0x1580148533d1c,0x14e013f523d1b,0x148013a523d1a,0x1440136513d1a,0x13a012d503d19,0x1330128503d18,0x129011e4f3d17,0x12301194f3d16,0x11e01144e3d16,0x118010f4e3d15,0x113010a4d3d15,0x10d01054d3d14,0xf700f04b3d12,0xe500e04a3d10,0xdf00da4a3d0f,0xc700c3483d0d,0x3c3c06,0x3a3c08,0x393c0b,0x393c0c,0x383c0d,0x30002383c0e,0xa0007373c0f,0x11000c373c10,0x170010363c11,0x2f0029363c12,0x480042363c13,0x5b0054363c14,0x5d0055353c15,0x6d0065353c16,0x7c0073353c17,0x7e0075343c18,0x8c0082343c19,0x99008e343c1a,0xb100a4343c1c,0xc000b1333c1e,0xfd00e7333b24,0x11000f7333b26,0x1190100333b27,0x1230107333b28,0x12c010f333b29]
  | 62 => #[0x1350117333b2a,0x1430123343b2b,0x14c012a343b2c,0x1540131343b2d,0x15d0138343b2e,0x162013c353b2e,0x16a0143353b2f,0x173014a353b30,0x17f0154363b31,0x188015b363b32,0x1900161363b33,0x1940165373b33,0x19b0169373a34,0x1a70172383a35,0x1af0178383a36,0x1b3017b393a36,0x1bb0181393a37,0x1be01843a3a37,0x1c6018a3a3a38,0x1ca018d3b3a38,0x1d201923b3a39,0x1d501953c3a39,0x1dd019a3c3a3a,0x1e0019d3d3a3a,0x1e801a23d3a3b,0x1eb01a53e3a3b,0x1ef01a83f3a3b,0x1f601ac3f3a3c,0x1fa01af403a3c,0x20101b4403a3d,0x20201b341393d,0x20501b542393d,0x20f01bc43393e,0x21201be44393e,0x21501c045393e,0x21f01c646393f,0x22101c847393f,0x22401ca48393f,0x22601cc49393f,0x22901ce4a393f,0x22b01d04b393f,0x22a01cd4b383f,0x22c01cf4c383f,0x22f01d14d383f,0x23101d34e383f,0x22a01cf4e383e,0x22c01d14f383e,0x22f01d350383e,0x23101d551383e,0x22a01d151383d,0x22d01d352383d,0x22601d052383c,0x22401cd52373c,0x22801d253383c,0x22701cf53373c,0x22001cb53373b,0x22201cd54373b,0x21b01ca54373a,0x21e01cc55373a,0x21701c8553739,0x21001c5553738,0x21301c7563738,0x20c01c3563737,0x20501bf563736]
  | 63 => #[0x1f201b4573633,0x1ec01b0573632,0x1e501ac573631,0x1df01a8573630,0x1d801a457362f,0x1d201a057362e,0x1cb019c57362d,0x1ca019a57352d,0x1c5019857362c,0x1bd019257352b,0x1b4018b56352a,0x1ae0186563529,0x1a70182563528,0x1a1017e563527,0x1970176553526,0x1910172553525,0x18b016d553524,0x188016a543524,0x1810165543523,0x1810164543423,0x17b0161543522,0x175015c543521,0x1710158533421,0x16b0153533420,0x165014e53341f,0x15b014652341e,0x155014152341d,0x14b013951341c,0x145013451341b,0x13b012b50341a,0x1350126503419,0x12a011d4f3418,0x12001144e3417,0x11a010e4e3316,0x11401094e3315,0x10900ff4d3314,0xfe00f54c3313,0xf800f14c3312,0xf300eb4b3312,0xed00e64b3311,0xe200db4a3310,0xdc00d64a330f,0xd000cb49330e,0xcb00c649330d,0xbe00ba48330c,0xb900b548330b,0xac00a947330a,0xa400a146330a,0x9e009c463209,0x990097463208,0x90008e453208,0x8a0089453207,0x7b007a443206,0x6a0069433205,0x650064433204,0x570057423204,0x520051423203,0x3a003a413202,0x380038413201,0x403200,0x3f3200,0x3f3100,0x3e3101,0x3d3101]
  | 64 => #[0x3d3102,0x3c3103,0x3b3104,0x3b3105,0x3a3105,0x3a3106,0x393107,0x393108,0x383108,0x383109,0x37310a,0x36300b,0x36310c,0x35310c,0x35300d,0x34300d,0x34300e,0x33300f,0x333010,0x323010,0x323011,0x313012,0x303013,0x303014,0x2f3014,0x2f3015,0x2e2f15,0x2e3016,0x2d3017,0x2d2f17,0x2c2f18,0x2c2f19,0x2b2f19,0x2b2f1a,0x2a2f1b,0x2a2f1c,0x292f1c,0x292f1d,0x282f1e,0x272f1f,0x272e1f,0x330023272f20,0x3d002c262f21,0xa0002252e21,0x41002f252e22,0x4a0037242e23,0x63004e242e24,0x53003e232e24,0x6a0054232e25,0x710059222e26,0x84006b222e27,0x78005f212e27,0x8a0070212e28,0x87006c212d28,0x910075202e29,0x9e0080202d2a,0x9400761f2d2a,0xa400851f2d2b,0xb300921f2d2c,0xaa00891e2d2c,0xb900961e2d2d,0xbe009a1d2d2e,0xcc00a61d2d2f,0xd900b11d2d30]
  | 65 => #[0xd700ae1d2c30,0xdc00b21c2c31,0xe900bc1c2c32,0xee00c01b2c33,0xfa00ca1b2c34,0x10600d31b2c35,0x11100dd1b2c36,0x10b00d71a2c36,0x10900d41a2b36,0x11400dd1a2b37,0x11f00e51a2b38,0x12a00ed1a2b39,0x13500f51a2b3a,0x13200f21a2a3a,0x13f00fd1a2b3b,0x13c00f91a2a3b,0x14100fe1b2a3b,0x14b01051b2a3c,0x155010c1b2a3d,0x15a01101c2a3d,0x157010d1c293d,0x16101131c293e,0x16501171d293e,0x16a011b1e293e,0x17301211e293f,0x17401211f283f,0x17701251f293f,0x179012420283f,0x17d012821283f,0x181012b22283f,0x185012f23283f,0x182012b23273f,0x186012e24273f,0x18a013125273f,0x182012c25273e,0x186012f26273e,0x18a013327273e,0x187012e27263e,0x18b013228263e,0x183012d28263d,0x187013029263d,0x18b01332a263d,0x182012e2a263c,0x18601322b263c,0x18801312c253c,0x18201302c263b,0x18601332d263b,0x184012f2d253b,0x18801332e253b,0x17f012e2e253a,0x18401312f253a,0x1800130302539,0x179012b312438,0x17c012f312538,0x1750129322437,0x17a012d332437,0x1720128332436,0x16e0127342435,0x172012a352435,0x16b0126352434,0x16f0129362434,0x1670125362433,0x1690125372333,0x1620120372332]
  | 66 => #[0x15f011f382331,0x1630123392331,0x15b011e392330,0x154011a39232f,0x158011e3a232f,0x15101193a232e,0x14c01153b222d,0x14501103b222c,0x14a01143c222c,0x14201103c222b,0x140010f3d222a,0x139010a3d2229,0x13d010f3e2229,0x136010a3e2228,0x12d01023e2127,0x13201073f2127,0x12b01023f2126,0x12400fd3f2125,0x12300fd402124,0x11c00f8402123,0x11500f3402122,0x10e00ee402121,0x11100f1412021,0x10a00ec412020,0x10300e741201f,0xfd00e241201e,0x10200e742201e,0xfb00e242201d,0xf400dc42201c,0xed00d742201b,0xe700d242201a,0xdf00cb421f19,0xd800c6421f18,0xd100c0421f17,0xd700c6431f17,0xd100c1431f16,0xca00bc431f15,0xc400b7431f14,0xbd00b1431f13,0xb700ac431f12,0xb600ab431e12,0xaf00a5431e11,0xa900a0431e10,0x9a0092421e0f,0xa2009a431e0f,0x93008c421e0e,0x8d0087421e0d,0x860081421e0c,0x7f007b421e0b,0x790075421e0a,0x780074421d0a,0x72006f421d09,0x6c0069421d08,0x580056411d07,0x51004f411d06,0x4a0049411d05,0x440043411d04,0x3e003d411d03,0x230023401d03,0x190019401d02,0xe000e401c01,0x401c00,0x3f1c00,0x3f1c01]
  | 67 => #[0x3e1c02,0x3e1c03,0x3d1c04,0x3d1b05,0x3d1b06,0x3c1b07,0x3c1b08,0x3b1b08,0x3b1b09,0x3a1b0a,0x3a1b0b,0x391b0c,0x391b0d,0x391a0d,0x381a0e,0x381a0f,0x371a0f,0x371a10,0x371a11,0x361a11,0x361a12,0x351912,0x351a13,0x351a14,0x341915,0x331916,0x331917,0x321917,0x321918,0x311919,0x31191a,0x30181a,0x30181b,0x2f181c,0x2e181c,0x2e181d,0x2d181e,0x2a00172d181f,0x2c181f,0x2d00182c1820,0x2b1820,0x2f001a2b1821,0x2a1721,0x2800132a1722,0x46002b2a1723,0x2c0015291723,0x49002d291724,0x310018281724,0x4d002e281725,0x36001b271725,0x500031271726,0x3a001e261726,0x540033261727,0x580035251728,0x50002e251628,0x540030241629,0x58003323162a,0x5d003622162b,0x62003821162c,0x59003021152c,0x74004721162d,0x66003b20162d,0x71004220152e,0x6300361f152e]
  | 68 => #[0x7500441f152f,0x6800391e152f,0x6d003c1d1530,0x7e00491d1531,0x72003f1c1531,0x6800371c1431,0x6e003a1b1432,0x7f00471b1433,0x73003d1a1433,0x8400491a1434,0x780040191434,0x7d0043181435,0x8e004e181436,0x830045171436,0x79003d171336,0x8a0048171337,0x7e0040161337,0x830042151338,0x890045141339,0x8e004813133a,0x84003f13123a,0x8e004312113c,0x83003b11113c,0x93004511113d,0x88003d10113d,0x9c004710103f,0x8f003c100f3f,0x810031100e3f,0x6f0027100e3e,0x5b001b100d3e,0x41000f100d3d,0x550018110d3d,0x110c3c,0x300008120c3c,0x120c3b,0x260005130c3b,0x130b3b,0x140b3a,0x140b39,0x150b39,0x160b38,0x160b37,0x170a37,0x180a37,0x180a36,0x190a36,0x190a35,0x1a0934,0x1a0a34,0x1b0a34,0x1c0933,0x1c0932,0x1d0931,0x1e0931,0x1e0930,0x1f082f,0x20082f,0x20082e,0x21082e,0x21082d,0x22082d,0x22082c,0x23082b,0x24082a]
  | 69 => #[0x24072a,0x250729,0x260728,0x270727,0x270726,0x280726,0x280625,0x290625,0x290624,0x2a0624,0x2a0623,0x2b0623,0x2b0622,0x2b0621,0x2c0621,0x2c0620,0x2d0620,0x2d061f,0x2e051f,0x2e051e,0x2f051d,0x2f051c,0x30051c,0x31051b,0x31051a,0x31041a,0x320419,0x320418,0x330417,0x340417,0x340416,0x340415,0x350415,0x350414,0x360413,0x360412,0x360312,0x370311,0x380310,0x38030f,0x39030e,0x39030d,0x39020d,0x3a030c,0x3a030b,0x3b020a,0x3b0209,0x3c0208,0x3c0207,0x3d0206,0x3d0205,0x3d0104,0x3e0104,0x3e0103,0x3e0102,0x3f0101,0x3f0100,0x3f0000,0x400100,0x80007400101,0x400001,0x400002,0x400003,0x380038410004]
  | 70 => #[0x380038410005,0x380038410006,0x380038410007,0x380038410008,0x380038410009,0x4f004f42000a,0x4f004f42000b,0x4f004f42000c,0x4f004f42000d,0x4f004f42000e,0x4f004f42000f,0x4f004f420010,0x4f004f420011,0x4f004f420012,0x4f004f420013,0x4f004f420014,0x4f004f420016,0x71000d3b0129,0x97001c3b022a,0x9b001c3b022b,0x93001b3a022b,0x97001b3a022c,0x94001a39022d,0x90001a38022e,0xa8002838032e,0xad002838032f,0x94001a38022f,0xa5002737032f,0xaa0027370330,0xaf0028370331,0xa80026360331,0xa50025350332,0xaa0026350333,0xb80032340433,0xbd0033340434,0xb60031330434,0xb50030320435,0xba0031320436,0xb3002f310436,0xb2002e300437,0xbd00392f0537,0xc3003a2f0538,0xbc00382e0538,0xc300392e0539,0xbc00372d0539,0xc200392d053a,0xcc00432c063a,0xcc00422b063b,0xc500402a063b,0xcc00412a063c,0xc5003f29063c,0xbe003c28063c,0xce004928073c,0xcf004827073d,0xc8004526073d,0xc8004425073e,0xd7005025083e,0xd0004d24083e,0xc9004a23083e,0xd1004d23083f,0xcb004a22083f,0xc4004621083f,0xd1005221093f,0xcb004e20093f]
  | 71 => #[0xc3004b1f093f,0xbc00471e093f,0xc900521e0a3f,0xc2004e1d0a3f,0xba004a1c0a3f,0xb000451c0a3e,0xb5004c1b0b3e,0xad00471a0b3e,0xa100411a0b3d,0xa50046190c3d,0x990040190c3c,0x8c0038190c3b,0x990043190d3b,0x8b003b190d3a,0x7c0033190d39,0x6b0029190d38,0x680029190e37,0x54001d190e36,0x4f001b1a0e35,0x4800181a0f34,0x1a0e33,0x2400071a0f33,0x1800031b0f32,0x1b0f31,0x1c0f31,0x1c0f30,0x1c1030,0x1c102f,0x1d102e,0x1d102d,0x1e102c,0x1f102b,0x1f102a,0x1f112a,0x1f1129,0x201129,0x201128,0x211127,0x221126,0x231225,0x231124,0x241224,0x241223,0x251222,0x251221,0x261221,0x271220,0x27121f,0x27131f,0x28131e,0x29131d,0x29131c,0x2a131c,0x2a131b,0x2b131a,0x2b1319,0x2c1319,0x2c1318,0x2d1417,0x2e1416,0x2e1415,0x2f1415,0x2f1414,0x301414]
  | 72 => #[0x301413,0x311412,0x321411,0x321410,0x331510,0x33150f,0x34150e,0x34150d,0x35150d,0x35150c,0x36150c,0x36150b,0x37150a,0x37160a,0x381609,0x381508,0x391608,0x391607,0x3a1606,0x3a1605,0x3b1605,0x3b1604,0x3c1603,0x3d1702,0x3d1701,0x3e1701,0x3f1700,0x401700,0x380038411701,0x380038411702,0x50004f421703,0x540053421704,0x620061431804,0x670065431805,0x770075441806,0x7b0079441807,0x8a0087451808,0x930090461808,0x970093461809,0x9c009746180a,0xa4009f47180a,0xa900a347180b,0xb500ae48180c,0xb500ae48190c,0xc100b949190d,0xc600bc49190e,0xca00c049190f,0xd100c64a190f,0xd500ca4a1910,0xe000d34b1911,0xe500d64b1912,0xeb00dd4c1a12,0xf000e04c1a13,0xf400e24c1914,0xfa00e94d1a14,0xff00ec4d1a15,0x10900f44e1a16,0x10e00f74e1a17,0x11300fa4e1a18,0x11800fe4f1a18,0x11d01014f1a19,0x11e01034f1b19,0x127010a501b1a,0x12c010d501b1b]
  | 73 => #[0x1320110501b1c,0x13b0116511b1d,0x1400118511b1e,0x149011e521b1f,0x14e0121521b20,0x1550126521c21,0x1590129531c21,0x15e012c531c22,0x163012e531c23,0x16c0132541c24,0x1710134541c25,0x1770136541c26,0x17f013a551c27,0x17e013c541d27,0x1860141551d28,0x18c0142551d29,0x1910144551d2a,0x1970145551d2b,0x19c0147551d2c,0x1a5014a561d2d,0x1a3014d551e2d,0x1ac0151561e2e,0x1b20152561e2f,0x1af0150551e2f,0x1b70153561e30,0x1bd0154561e31,0x1ba0153551e31,0x1c20155561e32,0x1c7015b551f33,0x1cd015c551f34,0x1d3015d551f35,0x1d8015e551f36,0x1db015e541f37,0x1de0164542037,0x1e30165542038,0x1e10164532038,0x1e70165532039,0x1ec016653203a,0x1ea016552203a,0x1f2016d52213b,0x1f0016b51213b,0x1f6016d51213c,0x1f3016b50213c,0x1f9016d50213d,0x1f6016b4f213d,0x1f901724f223d,0x1f601704e223d,0x1fc01724e223e,0x1fa01714d223e,0x1f7016f4c223e,0x1fd01714c223f,0x1fb01704b223f,0x1fd01754b233f,0x1fb01744a233f,0x1f8017349233f,0x1f6017148233f,0x1f3017047233f,0x1f5017647243f,0x1f3017446243f,0x1f0017345243f,0x1ed017144243f,0x1eb016f43243f,0x1e4016d43243e,0x1e1016b42243e]
  | 74 => #[0x1e4017042253e,0x1de016a41243e,0x1e1016f41253e,0x1de016d40253e,0x1d7016a40253d,0x1d401683f253d,0x1d101663e253d,0x1d3016a3e263d,0x1c901653d263c,0x1c601603d253c,0x1c501623c263c,0x1be015f3c263b,0x1bb015c3b263b,0x1b001563a263a,0x1a50150392639,0x1a70153392739,0x19c014c382738,0x1900145372737,0x1890141372736,0x17d0139362735,0x17b0138352835,0x16c012e352833,0x167012b342833,0x15f0125342832,0x1570120342831,0x14b0116332830,0x14d0119332930,0x144011333292f,0x13a010a33282e,0x137010832292e,0x12e010232292d,0x12600fc32292c,0x11d00f532292b,0x11400ee32292a,0x10b00e7322929,0xfe00dd312a28,0x10400e2322a28,0xfb00db322a27,0xf200d3322a26,0xeb00cd312a26,0xe800cb322a25,0xde00c3322a24,0xd800bd312a24,0xd500bb322a23,0xca00b2322a22,0xc200ab322b21,0xb700a2322b20,0xb500a0322a20,0xac0098322b1f,0xa0008e322b1e,0x940083322b1d,0x870077322b1c,0x920082332b1c,0x850076332b1b,0x770069332b1a,0x68005b332b19,0x57004b332b18,0x59004d332c18,0x58004d342c17,0x44003a342c16,0x28001f342c15,0x43003a352c15,0x280021352c14,0x352c13]
  | 75 => #[0x362c12,0x362c11,0x362c10,0x372c0f,0x372c0e,0x372d0d,0x382d0d,0x382d0c,0x392d0b,0x392d0a,0x3a2d09,0x3a2d08,0x3b2d07,0x3b2d06,0x3b2d05,0x3c2e05,0x3c2e04,0x3d2d03,0x3d2e03,0x3e2e02,0x3e2e01,0x3e2e00,0x3f2e00,0x402e00,0xf000f402e01,0x3a0039412e02,0x3f003f412e03,0x510051422e03,0x570056422e04,0x6a0069432f05,0x6f006e432e06,0x7b007a442f06,0x80007f442f07,0x8f008d452f08,0x950093452f09,0x9e009b462f09,0xa300a0462f0a,0xb000ad472f0b,0xb600b2472f0c,0xc300be482f0d,0xc800c3482f0e,0xcf00ca492f0e,0xd500cf492f0f,0xdb00d54a300f,0xe100da4a3010,0xec00e44b2f11,0xec00e54b3011,0xf700ef4c3012,0xfd00f44c3013,0x10200f94d3013,0x10800fe4d3014,0x11201074e3015,0x11d01104f3016,0x127011a503017,0x12d011e503018,0x1320123503019,0x1370127513019,0x13d012c51311a,0x141013052311a,0x146013452301b,0x14b013953311b,0x151013d53311c,0x15a014654311d,0x160014a54311e]
  | 76 => #[0x164014e55311e,0x16a015255311f,0x16d015556311f,0x173015a563120,0x17d0161573121,0x1860169583122,0x18c016d583123,0x18f0170593123,0x1950174593124,0x19801775a3124,0x19f017c5a3225,0x1a801835b3226,0x1ae01875b3227,0x1b1018a5c3227,0x1b7018e5c3228,0x1ba01905d3228,0x1c001945d3229,0x1c9019a5e322a,0x1d201a05f322b,0x1db01a660322c,0x1e101aa60322d,0x1e201ac60332d,0x1ea01b261332e,0x1f301b762332f,0x1f901ba623330,0x1fc01bc633330,0x20201bf633331,0x20501c2643331,0x20b01c4643332,0x21301c9653333,0x21901cc653334,0x22201d0663335,0x22301d3663435,0x22c01d8673436,0x23201da673437,0x23501dc683437,0x23b01de683438,0x24101e0683439,0x24301e2693439,0x24901e469343a,0x25301eb6a353b,0x25201e76a343b,0x25a01ed6a353c,0x26001ef6a353d,0x26601f16a353e,0x26801f56a363e,0x26e01f66a363f,0x26c01f569363f,0x26a01f468363f,0x26801f367363f,0x26701f566373f,0x26101f366373e,0x25e01f265373e,0x25c01f064373e,0x25301ed63373d,0x25101eb62373d,0x24b01e962373c,0x24801e761373c,0x24a01ea61383c,0x24701e960383c,0x23f01e360373b,0x23e01e45f383b,0x23501df5e383a,0x23301de5d383a]
  | 77 => #[0x22c01da5d3839,0x22a01d95c3839,0x22301d55c3838,0x22101d35b3838,0x21801ce5a3837,0x20e01c8593836,0x1f901ba563834,0x1fa01bc563934,0x1f301b8563933,0x1f101b6553933,0x1ea01b2553932,0x1e701af543932,0x1e001ab543931,0x1d701a4533930,0x1d401a1523930,0x1cd019d52392f,0x1c3019651392e,0x1b9018e50392d,0x1af01874f392c,0x1a5017f4e392b,0x19f017a4e392a,0x19401724d3929,0x191016e4c3929,0x18b016b4c3a28,0x18401654c3a27,0x18001614b3927,0x17a015d4b3a26,0x16f01544a3a25,0x168014e4a3a24,0x164014b493a24,0x15d0145493a23,0x1560140493a22,0x153013c483a22,0x14c0136483a21,0x140012c473a20,0x1390126473a1f,0x12e011c463a1e,0x1270116463a1d,0x11b010c453a1c,0x1140105453a1b,0x10700fa443a1a,0x10000f4443a19,0xf900ed443a18,0xf300e8433a18,0xec00e1433a17,0xe400db433a16,0xd000c8423b14,0xc800c1423b13,0xb100ab413b11,0xa900a4413b10,0xa1009c413b0f,0x870084403b0d,0x7f007b403b0c,0x760073403b0b,0x3f3b04,0x3f3b03,0x3f3b02,0x3f3b01,0x403c00,0x510050403d07,0x5b0059403d08,0x6d006b403d0a,0x81007e413d0b,0x890086413d0c]
  | 78 => #[0x91008e413d0d,0x9a0096413d0e,0xaa00a5423d0f,0xb200ac423d10,0xb900b4423d11,0xc100bb423d12,0xcf00c8433d13,0xd700cf433d14,0xdf00d6433d15,0xec00e2443d16,0xf300e9443d17,0xfb00f0443d18,0x10000f5453d18,0x10700fb453d19,0x10e0101453d1a,0x11a010c463d1b,0x1340123473d1e,0x1470133483d20,0x1d801ab543e2f,0x1df01b0543e30,0x1e901b7553e31,0x1f301be563e32,0x1fc01c5573e33,0x20601cb583e34,0x20801ce593e34,0x20f01d2593e35,0x21201d45a3e35,0x21901d85a3e36,0x21b01da5b3e36,0x22201de5b3e37,0x22401e05c3e37,0x22b01e45c3e38,0x22e01e65d3e38,0x23701ec5e3e39,0x24001f15f3e3a,0x24301f3603e3a,0x22f01eb663d35,0x22801e7663d34,0x22601e5653d34,0x21601dc643d32,0x20d01d6633d31,0x20701d2633d30,0x20401d0623d30,0x1fe01cc623d2f,0x1f501c5613d2e,0x1ec01bf603d2d,0x1e601bb603d2c,0x1e301b85f3d2c,0x1dd01b45f3d2b,0x1da01b15e3d2b,0x1d301ad5e3d2a,0x1ca01a65d3d29,0x1c1019f5c3d28,0x1b101935b3d26,0x1ae01905a3d26,0x198017f593d23,0x18c0174573d22,0x185016f573d21,0xd300ce493c0e,0xba00b6473c0c,0xb400b1473c0b,0x980096453c09,0x920090453c08,0x820081443c07]
  | 79 => #[0x7c007b443c06,0x710070433c06,0x6b006b433c05,0x5e005e423c05,0x580057423c04,0x520052423c03,0x400040413c03,0x3a003a413c02,0x3e3c01,0x3e3c02,0x3d3c03,0x3d3c04,0x3c3c05,0x3b3c07,0x3a3c09,0x393c0a,0xb0007373b10,0x470040363b13,0x5a0053363b14,0x5b0054353b15,0x6c0064353b16,0x7b0072353b17,0x7d0073343b18,0x8b0080343b19,0x98008d343b1a,0xa40098343b1b,0xb000a3343b1c,0xb300a5333b1d,0xbf00af333b1e,0xca00b9333b1f,0xd400c3333b20,0xdf00cc333b21,0xe900d5333b22,0xf300de333b23,0xfc00e5333a24,0x10600ef333b25,0x10f00f6333a26,0x11800fe333a27,0x1210106333a28,0x12b010e333a29,0x1340115333a2a,0x1420121343a2b,0x14a0128343a2c,0x1530130343a2d,0x15c0136343a2e,0x160013b353a2e,0x1690141353a2f,0x1710148353a30,0x17e0152363a31,0x1860159363a32,0x18f015f363a33,0x1930163373a33,0x1990167373934,0x1a50170383935,0x1ae0176383936,0x1b10179393936,0x1b9017f393937,0x1bd01823a3937,0x1c501873a3938,0x1c8018a3b3938,0x1d001903b3939,0x1d401933c3939,0x1db01983c393a,0x1df019b3d393a]
  | 80 => #[0x1e701a03d393b,0x1ea01a23e393b,0x1ed01a53f393b,0x1f501aa3f393c,0x1f601aa40383c,0x1fe01ae40383d,0x20101b141383d,0x20301b342383d,0x20e01b943383e,0x21001bb44383e,0x21301bd45383e,0x21d01c346383f,0x21f01c547383f,0x22201c748383f,0x22001c448373f,0x22501c949383f,0x22301c649373f,0x22501c84a373f,0x22801ca4b373f,0x22a01cc4c373f,0x22d01ce4d373f,0x22f01d04e373f,0x22801cc4e373e,0x22b01ce4f373e,0x22d01d050373e,0x22b01cd50363e,0x22e01cf51363e,0x22701cb51363d,0x22901cd52363d,0x22201ca52363c,0x22501cc53363c,0x21e01c853363b,0x22101ca54363b,0x21a01c754363a,0x21c01c955363a,0x21401c2553539,0x21501c5553639,0x20d01bf553538,0x21001c1563538,0x20901be563537,0x20201ba563536,0x1fe01b9573535,0x1f801b5573534,0x1f101b1573533,0x1e901ab573432,0x1eb01ae573532,0x1e301a7573431,0x1dc01a4573430,0x1d601a057342f,0x1cf019c57342e,0x1c9019857342d,0x1c3019457342c,0x1bc019057342b,0x1b3018956342a,0x1ad0185563429,0x1ac0183563329,0x1a5017f563328,0x19f017a563327,0x1960173553326,0x18f016f553325,0x189016a553324,0x1860167543324,0x1800163543323,0x17a015e543322]
  | 81 => #[0x174015a543321,0x1700156533321,0x16a0152533320,0x164014d53331f,0x15a014552331e,0x159014452321e,0x153013f52321d,0x149013751321c,0x144013251321b,0x139012950321a,0x1340125503219,0x129011c4f3218,0x11f01124e3217,0x119010d4e3216,0x11301094e3215,0x10900ff4d3214,0x10800fe4d3114,0xfd00f44c3113,0xf800ef4c3112,0xf200ea4b3112,0xec00e54b3111,0xe100db4a3110,0xdb00d64a310f,0xd000ca49310e,0xca00c549310d,0xbe00ba48310c,0xb800b548310b,0xab00a947310a,0xa400a146310a,0x9e009b463009,0x990097463108,0x90008e453108,0x8a0089453007,0x7b007a443006,0x6a0069433005,0x650064433004,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0x403000,0x3f3000,0x3f2f00,0x3e3001,0x3d3001,0x3d2f02,0x3c2f03,0x3b2f04,0x3b2f05,0x3a2f05,0x3a2f06,0x392f07,0x392f08,0x382f08,0x382f09,0x372f0a,0x362e0b,0x362f0c,0x352f0c,0x352e0d,0x342e0d,0x342e0e,0x332e0f,0x332e10]
  | 82 => #[0x322e10,0x322e11,0x312e12,0x302e13,0x302e14,0x2f2e14,0x2f2e15,0x2e2d15,0x2e2e16,0x2d2e17,0x2d2d17,0x2c2d18,0x2c2d19,0x2b2d19,0x2b2d1a,0x2a2d1b,0x2a2d1c,0x292d1c,0x292d1d,0x282d1e,0x272d1f,0x272c1f,0x1e0010272c20,0x2c001b262c21,0x252c21,0x370025252c22,0x40002d242c23,0x5c0046242c24,0x4a0035232c24,0x63004c232c25,0x6a0052222c26,0x7e0064222c27,0x710058212c27,0x840069212c28,0x810065212b28,0x87006a202b29,0x980079202b2a,0x8d006f1f2b2a,0x9e007e1f2b2b,0xad008b1f2b2c,0xa400831e2b2c,0xb3008f1e2b2d,0xb900941d2b2e,0xb500901d2a2e,0xc600a01d2b2f,0xd100a71d2a30,0xd600ab1c2a31,0xe300b61c2a32,0xe800b91b2a33,0xf500c31b2a34,0x10000cd1b2a35,0xfd00c91b2935,0x10900d21b2936,0x10300cd1a2936,0x10e00d51a2937,0x11900de1a2938,0x12400e61a2939,0x12100e21a2839,0x12f00ee1a293a,0x12c00ea1a283a,0x13600f21a283b,0x13b00f61b283b,0x14500fe1b283c,0x14f01041b283d]
  | 83 => #[0x14c01001b273d,0x15101051c273d,0x15b010b1c273e,0x15f010f1d273e,0x161010f1e263e,0x16a01151e263f,0x16e01181f263f,0x173011c20263f,0x174011b21253f,0x177011f21263f,0x178011f22253f,0x17c012223253f,0x180012524253f,0x17d012124243f,0x185012925253f,0x17c012425253e,0x179011f25243e,0x17d012326243e,0x181012627243e,0x185012928243e,0x17d012428243d,0x181012829243d,0x185012b2a243d,0x17d01262a243c,0x17a01222a233c,0x17e01252b233c,0x18201282c233c,0x17a01242c233b,0x17e01272d233b,0x182012a2e233b,0x17a01262e233a,0x17e01292f233a,0x17b01252f223a,0x1780124302239,0x1740122312238,0x1700121322237,0x1740125332237,0x16d0120332236,0x16e0120342136,0x167011b342135,0x16b011f352135,0x163011a352134,0x168011e362134,0x160011a362133,0x165011d372133,0x15d0119372132,0x15a0118382131,0x1580114382031,0x15c0118392031,0x1550114392030,0x14e010f39202f,0x15201133a202f,0x14b010f3a202e,0x148010e3b202d,0x141010a3b202c,0x146010e3c202c,0x13c01063c1f2b,0x13a01063d1f2a,0x13301013d1f29,0x13801063e1f29,0x13101013e1f28,0x12a00fd3e1f27,0x12f01013f1f27,0x12800fd3f1f26]
  | 84 => #[0x12100f83f1f25,0x11f00f53f1e25,0x11e00f5401e24,0x11700f1401e23,0x11000ec401e22,0x10900e7401e21,0x10e00ec411e21,0x10700e7411e20,0x10100e2411e1f,0xf800db411d1e,0xfe00e0421d1e,0xf700db421d1d,0xf000d7421d1c,0xea00d2421d1b,0xe300cd421d1a,0xdc00c8421d19,0xd600c3421d18,0xcf00bd421d17,0xd400c2431c17,0xce00bd431c16,0xc700b8431c15,0xc100b3431c14,0xbb00ae431c13,0xb400a8431c12,0xae00a3431c11,0xa7009e431c10,0x990090421c0f,0xa00098431b0f,0x91008a421b0e,0x8b0084421b0d,0x84007f421b0c,0x7e0079421b0b,0x770073421b0a,0x71006e421b09,0x6b0068421b08,0x570055411b07,0x570054411a07,0x50004e411a06,0x490048411a05,0x430042411a04,0x3d003d411a03,0x220022401a03,0x180018401a02,0xd000d401901,0xd000d401a01,0x401a00,0x3f1900,0x3f1901,0x3e1902,0x3e1903,0x3d1904,0x3d1805,0x3d1806,0x3c1807,0x3c1808,0x3b1808,0x3b1809,0x3a180a,0x3a180b,0x39180c,0x39180d,0x39170d,0x38170e,0x38170f]
  | 85 => #[0x37170f,0x371710,0x371711,0x361711,0x361712,0x351712,0x351713,0x351714,0x341715,0x341615,0x331616,0x331617,0x321617,0x321618,0x311619,0x31161a,0x30151a,0x30161b,0x2f161c,0x2f151c,0x2e151c,0x2e151d,0x2d151e,0x2d151f,0x2c151f,0x2c1520,0x2b1520,0x2b1521,0x2a1421,0x2a1422,0x2a00122a1423,0x291423,0x2d0014291424,0x281424,0x300016281425,0x271425,0x340018271426,0x261426,0x38001a261427,0x3c001d251428,0x2f0012251328,0x340015241329,0x39001823132a,0x3e001b22132b,0x43001e21132c,0x5b002f21132d,0x49002120132d,0x5f003220132e,0x41001a1f122e,0x59002b1f122f,0x46001d1e122f,0x4c00211d1230,0x6300301d1231,0x5200241c1231,0x4300191c1131,0x5700271b1232,0x6c00351b1233,0x4f001f1a1133,0x66002e1a1134,0x550023191134,0x5b0026181135,0x700033181136,0x610029171136,0x52001e171036]
  | 86 => #[0x580021161037,0x5e0024151038,0x640027141039,0x6a002a13103a,0x59001f130f3a,0x630022120e3c,0x530019110e3c,0x690025110e3d,0x5a001c100e3d,0x700026100d3f,0x5b0019100c3f,0x3e000c100b3f,0x30000100b3e,0x100a3e,0x100a3d,0x10093d,0x110a3d,0x11093d,0x11093c,0x12093c,0x12093b,0x13093b,0x13083b,0x14083a,0x140839,0x150839,0x160838,0x160837,0x170737,0x180737,0x180736,0x190736,0x190735,0x1a0634,0x1b0634,0x1b0633,0x1c0633,0x1c0632,0x1d0631,0x1e0631,0x1e0630,0x1f052f,0x20052f,0x20052e,0x21052e,0x21052d,0x22052d,0x22052c,0x22042c,0x23042b,0x24042a,0x250429,0x260428,0x270427,0x270426,0x280426,0x280325,0x290325,0x290324,0x2a0324,0x2a0323,0x2b0323,0x2b0322,0x2b0321]
  | 87 => #[0x2c0221,0x2c0320,0x2d0320,0x2d021f,0x2e021f,0x2e021e,0x2f021d,0x2f021c,0x30021c,0x31021b,0x31021a,0x31011a,0x320119,0x320118,0x330117,0x340117,0x340116,0x340115,0x350015,0x350114,0x360113,0x360012,0x370011,0x380010,0x38000f,0x39000e,0x39000d,0x3a000c,0x3a000b,0x3b000a,0x3b0009,0x3c0008,0x3c0007,0x3d0006,0x3d0005,0x3d0004,0x3e0004,0x3e0003,0x3e0002,0x3f0001,0x400000,0x7b004f420117,0x810038410217,0x850038410218,0x890038410219,0x8c003841021a,0x90003841021b,0x93003841021c,0xa4002c40031f,0xa8002c400320,0xa4002c3f0321,0xa8002c3f0322,0xac002c3f0323,0xb000393e0423,0xb500393e0424,0xb900393e0425,0xb200393d0425,0xb600393d0426,0xbb00393d0427,0xb800383c0428,0xbd00393c0429,0xb600383b0429,0xc700453b052a,0xcc00463b052b]
  | 88 => #[0xc500443a052b,0xca00453a052c,0xc9004439052d,0xd2005038062e,0xd8005038062f,0xd1004f37062f,0xd7004f370630,0xdc0050370631,0xd6004e360631,0xd5004d350632,0xdb004e350633,0xe00059340733,0xe6005a340734,0xe00058330734,0xe00057320735,0xe60058320736,0xea0062310836,0xeb0061300837,0xe5005e2f0837,0xeb00602f0838,0xe5005d2e0838,0xec005f2e0839,0xe6005d2d0839,0xec005e2d083a,0xf100672c093a,0xf200662b093b,0xec00642a093b,0xf300662a093c,0xed006329093c,0xf8006e290a3c,0xe7006028093c,0xf2006b280a3c,0xf3006b270a3d,0xed0068260a3d,0xef0067250a3e,0xf90072250b3e,0xf3006f240b3e,0xed006c230b3e,0xf5006f230b3f,0xef006c220b3f,0xe90068210b3f,0xf30073210c3f,0xed006f200c3f,0xe7006c1f0c3f,0xea00721e0d3f,0xe3006e1d0d3f,0xdd006a1c0d3f,0xd300651c0d3e,0xd6006a1b0e3e,0xcf00661a0e3e,0xc400601a0e3d,0xcd00691a0f3d,0xc60064190f3d,0xbb005e190f3c,0xaf0057190f3b,0xb8006019103b,0xac005919103a,0x9f0051191039,0x910048191038,0x8c0047191137,0x7c003d191136,0x78003a1a1135,0x7100381a1234,0x5d002a1a1233]
  | 89 => #[0x3c00151b1231,0x3500111c1230,0x45001d1c1330,0x1e00061c132f,0x800001d132e,0x1d132d,0x1e132c,0x1f132b,0x1f132a,0x1f142a,0x1f1429,0x201429,0x201428,0x211427,0x221426,0x231425,0x231424,0x241524,0x241523,0x251522,0x251521,0x261521,0x271520,0x27151f,0x28161e,0x29151d,0x29161c,0x2a161c,0x2a161b,0x2b161a,0x2b1619,0x2c1619,0x2c1618,0x2d1717,0x2e1716,0x2e1715,0x2f1715,0x2f1714,0x301714,0x301713,0x311712,0x321711,0x321710,0x331810,0x33180f,0x34180e,0x34180d,0x35180d,0x35180c,0x36180c,0x36180b,0x37180a,0x381809,0x381808,0x391908,0x391907,0x3a1906,0x3a1905,0x3b1905,0x3b1904,0x3c1903,0x3d1902,0x3d1a01,0x3e1a01]
  | 90 => #[0x3f1a00,0x380038411a01,0x380038411a02,0x50004f421a03,0x540053421a04,0x630062431b04,0x670066431b05,0x770076441b06,0x7c007a441b07,0x8b0088451b08,0x940091461b08,0x980095461b09,0x9d0099461b0a,0xa500a1471b0a,0xaa00a5471b0b,0xb600b0481b0c,0xb700b0481c0c,0xc200bb491c0d,0xc700bf491c0e,0xcc00c3491c0f,0xd200c94a1c0f,0xd700cd4a1c10,0xe200d64b1c11,0xe700da4b1c12,0xed00df4c1c12,0xf200e34c1c13,0xf700e64c1c14,0xfd00ed4d1d14,0x10200f04d1d15,0x10c00f94e1d16,0x11100fc4e1d17,0x11600ff4e1d18,0x11b01044f1d18,0x12001074f1d19,0x129010e501d1a,0x12f0111501d1b,0x1350117501e1c,0x13e011e511e1d,0x1430121511e1e,0x14d0127521e1f,0x152012a521e20,0x157012d521e21,0x15b0130531e21,0x1610132531e22,0x1660135531e23,0x1670138531f23,0x170013d541f24,0x1760140541f25,0x17b0142541f26,0x1840147551f27,0x1810145541f27,0x18a0149551f28,0x18f014b551f29,0x191014f552029,0x196015155202a,0x19c015455202b,0x1a1015655202c,0x1aa015956202d,0x1a7015755202d,0x1b0015b56202e,0x1b5015d56202f,0x1b4016055212f,0x1bd0163562130,0x1c30165562131]
  | 91 => #[0x1c00163552131,0x1c80166562132,0x1cb0166552133,0x1d10168552134,0x1d3016d552234,0x1d9016f552235,0x1df0170552236,0x1e20170542237,0x1e80171542238,0x1e70176532338,0x1ee0177532339,0x1f4017953233a,0x1f1017752233a,0x1f7017952233b,0x1f4017751233b,0x1fd017e51243c,0x1fa017d50243c,0x200017f50243d,0x1fe017d4f243d,0x1fb017c4e243d,0x202017e4e243e,0x1ff017c4d243e,0x20101824d253e,0x1ff01804c253e,0x20501824c253f,0x20301814b253f,0x200017f4a253f,0x1fd017e49253f,0x200018349263f,0x1fd018248263f,0x1fb018047263f,0x1f8017e46263f,0x1f5017d45263f,0x1f2017b44263f,0x1f5018044273f,0x1f2017e43273f,0x1eb017c43273e,0x1e9017a42273e,0x1e6017841273e,0x1e3017640273e,0x1dc017340273d,0x1db01753f283d,0x1d801733e283d,0x1cd016d3d283c,0x1ca016b3c283c,0x1c301673c283b,0x1bf01653b283b,0x1c101683b293b,0x1b4015e3a283a,0x1b701623a293a,0x1ab015b392939,0x1a00154382938,0x195014c372937,0x18d0147372936,0x18b0147362a36,0x1840142362a35,0x17f013f352a35,0x178013a352a34,0x1700134352a33,0x16b0131342a33,0x163012b342a32,0x15d0128342b31,0x14e011c332a30,0x150011e332b30]
  | 92 => #[0x1480118332b2f,0x1400112332b2e,0x13b010e322b2e,0x1320107322b2d,0x1290101322b2c,0x12100fa322b2b,0x11a00f5322c2a,0x11100ee322c29,0x10200e1312c28,0x10800e7322c28,0xfe00df322c27,0xf500d8322c26,0xef00d2312c26,0xeb00d0322c25,0xe200c7322c24,0xdb00c1312c24,0xd800bf322c23,0xce00b6322c22,0xcf00b8322d22,0xc500af322d21,0xba00a6322d20,0xaf009c322d1f,0xa30092322d1e,0x970087322d1d,0x8a007b322d1c,0x950085332d1c,0x88007a332d1b,0x7a006d332d1a,0x7c006f332e1a,0x6d0061332e19,0x5b004f332d18,0x5d0051332e18,0x5b0051342e17,0x48003e342e16,0x2e0026342e15,0x47003e352e15,0x2e0026352e14,0x352e13,0x362e12,0x362e11,0x362e10,0x372f0f,0x372e0e,0x372f0d,0x382f0d,0x382f0c,0x392f0b,0x392f0a,0x3a2f09,0x3a2f08,0x3b2f07,0x3b2f06,0x3c3005,0x3c3004,0x3d2f03,0x3d3003,0x3e3002,0x3e3000,0xf000f403001,0x40003f413003,0x6a0069433105,0x70006f433006,0x7b007a443106,0x81007f443107]
  | 93 => #[0x950093453109,0x9e009c463109,0xb100ae47310b,0xb700b347310c,0xc300bf48310d,0xc900c448310e,0xd500cf49310f,0xed00e64b3211,0xf800f04c3212,0xfe00f54c3213,0x10300fa4d3213,0x11e01124f3216,0x128011b503217,0x12e0120503218,0x1380129513219,0x13e012d51321a,0x142013152321a,0x148013652321b,0x14c013b53331b,0x152013f53331c,0x15c014854331d,0x162014c54331e,0x165015055331e,0x16b015455331f,0x16f015856331f,0x175015c563320,0x17e0164573321,0x187016b583322,0x18d0170583323,0x1910173593323,0x1970177593324,0x19a017a5a3324,0x1a0017e5a3325,0x1a901855b3326,0x1af01895b3327,0x1b3018d5c3427,0x1b901915c3428,0x1bc01945d3428,0x1c201985d3429,0x1cb019e5e342a,0x1d401a55f342b,0x1dd01ab60342c,0x1e301ae60342d,0x1ec01b461342e,0x1f401ba62342f,0x1fc01bf623530,0x1fe01c1633530,0x1fd01bf633430,0x20401c5633531,0x20701c7643531,0x20d01ca643532,0x21601cf653533,0x21c01d2653534,0x22501d6663535,0x22d01db673536,0x23401dd673537,0x23701e2683637,0x23e01e5683638,0x23c01e1683538,0x24401e7683639,0x24601e9693639,0x24c01eb69363a,0x25501ef6a363b,0x25b01f16a363c]
  | 94 => #[0x26101f36a363d,0x26301f66a373d,0x26901f86a373e,0x27001fa6a373f,0x26e01f969373f,0x26f01fd69383f,0x26b01f868373f,0x26d01fc68383f,0x26b01fa67383f,0x26901f966383f,0x26201f766383e,0x26001f565383e,0x25e01f464383e,0x25501f063383d,0x25301ef62383d,0x25401f262393d,0x24e01ef62393c,0x24b01ed61393c,0x24901ec60393c,0x24201e960393b,0x24001e75f393b,0x23701e25e393a,0x23401e05d393a,0x22e01dd5d3939,0x22b01db5c3939,0x22501d85c3938,0x22201d65b3938,0x21901d05a3937,0x21001cb593936,0x21101cd593a36,0x20801c7583a35,0x20501c5573a35,0x1fe01c1573a34,0x1fb01be563a34,0x1f501ba563a33,0x1f201b8553a33,0x1eb01b4553a32,0x1e801b1543a32,0x1e201ad543a31,0x1d801a6533a30,0x1d501a3523a30,0x1ce019f523a2f,0x1c40197513a2e,0x1ba0190503a2d,0x1b001884f3a2c,0x1a601804e3a2b,0x1a0017b4e3a2a,0x19501734d3a29,0x19201704c3a29,0x18c016c4c3b28,0x18501674c3b27,0x18101624b3a27,0x17b015e4b3b26,0x17001554a3b25,0x16901504a3b24,0x165014c493b24,0x15e0146493b23,0x1570141493b22,0x153013d483b22,0x14c0137483b21,0x141012d473b20,0x13a0127473b1f,0x12f011d463b1e,0x1270117463b1d]
  | 95 => #[0x11c010c453b1c,0x1140106453b1b,0x10800fb443b1a,0x10100f5443b19,0xf400e9433b18,0xec00e2433b17,0xe500db433b16,0xd000c8423c14,0xc800c1423c13,0xb200ac413c11,0xaa00a4413c10,0xa1009d413c0f,0x880084403c0d,0x7f007c403c0c,0x760073403c0b,0x3f3c04,0x3f3c03,0x3f3c02,0x3f3c01,0x680066413c08,0x70006e413c09,0x780076413c0a,0x9a0096423c0d,0xa2009d423c0e,0xb800b3433c10,0xc000ba433c11,0xc700c1433c12,0xd500ce443c13,0x1260117473d1c,0x1320122483d1d,0x13d012c493d1e,0x1440131493d1f,0x14f013b4a3d20,0x15601414a3d21,0x161014a4b3d22,0x16b01544c3d23,0x17201594c3d24,0x176015d4d3d24,0x17d01624d3d25,0x18301674d3d26,0x187016b4e3d26,0x18e01704e3d27,0x19101734f3d27,0x19801784f3d28,0x1a20181503d29,0x1ac0189513d2a,0x1b3018e513d2b,0x1bd0195523d2c,0x1c7019d533d2d,0x24e01fa623e3b,0x25c0203653e3c,0x2650207663e3d,0x270020d683e3e,0x1a50188593d25,0x1920179573d23,0x1780163553d20,0x16e015b543d1f,0x1640152533d1e,0x1540144523d1c,0x12f01234f3d18,0x10801004c3d14,0xfd00f64b3d13,0xc000bc473d0d,0x3b3c08]
  | 96 => #[0x393c0d,0xa0007383c0f,0x30002b373c11,0x480042373c12,0x5a0054373c13,0x6c0064363c15,0x7a0072363c16,0x88007e363c17,0x8a0080353c18,0x97008c353c19,0xa30097353c1a,0xb900ac353c1c,0xc700b8343c1e,0x10300ed343b24,0x11600fd343b26,0x11b0102353b26,0x124010a353b27,0x12d0111353b28,0x1360119353b29,0x13f0120353b2a,0x1480127353b2b,0x14c012c363b2b,0x1550133363b2c,0x15d013a363b2d,0x1660141363b2e,0x16a0145373b2e,0x173014b373b2f,0x17b0152373b30,0x187015c383b31,0x1900162383b32,0x19c016c393b33,0x1a20170393a34,0x1a801753a3b34,0x1ae01793a3a35,0x1ba01823b3a36,0x1bd01853c3a36,0x1c5018a3c3a37,0x1cd01903c3a38,0x1d101933d3a38,0x1d801983d3a39,0x1dc019b3e3a39,0x1e701a33f3a3a,0x1f201aa403a3b,0x1f501ad413a3b,0x1fc01b1413a3c,0x1ff01b4423a3c,0x20901ba433a3d,0x20a01ba44393d,0x20d01bc45393d,0x21701c246393e,0x21a01c447393e,0x21c01c648393e,0x22e01d24c393f,0x23301d54f383f,0x23601d750383f,0x23801d851383f,0x23401d752383e,0x23601d953383e,0x22f01d553383d,0x23201d754383d,0x22b01d454383c,0x22c01d255373c,0x22d01d555383c,0x22701d156373b]
  | 97 => #[0x22001ce56373a,0x22301d057373a,0x21c01cc573739,0x21501c9573738,0x21801cb583738,0x20a01c4583736,0x1fc01ba583634,0x1fe01bc593634,0x1f801b8593633,0x1f101b4593632,0x1eb01b1593631,0x1e401ad593630,0x1db01a658362f,0x1de01a959362f,0x1d501a258362e,0x1ce019e58362d,0x1cd019c58352d,0x1c8019a58362c,0x1c0019458352b,0x1b7018d57352a,0x1b10189573529,0x1aa0185573528,0x1a40181573527,0x19b0179563526,0x1950175563525,0x18e0170563524,0x1850169553523,0x1840167553423,0x17f0164553522,0x174015b543421,0x16e0156543420,0x15f014a53341e,0x14f013d52341c,0x149013852341b,0x13f012f51341a,0x12f0121503418,0x12501184f3417,0x11e01134f3316,0x10300fb4d3313,0xf300ec4c3311,0xe800e14b3310,0x7e0066232e26,0x9b007f212e29,0xad008d202d2b,0xc1009e1f2d2d,0xc600a21e2d2e,0xd400ad1e2d2f,0xe300b91d2c31,0xef00c31d2c32,0xf500c61c2c33,0x10000d01c2c34,0x10c00d91c2c35,0x11700e21c2c36,0x11400de1c2b36,0x11f00e71c2b37,0x12a00ef1c2b38,0x13400f71c2b39,0x13f00ff1c2b3a,0x13c00fb1c2a3a,0x14901061c2b3b,0x14601021c2a3b,0x15001091c2a3c,0x155010e1d2a3c,0x15f01141d2a3d]
  | 98 => #[0x16301181e2a3d,0x16001141e293d,0x16e011f1f293e,0x17c012820293f,0x180012c21293f,0x189013224283f,0x18d013525283f,0x18e013426273f,0x192013827273f,0x18e013628273e,0x192013929273e,0x19301382a263e,0x18f01362b263d,0x193013a2c263d,0x18a01352c263c,0x18e01382d263c,0x192013b2e263c,0x19001372e253c,0x18e013a2f263b,0x18c01362f253b,0x18f013930253b,0x188013430253a,0x18b013831253a,0x1880136322539,0x18c013a332539,0x1810131332438,0x1840135332538,0x1880138342538,0x17e0130342437,0x1820133352437,0x17a012f352436,0x17e0132362436,0x177012e362435,0x17b0131372435,0x173012d372434,0x1770130382434,0x170012c382433,0x174012f392433,0x172012c392333,0x16a0127392332,0x16f012b3a2332,0x16701273a2331,0x16b012a3b2331,0x16401263b2330,0x15d01213b232f,0x16101253c232f,0x15a01213c232e,0x15e01243d232e,0x155011d3d222d,0x14e01183d222c,0x153011c3e222c,0x14c01183e222b,0x14501133e222a,0x14901173f222a,0x14201133f2229,0x13b010e3f2228,0x1400112402228,0x137010b402127,0x1300107402126,0x12e0106412125,0x1270101412124,0x12000fd412123,0x1250101422123,0x11e00fc422122]
  | 99 => #[0x11700f7422121,0x11600f5422021,0x10f00f0422020,0x10800eb42201f,0x10d00f043201f,0x10700eb43201e,0x10000e643201d,0xfa00e243201c,0xf300dd43201b,0xec00d743201a,0xe500d1431f19,0xde00cc431f18,0x9c0095431e0e,0x960090431e0d,0x8f008a431e0c,0x890085431e0b,0x660063421d07,0x60005e421d06,0x3c1b06,0x3b1b07,0x3a1b09,0x391b0b,0x381b0d,0x381a0d,0x351a12,0x341a13,0x341a14,0x331915,0x311917,0x311918,0x301919,0x30191a,0x2f181a,0x2f181b,0x2d181c,0x2d181d,0x2c181e,0x2a1821,0x291722,0x281723,0x271724,0x261725,0x150005251726,0x3f0022251727,0x450025241728,0x3a001c241628,0x400020231629,0x45002322162a,0x4b002721162b,0x51002a20162c,0x46002120152c,0x56002e1f162d,0x5200291e152e,0x58002c1d152f,0x5d00301c1530,0x6300341b1531,0x59002a1b1431,0x650032191433,0x6a0035181434,0x700038171435,0x76003c161436,0x6b0032161336,0x710036151337,0x770039141338]
  | 100 => #[0x7d003c131339,0x180002140b3b,0x150b3a,0x160b39,0x170b38,0x170b37,0x1a0a36,0x1a0a35,0x1b0934,0x1c0a34,0x1d0933,0x1d0932,0x1f0931,0x1f0930,0x200930,0x21082f,0x22082e,0x23082d,0x23082c,0x24082c,0x24082b,0x25082b,0x25082a,0x25072a,0x260729,0x270728,0x280727,0x290726,0x2a0625,0x2b0624,0x2c0623,0x2c0622,0x2d0621,0x2e0620,0x2e061f,0x2f051f,0x2f051e,0x30051d,0x31051c,0x32051a,0x32041a,0x330419,0x330418,0x350416,0x360415,0x360414,0x370412,0x370312,0x380311,0x39030f,0x3a030d,0x3a020d,0x3b030b,0x3c0209,0x3d0207,0x400004,0x38003841000a,0x38003841000b,0x38003841000c,0x38003841000d,0x38003841000e,0x38003841000f,0x380038410010,0x380038410011]
  | 101 => #[0x380038410012,0x380038410013,0x380038410014,0x380038410016,0x5d000a390129,0x86001939022a,0x8b001a39022b,0x82001838022b,0x87001938022c,0x83001837022d,0x88001837022e,0x98002436032e,0x9e002536032f,0x7a001535022f,0x95002335032f,0x9b0024350330,0x980023340331,0x960022330332,0x930020320333,0xa9002e320433,0xa7002d310434,0xa6002c300435,0xa4002b2f0436,0xa3002a2e0437,0xaf00342d0537,0xb500362d0538,0xae00332c0538,0xb500352c0539,0xad00322b0539,0xad00312a053a,0xbe003e2a063a,0xb7003b29063a,0xbe003d29063b,0xb7003a28063b,0xb7003927063c,0xb0003626063c,0xb9003f25073c,0xc1004225073d,0xb9003f24073d,0xba003e23073e,0xc2004722083e,0xbb004321083e,0xbc004320083f,0xb5003f1f083f,0xb400431d093f,0xac003e1c093f,0xa3003a1b093f,0xb200451b0a3f,0xaa00411a0a3f,0x9f003b1a0a3e,0xa40041190b3e,0x8e0035180b3d,0x9c0040180c3d,0x8f0039180c3c,0x800031180c3b,0x74002a170c3b,0x830035170d3b,0x8f003c180d3b,0x800034180d3a,0x73002c170d3a,0x6f002a180d39,0x610022170d39,0x5c0020180d38,0x59001f180e37]
  | 102 => #[0x3f0012180e36,0x38000f190e35,0x2e000b190f34,0x190e33,0x190f33,0x1a0f32,0x1a0f31,0x1b0f30,0x1b1030,0x1c102e,0x1d102c,0x1e102b,0xba00b248190d,0xda00cd4a1911,0xe600d84b1a12,0xf500e44c1a14,0x10400ef4d1a16,0x10900f24d1a17,0x11800fd4e1a19,0x12301064f1b1a,0x12801094f1b1b,0x1370112501b1d,0x145011b511b1f,0x14a011d511b20,0x15a0129521c22,0x15f012b521c23,0x1680130531c24,0x16e0132531c25,0x1730134531c26,0x1780136531c27,0x17a013a531d27,0x183013e541d28,0x1880140541d29,0x18e0142541d2a,0x1930143541d2b,0x1990145541d2c,0x19e0146541d2d,0x1a0014c541e2d,0x1a6014d541e2e,0x1ab014f541e2f,0x1b10150541e30,0x1b70151541e31,0x1bc0152541e32,0x1c4015a541f33,0x1ca015b541f34,0x1c70159531f34,0x1cd015b531f35,0x1d3015c531f36,0x1d6015c521f37,0x1d80162522037,0x1de0163522038,0x1db0162512038,0x1e10163512039,0x1e4016350203a,0x1ea01694f213b,0x1ee01694e213c,0x1eb01684d213c,0x1f101694d213d,0x1ee01684c213d,0x1f1016e4c223d,0x1f5016e4b223e,0x1f2016d4a223e,0x1ef016b49223e,0x1f6016d49223f]
  | 103 => #[0x1f3016c48223f,0x1f0016f46233f,0x1ed016d45233f,0x1eb016c44233f,0x1e8016e42243f,0x1e5016c41243f,0x1db016840243e,0x1db016b3f253e,0x1d501643e243e,0x1d801693e253e,0x1cd01633d253d,0x1ca01613c253d,0x1c6015f3b253d,0x1c901633b263d,0x1c201603b263c,0x1bc01593a253c,0x1be015d3a263c,0x1b3015739263b,0x1b0015438263b,0x1a8015138263a,0x1a5014e37263a,0x19d014a372639,0x19a0147362639,0x19c014b362739,0x1940146362738,0x1900143352738,0x17d0136342736,0x171012e332735,0x1730131332835,0x16b012c332834,0x15f0123322833,0x156011d322832,0x14e0118322831,0x141010e312830,0x1430110312930,0x13b010a31292f,0x130010131282e,0x132010431292e,0x12900fd31292d,0x12400f930292d,0x11b00f230292c,0x11200eb30292b,0x10900e430292a,0x10000dc302929,0xf800d7302a28,0xef00cf302a27,0xe500c7302a26,0xdb00bf302a25,0xd000b6302a24,0xc600ad302a23,0xbb00a3302a22,0xba00a4312b21,0xae009a312b20,0xad0098312a20,0xa3008f312b1f,0x960084312b1e,0x890079312b1d,0x7b006c312b1c,0x79006a322b1b,0x6a005c322b1a,0x59004c322b19,0x440038322b18,0x45003a332c17,0x28001f332c16]
  | 104 => #[0x342c14,0x342c13,0x352c12,0x352c11,0x362c0f,0x382d0b,0x392d09,0x3a2d07,0x7b0079442e06,0xbd00b9482f0c,0xe600e04b3010,0x14a013853301b,0x155014154311c,0x177015d573120,0x1c301975e3229,0x1cc019d5f322a,0x1e401ae61332d,0x25101ea69353b,0x25001e669343b,0x25701ec69353c,0x25e01ee69353d,0x26401ef69353e,0x26601f369363e,0x26501f266363f,0x26301f065363f,0x26501f465373f,0x25a01ef63373e,0x25801ee62373e,0x24f01ea61373d,0x24c01e860373d,0x24601e560373c,0x24401e45f373c,0x24501e75f383c,0x24301e55e383c,0x23b01df5e373b,0x23c01e25e383b,0x23a01e15d383b,0x23101dc5c383a,0x22e01da5b383a,0x22701d75b3839,0x22501d55a3839,0x21e01d15a3838,0x21c01cf593838,0x20901c4573836,0x20001be563835,0x1f601b8553834,0x1f301b5543834,0x1f501b8543934,0x1ee01b3543933,0x1e401ad533932,0x1e101aa523932,0x1db01a6523931,0x1d1019f513930,0x1c7019850392f,0x1bd01904f392e,0x1b6018b4f392d,0x1b301894e392d,0x1ac01844e392c,0x1a901814d392c,0x1a2017c4d392b,0x19f01794c392b,0x19801744c392a,0x18e016b4b3929,0x18801684b3a28]
  | 105 => #[0x17d015f4a3a27,0x17c015d4a3927,0x17601594a3a26,0x1730156493a26,0x16c0150493a25,0x1610147483a24,0x15a0142483a23,0x14f0138473a22,0x1470132473a21,0x143012e463a21,0x13c0128463a20,0x131011e453a1f,0x1290118453a1e,0x1220112453a1d,0x11d010d443a1d,0x1160107443a1c,0x10f0101443a1b,0x10200f5433a1a,0xfb00ef433a19,0xee00e3423a18,0xe600dc423a17,0xdf00d5423a16,0xd700cf423b15,0xc900c1413b14,0xc100ba413b13,0xb900b3413b12,0xa1009c403b10,0x990094403b0f,0x90008c403b0e,0x5300513f3b09,0x4800463f3b08,0x3c003a3f3b07,0x2d002d3f3b06,0x1b001b3f3b05,0x790076413d0a,0x9a0097423d0d,0xa2009e423d0e,0xb900b4433d10,0xc000ba433d11,0xc800c1433d12,0xd600ce443d13,0xdd00d5443d14,0xe400dc443d15,0xf100e8453d16,0xf900ee453d17,0x10500fa463d18,0x10c0100463d19,0x1130106463d1a,0x11f0111473d1b,0x1db01ae553e2f,0x1e501b5563e30,0x1ee01bc573e31,0x1f501c0573e32,0x20101c9593e33,0x20b01d05a3e34,0x21401d65b3e35,0x21e01dc5c3e36,0x22001df5d3e36,0x22701e25d3e37,0x23001e85e3e38,0x23301ea5f3e38,0x23901ee5f3e39,0x23c01f0603e39,0x24501f5613e3a]
  | 106 => #[0x25001fc633e3b,0x2590201643e3c,0x1fb01c9613d2f,0x1f201c3603d2e,0x1d001aa5d3d2a,0x1c701a35c3d29,0x182016c563d21,0xcd00c8483c0e,0x880087443c08,0x3a3c0a,0x590053373b13,0x6b0063363b15,0x790071363b16,0x87007d363b17,0x89007f353b18,0x96008b353b19,0xa20096353b1a,0xad00a1353b1b,0xb800ab353b1c,0xbb00ad343b1d,0xc300b5353b1d,0xc600b7343b1e,0xd100c1343b1f,0xdb00ca343b20,0xe500d3343b21,0xef00dc343b22,0xf900e4343b23,0x10200eb343a24,0x10c00f5343b25,0x11400fb343a26,0x11a0101353a26,0x1230108353a27,0x12c0110353a28,0x1350117353a29,0x13e011f353a2a,0x1460126353a2b,0x14b012a363a2b,0x1540131363a2c,0x15c0138363a2d,0x165013f363a2e,0x1690143373a2e,0x1710149373a2f,0x17a0150373a30,0x186015a383a31,0x18e0160383a32,0x19a016a393a33,0x1a1016e393934,0x1a601733a3a34,0x1ad01773a3935,0x1b8017f3b3936,0x1bc01833c3936,0x1c401883c3937,0x1cc018d3c3938,0x1cf01903d3938,0x1d701963d3939,0x1da01983e3939,0x1e501a03f393a,0x1f001a840393b,0x1f301aa41393b,0x1fb01af41393c,0x1fd01b142393c,0x1fc01ae42383c,0x20601b543383d,0x20901b744383d]
  | 107 => #[0x20b01b945383d,0x21501bf46383e,0x21801c247383e,0x21b01c448383e,0x22701cb4a383f,0x23201d24f373f,0x23401d350373f,0x23701d551373f,0x23001d251373e,0x23201d452373e,0x23301d253363e,0x22c01cf53363d,0x22e01d154363d,0x22701ce54363c,0x22a01cf55363c,0x22601ce56363b,0x21f01cb56363a,0x22101cd57363a,0x21901c6573539,0x21a01c9573639,0x21201c3573538,0x21501c5583538,0x20801be583536,0x1fa01b7583534,0x1fd01b9593534,0x1f701b6593533,0x1ef01b0593432,0x1f001b2593532,0x1e801ac593431,0x1e201a8593430,0x1d901a258342f,0x1db01a559342f,0x1d2019e58342e,0x1cc019a58342d,0x1c6019658342c,0x1bf019258342b,0x1b6018c57342a,0x1b00187573429,0x1af0186573329,0x1a80182573328,0x1a2017d573327,0x1990176563326,0x1930172563325,0x18d016e563324,0x1830166553323,0x17d0162553322,0x16e0155543320,0x15e014953331e,0x15d014753321e,0x14d013b52321c,0x12301174f3217,0x10200f94d3113,0xf200eb4c3111,0xe700e04b3110,0x78005f232c26,0x920075212b29,0xa70087202b2b,0xbb00981f2b2d,0xc1009c1e2b2e,0xbe00981e2a2e,0xce00a71e2b2f,0xdd00b21d2a31,0xea00bc1d2a32,0xef00c01c2a33]
  | 108 => #[0xfb00c91c2a34,0x10600d21c2a35,0x10300cf1c2935,0x10f00d71c2936,0x11a00e01c2937,0x12400e81c2938,0x12f00f01c2939,0x12c00ec1c2839,0x13900f71c293a,0x13600f31c283a,0x14000fb1c283b,0x14a01021c283c,0x14f01061d283c,0x159010d1d283d,0x15601091d273d,0x15a010d1e273d,0x16401131e273e,0x16801171f273e,0x16501121f263e,0x17b012322263f,0x17f012623263f,0x189012c26253f,0x18a012b27243f,0x18d012f27253f,0x184012a27253e,0x189012c29243e,0x18d012f2a243e,0x189012e2b243d,0x18d01312c243d,0x185012d2c243c,0x186012b2d233c,0x18a012f2e233c,0x186012d2f233b,0x18a013030233b,0x182012c30233a,0x186012f31233a,0x183012b31223a,0x180012a322239,0x184012d332239,0x17c0129332238,0x180012c342238,0x1790128342237,0x1750127352236,0x1770126362136,0x16f0122362135,0x1730126372135,0x16c0121372134,0x1700125382134,0x1690121382133,0x16d0124392133,0x1660120392132,0x16a01233a2132,0x163011f3a2131,0x161011c3a2031,0x165011f3b2031,0x15e011b3b2030,0x15701173b202f,0x15b011b3c202f,0x15401163c202e,0x158011a3d202e,0x15101163d202d,0x14a01123d202c,0x14f01163e202c,0x146010e3e1f2b]
  | 109 => #[0x13f010a3e1f2a,0x144010e3f1f2a,0x13d010a3f1f29,0x13601053f1f28,0x13b010a401f28,0x1340105401f27,0x12d0101401f26,0x12b0101411f25,0x12900fe411e25,0x12200f9411e24,0x11c00f5411e23,0x12000f9421e23,0x11a00f5421e22,0x11300f0421e21,0x10c00ec421e20,0x10600e7421e1f,0x10b00ec431e1f,0x10300e5431d1e,0xfc00e0431d1d,0xf600dc431d1c,0xef00d7431d1b,0xe900d2431d1a,0xe200cd431d19,0xdc00c8431d18,0xd500c3431d17,0xa10099431c0f,0x9a0092431b0e,0x94008d431b0d,0x8e0088431b0c,0x880083431b0b,0x650063421b07,0x650062421a07,0x5f005d421a06,0x3c1806,0x3b1807,0x3a1809,0x39180b,0x38180d,0x38170d,0x341713,0x341714,0x331715,0x331615,0x311617,0x311618,0x301619,0x30161a,0x2f151a,0x2f161b,0x2e161c,0x2d151c,0x2d151d,0x2c151e,0x2a1521,0x291422,0x281423,0x271424,0x261425,0x251426,0xd0001251427,0x1a0006241428,0x241328,0x231329,0x11000222132a]
  | 110 => #[0x1e000721132b,0x27000c20132c,0x3000101f132d,0x3700141e132e,0x2200081e122e,0x2c000d1d122f,0x2600091b1131,0x390012191133,0x410016181134,0x48001a171135,0x50001d161136,0x3c0011161036,0x440015151037,0x4c0019141038,0x53001d131039,0x14083b,0x15083a,0x160839,0x170838,0x170837,0x1a0736,0x1a0735,0x1c0634,0x1d0633,0x1d0632,0x1f0631,0x1f0630,0x200630,0x21052f,0x22052e,0x23052d,0x23052c,0x24042c,0x24042b,0x25042b,0x25042a,0x260429,0x270428,0x280427,0x290426,0x2a0325,0x2b0324,0x2c0323,0x2c0322,0x2d0321,0x2d0221,0x2e0320,0x2f021f,0x2f021e,0x30021d,0x31021c,0x32021a,0x32011a,0x330119,0x330118,0x350116,0x350115,0x360015,0x360114,0x370012,0x380011,0x39000f,0x3a000d,0x3b000b]
  | 111 => #[0x3c0009,0x3d0007,0x68000e400117,0x78001d400217,0x7c001d400218,0x80001d400219,0x84001d40021a,0x87001d40021b,0x9b002b3f031f,0x92002b3e031f,0x97002b3e0320,0x9b002b3e0321,0xa0002b3e0322,0x97002a3d0322,0x9c002b3d0323,0xa800383d0423,0xad00393d0424,0xaa00383c0425,0xa700373b0426,0xac00373b0427,0xa900363a0428,0xaf00363a0429,0xa70035390429,0xb9004239052a,0xbe004339052b,0xb7004138052b,0xbc004238052c,0xbb004037052d,0xcc004e37062e,0xc5004c36062e,0xcb004d36062f,0xc4004b35062f,0xca004c350630,0xc9004a340631,0xc80049330632,0xc80048320633,0xd30054320733,0xd30053310734,0xd30052300735,0xd300512f0736,0xde005d2f0836,0xdf005c2e0837,0xd800592d0837,0xdf005b2d0838,0xd900582c0838,0xe0005a2c0839,0xd900572b0839,0xda00562a083a,0xe500622a093a,0xdf005f29093a,0xe6006129093b,0xe0005e28093b,0xe1005d27093c,0xec0069270a3c,0xe60065260a3c,0xdb005a26093c,0xdf0062250a3c,0xe70065250a3d,0xe10062240a3d,0xe30061230a3e,0xe70069220b3e,0xe10065210b3e,0xe30065200b3f,0xdc00611f0b3f]
  | 112 => #[0xe000681e0c3f,0xd900641d0c3f,0xd200601c0c3f,0xd600651b0d3f,0xcf00611a0d3f,0xc4005c1a0d3e,0xc70061190e3e,0xb40055180e3d,0xbe005f180f3d,0xb20058180f3c,0xa60051180f3b,0x9c004a170f3b,0xa7005417103b,0xb0005a18103b,0xa3005218103a,0x99004b17103a,0x950049181039,0x8a0042171039,0x860040181038,0x81003f181137,0x6b0031191135,0x63002d191234,0x4b001d191233,0x4400191a1232,0x1900041a1231,0x1b1230,0x2a000c1b1330,0x1c132e,0x1d132c,0x1e132b,0xbb00b4481c0d,0xdc00d14a1c11,0xf700e84c1d14,0x10700f44d1d16,0x10c00f74d1d17,0x11b01034e1d19,0x125010a4f1d1a,0x12a010d4f1d1b,0x13a011a501e1d,0x1490124511e1f,0x14e0126511e20,0x15d012f521e22,0x1620132521e23,0x1640135521f23,0x16d013b531f24,0x172013d531f25,0x1780140531f26,0x17d0142531f27,0x1860147541f28,0x18c0149541f29,0x18d014d542029,0x193014f54202a,0x198015154202b,0x19e015354202c,0x1a4015554202d,0x1aa015754202e,0x1af015954202f,0x1b1015e54212f,0x1b70160542130,0x1bd0161542131,0x1c30163542132,0x1c80165542133,0x1ce0166542134,0x1cb0165532134]
  | 113 => #[0x1cd016a532234,0x1d3016c532235,0x1d9016d532236,0x1dc016d522237,0x1e3016f522238,0x1e0016d512238,0x1e20173512338,0x1e80174512339,0x1ec017550233a,0x1ef01754f233b,0x1f5017a4e243c,0x1f201794d243c,0x1f9017b4d243d,0x1f601794c243d,0x1fc017b4c243e,0x1fa017a4b243e,0x1fc017f4b253e,0x1f9017d4a253e,0x1f701784a243e,0x1f7017c49253e,0x1fb017c48253f,0x1f8017b47253f,0x1f5017946253f,0x1f0017943263f,0x1ed017842263f,0x1ea017641263f,0x1ed017b41273f,0x1e001743f273e,0x1dc01723e273e,0x1d2016c3d273d,0x1d401713d283d,0x1d1016e3c283d,0x1ce016c3b283d,0x1c601683b283c,0x1c301663a283c,0x1b8015f39283b,0x1ba016339293b,0x1b7016038293b,0x1ad015838283a,0x1ac015937293a,0x1a40155372939,0x1a00152362939,0x199014d362938,0x195014a352938,0x1830140342a36,0x1770138332a35,0x16f0132332a34,0x1630129322a33,0x15a0123322a32,0x1540120322b31,0x1450113312a30,0x1470116312b30,0x13e0110312b2f,0x1360109312b2e,0x12d0103312b2d,0x12800fe302b2d,0x11f00f7302b2c,0x11600f0302b2b,0x10f00eb302c2a,0x10500e3302c29,0xfc00db302c28,0xf200d4302c27,0xe800cb302c26,0xde00c3302c25]
  | 114 => #[0xd400ba302c24,0xc900b1302c23,0xbe00a8302c22,0xc000aa302d22,0xbd00a8312d21,0xb2009e312d20,0xa60093312d1f,0x9a0088312d1e,0x8d007d312d1d,0x7f0070312d1c,0x7d006e322d1b,0x6e0060322d1a,0x6f0062322e1a,0x5f0053322e19,0x49003e322d18,0x49003f332e17,0x2f0026332e16,0x342e14,0x342e13,0x352e12,0x352e11,0x362f0f,0x382f0b,0x392f09,0x3a2f07,0x14c013a53321b,0x156014354331c,0x178015f573320,0x1b2018c5c3327,0x1c5019a5e3429,0x1ce01a15f342a,0x1e601b061342d,0x23501e0673637,0x25301ed69363b,0x25901ef69363c,0x25f01f169363d,0x26101f569373d,0x26701f769373e,0x26901f767373f,0x26601f865383f,0x25b01f363383e,0x25901f162383e,0x25001ed61383d,0x25001ef60393d,0x24701ea5f393c,0x24401e85e393c,0x23e01e55e393b,0x23b01e45d393b,0x23201df5c393a,0x23001dd5b393a,0x22901d95b3939,0x22601d75a3939,0x22001d45a3938,0x21d01d2593938,0x20a01c6573936,0x20c01c9573a36,0x20101c0563935,0x20201c3563a35,0x1f901bc553a34,0x1f601ba543a34,0x1ef01b6543a33,0x1e601af533a32,0x1e301ac523a32,0x1dc01a8523a31]
  | 115 => #[0x1d201a1513a30,0x1c80199503a2f,0x1be01924f3a2e,0x1b7018d4f3a2d,0x1b4018a4e3a2d,0x1ad01854e3a2c,0x1aa01824d3a2c,0x1a3017d4d3a2b,0x1a0017a4c3a2b,0x19901754c3a2a,0x18f016d4b3a29,0x18901694b3b28,0x17e01604a3b27,0x177015b4a3b26,0x1730157493b26,0x16c0152493b25,0x1620148483b24,0x15a0143483b23,0x14f0139473b22,0x1480133473b21,0x144012f463b21,0x13d0129463b20,0x131011f453b1f,0x12a0119453b1e,0x1230113453b1d,0x11e010e443b1d,0x1170108443b1c,0x10f0101443b1b,0x10300f6433b1a,0xfb00ef433b19,0xef00e3423b18,0xe700dd423b17,0xdf00d6423b16,0xd800cf423c15,0xca00c2413c14,0xc200bb413c13,0xba00b3413c12,0xa2009c403c10,0x990094403c0f,0x90008c403c0e,0x5400523f3c09,0x4800473f3c08,0x3c003b3f3c07,0x2e002d3f3c06,0x1c001b3f3c05]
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
  k < 7405 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5600 : ∀ i : Fin 32, validPacked (5600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5632 : ∀ i : Fin 32, validPacked (5632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5664 : ∀ i : Fin 32, validPacked (5664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5696 : ∀ i : Fin 32, validPacked (5696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5728 : ∀ i : Fin 32, validPacked (5728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5760 : ∀ i : Fin 32, validPacked (5760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5792 : ∀ i : Fin 32, validPacked (5792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5824 : ∀ i : Fin 32, validPacked (5824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5856 : ∀ i : Fin 32, validPacked (5856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5888 : ∀ i : Fin 32, validPacked (5888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5920 : ∀ i : Fin 32, validPacked (5920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5952 : ∀ i : Fin 32, validPacked (5952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5984 : ∀ i : Fin 32, validPacked (5984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6016 : ∀ i : Fin 32, validPacked (6016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6048 : ∀ i : Fin 32, validPacked (6048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6080 : ∀ i : Fin 32, validPacked (6080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6112 : ∀ i : Fin 32, validPacked (6112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6144 : ∀ i : Fin 32, validPacked (6144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6176 : ∀ i : Fin 32, validPacked (6176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6208 : ∀ i : Fin 32, validPacked (6208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6240 : ∀ i : Fin 32, validPacked (6240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6272 : ∀ i : Fin 32, validPacked (6272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6304 : ∀ i : Fin 32, validPacked (6304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6336 : ∀ i : Fin 32, validPacked (6336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6368 : ∀ i : Fin 32, validPacked (6368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6400 : ∀ i : Fin 32, validPacked (6400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6432 : ∀ i : Fin 32, validPacked (6432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6464 : ∀ i : Fin 32, validPacked (6464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6496 : ∀ i : Fin 32, validPacked (6496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6528 : ∀ i : Fin 32, validPacked (6528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6560 : ∀ i : Fin 32, validPacked (6560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6592 : ∀ i : Fin 32, validPacked (6592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6624 : ∀ i : Fin 32, validPacked (6624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6656 : ∀ i : Fin 32, validPacked (6656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6688 : ∀ i : Fin 32, validPacked (6688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6720 : ∀ i : Fin 32, validPacked (6720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6752 : ∀ i : Fin 32, validPacked (6752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6784 : ∀ i : Fin 32, validPacked (6784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6816 : ∀ i : Fin 32, validPacked (6816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6848 : ∀ i : Fin 32, validPacked (6848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6880 : ∀ i : Fin 32, validPacked (6880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6912 : ∀ i : Fin 32, validPacked (6912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6944 : ∀ i : Fin 32, validPacked (6944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6976 : ∀ i : Fin 32, validPacked (6976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7008 : ∀ i : Fin 32, validPacked (7008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7040 : ∀ i : Fin 32, validPacked (7040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7072 : ∀ i : Fin 32, validPacked (7072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7104 : ∀ i : Fin 32, validPacked (7104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7136 : ∀ i : Fin 32, validPacked (7136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7168 : ∀ i : Fin 32, validPacked (7168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7200 : ∀ i : Fin 32, validPacked (7200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7232 : ∀ i : Fin 32, validPacked (7232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7264 : ∀ i : Fin 32, validPacked (7264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7296 : ∀ i : Fin 32, validPacked (7296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7328 : ∀ i : Fin 32, validPacked (7328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7360 : ∀ i : Fin 32, validPacked (7360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7392 : ∀ i : Fin 13, validPacked (7392+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 7405) : validPacked i := by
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
  by_cases h5600 : i < 5632
  · have hh := validCert_5600 ⟨i-5600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5632 : i < 5664
  · have hh := validCert_5632 ⟨i-5632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5664 : i < 5696
  · have hh := validCert_5664 ⟨i-5664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5696 : i < 5728
  · have hh := validCert_5696 ⟨i-5696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5728 : i < 5760
  · have hh := validCert_5728 ⟨i-5728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5760 : i < 5792
  · have hh := validCert_5760 ⟨i-5760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5792 : i < 5824
  · have hh := validCert_5792 ⟨i-5792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5824 : i < 5856
  · have hh := validCert_5824 ⟨i-5824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5856 : i < 5888
  · have hh := validCert_5856 ⟨i-5856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5888 : i < 5920
  · have hh := validCert_5888 ⟨i-5888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5920 : i < 5952
  · have hh := validCert_5920 ⟨i-5920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5952 : i < 5984
  · have hh := validCert_5952 ⟨i-5952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5984 : i < 6016
  · have hh := validCert_5984 ⟨i-5984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6016 : i < 6048
  · have hh := validCert_6016 ⟨i-6016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6048 : i < 6080
  · have hh := validCert_6048 ⟨i-6048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6080 : i < 6112
  · have hh := validCert_6080 ⟨i-6080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6112 : i < 6144
  · have hh := validCert_6112 ⟨i-6112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6144 : i < 6176
  · have hh := validCert_6144 ⟨i-6144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6176 : i < 6208
  · have hh := validCert_6176 ⟨i-6176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6208 : i < 6240
  · have hh := validCert_6208 ⟨i-6208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6240 : i < 6272
  · have hh := validCert_6240 ⟨i-6240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6272 : i < 6304
  · have hh := validCert_6272 ⟨i-6272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6304 : i < 6336
  · have hh := validCert_6304 ⟨i-6304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6336 : i < 6368
  · have hh := validCert_6336 ⟨i-6336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6368 : i < 6400
  · have hh := validCert_6368 ⟨i-6368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6400 : i < 6432
  · have hh := validCert_6400 ⟨i-6400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6432 : i < 6464
  · have hh := validCert_6432 ⟨i-6432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6464 : i < 6496
  · have hh := validCert_6464 ⟨i-6464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6496 : i < 6528
  · have hh := validCert_6496 ⟨i-6496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6528 : i < 6560
  · have hh := validCert_6528 ⟨i-6528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6560 : i < 6592
  · have hh := validCert_6560 ⟨i-6560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6592 : i < 6624
  · have hh := validCert_6592 ⟨i-6592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6624 : i < 6656
  · have hh := validCert_6624 ⟨i-6624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6656 : i < 6688
  · have hh := validCert_6656 ⟨i-6656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6688 : i < 6720
  · have hh := validCert_6688 ⟨i-6688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6720 : i < 6752
  · have hh := validCert_6720 ⟨i-6720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6752 : i < 6784
  · have hh := validCert_6752 ⟨i-6752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6784 : i < 6816
  · have hh := validCert_6784 ⟨i-6784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6816 : i < 6848
  · have hh := validCert_6816 ⟨i-6816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6848 : i < 6880
  · have hh := validCert_6848 ⟨i-6848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6880 : i < 6912
  · have hh := validCert_6880 ⟨i-6880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6912 : i < 6944
  · have hh := validCert_6912 ⟨i-6912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6944 : i < 6976
  · have hh := validCert_6944 ⟨i-6944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6976 : i < 7008
  · have hh := validCert_6976 ⟨i-6976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7008 : i < 7040
  · have hh := validCert_7008 ⟨i-7008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7040 : i < 7072
  · have hh := validCert_7040 ⟨i-7040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7072 : i < 7104
  · have hh := validCert_7072 ⟨i-7072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7104 : i < 7136
  · have hh := validCert_7104 ⟨i-7104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7136 : i < 7168
  · have hh := validCert_7136 ⟨i-7136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7168 : i < 7200
  · have hh := validCert_7168 ⟨i-7168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7200 : i < 7232
  · have hh := validCert_7200 ⟨i-7200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7232 : i < 7264
  · have hh := validCert_7232 ⟨i-7232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7264 : i < 7296
  · have hh := validCert_7264 ⟨i-7264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7296 : i < 7328
  · have hh := validCert_7296 ⟨i-7296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7328 : i < 7360
  · have hh := validCert_7328 ⟨i-7328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7360 : i < 7392
  · have hh := validCert_7360 ⟨i-7360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_7392 ⟨i-7392,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,36,768,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x22002100200020001f001e001e001d001c001c001b001a0019001800170016,0x2d002c002b002b002a00290029002900280027002700260026002500240023,0x3b003a003900380037003700360035003400330033003200310030002f002e,0x46004500440044004300420042004100410040003f003f003e003d003c003c,0x50004f004e004d004d004c004c004c004b004b004a004a0049004800470047,0x58005800570057005600560056005500540054005300530053005100520051,0x5d005d005d005c005c005c005c005c005b005a005a005a005a005900590059,0x600060005f005f005f005e005e005e005e005e005e005e005e005d005d005d,0x64006300620061006100610061006100610060006000600060006000600060,0x6d006d006d006c006c006c006b006a00690068006800670067006600660065,0x76007600760075007500740073007200720072007100700070006f006e006e,0x8200810080007f007e007d007d007c007c007b007b007a0079007900780077,0x8d008c008b008a008900890088008700860085008500840084008300830082,0x98009700970096009500940094009300920091009100900090008f008f008e,0xa700a600a500a400a300a200a100a0009f009f009e009d009c009b009a0099,0xb600b500b400b300b200b100b000af00ae00ad00ad00ac00ab00aa00a900a8,0xc300c200c100c000bf00be00be00bd00bc00bb00ba00ba00b900b800b800b7,0xcd00cc00cc00cb00cb00ca00c900c900c800c700c700c600c500c400c400c3,0xd800d700d600d600d500d400d400d300d300d200d100d100d000cf00cf00ce,0xe100e000e000df00df00de00de00dd00dc00dc00db00db00da00d900d900d8,0xea00e900e800e800e700e700e600e600e500e500e400e400e300e200e200e2,0xf500f500f400f400f300f200f200f100f100f000f000ef00ee00ed00ec00eb,0xfe00fe00fd00fd00fc00fb00fb00fa00f900f800f800f800f700f600f600f6,0x108010701060106010501050104010401030102010201010101010000ff00ff,0x10f010f010e010e010e010d010d010d010c010c010b010b010b010a010a0109,0x116011501140114011401130113011201120112011101110111011001100110,0x11d011c011c011c011b011a011a011a01190119011901180117011701150116,0x125012401230123012201220121012101210120011f011f011f011e011e011d,0x12b012b012b012a012a012a0129012901280128012801270127012701260125,0x133013301330132013101310130012f012f012e012e012d012d012d012c012c,0x13c013b013b013a013a01390139013801370137013701360135013501350134,0x148014801470146014601450145014401430143014201410140013f013e013d,0x15401540153015201510150014f014e014d014d014c014b014b014a014a0149,0x16201610160015f015e015d015c015b015a0159015901580157015601560155,0x16e016e016d016c016b016a016a016a01690168016801670166016501640163,0x17d017c017b017a01790178017701770176017501740173017201710170016f,0x18b018a018901890188018701860185018401830182018201810180017f017e,0x1980198019701960195019401930192019201910190018f018e018d018d018c,0x1a501a401a301a201a201a101a0019f019e019d019d019c019c019b019a0199,0x1af01af01ae01ad01ad01ac01ab01aa01aa01a901a901a801a801a701a701a6,0x1b801b801b701b601b601b501b401b301b201b201b201b101b101b001b001b0,0x1bf01bf01bf01be01bd01bc01bb01bb01ba01ba01ba01ba01b901b901b901b8,0x1c601c501c301c401c401c301c201c201c201c101c101c101c101c001c001bf,0x1ca01ca01ca01c901c901c901c801c801c801c801c701c701c701c701c601c6,0x1d101d001d001d001cf01cf01ce01ce01cd01cc01cc01cc01cc01cb01cb01cb,0x1dd01dc01db01db01da01d901d801d701d701d601d501d401d301d301d201d2,0x1e501e401e301e301e201e101e101e001e001e001df01df01df01de01de01dd,0x1f201f201f101f001ef01ee01ee01ed01ed01ec01eb01ea01e901e801e701e6,0x1fd01fc01fb01fb01fa01f901f801f801f701f701f601f501f401f401f301f3,0x2090208020702060205020402030202020202010201020001ff01ff01ff01fe,0x2150215021402140213021202110210020f020e020d020d020c020b020b020a,0x22102200220021f021e021e021d021c021c021b021a02190218021702170216,0x22e022e022d022c022b022b022a022902280227022702260225022402230222,0x23a02390239023802370236023502350234023302320232023102300230022f,0x248024702470246024502440243024202410240023f023e023d023c023c023b,0x25702560255025402530252025102510250024f024e024d024c024b024a0249,0x2660265026502640263026202610260025f025e025d025c025b025a02590258,0x271027102700270026f026e026d026c026b026a026902680268026702670266,0x27e027d027d027c027b027a0279027902780277027702760275027402730272,0x285028502850284028302830283028202820282028102800280027f027f027f,0x28c028c028b028b028b028a028a028902890289028802880288028702860285,0x28e028e028e028e028e028e028e028d028d028e028d028d028d028c028c028c,0x29102910290028f028f028f028f028f028f028f028f028f028f028f028e028e,0x296029502950294029402940293029302930292029202910291029102910291,0x29f029f029e029d029d029c029c029c029b029a029a02990297029802970296,0x2ab02aa02aa02a902a802a702a602a502a402a402a302a302a202a102a102a0,0x2b802b702b602b502b502b402b402b302b202b102b002af02ae02ad02ac02ac,0x2c602c502c402c302c202c102c002bf02be02bd02bc02bb02ba02b902b902b8,0x2d402d302d202d102d002cf02cf02ce02cd02cd02cc02cb02ca02c902c802c7,0x2e102e002e002df02de02de02dd02dc02dc02db02da02d902d802d702d602d5,0x2ef02ee02ed02ec02eb02ea02e902e802e702e702e602e602e502e402e302e2,0x2f902f802f802f702f602f502f502f402f402f302f202f202f102f002f002f0,0x3060305030503040303030203010300030002ff02fe02fe02fd02fc02fb02fa,0x31203110310030f030e030e030d030d030c030b030a03090308030803070307,0x31e031d031c031c031b031a0319031803180317031703160315031503140313,0x3290329032803280327032703260325032403240323032203210320031f031f,0x334033303330332033103310330032f032f032e032e032d032c032b032a032a,0x33e033e033d033c033b033b033a033903390338033703370336033603350334,0x346034603450344034403430343034203420342034103400340033f033f033e,0x34d034c034c034c034b034b034b034a03490349034803480348034703470347,0x352035203510351035103510350035003500350034f034f034f034f034e034d,0x359035803570357035703570357035603550355035403540354035403530352,0x35e035d035d035d035c035c035b035b035a035a035a035a0359035903590359,0x3650364036303620362036103610361036003600360035f035f035f035e035e,0x36e036e036e036d036d036c036b036a036a0369036903680367036703660366,0x37a03790378037703770376037603750375037403740373037203710370036f,0x387038603860385038403830382038103810380037f037e037d037c037b037b,0x396039503940393039203910390038f038e038d038c038b038a038a03890388,0x3a503a403a303a203a103a0039f039e039d039d039c039b039a039903980397,0x3b103b003af03ae03ad03ac03ac03ab03aa03aa03aa03a903a803a703a603a6,0x3bf03be03bd03bc03bb03ba03ba03b903b803b703b603b503b403b303b203b2,0x3cd03cc03cb03ca03c903c803c703c703c603c503c403c303c203c103c003c0,0x3d903d803d803d703d603d503d403d303d203d103d103d003d003cf03ce03ce,0x3e403e303e203e203e103e003e003e003df03de03dd03dc03dc03db03da03d9,0x3ee03ee03ed03ed03ed03ec03eb03ea03ea03e903e803e803e703e603e503e5,0x3f603f503f403f403f403f303f303f303f203f203f103f003f003ef03ef03ef,0x3fd03fc03fc03fc03fb03fb03fa03fa03f903f903f803f803f703f703f603f6,0x4040404040404030402040204010401040104010400040003ff03fe03fe03fe,0x40a040a04090409040904080408040704070407040604060406040604050405,0x41304130412041104100410040f040e040e040e040d040c040c040b040b040a,0x41a041a041a0419041904190418041804170416041504150414041404140413,0x42204220421042004200420041f041e041e041d041d041d041c041c041b041b,0x42c042c042b042a042904290428042704270426042604250425042404230423,0x438043804370436043504340433043204310430042f042f042e042e042d042d,0x4440443044304420441044104400440043f043e043d043c043c043b043a0439,0x4510450044f044e044d044c044b044a044a0449044904480447044704460445,0x45e045d045c045b045a04590459045804570456045504540454045304530452,0x46a0469046904680467046704660465046404630463046204610460045f045e,0x478047704760476047504740473047204710470046f046e046e046d046c046b,0x48604850485048404840483048204810480047f047e047d047c047b047a0479,0x495049404940493049204910490048f048e048d048c048b048a048904880487,0x4a204a104a104a0049f049e049d049c049c049b049a04990498049704960496,0x4ac04ab04aa04aa04a904a804a804a704a704a604a504a404a404a304a304a2,0x4b404b304b304b204b204b104b104b104b104b004af04ae04ae04ad04ad04ad,0x4bb04ba04ba04ba04ba04b904b904b904b904b704b804b704b604b504b504b5,0x4be04be04be04be04be04be04be04bd04bd04bd04bc04bc04bc04bb04bb04bb,0x4c204c204c204c104c104c104c104c104c104c104c004bf04bf04bf04be04be,0x4c704c704c604c604c604c604c504c404c404c404c304c304c304c304c204c2,0x4cf04cf04ce04cd04cc04cb04cb04ca04c904c904c904c804c804c804c704c7,0x4d804d704d604d604d504d504d504d404d304d304d204d104d004d004d004cf,0x4e404e304e304e204e104e104e004df04de04dd04dd04dc04db04da04d904d8,0x4ee04ed04ec04ec04eb04ea04ea04e904e904e804e704e704e604e604e504e5,0x4fb04fa04f904f804f804f704f604f504f404f304f304f204f104f104f004ef,0x5060505050505040503050205010501050004ff04ff04fe04fd04fd04fc04fc,0x51105100510050f050e050d050d050c050b050b050a05090509050805080507,0x51b051a051a051905180518051705160515051505140513051305120511]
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

def localPhase1 : Phase := ⟨0,36,800,32⟩
def refs1 : Array ℕ := #[0x5270526052505250524052305230522052105200520051f051e051e051d051c,0x53105300530052f052f052e052d052d052c052b052b052a0529052805280527,0x53d053c053b053b053a05390539053805370537053605350534053300180532,0x2d002d054605460545054405440544054305420542054105410540053f053e,0x549003a0039054805470037003600350034003300330032003100300030002e,0x554055305520552055105500550054f054f054e054d054d054c054b003c054a,0x50055b004d004d004d055a055a055a05590559055805580557055605550555,0x58005800570057005600560056005500540054005300530053005100510051,0x55c005d005d005c005c005c005c005c005b005a005a005a005a005900590059,0x55f055f055e055e055e055d005e055d055d005e005e055d055d005d005d055c,0x6400640065056005600560056005600560055f055f055f055f055f055f055f,0x6d006d006d006c006c006c006c006a00690069006900670067006700670065,0x76007600760075007500740073007200720072007100700070006f006e006e,0x8200810080007f007e007d007d007c007c007b007b007a0079007900780077,0x8d008c008b008a008900890088008700860085008500840084008300830082,0x98009700970096009500940094009300920091009100900090008f008f008e,0xa70565056400a400a30563056200a0009f0561009e009d009c009b009a0099,0x573057205710570056f056e056d056c056b056a056a056905680567056600a8,0x57a00c200c100c1057900be00be0578057700bb00bb00bb0576057505750574,0xcd00cc00cc00cb00cb00ca00c900c900c800c700c700c600c500c400c4057a,0xd8057b00d600d600d500d400d400d300d300d200d100d100d000cf00cf00ce,0x583058205820581058105800580057f057e057e057d00db00da057c057c00d8,0xe900e9058a058a058905890588058805870587058605860585058405840584,0xf5058c00f400f400f300f200f200f100f100f000f000f0058b00ed00ec00ec,0x59505950594059405930592059205910590058f058f058f058e058d058d00f6,0x107059e059d059d059c059c059b059b059a0599059905980598059705960596,0x5a405a405a305a305a305a205a205a205a105a105a005a005a0059f059f010a,0x11505aa05a905a905a905a805a805a705a705a705a605a605a605a505a505a5,0x5b105b005b005b005af05ae05ae05ae05ad05ad05ad05ac05ab05ab05aa0115,0x5b805b805b705b705b605b605b505b505b505b405b305b305b305b205b205b1,0x5be05be05be05bd05bd05bd05bc05bc05bb05bb05bb05ba05ba05ba05b905b8,0x5c605c605c605c505c405c405c405c305c305c205c205c105c105c005bf05bf,0x5d005cf05cf05ce05ce05cd05cc05cb05ca05ca05ca05c905c805c805c805c7,0x5dc05db05da05d905d905d805d805d705d605d605d505d405d305d205d205d1,0x5e705e705e605e505e405e305e305e205e105e105e005df05df05de05de05dd,0x5f505f505f405f305f205f105f005ef05ee05ed05ed05ec05eb05ea05e905e8,0x60206020601060005ff05fe05fe05fe05fd05fc05fb05fa05f905f805f705f6,0x6110610060f060e060d060c060b060b060a0609060806070606060506040603,0x61f061e061d061d061c061b061a061906180617061606160615061406130612,0x62c062c062b062a062906280627062606260625062406230622062106210620,0x639063806370636063606350634063306320631063106300630062f062e062d,0x64306430642064106410640063f063e063e063d063d063c063c063b063b063a,0x64c064c064b064a064a06490648064706460646064606450645064406440644,0x65106510651065106500650064f064f064e064e064e064e064d064d064d064c,0x657065606550655065506550654065406540653065306530653065206520651,0x65c065c065c065b065b065b0659065a065a0659065806580658065806570657,0x66406630663066306620662066106610660065f065e065e065e065d065d065d,0x66f066e066d066d066c066b066a066a066a0669066906680667066606650665,0x67806770676067606750674067406730673067306720672067206710670066f,0x68406840683068206810680067f067e067e067d067c067c067b067a067a0679,0x6910690068f068f068e068d068c068b068a0689068806870686068606850685,0x69d069c069b069b069a06990698069706970696069506940693069306930692,0x6a906a906a806a806a706a606a506a406a306a306a206a206a106a0069f069e,0x6b506b406b406b306b206b206b106b006b006af06ae06ad06ac06ab06ab06aa,0x6c106c106c106c006bf06bf06be06bd06bc06bb06ba06b906b806b706b706b6,0x6cf06ce06cd06cc06cb06ca06c906c906c806c706c606c606c506c406c306c2,0x6dd06dc06dc06db06da06d906d806d706d606d506d406d306d206d106d106d0,0x6eb06ea06e906e806e706e606e506e506e406e306e206e106e006df06df06de,0x6fa06f906f906f806f706f606f506f406f306f206f106f006ef06ee06ed06ec,0x705070507040704070307020701070006ff06fe06fd06fc06fc06fb06fb06fa,0x71207110710070f070e070e070d070d070c070b070b070a0709070807070706,0x719071907190718071707170717071507150716071507140714071307130713,0x2910291029002900290071e071e071d071d071d071c071c071c071b071a0719,0x72007200720072007200720071f071f071f071f071f071f071f029102910291,0x723072307220721072107210721072107210721072107200720072107200720,0x728072707270726072607260725072507250724072407230723072307230723,0x73107310730072f072f072e072e072e072d072c072c072b0729072a07290728,0x73d073c073c073b073a07390738073707360736073507350734073307330732,0x74907480747074607460745074507440743074207410740073f073f073e073e,0x7570756075507540753075207510750074f074e074d074c074b074a074a0749,0x765076407630762076107600760075f075e075e075d075c075b075a07590758,0x772077107710770076f076f076e076d076d076c076b076a0769076807670766,0x77f077e077e077d077c077b077a077907780778077707770776077507740773,0x78a078907880787078607850785078407840783078207820781078007800780,0x79607950795079407930792079107900790078f078e078e078d078c078c078b,0x7a307a207a107a0079f079f079e079e079d079c079b079a0799079807970797,0x7ae07ad07ac07ac07ab07aa07a907a807a807a707a707a607a507a507a407a4,0x329032903280328032703270326032503240324032307b00320032007af07af,0x7b407b3033307b207b103310330032f032f032e032e032d032c032b032a032a,0x7bf07be07bd07bc07bb07bb07ba07b907b907b807b707b707b607b607b507b4,0x7c807c807c707c707c707c607c507c407c407c407c307c207c207c107c007bf,0x7d007cf07ce07ce07cd07cd07cd07cc07cb07cb07ca07ca07ca07c907c907c9,0x7d407d407d307d307d307d307d207d207d207d207d107d107d107d107d007d0,0x7da07d907d807d807d807d807d807d707d607d607d607d607d607d607d507d4,0x7e007df07df07df07dd07dd07de07dd07dc07db07db07db07da07da07da07da,0x73907e607e507e407e407e307e307e307e207e207e207e107e107e107e007e0,0x7ef07ef07ef07ee07ee07ed07ed07ec07ec07eb07ea07e907e807e807e707e7,0x7fb07fa07f907f807f807f707f707f607f607f507f507f407f307f207f107f0,0x808080708070806080508040803080208020801080007ff07fe07fd07fc07fc,0x8170816081508140813081208110810080f080e080d080c080b080b080a0809,0x826082508240823082208210820081f081e081e081d081c081b081a08190818,0x83208310830082f082e082d082d082c082b082b082b082a0829082808270827,0x8410840083f083e083d083c083b083a08390838083708360835083408330833,0x84f084e084d084c084b084a0849084908480847084608450844084308420842,0x85a085908590858085708560855085508540853085308520852085108500850,0x8640863086208620861086008600860085f085e085d085c085c085b085b085a,0x86e086e086d086d086d086c086b086a086a0869086808680867086608650865,0x875087408730873087308720872087208710871087008700870086f086f086f,0x87d087c087b087b087a087a0879087908780878087708770876087608750875,0x88408840884088308820882088108810881088108800880087f087e087e087e,0x88a088a08890889088908880888088708870887088608860886088608850885,0x893089308920891089008900890088f088f088f088e088d088d088c088b088a,0x899089908990898089808980897089708960895089508950894089408940893,0x8a008a0089f089e089e089e089d089c089c089b089b089b089a089a089a089a,0x8aa08aa08a908a808a708a708a708a608a608a508a408a308a308a208a108a1,0x8b408b408b308b208b108b008af08af08ae08ae08ad08ad08ac08ac08ab08ab,0x8c108c008bf08be08bd08bc08bb08bb08ba08b908b908b808b808b708b608b5,0x8cd08cc08cc08cb08ca08c908c808c708c708c608c608c508c408c408c308c2,0x8da08d908d908d808d708d608d508d408d308d208d108d008d008cf08cf08ce,0x8e708e608e608e508e408e408e308e208e108e008df08de08dd08dc08db08da,0x8f508f408f308f308f208f108f008ef08ee08ed08ec08eb08eb08ea08e908e8,0x9030902090209010901090008ff08fe08fd08fc08fb08fa08f908f808f708f6,0x912091109110910090f090e090d090c090b090a090909080907090609050904,0x91f091e091e091d091c091b091a091909190918091709160915091409130913,0x92909280927092709260925092509240924092309220921092109200920091f,0x93109300930092f092f092e092e092e092e092d092c092b092b092a092a092a,0x938093709370937093709360936093609360935093409340933093209320932,0x93b093b093b093b093b093b093a093909390939093909390939093809380938,0x9400940093f093e093e093d093d093d093d093d093d093c093c093c093b093b,0x946094509440944094409440943094209420942094109410941094109400940,0x94d094d094c094b094a094a094a094909480948094809470947094709450946,0x9550955095409540953095309530952095109510950094f094e094e094e094d,0x96209610960095f095e095d095c095b095a0959095909580957095609560955,0x96b096a09690969096809670967096609660965096509650964096409630963,0x9780977097709760976097509740973097209710970096f096e096e096d096c,0x9830982098209810980097f097e097e097d097c097c097b097a097a09790979,0xb098c098c098b098a000f000f098909880988098700130013098609850984,0x51c000009900990098f098e098e098d000600070007000800090009000a000b]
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

def localPhase2 : Phase := ⟨36,37,768,32⟩
def refs2 : Array ℕ := #[0x993099209910009000800070007000600050004000400030002000200010000,0x99a09990999099809980997099600110010099509950994000d000c000c0993,0x9a5002209a409a409a309a209a209a109a009a0099f001b099e099d099c099b,0x9b109b009af09ae09ad09ac09ab09ab09aa09a909a909a809a809a7002509a6,0x9bb09bb09ba09ba09b909b809b809b709b709b609b609b509b409b409b309b2,0x9c209c109c109c109c009c0004309bf09bf09be09be004009bd09bc09bc09bc,0x9cb09ca09ca09c9055b09c809c809c709c609c509c509c509c409c409c309c2,0x5a005909d009d009d000570057005709cf09ce09ce0054005409cd09cc09cb,0x5e005e005e005e005d005d005d005d005d09d109d109d109d1005a005a005a,0x9d20060005f005f005f005f005f005f005f005f005f005f005f005e005e005e,0x64006300630061006100610061006109d300600060006009d2006000600060,0x6d006d006d006c006c006c006b00690069006800680067006709d400660064,0x76007600760075007500740074007200720072007100700070006f006e006e,0x8200810081007f007f007d007d09d6007c09d509d5007a007a007900780078,0x8d008d09da008b0089008909d900870087008500850084008409d8008309d7,0x9e000970097009600960094009409df009209de009109dd009009dc008f09db,0xa700a700a500a500a300a200a200a009e2009f09e1009d009d009b009b0099,0xb600b500b400b300b200b100b100af09e400ad00ad00ac00ab00aa00a909e3,0xc300c200c100c000bf00be00be00bd00bc00bb00ba00ba00b900b800b800b7,0x9e900cc00cc09e809e800ca00c909e700c800c700c709e600c500c409e500c3,0x9f309f209f109f109f009ef09ef00d309ee09ed09ec09ec00d000cf09eb09ea,0x9fd09fc09fc09fb09fb09fa09fa09f909f809f809f709f709f609f509f409f3,0xa080a070a060a060a050a040a030a030a020a020a010a010a0009ff09fe09fe,0xa130a120a110a110a110a100a100a0f0a0f0a0e0a0e0a0d0a0c0a0b0a0a0a09,0xa1b0a1b0a1b0a1a0a190a190a180a170a170a160a150a150a150a140a140a14,0xa230a220a210a210a200a200a200a1f0a1e0a1e0a1d0a1d0a1d0a1c0a1c0a1c,0x11201110111011101100a270a270a260a260a250a250a25010d0a240a240a23,0xa290a2a0a290a280a280a280116011601160114011401130113011301130112,0xa310a310a300a300a2f0a2f0a2e0a2e0a2e011b011b011b0a2d0a2c0a2c0a2b,0xa380a370a360a360a360a350a340a340a340a340a330a330a330a330a320a31,0xa3f0a3f0a3e0a3d0a3d0a3d0a3c0a3c0a3b0a3b0a3b0a3a0a3a0a3a0a390a38,0xa480a480a480a470a460a450a440a430a430a420a420a410a410a410a400a40,0xa510a500a500a4f0a4f0a4e0a4e0a4d0a4c0a4c0a4c0a4b0a4a0a4a0a4a0a49,0x1480a590a58014601460a570a5701440a560a560a5501410a540a530a52013c,0x1540a5f015201520a5e0150014f014e014d0a5d0a5c014b0a5b014a014a0a5a,0x16201610160015f015e015d015b015b015a0159015901580157015601560a60,0x16e016e016d016c016b016a016a016a01690168016801670166016501640163,0x17d017c017b017a01790178017701770176017501740173017201710170016f,0x18b018a018901890188018701860185018401830182018201810180017f017e,0x1980198019701960195019401930192019201910190018f018e018d018d018c,0xa6301a301a30a620a6201a101a0019e019e019d0a61019c019c019a019a0199,0xa690a690a680a670a6701ac01ab0a660a660a650a650a640a6401a601a601a6,0xa710a710a700a6f0a6f0a6e0a6d0a6d0a6c0a6c0a6c0a6b0a6b0a6a0a6a0a6a,0xa780a780a770a760a740a750a740a740a730a730a730a730a720a720a720a71,0x1c80a7c0a7c0a7d0a7d0a7c0a7b0a7b0a7b0a7a0a7a0a790a790a790a790a78,0x1cd01cc01cc01cb01cb01cb0a800a7f0a7f0a7f0a7e0a7e0a7e0a7e01c801c8,0xa860a860a850a850a8501d10a840a830a820a820a810a810a8101cd01cd01cd,0xa8f0a8e0a8d0a8d0a8d0a8c0a8c0a8b0a8b0a8a0a890a880a880a870a8701d4,0xa990a980a980a970a960a960a950a940a930a930a920a910a910a900a900a90,0xaa60aa60aa50aa40aa30aa20aa20aa10aa00a9f0a9f0a9e0a9d0a9c0a9b0a9a,0xab20ab20ab10ab00aaf0aaf0aae0aad0aac0aac0aab0aaa0aa90aa90aa80aa7,0xabe0abe0abd0abc0abb0aba0ab90ab80ab80ab70ab60ab50ab40ab40ab40ab3,0x2150215021402140213021202120ac50ac40ac30ac20ac20ac10ac00ac00abf,0x221022002200aca0ac90ac90ac80ac70ac7021b0ac602190218021702170216,0x22e022e022d022c022b022b022a022802280227022702260acd0acc0acb0222,0xad1023902390ad0023702370acf02350ace023302320232023102300230022f,0x2480ad50ad50ad40ad302440244024202420240023f023f023d0ad20ad2023b,0x25802560adf0ade0add0adc025202520adb0ada024f0ad90ad80ad70ad6024a,0xae70ae60ae60ae50ae402630ae302610ae2025f0ae1025d0ae0025a025a0258,0xaef02710aee0aee02700aed0aed0aec026c0aeb0aea0ae902680ae80ae80ae7,0x27f0af60af60af50af4027a0af30af302790af20af2027702750af10af00273,0x2850285028502840283028302830af90282028202810af802800af70af7027f,0x28c028c028b028b028b028a028a028902890289028802880288028702860285,0x28e028e028e028e028e028e028e028d028d028e028d028d028d028c028c028c,0x29102910290028f028f028f028f028f028f028f028f028f028f028f028e028e,0x297029502950295029502940293029302930292029202910291029102910291,0x2a002a00aff0afe0afe0afd0afd0afd029c0afc0afc02990afb0afa02970297,0xb0602ab02ab0b050b0402a80b030b0202a502a50b010b010b0002a202a202a0,0xb130b120b110b100b0f0b0e0b0d0b0c02b30b0b02b10b0a02af0b090b080b07,0x2c70b1b0b1b0b1a0b1902c20b1802c00b1702be0b1602bc0b150b140b140b13,0x2d402d40b250b240b230b220b2202ce0b2102cd02cd0b200b1f0b1e0b1d0b1c,0x2e10b2d0b2d02df0b2c0b2c02dd0b2b0b2b0b2a0b2902d90b280b2702d70b26,0x2ef02ee02ed02ec02eb02eb02e902e80b3002e702e602e60b2f02e402e30b2e,0x2f902f802f802f702f60b310b3102f402f402f302f202f202f102f002f002f0,0xb3d0b3c0b3c0b3b0b3a0b390b380b370b370b360b350b350b340b330b3202fa,0xb490b480b470b460b450b450b440b440b430b420b410b400b3f0b3f0b3e0b3e,0xb560b550b550b550b540b530b520b510b500b4f0b4f0b4e0b4d0b4c0b4b0b4a,0xb620b610b600b600b5f0b5f0b5e0b5d0b5c0b5c0b5b0b5a0b590b580b570b57,0xb6a0b690b690b690b680b680b680b670b670b660b660b660b650b640b640b63,0xb720b720b720b710b710b700b6f0b6e0b6e0b6d0b6c0b6c0b6b0b6b0b6b0b6a,0xb7b0b7b0b7a0b790b790b780b770b770b760b760b760b750b750b750b740b73,0x3500b800b800b80034e034e034e034e0b7f0b7f0b7e0b7d0b7d0b7d0b7c0b7c,0xb860b860b860b850b850b850b840b830b830b830b830b820b820b820b810350,0xb8c0b8b0b8a0b8a0b8a0b8a0b8a0b890b890b890b880b880b880b880b870b86,0xb950b930b940b930b920b910b900b8f0b8d0b8e0b8e0b8d0b8c0b8c0b8c0b8c,0x3640b9b0b9a0b990b990b980b980b980b970b970b970b960b960b960b950b95,0x36e0ba10ba1036d036d0ba00b9f036a036a0b9e0b9e036703670b9d0b9c0b9c,0x37a037903780377037703760376037503750374037403730372037103700ba2,0x387038603860385038403830382038103810380037f037e037d037c037b037b,0x396039503940393039203910390038f038e038d038c038b038a038a03890388,0x3a503a403a303a203a103a0039f039e039d039d039c039b039a039903980397,0x3b103b003af03ae03ad03ac03ac03ab03aa03aa03aa03a903a803a703a603a6,0x3bf03bd03bd03bc0ba303ba03ba03b903b803b703b603b403b403b303b203b2,0xba803cc0ba703c903c90ba60ba50ba503c603c403c403c303c103c103c00ba4,0xbb00baf0baf0bae03d503d50bad0bac0bab03d103d10baa0baa03cf03ce0ba9,0xbba0bb90bb80bb80bb70bb60bb60bb60bb50bb40bb40bb30bb30bb20bb10bb0,0xbc20bc20bc10bc10bc10bc00bbf0bbe0bbe0bbd0bbd0bbd0bbc0bbb0bbb0bbb,0xbcc0bcb0bca0bc90bc90bc80bc80bc80bc70bc70bc60bc50bc50bc40bc40bc3,0xbd10bd00bcf0bcf0bcf0bcf0bce0bce0bce0bce0bcd0bcd0bcd0bcd0bcc0bcc,0xbd90bd90bd90bd80bd70bd60bd60bd60bd50bd50bd40bd30bd20bd20bd20bd1,0xbde040c0bdd0bdd0bdc0bdc0bdc0bdb0bdb0bdb04090409040804080bda0bd9,0xbe40be40be40be30be30be30be20be10be10be00be00bdf0bdf0bdf0bdf0bde,0xbed0bed0bec0beb0bea0bea0bea0bea0be90be90be80be70be60be60be50be5,0xbf60bf60bf50bf40bf40bf40bf40bf30bf30bf20bf20bf10bf00bf00bef0bee,0xbfe0bfe0bfe0bfd0bfc0bfc0bfb0bfa0bfa0bf90bf90bf80bf80bf80bf70bf7,0xc090c090c090c080c070c070c060c050c040c030c020c020c010c010c000bff,0xc140c130c130c120c110c110c100c100c0f0c0e0c0d0c0c0c0c0c0b0c0b0c0a,0xc1d04500c1c0c1b044c044c0c1a0c190c1904490c180c170c160c160c150444,0xc22045d045c0c21045a0c200c2004580456045604550c1f0c1f045304530c1e,0x46a0469046904680467046704660465046404630463046204610460045f045e,0x4780c23047604760475047404730472047104700470046e046e046d046c046b,0x48604850485048404840483048204820480047f047e0c24047c047b047a047a,0x4950c2704940493049304910491048f0c26048d0c25048b048b048904890487,0x4a20c2a04a104a004a0049e049e049c049c049b049a0c2904980c2804960496,0x4ac04ab04aa04aa04a904a804a804a704a70c2c04a504a404a404a304a30c2b,0x4b304b304b304b204b204b104b104b104b104b004af04ae04ae04ad04ad04ad,0xc2f0c2e0c2e0c2e0c2e04b904b904b904b904b60c2d04b604b604b504b504b5,0xc320c320c320c320c320c320c320c310c310c310c300c300c300c2f0c2f0c2f,0x4c304c304c304c304c304c304c204c204c204c20c330c3304c004c00c320c32,0xc360c360c3604c704c704c70c350c340c340c340c3404c404c404c404c404c4,0xc400c3f0c3e0c3d0c3c0c3b0c3b0c3a0c390c390c380c3804c904c90c370c37,0xc490c480c470c470c460c460c460c450c440c430c430c420c410c410c410c40,0xc520c520c520c510c500c4f0c4f0c4e0c4e0c4d0c4d0c4c0c4b0c4b0c4a0c49,0xc5e0c5d0c5d04ed0c5c0c5b0c5a0c590c580c570c560c550c540c540c530c53,0xc6a0c690c680c670c660c650c650c640c630c630c630c620c610c600c5f0c5f,0xc750c740c740c730c7205030c710c710c700c6f0c6f0c6e0c6d0c6c0c6b0c6b,0x51105100510050f050e0c7b0c7b0c7a0c790c79050a0c780c780c770c770c76,0x51b051a051a05190518051805170c800c7f0c7f0c7e0c7d0c7d0c7c0511]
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

def localPhase3 : Phase := ⟨36,37,800,32⟩
def refs3 : Array ℕ := #[0xc830c820c8105250524052305230522052105200520051f051e051e051d051c,0xc8a0c890c890c880c880c870c86052d052c0c850c850c840529052805280c83,0xc94053d0c930c930c920c910c910c900c8f0c8f0c8e05360c8d0c8c099d0c8b,0x9b10c9f0c9e0c9d0c9c0c9b0c9a0c9a0c990c980c980c970c970c9605400c95,0xca209bb09ba0ca10ca009b809b809b709b709b609b609b509b409b409b409b2,0xca90ca80ca80ca80ca70ca705510ca60ca60ca50ca5054e0ca40ca309bc0ca3,0x9cb09c909c909c9055b0caf0caf0cae0cad0cac0cac0cac0cab0cab0caa0ca9,0x5a005909d009d009d000570057005709cf09ce09ce0054005409cd09cb09cb,0x55d005e005e005e005d005d005d005d005d09d109d109d109d1005a005a005a,0xcb0055f055e055e055e055e005f055e055e005f005f055e055e005e005e055d,0x6400640064056005600560056005600cb1055f055f055f0cb0055f055f055f,0x6d006d006d006c006c006c006c0069006900690069006700670cb200670064,0x76007600760075007500740074007200720072007100700070006f006e006e,0x8200810081007f007f007d007d09d6007c09d509d5007a007a007900780078,0x8d008d09da008b0089008909d900870087008500850084008409d8008309d7,0x9e000970097009600960094009409df009209de009109dd009009dc008f09db,0xa70cb3056400a500a30563056300a009e2056109e1009d009d009b009b0099,0x573057205710570056f056e056e056c0cb4056a056a056905680567056609e3,0x57a00c200c100c1057900be00be0578057700bb00bb00bb0576057505750574,0x9e900cc00cc09e809e800ca00c909e700c800c700c709e600c500c409e5057a,0x9f30cb509f109f109f009ef09ef00d309ee09ed09ec09ec00d000cf09eb09ea,0xcbe0cbd0cbd0cbc0cbc0cbb0cbb0cba0cb90cb90cb809f709f60cb70cb609f3,0xa070a070cc70cc70cc60cc50cc40cc40cc30cc30cc20cc20cc10cc00cbf0cbf,0xa130cc90a110a110a110a100a100a0f0a0f0a0e0a0e0a0e0cc80a0b0a0a0a0a,0xcd10cd10cd10cd00ccf0ccf0cce0ccd0ccd0ccc0ccb0ccb0ccb0cca0cca0a14,0xa220cd80cd70cd70cd60cd60cd60cd50cd40cd40cd30cd30cd30cd20cd20cd2,0x5a705a605a605a605a50cdc0cdc0cdb0cdb0cda0cda0cda05a20cd90cd90a22,0xa2a0cdd0a2a01170117011701150115011505a905a905a805a805a805a805a7,0xce30ce30ce20ce20ce10ce10ce00ce00ce005af05af05af0cdf0cde0cde0a2c,0xce90ce90ce80ce80ce80ce70ce60ce60ce60ce60ce50ce50ce50ce50ce40ce3,0xcf00cf00cef0cee0cee0cee0ced0ced0cec0cec0cec0ceb0ceb0ceb0cea0ce9,0xcf90cf90cf90cf80cf60cf70cf60cf50cf50cf40cf40cf30cf30cf20cf10cf1,0xd030d020d020d010d010d000cff0cfe0cfd0cfd0cfd0cfc0cfb0cfb0cfb0cfa,0x5dc0d090d0805d905d90d070d0705d70d060d0605d405d40d050d040d0405d0,0x5e70d0f05e505e50d0e05e305e305e205e10d0d0d0c05df0d0b05de05de0d0a,0x5f505f505f405f305f205f105ef05ef05ee05ed05ed05ec05eb05ea05e90d10,0x60206020601060005ff05fe05fe05fe05fd05fc05fb05fa05f905f805f705f6,0x6110610060f060e060d060c060b060b060a0609060806070606060506040603,0x61f061e061d061d061c061b061a061906180617061606160615061406130612,0x62c062c062b062a062906280627062606260625062406230622062106210620,0xd13063706370d120d12063506340632063206310d1106300630062e062e062d,0xd190d190d180d170d170640063f0d160d160d150d150d140d14063a063a063a,0xd210d210d200d1f0d1f0d1e0d1d0d1d0d1c0d1c0d1c0d1b0d1b0d1a0d1a0d1a,0xd270d270d260d260d250d250d240d240d230d230d230d230d220d220d220d21,0x65a0d2b0d2b0d2b0d2b0d2b0d2a0d2a0d2a0d290d290d280d280d280d280d27,0xd2e065e065e065d065d065d065d0d2d0d2d065c0d2c0d2c0d2c0d2c065a065a,0xd320d320d310d310d310664066406630d300d300d2f0d2f0d2f0d2e0d2e0d2e,0xd3a0d390d380d380d380d370d370d360d360d36066b0d350d350d340d330668,0xd460d450d440d430d420d420d410d400d3f0d3f0d3e0d3d0d3d0d3c0d3b0d3b,0xd530d530d520d510d500d4f0d4e0d4d0d4c0d4b0d4b0d4a0d490d480d480d47,0xd600d600d5f0d5e0d5d0d5d0d5c0d5b0d5a0d590d580d570d560d560d550d54,0xd6b0d6b0d6a0d690d680d670d670d660d660d650d640d630d620d620d620d61,0x6a906a906a806a806a706a606a60d720d710d710d700d700d6f0d6e0d6d0d6c,0x6b506b406b40d760d750d750d740d730d7306af06af06ad06ac06ab06ab06aa,0x6c106c106c106c006bf06bf06be06bc06bc06bb06ba06b90d780d770d7706b6,0xd7c06ce06cd0d7b06cb06cb0d7a06c90d7906c706c606c606c506c406c306c2,0x6dd0d810d810d800d7f06d90d7e06d706d706d506d406d406d20d7d0d7d06d0,0x6ec06ea06ea0d8a0d890d8806e606e60d870d860d850d840d830d820d8206df,0xd940d930d930d920d910d900d8f06f50d8e06f30d8d06f10d8c06ee0d8b06ec,0xd9c07050d9b0d9b07040d9a0d9a0d9907000d980d970d9606fc0d950d950d94,0x7130da30da207100da1070e0da00da0070d0d9f0d9f070b07090d9e0d9d0707,0x7190719071907180717071707170da60715071607150da507140da40da40713,0x2910291029002900290071e071e071d071d071d071c071c071c071b071a0719,0x72007200720072007200720071f071f071f071f071f071f071f029102910291,0x723072307220721072107210721072107210721072107200720072107200720,0x729072707270727072707260725072507250724072407230723072307230723,0x73207320dac0dab0dab0daa0daa0daa072e0da90da9072b0da80da707290729,0xdb3073d073d0db20db1073a0db00daf073707370dae0dae0dad073407340732,0xdbf0dbe0dbd0dbc0dbb0dba0db90db807440db707420db6074007400db50db4,0x7580dc90dc90dc80dc707530dc60dc50dc40dc30dc2074d0dc10dc00dc00dbf,0x76507650dd30dd20dd10dd00dd0075f0dcf075e075e0dce0dcd0dcc0dcb0dca,0x7720ddb0ddb07700dda0dda076e0dd90dd90dd80dd7076a0dd60dd507680dd4,0x77f077e077e077d077c077c077a07790dde0778077707770ddd077507740ddc,0x78a07890788078707860ddf0ddf078407840783078207820781078007800780,0xdea0de90de90de80de70de60de50de40de40de30de20de20de10de00de0078b,0xdf50df40df40df30df20df20df10df10df00def0def0dee0ded0dec0deb0deb,0xe000dff0dff0dff0dfe0dfd0dfd0dfc0dfb0dfa0dfa0df90df80df70df60df6,0xb620b610b600b600b5f0b5f0b5e0b5d0b5c0b5c0b5b0e020b580b580e010e01,0xe050e040b690e040e030b680b680b670b670b660b660b660b650b640b640b63,0xe0e0e0d0e0d0e0c0e0c0e0b0e0a0e090e090e080e070e070e060e060e060e05,0xe160e160e160e150e150e140e130e130e120e120e120e110e110e110e100e0f,0x7d207d10e1c0e1c0e1b0e1b0e1b0e1b0e1a0e1a0e190e180e180e180e170e17,0xe210e210e210e200e200e200e1f0e1e0e1e0e1e0e1e0e1d0e1d0e1d07d207d2,0xe260e250e240e240e240e240e240e230e230e230e230e230e230e230e220e21,0xe2f0e2d0e2e0e2d0e2a0e2c0e2b0e2a0e290e280e280e270e260e260e260e26,0x7e60e350e340e330e330e320e320e320e310e310e310e300e300e300e2f0e2f,0x7ef0e3b0e3b07ee07ee0e3a0e3a07ec07ec0e390e3807e807e80e370e360e36,0x7fb07fa07f907f807f807f707f707f607f607f507f507f407f307f207f10e3c,0x808080708070806080508040803080208020801080007ff07fe07fd07fc07fc,0x8170816081508140813081208110810080f080e080d080c080b080b080a0809,0x826082508240823082208210820081f081e081e081d081c081b081a08190818,0x83208310830082f082e082d082d082c082b082b082b082a0829082808270827,0x841083f083f083e0e3d083c083b083a08390838083708350835083408330833,0xe42084e0e41084b084b0e400e3f0e3f08480846084608450843084308420e3e,0xe490e480e480e47085608560e460e460e45085308530e440e44085108500e43,0xe530e520e510e510e500e4f0e4f0e4f0e4e0e4d0e4c0e4b0e4b0e4a0e4a0e49,0xe5b0e5b0e5a0e5a0e5a0e590e580e570e570e560e560e560e550e540e540e54,0xe630e620e620e610e610e600e600e600e5f0e5f0e5e0e5e0e5e0e5d0e5d0e5c,0xe680e670e660e660e660e660e650e650e650e650e640e640e640e640e630e63,0xe6f0e6f0e6f08860e6e0e6d0e6c0e6c0e6b0e6b0e6b0e6a0e690e690e690e68,0xe730e720e720e72088b088b088b088a088a088a0e710e710e700e700e700e6f,0xe790e790e780e770e770e770e770e760e76089108910e750e750e750e740e73,0xe820e820e810e800e7f0e7f0e7e0e7e0e7d0e7d0e7d0e7c0e7b0e7b0e7a0e7a,0xe8a0e8a0e8a0e890e890e890e880e870e870e860e860e850e840e840e840e83,0xe930e930e930e920e910e910e910e900e900e8f0e8e0e8d0e8d0e8c0e8b0e8b,0xe9d0e9d0e9c0e9b0e9a0e9a0e990e990e980e980e970e970e960e960e950e94,0xea90ea80ea70ea60ea50ea40ea30ea30ea20ea10ea10ea00ea00e9f0e9f0e9e,0xeb208cc0eb10eb008c908c90eaf0eae0eae08c60ead0eac0eab0eab0eaa08c1,0xeb908d908d90eb808d70eb70eb608d40eb508d208d10eb40eb408cf08cf0eb3,0x8e708e608e608e508e408e408e308e208e108e008df08de08dd08dc08db08da,0x8f50ebb08f308f308f208f108f008ef08ee08ed0eba08eb08eb08ea08e908e8,0x9030902090209010901090008ff08ff08fd08fc08fb0ebc08f908f808f708f7,0x9120ebf091109100910090e090e090c0ebe090a0ebd09080908090609060904,0x91f0ec2091e091d091d091b091b09190919091809170ec109150ec009130913,0x929092809270927092609250925092409240ec4092209210921092009200ec3,0x93009300930092f092f092e092e092e092e092d092c092b092b092a092a092a,0xec70ec60ec60ec60ec609360936093609360ec5093309330933093209320932,0xeca0eca0eca0eca0eca0eca0ec90ec80ec80ec80ec80ec80ec80ec70ec70ec7,0x94109410ecb094109410ecb093f093f093f093f093f093f093d093d0eca0eca,0xece0ecd0ecd09450945094509450ecc0ecc0ecc0ecc09420942094209420942,0xed60ed50ed50ed40ed30ed30ed3094b0ed20ed20ed10ed1094809480ed00ecf,0xedf0edf0ede0ede0edd0edd0edd0edc0edb0eda0ed90ed80ed70ed70ed70ed6,0xee80ee80ee70ee60ee50ee40ee40ee30ee30ee20ee20ee10ee00ee00ee00edf,0xef30ef20ef2096a0ef10ef00eef0eee0eed0eec0eec0eeb0eea0eea0ee90ee9,0xeff0efe0efe0efd0efc0efb0efb0efa0ef90ef90ef80ef70ef60ef50ef40ef4,0xf0a0f090f090f080f0709800f060f060f050f040f040f030f020f010f000f00,0xb098c098c098b098a0f110f110f100f0f0f0f09870f0e0f0e0f0d0f0c0f0b,0x51c000009900990098f098e098e098d0f160f150f150f140f130f130f12000b]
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

def localPhase4 : Phase := ⟨0,36,832,32⟩
def refs4 : Array ℕ := #[0xf220f210f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1b0f1a0f190f190f180f17,0x5310f2b0f2b0f2a0f2a0f290f280f280f270f260f260f250f240f230f230f22,0xf2e053c053b0f2d0f2c05390539053805370537053605350534053305330532,0xf370f370f360f360f350f340f340f340f330f320f320f310f310f30053f0f2f,0x5490f410f400548054705470f3f0f3e0f3d0f3c0f3c0f3b0f3a0f390f390f38,0x554055305520552055105500550054f054f054e054d054d054c054b054a054a,0xf42055b004d004d004d055a055a055a05590559055805580557055605550555,0xf490f490f480f480f470f4700560f460f45005400530f440f44005100510f43,0x55c055c055c0f4d0f4d0f4d0f4d0f4d0f4c0f4b0f4b0f4b0f4b0f4a0f4a0f4a,0x55f055f055e055e055e055d055d055d055d055d055d055d055d055c055c055c,0x6400640065056005600560056005600560055f055f055f055f055f055f055f,0x6d006d006d006c006c006c006c006a00690069006900670067006700670065,0x76007600760075007500740073007200720072007100700070006f006e006e,0x8200810080007f007e007d007d007c007c007b007b007a0079007900780077,0x8d0f520f51008a00890f500f4f008700860f4e008500840084008300830082,0xf5c0f5b0f5b0f5a0f590f580f580f570f560f550f550f540f540f530f53008e,0xcb3056505640f650f64056305620f63056105610f620f610f600f5f0f5e0f5d,0x573057205710570056f056e056d056c056b056a056a05690568056705660f66,0x57a0f6700c100c1057900be00be0578057700bb00bb00bb0576057505750574,0xf6f0f6e0f6e0f6d0f6d0f6c0f6b0f6b0f6a0f690f6900c600c50f680f68057a,0xf79057b0f780f780f770f760f760f750f750f740f730f730f720f710f710f70,0x5830f7b05820581058105800580057f057e057e057d057d0f7a057c057c0f79,0xf830f830f820f820f810f810f800f800f7f0f7f0f7e0f7e0f7d0f7c0f7c0584,0x58c0f8c0f8b0f8b0f8a0f890f890f880f880f870f870f870f860f850f840f84,0xf950f950f940f940f930f920f920f910f900f8f0f8f0f8f0f8e0f8d0f8d058d,0x59e0f9e0f9d0f9d0f9c0f9c0f9b0f9b0f9a0f990f990f980f980f970f960f96,0xfa40fa40fa30fa30fa30fa20fa20fa20fa10fa10fa00fa00fa00f9f0f9f059f,0xfab0fab0faa0faa0faa0fa90fa80fa70fa70fa70fa60fa60fa60fa50fa50fa5,0xfb20fb10fb10fb10fb00faf0faf0faf0fae0fae0fae0fad0fac0fac0fab0fab,0xfbb0fbb0fba0fba0fb90fb90fb80fb80fb80fb70fb60fb50fb50fb40fb30fb2,0x4dc04dc04dc04db04db04db0fbf0fbf0fbe0fbe0fbe0fbd0fbd0fbd0fbc0fbb,0xfc60fc70fc60fc50fc40fc40fc40fc30fc30fc20fc20fc10fc10fc10fc00fc0,0xfd00fcf0fcf0fce0fce0fcd0fcd0fcc0fcb0fcb0fcb0fca0fc90fc90fc90fc8,0xfdc0fdc0fdb0fda0fda0fd90fd90fd80fd70fd70fd60fd50fd40fd30fd20fd1,0xfe70fe70fe60fe50fe40fe30fe30fe20fe10fe10fe00fdf0fdf0fde0fde0fdd,0xff40ff40ff30ff20ff10ff00fef0fee0fed0fec0fec0feb0fea0fe90fe90fe8,0x1001100110000fff0ffe0ffd0ffc0ffc0ffb0ffa0ffa0ff90ff80ff70ff60ff5,0x1010100f100e100d100c100b100a100a10091008100710061005100410031002,0x101f101e101d101c101b101a1019101810171016101510151014101310121011,0x102c102c102b102a102910281027102610261025102410231022102110211020,0x1039103810371036103610351034103310321031103110301030102f102e102d,0x104210421041104110411040103f103e103e103d103d103c103c103b103b103a,0x104a104a10491049104910481047104610451045104510441044104310431043,0x105110511051105110501050104f104e104c104d104c104c104b104b104b104a,0x1058105710561056105610561055105510551054105310531053105210521051,0x105d105d105d105c105c105c105b105b105b105b1059105a105a105910581058,0x1066106510641064106310631062106210611060106010601060105f105e105e,0x10711070106f106e106d106c106b106b106b106a106a10691068106810671067,0x10790e8810781078107710761076107510751074107310731073107210721071,0x1084108410831082108110801080107f107f107e107d107d107c107b107b107a,0x108f108e108d108d108c108b108a108a10891089108810871086108610851085,0x109a109910981098109710961095109410941093109310921091109110911090,0x10a510a510a410a410a310a210a110a0109f109f109e109e109d109c109c109b,0x10b310b210b110b010af10af10ae10ad10ad10ac10ab10aa10a910a810a710a6,0x10be10be10be10bd10bc10bc10bb10ba10b910b810b810b710b610b510b510b4,0x10ca10c910c910c810c710c610c510c510c410c310c210c210c110c010c010bf,0x10d910d810d810d710d610d510d410d310d210d110d010cf10ce10cd10cc10cb,0x10e710e610e510e410e310e210e110e110e010df10de10dd10dc10db10db10da,0x10f710f610f510f410f310f210f110f010ef10ee10ed10ec10eb10ea10e910e8,0x1102110211011101110010ff10fe10fd10fc10fb10fa10f910f910f810f810f7,0x110f110e110d110c110b110b110a110a11091108110811071106110511041103,0x296029602960297111411141113111211121112111211111111111011101110,0x723072307220722072211181118111711171117111602940294111502950296,0x111a111a111a111a111a111a1119111911191119111911191119072307230723,0x111d111d111c111b111b111b111b111b111b111b111b111a111a111b111a111a,0x112211211121112011201120111f111f111f111e111e111d111d111d111d111d,0x112a112a11291128112811271127112711261125112511251124112411231122,0x113511341134113311320365036511311130112f112e112e112d112c112c112b,0x11411140113f113e113e113d113d113c113b113a113911381137113711361136,0x114f114e114d114c114b114a1149114811471146114511441143114211421141,0x115d115c115c115b115a11591158115711561156115511541153115211511150,0x116b116a116911681167116711661165116511641163116211611160115f115e,0x1177117611761175117411731172117111701170116f116f116e116d116d116c,0x11831182118211811180117f117f117e117e117d117c117b117a117911781178,0x118e118d118d118c118b118a118a118911891188118711871186118511851184,0x7a307a207a107a0079f079f079e079e079d079c079b119007980798118f118f,0x31e031d07ac031c031b07aa07a907a807a807a707a707a607a507a507a407a4,0x11981197119611961195119511941193119211921191032203210321031f031f,0x11a411a311a311a211a111a111a0119f119f119e119e119d119c119b119a1199,0x11ae11ae11ad11ac11ab11ab11aa11a911a911a811a711a711a611a611a511a4,0x11b611b611b511b511b511b411b311b211b211b211b111b011b011af11af11ae,0x11bf11be11bd11bd11bc11bc11bc11bb11ba11ba11b911b911b911b811b711b7,0x11c411c411c311c311c311c311c111c211c211c111c011c011c011c011bf11bf,0x11ca11c911c811c811c811c811c811c711c611c611c611c611c611c611c511c4,0x11cf11ce11ce11ce11cd11cd11cd11cd11cc11cc11cb11cb11ca11ca11ca11ca,0x2a711d511d411d311d311d211d211d211d111d111d111d011d011d011cf11cf,0x11de11de11de11dd11dd11dc11dc11db11db11da11d911d811d711d711d611d6,0x11ea11e911e811e711e711e611e611e511e511e411e411e311e211e111e011df,0x11f711f611f611f511f411f311f211f111f111f011ef11ee11ed11ec11eb11eb,0x120512041203120212011201120011ff11fe11fd11fc11fb11fa11fa11f911f8,0x121512141213121212111210120f120e120d120c120b120a1209120812071206,0x12211220121f121e121d121c121c121b121a121a121a12191218121712161216,0x1230122f122e122d122c122b122a122912281227122612251224122312221222,0x123e123d123c123b123a12391238123812371236123512341233123212311231,0x12491248124812471246124512441244124312421242124112411240123f123f,0x12521251125112511250124f124f124f124e124d124c124b124b124a124a1249,0x125c125c125b125b125b125a1259125812581257125612561255125412531253,0x12641263126212621262126112601260125f125f125e125e125e125d125d125d,0x126b126a126a126a126912691268126812671267126612661265126512641264,0x1274127412731272127112711270127012701270126f126f126e126d126c126c,0x127b127b127a127a127a12791278127712771277127612761276127612751275,0x128512851284128312821282128112801280127f127e127d127d127c127c127b,0x128d128d128d128c128c128c128b128b128a1288128912881287128612861285,0x1294129412930d440d440d44129212911291129012901290128f128f128e128e,0x129d129d129c129b129a12991299129812981297129712961296129501e801e8,0x12a712a712a612a512a412a312a212a212a112a112a012a0129f129f129e129e,0x12b312b212b212b112b012b012af12ae12ad12ac12ac12ab12ab12aa12a912a8,0x12c012bf12bf12be12bd12bc12bb12ba12ba12b912b812b712b612b612b512b4,0x12cc12cb12cb12ca12c912c812c812c712c612c512c412c312c312c212c212c1,0x12d912d812d812d712d612d612d512d412d312d212d112d012cf12ce12cd12cc,0x12e712e612e512e512e412e312e212e112e012df12de12dd12dd12dc12db12da,0x12f512f412f412f312f312f212f112f012ef12ee12ed12ec12eb12ea12e912e8,0x13041303130313021301130012ff12fe12fd12fc12fb12fa12f912f812f712f6,0x131113101310130f130e130d130c130b130b130a130913081307130613051305,0x131b131a13191319131813171317131613161315131413131313131213121311,0x132313221322132113211320131f131f131f131e131e131d131d131c131c131c,0x132a132813291328132813271327132713271326132613261325132413241324,0x132d132c132c132c132c132c132c132b132b132b132b132b132b132a132a132a,0x133013301330132f132f132f132f132f132f132f132f132e132e132e132c132d,0x1335133513341334133413341333133213321332133113311331133113301330,0x133d133d133c133b133a13391339133813371337133713361336133613351335,0x13451345134413441343134313431342134113411340133f133e133e133e133d,0x134e134d134d134c134b134b134a134913481347134605be05bd0cee0cee1345,0x13571356135513551354135313531352135213511351135113501350134f134f,0x136313621362136113611360135f135e135d135c135c135b135a135a13591358,0x16136d136d136c136b136a1369136913681367136713661365136513641364,0x5271375137513741373052b052b1372137113711370052f052f136f0986136e,0xf17051c13791379137813771377137605220523052305240525052505260527]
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

def localPhase5 : Phase := ⟨0,36,864,32⟩
def refs5 : Array ℕ := #[0x137d0f210f20137c137b0f1e0f1e0f1d0f1c0f1b0f1b0f1a0f190f19137a0f17,0x138713861386138513851384138313831382138113811380137f137e0f23137d,0xf2e13900f2d0f2d0f2c138f138f138e138d138d138c138b138a138913891388,0xf370f370f360f360f350f340f340f340f330f320f320f310f310f3013910f2f,0x13920f410f400548054705470f3f0f3e0f3d0f3c0f3c0f3b0f3a0f390f390f38,0x139b139a1399139913981397055013961396054e054d13951394054b054a1393,0xf4213a313a213a213a213a113a113a113a013a0139f139f139e139d139c139c,0xf490f490f480f480f470f470f470f460f450f450f440f440f440f430f430f43,0x55c055c055c0f4d0f4d0f4d0f4d0f4d0f4c0f4b0f4b0f4b0f4b0f4a0f4a0f4a,0x55f055f055e055e055e055d055d055d055d055d055d055d055d055c055c055c,0x6400640065056005600560056005600560055f055f055f055f055f055f055f,0x6d006d006d006c006c006c006c006a00690069006900670067006700670065,0x7613a713a70075007513a613a50072007213a4007100700070006f006e006e,0x13b213b113b013af13ae13ad13ad13ac13ac13ab13ab13aa13a913a913a80077,0x13b80f520f5113b70f500f500f4f13b613b50f4e0f4e13b413b413b313b313b2,0xf5c0f5b0f5b0f5a0f590f580f580f570f560f550f550f540f540f530f5313b9,0xcb313ba05640f650f64056305620f63056105610f620f610f600f5f0f5e0f5d,0x13c613c513c413c313c213c113c013bf13be13bd13bd0569056813bc13bb0f66,0x13cd0f6713cc13cc13cb13ca13ca13c913c80f170f170f17137a0f190f1913c7,0xf6f13d00f6e0f6d0f6d0f6c0f6b0f6b0f6a0f690f6913cf13ce0f680f6813cd,0x13da13d913d813d813d713d613d613d513d513d413d313d313d213d113d10f70,0x13e313e20f7b13e113e113e013e013df13de13de13dd13dd13dc13db13db13da,0x13eb13eb13ea13ea13e913e913e813e813e713e713e613e613e513e413e40f7c,0xf8c13f413f313f313f213f113f113f013f013ef13ef13ef13ee13ed13ec13ec,0x13fd13fd13fc13fc13fb13fa13fa13f913f813f713f713f713f613f513f50f8d,0x140614061405140514041404140314031402140114011400140013ff13fe13fe,0x140c140c140b140b140b140a140a140a14091409140814081408140714071407,0x14141414141314131413141214121411141114111410140f140f140e140d140d,0x141c141b141b141b141a14191418141814171417141714161415141514141414,0x142414231422142214211421142014201420141f141e141e141e141d141d141c,0x142a142a142a1429142914291428142814271427142714261426142614251424,0x1432143214321431143014301430142f142f142e142e142d142d142c142b142b,0x143c143b143b143a143a14391439143814371437143614351434143414341433,0x144814481447144614461445144414431442144214411440143f143e143e143d,0x145414541453145214511450144f144e144d144d144c144b144b144a144a1449,0x146114611460145f145e145d145c145b145a1459145914581457145614561455,0x146e146e146d146c146b146a1469146914681467146714661465146414631462,0x147d147c147b147a14791478147714771476147514741473147214711470146f,0x148c148b148a14891488148714861485148414831482148214811480147f147e,0x149914991498149714961495149414931493149214911490148f148e148e148d,0x14a614a514a414a314a314a214a114a0149f149e149e149d149d149c149b149a,0x14af14af14ae14ae14ae14ad14ad14ac14ac14ab14aa14a914a914a814a814a7,0x14b714b714b614b614b614b514b514b414b314b314b214b114b114b014b014b0,0x14be14be14be14be14bd14bd14bc14bc14bb14bb14bb14ba14b814b914b814b7,0x14c514c414c314c314c314c314c214c214c214c114c114c114c114c014bf14be,0x14ca14ca14ca14c914c914c814c714c714c714c714c614c614c614c614c514c5,0x14d314d214d214d214d114d114d014cf14ce14cd14cc14cc14cc14cb14cb14cb,0x14de14dd14dc14dc14db14da14d914d914d914d814d714d614d514d514d414d4,0x14e714e614e514e514e414e314e314e214e214e214e114e114e114e014df14de,0x14f314f314f214f114f014ef14ee14ed14ed14ec14eb14eb14ea14e914e914e8,0x14fe14fd14fc14fc14fb14fa14f914f914f814f814f714f614f514f514f414f4,0x150a1509150815081507150615051504150415031503150215011501150014ff,0x15151515151415141513151215111510150f150f150e150e150d150c150c150b,0x152115201520151f151e151e151d151c151c151b151a15191518151715171516,0x152e152e152e152d152c152b152a152915281527152715261525152415231522,0x153a15391539153815371536153515351534153315321532153115301530152f,0x154a1549154815471546154515441543154215411540153f153e153d153c153b,0x1559155815571556155515541553155215511550154f154e154d154c154c154b,0x1569156815671566156515641563156215611560155f155e155d155c155b155a,0x157315731572157215711570156f156e156d156c156c156b156b156a156a1569,0x29f157f157e157d157c157c157b157b157a1579157915781577157615751574,0x728072807280729158415841583158215821582158215811581158015801580,0x111d111d111c111c111c15881588158715871587158607260726158507270728,0x158a158a158a158a158a158a1589158915891589158915891589111d111d111d,0x158d158d158c158b158b158b158b158b158b158b158b158b158b158b158a158a,0x159415931593159215921592159115901590158f158e158d158d158d158d158d,0x159c159c159b159a159a15991599159915981597159715971596159615951594,0x15a715a615a615a515a415a315a315a215a115a115a015a0159f159e159e159d,0x15b315b215b215b115b115b015af15ae15ad15ac15ab15aa15a915a915a815a8,0x15c115c015bf15be15bd15bc15bb15ba15b915b815b715b615b515b415b415b3,0x15cf15ce15ce15cd15cc15cb15ca15c915c815c815c715c615c515c415c315c2,0x15db15da15da15d915d815d815d715d615d615d515d515d415d315d215d115d0,0x15e715e615e615e515e415e315e215e115e015e015df15df15de15dd15dd15dc,0x11831182118211811180117f117f117e117e117d117c117c15e8117911791179,0x7960795118d07940793118a118a118911891188118711871186118511851184,0x312031115ef15ee15ed15ed15ec15ec15eb15ea15e9079a0799079907970797,0x15f915f815f715f715f615f515f415f315f315f215f215f115f015f003140313,0x160316031602160216011601160015ff15fe15fe15fd15fc15fb15fb15fa15fa,0x160e160d160d160c160b160b160a160916091608160816071606160516041604,0x16181618161716161615161516141613161316121611161116101610160f160e,0x16211621162016201620161f161e161d161d161c161b161a161a161916191618,0x162a162916281628162716271627162616251625162416241624162316221622,0x162e162e162d162d162d162d162c162c162c162c162b162b162b162b162a162a,0x16351634163216331633163216321631163016301630163016301630162f162e,0x163a163916391639163816381638163816371637163616361635163516351635,0x1578163f1579163e163e163d163d163d163c163c163c163b163b163b163a163a,0x1646164616461645164516441644164316431642164115751640164015771577,0x165216511650164f164f164e164e164d164d164c164c164b164a164916481647,0x165e165d165d165c165b165a1659165816581657165716561655165416531653,0x166c166b166a166916681668166716661665166416631662166116611660165f,0x167b167a16791678167716761675167416731673167216711670166f166e166d,0x1686168516841683168216811681152d16801680152e167f167e167d167c167c,0x169516941693169216911690168f168e168d168c168b168a1689168816871687,0x16a216a116a116a0169f169e169d169d169c169b169a16991698169716961696,0x16ae16ad16ac16ab16aa16a916a816a816a716a616a616a516a516a416a316a3,0x16b816b716b716b716b616b516b416b416b316b216b116b016b016af16af16ae,0x16c216c216c116c116c116c016bf16be16be16bd16bc16bc16bb16ba16b916b9,0x16ca16c916c816c816c816c716c716c716c616c616c516c516c516c416c316c3,0x16d116d016d016d016cf16cf16ce16ce16cd16cd16cc16cc16cb16cb16ca16ca,0x16d916d916d916d816d716d716d516d616d616d516d416d416d316d216d216d2,0x16e016e016df16df16df16de16de16dd16dd16dd16db16dc16dc16db16da16da,0x16e916e916e816e716e616e616e616e516e516e516e416e316e316e216e116e0,0x16f116f116f016ef16ef16ee16ed16ed16ec16eb16eb16eb16ea16ea16ea16e9,0x16f816f816f716f616f616f616f516f416f416f316f316f316f216f216f216f2,0x170217021701170016ff16ff16fe16fd16fd16fc16fc16fb16fb16fa16f916f9,0x170c170c170b170a170917081707170717061706170517051704170417031703,0x1718171717171716171517151714171417131712171117101710170f170e170d,0x172617251725172417231722172117201720171f171e171d171c171b171a1719,0x1732173117311730172f172e172e172d172c172b172a17291729172817281727,0x1466173a173a1468146914691739146b17381737173617351734147017331732,0x1744174317421742145c17411740145f173f173e173d173c173c14641465173b,0x174c174b174b144e144e144f174a174917481747145414551456174614571745,0x175a17591759175817571756175517541753175217511750174f174e144a174d,0x1767176617661765176417631762176117611760175f175e175d175c175b175b,0x17711770176f176e176d176c176c176b176b176a176a17691769176817681767,0x1778177717771776177617751775177517751774177417731773177217721772,0x177f177e177e177e177e177d177d177d177d177c177c177c177b1779177a1779,0x1782178217821782178217821782178117811781178017801780177f177f177f,0x1787178717861785178517841784178417841784178417831783178317821782,0x178c178c178b178b178b178b178a178917891789178817881788178817871787,0x17941794179317921791179117911790178f178f178e178d178d178d178c178c,0x179d179c179b179b179a179a179a179917981798179717961795179517951794,0x17a817a717a717a617a517a517a417a317a217a117a117a0179f179e0a3d179d,0x17b117b017af17af17ae17ad17ad17ac17ac17ab17ab17ab17aa17aa17a917a9,0x17bd17bc17bc17bb17bb17ba17b917b817b717b617b617b517b417b417b317b2,0x53217c617c617c517c4001a17c317c317c217c117c117c017bf17bf17be17be,0xf2217ce17ce17cd17cc0f260f2617cb17ca17ca17c90f2a0f2a17c8136f17c7,0xf170f1717d217d217d117d017d017cf0f1d0f1e0f1e0f1f0f200f200f210f22]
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

def localPhase6 : Phase := ⟨36,37,832,32⟩
def refs6 : Array ℕ := #[0x17d517d417d30f200f1f0f1e0f1e0f1d0f1c0f1b0f1b0f1a0f190f190f180f17,0xc8a17db17db17da17da17d917d80f280f2717d717d717d60f240f230f2317d5,0x17de053d0c9317dd17dc0c910c910c900c8f0c8f0c8e05360c8d0c8c0c8c0c8b,0x17ea17e917e817e717e617e517e417e417e317e217e217e117e117e0054017df,0xca20ca20ca10ca10ca017f017f017ef17ef17ee17ee17ed17ec17ec17ec17eb,0xca90ca80ca80ca80ca70ca705510ca60ca60ca50ca5054e0ca40ca30ca30ca3,0x17f109c909c909c9055b0caf0caf0cae0cad0cac0cac0cac0cab0cab0caa0ca9,0xf4b0f4a17f317f317f30f4800570f4817f209ce09ce0f450f4509cd09cb17f1,0x55d055d055d055d055c055c055c055c055c17f417f417f417f40f4b0f4b0f4b,0xcb0055f055e055e055e055e055e055e055e055e055e055e055e055d055d055d,0x6400640064056005600560056005600cb1055f055f055f0cb0055f055f055f,0x6d006d006d006c006c006c006c0069006900690069006700670cb200670064,0x76007600760075007500740074007200720072007100700070006f006e006e,0x8200810081007f007f007d007d09d6007c09d509d5007a007a007900780078,0x8d13b817f6008b00890f5017f5008700870f4e00850084008409d8008309d7,0x17fb0f5b0f5b0f5a0f5a0f580f5817fa0f5617f90f5517f80f5417f70f5309db,0xcb30cb3056405640f64056305630f6317fd056117fc0f610f610f5f0f5f0f5d,0x573057205710570056f056e056e056c0cb4056a056a056905680567056617fe,0x57a0f6700c100c1057900be00be0578057700bb00bb00bb0576057505750574,0x18020f6e0f6e180118010f6c0f6b18000f6a0f690f6909e600c50f6817ff057a,0x180b0cb5180a180a1809180818080f7518071806180518050f720f7118041803,0xcbe180d0cbd0cbc0cbc0cbb0cbb0cba0cb90cb90cb80cb8180c0cb70cb6180b,0x1817181718161816181518141813181318121812181118111810180f180e0cbf,0x1820181f181e181e181e181d181d181c181c181b181b181b181a181918181818,0x1828182818281827182618261825182418241823182218221822182118210cca,0xcd8182f182e182e182d182d182d182c182b182b182a182a182a182918291829,0xfa70fa60fa60fa60fa518331833183218321831183118310fa2183018300cd8,0x1835183518350fac0fac0fac05aa05aa05aa183418340fa80fa80fa80fa80fa7,0x183b183b183a183a183918391838183818380fb00fb00fb01837183618361836,0x184218421841184118411840183f183f183f183f183d183e183e183d183c183b,0x18471847184604da04da04da184518450ede0ede0ede18441844184418431842,0x184f1850184f184e184c184d184c184b184b184a184a18491849184918481848,0x1859185818581857185718561856185518541854185418531852185218521851,0xfdc186118600fda0fda185f185f0fd8185e185e185d0fd5185c185b185a0fd0,0xfe718670fe50fe518660fe30fe30fe20fe1186518640fdf18630fde0fde1862,0xff40ff40ff30ff20ff10ff00fee0fee0fed0fec0fec0feb0fea0fe90fe91868,0x1001100110000fff0ffe0ffd0ffc0ffc0ffb0ffa0ffa0ff90ff80ff70ff60ff5,0x1010100f100e100d100c100b100a100a10091008100710061005100410031002,0x101f101e101d101c101b101a1019101810171016101510151014101310121011,0x102c102c102b102a102910281027102610261025102410231022102110211020,0x186b10371037186a186a10351034103210321031186910301030102e102e102d,0x18701870186f186f186f1040103f186e186e186d186d186c186c103a103a103a,0x1877187718761876187618751874187418731873187318721872187118711871,0x187e187e187d187d187c187c187c187b1879187a187918791878187818781877,0x18831882188218821882188210571057105718811880187f187f187f187f187e,0x188618851885105e105e105e105e105d105d105d105c18841884105c18831883,0x188b188b188a188a188a18891889106418881888188718871887106118861886,0x1895189418931892189218911890188f188f188f188e188d188d188c188c1069,0x18a0189f189f189e189d189d189c189b189a1899189818971897189618961896,0x18ad18ad18ac18ab18aa18a918a918a818a718a618a518a418a318a218a218a1,0x18b918b918b818b718b618b618b518b418b318b318b218b118b018b018af18ae,0x18c518c518c418c318c218c118c018bf18bf18be18bd18bc18bb18bb18bb18ba,0x10a510a510a410a410a310a210a218cb18ca18ca18c918c918c818c718c718c6,0x10b310b210b118cf18ce18ce18cd18cc18cc10ac10ac10aa10a910a810a710a6,0x10be10be10be10bd10bc10bc10bb10b910b910b810b810b718d118d018d010b4,0x18d510c910c918d410c710c718d310c518d210c310c210c210c110c010c010bf,0x10d918db18db18da18d910d518d810d310d310d110d010d010ce18d718d610cb,0x10e810e610e618e418e318e210e210e218e118e018df18de18dd18dc18dc10db,0x18ee18ed18ec18eb18ea10f318e910f118e810ef18e710ed18e610ea18e510e8,0x18f6110218f518f5110118f418f418f310fd18f218f118f010f918ef18ef18ee,0x111018fd18fc110d18fb110b18fa18fa110a18f918f91108110618f818f71104,0x296029602960297111411141113190011121112111218ff111118fe18fe1110,0x723072307220722072211181118111711171117111602940294111502950296,0x111a111a111a111a111a111a1119111911191119111911191119072307230723,0x111d111d111c111b111b111b111b111b111b111b111b111a111a111b111a111a,0x112311211121112111211120111f111f111f111e111e111d111d111d111d111d,0x112b112b19051904190419031903190311271902190211251901190111231123,0x190c11351135190b190a11321132190911311908190719071906112d112d112b,0x19181917191619151914191319121911113c1910113a190f11381138190e190d,0x115019201920191f191e114b191d1149191c1147191b1145191a191919191918,0x115d115d115d192a192919281927115719261156115619251924192319221921,0x116b19331932116819311931116619301930192f192e1162192d192c1160192b,0x1177117611761175117411741172117119361170116f116f1935116d116d1934,0x1183118211821181118019371937117e117e117d117c117b117a117911781178,0x194119401940193f193e193d193d193c193c193b193a193a1939193819381184,0xdf50df40df40df30df20df20df10df10df00def0def19430dec0dec19421942,0xb560b550dff0b550b540dfd0dfd0dfc0dfb0dfa0dfa0df90df80df70df60df6,0x194b194a1949194919481948194719461945194519440b5a0b590b590b570b57,0x195519541954195419531953195219511951195019501950194f194e194d194c,0x195e195e195d195c195c195b195a195919591958195719571956195619561955,0x196619661966196519651964196319631962196219621961196119611960195f,0x11c111c0196b196b196a196a196a196a19691969196919681968196819671967,0x197019701970196f196f196f196e11c411c4196d196d196c196c196c11c111c1,0x1975197419731973197319731973197219721972197219721972197219711970,0x197e197c197d197c197a197b197b197a19791978197719761975197519751975,0x11d51984198319821982198119811981198019801980197f197f197f197e197e,0x11de198a198a11dd11dd1989198911db11db1988198711d711d7198619851985,0x11ea11e911e811e711e711e611e611e511e511e411e411e311e211e111e0198b,0x11f711f611f611f511f411f311f211f111f111f011ef11ee11ed11ec11eb11eb,0x120512041203120212011201120011ff11fe11fd11fc11fb11fa11fa11f911f8,0x121512141213121212111210120f120e120d120c120b120a1209120812071206,0x12211220121f121e121d121c121c121b121a121a121a12191218121712161216,0x1230122e122e122d198c122b122a122912281227122612241224122312221222,0x1993123d1992123a123a1991199019901237198f12351234198e12321231198d,0x199a1999199919981245124519971997199612421242199519951240123f1994,0x19a319a219a219a219a119a019a019a0199f199e199d199c199c199b199b199a,0x19ab19ab19aa19aa19aa19a919a919a819a819a719a719a719a619a519a419a4,0x19b419b319b319b219b219b119b019b019af19af19ae19ae19ae19ad19ad19ac,0x19b919b819b719b719b719b719b619b619b619b619b519b519b519b519b419b4,0x1277127719c019bf19be19bd19bd19bd19bc19bc19bc127119bb19bb19ba19b9,0x19c4127d127d127d127c127c19c319c219c219c219c119c11278127812781277,0x19ca19ca19ca19c919c919c919c819c719c719c619c619c519c519c519c519c4,0x19d419d419d319d219d119d119d119d119d019d019cf19ce19cd19cc19cb19cb,0x19dc19dc19db19da19da19da19da0d420d4219d919d919d819d719d719d619d5,0x19e519e519e419e319e219e119e119e019e019df19df19de19de19de19dd19dd,0x19ee19ee19ee19ed19ec19ec19eb19eb19ea19ea19e919e919e819e819e719e6,0x19f919f819f819f719f619f619f519f419f319f219f219f119f119f019f019ef,0x1a0212bf1a011a0012bc12bc19ff19fe19fe12b919fd19fc19fb19fb19fa12b3,0x1a0712cb12cb1a0612c91a051a0512c712c512c512c41a041a0412c212c21a03,0x12d912d812d812d712d612d612d512d412d312d212d112d012cf12ce12cd12cc,0x12e71a0912e512e512e412e312e212e112e012df1a0812dd12dd12dc12db12da,0x12f512f412f412f312f312f212f112f112ef12ee12ed1a0a12eb12ea12e912e9,0x13041a0d1303130213021300130012fe1a0c12fc1a0b12fa12fa12f812f812f6,0x13111a0e1310130f130f130d130d130b130b130a130913091307130713051305,0x131b131a13191319131813171317131613161a10131413131313131213121a0f,0x132213221322132113211320131f131f131f131e131e131d131d131c131c131c,0x1a131a111a121a111a1113271327132713271325132513251325132413241324,0x1a161a151a151a151a151a151a151a141a141a141a141a141a141a131a131a13,0x133113311331133113311331133013301330133013301330132f132f1a151a16,0x1a1a1a1a1a1a13351335133513351a191a191a191a181a171a171a171a171a17,0x1a241a231a221a211a201a1f1a1f1a1e1a1d1a1d1a1c1a1c133713371a1b1a1b,0x1a2b1a2b0cec0cec1a2a1a2a1a2a1a291a281a271a271a261a251a251a251a24,0x1a341a341a341a331a321a311a311a301a301a2f1a2e1a2d1a2c1a2c1a2c1a2b,0x1a3f1a3e1a3e13561a3d1a3c1a3b1a3a1a391a381a381a371a361a361a351a35,0x1a4b1a4a1a4a1a491a481a471a471a461a451a451a451a441a431a421a411a40,0x1a561a551a551a541a53136b1a521a521a511a501a501a4f1a4e1a4d1a4c1a4c,0x52713751375137413731a5c1a5c1a5b1a5a1a5a13701a591a591a580f0d1a57,0xf17051c1379137913781377137713761a611a601a601a5f1a5e1a5e1a5d0527]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1024 : ∀ i : Fin 32, refOK localPhase6 refs6 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1056 : ∀ i : Fin 32, refOK localPhase6 refs6 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1088 : ∀ i : Fin 32, refOK localPhase6 refs6 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1120 : ∀ i : Fin 32, refOK localPhase6 refs6 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1152 : ∀ i : Fin 32, refOK localPhase6 refs6 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1184 : ∀ i : Fin 32, refOK localPhase6 refs6 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1216 : ∀ i : Fin 32, refOK localPhase6 refs6 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1248 : ∀ i : Fin 32, refOK localPhase6 refs6 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1280 : ∀ i : Fin 32, refOK localPhase6 refs6 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1312 : ∀ i : Fin 32, refOK localPhase6 refs6 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1344 : ∀ i : Fin 32, refOK localPhase6 refs6 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1376 : ∀ i : Fin 32, refOK localPhase6 refs6 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1408 : ∀ i : Fin 32, refOK localPhase6 refs6 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1440 : ∀ i : Fin 32, refOK localPhase6 refs6 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1472 : ∀ i : Fin 32, refOK localPhase6 refs6 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1504 : ∀ i : Fin 32, refOK localPhase6 refs6 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1536 : ∀ i : Fin 32, refOK localPhase6 refs6 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1568 : ∀ i : Fin 32, refOK localPhase6 refs6 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1600 : ∀ i : Fin 32, refOK localPhase6 refs6 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1632 : ∀ i : Fin 32, refOK localPhase6 refs6 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1664 : ∀ i : Fin 32, refOK localPhase6 refs6 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1696 : ∀ i : Fin 32, refOK localPhase6 refs6 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1728 : ∀ i : Fin 32, refOK localPhase6 refs6 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1760 : ∀ i : Fin 32, refOK localPhase6 refs6 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1792 : ∀ i : Fin 32, refOK localPhase6 refs6 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1824 : ∀ i : Fin 32, refOK localPhase6 refs6 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1856 : ∀ i : Fin 32, refOK localPhase6 refs6 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1888 : ∀ i : Fin 32, refOK localPhase6 refs6 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1920 : ∀ i : Fin 32, refOK localPhase6 refs6 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1952 : ∀ i : Fin 32, refOK localPhase6 refs6 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1984 : ∀ i : Fin 32, refOK localPhase6 refs6 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_2016 : ∀ i : Fin 32, refOK localPhase6 refs6 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 2048) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := refChecked6_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked6_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked6_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked6_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked6_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked6_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked6_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked6_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked6_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked6_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked6_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked6_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked6_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked6_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked6_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked6_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked6_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked6_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked6_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked6_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked6_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked6_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked6_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked6_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked6_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked6_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked6_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked6_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked6_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked6_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked6_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked6_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨36,37,864,32⟩
def refs7 : Array ℕ := #[0x1a6217d417d3137c137b0f1e0f1e0f1d0f1c0f1b0f1b0f1a0f190f19137a0f17,0x1a691a681a681a671a671a661a65138313821a641a641a63137f137e0f231a62,0x17de0f2e17dd17dd17dc1a701a701a6f1a6e1a6e1a6d138c1a6c1a6b1a6b1a6a,0x17ea17e917e817e717e617e517e417e417e317e217e217e117e117e00f3017df,0x1a710ca20ca10ca10ca017f017f017ef17ef17ee17ee17ed17ec17ec17ec17eb,0x1a781a771a771a771a761a7605511a751a750ca50ca51a741a730ca30ca31a72,0x17f11a7f1a7f1a7f13a31a7e1a7e1a7d1a7c1a7b1a7b1a7b1a7a1a7a1a791a78,0xf4b0f4a17f317f317f30f480f480f4817f21a811a810f450f451a8017f117f1,0x55d055d055d055d055c055c055c055c055c17f417f417f417f40f4b0f4b0f4b,0xcb0055f055e055e055e055e055e055e055e055e055e055e055e055d055d055d,0x6400640064056005600560056005600cb1055f055f055f0cb0055f055f055f,0x6d006d006d006c006c006c006c0069006900690069006700670cb200670064,0x7613a713a70075007513a613a60072007213a4007100700070006f006e006e,0x13b213b113b113af13af13ad13ad1a8313ac1a821a8213aa13aa13a913a80078,0x13b813b817f60f510f500f5017f513b613b60f4e0f4e13b413b41a8513b31a84,0x17fb0f5b0f5b0f5a0f5a0f580f5817fa0f5617f90f5517f80f5417f70f531a86,0xcb31a87056405640f64056305630f6317fd056117fc0f610f610f5f0f5f0f5d,0x13c613c513c413c313c213c113c113bf1a8813bd13bd0569056813bc13bb17fe,0x13cd0f6713cc13cc13cb13ca13ca13c913c80f170f170f17137a0f190f1913c7,0x180213d00f6e180118010f6c0f6b18000f6a0f690f691a8913ce0f6817ff13cd,0x1a921a911a901a901a8f1a8e1a8e13d51a8d1a8c1a8b1a8b13d213d11a8a1803,0x1a9c1a9b180d1a9a1a9a1a991a991a981a971a971a961a961a951a941a931a92,0x1aa61aa61aa51aa51aa41aa31aa21aa21aa11aa11aa01aa01a9f1a9e1a9d180e,0x1aaf1aae1aad1aad1aad1aac1aac1aab1aab1aaa1aaa1aaa1aa91aa81aa71aa7,0x1ab71ab71ab71ab61ab51ab51ab41ab31ab31ab21ab11ab11ab11ab01ab01821,0x1abf1abf1abe1abe1abd1abd1abc1abb1aba1aba1ab91ab91ab91ab81ab81ab8,0x1ac4140f140f140f140d1ac31ac31ac21ac21ac11ac11ac1140a1ac01ac01abf,0x1ac51ac51ac5141514151415141414141414141314130fa90fa914120fa91ac4,0x1acc1acc1acb1acb1aca1aca1ac91ac91ac91ac81ac81ac81ac71ac61ac61ac6,0x1ad31ad21ad11ad11ad11ad01acf1acf1acf1acf1ace1ace1ace1ace1acd1acc,0x1ad81ad81ad704d904d904d91ad61ad60c470c470c471ad51ad51ad51ad41ad3,0x1ae11ae11ae11ae01ade1adf1ade1add1add1adc1adc1adb1adb1ada1ad91ad9,0x1aeb1aea1aea1ae91ae91ae81ae81ae71ae61ae61ae51ae41ae31ae31ae31ae2,0x144817511af1144614461af01aef14431aee1aee144014401aed1aec1aec143c,0x14541af4145214521af31450144f144e144d174b1af2144b174d144a144a174f,0x146114611460145f145e145d145b145b145a1459145914581457145614561af5,0x146e146e146d146c146b146a1469146914681467146714661465146414631462,0x147d147c147b147a14791478147714771476147514741473147214711470146f,0x148c148b148a14891488148714861485148414831482148214811480147f147e,0x149914991498149714961495149414931493149214911490148f148e148e148d,0x1af814a414a41af71af714a214a1149f149f149e1af6149d149d149b149b149a,0x1afe1afe1afd1afd1afd14ad14ad1afc1afc1afb1afa1af91af914a714a714a7,0x1b051b051b041b041b041b031b031b031b021b021b011b001b001aff1aff1aff,0x1b0c1b0c1b0b1b0b1b0a1b0a1b0a1b0a1b091b091b091b081b061b071b061b05,0x14c71b121b111b111b111b111b101b101b101b0f1b0f1b0e1b0e1b0e1b0d1b0c,0x14ce14cc14cc1b141b1414cb1b141b131b131b1314c914c914c914c914c714c7,0x1b1a1b1a1b191b191b1914d314d31b181b171b161b151b151b1514ce14ce14ce,0x1b221b211b201b201b201b1f1b1f1b1e1b1e1b1e1b1d1b1c1b1c1b1b1b1b14d6,0x1b2c1b2b04201b2a0bf30bf31b291b281b271b271b261b251b251b241b231b23,0x1b391b391b381b371b361b351b341b331b321b311b311b301b2f1b2e1b2e1b2d,0x1b451b451b441b431b421b421b411b401b3f1b3f1b3e1b3d1b3c1b3c1b3b1b3a,0x1b511b511b501b4f1b4e1b4d1b4d1b4c1b4c1b4b1b4a1b491b481b481b471b46,0x1515151515141514151315121b581b571b561b561b551b551b541b531b531b52,0x1521152015201b5d1b5c1b5c1b5b1b5a1b5a151b1b5915191518151715171516,0x152e152e152e152d152c152b152a152815281527152715261b601b5f1b5e1522,0x1b64153915391b63153715371b6215351b61153315321532153115301530152f,0x154a1b6a1b691b681b671545154515431543154115401540153e1b661b65153b,0x155a155815581b741b731b7215541b711b701b6f1b6e1b6d1b6c1b6b1b6b154c,0x1b7e1b7d1b7c1b7b1b7a15651b7915631b7815611b77155f1b76155c1b75155a,0x164115731b851b8515721b841b831b82156e1b811b811b80156b1b7f1b7f1b7e,0x15801b8b1b8a157e1b89157c1b881b88157b1b871b87163f15771b8616401575,0x7280728072807291584158415831b8e1582158215821b8d15811b8c1b8c1580,0x111d111d111c111c111c15881588158715871587158607260726158507270728,0x158a158a158a158a158a158a1589158915891589158915891589111d111d111d,0x158d158d158c158b158b158b158b158b158b158b158b158b158b158b158a158a,0x159515931593159315931592159115901590158f158e158d158d158d158d158d,0x159d159d1b931b921b921b911b911b9115991b901b9015971b8f1b8f15951595,0x1b9915a715a71b981b9715a415a41b9615a215a21b951b951b94159f159f159d,0x1ba41ba31ba31ba21ba11ba01b9f1b9e15ae1b9d15ac1b9c15aa15aa1b9b1b9a,0x15c21bad1bac1bab1baa15bd1ba915bb1ba815b91ba715b71ba61ba51ba51ba4,0x15cf15cf15cf1bb61bb51bb41bb315c91bb215c815c81bb11bb01baf15c41bae,0x15db1bbe1bbe15d91bbd1bbd15d71bbc1bbc1bbb1bbb15d41bba1bb91bb81bb7,0x15e715e615e615e515e415e415e215e11bc115e015df15df1bc015dd15dd1bbf,0x1183118211821181118019371937117e117e117d117c117c15e8117911791179,0xdea0de919400de80de7193d193d193c193c193b193a193a1939193819381184,0xb490b480b481bc71bc61bc61bc51bc51bc41bc31bc20dee0ded0ded0deb0deb,0x1bd21bd11bd11bd11bd01bcf1bce1bcd1bcc1bcb1bcb1bca1bc91bc80b4b0b4a,0x1bdd1bdc1bdb1bdb1bda1bda1bd91bd81bd71bd71bd61bd51bd41bd41bd31bd3,0x1be61be51be51be51be41be41be31be21be21be11be11be11be01bdf1bdf1bde,0x1bf01bf01bef1bee1bee1bed1bec1beb1beb1bea1be91be91be81be81be71be6,0x1bfa1bfa1bfa1bf91bf91bf81bf71bf61bf51bf41bf41bf31bf31bf31bf21bf1,0x1c00162b1bff1bff1bfe1bfe1bfe1bfe1bfd1bfd1bfd1bfc1bfc1bfc1bfb1bfb,0x1c041c041c041c031c031c031c03162e162e162e1c021c011c011c011c001c00,0x1c091c081c071c081c081c071c071c061c061c061c061c061c061c061c051c04,0x1c121c101c111c101c0e1c0f1c0f1c0e1c0d1c0c1c0b1c0a1c091c091c091c09,0x163f1c161b871c151c151c141c141c14157d157d157d1c131c131c131c121c12,0x16461c1c1c1c164516451c1b1c1b164316431c1a1c19164016401c181c171c17,0x165216511650164f164f164e164e164d164d164c164c164b164a164916481c1d,0x165e165d165d165c165b165a1659165816581657165716561655165416531653,0x166c166b166a166916681668166716661665166416631662166116611660165f,0x167b167a16791678167716761675167416731673167216711670166f166e166d,0x1686168516841683168216811681152d16801680152e167f167e167d167c167c,0x16951693169316921c1e1690168f168e168d168c168b16891689168816871687,0x1c2416a11c23169f169f1c221c211c21169c1c20169a16991697169716961c1f,0x1c2c1c2b1c2a1c2916a916a91c281c281c2716a616a61c261c2616a416a31c25,0x1c351c341c341c341c331c321c311c311c301c2f1c2f1c2e1c2e1c2d1c2d1c2c,0x1c3d1c3d1c3c1c3c1c3c1c3b1c3b1c3a1c3a1c391c381c381c371c361c361c36,0x1c471c461c451c441c441c431c431c431c421c421c411c411c411c401c3f1c3e,0x1c4c1c4b1c4a1c4a1c4a1c4a1c491c491c491c491c481c481c481c481c471c47,0x1c541c541c5416db1c531c511c521c511c501c4f1c4f1c4e1c4d1c4d1c4d1c4c,0x1c581c571c571c5716e116e116e116e016e016e01c5616df16de1c551c551c54,0x1c5e1c5e1c5d1c5c1c5c1c5c1c5c1c5b1c5b16e716e71c5a1c5a1c5a1c591c58,0x1c671c671c661c651c641c631c631c631c621c621c621c611c601c601c5f1c5f,0x1c6d1c6d1c6d1c6c1c6c1c6c01e40a960a961c6b1c6b1c6a1c691c691c691c68,0x1c751c751c751c741c731c731c721c711c711c701c701c6f1c6f1c6f1c6e1c6e,0x1c7e1c7e1c7e1c7d1c7c1c7c1c7b1c7b1c7a1c7a1c791c791c781c781c771c76,0x1c891c881c881c871c861c861c851c851c841c831c821c811c811c801c801c7f,0x1c9317251c921c91172217221c901c8f1c8f171f1c8e1c8d1c8c1c8b1c8a1718,0x1c98173117311c97172f1c961c96172d172b172b172a1c951c95172817281c94,0x1466173a173a1468146914691739146b17381737173617351734147017331732,0x1744145917421742145c17411740145f173f173e1461173c173c14641465173b,0x174c174b174b144e144e144f174a174a1748174714541af51456174614571457,0x175a1c9b1759175817581756175617541c9a17521c9917501750174e174e174d,0x17671c9d17661765176517631c9c176117611760175f175f175d175d175b175b,0x17711770176f176e176d176c176c176b176b1c9f176a17691769176817681c9e,0x1ca0177717771776177617751775177517751774177417731773177217721772,0x1ca21ca11ca11ca11ca1177d177d177d177d177b177b177b177b1779177a1779,0x1ca51ca51ca51ca51ca51ca51ca51ca41ca41ca41ca31ca31ca31ca21ca21ca2,0x178817881ca6178817881ca6178617861786178617861786178417841ca51ca5,0x1ca81ca81ca8178c178c178c178c1ca71ca71ca71ca717891789178917891789,0x1caf1cae1cae1cad1cac1cac1cac17921cab1cab1caa1caa178e178e1ca91ca9,0x1cb71cb60a3b0a3b1cb51cb51cb51cb41cb31cb21cb21cb11cb01cb01cb01caf,0x1cc01cc01cc01cbf1cbe1cbd1cbd1cbc1cbc1cbb1cbb1cba1cb91cb91cb81cb7,0x1ccb1cca1cca17b01cc91cc81cc71cc61cc51cc41cc41cc31cc21cc21cc11cc1,0x1cd61cd51cd51cd41cd31cd21cd21cd11cd01cd01cd01ccf1cce1ccd1a401ccc,0x1ce11ce01ce01cdf1cde17c41cdd1cdd1cdc1cdb1cdb1cda1cd91cd81cd71cd7,0xf2217ce17ce17cd17cc1ce71ce71ce61ce51ce517c91ce41ce41ce31a581ce2,0xf170f1717d217d217d117d017d017cf1cec1ceb1ceb1cea1ce91ce91ce80f22]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1024 : ∀ i : Fin 32, refOK localPhase7 refs7 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1056 : ∀ i : Fin 32, refOK localPhase7 refs7 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1088 : ∀ i : Fin 32, refOK localPhase7 refs7 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1120 : ∀ i : Fin 32, refOK localPhase7 refs7 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1152 : ∀ i : Fin 32, refOK localPhase7 refs7 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1184 : ∀ i : Fin 32, refOK localPhase7 refs7 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1216 : ∀ i : Fin 32, refOK localPhase7 refs7 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1248 : ∀ i : Fin 32, refOK localPhase7 refs7 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1280 : ∀ i : Fin 32, refOK localPhase7 refs7 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1312 : ∀ i : Fin 32, refOK localPhase7 refs7 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1344 : ∀ i : Fin 32, refOK localPhase7 refs7 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1376 : ∀ i : Fin 32, refOK localPhase7 refs7 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1408 : ∀ i : Fin 32, refOK localPhase7 refs7 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1440 : ∀ i : Fin 32, refOK localPhase7 refs7 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1472 : ∀ i : Fin 32, refOK localPhase7 refs7 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1504 : ∀ i : Fin 32, refOK localPhase7 refs7 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1536 : ∀ i : Fin 32, refOK localPhase7 refs7 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1568 : ∀ i : Fin 32, refOK localPhase7 refs7 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1600 : ∀ i : Fin 32, refOK localPhase7 refs7 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1632 : ∀ i : Fin 32, refOK localPhase7 refs7 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1664 : ∀ i : Fin 32, refOK localPhase7 refs7 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1696 : ∀ i : Fin 32, refOK localPhase7 refs7 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1728 : ∀ i : Fin 32, refOK localPhase7 refs7 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1760 : ∀ i : Fin 32, refOK localPhase7 refs7 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1792 : ∀ i : Fin 32, refOK localPhase7 refs7 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1824 : ∀ i : Fin 32, refOK localPhase7 refs7 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1856 : ∀ i : Fin 32, refOK localPhase7 refs7 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1888 : ∀ i : Fin 32, refOK localPhase7 refs7 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1920 : ∀ i : Fin 32, refOK localPhase7 refs7 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1952 : ∀ i : Fin 32, refOK localPhase7 refs7 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1984 : ∀ i : Fin 32, refOK localPhase7 refs7 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_2016 : ∀ i : Fin 32, refOK localPhase7 refs7 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 2048) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := refChecked7_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked7_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked7_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked7_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked7_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked7_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked7_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked7_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked7_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked7_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked7_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked7_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked7_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked7_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked7_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked7_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked7_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked7_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked7_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked7_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked7_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked7_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked7_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked7_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked7_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked7_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked7_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked7_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked7_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked7_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked7_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked7_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((800:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((768:ℝ)*(Real.pi/2048)) ((800:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((800:ℝ)*(Real.pi/2048)) ((832:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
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
    · have hR1_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((800:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((768:ℝ)*(Real.pi/2048)) ((800:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((800:ℝ)*(Real.pi/2048)) ((832:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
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
  · have hR0_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1_p hL2_g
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
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1_p hL2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase6 localHeights6
          979956 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1_p hR2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase7 localHeights7
          979956 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
