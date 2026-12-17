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
  | 0 => #[0x3f3a00,0x403900,0xf000f403a01,0x1c001c403a02,0x270027403a03,0x320032403a04,0x3d003c403a05,0x470046403a06,0x5f005e413a07,0x670066413a08,0x70006e413a09,0x780075413a0a,0x8a0087423a0b,0x91008e423a0c,0x990095423a0d,0xa1009d423a0e,0xa900a4433a0e,0xb000ab433a0f,0xb800b2433a10,0xbf00b9433a11,0xcd00c6443a12,0xd400cd443a13,0xe200da453b14,0xe900e0453b15,0xf000e6453a16,0xf600ec463b16,0xfd00f2463b17,0x10400f8463b18,0x10900fd473b18,0x1100103473b19,0x1170109473b1a,0x1220114483b1b,0x129011a483b1c,0x1350124493b1d,0x140012e4a3b1e,0x14701344a3b1f,0x151013d4b3b20,0x15801434b3b21,0x15c01464c3b21,0x163014c4c3b22,0x16d01554d3b23,0x174015a4d3b24,0x178015e4e3b24,0x17e01634e3b25,0x189016b4f3b26,0x1930174503b27,0x1940175503c27,0x19a017a503c28,0x1a30181513b29,0x1a40182513c29,0x1a80185523c29,0x1ae018a523c2a,0x1b80192533c2b,0x1bf0197533c2c,0x1c2019a543c2c,0x1c9019e543c2d,0x1cc01a1553c2d,0x1d201a6553c2e,0x1d501a8563c2e,0x1dc01ad563c2f,0x1df01af573c2f,0x1e601b4573c30,0x1e801b6583c30,0x1ef01bb583c31]
  | 1 => #[0x1f801c1593c32,0x1fb01c45a3c32,0x20201c85a3c33,0x20b01ce5b3c34,0x20e01d05c3c34,0x21401d45c3c35,0x21701d65d3c35,0x21e01da5d3c36,0x22001dc5e3c36,0x22701e05e3c37,0x22901e25f3c37,0x23001e55f3c38,0x23301e7603c38,0x23c01ed613c39,0x24601f4623d3a,0x24701f3633c3a,0x24f01f9633d3b,0x25101fb643d3b,0x25001f8643c3b,0x25a0200653d3c,0x25d0201663d3c,0x2630204663d3d,0x2650206673d3d,0x26e020a683d3e,0x270020b693d3e,0x273020d6a3d3e,0x279020f6a3d3f,0x27b02116b3d3f,0x27d02126c3d3f,0x27702106c3d3e,0x270020d6c3d3d,0x26e020c6b3d3d,0x26802096b3d3c,0x269020c6b3e3c,0x26102066b3d3b,0x26202096b3e3b,0x26002086a3e3b,0x25802026a3d3a,0x25a02056a3e3a,0x25001fd693d39,0x2510200693e39,0x24a01fd693e38,0x24801fb683e38,0x24201f8683e37,0x23f01f6673e37,0x23901f2673e36,0x23001ed663e35,0x22701e7653e34,0x22001e4653e33,0x21e01e2643e33,0x21701de643e32,0x20f01d8633e31,0x20501d2623e30,0x1fc01cb613e2f,0x1f601c7613e2e,0x1f301c5603e2e,0x1ed01c0603e2d,0x1ea01be5f3e2d,0x1e401ba5f3e2c,0x1db01b35e3e2b,0x1d101ac5d3e2a,0x1c801a55c3e29,0x1c201a05c3e28,0x1bf019d5b3e28]
  | 2 => #[0x1b801995b3e27,0x1b501965a3e27,0x1af01915a3e26,0x1ac018e593e26,0x1a60189593e25,0x19c0182583e24,0x196017d583e23,0x193017a573e23,0x18c0175573e22,0x1890171563e22,0x183016d563e21,0x1790164553e20,0x16f015c543e1f,0x1650153533e1e,0x15f014e533e1d,0x1550145523e1c,0x14b013c513e1b,0x1440137513e1a,0x1400133503e1a,0x13601294f3e19,0x13001244f3e18,0x125011a4e3e17,0x11f01154e3e16,0x11a01104d3e16,0x114010b4d3e15,0x10f01064c3e15,0x10901014c3e14,0x10300fb4c3e13,0xfe00f64b3e13,0xf700f14b3e12,0xec00e64a3e11,0xe000da493e10,0xda00d5493e0f,0xd300cf483e0f,0xcd00c9483e0e,0xc000bd473e0d,0xb300b0463e0c,0xad00aa463e0b,0x9e009c453e0a,0x980096453e09,0x890087443e08,0x820081443e07,0x720071433e06,0x6b006b433e05,0x5f005e423e05,0x580058423e04,0x410040413e03,0x3a003a413e02,0x100010403e01,0x403e00,0x3f3e00,0x3f3d00,0x3e3e01,0x3e3e02,0x3d3d03,0x3d3e04,0x3d3e05,0x3c3d05,0x3c3d06,0x3c3e07,0x3b3e07,0x3b3d08,0x3a3d09,0x3a3d0a]
  | 3 => #[0x3a3d0b,0x393d0c,0x20001393d0d,0x12000f393d0e,0x360031393d0f,0x11000c383d0f,0x33002e383d10,0x490044383d11,0x490043373d12,0x5b0055373d13,0x6b0064373d14,0x7a0072373d15,0x87007e373d16,0x93008a373d17,0x89007f363d17,0x95008b363d18,0xa10096363d19,0xad00a1363d1a,0xb800ab363d1b,0xc200b5363d1c,0xcd00bf363d1d,0xd700c8363d1e,0xe100d1363d1f,0xeb00d9363d20,0xf400e2363d21,0xfe00ea363d22,0x10700f3363d23,0x11000fb363d24,0x11a0102363d25,0x123010a363d26,0x12c0112363d27,0x1340119363d28,0x1420125373d29,0x14b012c373d2a,0x1530134373d2b,0x15c013a373d2c,0x160013f383d2c,0x1670144383c2d,0x1690145383d2d,0x171014c383d2e,0x170014a383c2e,0x174014e393c2e,0x17e0157393d2f,0x186015d393d30,0x185015b393c30,0x189015f3a3c30,0x19101653a3c31,0x199016b3a3c32,0x1a501753b3c33,0x1b0017e3c3c34,0x1b801843c3c35,0x1bc01873d3c35,0x1c4018c3d3c36,0x1c7018f3e3c36,0x1cf01953e3c37,0x1da019d3f3c38,0x1e501a5403c39,0x1e801a8413c39,0x1f001ad413c3a,0x1f301af423c3a,0x1fa01b4423c3b,0x1fd01b6433c3b,0x20001b9443c3b,0x20801bd443c3c]
  | 4 => #[0x20a01bf453c3c,0x21201c4453c3d,0x21401c6463c3d,0x21301c4463b3d,0x21701c8473c3d,0x21601c6473b3d,0x21801c8483b3d,0x22001cc483b3e,0x22201ce493b3e,0x22501d04a3b3e,0x22701d24b3b3e,0x22f01d64b3b3f,0x23101d84c3b3f,0x23401da4d3b3f,0x23601dc4e3b3f,0x23801de4f3b3f,0x23b01e0503b3f,0x23d01e1513b3f,0x23c01de513a3f,0x24001e3523b3f,0x23e01e0523a3f,0x24001e2533a3f,0x23901df533a3e,0x23c01e0543a3e,0x23e01e2553a3e,0x23701df553a3d,0x23a01e1563a3d,0x23501df573a3c,0x23101dd583a3b,0x22a01da583a3a,0x22c01dc593a3a,0x22401d6593939,0x22501d8593a39,0x21d01d2593938,0x22001d45a3938,0x21901d05a3937,0x21201cd5a3936,0x20c01c95a3935,0x20501c55a3934,0x1fe01c15a3933,0x1f801bd5a3932,0x1f101b95a3931,0x1eb01b55a3930,0x1e401b15a392f,0x1e301af5a382f,0x1dc01ab5a382e,0x1d301a559382d,0x1cd01a059382c,0x1c6019c59382b,0x1c0019859382a,0x1b70191583829,0x1b0018c583828,0x1aa0188583827,0x1a10180573826,0x19a017c573825,0x1910174563824,0x18b0170563823,0x18a016e563723,0x1810168553822,0x17b0163553821,0x17a0162553721,0x174015d553720,0x170015a543720,0x16a015554371f]
  | 5 => #[0x161014d53371e,0x15b014853371d,0x151013f52371c,0x14b013a52371b,0x141013251371a,0x13b012d513719,0x1300124503718,0x126011a4f3717,0x12001154f3716,0x116010c4e3715,0x11001074e3714,0x10a01014d3614,0x10500fc4d3613,0xff00f74d3612,0xfa00f24c3612,0xf400ed4c3611,0xee00e84b3611,0xe900e24b3610,0xdd00d84a360f,0xd700d24a360e,0xcb00c749360d,0xbf00bb48360c,0xb900b648360b,0xac00aa47360a,0x9f009d463609,0x990098463608,0x91008f453608,0x8b008a453607,0x7b007a443506,0x7c007b443606,0x6b006a433605,0x650065433504,0x520051423503,0x3a003a413502,0x380038413501,0x403500,0x3f3500,0x3e3501,0x3d3501,0x3d3502,0x3c3503,0x3b3504,0x3b3505,0x3a3405,0x3a3506,0x393507,0x393408,0x383408,0x383409,0x37340a,0x36340b,0x36340c,0x35340c,0x35340d,0x34340d,0x34340e,0x33340f,0x333410,0x323410,0x323411,0x313412,0x303313,0x303314,0x2f3314]
  | 6 => #[0x2f3315,0x2e3315,0x2e3316,0x2d3317,0x2c3318,0x100012c3319,0x100012b3319,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x11000b29331d,0x15000e28331e,0x19001027331f,0x10000b27321f,0x410031273220,0x490039263221,0x620050263222,0x520040253222,0x690056253223,0x70005b243224,0x83006d243225,0x890072233226,0x9a0081233227,0x8f0077223227,0xa00086223228,0x9d0083223128,0xac0090223129,0xa30087213129,0xb2009521312a,0xc000a121312b,0xc500a520312c,0xd300b120312d,0xcb00aa1f312d,0xd800b51f312e,0xe500c01f312f,0xea00c41e3130,0xe800c11e3030,0xf600ce1e3131,0xf400cb1e3031,0x10000d51e3032,0x10b00de1e3033,0x11100e21d3034,0x11c00eb1d3035,0x12700f31d3036,0x12400f01d2f36,0x13100fc1d3037,0x12f00f91d2f37,0x13a01011d2f38,0x14401091d2f39,0x14e01101d2f3a,0x15301151e2f3a,0x15d011c1e2f3b,0x15a01191e2e3b,0x16701231e2f3c,0x16401201e2e3c,0x16901241f2e3c,0x172012a1f2e3d,0x176012e202e3d,0x1800135202e3e,0x1810135212d3e,0x1840138212e3e,0x1860138222d3e,0x18f013e222d3f]
  | 7 => #[0x1930142232d3f,0x1970145242d3f,0x19b0148252d3f,0x1980145252c3f,0x19c0148262c3f,0x1a0014b272c3f,0x1a4014e282c3f,0x1a70151292c3f,0x1a3014f2a2c3e,0x1a4014f2b2b3e,0x1a801522c2b3e,0x1a301502d2b3d,0x1a701532e2b3d,0x1a201512f2b3c,0x1a0014e2f2a3c,0x1a60154302b3c,0x1a40151302a3c,0x1a80154312a3c,0x1a0014f312a3b,0x1a30152322a3b,0x19f0151332a3a,0x1a30154342a3a,0x19b014f342a39,0x19f0152352a39,0x195014a352938,0x199014d362938,0x195014c372937,0x18d0147372936,0x191014b382936,0x18d0149392935,0x1860145392934,0x18801453a2834,0x18a01483a2934,0x18201433a2933,0x18401443b2833,0x17d013f3b2832,0x18101423c2832,0x179013e3c2831,0x17e01413d2831,0x176013d3d2830,0x16f01383d282f,0x173013c3e282f,0x16c01373e282e,0x170013b3f282e,0x16701333f272d,0x160012f3f272c,0x164013240272c,0x15d012e40272b,0x156012940272a,0x15a012c41272a,0x1530128412729,0x14c0123412728,0x148011f422627,0x141011b422626,0x13a0116422625,0x13e011a432625,0x1370115432624,0x1300110432623,0x129010b432622,0x1220106432621,0x1260108442521,0x1200105442620,0x11a010044261f,0x11800fe44251f]
  | 8 => #[0x11200f944251e,0x10b00f444251d,0x10400ef44251c,0xfe00e944251b,0xf700e444251a,0xef00dd442419,0xf000df442519,0xea00d9442518,0xe200d3442417,0xdb00cd442416,0xd500c8442415,0xce00c2442414,0xc800bd442413,0xc100b7442412,0xbb00b2442411,0xb400ac442410,0xae00a744240f,0xad00a644230f,0xa700a144230e,0x9f009943230e,0x98009343230d,0x92008d43230c,0x8b008743230b,0x85008243230a,0x7f007c432309,0x6e006b422308,0x670065422307,0x670065422207,0x61005f422206,0x5b005a422205,0x450044412204,0x3e003e412203,0x1a0019402202,0xe000e402201,0x402200,0x3f2200,0x3f2100,0x3e2101,0x3e2102,0x3d2103,0x3d2104,0x3c2105,0x3c2106,0x3c2107,0x3b2107,0x3b2008,0x3a2009,0x3a200a,0x39200a,0x39200b,0x39200c,0x38200d,0x37200e,0x37200f,0x36200f,0x361f10,0x361f11,0x351f11,0x351f12,0x341f12,0x341f13,0x331f14,0x331f15,0x321f15]
  | 9 => #[0x321f16,0x311f17,0x311e17,0x301e18,0x301e19,0x2f1e1a,0x2e1e1b,0x2e1e1c,0x2d1e1c,0x2c1e1d,0x200002c1e1e,0x1300062b1e1f,0x2b1d1f,0x800012a1d20,0x170008291d21,0x21000f281d22,0x44002c281d23,0x290015271d23,0x490030271d24,0x31001a261d24,0x4e0033261d25,0x380020251d25,0x4d0031251c26,0x36001d241c26,0x530035241c27,0x580039231c28,0x6d004a231c29,0x5e003d221c29,0x630040211c2a,0x760051211c2b,0x690044201c2b,0x7c0054201c2c,0x6800421f1b2c,0x7b00511f1b2d,0x6e00461e1b2d,0x8000551e1b2e,0x8500581d1b2f,0x79004e1c1b2f,0x8b005c1c1b30,0x7f00521b1b30,0x90005f1b1b31,0x8500551a1b31,0x7e004f1a1a31,0x90005c1a1a32,0x950060191a33,0x9a0063181a34,0x90005a171a34,0x990060171935,0xa00066171a35,0xa6006a161a36,0x9f0063161936,0xae006e161937,0xa50066151937,0xb30071151938,0xaa006a141938,0xb80074141939,0xb2006d141839,0xa90066131839,0xb7007013183a,0xc5007a13183b,0xbd007312183b,0xca007d12183c,0xc3007512173c,0xbb006f11173c]
  | 10 => #[0xc8007811173d,0xc0007210173d,0xce007b10173e,0xc6007310163e,0xd3007c10163f,0xcc007410153f,0xc4006c10143f,0xb6006310143e,0xad005a10133e,0xb6006111133e,0xa8005811133d,0xb1005e12133d,0x99004c12123c,0xa3005313123c,0x9e005114123b,0x9e004f15113b,0xa8005815123b,0x99004f15123a,0x99004d16113a,0x8a0043161139,0x95004b171139,0x910049181138,0x81003f181137,0x82003e191037,0x7e003c1a1036,0x8900451b1036,0x7a003a1b1035,0x8500431c1035,0x7600381c1034,0x8200411d1034,0x7200371d1033,0x7400371e0f33,0x62002b1e0f32,0x5e00291f0f31,0x6d0034200f31,0x5b0028200f30,0x6a0033210f30,0x49001c210e2f,0x670032220f2f,0x580027230e2e,0x430019230e2d,0x560026240e2d,0x400018240e2c,0x540026250e2c,0x3d0017250e2b,0x520025260e2b,0x3b0016260e2a,0x43001a270d2a,0x25000a270d29,0x42001a280d29,0x240009280d28,0x240009290d27,0x290d26,0x24000a2a0d26,0x2a0d25,0x25000b2b0d25,0x2b0d24,0x26000c2c0d24,0x2c0c23,0xc00012d0c23,0x2d0c22,0x2e0c21,0x2e0c20,0x2f0c20]
  | 11 => #[0x2f0c1f,0x300b1f,0x300b1e,0x310b1d,0x310b1c,0x320b1c,0x320b1b,0x330b1a,0x340b19,0x340b18,0x340b17,0x350a17,0x360a16,0x360a15,0x370a14,0x370a13,0x380a12,0x380912,0x380a11,0x390a11,0x390910,0x39090f,0x3a090f,0x3a090e,0x3a090d,0x3b090c,0x3b090b,0x3b090a,0x3c080a,0x3c0809,0x3c0808,0x3d0808,0x3d0807,0x3d0806,0x3e0805,0x3e0804,0x3e0803,0x3e0802,0x3f0702,0x3f0701,0x3f0700,0x400700,0xb000b400701,0x130012400602,0x1b0019400603,0x220020400604,0x290026400605,0x30002b400606,0x4b0043410607,0x500045410608,0x550048410609,0x5a004a41060a,0x58004441050a,0x5d004541050b,0x61004641050c,0x66004641050d,0x6b004741050e,0x70004741050f,0x6d003a41040f,0x71003a410410,0x6b0039400411,0x700039400412,0x750039400413,0x7a0039400414]
  | 12 => #[0x7f003a400415,0x84003a400416,0x89003a400417,0x76002b3f0317,0x7b002b3f0318,0x80002b3f0319,0x85002b3f031a,0x89002b3f031b,0x84002a3e031c,0x77001c3e021c,0x89002b3e031d,0x8e002b3e031e,0x75001b3d021e,0x79001c3d021f,0x7e001c3d0220,0x78001b3c0221,0x7d001b3c0222,0x77001a3b0223,0x59000b3b0123,0x5d000c3b0124,0x62000c3b0125,0x56000a3a0125,0x5b000b3a0126,0x5f000b3a0127,0x530009390127,0x390028,0x58000a390128,0x500008380129,0x380029,0x38002a,0x37002a,0x37002b,0x36002b,0x36002c,0x35002d,0x35002e,0x34002e,0x34002f,0x33002f,0x330030,0x330031,0x320031,0x310032,0x300033,0x2f0034,0x2e0034,0x2e0035,0x2d0036,0x2c0037,0x2b0037,0x2b0038,0x2a0038,0x2a0039,0x290039,0x28003a,0x27003a,0x27003b,0x26003b,0x25003c,0x24003c,0x23003c,0x23013d,0x22003d,0x22013d]
  | 13 => #[0x21013d,0x21013e,0x20013e,0x1f013e,0x1f023e,0x1e023f,0x1d023f,0x1c033f,0x1c023f,0x1b033f,0x1a033f,0x1a043f,0x19043f,0x18043f,0x18043e,0x17043e,0x17053e,0x17053d,0x17063d,0x17063c,0x16063c,0x16063b,0x16063a,0x16073a,0x170739,0x160739,0x170738,0x170837,0x170836,0x180836,0x180835,0x180834,0x190833,0x190933,0x190932,0x1a0931,0x1a0930,0x1b0930,0x1b0a2f,0x1c092e,0x1c0a2e,0x1c0a2d,0x1d0a2d,0x1d0a2c,0x1e0a2c,0x1e0a2b,0x1f0a2a,0x1f0b2a,0x1f0b29,0x200b29,0x200b28,0x210b27,0x220b26,0x230b25,0x230b24,0x240c24,0x240c23,0x250c22,0x250c21,0x260c21,0x270c20,0x270c1f,0x270d1f,0x280d1e]
  | 14 => #[0x290d1d,0x290d1c,0x2a0d1c,0x2a0d1b,0x2b0d1a,0x2b0d19,0x2c0d19,0x2c0d18,0x2d0e17,0x2e0e16,0x2e0e15,0x2f0e15,0x2f0e14,0x300e14,0x300e13,0x310e12,0x310f12,0x320f11,0x320e10,0x330f10,0x330f0f,0x340f0e,0x340f0d,0x350f0d,0x350f0c,0x360f0c,0x360f0b,0x37100a,0x381009,0x381008,0x391008,0x391007,0x3a1006,0x3a1005,0x3b1005,0x3b1004,0x3c1003,0x3d1003,0x3d1102,0x3d1101,0x3e1101,0x3f1100,0x401100,0xd000c401101,0x380038411101,0x380038411202,0x4f004f421203,0x530052421104,0x610061431204,0x650064431205,0x750073441206,0x790076441207,0x880084451208,0x950090461209,0x9a009446130a,0xa6009f47130b,0xab00a247130c,0xb200a948130c,0xb700ac48130d,0xbb00af48130e,0xc600b949130f,0xd100c14a1310,0xd600c44a1311,0xdb00c94a1412]
  | 15 => #[0xe100ce4b1412,0xe600d14b1413,0xf000d84c1414,0xf500db4c1415,0xfe00e14d1416,0x10300e34d1417,0x10800e54d1418,0x10d00e94e1418,0x11100eb4e1419,0x11300ef4e1519,0x11700f14e151a,0x12100f64f151b,0x12600f84f151c,0x12b00f94f151d,0x12f00fc50151d,0x13400fd50151e,0x13a010450161f,0x13f0105501620,0x1420102511520,0x1480109511621,0x14d010a511622,0x152010b511623,0x15b010e521624,0x160010e521625,0x1620115521725,0x1670116521726,0x16c0117521727,0x1710118521728,0x1760118521729,0x17f011a53172a,0x184011b53172b,0x186012253182b,0x18b012353182c,0x191012453182d,0x196012453182e,0x19b012453182f,0x198012452182f,0x19d0124521830,0x1a30125521831,0x1a5012d521931,0x1ab012d521932,0x1b0012e521933,0x1b6012e521934,0x1b3012d511934,0x1bb0136511a35,0x1b8012e511935,0x1c00136511a36,0x1c30136501a37,0x1c90137501a38,0x1c601364f1a38,0x1c9013e4f1b38,0x1ce013e4f1b39,0x1cb013d4e1b39,0x1d1013e4e1b3a,0x1ce013d4d1b3a,0x1d4013e4d1b3b,0x1d1013d4c1b3b,0x1da01454c1c3c,0x1d701444b1c3c,0x1dd01454b1c3d,0x1db01444a1c3d,0x1de0144491c3e,0x1de014a481d3e,0x1db0149471d3e]
  | 16 => #[0x1e2014a471d3f,0x1df0149461d3f,0x1dc0148451d3f,0x1dc014d441e3f,0x1da014c431e3f,0x1d7014b421e3f,0x1d40149411e3f,0x1d10148401e3f,0x1d4014e401f3f,0x1d1014d3f1f3f,0x1ce014b3e1f3f,0x1c401473d1f3e,0x1c001453c1f3e,0x1c3014a3c203e,0x1c001483b203e,0x1b501443a203d,0x1b2014139203d,0x1a7013c38203c,0x1aa014138213c,0x1a7013f37213c,0x19f013b37213b,0x19c013936213b,0x190013235213a,0x189012f352139,0x185012c342139,0x1880130342239,0x180012c342238,0x17c0129332238,0x1740125332237,0x169011d322236,0x15c0115312235,0x15f0118312335,0x1570113312334,0x14a010a302333,0x1420105302332,0x13a00ff302331,0x12c00f52f2330,0x12e00f82f2430,0x12600f22f242f,0x11d00ec2f242e,0x11400e52f242d,0x10b00df2f242c,0x10200d82f242b,0xfc00d22e242b,0xf300cb2e242a,0xfb00d42f252a,0xf200cc2f2529,0xe900c32e2429,0xe100be2e2528,0xe800c42f2528,0xde00bd2f2527,0xcd00ad2e2526,0xd400b42f2526,0xca00ac2f2525,0xbf00a32f2524,0xb6009c2f2623,0xa900902f2522,0xab00922f2622,0x9f00882f2621,0x92007c2f2620,0x9c0086302620,0x8f007b30261f,0x82006f30261e,0x73006230261d]
  | 17 => #[0x71006031261c,0x61005131261b,0x51004331271a,0x4f0042322719,0x38002c322718,0x70002322717,0x37002c332717,0x70002332716,0x332715,0x342714,0x342713,0x342813,0x342812,0x352811,0x352810,0x36280f,0x36280e,0x37280d,0x37280c,0x38280b,0x38290a,0x392909,0x392808,0x3a2908,0x3a2907,0x3b2907,0x3b2906,0x3b2905,0x3c2905,0x3c2904,0x3d2903,0x3d2902,0x3e2901,0x3e2900,0x3f2a00,0x402a00,0xf000f402a01,0x390039412a02,0x3f003f412a03,0x510051422a03,0x560056422a04,0x690068432a05,0x7a0079442a06,0x890088452b07,0x8f008c452b08,0x9c009a462a09,0x9d009a462b09,0xa2009f462b0a,0xaf00ac472b0b,0xb700b3482b0b,0xbc00b8482b0c,0xc100bc482b0d,0xcd00c8492b0e,0xd900d34a2b0f,0xe400dd4b2b10,0xea00e24b2b11,0xf000e84c2c11,0xf500ec4c2c12,0x10000f64d2c13,0x10b01004e2c14,0x11001044e2c15,0x11501094f2c15,0x11a010d4f2c16,0x11f0112502c16]
  | 18 => #[0x1250116502c17,0x12f011f512c18,0x1340123512c19,0x13e012c522c1a,0x1420130532c1a,0x1480134532c1b,0x1480135532d1b,0x152013d542d1c,0x1580141542d1d,0x1610149552d1e,0x16a0150562d1f,0x1740158572d20,0x17d015f582d21,0x1820163582d22,0x18c016a592d23,0x18c016b592e23,0x19501725a2e24,0x19501705a2d24,0x19b01765a2e25,0x1a4017c5b2e26,0x1ad01835c2e27,0x1b601895d2e28,0x1bc018c5d2e29,0x1bf018f5e2e29,0x1c501925e2e2a,0x1c801945f2e2a,0x1cd01985f2e2b,0x1d7019f602f2c,0x1dc01a0602e2d,0x1e001a5612f2d,0x1e601a8612f2e,0x1ee01ad622f2f,0x1f401b0622f30,0x1f701b2632f30,0x1fd01b4632f31,0x20501b9642f32,0x20d01be643033,0x20f01c0653033,0x21401bf652f34,0x21501c2653034,0x21b01c5653035,0x21e01c6663035,0x22401c9663036,0x22a01cb663037,0x22c01cc673037,0x23201ce673038,0x23a01d4673139,0x23c01d5683139,0x23b01d1683039,0x24201d768313a,0x24801d968313b,0x24f01da68313c,0x25501dc68313d,0x25601e068323d,0x25d01e268323e,0x25a01e167323e,0x26101e267323f,0x26201e767333f,0x26001e566333f,0x25e01e465333f,0x25c01e364333f,0x25a01e263333f,0x25301e063333e,0x25301e362343e]
  | 19 => #[0x25001e161343e,0x24e01e060343e,0x24801de60343d,0x24501dc5f343d,0x24301db5e343d,0x23c01d85e343c,0x23a01d75d343c,0x23c01da5d353c,0x23101d25c343b,0x23301d65c353b,0x23001d45b353b,0x22a01d15b353a,0x22701cf5a353a,0x21e01ca593539,0x21501c5583538,0x21201c3573538,0x20c01c0573537,0x20901be563537,0x20201ba563536,0x20101bb553636,0x1f601b2543535,0x1f801b5543635,0x1ee01ae533634,0x1e501a8523633,0x1db01a1513632,0x1d1019b503631,0x1ca0196503630,0x1c701944f3630,0x1c1018f4f362f,0x1bd018c4e362f,0x1b701884e362e,0x1b401854d362e,0x1ad01804d362d,0x1ab017f4c372d,0x1a4017a4c372c,0x19901724b372b,0x193016d4b372a,0x18801654a3729,0x1850162493729,0x17e015d493728,0x1770157493727,0x1730154483727,0x16c014e483726,0x1610145473725,0x15a0140473724,0x156013c463724,0x14f0136463723,0x1480131463722,0x13d0128453821,0x1350121453720,0x132011e443820,0x12b011844381f,0x123011144381e,0x117010743381d,0x110010043381c,0x10800fa43381b,0x10300f542381b,0xfc00ee42381a,0xf400e8423819,0xed00e1423818,0xe700db413818,0xdf00d5413817,0xd700ce413816,0xcf00c6413815]
  | 20 => #[0xc800bf413814,0xb900b1403813,0xb000aa403812,0xa800a2403811,0xa0009b403910,0x98009340390f,0x8500803f390e,0x7b00773f390d,0x71006e3f390c,0x6800653f390b,0x5d005b3f390a,0x5300513f3909,0x4700463f3908,0x3b003a3f3907,0x2d002c3f3906,0x1b001a3f3905,0x3f3904,0x3f3903,0x3f3902,0x3f3901,0x3f3900,0x3f3b00,0x403a00,0xf000f403b01,0x1c001c403b02,0x270027403b03,0x320032403b04,0x3d003c403b05,0x470046403b06,0x5f005e413b07,0x680066413b08,0x70006e413b09,0x780076413b0a,0x8a0087423b0b,0x92008f423b0c,0x990096423b0d,0xa1009d423b0e,0xa900a5433b0e,0xb100ac433b0f,0xb800b3433b10,0xbf00b9433b11,0xcd00c7443b12,0xd500cd443b13,0xe200da453c14,0xea00e1453c15,0xf000e7453b16,0xf600ed463c16,0xfd00f3463c17,0x10400f9463c18,0x10900fe473c18,0x1100104473c19,0x117010a473c1a,0x1230115483c1b,0x12a011b483c1c,0x1350125493c1d,0x140012f4a3c1e,0x14701354a3c1f,0x152013e4b3c20,0x15901444b3c21,0x15d01474c3c21,0x164014d4c3c22,0x16e01564d3c23,0x175015b4d3c24,0x178015f4e3c24]
  | 21 => #[0x17f01644e3c25,0x18a016d4f3c26,0x1cd01a3553d2d,0x1d301a7553d2e,0x1e001b1573d2f,0x1e701b6573d30,0x1e901b8583d30,0x1f001bc583d31,0x1fa01c3593d32,0x1fc01c55a3d32,0x20301ca5a3d33,0x20c01d05b3d34,0x20f01d25c3d34,0x21601d65c3d35,0x21801d85d3d35,0x21f01dc5d3d36,0x22101de5e3d36,0x22801e25e3d37,0x22b01e45f3d37,0x23101e85f3d38,0x23401ea603d38,0x23d01ef613d39,0x24801f6633d3a,0x27d02146b3e3f,0x27f02156c3e3f,0x27802136c3e3e,0x27202106c3e3d,0x270020f6b3e3d,0x10200fb4c3d13,0xeb00e54a3d11,0xd300ce483d0f,0xcd00c9483d0e,0xb300af463d0c,0xac00a9463d0b,0x9e009c453d0a,0x980096453d09,0x890087443d08,0x820081443d07,0x710070433d06,0x6b006b433d05,0x5e005e423d05,0x580058423d04,0x410040413d03,0x3a003a413d02,0x100010403d01,0x403d00,0x3e3d01,0x3e3d02,0x3d3d04,0x3d3d05,0x3c3d07,0x3b3d07,0xb700aa363c1b,0xcc00bd363c1d,0xe000d0363c1f,0xea00d8363c20,0xf300e1363c21,0xfd00e9363c22,0x10600f1363c23,0x10f00f9363c24,0x1180101363c25,0x1210109363c26,0x12a0110363c27,0x1330118363c28]
  | 22 => #[0x1410124373c29,0x14a012b373c2a,0x1520132373c2b,0x15b0139373c2c,0x15f013d383c2c,0x17c0155393c2f,0x1af017c3c3b34,0x1b701813c3b35,0x1ba01853d3b35,0x1c2018a3d3b36,0x1c6018d3e3b36,0x1ce01933e3b37,0x1d9019b3f3b38,0x1e401a3403b39,0x1e701a5413b39,0x1ee01aa413b3a,0x1f101ad423b3a,0x1f901b1423b3b,0x1fc01b4433b3b,0x1fe01b6443b3b,0x20601bb443b3c,0x20901bd453b3c,0x21001c1453b3d,0x21101c1463a3d,0x21401c3473a3d,0x21701c5483a3d,0x21e01c9483a3e,0x22101cb493a3e,0x22301cd4a3a3e,0x22601cf4b3a3e,0x22d01d34b3a3f,0x22f01d54c3a3f,0x23201d74d3a3f,0x23401d94e3a3f,0x23701db4f3a3f,0x23901dd503a3f,0x23a01db51393f,0x23c01dd52393f,0x23f01df53393f,0x23801dc53393e,0x23a01dd54393e,0x23d01df55393e,0x23601dc55393d,0x23801de56393d,0x23401dc57393c,0x22f01db58393b,0x22701d458383a,0x22901d659383a,0x22201d3593839,0x21c01cf593838,0x21e01d15a3838,0x21801ce5a3837,0x21101ca5a3836,0x20a01c75a3835,0x20401c35a3834,0x1fd01bf5a3833,0x1f501b95a3732,0x1f601bb5a3832,0x1ef01b55a3731,0x1e801b15a3730,0x1e201ad5a372f,0x1db01a95a372e,0x1d201a359372d,0x1cc019f59372c]
  | 23 => #[0x1c5019a59372b,0x1bf019659372a,0x1b6018f583729,0x1af018b583728,0x1a90186583727,0x1a80185583627,0x19f017e573626,0x1990179573625,0x18f0172563624,0x189016d563623,0x1800165553622,0x1790161553621,0x173015c553620,0x1700159543620,0x16a015454361f,0x160014c53361e,0x15a014753361d,0x150013e52361c,0x149013952351b,0x14a013a52361b,0x140013151361a,0x13a012b513519,0x12f0122503518,0x12501194f3517,0x11f01144f3516,0x115010a4e3515,0x10f01064e3514,0x10a01014d3514,0x10400fc4d3513,0xfe00f74d3512,0xf900f24c3512,0xf300ed4c3511,0xee00e74b3511,0xe800e24b3510,0xdd00d74a350f,0xdc00d74a340f,0xd700d24a350e,0xcb00c749350d,0xbe00bb48340c,0xb900b648340b,0xac00a947340a,0x9f009c463409,0x990097463408,0x90008e453408,0x8b0089453407,0x7b007a443406,0x6a006a433405,0x650065433404,0x520051423403,0x3a003a413402,0x380038413401,0x380038413301,0x403300,0x3f3300,0x3e3301,0x3d3301,0x3d3302,0x3c3303,0x3b3304,0x3b3305,0x3a3305,0x3a3306,0x393307,0x393308]
  | 24 => #[0x383308,0x383309,0x37330a,0x36320b,0x36320c,0x35320c,0x35320d,0x34320d,0x34320e,0x33320f,0x333210,0x323210,0x323211,0x313212,0x303213,0x303214,0x2f3214,0x2f3215,0x2e3115,0x2e3116,0x2d3117,0x2c3118,0x2c3119,0x2b3119,0x2b311a,0x2a311b,0x2a311c,0x29311c,0x1000129311d,0x5000328311e,0x8000527311f,0x27301f,0x3d002d273120,0x450035263121,0x410030263021,0x5c0049263022,0x4a0038253022,0x63004f253023,0x6a0055243024,0x7d0067243025,0x84006c233026,0x95007b233027,0x8a0071223027,0x9a0080223028,0x98007d222f28,0xaa008e223029,0xa00085213029,0xad008f212f2a,0xbb009c212f2b,0xc100a0202f2c,0xce00ab202f2d,0xc600a41f2f2d,0xd300af1f2f2e,0xe000ba1f2f2f,0xe500be1e2f30,0xe300bb1e2e30,0xf200c81e2f31,0xef00c51e2e31,0xfb00cf1e2e32,0x10600d81e2e33,0x10c00dc1d2e34,0x11700e51d2e35,0x12200ed1d2e36,0x11f00ea1d2d36]
  | 25 => #[0x12d00f61d2e37,0x12a00f21d2d37,0x13400fa1d2d38,0x13f01021d2d39,0x149010a1d2d3a,0x14e010e1e2d3a,0x15801151e2d3b,0x15501121e2c3b,0x15f01191e2c3c,0x163011d1f2c3c,0x16d01231f2c3d,0x1710127202c3d,0x17b012e202c3e,0x17c012e212b3e,0x1800131222b3e,0x1890137222b3f,0x18e013a232b3f,0x191013e242b3f,0x18f013a242a3f,0x193013d252a3f,0x1970140262a3f,0x19b0144272a3f,0x19e0147282a3f,0x1a2014a292a3f,0x1a0014629293f,0x19b01442a293e,0x19f01472b293e,0x1a3014a2c293e,0x19e01492d293d,0x1a001482e283d,0x1a2014c2e293d,0x19b01462f283c,0x19f014930283c,0x1a3014c31283c,0x19b014831283b,0x19f014b32283b,0x19b014a33283a,0x19c014934273a,0x1940144342739,0x1980148352739,0x1900143352738,0x1940146362738,0x1900145372737,0x1890141372736,0x18d0144382736,0x18b0140382636,0x187013f392635,0x180013b392634,0x184013e3a2634,0x17c013a3a2633,0x180013d3b2633,0x17901393b2632,0x17d013c3c2632,0x17601383c2631,0x17401343c2531,0x17a013b3d2631,0x17301373d2630,0x169012f3d252f,0x16e01333e252f,0x166012e3e252e,0x16b01323f252e,0x164012e3f252d,0x15d01293f252c,0x161012d40252c]
  | 26 => #[0x158012640242b,0x15a012840252b,0x153012440252a,0x155012541242a,0x14e0120412429,0x147011b412428,0x145011b422427,0x13e0116422426,0x1370111422425,0x13b0115432425,0x1340110432424,0x12e010c432423,0x12c0109432323,0x1250105432322,0x11f0100432321,0x1230104442321,0x11d00ff442320,0x11600fb44231f,0x10f00f644231e,0x10900f144231d,0x10200ec44231c,0x10100ea44221c,0xfa00e544221b,0xf400e044221a,0xed00db442219,0xe700d6442218,0xe000d0442217,0xda00cb442216,0xd300c6442215,0xcc00bf442114,0xc500ba442113,0xbf00b5442112,0xb900af442111,0xb200aa442110,0xac00a544210f,0xa6009f44210e,0x9e009743210e,0x97009243210d,0x90008b43200c,0x8a008643200b,0x84008043200a,0x7e007b432009,0x6d006a422008,0x660064422007,0x60005f422006,0x5b0059422005,0x440043412004,0x440043411f04,0x3e003e411f03,0x190019401f02,0xe000e401f01,0x401f00,0x3f1f00,0x3e1f01,0x3e1f02,0x3e1e02,0x3d1e03,0x3d1e04,0x3c1e05,0x3c1e06,0x3c1e07,0x3b1e07,0x3b1e08,0x3a1e09]
  | 27 => #[0x3a1e0a,0x391d0a,0x391d0b,0x391d0c,0x381d0d,0x371d0e,0x371d0f,0x361d0f,0x361d10,0x361d11,0x351d11,0x351d12,0x341c12,0x341c13,0x331c14,0x331c15,0x321c15,0x321c16,0x311c17,0x301c18,0x301c19,0x2f1c1a,0x2f1b1a,0x2e1b1b,0x2e1b1c,0x2d1b1c,0x2c1b1d,0x2c1b1e,0x2b1b1f,0x2a1b20,0x291b21,0x291a21,0x281a22,0x2c0016281a23,0x271a23,0x32001a271a24,0x261a24,0x38001e261a25,0xc0002251a25,0x34001a251926,0x1d000a241a26,0x440027241a27,0x410023231928,0x5a0037231929,0x470027221929,0x4d002c21192a,0x64003e21192b,0x53003020192b,0x69004120192c,0x51002c1f182c,0x67003e1f182d,0x5700301e182d,0x6c00411e182e,0x7200441d182f,0x6300381c182f,0x7700481c1830,0x69003c1b1830,0x7d004b1b1831,0x7000401a1831,0x6700381a1731,0x7a00471a1732,0x80004b191733,0x86004e181734,0x790044171734]
  | 28 => #[0x8b0051171735,0x910055161736,0x89004d161636,0x990059161637,0x8e0050151637,0x9e005c151638,0x940053141638,0xa3005e141639,0x9b0057141539,0x9a0057131639,0xa1005913153a,0xaf006313153b,0xa6005c12153b,0xb4006612153c,0xac005e12143c,0xa3005711143c,0xb1006011143d,0xa8005910143d,0xbb006310133f,0xb1005a10123f,0xa7005110113f,0x98004710113e,0x8c003d10103e,0x97004511103e,0x87003b11103d,0x92004212103d,0x74002e120f3c,0x810036130f3c,0x7c0034140f3b,0x7a0031150e3b,0x87003c150f3b,0x770031150f3a,0x75002f160e3a,0x630024160e39,0x71002d170e39,0x6d002b180e38,0x59001f180e37,0x58001e190d37,0x53001c1a0d36,0x6400261b0d36,0x4f001a1b0d35,0x6000241c0d35,0x4a00181c0d34,0x5c00231d0d34,0x4600161d0d33,0x4700161e0c33,0x2700071e0c32,0x2100051f0c31,0x400013200c31,0x1b0004200c30,0x3d0012210c30,0x210b2f,0x1b0004220b2f,0x170003230b2e,0x230b2d,0x140002240b2d,0x240b2c,0x110001250b2c,0x250b2b,0x100001260b2b,0x260b2a,0x270a2a,0x270a29,0x280a29]
  | 29 => #[0x280a28,0x290a27,0x290a26,0x2a0a26,0x2a0925,0x2b0a25,0x2b0a24,0x2c0924,0x2c0923,0x2d0923,0x2d0922,0x2e0921,0x2e0920,0x2f0920,0x2f091f,0x30081f,0x30081e,0x31081d,0x31081c,0x32081c,0x32081b,0x33081a,0x340819,0x340818,0x340817,0x350717,0x360716,0x360715,0x370714,0x370713,0x380712,0x380612,0x380611,0x390611,0x390610,0x39060f,0x3a060f,0x3a060e,0x3a060d,0x3b060c,0x3b060b,0x3b060a,0x3c050a,0x3c0509,0x3c0508,0x3d0508,0x3d0507,0x3d0506,0x3e0505,0x3e0404,0x3e0403,0x3e0402,0x3f0402,0x3f0401,0x3f0400,0x400400,0xa0009400401,0x110010400302,0x180015400303,0x1e001a400304,0x25001e400305,0x2b0022400306,0x460038410307,0x440038410207]
  | 30 => #[0x4a0038410308,0x4f0038410309,0x4f003841020a,0x53003841020b,0x57003841020c,0x5b003841020d,0x5f003841020e,0x63003841020f,0x5a003841010f,0x5d0038410110,0x53000e400111,0x56000e400112,0x5a000e400113,0x5e000e400114,0x400015,0x61000e400115,0x64000e400116,0x400017,0x3f0017,0x3f0018,0x3f0019,0x3f001a,0x3f001b,0x3e001c,0x3e001d,0x3e001e,0x3d001e,0x3d001f,0x3d0020,0x3c0021,0x3c0022,0x3b0023,0x3b0024,0x3b0025,0x3a0025,0x3a0026,0x3a0027,0x390027,0x300133,0x2f0134,0x2e0134,0x2e0135,0x2d0136,0x2c0137,0x2b0137,0x3700042b0237,0x4400062b0238,0x2f00032a0238,0x3e00052a0239,0x270002290239,0x1c000128023a,0x63000f28033a,0x55000c27033a,0x9000027023b,0x52000b26033b,0x4f000a25033c,0x3d000624033c,0x22000223033c,0x5f001023043c,0x6b001323043d,0x5e000f22043d,0x4f000b21043d,0x5d000f21043e,0x4d000a20043e]
  | 31 => #[0x3a00061f043e,0x6700141f053e,0x6700141e053f,0x59000f1d053f,0x79001d1d063f,0x6d00181c063f,0x6000131b063f,0x50000e1a063f,0x70001b1a073f,0x62001619073f,0x53001018073f,0x3d000918073e,0x60001718083e,0x4f001017083e,0x36000817083d,0x59001617093d,0x42000d17093c,0x26000416093c,0x16093b,0x310008160a3b,0x160a3a,0x16093a,0x170a39,0x160a39,0x170a38,0x170b37,0x170b36,0x180b36,0x180b35,0x180b34,0x190b33,0x190c33,0x190c32,0x1a0c31,0x1a0c30,0x1b0d30,0x1b0d2f,0x1c0d2e,0x1c0d2d,0x1d0d2d,0x1d0d2c,0x1e0d2c,0x1e0d2b,0x1f0d2a,0x1f0e2a,0x1f0e29,0x200e29,0x200e28,0x210e27,0x220e26,0x230f25,0x230e24,0x240f24,0x240f23,0x250f22,0x250f21,0x260f21,0x270f20,0x270f1f,0x27101f,0x28101e,0x29101d,0x29101c,0x2a101c]
  | 32 => #[0x2a101b,0x2b101a,0x2b1019,0x2c1019,0x2c1018,0x2d1117,0x2e1116,0x2e1115,0x2f1115,0x2f1114,0x301114,0x301113,0x311112,0x311212,0x321211,0x321110,0x331210,0x33120f,0x34120e,0x34120d,0x35120d,0x35120c,0x36120c,0x36120b,0x37130a,0x381309,0x381308,0x391308,0x391307,0x3a1306,0x3a1305,0x3b1305,0x3b1304,0x3c1303,0x3d1303,0x3d1402,0x3d1401,0x3e1401,0x3f1400,0x401400,0xd000d401401,0x380038411401,0x380038411402,0x4f004f421403,0x530052421404,0x620061431504,0x660064431505,0x760074441506,0x7a0078441507,0x890085451508,0x960092461509,0x9b009546150a,0x9b009646160a,0xa800a147160b,0xac00a447150c,0xb400ac48160c,0xb800b048160d,0xbd00b348160e,0xc800bd49160f,0xd300c64a1610,0xd800c94a1611,0xde00ce4a1712,0xe400d34b1712,0xe800d74b1713]
  | 33 => #[0xf300df4c1714,0xf700e24c1715,0x10100e94d1716,0x10600ec4d1717,0x10b00ef4d1718,0x11000f34e1718,0x11500f54e1719,0x11600f84e1819,0x11b00fb4e181a,0x12501014f181b,0x12a01034f181c,0x12f01064f181d,0x133010950181d,0x138010b50181e,0x13d010d50181f,0x142010f501820,0x1460112511820,0x14d0118511921,0x152011a511922,0x157011c511923,0x1600120521924,0x1650121521925,0x16c0128521a26,0x1700124521927,0x1720129521a27,0x177012b521a28,0x17c012c521a29,0x185012f531a2a,0x18a0130531a2b,0x18c0136531b2b,0x1920138531b2c,0x1970139531b2d,0x19d013a531b2e,0x1a2013b531b2f,0x19f0139521b2f,0x1a4013a521b30,0x1aa013b521b31,0x1ac0142521c31,0x1b20143521c32,0x1b80144521c33,0x1bd0145521c34,0x1ba0144511c34,0x1c00145511c35,0x1c8014c511d36,0x1cb014c501d37,0x1d1014d501d38,0x1ce014c4f1d38,0x1d4014d4f1d39,0x1d1014c4e1d39,0x1da01544e1e3a,0x1d701524d1e3a,0x1dd01534d1e3b,0x1da01524c1e3b,0x1e001534c1e3c,0x1dd01524b1e3c,0x1e001594b1f3c,0x1e6015a4b1f3d,0x1e301594a1f3d,0x1e70159491f3e,0x1e40158481f3e,0x1e10156471f3e,0x1e4015d47203e,0x1eb015e47203f,0x1e8015d46203f]
  | 34 => #[0x1e5015c45203f,0x1e2015a44203f,0x1e0015943203f,0x1e2015f43213f,0x1e0015d42213f,0x1dd015c41213f,0x1da015a40213f,0x1d701583f213f,0x1da015e3f223f,0x1d6015c3e223f,0x1cc01573d223e,0x1c901553c223e,0x1c601533b223e,0x1bb014e3a223d,0x1be01533a233d,0x1ba015139233d,0x1b0014b38233c,0x1ac014837233c,0x1a5014537233b,0x1a1014236233b,0x1a4014636243b,0x198014035243a,0x191013c352439,0x18d0139342439,0x1850134342438,0x1810131332438,0x17c0131332537,0x16e0125322436,0x1700128322536,0x1640120312535,0x15c011b312534,0x14f0111302533,0x1510115302633,0x147010c302532,0x149010f302632,0x1400109302631,0x13300ff2f2630,0x12a00f82f262f,0x12100f22f262e,0x11900eb2f262d,0x11200e72f272c,0x10800e02f272b,0x10300db2e272b,0xf900d32e272a,0xff00d92f272a,0xf600d12f2729,0xef00cc2e2729,0xe600c42e2728,0xec00ca2f2728,0xe200c22f2727,0xd100b32e2726,0xda00bc2f2826,0xd000b32f2825,0xc500aa2f2824,0xba00a12f2823,0xaf00972f2822,0xa3008c2f2821,0x9600812f2820,0xa0008b302820,0x93008030281f,0x95008230291f,0x88007630291e,0x78006730281d,0x7a006930291d]
  | 35 => #[0x77006731291c,0x68005931291b,0x56004831291a,0x540047322919,0x3e0032322918,0x1b0012322917,0x3d0032332917,0x1a0011332916,0x332a15,0x342a14,0x342a13,0x342a12,0x352a11,0x352a10,0x362a0f,0x362a0e,0x372a0d,0x372b0d,0x372b0c,0x382a0b,0x382b0b,0x382b0a,0x392b09,0x392b08,0x3a2b08,0x3a2b07,0x3b2b07,0x3b2b06,0x3b2b05,0x3c2b05,0x3c2b04,0x3d2b03,0x3d2c03,0x3d2c02,0x3e2c01,0x3e2c00,0x3f2c00,0x402c00,0xf000f402c01,0x390039412c02,0x3f003f412c03,0x510051422c03,0x570056422c04,0x6a0069432c05,0x7a0079442c06,0x7a0079442d06,0x8a0088452d07,0x8f008d452d08,0x9d009b462d09,0xa300a0462d0a,0xb000ac472d0b,0xb700b4482d0b,0xbd00b8482d0c,0xc200bd482d0d,0xce00c9492d0e,0xda00d44a2d0f,0xda00d44a2e0f,0xe600df4b2e10,0xeb00e34b2d11,0xf100e94c2e11,0xf600ee4c2e12,0x10100f84d2e13,0x10c01014e2e14,0x11101064e2e15]
  | 36 => #[0x116010a4f2e15,0x11c010f4f2e16,0x1200113502e16,0x1260118502e17,0x1300121512e18,0x1350125512e19,0x140012f522f1a,0x1440133532f1a,0x1490136532e1b,0x14a0137532f1b,0x153013f542f1c,0x1590143542f1d,0x162014b552f1e,0x16c0153562f1f,0x175015a572f20,0x17e0162582f21,0x1840166582f22,0x18d016d592f23,0x18e016e593023,0x19701755a3024,0x19601745a2f24,0x19d01795a3025,0x1a601805b3026,0x1af01865c3027,0x1b8018d5d3028,0x1be01905d3029,0x1c101935e3029,0x1c701965e302a,0x1ca01995f302a,0x1d0019c5f302b,0x1d901a460312c,0x1de01a560302d,0x1e201aa61312d,0x1e801ad61312e,0x1f101b262312f,0x1f701b5623130,0x1fa01b7633130,0x20001ba633131,0x20801bf643132,0x20e01c1643133,0x21101c3653133,0x21701c6653134,0x21801c9653234,0x21e01cb653235,0x22101cd663235,0x22701d0663236,0x22d01d2663237,0x22f01d3673237,0x23501d6673238,0x23b01d8673239,0x23e01d9683239,0x23f01dd683339,0x24601df68333a,0x24c01e168333b,0x25201e368333c,0x25801e468333d,0x25e01e668333e,0x26001ea68343e,0x25e01e967343e,0x26401eb67343f,0x26201ea66343f,0x26401ee66353f,0x26001e865343f,0x26101ec65353f]
  | 37 => #[0x25f01eb64353f,0x25d01ea63353f,0x25701e863353e,0x25401e662353e,0x25201e561353e,0x25401e961363e,0x25001e460353e,0x24b01e560363d,0x24901e35f363d,0x24601e25e363d,0x24001df5e363c,0x23d01dd5d363c,0x23401d95c363b,0x23201d75b363b,0x22b01d45b363a,0x22901d25a363a,0x22001cd593639,0x22101d0593739,0x21801cb583738,0x21501c9573738,0x20e01c5573737,0x20c01c3563737,0x20501bf563736,0x20201bd553736,0x1f901b7543735,0x1ef01b1533734,0x1e601aa523733,0x1dc01a4513732,0x1dd01a6513832,0x1d4019f503831,0x1cc0198503730,0x1ca01984f3830,0x1c301934f382f,0x1c001904e382f,0x1b9018c4e382e,0x1b601894d382e,0x1af01844d382d,0x1ac01814c382d,0x1a5017c4c382c,0x19b01744b382b,0x194016f4b382a,0x18901674a3829,0x1860163493829,0x17f015e493828,0x1780159493827,0x1740155483827,0x16d0150483826,0x1620147473825,0x15b0141473824,0x15c0142473924,0x158013f463924,0x1510139463923,0x14a0133463922,0x13e0129453921,0x1370123453920,0x133011f443920,0x12b011944391f,0x124011244391e,0x118010843391d,0x111010143391c,0x10900fb43391b,0x10400f642391b,0xfc00ef42391a,0xf500e9423919]
  | 38 => #[0xed00e2423918,0xe800dc413918,0xe000d5413917,0xd800ce413916,0xd100c8413a15,0xc900c1413a14,0xb900b2403913,0xba00b3403a13,0xb200ab403a12,0xa900a3403a11,0xa1009b403a10,0x980093403a0f,0x8500813f3a0e,0x7c00783f3a0d,0x72006f3f3a0c,0x6800653f3a0b,0x5e005b3f3a0a,0x5300513f3a09,0x4800463f3a08,0x3b003a3f3a07,0x2d002c3f3a06,0x1b001a3f3a05,0x3f3a04,0x3f3a03,0x3f3a02,0x3f3a01,0x570056413a06,0x820080423a0a,0xa1009e433a0d,0xbf00b9443a10,0xc600c0443a11,0xd300cc453a12,0xda00d3453a13,0xe800df463b14,0xef00e6463b15,0xf500eb463a16,0x10200f7473b17,0x10e0102483b18,0x1150108483b19,0x1200113493b1a,0x1270118493b1b,0x12e011e493b1c,0x13901284a3b1d,0x14401324b3b1e,0x14b01384b3b1f,0x15501414c3b20,0x160014a4d3b21,0x167014f4d3b22,0x16a01534e3b22,0x17101584e3b23,0x17b01614f3b24,0x185016a503b25,0x18c016f503b26,0x18f0172513b26,0x1960177513b27,0x1970178513c27,0x1a10180523c28,0x1a70184523b29,0x1ab0188533c29,0x1b50190543c2a,0x1bb0195543c2b,0x1c5019c553c2c,0x1cf01a4563c2d,0x1d801ab573c2e]
  | 39 => #[0x1e201b2583c2f,0x1eb01b9593c30,0x1f401bf5a3c31,0x1fe01c65b3c32,0x20401ca5b3c33,0x20701cc5c3c33,0x21001d25d3c34,0x21a01d85e3c35,0x22301de5f3c36,0x22501e0603c36,0x22c01e4603c37,0x23501e9613c38,0x23701eb623c38,0x23e01ee623c39,0x24001f0633c39,0x24b01f8643d3a,0x24901f5643c3a,0x25401fd653d3b,0x25201fa653c3b,0x25f0203673d3c,0x2680207683d3d,0x26a0209693d3d,0x27f02136d3d3f,0x27902116d3d3e,0x22d01eb653e35,0x21501dc633e32,0x20c01d6623e31,0x20301cf613e30,0x1fa01c9603e2f,0x1e101b75e3e2c,0x1d801b05d3e2b,0x1ce01a95c3e2a,0x1c501a25b3e29,0x1bc019a5a3e28,0x1a20186583e25,0x199017e573e24,0x18f0176563e23,0x17f0169553e21,0x1750161543e20,0x16b0158533e1f,0x161014f523e1e,0x15b014a523e1d,0x1510141513e1c,0x13c012f4f3e1a,0x12b01204e3e18,0x10400fc4b3e14,0xf200eb4a3e12,0xe600e0493e11,0xc700c2473e0e,0x8f008d443e09,0x780077433e07,0x3e3d03,0x3b3d09,0x3b3d0a,0x3a3d0c,0x1d001a3a3d0d,0x4a0046393d10,0x5b0055383d12,0x6a0064383d13,0x780071383d14,0x85007d383d15,0x910089383d16,0x9f0095373d18,0xaa009f373d19]
  | 40 => #[0xb500a9373d1a,0xc000b3373d1b,0xca00bd373d1c,0xd400c6373d1d,0xde00cf373d1e,0xe800d7373d1f,0xf100e0373d20,0xfb00e8373d21,0x10400f0373d22,0x10d00f8373d23,0x1160100373d24,0x11f0108373d25,0x12d0114383d26,0x136011c383d27,0x13e0123383d28,0x147012a383d29,0x1540135393d2a,0x15c013c393d2b,0x1650143393d2c,0x16901473a3d2c,0x170014c3a3c2d,0x171014d3a3d2d,0x17901543a3d2e,0x17801523a3c2e,0x17c01563b3c2e,0x186015e3b3d2f,0x18e01643b3d30,0x18c01633b3c30,0x19001663c3c30,0x198016c3c3c31,0x1a001723c3c32,0x1a401763d3c32,0x1ac017b3d3c33,0x1b801843e3c34,0x1bf018a3e3c35,0x1c3018d3f3c35,0x1cb01923f3c36,0x1ce0196403c36,0x1d6019b403c37,0x1d9019d413c37,0x1e101a3413c38,0x1e301a5423c38,0x1eb01aa423c39,0x1ee01ad433c39,0x1f801b4443c3a,0x20301bb453c3b,0x20501bd463c3b,0x20d01c2463c3c,0x21001c4473c3c,0x21a01ca483c3d,0x21b01ca493b3d,0x21c01cd493c3d,0x21d01cc4a3b3d,0x22a01d44c3b3e,0x22c01d64d3b3e,0x24201e5533b3f,0x24401e7543b3f,0x24301e4543a3f,0x24501e6553a3f,0x24101e4563a3e,0x24301e6573a3e,0x23e01e4583a3d,0x24101e6593a3d,0x23a01e3593a3c]
  | 41 => #[0x23501e15a3a3b,0x22f01de5a3a3a,0x23101e05b3a3a,0x22901d95b3939,0x22a01dc5b3a39,0x22201d65b3938,0x21b01d25b3937,0x21e01d45c3937,0x21701d15c3936,0x21101cd5c3935,0x20a01ca5c3934,0x20401c65c3933,0x1fd01c25c3932,0x1fa01c05b3932,0x1f401bc5b3931,0x1ed01b85b3930,0x1e701b45b392f,0x1e601b25b382f,0x1df01ae5b382e,0x1d901aa5b382d,0x1d601a75a382d,0x1d001a35a382c,0x1c9019f5a382b,0x1c3019b5a382a,0x1ba0194593829,0x1b3018f593828,0x1a40183583826,0x19e017f583825,0x1940177573824,0x185016b563822,0x17e0166563821,0x164015054371e,0x155014353371c,0x145013652371a,0x1350128513718,0x12b011f503717,0x10f01064e3614,0xc600c249360c,0x860085453506,0x2d3318,0x33002529331e,0x3c002d28331f,0x38002928321f,0x5c004a273221,0x7d0068253224,0x8e0078253225,0x94007c243226,0xa9008f233228,0xa6008c233128,0xba009d22312a,0xcd00ad21312c,0xda00b821312d,0xdf00bc20312e,0xec00c620312f,0xf700d0203130,0xf500cd203030,0xfd00d41f3131,0xfa00d11f3031,0x10600da1f3032,0x11100e41f3033,0x11c00ec1f3034,0x12700f51f3035,0x13100fd1f3036,0x12f00fa1f2f36]
  | 42 => #[0x13c01051f3037,0x13901021f2f37,0x144010a1f2f38,0x14e01121f2f39,0x15801191f2f3a,0x1660124202f3b,0x1630121202e3b,0x16f012b202f3c,0x16d0128202e3c,0x171012b212e3c,0x17b0132212e3d,0x17f0136222e3d,0x188013c222e3e,0x18c013f232e3e,0x18a013c232d3e,0x18e013f242d3e,0x19e014c262d3f,0x1a2014f272d3f,0x1ab01552a2c3f,0x1af01582b2c3f,0x1b2015b2c2c3f,0x1aa01562c2c3e,0x1ae01592d2c3e,0x1ab01552d2b3e,0x1af01582e2b3e,0x1b3015b2f2b3e,0x1ab01562f2b3d,0x1ae0159302b3d,0x1b2015c312b3d,0x1aa0158312b3c,0x1ab0157322a3c,0x1ae015b322b3c,0x1af015a332a3c,0x1a70155332a3b,0x1ab0158342a3b,0x1ae015b352a3b,0x1a70157352a3a,0x1aa015a362a3a,0x1a60158372a39,0x1a00154382938,0x19c0152392937,0x19901513a2936,0x19c01543b2936,0x19501503b2935,0x191014f3c2934,0x190014b3c2834,0x18e014d3d2933,0x18c014a3d2833,0x18501463d2832,0x18901493e2832,0x18201453e2831,0x18501483f2831,0x17e01443f2830,0x177013f3f282f,0x17b014340282f,0x174013e40282e,0x16f013a41272d,0x168013641272c,0x165013442272b,0x15e013042272a,0x15b012f432729,0x154012a432728,0x14c0123432627,0x1490122442626]
  | 43 => #[0x142011d442625,0x13b0119442624,0x1350114442623,0x12e010f442622,0x1320113452622,0x12c010e452621,0x12a010c452521,0x1250109452620,0x11e010445261f,0x11d010345251f,0x11600fe45251e,0x11000f945251d,0x10900f445251c,0x10300ee45251b,0xfc00e945251a,0xf500e3452419,0xf600e4452519,0xef00df452518,0xe800d8452417,0xe100d3452416,0xdb00ce452415,0xd400c9452414,0xce00c3452413,0xc800be452412,0xc200b9452411,0xbb00b3452410,0xa1009b44230d,0x9b009644230c,0x790077432308,0x3c2104,0x3a2008,0x38200c,0x37200d,0x331f13,0x311f16,0x301f17,0x301e17,0x2f1e18,0x2f1e19,0x2e1e1a,0x2d1e1b,0x2c1e1c,0x2b1e1e,0x2a1e1f,0x2a1d1f,0x291d20,0x281d21,0x261d23,0xc0002241d25,0x3e0023231c27,0x450028221c28,0x4c002d211c29,0x520032201c2a,0x5900371f1c2b,0x6e00481f1c2c,0x74004a1d1b2e,0x6c00421b1b2f,0x840053191a32,0x8a0056181a33,0xbe006712133e,0xba006513133d,0xac005a14123c,0xa7005616113b,0xb0005f16123b]
  | 44 => #[0xa3005616123a,0xa3005417113a,0x9f0053181139,0x9b0051191138,0x97004f1a1137,0x8d00461a1037,0x98004e1b1037,0x94004c1c1036,0x90004b1d1035,0x8d004a1e1034,0x7e00401e1033,0x8000401f0f33,0x7d003f200f32,0x7a003e210f31,0x77003d220f30,0x5b0028220e2f,0x75003c230f2f,0x680032240e2e,0x660032250e2d,0x640031260e2c,0x620031270e2b,0x500025270e2a,0x560028280d2a,0x550028290d29,0x41001b290d28,0x5500292a0d28,0x41001b2a0d27,0x41001c2b0d26,0x42001e2c0d25,0x42001f2d0d24,0x3700172e0c23,0x1500042e0c22,0x1c00072f0c21,0x22000b300c20,0x300c1f,0x120003310b1f,0x310b1e,0x320b1d,0x330b1c,0x330b1b,0x340b1a,0x350b18,0x350b17,0x360a17,0x370a15,0x380a13,0x3a0910,0x3b090d,0x3c090b,0x3c090a,0x3e0806,0x3f0802,0x370030400607,0x3d0035400608,0x440039400609,0x4a003d40060a,0x47003840050a,0x4d003b40050b,0x53003d40050c,0x59003f40050d,0x5f004140050e,0x64004240050f,0x60003840040f,0x660038400410]
  | 45 => #[0x6800363f0413,0x6e00373f0414,0x7300373f0415,0x7800383f0416,0x7e00383f0417,0x6a00283e0317,0x6f00293e0318,0x7400293e0319,0x7a002a3e031a,0x7300283d031b,0x7900283d031c,0x6b001b3d021c,0x7e00293d031d,0x7900273c031e,0x6900193c021e,0x6e001a3c021f,0x6700183b0220,0x6d00183b0221,0x7200193b0222,0x6600163a0222,0x6c00173a0223,0x4a00093a0123,0x400007390124,0x470008390125,0x3c0006380126,0x430007380127,0x2f0003370127,0x370028,0x390005370128,0x2c0003360129,0x360029,0x36002a,0x35002a,0x35002b,0x34002c,0x33002d,0x33002e,0x32002e,0x32002f,0x31002f,0x310030,0x300031,0x2f0032,0x2e0033,0x2d0034,0x2c0034,0x2c0035,0x2b0035,0x2b0036,0x2a0036,0x2a0037,0x290037,0x290038,0x280038,0x280039,0x270039,0x260039,0x26003a,0x25003a,0x24003b,0x23003b,0x22003c,0x21003c,0x20013d]
  | 46 => #[0x20003d,0x1f013d,0x1e013e,0x1d013e,0x1d023e,0x1b023f,0x1a023f,0x19033f,0x18033f,0x17043f,0x16043f,0x16043e,0x16053e,0x15053d,0x15063d,0x15063c,0x15063b,0x15063a,0x15073a,0x150739,0x160738,0x160837,0x160836,0x170835,0x180833,0x180933,0x190931,0x3c1004,0x530052421204,0x6a0067431206,0x8c0087451209,0xc000b248130f,0xcb00bc491310,0xd000be491311,0xea00d34b1414,0xf900dd4c1416,0xfe00df4c1417,0x10d00e74d1419,0x10e00eb4d1519,0x11c00f34e151b,0x12100f44e151c,0x12f00fb4f151e,0x13601014f161f,0x13b01034f1620,0x13d0100501520,0x1440107501621,0x1490108501622,0x14e0109501623,0x153010a501624,0x15c010d511625,0x15e0113511725,0x1630114511726,0x1680115511727,0x16e0116511728,0x1730117511729,0x178011851172a,0x17d011851172b,0x17f012051182b,0x185012151182c,0x18a012151182d,0x18f012251182e,0x195012351182f,0x19a0123511830,0x1970122501830]
  | 47 => #[0x19c0123501831,0x19f012b501931,0x1a5012b501932,0x1aa012c501933,0x1ad012c4f1934,0x1b501344f1a35,0x1b2012c4f1935,0x1ba01354f1a36,0x1bd01344e1a37,0x1c301354e1a38,0x1c001344d1a38,0x1c3013c4d1b38,0x1c9013c4d1b39,0x1c6013b4c1b39,0x1cc013c4c1b3a,0x1c9013b4b1b3a,0x1cf013c4b1b3b,0x1cc013b4a1b3b,0x1d501434a1c3c,0x1d20142491c3c,0x1d50142481c3d,0x1d20141471c3d,0x1d50141461c3e,0x1d90148461d3e,0x1d60147451d3e,0x1d30145441d3e,0x1d90147441d3f,0x1d60145431d3f,0x1d40144421d3f,0x1ce01463f1e3f,0x1cb01453e1e3f,0x1ca01493d1f3f,0x1c701473c1f3f,0x1c401453b1f3f,0x1bd01433b1f3e,0x1b901413a1f3e,0x1b6013e391f3e,0x1b9014439203e,0x1b5014238203e,0x1ae013f38203d,0x1ab013d37203d,0x1a7013a36203d,0x19c013435203c,0x19f013935213c,0x194013334213b,0x190013033213b,0x189012d33213a,0x185012a32213a,0x17d0126322139,0x180012a322239,0x17c0127312239,0x1740122312238,0x168011a302237,0x1600116302236,0x15b01122f2236,0x153010d2f2235,0x15601112f2335,0x14e010c2f2334,0x14901082e2334,0x14101022e2333,0x13800fc2e2332,0x13000f62e2331,0x12a00f22d2331,0x12200ec2d2330]
  | 48 => #[0x12400ef2d2430,0x11b00e92d242f,0x11200e22d242e,0x10900db2d242d,0xff00d42d242c,0xf600cd2d242b,0xec00c52d242a,0xef00c82d252a,0xe500c02d2529,0xe200bd2d2429,0xda00b82d2528,0xd000af2d2527,0xc500a62d2526,0xba009d2d2525,0xae00932d2524,0xb7009b2e2524,0xae00942e2623,0x9f00872e2522,0xa200892e2622,0x95007e2e2621,0x8700722e2620,0x8400702f261f,0x7600632f261e,0x6500542f261d,0x63005330261c,0x50004130261b,0x3b002e30271a,0x39002d312719,0xc0004312718,0x312717,0x322716,0x322715,0x332714,0x332713,0x332813,0x342811,0x35280f,0x36280d,0x37280b,0x392908,0xaa00a7472b0a,0xc800c3492b0d,0xd400ce4a2b0e,0xdf00d94b2b0f,0xef00e74c2b11,0x10500fb4e2c13,0x1380127522c19,0x14c0139542d1b,0x15b0145552d1d,0x1860166592d22,0x19e01795b2e25,0x1dd01a3602f2d,0x1ec01ab612f2f,0x20301b7632f32,0x21101bd642f34,0x23001cd663038,0x23801d0673039,0x24001d667313a,0x24601d767313b,0x24c01d967313c,0x25201db67313d,0x25401df67323d,0x25801e066323e,0x25e01e166323f]
  | 49 => #[0x25701e162333f,0x25501df61333f,0x24f01dd61333e,0x24c01de5f343e,0x24901dd5e343e,0x24101d95d343d,0x23801d55c343c,0x23501d35b343c,0x23701d75b353c,0x22c01cf5a343b,0x22e01d25a353b,0x22b01d059353b,0x22501cd59353a,0x22201cc58353a,0x22001ca57353a,0x21901c6573539,0x21001c1563538,0x20d01bf553538,0x20401b9543537,0x1fd01b6543536,0x1fc01b6533636,0x1f101ae523535,0x1f201b0523635,0x1e901aa513634,0x1df01a3503633,0x1d5019c4f3632,0x1cb01954e3631,0x1c401914e3630,0x1c1018e4d3630,0x1ba018a4d362f,0x1b701874c362f,0x1b001824c362e,0x1a6017b4b362d,0x1a7017c4b372d,0x19d01744a372c,0x193016c49372b,0x18c016749372a,0x181015f483729,0x1770156473728,0x16f0150473727,0x168014b473726,0x1650147463726,0x15d0142463725,0x1520138453724,0x14b0132453723,0x1400129443722,0x1390124443821,0x1350120433821,0x12d0118433720,0x12e0119433820,0x126011343381f,0x11a010842381e,0x112010242381d,0x10b00fb42381c,0xfe00f041381b,0xf600e941381a,0xef00e2413819,0xe100d6403818,0xd900cf403817,0xd100c7403816,0xc900c0403815,0xc100b9403814,0xb000a93f3813,0xa800a13f3812]
  | 50 => #[0x9f00993f3811,0x9700913f3910,0x8e00893f390f,0x570056413b06,0x820080423b0a,0xa2009e433b0d,0xbf00ba443b10,0xc600c0443b11,0xd400cd453b12,0xdb00d3453b13,0xe800e0463c14,0xef00e6463c15,0x10200f8473c17,0x10e0103483c18,0x1150109483c19,0x1210113493c1a,0x1280119493c1b,0x12e011f493c1c,0x13a01294a3c1d,0x14501334b3c1e,0x14b01384b3c1f,0x15601424c3c20,0x161014b4d3c21,0x16701514d3c22,0x16b01544e3c22,0x17201594e3c23,0x17c01624f3c24,0x186016b503c25,0x18d0170503c26,0x1900173513c26,0x1d001a5563d2d,0x1d901ac573d2e,0x1e301b4583d2f,0x1ec01ba593d30,0x1f601c15a3d31,0x1ff01c85b3d32,0x20601cc5b3d33,0x20801ce5c3d33,0x21201d45d3d34,0x21b01db5e3d35,0x22401e05f3d36,0x22601e2603d36,0x22d01e6603d37,0x23601ec613d38,0x23901ee623d38,0x23f01f1623d39,0x24201f3633d39,0x28102176d3e3f,0x27a02146d3e3e,0xfd00f64b3d13,0xe600e0493d11,0x8f008d443d09,0x780077433d07,0xbf00b2373c1b,0xd300c5373c1d,0xe700d6373c1f,0xf000df373c20,0xf900e7373c21,0x10300ef373c22,0x10c00f7373c23,0x11500ff373c24,0x11e0106373c25,0x12c0113383c26,0x135011a383c27]
  | 51 => #[0x13d0121383c28,0x1460128383c29,0x1530134393c2a,0x15b013b393c2b,0x1630141393c2c,0x16801453a3c2c,0x184015c3b3c2f,0x1b601823e3b34,0x1c1018b3f3b35,0x1c901903f3b36,0x1cd0193403b36,0x1d40199403b37,0x1d7019b413b37,0x1df01a0413b38,0x1e201a3423b38,0x1ea01a8423b39,0x1ec01aa433b39,0x1f701b1443b3a,0x20101b8453b3b,0x20401bb463b3b,0x20b01bf463b3c,0x20e01c1473b3c,0x21901c7493a3d,0x21c01c94a3a3d,0x22801d14c3a3e,0x22b01d34d3a3e,0x24101e154393f,0x24401e255393f,0x23f01e156393e,0x24101e357393e,0x23d01e158393d,0x23f01e359393d,0x23801e059393c,0x23401de5a393b,0x22c01d85a383a,0x22e01da5b383a,0x22701d75b3839,0x22101d35b3838,0x21a01d05b3837,0x21d01d25c3837,0x21601ce5c3836,0x20f01cb5c3835,0x20901c75c3834,0x20201c45c3833,0x1fb01be5c3732,0x1fc01c05c3832,0x1f901be5b3832,0x1f101b85b3731,0x1eb01b45b3730,0x1e501b05b372f,0x1de01ac5b372e,0x1d801a85b372d,0x1d501a55a372d,0x1cf01a15a372c,0x1c8019d5a372b,0x1c201995a372a,0x1b90192593729,0x1b3018e593728,0x1a20181583626,0x19c017c583625,0x1930175573624,0x1830169563622,0x17d0164563621,0x164014f54361e]
  | 52 => #[0x154014253361c,0x144013552361a,0x1340126513518,0x12a011d503517,0xc500c149340c,0x860084453406,0x2d3118,0x29001b29311e,0x33002528311f,0x2e002028301f,0x590047273121,0x770062253024,0x890072253025,0x8f0077243026,0xa40089233028,0xa20086232f28,0xb50097222f2a,0xc800a7212f2c,0xd500b2212f2d,0xdb00b6202f2e,0xe700c1202f2f,0xf300ca202f30,0xf000c8202e30,0xf800ce1f2f31,0xf600cb1f2e31,0x10100d51f2e32,0x10c00de1f2e33,0x11700e71f2e34,0x12200ef1f2e35,0x12d00f71f2e36,0x12a00f41f2d36,0x13700ff1f2e37,0x13400fc1f2d37,0x13f01041f2d38,0x149010b1f2d39,0x15301121f2d3a,0x161011d202d3b,0x15e011a202c3b,0x1680121202c3c,0x16c0125212c3c,0x176012b212c3d,0x17a012f222c3d,0x1830135222c3e,0x1870138232c3e,0x1850135232b3e,0x1890138242b3e,0x1950141252b3f,0x1990144262b3f,0x19d0147272b3f,0x1a6014d2a2a3f,0x1aa01502b2a3f,0x1ab014f2c293f,0x1a6014d2d293e,0x1aa01502e293e,0x1ae01532f293e,0x1a6014f2f293d,0x1a9015230293d,0x1a7014e30283d,0x1ad015531293d,0x1a7014f32283c,0x1aa015233283c,0x1a2014e33283b,0x1a6015134283b,0x1aa015435283b]
  | 53 => #[0x1a2015035283a,0x1a6015336283a,0x1a3014f36273a,0x1a0014e372739,0x19c014c382738,0x198014b392737,0x195014a3a2736,0x196014a3b2636,0x18f01463b2635,0x18b01453c2634,0x18801443d2633,0x181013f3d2632,0x18501433e2632,0x17e013f3e2631,0x180013f3f2531,0x18201423f2631,0x17b013e3f2630,0x17201363f252f,0x176013a40252f,0x16f013640252e,0x16c013441252d,0x165013041252c,0x160012c42242b,0x162012f42252b,0x15b012b42252a,0x159012842242a,0x1560127432429,0x14f0123432428,0x149011e432427,0x146011d442426,0x13f0119442425,0x1390114442424,0x1320110442423,0x131010e442323,0x12a0109442322,0x12e010d452322,0x1280108452321,0x1210104452320,0x11b00ff45231f,0x11400fa45231e,0x10e00f545231d,0x10700f045231c,0x10600ef45221c,0x10000ea45221b,0xf900e545221a,0xf300e0452219,0xec00db452218,0xe600d6452217,0xe000d1452216,0xd900cc452215,0xd200c6452114,0xcc00c0452113,0xc600bb452112,0xc000b6452111,0xba00b1452110,0xa0009a44210d,0x99009444200c,0x780076432008,0x3c1e04,0x3a1e08,0x391e0a,0x381d0c,0x371d0d,0x341d12]
  | 54 => #[0x331c13,0x311c16,0x301c17,0x2f1c18,0x2f1c19,0x2e1c1a,0x2e1b1a,0x2d1b1b,0x2c1b1c,0x2b1b1e,0x2a1b1f,0x291b20,0x281b21,0x281a21,0x261a23,0x241a25,0x241926,0x280011231a27,0x23000c221928,0x2d0013211929,0x36001920192a,0x3e001f1f192b,0x5900341f192c,0x5d00341d182e,0x53002b1b182f,0x6d003c191732,0x730040181733,0xa1004b12103e,0x9c004a13103d,0x8c003d140f3c,0x860039160e3b,0x920043160f3b,0x83003a160f3a,0x820037170e3a,0x7e0035180e39,0x7a0034190e38,0x7600321a0e37,0x6700271a0d37,0x7500301b0d37,0x72002f1c0d36,0x6e002e1d0d35,0x6b002d1e0d34,0x5900221e0d33,0x5900201f0c33,0x570020200c32,0x54001f210c31,0x52001e220c30,0x3d0012230b2f,0x3b0011240b2e,0x3a0011250b2d,0x390011260b2c,0x380011270b2b,0xf0001270b2a,0x1d0005280a2a,0x1f0006290a29,0x290a28,0x2200072a0a28,0x2a0a27,0x2b0a26,0x2b0925,0x2c0a25,0x2c0a24,0x2d0924,0x2e0923]
  | 55 => #[0x2e0922,0x2f0921,0x300920,0x30091f,0x31081f,0x31081e,0x32081d,0x33081c,0x33081b,0x34081a,0x350818,0x350817,0x360717,0x370715,0x380713,0x3a0610,0x3b060d,0x3c060b,0x3c060a,0x3e0506,0x310024400307,0x2d001c400207,0x360026400308,0x3c0028400309,0x3d001d40020a,0x42001d40020b,0x47001d40020c,0x4c001d40020d,0x50001d40020e,0x55001d40020f,0x4b000e40010f,0x4f000e400110,0x4a000e3f0113,0x4e000e3f0114,0x3f0015,0x52000e3f0115,0x56000e3f0116,0x3e0017,0x3e0018,0x3e0019,0x3e001a,0x3d001b,0x3d001c,0x3d001d,0x3c001e,0x3c001f,0x3b0020,0x3b0021,0x3b0022,0x3a0022,0x3a0023,0x390024,0x390025,0x380026,0x380027,0x370027,0x2e0133,0x2d0134,0x2c0134,0x2c0135,0x2b0135,0x2b0136,0x2a0136,0x2a0137]
  | 56 => #[0x290137,0x290237,0x290238,0x280238,0x280239,0x270239,0x260239,0x26023a,0x2e000425033a,0x24023b,0x29000324033b,0x23033b,0x22033c,0x21033c,0x3e000721043c,0x3c000620043d,0x1e00011f043d,0x1a00011e043e,0x1d043e,0x48000a1d053e,0x48000a1c053f,0x3200051b053f,0x3c000819063f,0x1c000118063f,0x3f000917073f,0x22000216073f,0x16073e,0x3a000916083e,0x15083d,0x2d000615093d,0x15093c,0x15093b,0x150a3b,0x150a3a,0x15093a,0x150a39,0x160a38,0x160b37,0x160b36,0x170b35,0x180b33,0x180c33,0x190c31,0x3c1304,0x540052421504,0x6a0068431506,0x8d0089451509,0xac00a547160c,0xc200b648160f,0xcd00c0491610,0xd200c3491611,0xed00da4b1714,0xfc00e54c1716,0x10100e74c1717,0x11000f14d1719,0x11100f44d1819,0x12000fd4e181b,0x12501004e181c,0x13401084f181e,0x139010a4f181f,0x13e010c4f1820,0x1490115501921,0x14e0117501922,0x1530119501923]
  | 57 => #[0x159011b501924,0x162011f511925,0x1690126511a26,0x16c0122511927,0x16e0127511a27,0x1730129511a28,0x179012a511a29,0x17e012c511a2a,0x184012d511a2b,0x1860133511b2b,0x18b0134511b2c,0x1910136511b2d,0x1960137511b2e,0x19c0138511b2f,0x1a10139511b30,0x19e0138501b30,0x1a40139501b31,0x1a6013f501c31,0x1ac0140501c32,0x1b20141501c33,0x1b401414f1c34,0x1ba01424f1c35,0x1c2014a4f1d36,0x1c5014a4e1d37,0x1cb014b4e1d38,0x1c8014a4d1d38,0x1ce014b4d1d39,0x1cb01494c1d39,0x1d401514c1e3a,0x1d101504b1e3a,0x1d701514b1e3b,0x1d401504a1e3b,0x1da01514a1e3c,0x1d80150491e3c,0x1da0156491f3c,0x1de0156481f3d,0x1db0155471f3d,0x1df0155461f3e,0x1dc0154451f3e,0x1df015a45203e,0x1dc015944203e,0x1dd015742203f,0x1da015641203f,0x1d401563e213f,0x1d001543d213f,0x1cd01523c213f,0x1d001583c223f,0x1cd01563b223f,0x1c201513a223e,0x1bf014f39223e,0x1bb014c38223e,0x1b4014938223d,0x1b7014e38233d,0x1b3014c37233d,0x1b0014936233d,0x1a5014335233c,0x19a013c34233b,0x19c014134243b,0x198013e33243b,0x191013a33243a,0x18d013732243a,0x1850132322439,0x181012f312439,0x179012b312438]
  | 58 => #[0x1700126302537,0x165011d302436,0x1670121302536,0x163011e2f2536,0x15b01182f2535,0x15301132f2534,0x14e010f2e2534,0x14501092e2533,0x148010c2e2633,0x13d01032e2532,0x13f01072e2632,0x13701002e2631,0x13200fc2d2631,0x12900f52d2630,0x12000ef2d262f,0x11700e82d262e,0x10d00e12d262d,0x10600dd2d272c,0xfd00d52d272b,0xf300cd2d272a,0xe900c52d2729,0xdf00bd2d2728,0xd400b42d2727,0xca00ac2d2726,0xcc00ae2d2826,0xc100a52d2825,0xb5009b2d2824,0xbd00a32e2824,0xb200992e2823,0xa6008e2e2822,0x9900832e2821,0x8c00772e2820,0x8900752f281f,0x8b00782f291f,0x7d006b2f291e,0x6b005a2f281d,0x6d005c2f291d,0x6a005a30291c,0x58004a30291b,0x42003530291a,0x400034312919,0x1e0014312918,0x312917,0x322916,0x322a15,0x332a14,0x332a13,0x342a11,0x352a0f,0x362a0d,0x372a0b,0xaa00a7472d0a,0xc900c4492d0d,0xd400cf4a2d0e,0xe000da4b2e0f,0xf000e84c2d11,0x10600fd4e2e13,0x13a0129522e19,0x14e013b542f1b,0x15d0147552f1d,0x1880169592f22,0x1a0017c5b3025,0x1df01a760312d,0x1ee01b061312f]
  | 59 => #[0x20601bd633132,0x21401c4643134,0x23301d4663238,0x23d01db673339,0x24301dd67333a,0x24901df67333b,0x25001e167333c,0x25601e367333d,0x25c01e567333e,0x25c01e866343e,0x25e01e764343f,0x25b01e962353f,0x25901e761353f,0x24f01e65f363e,0x24b01e15e353e,0x24401e05d363d,0x23b01dc5c363c,0x23901da5b363c,0x22f01d55a363b,0x22d01d459363b,0x22601d059363a,0x22401cf58363a,0x22101cd57363a,0x21a01c9573639,0x21c01cc573739,0x21301c7563738,0x21001c5553738,0x20701bf543737,0x20001bb543736,0x1fd01b9533736,0x1f401b2523735,0x1ea01ac513734,0x1e001a5503733,0x1d6019f4f3732,0x1d801a14f3832,0x1ce019a4e3831,0x1c601934e3730,0x1c701954e3830,0x1c401924d3830,0x1bd018e4d382f,0x1ba018b4c382f,0x1b301864c382e,0x1a9017e4b382d,0x19e01764a382c,0x194016e49382b,0x18d016949382a,0x1820160483829,0x1780157473828,0x1700152473827,0x169014c473826,0x1660149463826,0x15e0143463825,0x153013a453824,0x154013b453924,0x14d0135453923,0x141012b443922,0x13a0125443921,0x1360121433921,0x12e011b433920,0x127011443391f,0x11b010942391e,0x113010342391d,0x10c00fc42391c,0xff00f141391b]
  | 60 => #[0xf700ea41391a,0xef00e3413919,0xe200d7403918,0xda00cf403917,0xd200c8403916,0xca00c2403a15,0xc200ba403a14,0xb200aa3f3a13,0xa900a23f3a12,0xa0009a3f3a11,0x9700923f3a10,0x8e00893f3a0f,0x3f3c00,0x403b00,0x10000f403c01,0x1c001c403c02,0x280027403c03,0x320032403c04,0x3d003c403c05,0x470046403c06,0x60005e413c07,0x680066413c08,0x70006e413c09,0x780076413c0a,0x8a0088423c0b,0x92008f423c0c,0x9a0096423c0d,0xa2009d423c0e,0xaa00a5433c0e,0xb100ac433c0f,0xb800b3433c10,0xc000ba433c11,0xce00c7443c12,0xd500ce443c13,0xf100e7453c16,0x12b011c483d1c,0x1360126493d1d,0x14101304a3d1e,0x14801354a3d1f,0x153013f4b3d20,0x15a01454b3d21,0x15e01484c3d21,0x164014e4c3d22,0x16f01574d3d23,0x176015d4d3d24,0x17901604e3d24,0x18001654e3d25,0x18a016e4f3d26,0x1950176503d27,0x19b017b503d28,0x1a50184513d29,0x1a90187523d29,0x1af018c523d2a,0x1b90193533d2b,0x1c00198533d2c,0x1c3019b543d2c,0x1ca01a0543d2d,0x1d601aa563d2e,0x1dd01ae563d2f,0x25001fc633e3b,0x25301fe643e3b,0x25c0203653e3c,0x25e0204663e3c,0x2650207663e3d]
  | 61 => #[0x2670209673e3d,0x270020d683e3e,0x272020f693e3e,0x27402106a3e3e,0x27b02136a3e3f,0x1b501945a3d27,0x1a50188593d25,0x19b0180583d24,0x1920179573d23,0x18c0174573d22,0x1780163553d20,0x16e015b543d1f,0x1640152533d1e,0x15e014d533d1d,0x1540144523d1c,0x14a013b513d1b,0x1440136513d1a,0x1400132503d1a,0x13501294f3d19,0x12f01234f3d18,0x124011a4e3d17,0x11e01144e3d16,0x11a01104d3d16,0x113010a4d3d15,0x10f01064c3d15,0x10801004c3d14,0xf700f04b3d12,0xdf00da493d10,0xd900d4493d0f,0xc000bc473d0d,0x3c3c06,0x3b3c08,0x3a3c0b,0x393c0c,0x393c0d,0xe000b393c0e,0x340030393c0f,0xa0007383c0f,0x31002d383c10,0x480043383c11,0x480042373c12,0x5a0054373c13,0x6a0063373c14,0x790071373c15,0x86007d373c16,0x920089373c17,0x88007e363c17,0x94008a363c18,0xa00095363c19,0xac00a0363c1a,0xc100b4363c1c,0xd600c7363c1e,0x10e00f8363b24,0x1200107363b26,0x129010f363b27,0x1320116363b28,0x1400122373b29,0x1480129373b2a,0x1510130373b2b,0x1590137373b2c,0x15e013b383b2c,0x1660142383b2d,0x16f0149383b2e,0x173014d393b2e]
  | 62 => #[0x17b0153393b2f,0x1830159393b30,0x187015d3a3b30,0x18f01633a3b31,0x19701693a3b32,0x1a301733b3b33,0x1ae017a3c3a34,0x1b5017f3c3a35,0x1b901833d3a35,0x1c101883d3a36,0x1c4018b3e3a36,0x1cc01903e3a37,0x1d701993f3a38,0x1e201a0403a39,0x1e501a3413a39,0x1ed01a8413a3a,0x1f001aa423a3a,0x1f701af423a3b,0x1fa01b1433a3b,0x1fd01b4443a3b,0x20401b8443a3c,0x20701ba453a3c,0x20f01bf453a3d,0x21001be46393d,0x21201c047393d,0x21501c248393d,0x21c01c648393e,0x21f01c849393e,0x22101ca4a393e,0x22401cc4b393e,0x22b01d04b393f,0x22e01d24c393f,0x23001d44d393f,0x23301d64e393f,0x23501d84f393f,0x23801da50393f,0x23601d750383f,0x23801d851383f,0x23b01da52383f,0x23d01dc53383f,0x23601d953383e,0x23901da54383e,0x23b01dc55383e,0x23401d955383d,0x23601db56383d,0x23201d957383c,0x23001d657373c,0x22c01d558373b,0x22501d158373a,0x22801d359373a,0x21a01cd593738,0x21d01cf5a3738,0x21601cb5a3737,0x21001c85a3736,0x20801c25a3635,0x20101be5a3634,0x1fb01ba5a3633,0x1f401b75a3632,0x1ee01b35a3631,0x1e701af5a3630,0x1e101ab5a362f,0x1da01a75a362e,0x1d101a159362d,0x1d0019f59352d]
  | 63 => #[0x1cb019d59362c,0x1c3019759352b,0x1bd019359352a,0x1b4018c583529,0x1ae0188583528,0x1a70183583527,0x19e017c573526,0x1980178573525,0x18e0170563524,0x188016c563523,0x187016b563423,0x17f0164553522,0x1790160553521,0x178015e553421,0x172015a553420,0x16e0156543420,0x168015254341f,0x15f014a53341e,0x159014553341d,0x14f013d52341c,0x149013852341b,0x13f012f51341a,0x139012a513419,0x12f0121503418,0x12501184f3417,0x11e01134f3316,0x11401094e3315,0x10e01044e3314,0x10900ff4d3314,0x10300fb4d3313,0xfe00f64d3312,0xf800f14c3312,0xf300ec4c3311,0xed00e64b3311,0xe800e14b3310,0xdc00d64a330f,0xd600d14a330e,0xcb00c649330d,0xbe00ba48330c,0xb900b548330b,0xac00a947330a,0x9e009c463209,0x990097463208,0x90008e453208,0x8a0089453207,0x7b007a443206,0x6a0069433205,0x650064433204,0x520051423203,0x3a003a413202,0x380038413201,0x403200,0x3f3200,0x3f3100,0x3e3101,0x3d3101,0x3d3102,0x3c3103,0x3b3104,0x3b3105,0x3a3105,0x3a3106,0x393107,0x393108]
  | 64 => #[0x383108,0x383109,0x37310a,0x36300b,0x36310c,0x35310c,0x35300d,0x34300d,0x34300e,0x33300f,0x333010,0x323010,0x323011,0x313012,0x303013,0x303014,0x2f3014,0x2f3015,0x2e2f15,0x2e3016,0x2d3017,0x2d2f17,0x2c2f18,0x2c2f19,0x2b2f19,0x2b2f1a,0x2a2f1b,0x2a2f1c,0x292f1c,0x292f1d,0x282f1e,0x272f1f,0x272e1f,0x330023272f20,0x3d002c262f21,0x380027262e21,0x550042262e22,0x41002f252e22,0x5c0048252e23,0x63004e242e24,0x780061242e25,0x7e0066232e26,0x8f0075232e27,0x84006b222e27,0x95007a222e28,0x920077222d28,0xa40088222e29,0x9b007f212e29,0xa70089212d2a,0xb60096212d2b,0xbb009a202d2c,0xc900a5202d2d,0xc1009e1f2d2d,0xce00a91f2d2e,0xdb00b41f2d2f,0xe000b81e2d30,0xde00b51e2c30,0xea00bf1e2c31,0xf600c91e2c32,0x10100d21e2c33,0x10700d51d2c34,0x11200de1d2c35,0x11d00e71d2c36,0x11a00e41d2b36]
  | 65 => #[0x12500ec1d2b37,0x12f00f41d2b38,0x13900fb1d2b39,0x14401031d2b3a,0x14601041e2a3a,0x14901071e2b3a,0x152010e1e2b3b,0x150010b1e2a3b,0x15901121e2a3c,0x15e01161f2a3c,0x168011c1f2a3d,0x16c0120202a3d,0x169011c20293d,0x172012220293e,0x177012621293e,0x17b012922293e,0x184012f22293f,0x185012f23283f,0x188013323293f,0x189013224283f,0x18d013525283f,0x191013926283f,0x195013c27283f,0x199013f28283f,0x196013b28273f,0x19a013e29273f,0x196013c2a273e,0x19a013f2b273e,0x19d01422c273e,0x19b013e2c263e,0x196013d2d263d,0x19a01402e263d,0x196013e2f263c,0x19a014130263c,0x19b014031253c,0x196014031263b,0x197013f32253b,0x193013e33253a,0x197014134253a,0x18f013d342539,0x1930140352539,0x1890138352438,0x190013f362538,0x18a013a372437,0x1820136372436,0x1860139382436,0x1830138392435,0x17b0134392434,0x17f01373a2434,0x17801333a2433,0x17c01363b2433,0x17a01323b2333,0x173012e3b2332,0x17701323c2332,0x170012e3c2331,0x17401313d2331,0x16d012d3d2330,0x16601293d232f,0x16a012c3e232f,0x16301283e232e,0x167012c3f232e,0x15e01243f222d,0x15701203f222c,0x15c012440222c]
  | 66 => #[0x155012040222b,0x14e011b40222a,0x152011f41222a,0x14b011b412229,0x1440116412228,0x1400113422127,0x139010e422126,0x132010a422125,0x137010e432125,0x1300109432124,0x1290105432123,0x1230100432122,0x11c00fc432121,0x11f00fe442021,0x11900f9442020,0x11200f544201f,0x10c00f044201e,0x10500eb44201d,0xff00e644201c,0xf800e244201b,0xf200dd44201a,0xea00d6441f19,0xe400d1441f18,0xdd00cc441f17,0xd700c7441f16,0xd100c2441f15,0xca00bd441f14,0xc400b8441f13,0xbe00b3441f12,0xbd00b2441e12,0xb700ad441e11,0xb000a7441e10,0xaa00a2441e0f,0xa4009d441e0e,0x9c0095431e0e,0x960090431e0d,0x8f008a431e0c,0x890085431e0b,0x83007f431e0a,0x83007f431d0a,0x7d007a431d09,0x6c0069421d08,0x660063421d07,0x60005e421d06,0x5a0059421d05,0x440043411d04,0x3e003d411d03,0x190019401d02,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c01,0x3e1c02,0x3d1c03,0x3d1c04,0x3c1b05,0x3c1b06,0x3c1b07,0x3b1b07,0x3b1b08,0x3a1b09,0x3a1b0a,0x391b0a,0x391b0b]
  | 67 => #[0x391b0c,0x381b0d,0x381a0d,0x371a0e,0x371a0f,0x361a0f,0x361a10,0x361a11,0x351a11,0x351a12,0x341912,0x341a13,0x331a14,0x331915,0x321915,0x321916,0x311917,0x301918,0x301919,0x2f191a,0x2f181a,0x2e181b,0x2e181c,0x2d181c,0x2c181d,0x2c181e,0x2b181f,0x2a1820,0x291821,0x291721,0x281722,0x281723,0x271723,0x271724,0x261724,0x261725,0x251725,0x150005251726,0x241726,0x20000b241727,0x290010231728,0x140004231628,0x400020231629,0x21000a221629,0x2a001021162a,0x4b002721162b,0x33001520162b,0x51002a20162c,0x2b000f1f152c,0x56002e1f162d,0x42001e1e162d,0x5200291e152e,0x58002c1d152f,0x44001e1c152f,0x5d00301c1530,0x4b00221b1530,0x6300341b1531,0x5200271a1531,0x45001c1a1431,0x5f002e1a1432,0x650032191433,0x6a0035181434,0x5b0029171434,0x700038171435]
  | 68 => #[0x76003c161436,0x6b0032161336,0x7e0040161337,0x710036151337,0x830042151338,0x770039141338,0x890045141339,0x7d003c131339,0x8e004813133a,0x84003f13123a,0x94004a13123b,0x89004212123b,0x8e004312113c,0x8f004411123c,0x83003b11113c,0x93004511113d,0x88003d10113d,0x9c004710103f,0x8f003c100f3f,0x810031100e3f,0x6f0027100e3e,0x5b001b100d3e,0x6b0023110d3e,0x550018110d3d,0x650021120d3d,0x300008120c3c,0x490012130c3c,0x430010140c3b,0x3c000c150b3b,0x150b3a,0x35000a160b3a,0x160b39,0x2e0008170b39,0x270006180b38,0x180b37,0x190a37,0x1a0a36,0x1b0a36,0x1b0a35,0x1c0a35,0x1c0934,0x1c0a34,0x1d0a34,0x1d0933,0x1e0933,0x1e0932,0x1f0931,0x200931,0x200930,0x210930,0x21082f,0x22082f,0x23082e,0x23082d,0x24082d,0x24082c,0x25082c,0x25082b,0x26082b,0x26082a,0x27072a,0x270729,0x280729,0x280728]
  | 69 => #[0x290727,0x290726,0x2a0726,0x2a0625,0x2b0625,0x2b0624,0x2c0624,0x2c0623,0x2d0623,0x2d0622,0x2e0621,0x2e0620,0x2f0620,0x2f061f,0x30051f,0x30051e,0x31051d,0x31051c,0x32051c,0x32051b,0x33051a,0x33041a,0x340419,0x340418,0x340417,0x350417,0x360416,0x360415,0x370414,0x370413,0x380412,0x380312,0x380311,0x390311,0x390310,0x39030f,0x3a030f,0x3a030e,0x3a030d,0x3a020d,0x3b030c,0x3b030b,0x3b020a,0x3c020a,0x3c0209,0x3c0208,0x3d0208,0x3d0207,0x3d0206,0x3e0205,0x3e0104,0x3e0103,0x3e0102,0x3f0102,0x3f0101,0x3f0100,0x3f0000,0x400100,0x80007400101,0x400001,0x400002,0x400003,0x400004,0x400005]
  | 70 => #[0x400006,0x380038410007,0x380038410008,0x380038410009,0x38003841000a,0x38003841000b,0x38003841000c,0x38003841000d,0x38003841000e,0x38003841000f,0x380038410010,0x400011,0x400012,0x400013,0x400014,0x400016,0x7d001838022a,0x72001537022a,0x78001637022b,0x6d001436022b,0x73001536022c,0x6f001335022d,0x75001435022e,0x86002034032e,0x8d002134032f,0x65001033022f,0x83001e33032f,0x8a001f330330,0x900021330331,0x87001e320331,0x84001d310332,0x81001b300333,0x990029300433,0x9700282f0434,0x8e00252e0434,0x9500262e0435,0x9400252d0436,0x9200242c0437,0x8900212b0437,0x9f002e2b0537,0xa600302b0538,0x9e002d2a0538,0xa5002f2a0539,0x9d002c290539,0x9c002b28053a,0xaf003828063a,0xa7003427063a,0xaf003727063b,0xa8003426063b,0xa8003325063c,0x9f002f24063c,0x96002b23063c,0xa9003823073c,0xb2003b23073d,0xaa003722073d,0xa1003321073d,0xab003721073e,0xb3003f20083e,0xab003b1f083e,0xac003b1e083f,0xa400371d083f,0xb400431d093f,0xac003e1c093f,0xa3003a1b093f]
  | 71 => #[0xaa00411a0a3f,0x9a00351a093f,0xa1003c190a3f,0x980036180a3f,0x8b0030180a3e,0x9b003c180b3e,0x910036170b3e,0x83002f170b3d,0x92003a170c3d,0x840033170c3c,0x78002b160c3c,0x660022160c3b,0x77002e160d3b,0x650024160d3a,0x610022170d39,0x500018160d39,0x4a0016170d38,0x450014170e37,0x1f0004170e36,0x3f0012180e36,0xd0000180e35,0x180f34,0x190e33,0x190f33,0x190f32,0x1a0f31,0x1a0f30,0x1b1030,0x1b102f,0x1c102e,0x1c102d,0x1d102d,0x1d102c,0x1e102c,0x1e102b,0x1f102a,0x1f112a,0x1f1129,0x201129,0x201128,0x211127,0x221126,0x231225,0x231124,0x241224,0x241223,0x251222,0x251221,0x261221,0x271220,0x27121f,0x27131f,0x28131e,0x29131d,0x29131c,0x2a131c,0x2a131b,0x2b131a,0x2b1319,0x2c1319,0x2c1318,0x2d1417,0x2e1416,0x2e1415]
  | 72 => #[0x2f1415,0x2f1414,0x301414,0x301413,0x311412,0x321411,0x321410,0x331510,0x33150f,0x34150e,0x34150d,0x35150d,0x35150c,0x36150c,0x36150b,0x37150a,0x37160a,0x381609,0x381508,0x391608,0x391607,0x3a1606,0x3a1605,0x3b1605,0x3b1604,0x3c1603,0x3d1603,0x3d1702,0x3d1701,0x3e1701,0x3f1700,0x401700,0xd000d401701,0x380038411701,0x380038411702,0x50004f421703,0x540053421704,0x620061431804,0x670065431805,0x770075441806,0x7b0079441807,0x8a0087451808,0x970093461809,0x9c009746180a,0xa900a347180b,0xad00a747180c,0xb500ae48190c,0xba00b248190d,0xbf00b648190e,0xca00c049190f,0xd500ca4a1910,0xda00cd4a1911,0xdf00d14a1912,0xe600d84b1a12,0xeb00db4b1a13,0xf400e24c1914,0xf500e44c1a14,0xfa00e74c1a15,0x10400ef4d1a16,0x10900f24d1a17,0x10e00f54d1a18,0x11300fa4e1a18,0x11800fd4e1a19,0x11900ff4e1b19]
  | 73 => #[0x11e01024e1b1a,0x12801094f1b1b,0x12d010c4f1b1c,0x132010f4f1b1d,0x1370112501b1d,0x13c0115501b1e,0x1410118501b1f,0x146011a501b20,0x14a011d511b20,0x1510123511c21,0x1560126511c22,0x15c0128511c23,0x165012d521c24,0x16a012f521c25,0x1700131521c26,0x1750133521c27,0x1770138521d27,0x17c013a521d28,0x182013c521d29,0x18b0140531d2a,0x1900141531d2b,0x1960143531d2c,0x19b0144531d2d,0x19d014a531e2d,0x1a3014b531e2e,0x1a8014d531e2f,0x1a5014b521e2f,0x1ab014d521e30,0x1b1014e521e31,0x1b60150521e32,0x1be0157521f33,0x1c40158521f34,0x1c10157511f34,0x1c70158511f35,0x1cd0159511f36,0x1d00159501f37,0x1d2015f502037,0x1d80160502038,0x1d5015f4f2038,0x1dc01604f2039,0x1d9015f4e2039,0x1df01604e203a,0x1dc015f4d203a,0x1e501664d213b,0x1e201654c213b,0x1e801674c213c,0x1e501654b213c,0x1ec01674b213d,0x1e901654a213d,0x1ec016b4a223d,0x1ef016b49223e,0x1ec016a48223e,0x1ea016947223e,0x1f0016a47223f,0x1ed016946223f,0x1f0016f46233f,0x1ed016d45233f,0x1eb016c44233f,0x1e8016a43233f,0x1e5016842233f,0x1e5016c41243f,0x1e2016a40243f,0x1df01683f243f,0x1dc01663e243f]
  | 74 => #[0x1d201623d243e,0x1d401663d253e,0x1d101643c253e,0x1ce015f3c243e,0x1ce01623b253e,0x1c3015c3a253d,0x1c0015a39253d,0x1c2015e39263d,0x1b7015838263c,0x1b5015438253c,0x1b4015537263c,0x1ac015237263b,0x1a9014f36263b,0x19d014835263a,0x1960144352639,0x1920141342639,0x18c0140342738,0x189013d332738,0x1810138332737,0x1750130322736,0x1680127312735,0x16b012a312835,0x1620125312834,0x156011b302833,0x14d0115302832,0x145010f302831,0x13701052f2830,0x13901082f2930,0x13101012f292f,0x12600f82f282e,0x12800fa2f292e,0x11f00f42f292d,0x11600ed2f292c,0x10c00e52f292b,0x10700e02e292b,0xfd00d82e292a,0x10300de2f292a,0xfa00d72f2929,0xf300d12e2929,0xeb00cb2e2a28,0xf200d12f2a28,0xe800c92f2a27,0xd700ba2e2a26,0xde00c12f2a26,0xd400b82f2a25,0xc900af2f2a24,0xbe00a52f2a23,0xb3009b2f2a22,0xa900932f2b21,0x9c00882f2b20,0xa4008f302a20,0x990086302b1f,0x8c007a302b1e,0x7e006d302b1d,0x7b006c312b1c,0x6c005e312b1b,0x5b004d312b1a,0x59004c322b19,0x440038322b18,0x46003b322c18,0x2a0020322c17,0x45003a332c17,0x28001f332c16,0x332c15]
  | 75 => #[0x342c14,0x342c13,0x342c12,0x352c11,0x352c10,0x362c0f,0x362c0e,0x372d0d,0x372d0c,0x382d0b,0x382d0a,0x392d09,0x392d08,0x3a2d08,0x3a2d07,0x3b2d07,0x3b2d06,0x3b2d05,0x3c2e05,0x3c2e04,0x3d2d03,0x3d2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3f2e00,0x402e00,0xf000f402e01,0x3a0039412e02,0x3f003f412e03,0x510051422e03,0x570056422e04,0x6a0069432f05,0x7b0079442e06,0x7b007a442f06,0x8a0088452f07,0x8f008d452f08,0x9e009b462f09,0xa300a0462f0a,0xb000ad472f0b,0xb800b4482f0b,0xbd00b9482f0c,0xc300be482f0d,0xcf00ca492f0e,0xdb00d54a2f0f,0xdb00d54a300f,0xe600e04b3010,0xec00e44b2f11,0xf200ea4c3011,0xf700ef4c3012,0x10200f94d3013,0x10d01024e3014,0x11201074e3015,0x117010c4f3015,0x11d01104f3016,0x1210115503016,0x127011a503017,0x1310122513018,0x1370127513019,0x141013052311a,0x145013453311a,0x14a013853301b,0x14b013953311b,0x155014154311c]
  | 76 => #[0x15a014654311d,0x164014e55311e,0x16d015556311f,0x177015d573120,0x1800164583121,0x1860169583122,0x18f0170593123,0x19801775a3124,0x19f017c5a3225,0x1a801835b3226,0x1b1018a5c3227,0x1ba01905d3228,0x1c001945d3229,0x1c301975e3229,0x1c9019a5e322a,0x1cc019d5f322a,0x1d201a05f322b,0x1db01a660322c,0x1e101aa60322d,0x1e401ae61332d,0x1ea01b261332e,0x1f301b762332f,0x1f901ba623330,0x1fc01bc633330,0x20201bf633331,0x20b01c4643332,0x21101c7643333,0x21301c9653333,0x21901cc653334,0x22001cf653335,0x22201d0663335,0x22301d3663435,0x22a01d6663436,0x23001d9663437,0x23201da673437,0x23801dd673438,0x23f01df673439,0x24101e0683439,0x24701e368343a,0x24f01e868353b,0x24d01e568343b,0x25501ea68353c,0x25b01ec68353d,0x26201ee68353e,0x26301f268363e,0x26001ed67353e,0x26801f367363f,0x26501f266363f,0x26301f065363f,0x26101ef64363f,0x26301f364373f,0x26001f163373f,0x25a01ef63373e,0x25801ee62373e,0x25501ec61373e,0x25301eb60373e,0x24c01e860373d,0x24a01e75f373d,0x24801e55e373d,0x24101e25e373c,0x23f01e15d373c,0x24001e45d383c,0x23601dc5c373b,0x23701df5c383b]
  | 77 => #[0x23501dd5b383b,0x21901cd583838,0x21701cb573838,0x21001c8573837,0x20d01c6563837,0x20601c2563836,0x20401c0553836,0x1fa01b9543835,0x1f101b3533834,0x1f201b5533934,0x1e801af523933,0x1df01a8513932,0x1d501a1503931,0x1ce019c503930,0x1cb019a4f3930,0x1c401954f392f,0x1c101924e392f,0x1ba018d4e392e,0x1b7018b4d392e,0x1b001864d392d,0x1ad01834c392d,0x1a6017e4c392c,0x19c01764b392b,0x19501714b392a,0x18a01684a3929,0x1870165493929,0x1810161493a28,0x17a015b493a27,0x1750157483927,0x16f0152483a26,0x1640149473a25,0x15d0144473a24,0x1590140463a24,0x152013a463a23,0x14b0134463a22,0x13f012a453a21,0x1380124453a20,0x1340120443a20,0x12c011a443a1f,0x1250113443a1e,0x1190109433a1d,0x1110102433a1c,0x10a00fc433a1b,0x10500f7423a1b,0xfd00f0423a1a,0xf600e9423a19,0xee00e3423a18,0xe800dd413a18,0xe000d6413a17,0xd900cf413a16,0xd100c9413b15,0xc900c1413b14,0xba00b3403b13,0xb200ac403b12,0xaa00a4403b11,0xa1009c403b10,0x990094403b0f,0x8500813f3b0e,0x7c00783f3b0d,0x72006f3f3b0c,0x6800663f3b0b,0x5e005c3f3b0a,0x5300513f3b09,0x4800463f3b08]
  | 78 => #[0x3c003a3f3b07,0x2d002d3f3b06,0x1b001b3f3b05,0x3f3b04,0x3f3b03,0x3f3b02,0x3f3b01,0x403c00,0x60005e413d07,0x680066413d08,0x790076413d0a,0x8b0088423d0b,0x92008f423d0c,0x9a0097423d0d,0xa2009e423d0e,0xaa00a6433d0e,0xb100ad433d0f,0xb900b4433d10,0xc000ba433d11,0xce00c8443d12,0xd600ce443d13,0xe300db453d14,0xea00e1453d15,0xf100e8453d16,0xf700ed463d16,0xfe00f3463d17,0x10500fa463d18,0x10a00ff473d18,0x1110105473d19,0x118010b473d1a,0x1240116483d1b,0x1e101b3573e2f,0x1e801b7573e30,0x1f101be583e31,0x1fb01c5593e32,0x20401cc5a3e33,0x20e01d25b3e34,0x21001d45c3e34,0x21701d85c3e35,0x21901db5d3e35,0x22001df5d3e36,0x22301e15e3e36,0x22901e45e3e37,0x22c01e65f3e37,0x23301ea5f3e38,0x23501ec603e38,0x23e01f2613e39,0x24701f7623e3a,0x24a01f9633e3a,0x22f01eb663d35,0x22601e5653d34,0x21601dc643d32,0x20d01d6633d31,0x20401d0623d30,0x1fb01c9613d2f,0x1f501c5613d2e,0x1f201c3603d2e,0x1ec01bf603d2d,0x1e901bc5f3d2d,0x1e301b85f3d2c,0x1da01b15e3d2b,0x1d001aa5d3d2a,0x1c701a35c3d29,0x1c1019f5c3d28]
  | 79 => #[0x1be019c5b3d28,0x1b801975b3d27,0x1ae01905a3d26,0x1ab018d593d26,0x195017c583d23,0x1880170563d22,0x182016c563d21,0xcd00c8483c0e,0xb200af463c0c,0xac00a9463c0b,0x980096453c09,0x880087443c08,0x820081443c07,0x710070433c06,0x6b006b433c05,0x5e005e423c05,0x580057423c04,0x400040413c03,0x3a003a413c02,0x3e3c01,0x3e3c02,0x3d3c03,0x3d3c04,0x3d3c05,0x3c3c05,0x3c3c07,0x3b3c07,0x3a3c09,0x3a3c0a,0x30002b383b10,0x590053373b13,0x690062373b14,0x780070373b15,0x85007c373b16,0x910088373b17,0x87007d363b17,0x930089363b18,0x9f0094363b19,0xab009f363b1a,0xb600a9363b1b,0xc000b3363b1c,0xcb00bc363b1d,0xd500c5363b1e,0xdf00ce363b1f,0xe900d7363b20,0xf200df363b21,0xfc00e8363b22,0x10500f0363b23,0x10d00f6363a24,0x1170100363b25,0x11f0106363a26,0x128010d363a27,0x1310115363a28,0x13f0121373a29,0x1470128373a2a,0x150012f373a2b,0x1580136373a2c,0x15d013a383a2c,0x1650140383a2d,0x16d0147383a2e,0x171014b393a2e,0x17a0151393a2f,0x1820157393a30,0x186015b3a3a30]
  | 80 => #[0x18e01613a3a31,0x19601673a3a32,0x1a201713b3a33,0x1ac01783c3934,0x1b4017d3c3935,0x1b801803d3935,0x1bf01863d3936,0x1c301893e3936,0x1cb018e3e3937,0x1d601963f3938,0x1e1019e403939,0x1e401a1413939,0x1eb01a541393a,0x1ee01a842393a,0x1f601ac42393b,0x1f901af43393b,0x1fb01b144393b,0x20301b544393c,0x20401b545383c,0x20b01b945383d,0x20e01bb46383d,0x21101bd47383d,0x21301c048383d,0x21b01c448383e,0x21d01c649383e,0x22001c84a383e,0x22201ca4b383e,0x22a01cd4b383f,0x22c01cf4c383f,0x22f01d14d383f,0x22d01ce4d373f,0x23101d34e383f,0x22f01d04e373f,0x23201d24f373f,0x23401d350373f,0x23701d551373f,0x23901d752373f,0x23b01d953373f,0x23401d553373e,0x23701d754373e,0x23901d955373e,0x23801d655363e,0x23101d355363d,0x23301d456363d,0x22f01d357363c,0x22a01d258363b,0x21701c7593538,0x21a01c95a3538,0x21301c65a3537,0x20d01c25a3536,0x20601bf5a3535,0x20001bc5a3534,0x1f901b85a3533,0x1f101b25a3432,0x1f301b45a3532,0x1eb01ae5a3431,0x1e501ab5a3430,0x1de01a75a342f,0x1d801a35a342e,0x1cf019d59342d,0x1c9019959342c,0x1c2019559342b,0x1bc019159342a,0x1b3018a583429]
  | 81 => #[0x1b20188583329,0x1ac0184583328,0x1a50180583327,0x19c0179573326,0x1960175573325,0x18d016e563324,0x1870169563323,0x17d0162553322,0x177015d553321,0x1710159553320,0x16e0155543320,0x168015154331f,0x15e014953331e,0x15d014753321e,0x157014353321d,0x14d013b52321c,0x148013652321b,0x13e012d51321a,0x1380129513219,0x12e0120503218,0x12301174f3217,0x11e01124f3216,0x11301094e3215,0x10e01044e3214,0x10800fe4d3114,0x10200f94d3113,0xfd00f54d3112,0xf800ef4c3112,0xf200eb4c3111,0xec00e54b3111,0xe700e04b3110,0xdb00d64a310f,0xd600d14a310e,0xca00c549310d,0xbe00ba48310c,0xb800b548310b,0xab00a947310a,0x9e009b463009,0x990097463108,0x90008e453108,0x8a0089453007,0x7b007a443006,0x6a0069433005,0x650064433004,0x520051423003,0x3a0039413002,0x380038413001,0x403000,0x3f3000,0x3f2f00,0x3e3001,0x3d3001,0x3d2f02,0x3c2f03,0x3b2f04,0x3b2f05,0x3a2f05,0x3a2f06,0x392f07,0x392f08,0x382f08,0x382f09,0x372f0a,0x362e0b]
  | 82 => #[0x362f0c,0x352f0c,0x352e0d,0x342e0d,0x342e0e,0x332e0f,0x332e10,0x322e10,0x322e11,0x312e12,0x302e13,0x302e14,0x2f2e14,0x2f2e15,0x2e2d15,0x2e2e16,0x2d2e17,0x2d2d17,0x2c2d18,0x2c2d19,0x2b2d19,0x2b2d1a,0x2a2d1b,0x2a2d1c,0x292d1c,0x292d1d,0x282d1e,0x272d1f,0x272c1f,0x1e0010272c20,0x2c001b262c21,0x4d003a262c22,0x370025252c22,0x550040252c23,0x5c0046242c24,0x71005a242c25,0x78005f232c26,0x89006f232c27,0x7e0064222c27,0x8f0074222c28,0x8c0070222b28,0x9c007f222b29,0x920075212b29,0xa20083212b2a,0xb0008f212b2b,0xb60093202b2c,0xc3009f202b2d,0xbb00981f2b2d,0xc900a31f2b2e,0xc600a01f2a2e,0xd600ae1f2b2f,0xd800ae1e2a30,0xe400b81e2a31,0xf000c21e2a32,0xfc00cb1e2a33,0x10100cf1d2a34,0x10c00d81d2a35,0x10900d41d2935,0x11400dd1d2936,0x11f00e51d2937,0x12a00ed1d2938,0x13400f41d2939,0x13100f11d2839,0x13e00fc1d293a]
  | 83 => #[0x13b00f81d283a,0x14000fc1e283a,0x14a01031e283b,0x154010a1e283c,0x158010e1f283c,0x16201141f283d,0x15f01101f273d,0x163011420273d,0x16d011a20273e,0x171011e21273e,0x172011d22263e,0x17b012322263f,0x17f012623263f,0x183012a24263f,0x188012d25263f,0x185012925253f,0x18c013026263f,0x189012c26253f,0x18d012f27253f,0x191013228253f,0x194013529253f,0x192013129243f,0x19001342a253e,0x18d012f2a243e,0x19101322b243e,0x19501362c243e,0x19101342d243d,0x19501372e243d,0x19101362f243c,0x18e01322f233c,0x192013530233c,0x196013831233c,0x18e013431233b,0x192013732233b,0x18e013633233a,0x18f013434223a,0x18c0133352239,0x184012f352238,0x1880132362238,0x1850132372237,0x17d012e372236,0x1810131382236,0x17f012d382136,0x17c012c392135,0x1740128392134,0x178012b3a2134,0x17101273a2133,0x175012b3b2133,0x16e01273b2132,0x172012a3c2132,0x16b01263c2131,0x16901223c2031,0x16d01263d2031,0x16601223d2030,0x15f011e3d202f,0x16401223e202f,0x15d011e3e202e,0x16101213f202e,0x15a011d3f202d,0x153011a3f202c,0x158011d40202c,0x14f0116401f2b,0x1480112401f2a,0x14c0115411f2a]
  | 84 => #[0x1460111411f29,0x13f010d411f28,0x13c010d421f27,0x1360109421f26,0x12f0105421f25,0x12d0102421e25,0x1320106431e25,0x12b0101431e24,0x12500fd431e23,0x11e00f9431e22,0x11800f5431e21,0x11c00f9441e21,0x11600f5441e20,0x11000f0441e1f,0x10800ea441d1e,0x10200e5441d1d,0xfb00e1441d1c,0xf500dc441d1b,0xee00d8441d1a,0xe800d3441d19,0xe200ce441d18,0xdb00c9441d17,0xda00c8441c17,0xd400c3441c16,0xce00be441c15,0xc800b9441c14,0xc100b4441c13,0xbb00af441c12,0xb500aa441c11,0xaf00a5441c10,0xa900a0441c0f,0xa800a0441b0f,0xa2009b441b0e,0x9a0092431b0e,0x94008d431b0d,0x8e0088431b0c,0x880083431b0b,0x82007e431b0a,0x7c0079431b09,0x6b0068421b08,0x650063421b07,0x650062421a07,0x5f005d421a06,0x590058421a05,0x430042411a04,0x3d003d411a03,0x180018401a02,0xd000d401901,0xd000d401a01,0x401a00,0x3f1900,0x3e1901,0x3e1902,0x3d1903,0x3d1904,0x3c1805,0x3c1806,0x3c1807,0x3b1807,0x3b1808,0x3a1809,0x3a180a,0x39180a,0x39180b]
  | 85 => #[0x39180c,0x38180d,0x38170d,0x37170e,0x37170f,0x36170f,0x361710,0x361711,0x351711,0x351712,0x341712,0x341713,0x331714,0x331715,0x321615,0x321616,0x311617,0x301618,0x301619,0x2f161a,0x2f151a,0x2e161b,0x2e161c,0x2d151c,0x2c151d,0x2c151e,0x2b151f,0x2a1520,0x291521,0x291421,0x281422,0x281423,0x271423,0x271424,0x261424,0x261425,0x251425,0x251426,0x241426,0x241427,0x231428,0x231328,0x231329,0x221329,0x21132a,0x1e000721132b,0x20132b,0x27000c20132c,0x1f132c,0x3000101f132d,0x1e132d,0x3700141e132e,0x2200081e122e,0x2c000d1d122f,0x1c122f,0x3500111c1230,0x1b1230,0x3c00151b1231,0x1900041a1231,0x1a1131,0x4400191a1232,0x4b001d191233,0x390012191133,0x410016181134]
  | 86 => #[0x220007171134,0x48001a171135,0x50001d161136,0x3c0011161036,0x580021161037,0x440015151037,0x5e0024151038,0x4c0019141038,0x640027141039,0x53001d131039,0x6a002a13103a,0x59001f130f3a,0x6f002b130f3b,0x600022120f3b,0x630022120e3c,0x660025110f3c,0x530019110e3c,0x690025110e3d,0x5a001c100e3d,0x700026100d3f,0x5b0019100c3f,0x3e000c100b3f,0x30000100b3e,0x100a3e,0x110a3e,0x110a3d,0x11093d,0x120a3d,0x12093d,0x12093c,0x13093c,0x14093b,0x15083b,0x15083a,0x16083a,0x160839,0x170839,0x180838,0x180837,0x190737,0x1a0736,0x1b0736,0x1b0735,0x1c0735,0x1c0634,0x1d0634,0x1d0633,0x1e0633,0x1e0632,0x1f0631,0x200631,0x200630,0x210630,0x21052f,0x22052f,0x23052e,0x23052d,0x24052d,0x24052c,0x25042c,0x25042b,0x26042b,0x26042a,0x27042a]
  | 87 => #[0x270429,0x280429,0x280428,0x290427,0x290426,0x2a0426,0x2a0325,0x2b0325,0x2b0324,0x2c0324,0x2c0323,0x2d0323,0x2d0322,0x2e0321,0x2e0221,0x2e0320,0x2f0320,0x2f021f,0x30021f,0x30021e,0x31021d,0x31021c,0x32021c,0x32021b,0x33021a,0x33011a,0x340119,0x340118,0x340117,0x350117,0x360116,0x360115,0x360015,0x370114,0x370113,0x380012,0x380011,0x390011,0x390010,0x39000f,0x3a000f,0x3a000e,0x3a000d,0x3b000c,0x3b000b,0x3b000a,0x3c000a,0x3c0009,0x3c0008,0x3d0008,0x3d0007,0x3d0006,0x3e0005,0x3e0004,0x3e0003,0x3e0002,0x3f0002,0x3f0001,0x400000,0x68000e400117,0x6c001d3f0217,0x70001d3f0218,0x75001d3f0219,0x79001d3f021a]
  | 88 => #[0x7d001d3f021b,0x89002a3d031f,0x8e002a3d0320,0x8900293c0321,0x8e00293c0322,0x8a00283b0323,0x9700353b0423,0x9c00363b0424,0xa200363b0425,0x9900343a0425,0x9f00353a0426,0xa400353a0427,0x9c0033390427,0xa10034390428,0x9e0032380429,0xb1004038052a,0xa9003e37052a,0xaf003f37052b,0xa7003c36052b,0xad003d36052c,0xab003c35052d,0xbe004935062e,0xb6004734062e,0xbd004834062f,0xb5004533062f,0xbc0047330630,0xc20048330631,0xbb0045320631,0xba0044310632,0xb90043300633,0xc6004f300733,0xc6004e2f0734,0xbe004a2e0734,0xc5004c2e0735,0xc5004b2d0736,0xd100572d0836,0xd200562c0837,0xcb00532b0837,0xd200552b0838,0xcb00522a0838,0xd300542a0839,0xcc0051290839,0xcd005028083a,0xd8005c28093a,0xd2005827093a,0xd9005b27093b,0xd3005826093b,0xd4005725093c,0xd9005f240a3c,0xc6005023093c,0xd2005b230a3c,0xda005e230a3d,0xd4005b220a3d,0xcd0057210a3d,0xd5005a210a3e,0xda0061200b3e,0xd3005d1f0b3e,0xd5005d1e0b3f,0xce00591d0b3f,0xd900641d0c3f,0xd200601c0c3f,0xcb005b1b0c3f,0xd600651b0d3f,0xcf00611a0d3f]
  | 89 => #[0xc7005c190d3f,0xc00057180d3f,0xb40051180d3e,0xbf005c180e3e,0xb70056170e3e,0xab004f170e3d,0xb60059170f3d,0xaa0052170f3c,0xa0004b160f3c,0x9d004d16103b,0x8f004416103a,0x8a0042171039,0x7f003a161039,0x7a0037171038,0x750036171137,0x610029171136,0x700033181136,0x5b0026181135,0x520021181234,0x28000a191232,0x1a1230,0x2a000c1b1330,0x1b132f,0x1c132e,0x1c132d,0x1d132d,0x1d132c,0x1e132c,0x1e132b,0x1f132a,0x1f142a,0x1f1429,0x201429,0x201428,0x211427,0x221426,0x231425,0x231424,0x241524,0x241523,0x251522,0x251521,0x261521,0x271520,0x27151f,0x28161e,0x29151d,0x29161c,0x2a161c,0x2a161b,0x2b161a,0x2b1619,0x2c1619,0x2c1618,0x2d1717,0x2e1716,0x2e1715,0x2f1715,0x2f1714,0x301714,0x301713,0x311712,0x321711,0x321710]
  | 90 => #[0x331810,0x33180f,0x34180e,0x34180d,0x35180d,0x35180c,0x36180c,0x36180b,0x37180a,0x381809,0x381808,0x391908,0x391907,0x3a1906,0x3a1905,0x3b1905,0x3b1904,0x3c1903,0x3d1902,0x3d1a01,0x3e1a01,0x3f1a00,0x380038411a01,0x380038411a02,0x50004f421a03,0x540053421a04,0x630062431b04,0x670066431b05,0x770076441b06,0x7c007a441b07,0x8b0088451b08,0x980095461b09,0x9d0099461b0a,0xaa00a5471b0b,0xaf00a9471b0c,0xb700b0481c0c,0xbb00b4481c0d,0xc000b8481c0e,0xcc00c3491c0f,0xd700cd4a1c10,0xdc00d14a1c11,0xe100d44a1c12,0xe700da4b1c12,0xec00de4b1c13,0xf700e64c1c14,0xf700e84c1d14,0xfd00eb4c1d15,0x10700f44d1d16,0x10c00f74d1d17,0x11100fb4d1d18,0x11600ff4e1d18,0x11b01034e1d19,0x12001064e1d1a,0x12a010d4f1d1b,0x13001134f1e1c,0x13601164f1e1d,0x13a011a501e1d,0x13f011d501e1e,0x1450120501e1f,0x14a0123501e20,0x14e0126511e20,0x1540129511e21,0x159012c511e22,0x15e012f511e23]
  | 91 => #[0x1600132511f23,0x1690138521f24,0x16f013a521f25,0x174013d521f26,0x17a013f521f27,0x17f0142521f28,0x1850144521f29,0x1860148522029,0x190014d53202a,0x195014f53202b,0x19b015153202c,0x1a1015353202d,0x1a6015553202e,0x1ac015753202f,0x1a9015552202f,0x1ab015a52212f,0x1b1015c522130,0x1b7015e522131,0x1bd0160522132,0x1c20161522133,0x1c80163522134,0x1c50161512134,0x1c80167512234,0x1ce0168512235,0x1d4016a512236,0x1d7016a502237,0x1dd016c502238,0x1da016a4f2238,0x1dc01704f2338,0x1e301714f2339,0x1e001704e2339,0x1e601724e233a,0x1e301704d233a,0x1ea01724d233b,0x1e701704c233b,0x1f001774c243c,0x1ed01764b243c,0x1f301784b243d,0x1f101764a243d,0x1f4017749243e,0x1f2017548243e,0x1f4017a48253e,0x1ef017447243e,0x1f1017947253e,0x1f8017b47253f,0x1f5017946253f,0x1f3017845253f,0x1f0017644253f,0x1f2017b44263f,0x1ed017543253f,0x1f0017943263f,0x1ed017842263f,0x1ea017641263f,0x1e7017440263f,0x1e401723f263f,0x1e701773f273f,0x1e401753e273f,0x1d9016f3d273e,0x1d6016d3c273e,0x1d3016b3b273e,0x1c801653a273d,0x1ca01693a283d,0x1c7016739283d,0x1bc016038283c]
  | 92 => #[0x1b9015e37283c,0x1b1015a37283b,0x1ad015736283b,0x1b0015b36293b,0x1a4015335293a,0x19d014f352939,0x199014c342939,0x1910147342938,0x18d0144332938,0x185013f332937,0x1790136322936,0x17b0139322a36,0x16f0130312a35,0x167012b312a34,0x15a0121302a33,0x151011b302a32,0x14b0118302b31,0x13b010a2f2a30,0x13d010d2f2b30,0x13501072f2b2f,0x12c01002f2b2e,0x12300f92f2b2d,0x11a00f22f2b2c,0x11000ea2f2b2b,0x10b00e52e2b2b,0x10300e02e2c2a,0x10900e52f2c2a,0xff00de2f2c29,0xf900d82e2c29,0xef00d02e2c28,0xf600d62f2c28,0xec00cd2f2c27,0xdb00be2e2c26,0xe200c52f2c26,0xd700bc2f2c25,0xcd00b32f2c24,0xc200aa2f2c23,0xb600a02f2c22,0xb800a22f2d22,0xac00972f2d21,0xa0008c2f2d20,0xa90095302d20,0x9d008a302d1f,0x90007e302d1e,0x820072302d1d,0x7f0070312d1c,0x700062312d1b,0x5f0052312d1a,0x610054312e1a,0x5f0053322e19,0x49003e322d18,0x4b0040322e18,0x310027322e17,0x49003f332e17,0x2f0026332e16,0x332e15,0x342e14,0x342e13,0x342e12,0x352e11,0x352e10,0x362f0f,0x362e0e,0x372f0d]
  | 93 => #[0x372f0c,0x382f0b,0x382f0a,0x392f09,0x3a2f08,0x3a2f07,0x3b2f07,0x3b2f06,0x3c3005,0x3c3004,0x3d2f03,0x3d3003,0x3d3002,0x3e3000,0xf000f403001,0x40003f413003,0x570056423004,0x6a0069433105,0x7b007a443106,0x8a0089453107,0x9e009c463109,0xa400a146310a,0xb100ae47310b,0xc300bf48310d,0xd000ca49310e,0xf200eb4c3211,0xf800f04c3212,0x10300fa4d3213,0x118010d4f3215,0x1220116503216,0x128011b503217,0x1320124513218,0x142013152321a,0x146013553321a,0x14c013a53321b,0x14c013b53331b,0x156014354331c,0x15c014854331d,0x165015055331e,0x16f015856331f,0x178015f573320,0x1820167583321,0x187016b583322,0x1910173593323,0x19a017a5a3324,0x1a0017e5a3325,0x1a901855b3326,0x1b2018c5c3327,0x1b3018d5c3427,0x1bc01945d3428,0x1c201985d3429,0x1c5019a5e3429,0x1cb019e5e342a,0x1ce01a15f342a,0x1d401a55f342b,0x1dd01ab60342c,0x1e301ae60342d,0x1e601b061342d,0x1ec01b461342e,0x1f401ba62342f,0x1fc01bf623530,0x1fe01c1633530,0x1fd01bf633430,0x20401c5633531]
  | 94 => #[0x20d01ca643532,0x21301cd643533,0x21601cf653533,0x21c01d2653534,0x22201d5653535,0x22501d6663535,0x22b01d9663536,0x23101dc663537,0x23401dd673537,0x23501e0673637,0x23b01e3673638,0x23a01e0673538,0x24101e6673639,0x24401e7683639,0x24a01ea68363a,0x25001ec68363b,0x25701ee68363c,0x25d01f068363d,0x25f01f468373d,0x26501f668373e,0x26301f567373e,0x26901f767373f,0x26701f566373f,0x26901f966383f,0x26501f465373f,0x26601f865383f,0x26401f664383f,0x26201f563383f,0x25b01f363383e,0x25901f162383e,0x25701f061383e,0x25501ee60383e,0x24e01eb60383d,0x24c01ea5f383d,0x24d01ed5f393d,0x24b01eb5e393d,0x24401e85e393c,0x24201e75d393c,0x23901e25c393b,0x23601e05b393b,0x23001dd5b393a,0x22d01db5a393a,0x21b01d0583938,0x21801ce573938,0x21101ca573937,0x20f01c8563937,0x20801c4563936,0x20601c4553a36,0x1fc01bc543935,0x1fd01be543a35,0x1f301b7533a34,0x1ea01b1523a33,0x1e001aa513a32,0x1d601a3503a31,0x1cf019e503a30,0x1cc019b4f3a30,0x1c501974f3a2f,0x1c201944e3a2f,0x1bb018f4e3a2e,0x1b8018c4d3a2e,0x1b101874d3a2d,0x1ae01844c3a2d,0x1a7017f4c3a2c,0x19d01774b3a2b]
  | 95 => #[0x19601724b3a2a,0x18b016a4a3a29,0x1880166493a29,0x1820162493b28,0x17b015d493b27,0x1760158483a27,0x1700154483b26,0x165014b473b25,0x15e0145473b24,0x15a0141463b24,0x153013b463b23,0x14b0135463b22,0x140012b453b21,0x1390125453b20,0x1340121443b20,0x12d011b443b1f,0x1260114443b1e,0x11a010a433b1d,0x1120103433b1c,0x10b00fd433b1b,0x10500f8423b1b,0xfe00f1423b1a,0xf600ea423b19,0xef00e3423b18,0xe900de413b18,0xe100d7413b17,0xd900d0413b16,0xd200c9413c15,0xca00c2413c14,0xbb00b4403c13,0xb300ac403c12,0xaa00a4403c11,0xa2009c403c10,0x990094403c0f,0x8600823f3c0e,0x7c00793f3c0d,0x7300703f3c0c,0x6900663f3c0b,0x5e005c3f3c0a,0x5400523f3c09,0x4800473f3c08,0x3c003b3f3c07,0x2e002d3f3c06,0x1c001b3f3c05,0x3f3c04,0x3f3c03,0x3f3c02,0x3f3c01,0x570056413c06,0x830080423c0a,0xa2009e433c0d,0xbf00ba443c10,0xc700c1443c11,0xd400ce453c12,0xdb00d4453c13,0x12f0120493d1c,0x13a012a4a3d1d,0x14501344b3d1e,0x14c01394b3d1f,0x15701434c3d20,0x161014c4d3d21,0x16801524d3d22,0x16c01554e3d22,0x173015b4e3d23]
  | 96 => #[0x17d01634f3d24,0x187016c503d25,0x18e0171503d26,0x1910174513d26,0x1980179513d27,0x1a20182523d28,0x1ac018a533d29,0x1b50191543d2a,0x1bc0196543d2b,0x1c6019e553d2c,0x25501ff653e3b,0x2600206673e3c,0x269020a683e3d,0x26b020c693e3d,0x1a20185583d25,0x18e0175563d23,0x1750160543d20,0x16b0157533d1f,0x161014f523d1e,0x15a0149523d1d,0x1500140513d1c,0x13c012e4f3d1a,0x12b011f4e3d18,0x10300fb4b3d14,0xf200eb4a3d12,0xc600c2473d0e,0x3a3c0c,0x1b00183a3c0d,0x490045393c10,0x5a0054383c12,0x6a0063383c13,0x770070383c14,0x84007c383c15,0x910088383c16,0x9e0094373c18,0xa9009e373c19,0xb400a8373c1a,0xc900bb373c1c,0xdd00cd373c1e,0x11400fd373b24,0x12b0111383b26,0x1330119383b27,0x13c0120383b28,0x1450127383b29,0x1520132393b2a,0x15a0139393b2b,0x1620140393b2c,0x16701443a3b2c,0x16f014a3a3b2d,0x17701513a3b2e,0x17b01543b3b2e,0x183015b3b3b2f,0x18b01613b3b30,0x18f01643c3b30,0x197016a3c3b31,0x19f01703c3b32,0x1a301743d3b32,0x1ab01793d3b33,0x1b501803e3a34,0x1be01883e3b35,0x1c001893f3a35,0x1c8018e3f3a36,0x1cb0191403a36,0x1d30196403a37]
  | 97 => #[0x1d60199413a37,0x1de019e413a38,0x1e001a1423a38,0x1e801a5423a39,0x1eb01a8433a39,0x1f501af443a3a,0x20001b6453a3b,0x20201b8463a3b,0x20a01bd463a3c,0x20c01bf473a3c,0x21801c449393d,0x21a01c74a393d,0x22601ce4c393e,0x22901d04d393e,0x24001de54383f,0x24201df55383f,0x23d01de56383e,0x24001e057383e,0x23b01de58383d,0x23e01e059383d,0x23701dd59383c,0x23501da59373c,0x23101d85a373b,0x22a01d55a373a,0x22d01d75b373a,0x22601d45b3739,0x21f01d15b3738,0x21901cd5b3737,0x21b01cf5c3737,0x21501cc5c3736,0x20d01c65c3635,0x20601c25c3634,0x20001bf5c3633,0x1f901bb5c3632,0x1f701b95b3632,0x1f001b55b3631,0x1ea01b25b3630,0x1e301ae5b362f,0x1dd01aa5b362e,0x1d701a65b362d,0x1d601a45b352d,0x1d401a35a362d,0x1ce019f5a362c,0x1c6019a5a352b,0x1c001965a352a,0x1b7018f593529,0x1b1018b593528,0x1a1017f583526,0x19b017b583525,0x1920173573524,0x1820167563522,0x17c0163563521,0x162014d54341e,0x153014053341c,0x143013352341a,0x1330126513418,0x129011d503417,0xc500c149330c,0x850084453206,0x2d2f18,0x1a000e292f1e,0x28001a282f1f,0x210013282e1f,0x520040272f21]
  | 98 => #[0x72005c252e24,0x84006c252e25,0x890071242e26,0x9f0084232e28,0x9c0081232d28,0xb00092222d2a,0xc300a1212d2c,0xd000ad212d2d,0xd600b0202d2e,0xe200bb202d2f,0xee00c5202d30,0xeb00c2202c30,0xf000c51f2c31,0xfc00cf1f2c32,0x10700d81f2c33,0x11200e01f2c34,0x11d00e91f2c35,0x12800f11f2c36,0x12500ee1f2b36,0x12f00f51f2b37,0x13900fd1f2b38,0x14301041f2b39,0x14d010c1f2b3a,0x14b01081f2a3a,0x15c0117202b3b,0x1590113202a3b,0x163011a202a3c,0x167011d212a3c,0x1700124212a3d,0x1750127222a3d,0x172012422293d,0x17f012d23293e,0x183013024293e,0x18c013624293f,0x190013925293f,0x194013d26293f,0x19d014229283f,0x1a101452a283f,0x19e01412a273f,0x1a201442b273f,0x1a601472c273f,0x1a101452d273e,0x1a501482e273e,0x1a601472f263e,0x19e01432f263d,0x1a2014630263d,0x1a6014931263d,0x19e014431263c,0x1a1014732263c,0x1a5014a33263c,0x1a3014633253c,0x19e014633263b,0x1a1014934263b,0x19f014534253b,0x1a2014835253b,0x19b014435253a,0x19f014736253a,0x19b0146372539,0x1950141382438,0x1970145382538,0x1910140392437,0x18e013f3a2436,0x19201423b2436,0x18b013e3b2435]
  | 99 => #[0x187013d3c2434,0x184013d3d2433,0x18201393d2333,0x17b01353d2332,0x17f01383e2332,0x17801343e2331,0x17c01383f2331,0x17501343f2330,0x16e01303f232f,0x172013340232f,0x16b012f40232e,0x166012b41222d,0x15f012741222c,0x15c012642222b,0x156012242222a,0x1530122432229,0x14c011d432228,0x1440116432127,0x1410116442126,0x13b0112442125,0x134010d442124,0x12e0109442123,0x1270104442122,0x12c0109452122,0x1250104452121,0x1240102452021,0x11d00fe452020,0x11700f945201f,0x11100f545201e,0x10a00f045201d,0x10400eb45201c,0xfe00e745201b,0xf700e245201a,0xf000dc451f19,0xea00d7451f18,0xe300d2451f17,0xdd00cd451f16,0xd700c8451f15,0xd100c3451f14,0xcb00be451f13,0xc400b9451f12,0xc400b8451e12,0xbe00b3451e11,0xb800ae451e10,0x9e0098441e0d,0x980093441e0c,0x770074431d08,0x3c1c04,0x3a1b08,0x381b0c,0x371a0d,0x341a12,0x331a13,0x311916,0x301917,0x2f1918,0x2f1919,0x2e191a,0x2e181a,0x2d181b,0x2c181c,0x2b181e,0x2a181f,0x291820]
  | 100 => #[0x281821,0x281721,0x261723,0x241725,0x231727,0x221628,0x211629,0x20162a,0x1f162b,0x3b001a1f162c,0x3c00191d152e,0x28000c1b152f,0x4d0021191432,0x540025181433,0x78002b120d3e,0x730029130d3d,0x5b001b140c3c,0x560019150c3b,0x510015160b3b,0x4c0014170b3a,0x480012180b39,0x430010190b38,0x3e000f1a0b37,0x1000011a0a37,0x38000b1b0a37,0x34000a1c0a36,0x3000091d0a35,0x1d0934,0x2d00081e0a34,0x1f0933,0x200932,0x210931,0x220930,0x23082f,0x24082e,0x25082d,0x26082c,0x27082b,0x27082a,0x28072a,0x290729,0x290728,0x2a0728,0x2a0727,0x2b0726,0x2c0625,0x2d0624,0x2e0623,0x2e0622,0x2f0621,0x300620,0x30061f,0x31051f,0x31051e,0x32051d,0x33051c,0x33051b,0x34051a,0x34041a,0x350418,0x360417,0x370415,0x380413,0x3a0310]
  | 101 => #[0x3b030d,0x3b020d,0x3c030b,0x3e0206,0x400007,0x400008,0x400009,0x40000a,0x40000b,0x40000c,0x40000d,0x40000e,0x40000f,0x400010,0x3f0013,0x3f0014,0x3f0016,0x67001336022a,0x5a000f35022a,0x61001135022b,0x5c000f34022c,0x56000d33022d,0x5e000f33022e,0x72001932032e,0x79001b32032f,0x58000d32022f,0x6e001731032f,0x760019310330,0x720018300331,0x6f00162f0332,0x6b00152e0333,0x8600222e0433,0x8400212d0434,0x7a001d2c0434,0x8200202c0435,0x78001c2b0435,0x81001e2b0436,0x76001b2a0436,0x7f001d2a0437,0x740019290437,0x8d0027290537,0x95002a290538,0x8c0026280538,0x940028280539,0x8b0025270539,0x810021260539,0x8a002426053a,0x9f003126063a,0x96002d25063a,0x96002c24063b,0x8d002823063b,0x8d002722063c,0x83002321063c,0x98003021073c,0x98002f20073d,0x8f002b1f073d,0x99002f1f073e,0xa300371e083e,0x9900321d083e,0x9b00321c083f,0x92002d1b083f,0x90003019093f,0x86002a18093f,0x8e0031170a3f]
  | 102 => #[0x83002b160a3f,0x730024160a3e,0x860030160b3e,0x690021150b3d,0x7c002d150c3d,0x6b0024150c3c,0x6a0025150d3b,0x55001a150d3a,0x3a000d150d39,0x32000a160d38,0x2b0008160e37,0x160e36,0x170e35,0x180e33,0x180f33,0x190f31,0x3c1604,0x540053421804,0x6b0069431806,0x8f008b451809,0xae00a747190c,0xc400ba48190f,0xcf00c4491910,0xd400c7491911,0xe000d24a1a12,0xef00dd4b1914,0xf000df4b1a14,0xff00ea4c1a16,0x10400ee4c1a17,0x11300f94d1a19,0x11500fb4d1b19,0x12401054e1b1b,0x12901084e1b1c,0x13801124f1b1e,0x13d01144f1b1f,0x14201174f1b20,0x14d0120501c21,0x1520123501c22,0x1580125501c23,0x15d0127501c24,0x166012d511c25,0x16c012f511c26,0x1710131511c27,0x1730135511d27,0x1790137511d28,0x17e0139511d29,0x184013b511d2a,0x189013d511d2b,0x18f013f511d2c,0x1950141511d2d,0x1970146511e2d,0x19c0148511e2e,0x1a20149511e2f,0x1a8014b511e30,0x1a50149501e30,0x1aa014b501e31,0x1b0014c501e32,0x1b80153501f33,0x1bb01534f1f34,0x1c101554f1f35,0x1c701564f1f36,0x1ca01564e1f37,0x1cd015c4e2037,0x1d3015e4e2038]
  | 103 => #[0x1d0015c4d2038,0x1d6015e4d2039,0x1d3015c4c2039,0x1d9015e4c203a,0x1d6015c4b203a,0x1df01644b213b,0x1dc01624a213b,0x1e301644a213c,0x1e0016249213c,0x1e3016348213d,0x1e1016147213d,0x1e3016747223d,0x1e7016746223e,0x1e4016645223e,0x1e1016444223e,0x1e8016644223f,0x1e5016443223f,0x1e2016741233f,0x1e0016540233f,0x1dc01633f233f,0x1d901643d243f,0x1d501623c243f,0x1d201603b243f,0x1cb015d3b243e,0x1c8015b3a243e,0x1ca015f3a253e,0x1c7015d39253e,0x1c4015839243e,0x1c3015b38253e,0x1bc015738253d,0x1b9015537253d,0x1b5015236253d,0x1b8015636263d,0x1ad015035263c,0x1aa014c35253c,0x196014233263a,0x192013f32263a,0x18a013a322639,0x18c013e322739,0x189013b312739,0x1810136312738,0x174012d302737,0x16c0128302736,0x16801252f2736,0x160011f2f2735,0x16201222f2835,0x159011d2f2834,0x15501192e2834,0x14c01132e2833,0x144010d2e2832,0x13b01072e2831,0x13601022d2831,0x12d00fc2d2830,0x12f00fe2d2930,0x12600f82d292f,0x11b00ee2d282e,0x11d00f12d292e,0x11400ea2d292d,0x10a00e22d292c,0x10100db2d292b,0xf700d32d292a,0xed00cb2d2929,0xe500c52d2a28,0xda00bc2d2a27]
  | 104 => #[0xd000b32d2a26,0xc500a92d2a25,0xb900a02d2a24,0xc100a72e2a24,0xb6009d2e2a23,0xaa00932e2a22,0x9f008a2e2b21,0x92007e2e2b20,0x90007c2e2a20,0x8f007c2f2b1f,0x81006f2f2b1e,0x7200612f2b1d,0x6f005f302b1c,0x5d004f302b1b,0x48003b302b1a,0x46003a312b19,0x28001e312b18,0x2c0022312c18,0x312c17,0x322c16,0x322c15,0x332c14,0x332c13,0x342c11,0x352c0f,0x362d0d,0x372d0b,0xab00a8472f0a,0xc900c5492f0d,0xd500d04a2f0e,0xe100db4b300f,0xf100ea4c2f11,0x10700fe4e3013,0x13b012b523019,0x14f013d54311b,0x15e014955311d,0x189016c593122,0x1a2017f5b3225,0x1e201ac60332d,0x1f101b561332f,0x20801c2633332,0x21701ca643334,0x22101d2653435,0x23601db663438,0x24501e167343a,0x24d01e767353b,0x24b01e367343b,0x25301e967353c,0x25901eb67353d,0x25f01f066363e,0x25d01ec66353e,0x25f01ee63363f,0x25d01ec62363f,0x25e01f062373f,0x25c01ef61373f,0x25101e95f373e,0x24f01e85e373e,0x24601e35d373d,0x23c01df5c373c,0x23a01dd5b373c,0x23c01e05b383c,0x23201db5a383b,0x23001da59383b,0x22401d257383a]
  | 105 => #[0x21d01cf573839,0x21401c9563838,0x21101c7553838,0x20801c1543837,0x20101bd543836,0x1fe01bb533836,0x1f501b5523835,0x1eb01ae513834,0x1ed01b1513934,0x1e301aa503933,0x1d901a34f3932,0x1cf019c4e3931,0x1c801974e3930,0x1c501944d3930,0x1be018f4d392f,0x1bb018d4c392f,0x1b401884c392e,0x1aa01804b392d,0x19f01784a392c,0x195016f49392b,0x18e016a49392a,0x1830162483929,0x17a015a473a28,0x1720155473a27,0x1710153473927,0x16b014f473a26,0x167014b463a26,0x1600146463a25,0x155013c453a24,0x14e0136453a23,0x142012c443a22,0x13b0126443a21,0x1370122433a21,0x12f011c433a20,0x1280115433a1f,0x11c010a423a1e,0x1140104423a1d,0x10c00fd423a1c,0x10000f2413a1b,0xf800eb413a1a,0xf000e4413a19,0xe200d7403a18,0xda00d0403a17,0xd200c9403a16,0xcb00c2403b15,0xc300bb403b14,0xb200ab3f3b13,0xa900a33f3b12,0xa1009b3f3b11,0x9800923f3b10,0x8f008a3f3b0f,0x830081423d0a,0xa2009f433d0d,0xc000ba443d10,0xc700c1443d11,0xd500ce453d12,0xdc00d4453d13,0xe900e1463d14,0xf000e7463d15,0x10300f9473d17,0x10f0104483d18,0x116010a483d19,0x1210114493d1a,0x128011a493d1b]
  | 106 => #[0x1e401b5583e2f,0x1ed01bc593e30,0x1f701c35a3e31,0x1fd01c75a3e32,0x20701ce5b3e33,0x20901d05c3e33,0x21301d75d3e34,0x21c01dd5e3e35,0x22501e35f3e36,0x22801e5603e36,0x22e01e8603e37,0x23801ee613e38,0x23a01f0623e38,0x24101f3623e39,0x24301f5633e39,0x24c01fa643e3a,0x21401da633d32,0x20b01d4623d31,0x20201cd613d30,0x1f901c7603d2f,0x1e001b65e3d2c,0x1d701af5d3d2b,0x1ce01a85c3d2a,0x1c401a05b3d29,0x1bb01995a3d28,0x198017d573d24,0x17e0168553d21,0x8f008d443c09,0x780076433c07,0x3e3c03,0x3b3c09,0x3b3c0a,0x480044393b10,0x690062383b13,0x77006f383b14,0x84007b383b15,0x900087383b16,0x9d0093373b18,0xa8009d373b19,0xb300a7373b1a,0xbe00b1373b1b,0xc800ba373b1c,0xd200c3373b1d,0xdc00cc373b1e,0xe600d5373b1f,0xef00dd373b20,0xf800e6373b21,0x10200ee373b22,0x10b00f6373b23,0x11300fc373a24,0x11d0105373b25,0x12a0110383a26,0x1320117383a27,0x13b011e383a28,0x1430125383a29,0x1500131393a2a,0x1590137393a2b,0x161013e393a2c,0x16501423a3a2c,0x16e01483a3a2d,0x176014f3a3a2e,0x17a01533b3a2e,0x18201593b3a2f,0x18a015f3b3a30]
  | 107 => #[0x18e01633c3a30,0x19601683c3a31,0x19e016e3c3a32,0x1a101723d3a32,0x1a901773d3a33,0x1b3017e3e3934,0x1bd01863e3a35,0x1bf01873f3935,0x1c6018c3f3936,0x1ca018f403936,0x1d10194403937,0x1d40197413937,0x1dc019c413938,0x1df019e423938,0x1e701a3423939,0x1e901a5433939,0x1f401ac44393a,0x1fe01b345393b,0x20101b646393b,0x20801ba46393c,0x20b01bc47393c,0x20901b947383c,0x21601c249383d,0x21801c44a383d,0x22501cb4c383e,0x22701cd4d383e,0x23301d54f383f,0x23e01da54373f,0x24001dc55373f,0x23c01db56373e,0x23e01dc57373e,0x23c01d957363e,0x23801d858363d,0x23a01da59363d,0x23401d759363c,0x22301ce5b3539,0x22501d15b3639,0x21c01cb5b3538,0x21601c85b3537,0x21801ca5c3537,0x21201c65c3536,0x20b01c35c3535,0x20501c05c3534,0x1ff01bc5c3533,0x1f701b65c3432,0x1f801b95c3532,0x1f501b75b3532,0x1ee01b15b3431,0x1e701ad5b3430,0x1e101a95b342f,0x1db01a65b342e,0x1d501a25b342d,0x1d2019f5a342d,0x1cb019c5a342c,0x1c501985a342b,0x1bf01945a342a,0x1b6018d593429,0x1b5018b593329,0x1af0187593328,0x19f017c583326,0x1990178583325,0x1900171573324,0x1810165563322,0x17b0160563321]
  | 108 => #[0x162014c54331e,0x161014b54321e,0x151013e53321c,0x10d01034e3114,0xc400c149310c,0x850084453006,0x2d2d18,0x292d1e,0x17000b282d1f,0x20000282c1f,0x460034272c21,0x6b0055252c24,0x7e0066252c25,0x84006b242c26,0x99007e232c28,0x97007a232b28,0xab008c222b2a,0xbe009b212b2c,0xcb00a7212b2d,0xd000aa202b2e,0xce00a7202a2e,0xdd00b5202b2f,0xe600bb202a30,0xeb00bf1f2a31,0xf700c81f2a32,0x10200d11f2a33,0x10d00da1f2a34,0x11800e21f2a35,0x11500df1f2935,0x12000e71f2936,0x12a00ef1f2937,0x13400f61f2938,0x13e00fd1f2939,0x13b00fa1f2839,0x14801041f293a,0x14501011f283a,0x153010c20283b,0x15d011220283c,0x161011621283c,0x16b011c21283d,0x168011821273d,0x16c011c22273d,0x175012222273e,0x179012523273e,0x17e012924273e,0x17b012424263e,0x190013327263f,0x193013728263f,0x19801382a253f,0x19c013b2b253f,0x19d013a2c243f,0x1a0013e2c253f,0x198013a2c253e,0x19901382d243e,0x19d013b2e243e,0x1a0013e2f243e,0x199013a2f243d,0x19c013d30243d,0x1a0014031243d,0x198013c31243c,0x19a013a32233c,0x19d013d33233c,0x196013933233b,0x19d013f35233b]
  | 109 => #[0x196013b35233a,0x19a013e36233a,0x197013a36223a,0x1930139372239,0x1900138382238,0x18d0138392237,0x18901373a2236,0x18b01363b2136,0x18401323b2135,0x18001323c2134,0x17d01313d2133,0x176012d3d2132,0x17b01313e2132,0x174012d3e2131,0x176012c3f2031,0x16f01293f2030,0x16801253f202f,0x16c012840202f,0x165012540202e,0x162012441202d,0x15c012041202c,0x157011c421f2b,0x1500119421f2a,0x14e0118431f29,0x1470114431f28,0x1410111431f27,0x13e0110441f26,0x138010c441f25,0x1360109441e25,0x1300105441e24,0x1290101441e23,0x12300fd441e22,0x1270101451e22,0x12100fd451e21,0x11b00f9451e20,0x11400f5451e1f,0x10d00ee451d1e,0x10700ea451d1d,0x10000e6451d1c,0xfa00e1451d1b,0xf400dd451d1a,0xee00d8451d19,0xe800d4451d18,0xe100cf451d17,0xe000cd451c17,0xda00c9451c16,0xd400c4451c15,0xce00c0451c14,0xc800bb451c13,0xc200b6451c12,0xbc00b1451c11,0xb600ad451c10,0x9d0096441b0d,0x970091441b0c,0x770074431b08,0x3c1904,0x3a1808,0x38180c,0x37170d,0x331713,0x321715,0x311616,0x301617,0x2f1618]
  | 110 => #[0x2f1619,0x2e161a,0x2e151a,0x2d161b,0x2d161c,0x2c151c,0x2b151e,0x2a151f,0x291520,0x281521,0x281421,0x261423,0x241425,0x231427,0x221328,0x211329,0x20132a,0x1f132b,0x800001d132e,0x1d122e,0x1b122f,0xf0001181133,0x260004120a3e,0x1b0002130a3d,0x13093d,0x14093c,0x16083b,0x17083a,0x180839,0x190838,0x1a0837,0x1a0737,0x1b0737,0x1c0736,0x1d0735,0x1e0634,0x1f0633,0x200632,0x210631,0x220630,0x23052f,0x24052e,0x25052d,0x26052c,0x26042c,0x27042b,0x28042a,0x290429,0x290428,0x2a0428,0x2a0427,0x2b0426,0x2c0325,0x2d0324,0x2e0323,0x2e0322,0x2f0321,0x2f0221,0x300320,0x31021f,0x31021e,0x32021d,0x33021c,0x33021b]
  | 111 => #[0x34021a,0x34011a,0x350118,0x360117,0x370115,0x370015,0x380113,0x3a0010,0x3b000d,0x3c000b,0x3e0006,0x5b000e3f0117,0x5e001b3e0217,0x63001b3e0218,0x68001c3e0219,0x6d001c3e021a,0x65001a3d021b,0x7e00273c031f,0x7900253b0320,0x7f00263b0321,0x8400273b0322,0x7a00243a0322,0x8000253a0323,0x8d00323a0423,0x8a0030390424,0x900031390425,0x8c002f380426,0x930030380427,0x89002d370427,0x8f002e370428,0x8c002c360429,0xa1003b36052a,0x98003735052a,0x9f003935052b,0x9d003734052c,0x9b003533052d,0xaf004333062e,0xa6004032062e,0xad004232062f,0xa5003e31062f,0xac0040310630,0xab003f300631,0xab003e2f0632,0xaa003c2e0633,0xb700482e0733,0xb700472d0734,0xaf00432c0734,0xb700462c0735,0xaf00422b0735,0xb700452b0736,0xc300502b0836,0xbc004d2a0836,0xc4004f2a0837,0xbc004c290837,0xc4004e290838,0xbd004b280838,0xc5004e280839,0xbe004a270839,0xb60046260839,0xbe004926083a,0xcb005526093a,0xc4005125093a,0xc5005024093b,0xbd004c23093b]
  | 112 => #[0xcb0057220a3c,0xb7004821093c,0xc40053210a3c,0xc50053200a3d,0xbe004e1f0a3d,0xc700521f0a3e,0xcc00591e0b3e,0xc500551d0b3e,0xc700551c0b3f,0xbf00511b0b3f,0xc400571a0c3f,0xbc0052190c3f,0xb80052170d3f,0xaf004d160d3f,0xa30046160d3e,0xaf0050160e3e,0x980043150e3d,0xa4004d150f3d,0x960045150f3c,0x93004615103b,0x84003c15103a,0x720031151039,0x6d002e161038,0x67002c161137,0x33000f181233,0x191231,0x540054421b04,0x6c006a431b06,0x90008c451b09,0xaf00a9471c0c,0xc600bc481c0f,0xd100c7491c10,0xd600cb491c11,0xf100e14b1c14,0xf200e34b1d14,0x10200ef4c1d16,0x10700f34c1d17,0x11600fe4d1d19,0x12601094e1d1b,0x12c010f4e1e1c,0x13b01194f1e1e,0x141011c4f1e1f,0x14601204f1e20,0x1500126501e21,0x1550129501e22,0x15b012c501e23,0x15c012f501f23,0x1620132501f24,0x16b0137511f25,0x171013a511f26,0x176013d511f27,0x17c013f511f28,0x1810142511f29,0x1830145512029,0x189014851202a,0x18f014a51202b,0x194014d51202c,0x19a014f51202d,0x1a0015151202e,0x1a6015351202f,0x1a8015851212f,0x1ae015a512130,0x1ab0158502130,0x1b1015a502131]
  | 113 => #[0x1b7015c502132,0x1bd015e502133,0x1c0015e4f2134,0x1c201634f2234,0x1c801654f2235,0x1ce01674f2236,0x1d101674e2237,0x1d701694e2238,0x1d401674d2238,0x1d7016c4d2338,0x1dd016e4d2339,0x1da016d4c2339,0x1e1016f4c233a,0x1de016d4b233a,0x1e4016f4b233b,0x1e1016d4a233b,0x1ea01744a243c,0x1e7017349243c,0x1eb017348243d,0x1e8017247243d,0x1ec017246243e,0x1ef017746253e,0x1ec017645253e,0x1e9017045243e,0x1e9017444253e,0x1ea017342253f,0x1e8017141253f,0x1e101703e263f,0x1de016e3d263f,0x1db016c3c263f,0x1dd01703c273f,0x1da016e3b273f,0x1cf01683a273e,0x1cc016639273e,0x1c9016438273e,0x1c1016038273d,0x1c4016438283d,0x1c0016137283d,0x1bd015f36283d,0x1b1015835283c,0x1a8015534293b,0x1a5015233293b,0x19d014d33293a,0x199014a32293a,0x1910145322939,0x18d0142312939,0x185013d312938,0x1790134302937,0x171012f302936,0x1730132302a36,0x16f012f2f2a36,0x16601292f2a35,0x15e01232f2a34,0x159011f2e2a34,0x15101192e2a33,0x14801132e2a32,0x141010f2e2b31,0x13c010b2d2b31,0x13101012d2a30,0x13301042d2b30,0x12a00fd2d2b2f,0x12100f62d2b2e,0x11800ef2d2b2d,0x10e00e72d2b2c]
  | 114 => #[0x10500e02d2b2b,0xfd00da2d2c2a,0xf300d22d2c29,0xe900c92d2c28,0xde00c12d2c27,0xd400b82d2c26,0xc900ae2d2c25,0xbd00a42d2c24,0xc500ac2e2c24,0xba00a22e2c23,0xae00972e2c22,0xb0009a2e2d22,0xa3008f2e2d21,0x9600832e2d20,0x9300812f2d1f,0x8500742f2d1e,0x7600662f2d1d,0x730064302d1c,0x620054302d1b,0x4e0041302d1a,0x500044302e1a,0x4d0042312e19,0x300026312d18,0x330029312e18,0x312e17,0x322e16,0x322e15,0x332e14,0x332e13,0x342e11,0x352f0f,0x362f0d,0x372f0b,0xe100db4b310f,0x10800ff4e3213,0x13c012d523219,0x150013f54331b,0x160014b55331d,0x18b016e593322,0x1a301815b3325,0x1f201b761342f,0x20b01c8633532,0x21a01d0643534,0x23301df663637,0x23901e1663638,0x23701de663538,0x24801e867363a,0x24e01ea67363b,0x25401ed67363c,0x25b01ef67363d,0x25c01f267373d,0x26101f366373e,0x26001f462383f,0x25e01f261383f,0x25201ed5f383e,0x25001eb5e383e,0x24901e85e383d,0x24701e75d383d,0x24901ea5d393d,0x24001e55c393c,0x23d01e35b393c,0x23201dc59393b,0x22b01d959393a,0x22801d758393a]
  | 115 => #[0x22601d557393a,0x21f01d2573939,0x21501cc563938,0x21301ca553938,0x20901c4543937,0x20301c0543936,0x20101c0533a36,0x1f601b7523935,0x1f801b9523a35,0x1ee01b3513a34,0x1e401ac503a33,0x1da01a54f3a32,0x1d0019e4e3a31,0x1c901994e3a30,0x1c601964d3a30,0x1bf01914d3a2f,0x1bc018e4c3a2f,0x1b501894c3a2e,0x1ab01824b3a2d,0x1a001794a3a2c,0x1960171493a2b,0x18f016c493a2a,0x1840163483a29,0x17b015c473b28,0x1730156473b27,0x16c0150473b26,0x168014d463b26,0x1610147463b25,0x156013d453b24,0x14f0137453b23,0x143012d443b22,0x13c0127443b21,0x1380123433b21,0x130011d433b20,0x1290116433b1f,0x11c010b423b1e,0x1150105423b1d,0x10d00fe423b1c,0x10000f3413b1b,0xf900ec413b1a,0xf100e5413b19,0xe300d8403b18,0xdb00d1403b17,0xd300ca403b16,0xcb00c3403c15,0xc300bb403c14,0xb300ac3f3c13,0xaa00a43f3c12,0xa1009b3f3c11,0x9800933f3c10,0x8f008a3f3c0f]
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
  k < 7411 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_7392 : ∀ i : Fin 19, validPacked (7392+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 7411) : validPacked i := by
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
def localPhase0 : Phase := ⟨73,36,768,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x16001500150014001400130012001200110010000f000e000d000c000c000b,0x220022002100210020001f001f001e001d001d001c001b001a001900180017,0x2e002d002c002c002b002a002a002900280027002700260025002400240023,0x3c003b003a003900380038003700360035003400340033003200310030002f,0x4700460046004500440043004300420042004100400040003f003e003e003d,0x50004f004f004e004e004d004d004d004c004c004c004b004a004900480048,0x57005700560056005600560055005500540053005300530053005100520051,0x5b005b005b005b005a005a005a005a005a0059005800580058005800570057,0x5d005d005c005c005c005c005c005c005c005c005c005c005c005b005b005b,0x6100600060005f005e005e005e005e005e005d005d005d005d005d005d005d,0x6a006a00690068006800680067006600660065006500640063006200620061,0x720072007200710070006f006f006e006e006e006e006d006d006c006b006b,0x7c007b007b007a007a00790078007700760075007500740074007400730073,0x890088008700860085008500840083008200810080007f007e007d007d007c,0x94009300930092009100900090008f008e008d008d008c008c008b008b008a,0xa200a200a100a0009f009e009e009d009c009b009a00990098009700960095,0xae00ae00ad00ac00ab00aa00aa00a900a800a700a700a600a500a500a400a3,0xbb00ba00b900b800b700b600b600b500b400b300b200b200b100b000b000af,0xc700c600c600c500c400c300c200c200c100c000c000bf00be00bd00bd00bc,0xd300d200d100d100d000cf00cf00ce00cd00cc00cb00cb00ca00c900c900c8,0xdc00db00db00da00da00d900d900d800d700d700d600d600d500d400d400d3,0xe600e500e400e300e200e200e100e100e000e000df00df00de00dd00dd00dd,0xf100f100f000f000f000ef00ef00ee00ee00ed00ec00eb00ea00e900e800e7,0xf900f800f800f800f700f700f700f600f600f500f500f400f400f300f200f2,0x1020103010201010100010000ff00ff00fe00fd00fd00fc00fc00fb00fb00fa,0x10c010c010c010b010b010a0109010901080108010801070107010601050104,0x113011201110111011001100110010f010f010f010e010e010e010d010d010d,0x11a011a011a0119011801180118011701170117011701160115011501140113,0x120011f011e011e011e011d011c011c011c011c011b011b011b011b011b011a,0x126012601260125012501250124012401230123012301220122012101210120,0x12e012e012e012d012c012c012b012a012a0129012901280128012801270127,0x13701360136013501350134013401330132013201320131013001300130012f,0x143014301420141014101400140013f013e013d013c013b013a013901380137,0x150014f014e014d014c014b014a014901480148014701460146014501450144,0x15d015c015b015a015901580157015701560155015501540153015201520151,0x168016801670166016501640164016401630162016201610160015f015f015e,0x17701760175017401730172017101710170016f016e016d016c016b016a0169,0x185018401830183018201810180017f017e017d017c017c017b017a01790178,0x192019101900190018f018e018d018c018c018b018a01890188018701870186,0x19e019d019d019c019b019a0199019801970196019601950195019401940193,0x1a801a801a701a601a601a501a401a301a301a201a201a101a0019f019f019f,0x1b001b001af01ae01ae01ad01ac01ac01ab01ab01ab01aa01aa01a901a901a9,0x1b801b701b701b601b401b501b401b401b301b301b201b201b101b101b101b0,0x1bf01be01bc01bd01bd01bc01bb01bb01bb01ba01ba01b901b901b901b901b8,0x1c501c501c401c401c401c301c201c101c101c101c101c001c001c001bf01bf,0x1ca01ca01ca01c901c901c901c801c801c701c701c701c601c601c601c601c5,0x1d401d301d301d201d201d101d001cf01cf01ce01cd01cc01cc01cc01cb01cb,0x1dd01dc01dc01db01da01da01da01d901d901d801d701d601d601d501d401d4,0x1e901e901e801e701e601e501e501e401e301e201e201e101e001df01de01dd,0x1f401f401f301f301f201f201f101f001ef01ef01ee01ed01ec01ec01eb01ea,0x200020001ff01fe01fd01fc01fb01fa01fa01f901f901f801f701f601f601f5,0x20b020b020a020a020902080208020702060205020402040203020202020201,0x2180217021702160215021502140213021202110210020f020e020d020d020c,0x224022402230222022102210220021f021f021e021e021d021c021b021a0219,0x2310230022f022e022d022d022c022b022a0229022802280227022602260225,0x240023f023e023d023c023b023a023902380237023602350234023302330232,0x24d024c024b024a024902480248024702460245024502440243024202410241,0x25a02590259025802570256025502540253025202510250024f024e024e024d,0x267026602650264026402630263026202610260025f025e025d025c025c025b,0x2730272027202710270026f026e026d026d026c026c026c026b026a02690268,0x27c027c027c027b027a027a027a027902780278027702760275027402740274,0x283028302820282028202810281028002800280027f027f027f027e027d027c,0x285028502850285028502850285028402840285028402840284028302830283,0x288028802870286028602860286028602860286028602860286028602850285,0x28e028d028d028d028d028c028b028b028b028a028a02890289028802880288,0x297029702960295029502940294029402930292029202910290028f028e028e,0x2a202a102a102a0029f029f029e029d029c029c029b029a0299029802980297,0x2b002af02ae02ad02ac02ab02aa02a902a802a702a702a602a602a502a402a3,0x2be02bd02bd02bc02bb02ba02b902b802b702b602b502b402b302b202b202b1,0x2cb02cb02ca02c902c802c702c702c602c502c402c402c302c202c102c002bf,0x2d902d802d802d702d602d502d402d302d202d102d002cf02ce02cd02cd02cc,0x2e702e602e502e402e302e302e202e102e002e002df02de02dd02dc02db02da,0x2f102f002f002ef02ee02ed02ed02ec02ec02eb02ea02ea02e902e802e802e8,0x2fe02fd02fd02fc02fb02fa02f902f802f802f702f602f602f502f402f302f2,0x30a030903080307030603060305030503040303030203010300030002ff02ff,0x31603150315031403130312031103100310030f030f030e030d030d030c030b,0x324032303220322032103210320031f031e031d031c031b031a031903180317,0x32e032d032c032c032b032b032b032a032a0329032903280327032603260325,0x33603360336033503350334033303330332033103310330032f032f032f032e,0x340033f033e033d033d033c033c033b033b033a033a03390339033903380337,0x347034603460346034603450345034503440344034303420342034203410341,0x34d034c034c034c034c034b034a034a034a0349034903490349034703480347,0x353035203510351035103510351035003500350034f034e034e034e034e034d,0x35a035803590358035703570356035603550355035503550354035403540353,0x36103610360035f035f035e035e035e035d035c035c035b035b035b035a035a,0x36c036b036b036a036903680367036603660365036403630363036303620362,0x378037703760375037503740374037303730372037203710370036f036e036d,0x385038403840383038203810380037f037f037e037d037c037b037a03790379,0x3940393039203910390038f038e038d038c038b038a03890388038803870386,0x3a303a203a103a0039f039e039d039c039b039b039a03990398039703960395,0x3b103b003af03ae03ad03ac03ab03aa03a903a903a903a803a703a603a503a4,0x3bd03bc03bc03bb03ba03b903b803b703b603b603b503b403b403b303b203b2,0x3ca03c903c803c703c603c503c403c403c303c203c203c103c003bf03be03be,0x3d603d503d503d403d303d303d203d103d003cf03cf03ce03cd03cc03cb03cb,0x3e003df03de03de03dd03dc03dc03dc03db03da03da03d903d903d803d703d6,0x3e903e903e803e803e803e703e603e503e503e403e403e303e203e103e103e1,0x3f303f203f103f003f003ef03ef03ef03ee03ee03ed03ec03ec03eb03eb03ea,0x3fb03fa03fa03f903f903f903f803f703f703f703f603f503f503f503f403f3,0x40104010401040003ff03ff03ff03fe03fe03fe03fd03fd03fc03fc03fc03fc,0x408040804070406040604060405040504040404040404030403040304020402,0x40f040f040f040e040e040d040c040c040b040b040b040a040a040904090409,0x41604160416041504150415041504140413041204110411041004100410040f,0x41f041f041e041d041d041d041d041c041c041b041b041a0419041904180417,0x427042704270426042504250424042304230422042204210421042104200420,0x43404340433043204310430042f042e042d042c042b042a0429042904280428,0x440043f043f043e043d043d043c043b043a0439043804370437043604360435,0x44c044b044a0449044804480447044604450444044404430442044204410440,0x4580457045604550454045304530452045104510450044f044f044e044e044d,0x4650464046404630462046204610460045f045e045e045d045c045b045a0459,0x473047204710470046f046e046d046c046b046a046a04690469046804670466,0x480047f047e047d047c047b047a047a04790478047704760475047504740474,0x48c048b048b048a048a04890489048804870486048504840483048204820481,0x49804970496049504950494049404930493049204910490048f048e048d048d,0x4a204a204a104a104a0049f049f049e049e049d049c049b049b049a049a0499,0x4ac04ac04ab04aa04aa04a904a904a904a804a704a604a504a404a304a304a3,0x4b304b204b204b204b204b104b104b104b104af04b004af04ae04ad04ad04ad,0x4b604b604b604b604b604b604b604b504b504b504b404b404b404b304b304b3,0x4bb04bb04bb04ba04ba04ba04ba04b904b904b904b804b804b804b804b704b6,0x4c004c004c004bf04bf04bf04be04bd04bd04bc04bc04bc04bc04bb04bb04bb,0x4c904c904c804c704c704c604c504c504c404c304c304c304c204c204c104c0,0x4d304d204d104d004cf04cf04ce04ce04cd04cd04cd04cc04cc04cc04cb04ca,0x4db04db04da04d904d804d804d804d704d704d604d604d604d504d504d404d3,0x4e704e604e504e504e404e304e304e204e204e104e004e004df04de04dd04dc,0x4f304f204f104f004f004ef04ef04ee04ed04ec04ec04eb04ea04ea04e904e8,0x4ff04fe04fe04fd04fc04fb04fa04fa04f904f804f704f604f504f504f404f4,0x50a050905090508050705060506050505040504050305020502050105010500,0x514051305130512051105110510050f050e050e050d050c050c050b050a]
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

def localPhase1 : Phase := ⟨73,36,800,32⟩
def refs1 : Array ℕ := #[0x520051f051e051e051d051c051c051b051a0519051905180517051705160515,0x52b052a052a0529052905280527052705260525052405230522052105210520,0x53705370536053605350534053405330532053205310530052f052e052d052c,0x2e002e054105410540053f053f053e053d053c053c053b053a053905390538,0x544003b003a054305420038003700360035003400340033003200310031002f,0x54f054e054e054d054c054b054b054a054a05490548054805470546003e0545,0x5005560556004e004e05550555055505540554055405530552055105500550,0x57005700560056005600560055005500540053005300530053005100510051,0x557005b005b005b005a005a005a005a005a0059005800580058005800570057,0x55905590558055805580558005c05580558005c005c05580558005b005b0557,0x6100610061055b055a055a055a055a055a0559055905590559055905590559,0x6a006a00690068006800680068006600660066006600640063006300630061,0x720072007200710070006f006f006e006e006e006e006d006d006c006b006b,0x7c007b007b007a007a00790078007700760075007500740074007400730073,0x890088008700860085008500840083008200810080007f007e007d007d007c,0x94009300930092009100900090008f008e008d008d008c008c008b008b008a,0xa2055f055e00a0009f055d055d009d009c055c009a00990098009700960095,0x56a056a056905680567056605660565056405630563056205610561056000a3,0x57200ba00b90571057000b600b6056f056e00b300b300b3056d056c056c056b,0xc700c600c600c500c400c300c200c200c100c000c000bf00be00bd00bd0573,0xd3057400d100d100d000cf00cf00ce00cd00cc00cb00cb00ca00c900c900c8,0x57c057b057b057a057a05790579057805770577057600d600d50575057500d3,0xe500e505840583058205820581058105800580057f057f057e057d057d057d,0xf1058600f000f000f000ef00ef00ee00ee00ed00ec00ec058500e900e800e8,0x58e058d058d058d058c058c058c058b058b058a058a058905890588058700f2,0x10305970103059605950595059405940593059205920591059105900590058f,0x59f059f059f059e059e059d059c059c059b059b059b059a059a059905980105,0x11405a40112011205a305a305a305a205a205a205a105a105a105a005a005a0,0x5ab05ab05ab05aa05a905a905a905a805a805a805a805a705a605a605a50114,0x5b005b005af05af05af05ae05ad05ad05ad05ad05ac05ac05ac05ac05ac05ab,0x5b605b605b605b505b505b505b405b405b305b305b305b205b205b105b105b0,0x5be05be05be05bd05bc05bc05bc05bb05bb05ba05ba05b905b905b805b705b7,0x5c805c705c705c605c605c505c405c305c205c205c205c105c005c005c005bf,0x5d305d205d105d005d005cf05cf05ce05cd05cc05cb05cb05ca05c905c905c8,0x5e005df05de05dd05dc05db05da05d905d805d805d705d605d605d505d505d4,0x5ed05ed05ec05eb05ea05e905e805e805e705e605e605e505e405e305e205e1,0x5f905f905f805f705f605f505f505f505f405f305f205f105f005ef05ef05ee,0x60806070606060506040603060206020601060005ff05fe05fd05fc05fb05fa,0x6160615061406140613061206110610060f060e060d060d060c060b060a0609,0x6240623062206210620061f061e061d061d061c061b061a0619061806180617,0x630062f062f062e062d062c062b062a06290628062806270627062606260625,0x63a063a06390638063806370636063506350634063406330632063106310631,0x6420642064106400640063f063e063e063d063d063d063c063c063b063b063b,0x649064806480648064706470646064606450645064406440643064306430642,0x64f064e064d064d064d064d064c064c064c064b064b064a064a064a064a0649,0x6550655065406540654065306530651065106520651065006500650064f064f,0x65b065b065b065a065a065a0659065906580658065706560656065606560655,0x66406630663066206620661066006600660065f065f065e065e065d065c065c,0x66e066d066c066b066a066a066a066906690668066706660666066506640664,0x67a067a067906780677067606750674067306720672067106700670066f066e,0x686068606850685068406840683068206810680067f067e067d067d067c067b,0x6920692069106910690068f068e068d068d068c068b068a0689068806880687,0x69d069d069c069c069b069a069a069906980698069706970696069506940693,0x6a906a806a806a706a606a606a506a406a306a206a206a106a0069f069f069e,0x6b406b406b406b306b206b206b106b006b006af06ae06ad06ac06ab06ab06aa,0x6c206c106c006bf06be06be06bd06bc06bb06ba06b906b906b806b706b606b5,0x6d106d006cf06ce06cd06cc06cb06ca06c906c806c706c606c506c406c406c3,0x6dd06dc06dc06db06da06d906d906d806d706d606d506d406d306d206d206d2,0x6eb06ea06ea06e906e806e706e606e506e406e306e206e106e006df06de06dd,0x6f806f706f606f506f506f406f406f306f206f106f006ef06ee06ed06ed06ec,0x7030702070107010700070006ff06fe06fe06fd06fd06fd06fc06fb06fa06f9,0x70c070c070c070b070a070a070a070907070708070707060705070407040704,0x288028802870287028707110711071007100710070f070f070f070e070d070c,0x713071307130713071307130712071207120712071207120712028802880288,0x716071607150714071407140714071407140714071407130713071407130713,0x71c071b071b071b071b071a0719071907190718071807170717071607160716,0x7250725072407230723072207220722072107200720071f071e071d071c071c,0x730072f072f072e072d072d072c072b072a072a072907280727072607260725,0x73e073d073c073b073a07390738073707360735073507340734073307320731,0x74c074b074b074a07490748074707460745074407430742074107400740073f,0x759075907580757075607550755075407530752075207510750074f074e074d,0x76707660766076507640763076207610760075f075e075d075c075b075b075a,0x775077407730772077107710770076f076e076e076d076c076b076a07690768,0x780077f077e077d077c077b077b077a077a0779077807780777077607760776,0x78c078b078b078a078907880787078607860785078407840783078207820781,0x79807970797079607950795079407940793079207910790078f078e078d078d,0x7a307a207a207a107a0079f079f079e079e079d079d079c079b079b079a0799,0x324032303220322032103210320031f031e031d031c031c0319031907a507a4,0x7a907a8032c07a707a6032b032b032a032a0329032903280327032603260325,0x7b307b207b207b107b107b007af07af07ae07ad07ac07ab07aa07aa07aa07a9,0x7bd07bc07bc07bb07bb07ba07b907b807b807b707b707b607b607b607b507b4,0x7c507c407c307c307c307c207c207c207c107c107c007bf07bf07bf07be07be,0x7ca07c907c907c907c907c807c707c707c707c607c607c607c607c507c507c5,0x7d007cf07ce07ce07ce07ce07ce07cd07cd07cd07cd07cc07cc07cc07cb07ca,0x7d807d607d707d607d407d407d507d407d307d207d207d207d107d107d107d0,0x7df07df07de07dd07dd07dc07dc07dc07db07da07da07d907d907d907d807d8,0x7e907e807e807e707e607e507e507e407e407e307e207e107e107e107e007e0,0x7f507f407f307f207f207f107f107f007f007ef07ef07ee07ed07ec07eb07ea,0x80208010801080007ff07fe07fd07fc07fc07fb07fa07f907f807f707f607f6,0x8110810080f080e080d080c080b080a08090808080708060805080508040803,0x820081f081e081d081c081b081a081908180818081708160815081408130812,0x82e082d082c082b082a08290828082708260826082608250824082308220821,0x83b083a083a08390838083708360835083408330832083108310830082f082f,0x8480847084608450844084308420842084108400840083f083e083d083c083c,0x854085308530852085108510850084f084e084d084d084c084b084a08490849,0x85e085d085c085c085b085a085a085a08590858085708560856085508550854,0x867086708660866086608650864086308630862086208610860085f085f085f,0x86f086e086e086d086d086c086c086c086b086b086a086a086a086908690868,0x87808770876087508750875087408730873087308720871087108710870086f,0x87f087f087f087e087d087d087c087b087b087b087a087a0879087908790879,0x886088608860885088508850884088408830883088208810881088108800880,0x88e088e088d088c088c088b088b088b088a088a088a08890889088808870887,0x89508950895089408940894089308920891089008900890088f088f088f088e,0x89d089d089d089c089c089c089b089a089a0899089908980897089708970896,0x8a608a608a608a508a408a408a408a308a308a208a108a008a0089f089e089e,0x8b308b308b208b108b008af08ae08ad08ac08ab08aa08a908a808a808a708a7,0x8c008bf08be08bd08bc08bb08ba08b908b808b708b708b608b608b508b508b4,0x8cb08ca08ca08c908c808c808c708c608c508c408c408c308c208c208c108c0,0x8d908d808d708d608d508d408d308d208d108d008cf08ce08ce08cd08cd08cc,0x8e708e608e608e508e408e408e308e208e108e008df08de08dd08dc08db08da,0x8f508f408f308f208f108f008f008ef08ee08ed08ec08eb08eb08ea08e908e8,0x90309020901090008ff08fe08fd08fd08fc08fb08fa08f908f808f708f608f6,0x90f090e090e090d090d090c090c090b090a0909090809070906090509050904,0x91b091a09190918091809170917091609160915091409130912091109100910,0x925092509240924092309220922092109210920091f091e091e091d091d091c,0x92f092f092e092d092d092c092c092c092b092a092909280927092609260926,0x936093509350935093509340934093409340933093209320931093009300930,0x939093909390939093909390938093709370937093709370937093609360936,0x93f093f093e093d093d093c093c093b093b093b093b093b093b093b093a0939,0x945094409440943094309430942094109410940094009400940093f093f093f,0x94c094c094c094b094b094b094a094a09490948094809480947094709460945,0x9570956095509540953095309520952095109510950094f094f094f094e094d,0x95f095f095e095d095c095b095b095a095a0959095909590958095809580957,0x96b096a09690969096809670967096609660965096409640963096209610960,0x9780977097609750975097409740973097209710970096f096e096e096d096c,0x98409830983098209810980097f097f097e097d097c097b097a097a09790979,0x990098f098f098e098d098c098c098b098a098a098909880988098709860985,0x515000009990999099809970997099609950994099409930992099209910990]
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

def localPhase2 : Phase := ⟨109,37,768,32⟩
def refs2 : Array ℕ := #[0x99b000a000900090008099a099a000600050004000400030002000200010000,0x9a109a009a0099f0014099e099d099d001100100010099c000d000c000c099b,0x9ab09ab09aa09aa09a909a809a809a709a609a609a5001c09a4001909a309a2,0x9b709b609b509b409b309b209b209b209b109b009af09ae002609ad09ad09ac,0x9c009c009bf09bf09be09be09be09bd09bd09bc09bc09bb09ba09ba09b909b8,0x9c809c709c709c709c609c6004409c509c409c309c3004109c209c109c109c1,0x5109d009d009cf055609ce09cd09cd09cc09cb09cb09cb09ca09ca09c909c8,0x58005809d509d409d409d409d4005609d309d300540054005409d109d209d1,0x5c005c005b005b005b005b005b005b005b0059005900590059005900580058,0x9d709d709d609d609d609d6005c005c005c005c005c005c005c005c005c005c,0x6100600060005e005e005e005e005e005e005d005d005d005d09d7005d09d7,0x6a006a006a0068006800680067006600660065006500640063006200620061,0x9d909d9007200710071006f006f09d8006e006e006e006d006d006c006c006b,0x7c09de09de09dd09dd007900790077007709dc007509db0074007409da0073,0x89008909e4008709e3008509e2008300830081008109e1007f09e0007d09df,0x9ec0093009309eb00920090009009ea09e909e8008d09e7008c09e609e609e5,0x9f000a200a100a1009f09ef009e09ee009c009c09ed00990099009700970095,0xae00ae00ad00ac00ac00aa00aa09f200a809f100a700a600a500a500a400a3,0xbb00ba00b900b800b700b609f300b500b400b300b200b200b100b000b000af,0xc709f809f800c400c400c300c209f709f600c000c009f509f400bd00bd00bb,0xa020a010a000a0009ff09fe09fe00cd00cd09fd09fc09fc09fb09fa09fa09f9,0xa0b0a0a0a0a0a090a090a080a080a070a060a060a050a050a040a030a030a02,0xa150a140a130a120a110a110a100a100a0f0a0f0a0e0a0e0a0d0a0c0a0c0a0c,0xa210a210a200a200a200a1f0a1e0a1d0a1d0a1c0a1b0a1a0a190a180a170a16,0xa2b0a2b0a2b0a2a0a290a290a280a270a260a250a250a250a240a230a230a22,0xa330a320a310a310a300a300a300a2f0a2e0a2e0a2d0a2d00fe0a2c0a2c0a2c,0x10f010e010e010e010d0a360a360a350a350a35010a010a01090a340a340a33,0xa380a390a380a370a370a37011301130111011101110111011001100110010f,0xa3d0a3d0a3d0a3d0a3c0a3c0a3c0a3c0a3b0a3b0a3b0a3b0a3a0a3a0a3a0a38,0xa440a430a420a420a410a410a400a400a400a400a3f0a3f0a3f0a3f0a3f0a3e,0xa4a0a4a0a4a0a490a490a490a480a480a470a470a460a450a450a450a450a44,0xa540a530a530a520a510a510a500a4f0a4f0a4e0a4e0a4d0a4c0a4c0a4b0a4b,0xa5c01360a5b0a5a0a5a013401340a590a580a580a580a570a560a560a560a55,0x14301430a60014101410a5f0a5f013f013d013d013c0a5e0a5d013901380a5c,0x14f014f014e014d014c0a64014a0149014801480a6301460a62014501450a61,0x15d0a66015b015a0159015801570157015601550a6501540153015201520151,0x168016801670166016501640164016401630162016201610160015f015f015e,0x17701760175017401730172017101710170016f016e016d016c016b016a0169,0x1850a6701830183018201810180017f017e017d017c017c017b017a01790178,0x191019101900a6b018f0a6a0a69018c0a68018b018a01890188018701870185,0x19e0a710a71019b019b0a700a6f019701970a6e0a6e01950a6d0a6c0a6c0193,0xa7a0a7a0a790a780a780a770a760a750a750a740a7401a00a730a720a720a72,0xa820a820a810a800a800a7f0a7e0a7e0a7d0a7d0a7d0a7c0a7c0a7b0a7b0a7b,0xa880a880a880a870a850a860a850a850a840a840a840a840a830a830a830a82,0x1c10a8f0a8f0a8d0a8d0a8e0a8d0a8c0a8c0a8b0a8b0a8a0a8a0a8a0a8a0a89,0x1c701c701c701c601c601c60a910a910a900a900a900a9001c201c201c201c1,0xa990a990a980a980a970a970a960a950a940a940a930a930a920a920a920a92,0xaa40aa30aa20aa20aa10aa00aa00a9f0a9f0a9e0a9d0a9c0a9b0a9b0a9b0a9a,0xaab0aaa0aa90aa90aa80aa80aa80aa70aa70aa70aa60aa60aa60aa50aa50aa5,0xab60ab60ab50ab40ab30ab30ab20ab10ab00aaf0aaf0aae0aac0aad0aac0aab,0xabe0abe0abd0abd0abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab7,0xaca0aca0ac90ac80ac70ac60ac50ac40ac30ac20ac20ac10ac00ac00ac00abf,0xad50ad50ad40ad40ad30ad20ad20ad10ad00acf0ace0ace0acd0acc0acc0acb,0x2180217021702160adb0adb0ada02120212021102100ad90ad80ad70ad70ad6,0x224022402230222022102210220021f021f021e021e021d021c021b021a0adc,0x23102300230022e0ade022d022c022c022a02290add02280227022602260225,0xae2023f023f023d0ae1023b023b0239023902370236023602340ae002330adf,0x24d0aec0aeb0aea02490ae90ae902480ae80ae70ae70ae60ae50ae40ae30241,0x25b0af202590af1025702570af00255025302530aef0251024f0aee0aee0aed,0x26702670af8026502650af70af70262026202600af60af5025e0af4025c0af3,0x2730272027202710270026f026e026e026d0afa0afa026c0af9026a02690269,0x27c027c027c027b027a027a027a027902780278027702760275027402740274,0x283028302820282028202810281028002800280027f027f027f027e027d027c,0x285028502850285028502850285028402840285028402840284028302830283,0x289028802870286028602860286028602860286028602860286028602850285,0x2900afd0afd0afd028d028d0afc0afc028b028b028b0afb0289028902890289,0xb050b050b040b030b030b020b020b0202940b010b010b000aff0afe02900290,0xb0d0b0d02a20b0c0b0b0b0b0b0a0b090b09029d0b08029b0b07029902990b06,0x2b10b160b150b1402ad0b130b130b120b120b110b110b100b100b0f0b0e0b0e,0x2bf0b200b200b1f0b1e02bb0b1d02b90b1c02b70b1b0b1b0b1a0b190b180b17,0xb2b0b2b0b2a0b2902c80b280b280b270b2602c502c50b250b240b230b220b21,0x2d90b2f0b2f02d702d602d60b2e02d302d302d102d00b2d02ce0b2c0b2c02cc,0x2e702e60b3302e402e302e302e20b3202e002e002df02df02dd02dc0b310b30,0xb350b340b3402ef02ee02ed02ed02ec02ec02eb02ea02ea02e902e802e802e8,0xb4002fd02fd02fc0b3f0b3e0b3d0b3c0b3c0b3b0b3a0b3a0b390b380b370b36,0xb4c0b4b0b4a0b490b480b480b470b470b460b450b440b430b420b420b410b41,0xb580b570b570b570b560b550b540b530b520b510b510b500b4f0b4f0b4e0b4d,0xb650b640b630b630b620b620b610b610b600b5f0b5e0b5d0b5c0b5b0b5a0b59,0xb6e0b6d0b6c0b6c0b6b0b6b0b6b0b6a0b6a0b690b690b690b680b670b660b66,0xb7a0b790b790b780b770b760b750b750b740b730b730b720b710b700b700b6f,0xb810b7f0b800b7f03400b7e0b7e0b7d0b7d033c033c0b7c0b7b0b7b0b7b0b7a,0x3490b850b850b8503480348034803480b840b840b830b830b820b8203430343,0xb890b890b890b89034d034d0b880b880b870b870b870b87034a034a0b86034a,0xb8f0b8e0b8d0b8d0b8d0b8d0b8d0b8c0b8c0b8c0b8b0b8b0b8b0b8b0b8b0b8a,0xb9403590b930b930b920b920b910b910b900b900b900b900b8f0b8f0b8f0b8f,0xb990b990b98035f035f0b970b970b97035c035c0b960b950b950b950b940b94,0x36c036b036b036a0369036803670366036603650364036303630b9a03620362,0x378037703760375037503740374037303730372037203710370036f036e036d,0x385038403840383038203810380037f037f037e037d037c037b037a03790379,0x3940393039203910390038f038e038d038c038b038a03890388038803870386,0xb9b03a203a203a0039f039e039d039c039b039b039a03990398039703960395,0x3b10b9c03af03ae03ad03ac03ab03aa03a903a903a903a803a803a603a503a4,0xba003bc0b9f03bb03ba03b803b803b703b603b60b9e03b403b403b303b20b9d,0x3ca0ba60ba503c603c60ba40ba30ba303c30ba20ba203c103bf03bf03be0ba1,0xbb00baf0baf0bae0bad0bad0bac0bab0baa0ba90ba903cd03cd0ba80ba70ba7,0xbba0bb90bb80bb80bb70bb60bb60bb60bb50bb40bb40bb30bb30bb20bb10bb0,0xbc30bc30bc20bc20bc20bc10bc00bbf0bbe0bbd0bbd0bbd0bbc0bbb0bbb0bbb,0xbcc0bcb0bca0bca0bc90bc80bc80bc80bc70bc70bc60bc50bc50bc40bc40bc4,0xbd40bd30bd30bd30bd20bd20bd10bd10bd00bd00bcf0bcf0bce0bce0bcd0bcd,0xbdb0bdb0bdb0bda0bd90bd80bd80bd80bd70bd70bd60bd60bd50bd50bd50bd4,0xbdf0bdf0bde0bde0bde0bdd0bdd0bdd0407040704060406040604050bdc0bdc,0xbe80be70be70be60be50be50be40be40be30be30be20be10be00be00be00be0,0xbef0bee0bee0bed0bec0bec0bec0bec0beb0beb0bea0bea0be90be90be80be8,0xbf80bf80bf70bf60bf50bf50bf50bf40bf40bf30bf30bf30bf20bf10bf00bf0,0xc020c020c020c010c000c000bff0bfe0bfd0bfc0bfc0bfb0bfb0bfb0bfa0bf9,0xc0c0c0c0c0c0c0b0c0a0c0a0c090c080c070c060c050c050c040c040c030c03,0xc180c170c170c160c150c150c140c140c130c120c110c100c100c0f0c0e0c0d,0x44c0c220c210c2004480c1f0c1e04450c1d0c1c0c1c0c1b0c1a0c1a0c190c18,0x4580c2704560455045404530c26045204510c250450044f0c24044e044e0c23,0x4650464046404630462046204610460045f045e045e045d045c045b045a0458,0xc290472047104700c28046e046d046c046b046a046a04690469046804670467,0x480047f047e047d047c047b0c2d047a047904780c2c04760c2b04750c2a0474,0x48c048b048b048a048a048904890c3004870c2f0485048404830c2e04820481,0x498049704960495049504940494049304930c3204910490048f048e0c31048d,0x4a204a204a104a004a0049f0c34049e049e0c33049c049b049b049a049a0498,0x4ab04ab04ab04aa04aa04a804a804a804a804a70c3604a404a404a304a30c35,0xc3b0c3a0c3a0c3a0c3a0c390c390c390c3904ae0c3804ae04ae04ad0c370c37,0xc3e04b704b704b704b704b704b70c3d0c3d0c3d0c3c0c3c0c3c0c3b0c3b0c3b,0x4bc04bc04bc04bc04bb04bb04bb04bb04bb04bb0c3f0c3f0c3f0c3f0c3e0c3e,0xc4304c104c104c104c104c00c420c410c400c400c400c4004bd04bd04bd04bd,0xc4a0c4a0c490c480c480c470c460c460c450c450c450c4504c404c40c440c43,0xc540c530c520c520c510c510c500c500c4f0c4f0c4f0c4e0c4d0c4d0c4c0c4b,0xc5c0c5b0c5b0c5a0c590c590c590c580c580c570c570c570c560c560c550c54,0xc660c650c650c650c640c630c630c620c620c610c600c600c5f0c5f0c5e0c5d,0xc720c710c700c6f0c6e0c6d0c6d0c6c0c6b0c6b0c6b0c6a0c690c680c670c67,0xc7c0c7b0c7b0c7a0c7904fc0c780c780c770c760c760c750c740c740c730c73,0x50a0509050905080507050605060c820c810c810c800c7f0c7f0c7e05010c7d,0x514051305130512051105110510050f050e050e050d050c050c050b050a]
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

def localPhase3 : Phase := ⟨109,37,800,32⟩
def refs3 : Array ℕ := #[0xc84051f051e051e051d0c830c83051b051a0519051905180517051705160515,0xc8a0c890c890c8805290c870c860c860526052505250c850522052105210c84,0xc930c930c920c920c910c900c900c8f0c8e0c8e0c8d05310c8c052e00190c8b,0x9b709b70c9d0c9c0c9b0c9a0c9a0c9a0c990c980c970c96053b0c950c950c94,0xca009c009bf0c9f0c9e09be09be09bd09bd09bc09bc09bb09ba09ba003209b8,0xca80ca70ca70ca70ca60ca6054c0ca50ca40ca30ca305490ca20ca109c10ca1,0x5109cf09cf09cf05560cae0cad0cad0cac0cab0cab0cab0caa0caa0ca90ca8,0x58005809d509d409d409d409d4005609d309d300540054005409d109d109d1,0x558005c005b005b005b005b005b005b005b0059005900590059005900580058,0xcb00cb00caf0caf0caf0caf005c05580558005c005c05580558005c005c0558,0x6100610061055a055a055a055a055a055a05590559055905590cb005590cb0,0x6a006a006a0068006800680068006600660066006600640063006300630061,0x9d909d9007200710071006f006f09d8006e006e006e006d006d006c006c006b,0x7c09de09de09dd09dd007900790077007709dc007509db0074007409da0073,0x89008909e4008709e3008509e2008300830081008109e1007f09e0007d09df,0x9ec0093009309eb00920090009009ea09e909e8008d09e7008c09e609e609e5,0x9f0055f055e00a1009f0cb2055d09ee009c0cb109ed00990099009700970095,0x56a056a056905680568056605660cb405640cb30563056205610561056000a3,0x57200ba00b90571057000b609f3056f056e00b300b300b3056d056c056c056b,0xc709f809f800c400c400c300c209f709f600c000c009f509f400bd00bd0572,0xa020cb50a000a0009ff09fe09fe00cd00cd09fd09fc09fc09fb09fa09fa09f9,0xcbd0cbc0cbc0cbb0cbb0cba0cba0cb90cb80cb80cb70a050a040cb60cb60a02,0xa140a140cc50cc40cc30cc30cc20cc20cc10cc10cc00cc00cbf0cbe0cbe0cbe,0xa210cc70a200a200a200a1f0a1e0a1d0a1d0a1c0a1b0a1b0cc60a180a170a17,0xcd00cd00cd00ccf0cce0cce0ccd0ccc0ccb0cca0cca0cca0cc90cc80cc80a22,0xa320cd6010601060cd50cd50cd50cd40cd30cd30cd20cd205930cd10cd10cd1,0x5a205a105a105a105a00cd90cd90cd80cd80cd8059d059d059c0cd70cd70a32,0xa390cda0a3901150115011501140114011201120112011205a305a305a305a2,0xcde0cde0cde0cde0cdd0cdd0cdd0cdd0cdc0cdc0cdc0cdc0cdb0cdb0cdb0a39,0xce40ce40ce30ce30ce20ce20ce10ce10ce10ce10ce00ce00ce00ce00ce00cdf,0xcea0cea0cea0ce90ce90ce90ce80ce80ce70ce70ce60ce50ce50ce50ce50ce4,0xcf40cf30cf30cf20cf10cf10cf10cf00cf00cef0cef0cee0ced0cec0ceb0ceb,0xcfc05c70cfb0cfa0cfa05c505c40cf90cf80cf80cf80cf70cf60cf60cf60cf5,0x5d305d20d0005d005d00cff0cff05ce05cc05cc05cb0cfe0cfd05c905c90cfc,0x5df05df05de05dd05dc05da05da05d905d805d80d0305d60d0205d505d50d01,0x5ed0d0505ec05eb05ea05e905e805e805e705e60d0405e505e405e305e205e1,0x5f905f905f805f705f605f505f505f505f405f305f205f105f005ef05ef05ee,0x60806070606060506040603060206020601060005ff05fe05fd05fc05fb05fa,0x6160d06061406140613061206110610060f060e060d060d060c060b060a0609,0x623062306220d0a06200d090d08061d0d07061c061b061a0619061806180616,0x6300d100d10062d062d0d0f0d0e062906290d0d0d0d06270d0c0d0b0d0b0625,0xd190d190d180d170d170d160d150d140d140d130d1306320d120d110d110d11,0xd210d210d200d1f0d1f0d1e0d1d0d1d0d1c0d1c0d1c0d1b0d1b0d1a0d1a0d1a,0xd260d260d260d260d250d250d240d240d230d230d230d230d220d220d220d21,0x6510d2d0d2d0d2c0d2c0d2c0d2b0d2a0d2a0d290d290d280d280d280d280d27,0x6570657065706560656065606550d300d2f06540d2f0d2f0d2e0d2e0d2e0651,0xd360d360d350d350d340d340d34065b0d330d330d320d320d310d310d310d31,0xd400d3f0d3e0d3e0d3d0d3c0d3c0d3b0d3b0d3b06610d3a0d380d390d380d37,0xd480d470d460d460d450d450d450d440d440d440d430d430d430d420d410d41,0xd520d520d510d500d4f0d4e0d4d0d4c0d4b0d4a0d4a0d4a0d490d490d490d48,0xd5c0d5c0d5b0d5b0d5a0d5a0d590d580d570d560d550d550d540d540d530d53,0xd670d670d660d660d650d640d640d630d620d610d600d5f0d5e0d5e0d5e0d5d,0xd720d720d710d710d700d6f0d6f0d6e0d6d0d6d0d6c0d6c0d6b0d6a0d690d68,0x6a906a806a806a70d780d780d7706a306a306a206a20d760d750d740d740d73,0x6b406b406b406b306b206b206b106b006b006af06ae06ad06ac06ab06ab0d79,0x6c206c10d7c06bf0d7b06be06bd06bd06bb06ba0d7a06b906b806b706b606b5,0xd8106d006d006ce0d8006cc0d7f06ca06ca06c806c706c706c50d7e06c40d7d,0x6dd0d8a0d8a0d8906da0d880d8806d90d870d860d850d840d830d820d8206d2,0x6ec0d9206ea0d9106e80d900d8f06e606e406e40d8e06e206e00d8d0d8c0d8b,0x6f806f80d9806f606f60d970d9706f306f306f10d960d9506ef0d9406ed0d93,0x7030702070107010700070006ff06ff06fe0d9a0d9a06fd0d9906fb06fa06fa,0x70c070c070c070b070a070a070a070907070708070707060705070407040704,0x288028802870287028707110711071007100710070f070f070f070e070d070c,0x713071307130713071307130712071207120712071207120712028802880288,0x717071607150714071407140714071407140714071407130713071407130713,0x71e0d9d0d9d0d9d071b071b0d9c0d9c0719071907190d9b0717071707170717,0xda50da50da40da30da30da20da20da207220da10da10da00d9f0d9e071e071e,0xdad0dad07300dac0dab0dab0daa0da90da9072b0da807290da7072707270da6,0x73f0db50db40db3073b0db20db20db10db10db00db00daf0daf07340dae0dae,0x74d0dc10dc10dc00dbf07490dbe0dbd0dbc0dbb0dba0dba0db90db80db70db6,0xdcc0dcc0dcb0dca07560dc90dc90dc80dc7075307530dc60dc50dc40dc30dc2,0x7670dd00dd00765076407640dcf07610761075f075e0dce075c0dcd0dcd075a,0x7750774077407720771077107700dd3076e076e076d076d076b076a0dd20dd1,0xdd60dd50dd4077d077c077b077b077a077a0779077807780777077607760776,0xde0078b078b078a0ddf0dde0ddd0ddc0ddc0ddb0dda0dda0dd90dd80dd80dd7,0xdeb0dea0dea0de90de80de80de70de70de60de507920de40de30de20de10de1,0xdf50df40df40df40df30df20df20df10df00def0def0dee0ded0ded0dec0dec,0xb650b640b630b630b620b620b610b610b600b5f0b5e0b5e0b5b0b5b0df70df6,0xdfb0dfa0b6c0df90df80b6b0b6b0b6a0b6a0b690b690b690b680b670b660b66,0xe080e070e070e060e050e040e030e030e020e010e000dff0dfe0dfd0dfd0dfc,0xe100e0f0e0f0e0f07bd0e0e0e0d0e0c0e0c07b907b90e0b0e0a0e0a0e090e08,0x7c607c60e150e150e140e140e140e140e130e130e120e120e110e1107c007c0,0xe180e180e180e1807ca07ca0e170e170e160e160e160e1607c707c707c707c7,0xe1e0e1d0e1c0e1c0e1c0e1c0e1c0e1b0e1b0e1b0e1b0e1b0e1b0e1b0e1a0e19,0xe2407d70e230e230e210e210e220e210e200e1f0e1f0e1f0e1e0e1e0e1e0e1e,0xe290e290e2807dd07dd0e270e270e2707da07da0e260e250e250e250e240e24,0x7e907e807e807e707e607e507e507e407e407e307e207e107e10e2a07e007e0,0x7f507f407f307f207f207f107f107f007f007ef07ef07ee07ed07ec07eb07ea,0x80208010801080007ff07fe07fd07fc07fc07fb07fa07f907f807f707f607f6,0x8110810080f080e080d080c080b080a08090808080708060805080508040803,0xe2b081f081f081d081c081b081a081908180818081708160815081408130812,0x82e0e2c082c082b082a08290828082708260826082608250825082308220821,0xe31083a0e30083908380e2f08360835083408330e2e083108310830082f0e2d,0x8480e370e36084408440e350e340e3408410e330e33083f083d083d083c0e32,0xe400e3f0e3f0e3e0e3d0e3d084f0e3c0e3b0e3a0e3a084b084b0e390e380e38,0xe4a0e490e480e480e470e460e460e460e450e440e430e420e420e410e410e40,0xe530e530e520e520e520e510e500e4f0e4e0e4d0e4d0e4d0e4c0e4b0e4b0e4b,0xe5a0e590e590e590e580e570e570e570e560e560e550e550e550e540e540e54,0xe630e620e610e610e600e600e5f0e5f0e5e0e5e0e5d0e5d0e5c0e5c0e5b0e5b,0x8820882088208810e680e670e660e660e650e650e650e650e640e640e640e63,0xe6c0e6c0e6b0e6b0e6b088708870887088608860e6a0e6a0e6a0e690e690e69,0xe750e740e730e720e710e710e710e710e700e70088c0e6f0e6e0e6e0e6d0e6d,0xe7c0e7b0e7b0e7a0e790e790e780e780e770e770e770e770e760e760e750e75,0xe840e840e840e830e820e820e810e800e800e7f0e7f0e7f0e7e0e7d0e7d0e7d,0xe8f0e8f0e8f0e8e0e8d0e8d0e8d0e8c0e8b0e8a0e890e880e880e870e860e85,0xe980e980e970e960e950e950e940e940e930e930e920e920e910e910e900e90,0xea50ea40ea30ea20ea10ea00e9f0e9f0e9e0e9d0e9d0e9c0e9c0e9b0e9a0e99,0x8cb0eae0eae0ead08c80eac0eab08c50eaa0ea90ea90ea80ea70ea70ea60ea5,0x8d908d708d708d608d508d40eb208d208d10eb108cf08ce0eb008cd08cd0eaf,0x8e708e608e608e508e408e408e308e208e108e008df08de08dd08dc08db08d9,0xeb408f408f308f20eb308f008f008ef08ee08ed08ec08eb08eb08ea08e908e9,0x90309020901090008ff08fe0eb808fd08fc08fb0eb708f90eb608f70eb508f6,0x90f090e090e090d090d090c090c0ebb090a0eba0908090709060eb909050904,0x91b091a09190918091809170917091609160ebd09140913091209110ebc0910,0x925092509240923092309220ebf092109210ebe091f091e091e091d091d091b,0x92e092e092e092d092d092b092b092b092b092a0ec109270927092609260ec0,0xec60ec50ec50ec50ec50ec40ec40ec40ec40ec309310931093109300ec20ec2,0xec9093a093a093a093a093a0ec80ec70ec70ec70ec70ec70ec70ec60ec60ec6,0x94009400eca0940093f093e093e093e093e093e093c093c093c093c0ec90ec9,0xecd0946094609460946094409440ecc0ecb0ecb0ecb0ecb0941094109410941,0xed20ed20ed20ed10ed10ed10ed00ed00ecf0ecf0ecf0ecf094909490ece0ecd,0xedd0edc0edb0edb0eda0eda0ed90ed90ed80ed80ed70ed60ed50ed50ed40ed3,0xee60ee50ee40ee30ee20ee10ee10ee00ee00edf0edf0edf0ede0ede0ede0edd,0xeef0eee0eee0eee0eed0eec0eec0eeb0eeb0eea0eea0eea0ee90ee90ee80ee7,0xefb0efa0efa0ef90ef80ef70ef70ef60ef50ef50ef40ef30ef20ef10ef00ef0,0xf050f040f040f030f0209810f010f010f000eff0eff0efe0efd0efd0efc0efc,0x990098f098f098e098d098c098c0f0b0f0a0f0a0f090f080f080f0709860f06,0x515000009990999099809970997099609950994099409930992099209910990]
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

def localPhase4 : Phase := ⟨73,36,832,32⟩
def refs4 : Array ℕ := #[0xf170f160f150f150f140f130f130f120f110f100f100f0f0f0e0f0e0f0d0f0c,0x52b0f210f210f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f190f180f180f17,0xf25053705360f240f230534053405330532053205310530052f052e0f22052c,0xf300f300f2f0f2f0f2e0f2d0f2d0f2c0f2b0f2a0f2a0f290f280f2705390f26,0x5440f3a0f390543054205420f380f370f360f350f350f340f330f320f320f31,0x54f054e054e054d054c054b054b054a054a0549054805480547054605460545,0xf3b05560556004e004e05550555055505540554055405530552055105500550,0xf410f410f400f400f400f4000550f3f0f3e005300530f3d0f3d005100510f3c,0x5570557055705570f440f440f440f440f440f430f420f420f420f420f410f41,0x559055905580558055805580558055805580558055805580558055705570557,0x6100610061055b055a055a055a055a055a0559055905590559055905590559,0x6a006a00690068006800680068006600660066006600640063006300630061,0x720072007200710070006f006f006e006e006e006e006d006d006c006b006b,0x7c007b007b007a007a00790078007700760075007500740074007400730073,0x890f490f48008600850f470f46008300820f450080007f007e007d007d007c,0xf530f520f520f510f500f4f0f4f0f4e0f4d0f4c0f4c0f4b0f4b0f4a0f4a008a,0x55f055f055e0f5c0f5b055d055d0f5a0cb1055c0f590f580f570f560f550f54,0x56a056a05690568056705660566056505640563056305620561056105600f5d,0x5720f5e00b90571057000b600b6056f056e00b300b300b3056d056c056c056b,0xf670f660f660f650f640f630f620f620f610f600f6000bf00be0f5f0f5f0573,0xf7205740f710f710f700f6f0f6f0f6e0f6d0f6c0f6b0f6b0f6a0f690f690f68,0x57c0f74057b057a057a05790579057805770577057605760f73057505750f72,0xf7d0f7d0f7c0f7b0f7a0f7a0f790f790f780f780f770f770f760f750f75057d,0x5860f860f850f850f850f840f840f830f830f820f810f810f800f7f0f7e0f7e,0xf8e0f8d0f8d0f8d0f8c0f8c0f8c0f8b0f8b0f8a0f8a0f890f890f880f870587,0x5970f9705970f960f950f950f940f940f930f920f920f910f910f900f900f8f,0xf9f0f9f0f9f0f9e0f9e0f9d0f9c0f9c0f9b0f9b0f9b0f9a0f9a0f990f980598,0xfa60fa50fa50fa50fa40fa40fa30fa20fa20fa20fa10fa10fa10fa00fa00fa0,0xfac0fac0fac0fab0faa0faa0faa0fa90fa90fa90fa90fa80fa70fa70fa60fa6,0x95109510fb10fb10fb10fb00faf0faf0faf0faf0fae0fad0fad0fae0fad0fac,0xfb70fb70fb70fb60fb60fb60fb50fb50fb40fb40fb40fb30fb30fb20fb20951,0xfbe0fbf0fbe0fbd0fbc0fbc0fbc0fbb0fbb0fba0fba0fb90fb90fb90fb80fb8,0xfc80fc70fc70fc60fc60fc50fc50fc40fc30fc30fc30fc20fc10fc10fc10fc0,0xfd40fd40fd30fd20fd20fd10fd10fd00fcf0fce0fcd0fcc0fcb0fca0fc90fc8,0xfe10fe00fdf0fde0fdd0fdc0fdb0fda0fd90fd90fd80fd70fd70fd60fd60fd5,0xfed0fed0fec0feb0fea0fe90fe80fe80fe70fe60fe60fe50fe40fe30fe30fe2,0xff90ff90ff80ff70ff60ff50ff40ff40ff30ff20ff20ff10ff00fef0fef0fee,0x10081007100610051004100310021002100110000fff0ffe0ffd0ffc0ffb0ffa,0x10171016101510141013101210111010100f100e100d100d100c100b100a1009,0x102510241023102210211020101f101e101e101d101c101b101a101910191018,0x103110301030102f102e102d102c102b102a1029102910281028102710271026,0x103a103a10391039103910381037103610361035103510341033103210321032,0x10411041104010401040103f103e103e103d103d103d103c103c103b103b103b,0x1049104810481048104710471047104610451044104310431042104210421041,0x1050104f104e104e104e104e104d104d104d104c104b104a104a104a104a1049,0x1056105610551055105510541054105310531053105310521052105110501050,0x105d105d105c105b105b105b105a105a10591059105910581058105810571056,0x10651064106410631063106210611061106110601060105f105f105f105e105e,0x106e106d106d106c106b106b106b106a106a1069106810671067106610651065,0x107a107a107910781077107610761075107410731072107110701070106f106e,0x1085108510841084108310831082108110801080107f107e107d107d107c107b,0x10901090108f108f108e108d108c108b108b108a108a10891088108710871086,0x109a109a10991099109810971097109610951095109410941093109210921091,0x10a810a710a610a510a410a410a310a210a110a010a0109f109e109d109c109b,0x10b210b210b210b110b010b010af10ae10ae10ad10ad10ac10ab10aa10aa10a9,0x10bf10be10bd10bc10bb10bb10ba10b910b810b710b610b610b510b410b410b3,0x10cf10ce10cd10cc10cb10ca10c910c810c710c610c510c410c310c210c110c0,0x10db10da10da10d910d810d710d710d610d510d410d310d210d110d010d010d0,0x10ea10e910e810e710e610e510e410e310e210e110e010df10de10dd10dc10db,0x10f710f610f510f410f410f310f310f210f110f010ef10ee10ed10ec10ec10eb,0x110211011100110010ff10ff10fe10fd10fd10fc10fc10fc10fb10fa10f910f8,0x110b110b110b110a110911091108110711061106110611051104110311031103,0x716071607150715071511101110110f110f110f110e110d110d110c028c110b,0x1112111211121112111211121111111111111111111111111111071607160716,0x1115111511141113111311131113111311131113111311121112111311121112,0x111b111a111a111a111a11191118111811181117111711161116111511151115,0x11231123112211211121112011201120111f111e111e111d111c111c111b111b,0x112f112e112e112d112c112c112b112a11291128112711261125112411241123,0x113d113c113b113a113911381137113611351134113411331133113211311130,0x114b114a114a1149114811471146114511441143114211411140113f113f113e,0x115911591158115711561155115411531152115111511150114f114e114d114c,0x116811671166116511641163116211611160115f115e115d115c115b115b115a,0x11761175117411731172117211711170116f116f116e116d116c116b116a1169,0x1182118111811180117f117e117e117d117d117c117b117a1179117811771177,0x118d118c118c118b118a11891189118811881187118611861185118411841183,0x7980797079707960795079507940794079307920791118f078e078e118e118e,0x316031507a203140313079f079f079e079e079d079d079c079b079b079a0799,0x1197119611951195119411941193119211911190031b031b031a031a03180317,0x11a311a211a111a111a011a0119f119e119e119d119d119c119b119a11991198,0x11ad11ad11ac11ab11ab11aa11a911a911a811a711a611a511a411a411a411a3,0x11b711b611b611b511b511b411b311b211b211b111b111b011b011b011af11ae,0x11be11bd11bc11bc11bc11bb11bb11bb11ba11ba11ba11b911b911b911b811b8,0x11c311c211c211c211c211c011c111c011c011bf11bf11bf11bf11be11be11be,0x11c911c811c711c711c711c711c711c611c611c611c611c511c511c511c411c3,0x11d011ce11cf11ce11cd11cd11cd11cd11cc11cc11cb11cb11ca11ca11ca11c9,0x11d711d711d611d511d511d411d411d411d311d211d211d111d111d111d011d0,0x11e111e011e011df11de11dd11dd11dc11dc11db11da11d911d911d911d811d8,0x11ed11ec11eb11ea11ea11e911e911e811e811e711e711e611e511e411e311e2,0x11fa11f911f911f811f711f611f511f411f411f311f211f111f011ef11ee11ee,0x120812071206120512041204120312021201120011ff11fe11fd11fd11fc11fb,0x121812171216121512141213121212111210120f120e120d120c120b120a1209,0x1226122512241223122212211220121f121e121e121e121d121c121b121a1219,0x1232123112311230122f122e122d122c122b122b122a12291229122812271227,0x1240123f123e123d123c123b123a123a12391238123712361235123412331233,0x124c124b124b124a124912491248124712461245124512441243124212411241,0x1255125412541254125312521252125212511250124f124e124e124d124d124c,0x125e125e125d125d125d125c125c125b125b125a125a12591258125712561256,0x126712661266126512651264126312631262126212611261126112601260125f,0x126f126e126e126d126d126d126c126b126b126b126a12691269126912681267,0x1277127712761275127412741274127312731273127212721271127112701270,0x127d127d127d127c127c127c127b127b127a127a127a12791279127912781278,0x12851285128512841284128212831282128112801280127f127f127e127e127e,0x128d128d128d128c128c128c128c128b128a1288128912881287128612861285,0x12951295129412931293129312931292129212911291129006660666128f128e,0x129e129e129d129c129b129a129a129912991298129812971297129712961296,0x12ab12ab12aa12a912a812a712a612a512a412a312a212a112a012a0129f129f,0x12b612b512b512b412b312b312b212b112b012af12af12ae12ae12ad12ad12ac,0x12c212c112c112c012bf12bf12be12bd12bc12bb12ba12b912b812b812b712b6,0x12ce12cd12cc12cb12ca12c912c912c812c712c712c612c512c512c412c412c3,0x12dc12db12db12da12d912d912d812d712d612d512d412d312d212d112d012cf,0x12ea12e912e812e712e612e512e512e412e312e212e112e012e012df12de12dd,0x12f812f712f612f512f412f312f212f212f112f012ef12ee12ed12ec12eb12eb,0x1304130313031302130213011301130012ff12fe12fd12fc12fb12fa12fa12f9,0x130e130d130c130b130b130a130a130913091308130713071306130613051305,0x131813181317131713161315131513141314131313121311131113101310130f,0x13221322132113201320131f131e131e131d131c131c131b131a131913191319,0x1329132713281327132713261326132613261325132513251324132313231323,0x132c132b132b132b132b132b132b132a132a132a132a132a132a132913291329,0x133013301330132f132f132f132f132e132e132e132e132e132e132e132d132c,0x1336133613361335133513351334133313331332133113311331133013301330,0x133f133f133e133d133d133c133b133b133a1339133913391338133813371336,0x1346134513441343134213421341134105b005b005b00ce20ce20ce20ce31340,0x134e134e134d134c134b134b134b134a134a1349134813481347134713471346,0x135a13591358135813571356135613551355135413531353135213511350134f,0x136613651364136313631362136213611360135f135f135e135d135d135c135b,0x1372137113711370136f136e136d136d136c136b136a13691368136813671367,0x137d137c137c137b137a13791379137813771377137613751375137409871373,0xf0c05151386138613851384138413831382138113811380137f137f137e137d]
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

def localPhase5 : Phase := ⟨73,36,864,32⟩
def refs5 : Array ℕ := #[0x138a0f160f15138913880f130f130f120f110f100f100f0f0f0e0f0e13870f0c,0x139513941394139313931392139113911390138f138e138d138c138b0f18138a,0xf250f250f240f240f23139e139e139d139c139c139b139a1399139813971396,0xf300f300f2f0f2f0f2e0f2d0f2d0f2c0f2b0f2a0f2a0f290f280f270f270f26,0x139f0f3a0f390543054205420f380f370f360f350f350f340f330f320f320f31,0x13a813a713a713a613a513a4054b13a313a30549054813a213a10546054613a0,0xf3b13b013b013af13af13ae13ae13ae13ad13ad13ad13ac13ab13aa13a913a9,0xf410f410f400f400f400f400f3f0f3f0f3e0f3d0f3d0f3d0f3d0f3c0f3c0f3c,0x5570557055705570f440f440f440f440f440f430f420f420f420f420f410f41,0x559055905580558055805580558055805580558055805580558055705570557,0x6100610061055b055a055a055a055a055a0559055905590559055905590559,0x6a006a00690068006800680068006600660066006600640063006300630061,0x7213b313b30071007013b213b2006e006e13b1006e006d006d006c006b006b,0x13bd13bc13bc13bb13bb13ba13b913b813b713b613b613b513b513b513b40073,0x13c50f490f4813c40f470f470f4613c313c20f4513c113c013bf13be13be13bd,0xf530f520f520f510f500f4f0f4f0f4e0f4d0f4c0f4c0f4b0f4b0f4a0f4a13c6,0x55f13c7055e0f5c0f5b055d055d0f5a0cb1055c0f590f580f570f560f550f54,0x13d113d113d013cf13ce13cd13cd13cc13cb13ca13ca0562056113c913c80f5d,0x13d90f5e13d813d713d613d513d513d413d30f0c0f0c0f0c13870f0e0f0e13d2,0xf6713dd0f660f650f640f630f620f620f610f600f6013dc13db0f5f0f5f13da,0x13e813e713e613e613e513e413e413e313e213e113e013e013df13de13de0f68,0x13f113f00f7413ef13ef13ee13ee13ed13ec13ec13eb13eb13ea13e913e913e8,0x13fa13fa13f913f813f713f713f613f613f513f513f413f413f313f213f20f75,0xf861403140214021402140114011400140013ff13fe13fe13fd13fc13fb13fb,0x140b140a140a140a140914091409140814081407140714061406140514040f87,0x141414141414141314121412141114111410140f140f140e140e140d140d140c,0x141c141c141c141b141b141a1419141914181418141814171417141614151415,0x14241423142314231422142214221421142114211420141f141f141e141d141d,0x142b142b142b142a142914291428142714271427142714261425142514241424,0x95004cd0ed40ed40ed40ed5142d142d142d142d142c142c142c142c142c142b,0x14331433143314321432143214311431143014301430142f142f142e142e0950,0x143b143b143b143a143914391439143814381437143714361436143514341434,0x1445144414441443144314421442144114401440143f143e143d143d143d143c,0x14501450144f144e144e144d144c144b144a1449144814481447144614461445,0x145d145c145b145a145914581457145614551455145414531453145214521451,0x1469146914681467146614651464146414631462146214611460145f145f145e,0x14751475147414731472147114701470146f146e146e146d146c146b146b146a,0x14841483148214811480147f147e147e147d147c147b147a1479147814771476,0x1493149214911490148f148e148d148c148b148a148914891488148714861485,0x14a0149f149e149e149d149c149b149a149a1499149814971496149514951494,0x14ac14ab14ab14aa14a914a814a714a614a514a414a414a314a314a214a214a1,0x14b514b514b414b414b414b314b314b214b214b114b014af14ae14ad14ad14ad,0x14bc14bc14bb14bb14bb14ba14ba14ba14b914b914b814b714b714b614b614b6,0x14c414c314c314c314c214c214c214c214c114c114c014bf14bd14be14bd14bc,0x14cb14ca14c914c914c914c914c814c814c814c714c714c614c614c614c514c4,0x14d214d214d114d014d014cf14ce14cd14cd14cd14cd14cc14cc14cc14cb14cb,0x14d914d914d914d814d814d814d714d614d414d514d414d314d314d314d314d2,0x14e214e114e114e014e014df14de14de14de14dd14dc14db14db14db14da14da,0x14eb14ea14e914e814e714e714e714e614e614e514e40419041914e314e214e2,0x14f714f714f614f514f414f314f214f114f014ef14ef14ee14ed14ed14ec14eb,0x15021502150115011500150014ff14fe14fd14fd14fc14fb14fa14fa14f914f8,0x150e150e150d150d150c150b150a150915091508150815071506150515041503,0x151915191518151815171516151515141513151315121512151115101510150f,0x152615251525152415231523152215211520151f151e151d151c151b151b151a,0x15321532153215311530152f152e152d152d152c152c152b152a152915281527,0x153f153e153d153c153b153b153a153915381537153615361535153415341533,0x154f154e154d154c154b154a1549154815471546154515441543154215411540,0x155b155a155a1559155815571557155615551554155315521551155015501550,0x156a1569156815671566156515641563156215611560155f155e155d155c155b,0x1578157715761575157515741573157215711570156f156e156d156c156c156b,0x1584158315821582158115811580157f157f157e157e157d157c157b157a1579,0x158d158d158d158c158b158b158a158915881588158815871586158515851585,0x11151115111411141114159215921591159115911590158f158f158e071a158d,0x1594159415941594159415941593159315931593159315931593111511151115,0x1597159715961595159515951595159515951595159515951595159515941594,0x159f159e159e159e159e159d159c159b159b159a159915981598159715971597,0x15a715a715a615a515a515a415a415a415a315a215a215a115a015a0159f159f,0x15b215b115b115b015af15af15ae15ad15ac15ac15ab15aa15a915a815a815a7,0x15c015bf15be15bd15bc15bb15ba15b915b815b715b715b615b615b515b415b3,0x15cf15ce15cd15cc15cb15ca15c915c815c715c615c515c415c315c215c215c1,0x15dd15dd15dc15db15da15d915d815d715d615d515d515d415d315d215d115d0,0x15eb15ea15ea15e915e815e715e615e515e415e315e315e215e115e015df15de,0x15f915f815f715f615f515f515f415f315f215f215f115f015ef15ee15ed15ec,0x1182118111811180117f117e117e117d117d117c117b117b15fa117811781178,0x78c078b118c078a078911891189118811881187118611861185118411841183,0x30a03090309160015ff15ff15fe15fe15fd15fc15fb0790078f078f078d078d,0x160a1609160916081607160616051604160416031603160216011601030c030b,0x161616151614161416131613161216111610160f160e160e160d160d160c160b,0x16211620161f161f161e161e161d161c161c161b161b161a1619161816181617,0x162b162b162a1629162916281627162716261625162516241623162316221621,0x163516341634163316331632163116301630162f162f162e162e162e162d162c,0x163c163b163a163a163a16391639163916381638163816371637163716361636,0x16411640164016401640163f163f163f163f163e163d163d163d163c163c163c,0x1647164616451646164616451645164416441644164416431643164316421641,0x164d164b164c164b164a164a164a164a164916490d9f0d9f1648164816481647,0x157d157d157e165216521651165116511650164f164f164e164e164e164d164d,0x165b165a165a16591658165716571656165616551654157a157a157a16531653,0x166716661665166416641663166316621662166116611660165f165e165d165c,0x16731672167216711670166f166e166d166d166c166c166b166a166916681668,0x16811680167f167e167d167d167c167b167a1679167816771676167616751674,0x1690168f168e168d168c168b168a168916881688168716861685168416831682,0x169b169a16991698169716961530153116951695153216941693169215351691,0x16a716a616a616a516a416a316a216a116a016a0169f169e169e169d169c169c,0x16b416b316b316b216b116b016af16af16ae16ad16ac16ab16aa16a916a816a8,0x16c116c016bf16be16bd16bd16bc16bb16ba16b916b916b816b716b616b516b5,0x16ca16c916c916c916c816c716c616c616c516c416c416c316c316c216c216c1,0x16d316d316d216d216d216d116d116d016d016cf16ce16cd16cc16cb16cb16cb,0x16dd16dc16db16da16da16d916d916d916d816d816d716d716d716d616d516d4,0x16e516e416e416e316e316e316e216e116e116e116e016df16df16df16de16dd,0x16ed16ed16ed16ec16eb16eb16ea16e916e916e816e716e716e616e616e616e6,0x16f516f516f516f416f416f416f316f316f216f216f116f016f016ef16ee16ee,0x16fd16fd16fc16fb16fb16fa16fa16fa16f916f916f916f816f816f716f616f6,0x170417040d4017031703170217021701170016ff16ff16ff16fe16fe16fe16fd,0x170c170c170c170b170b170b170a170917091708170817071706170617061705,0x171417141714171317121712171117101710170f170f170e170e170e170d170d,0x172117211720171f171e171d171c171b171a1719171817171716171617151715,0x172d172c172c172b172a172a1729172817271726172517241724172317231722,0x173a173917391738173717371736173517341733173217311730172f172e172d,0x17451744147b17431742174117411740173f173f173e173d173d173c173c173b,0x146d174e174e146f14701470174d1472174c174b174a17491748147717471746,0x17571462146317561755175417541467175317521469175117511750146c174f,0x175e175d1455175c14561457175b175b175a1759145d145e145f145f17581758,0x176917681768176717671766176617651764176317621761176014521452175f,0x177417731772177117711770176f176e176e176d176c176c176b176b176a176a,0x177f177f177e177d177c177b177b177a177a1779177817771777177617761775,0x1789178817871786178617851785178517841783178317821781178017801780,0x1790178f178f178f178f178e178e178e178e178d178d178d178c178a178b178a,0x1793179317931793179317931793179217921792179117911791179017901790,0x1799179917981797179717961796179517951795179517951795179517941793,0x179e179e179e179d179d179d179c179b179b179a179a179a179a179917991799,0x17a617a617a617a517a517a517a417a417a317a217a117a117a017a0179f179e,0x17af17ae17ad17ac17ab17ab17aa17aa011f011f011f17a917a917a917a817a7,0x17b717b717b617b517b417b417b417b317b317b217b217b217b117b117b017af,0x17c317c217c117c117c017bf17bf17be17be17bd17bc17bc17bb17ba17b917b8,0x17cf17ce17cd17cc17cc17cb17cb17ca17c917c817c817c717c617c617c517c4,0x17db17da17da17d917d817d717d617d617d517d417d317d217d117d117d017d0,0x17e617e517e517e417e317e217e217e117e017e017df17de17de17dd137417dc,0xf0c0f0c17ef17ef17ee17ed17ed17ec17eb17ea17ea17e917e817e817e717e6]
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

def localPhase6 : Phase := ⟨109,37,832,32⟩
def refs6 : Array ℕ := #[0x17f10f160f150f150f1417f017f00f120f110f100f100f0f0f0e0f0e0f0d0f0c,0xc8a17f617f617f50f2017f417f317f30f1d0f1c0f1c17f20f190f180f1817f1,0x17f90c930c9217f817f70c900c900c8f0c8e0c8e0c8d05310c8c052e052e0c8b,0x1804180418031802180118001800180017ff17fe17fd17fc0f2917fb0c9517fa,0xca00ca00c9f0c9f0c9e0c9e0c9e18091809180818081807180618060f331805,0xca80ca70ca70ca70ca60ca6054c0ca50ca40ca30ca305490ca20ca10ca10ca1,0xf3c09cf09cf09cf05560cae0cad0cad0cac0cab0cab0cab0caa0caa0ca90ca8,0xf420f42180d180c180c180c09d40f40180b09d300540f3e0f3e09d109d1180a,0x558055805570557055705570557055705570f430f430f430f430f430f420f42,0xcb00cb00caf0caf0caf0caf0558055805580558055805580558055805580558,0x6100610061055a055a055a055a055a055a05590559055905590cb005590cb0,0x6a006a006a0068006800680068006600660066006600640063006300630061,0x9d909d9007200710071006f006f09d8006e006e006e006d006d006c006c006b,0x7c09de09de09dd09dd007900790077007709dc007509db0074007409da0073,0x8913c5180f008709e30f47180e008300830f45008109e1007f09e0007d09df,0x18160f520f5218150f510f4f0f4f1814181318120f4c18110f4b1810181009e5,0x1819055f055e055e0f5b0cb2055d18180cb10cb118170f580f580f560f560f54,0x56a056a056905680568056605660cb405640cb3056305620561056105600f5d,0x5720f5e00b90571057000b609f3056f056e00b300b300b3056d056c056c056b,0xf67181c181c0f640f640f630f62181b181a0f600f6009f509f40f5f0f5f0572,0x18250cb5182418241823182218220f6d0f6d182118201820181f181e181e181d,0xcbd18270cbc0cbb0cbb0cba0cba0cb90cb80cb80cb70cb718260cb60cb61825,0x18301830182f182e182d182d182c182c182b182b182a182a1829182818280cbe,0xcc7183a18391839183918381837183618361835183418341833183218311831,0x18441844184418431842184218411840183f183e183e183e183d183c183c183b,0xcd6184a05990599184918491849184818471847184618460f93184518451845,0xfa20fa10fa10fa10fa0184d184d184c184c184c0f9d0f9d0f9c184b184b0cd6,0x184e184e184e0fa70fa70fa705a505a505a405a405a405a40fa30fa30fa30fa2,0x185218521852185218511851185118511850185018501850184f184f184f184e,0x1859185918581858185718571856185618561856185518541854185518541853,0x185f185f185f185e185e185e185d185d185c185c185b185a185a185a185a1859,0x1869186818671866186518651865186418641863186318621861186118601860,0x18710fc71870186f186f0fc50fc5186e186d186d186d186c186b186b186b186a,0xfd40fd418750fd20fd2187418740fd00fce0fce0fcd187318720fca0fc91871,0xfe00fe00fdf0fde0fdd0fdb0fdb0fda0fd90fd918780fd718770fd60fd61876,0xfed187a0fec0feb0fea0fe90fe80fe80fe70fe618790fe50fe40fe30fe30fe2,0xff90ff90ff80ff70ff60ff50ff40ff40ff30ff20ff20ff10ff00fef0fef0fee,0x10081007100610051004100310021002100110000fff0ffe0ffd0ffc0ffb0ffa,0x1017187b101510141013101210111010100f100e100d100d100c100b100a1009,0x102410241023187f1021187e187d101e187c101d101c101b101a101910191017,0x103118851885102e102e18841883102a102a1882188210281881188018801026,0x188d188d188c188c188c188b188a188918891888188810331887188618861886,0x18941894189318931893189218911891189018901890188f188f188e188e188e,0x189a189a189a189a189918991899189818961897189618961895189518951894,0x18a118a018a0189f189f189f189f104f104f189e189d189c189c189c189c189b,0x18a418a418a41057105710571056105610551055105518a318a2105418a218a1,0x18ab18ab18aa18aa18a918a918a9105c18a818a818a718a718a618a618a518a5,0x18b718b618b518b418b318b218b118b018b018b018af18ae18ad18ad18ad18ac,0x18bf18be18bd18bd18bc18bc18bc18bb18bb18ba18b918b918b918b818b818b8,0x18c918c918c818c718c618c618c518c418c318c218c118c118c018c018c018bf,0x18d118d118d018d018cf18cf18ce18ce18cd18cd18cc18cc18cb18cb18ca18ca,0x18dc18dc18db18db18da18d918d818d718d618d518d518d418d318d318d318d2,0x18e618e618e518e518e418e318e318e218e118e118e018e018df18de18de18dd,0x10a810a710a610a518ed18ed18ec10a110a110a010a018eb18ea18e918e818e7,0x10b210b210b210b110b010b010af10ae10ae10ad10ad10ac10ab10aa10aa18ee,0x10bf10be10be10bc18f010bb10ba10ba10b810b718ef10b610b510b410b410b3,0x18f510ce10ce10cc18f410ca18f310c810c810c610c510c510c318f210c118f1,0x10db18fe18fe18fd10d818fc18fc10d718fb18fa18f918f818f718f618f610d0,0x10eb190510e8190410e610e6190310e410e210e2190210e010de1901190018ff,0x10f710f7190b10f510f5190a190a10f210f210f01909190810ee190710ec1906,0x110211011100110010ff10ff10fe10fe10fd190d190d10fc190c10fa10f910f9,0x110b110b110b110a110911091108110711061106110611051104110311031103,0x716071607150715071511101110110f110f110f110e110d110d110c028c110b,0x1112111211121112111211121111111111111111111111111111071607160716,0x1116111511141113111311131113111311131113111311121112111311121112,0x1911191019101910111a111a190f190f111811181118190e1116111611161116,0x19171917191619151915191419141914112019131913111e1912191219111911,0x191f191f112f191e191d191d112c191c191c191b191a11271919112511251918,0x113e192719261925113a19241924192319231922192219211921113319201920,0x114c193119311930192f1148192e1146192d1144192c192c192b192a19291928,0x193c193c1159193b1156193a1939193819371152115219361935193419331932,0x116819411940116511641164193f11611161115f115e193e115c193d193d115a,0x11761175117511731172117211711943116f116f116e116e116c116b116b1942,0x1945194419441180117f117e117e117d117d117c117b117a1179117811771177,0x194e118c118c118b194d194c194c194b194b194a194919491948194719471946,0xdeb0dea0dea0de90de80de80de70de70de60de5079219500de20de2194f194f,0xb580b570df40b570b560df20df20df10df00def0def0dee0ded0ded0dec0dec,0x19571956195519551954195419531953195219510b5d0b5d0b5c0b5c0b5a0b59,0x1962196119601960195f195f195e195d195d195c195c195c195b195a19591958,0x1970196f196e196d196c196b196a196a19691968196719661965196419641963,0x197719761976197611b7197519741973197311b311b319721971197119711970,0x11bf11bf197c197c197b197b197b197b197a197a197a197a1979197919781978,0x197f197f197f197f11c311c3197e11c311c2197d197d197d11c111c111c111c1,0x1985198419831983198319831983198219821982198219821982198219811980,0x198911cf19881988198719871987198719861986191119111985198519851985,0x198e198e198d11d511d5198c198c198c11d211d2198b198a198a198a19891989,0x11e111e011e011df11de11dd11dd11dc11dc11db11da11d911d9198f11d811d8,0x11ed11ec11eb11ea11ea11e911e911e811e811e711e711e611e511e411e311e2,0x11fa11f911f911f811f711f611f511f411f411f311f211f111f011ef11ee11ee,0x120812071206120512041204120312021201120011ff11fe11fd11fd11fc11fb,0x199012171217121512141213121212111210120f120e120d120c120b120a1209,0x1226199112241223122212211220121f121e121e121e121d121d121b121a1219,0x1996123119951230122f1994122d122c122b122b199312291229122812271992,0x1240199e199d123c123c199c199b199b1239199a199912361998123412331997,0x19a719a619a619a519a419a4124719a319a219a119a11243124319a0199f199f,0x19b019af19af19af19ae19ad19ad19ad19ac19ab19aa19a919a919a819a819a7,0x19b919b919b819b819b819b719b719b619b519b419b419b419b319b219b119b1,0x19c119c019c019c019bf19be19bd19bd19bc19bc19bb19bb19bb19ba19ba19ba,0x19c919c819c819c819c719c719c619c619c519c519c419c419c319c319c219c2,0x127a127a19d019cf19ce19cd19cd19cd19cc19cc19cc19cc19cb19cb19ca19c9,0x19d419d4127f127f127f127e19d319d319d219d219d119d119d1127b127b127b,0x19de19dd19dd19dc19da19da19db19da19d919d819d719d619d519d519d519d5,0x19e419e319e318b318b418b418b418b419e119e119e219e119e019df19de19de,0x19ed19ed19ec19eb19ea19ea19ea19e919e919e819e819e819e719e619e519e5,0x19f819f819f719f619f519f419f419f319f219f119f119f019f019f019ef19ee,0x1a001a001a0019ff19fe19fe19fd19fd19fc19fc19fb19fb19fa19fa19f919f9,0x1a0c1a0b1a0b1a0a1a091a091a081a071a061a051a051a041a041a031a021a01,0x12c21a161a161a1512bf1a141a1312bc1a121a111a101a0f1a0e1a0e1a0d1a0c,0x12ce12cc12cc12cb12ca12c91a1a12c812c71a1912c612c51a1812c412c41a17,0x12dc12db12db12da12d912d912d812d712d612d512d412d312d212d112d012ce,0x1a1c12e912e812e71a1b12e512e512e412e312e212e112e012e012df12de12de,0x12f812f712f612f512f412f31a2012f212f112f01a1f12ee1a1e12ec1a1d12eb,0x13041303130313021302130113011a2312ff1a2212fd12fc12fb1a2112fa12f9,0x130e130d130c130b130b130a130a130913091a2513071307130613061a241305,0x1318131813171316131613151a27131413141a2613121311131113101310130e,0x132113211321132013201a2a131d131d131d131c1a29131a131a131913191a28,0x1a2f1a2d1a2e1a2d1a2d1a2c1a2c1a2c1a2c132413241324132413231a2b1a2b,0x1a31132d132d132d132d132d132d1a301a301a301a301a301a301a2f1a2f1a2f,0x1331133113311331133013301330133013301330132f132f132f132f1a321a31,0x1a371337133713371337133613361a361a351a351a341a341a331a331a331a33,0x1a3d1a3d18561a3c1a3c1a3b1a3a1a3a1a391a391a391a39133a133a1a381a37,0x1a451a441a431a431a421a421a411a411a401a401a401a3f05ae05ae05af1a3e,0x1a4d1a4c1a4c1a4b1a4a1a4a1a4a1a491a491a481a471a471a461a461a461a45,0x1a561a551a551a551a541a531a531a521a521a511a511a511a501a501a4f1a4e,0x1a621a611a611a601a5f1a5e1a5e1a5d1a5c1a5c1a5c1a5b1a5a1a591a581a57,0x1a6c1a6b1a6b1a6a1a69136f1a681a681a671a661a661a651a641a641a631a63,0x137d137c137c137b137a137913791a721a711a711a701a6f1a6f1a6e09871a6d,0xf0c05151386138613851384138413831382138113811380137f137f137e137d]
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

def localPhase7 : Phase := ⟨109,37,864,32⟩
def refs7 : Array ℕ := #[0x1a730f160f151389138817f017f00f120f110f100f100f0f0f0e0f0e13870f0c,0x1a791a781a781a7713931a761a751a751390138f138f1a74138c138b0f181a73,0x17f917f917f817f817f71a7f1a7f1a7e1a7d1a7d1a7c139b1a7b139813981a7a,0x1804180418031802180118001800180017ff17fe17fd17fc0f2917fb17fb17fa,0x1a800ca00c9f0c9f0c9e0c9e0c9e18091809180818081807180618060f331805,0x1a881a871a871a871a861a86054c1a851a840ca30ca31a831a820ca10ca11a81,0xf3c1a8f1a8f1a8f13b01a8e1a8d1a8d1a8c1a8b1a8b1a8b1a8a1a8a1a891a88,0xf420f42180d180c180c180c180c0f40180b180b0f3e0f3e0f3e180a180a180a,0x558055805570557055705570557055705570f430f430f430f430f430f420f42,0xcb00cb00caf0caf0caf0caf0558055805580558055805580558055805580558,0x6100610061055a055a055a055a055a055a05590559055905590cb005590cb0,0x6a006a006a0068006800680068006600660066006600640063006300630061,0x9d91a9013b30071007113b213b209d8006e13b1006e006d006d006c006c006b,0x13bd1a951a951a941a9413ba13ba13b813b81a9313b61a9213b513b51a910073,0x13c513c5180f0f481a990f47180e13c313c30f450f451a9813c01a9713be1a96,0x18160f520f5218150f510f4f0f4f1814181318120f4c18110f4b181018101a9a,0x181913c7055e055e0f5b0cb2055d18180cb10cb118170f580f580f560f560f54,0x13d113d113d013cf13cf13cd13cd1a9c13cb1a9b13ca0562056113c913c80f5d,0x13d90f5e13d813d713d613d51a9d13d413d30f0c0f0c0f0c13870f0e0f0e13d2,0xf671aa0181c0f640f640f630f62181b181a0f600f601a9f1a9e0f5f0f5f13d9,0x1aa91aa81aa71aa71aa61aa51aa513e213e21aa41aa31aa31aa21aa11aa1181d,0x1ab21ab118271ab01ab01aaf1aaf1aae1aad1aad1aac1aac1aab1aaa1aaa1aa9,0x1abb1abb1aba1ab91ab81ab81ab71ab71ab61ab61ab51ab51ab41ab31ab31828,0x183a1ac51ac41ac41ac41ac31ac21ac11ac11ac01abf1abf1abe1abd1abc1abc,0x1acf1acf1acf1ace1acd1acd1acc1acb1aca1ac91ac91ac91ac81ac71ac71ac6,0x1ad61ad6141614161ad51ad51ad41ad31ad21ad21ad11ad114101ad01ad01ad0,0x1ada141f141f141f141d1ad91ad91ad81ad81ad8141a141a14191ad71ad71ad6,0x1adb1adb1adb142514251425142414241423142314230fa50fa414220fa41ada,0x1ae01ae01ae01ae01adf1adf1ade1ade1add1add1add1add1adc1adc1adc1adb,0x1ae41ae3094e094e094f094f0ed20ed20ed20ed21ae21ae21ae21ae21ae21ae1,0x1aea1aea1aea1ae91ae91ae91ae81ae81ae71ae71ae61ae51ae51ae51ae51ae4,0x1af41af31af31af21af11af11af11af01af01aef1aef1aee1aed1aec1aeb1aeb,0x1afd14441afc1afb1afb144214421afa1af91af91af81af71af61af61af61af5,0x145014501b02144e144e1b011b00144b1449144914481aff1afe144614461afd,0x145c145c145b145a14591b031457145614551455175e1453175f145214521760,0x14691b05146814671466146514641464146314621b0414611460145f145f145e,0x14751475147414731472147114701470146f146e146e146d146c146b146b146a,0x14841483148214811480147f147e147e147d147c147b147a1479147814771476,0x14931b0614911490148f148e148d148c148b148a148914891488148714861485,0x149f149f149e1b0a149d1b091b08149a1b071499149814971496149514951493,0x14ac1b101b1014a914a91b0f1b0e14a514a51b0d1b0d14a31b0c1b0b1b0b14a1,0x1b181b181b171b171b171b161b161b151b151b141b1314ae1b121b111b111b11,0x1b1f1b1f1b1e1b1e1b1e1b1d1b1d1b1d1b1c1b1c1b1b1b1a1b1a1b191b191b19,0x1b251b251b251b251b241b241b241b241b231b231b231b221b201b211b201b1f,0x14cd1b2d1b2c1b2b1b2b1b2b1b2b1b2a1b2a1b291b291b281b281b281b271b26,0x14d414d414d41b2f1b2f14d31b2e1b2e14d014d014d014d014ce14ce14ce14cd,0x1b371b371b361b361b351b351b351b341b331b321b311b311b301b301b301b30,0x1b401b3f0e780e781b3e1b3d1b3d1b3c1b3c1b3c1b3b1b3a1b391b391b391b38,0x1b481b471b461b461b451b451b451b441b441b441b431b431b431b421b411b41,0x1b511b511b501b4f1b4e1b4e1b4d1b4c1b4b1b4a1b4a1b4a1b491b491b491b48,0x1b591b591b581b581b571b571b561b561b551b551b541b541b531b531b521b52,0x1b641b641b631b631b621b611b611b601b5f1b5e1b5e1b5d1b5c1b5c1b5b1b5a,0x1b6f1b6f1b6e1b6e1b6d1b6c1b6b1b6a1b691b691b681b681b671b661b661b65,0x15261525152515241b751b751b7415201520151f151e1b731b721b711b711b70,0x15321532153215311530152f152e152d152d152c152c152b152a152915281b76,0x153f153e153e153c1b78153b153a153a153815371b7715361535153415341533,0x1b7d154e1b7c154c1b7b154a154a1548154815461545154515431b7a15411b79,0x155b1b871b871b8615581b851b851b841b831b821b811b801b7f1b7e1b7e1550,0x156b1b8e15681b8d156615661b8c1564156215621b8b1560155e1b8a1b891b88,0x157815781b94157615761b931b9215721572157015701b91156e1b90156c1b8f,0x15841583158215821581158115801580157f1b951b95157d1653157b157a157a,0x158d158d158d158c158b158b158a158915881588158815871586158515851585,0x11151115111411141114159215921591159115911590158f158f158e071a158d,0x1594159415941594159415941593159315931593159315931593111511151115,0x1598159715961595159515951595159515951595159515951595159515941594,0xe1f1b991b991b99159e159e1b981b97159b159c159b1b961598159815981598,0x1b9f1b9f1b9e1b9d1b9d1b9c1b9c1b9c15a41b9b1b9b15a21b9a1b9a0e1f0e1f,0x1ba61ba615b21ba51ba41ba415af1ba31ba315ad1ba215ab1ba115a915a91ba0,0x15c11bae15bf1bad15bd1bac1bab1baa1baa1ba91ba91ba81ba815b61ba71ba7,0x15d01bb91bb81bb71bb615cb1bb515c91bb415c71bb31bb31bb21bb11bb01baf,0x1bc31bc315dd1bc215da1bc11bc01bbf1bbe15d615d61bbd1bbc1bbb15d21bba,0x15eb1bc81bc815e915e815e81bc715e515e515e315e31bc615e11bc51bc415de,0x15f915f815f815f615f515f515f41bca15f215f215f115f115ef15ee15ee1bc9,0x1945194419441180117f117e117e117d117d117c117b117b15fa117811781178,0xde0078b118c078a0ddf194c194c194b194b194a194919491948194719471946,0xb4c0b4b0b4b1bd01bcf1bcf1bce1bce1bcd1bcc1bcb0de40de30de30de10de1,0x1bda1bd91bd91bd91bd81bd71bd61bd51bd41bd31bd31bd21bd11bd10b4e0b4d,0x1be51be41be31be31be21be21be11be11be01bdf1bde1bde1bdd1bdd1bdc1bdb,0x1bef1bee1bed1bed1bec1bec1beb1bea1bea1be91be91be91be81be71be61be6,0x1bfd1bfc1bfb1bfa1bf91bf81bf71bf71bf61bf51bf51bf41bf31bf21bf11bf0,0x1c041c031c031c0316351c021c011c001c00163116311bff1bfe1bfe1bfe1bfd,0x163d163d1c091c091c081c081c081c081c071c071c071c071c061c061c051c05,0x1c0c1c0c1c0c1c0c1641164116411641164016401c0b1c0b1c0a1c0a1c0a1c0a,0x1c121c111c101c111c111c101c101c0f1c0f1c0f1c0f1c0f1c0f1c0f1c0e1c0d,0x1c16164c1c151c151c141c141c141c141c131c13071e071e1c121c121c121c12,0x1c181c181b9516521652158115811581164f164f15821c171c171c171c161c16,0x165b165a165a16591658165716571656165616551654157a157a1c1916531653,0x166716661665166416641663166316621662166116611660165f165e165d165c,0x16731672167216711670166f166e166d166d166c166c166b166a166916681668,0x16811680167f167e167d167d167c167b167a1679167816771676167616751674,0x1b77168f168f168d168c168b168a168916881688168716861685168416831682,0x169b1c1a16991698169716961530153116951695153216941694169215351691,0x1c1f16a61c1e16a516a41c1d16a216a116a016a01c1c169e169e169d169c1c1b,0x16b41c251c2516b116b11c241c231c2316ae1c221c2116ab16a916a916a81c20,0x1c2f1c2e1c2d1c2c1c2b1c2b16bb1c2a1c291c281c2816b716b71c271c261c26,0x1c381c371c371c371c361c351c341c341c331c321c321c311c311c301c301c2f,0x1c411c411c401c401c401c3f1c3f1c3e1c3d1c3c1c3b1c3b1c3a1c391c391c39,0x1c4a1c491c481c481c471c461c461c461c451c451c441c441c441c431c421c42,0x1c521c511c511c511c501c501c4f1c4f1c4e1c4e1c4d1c4d1c4c1c4c1c4b1c4b,0x16f116f116f116ef1c581c561c571c561c551c541c541c541c531c531c531c52,0x1c5c1c5c1c5b1c5b1c5b16f616f616f616f516f51c5a16f416f41c591c591c59,0x1c651c641c631c621c611c611c611c611c601c6016fb1c5f1c5e1c5e1c5d1c5d,0x1c6b1c6a06641c691c680d3e0d3e0d3e1c671c671c671c671c661c661c651c65,0x1c731c731c731c721c711c711c701c6f1c6f1c6e1c6e1c6e1c6d1c6c1c6c1c6c,0x1c7d1c7d1c7d1c7c1c7b1c7b1c7a1c791c781c771c771c761c761c761c751c74,0x1c851c851c851c841c831c831c821c821c811c811c801c801c7f1c7f1c7e1c7e,0x1c911c901c901c8f1c8e1c8e1c8d1c8d1c8c1c8b1c8a1c891c891c881c871c86,0x173a1c9c1c9c1c9b17371c9a1c9917341c981c971c961c951c941c931c921c91,0x1745147b147b1743174217411ca01740173f1c9f173e173d1c9e173c173c1c9d,0x146d174e174e146f14701470174d1472174c174b174a17491748147717471745,0x14611462146317561464175417541467175317521469175117511750146c146c,0x175e175d1455175c145614571ca2175b175a1759145c145e1ca1145f14601758,0x17691768176817671767176617661ca517641ca41762176117601ca31452175f,0x177417731772177117711770176f176e176e1ca7176c176c176b176b1ca6176a,0x177f177f177e177c177c177b1ca8177a177a1778177817771777177617761774,0x1cab1787178717861786178417841784178417831caa17811781178017801ca9,0x1cb01caf1caf1caf1caf1cae1cae1cae1cae178c178c178c178c178a1cad1cac,0x1cb31794179417941794179417941cb21cb21cb21cb11cb11cb11cb01cb01cb0,0x179a179a1332179a17991798179817981798179817961796179617961cb31cb3,0x1cb6179f179f179f179f179e179e1cb51cb41cb41cb41cb4179b179b179b179b,0xce10ce10ce11cbc1cbc1cbc1cbb1cbb1cba1cba1cb91cb91cb81cb81cb71cb6,0x1cc61cc51cc41cc41cc31cc31cc21cc21cc11cc11cc11cc01cbf1cbf1cbe1cbd,0x1cce1ccd1ccd1ccc1ccb1ccb1ccb1cca1cca1cc91cc91cc91cc81cc81cc71cc6,0x1cd71cd61cd61cd61cd51cd41cd41cd31cd31cd21cd21cd21cd11cd11cd01ccf,0x1ce21ce11ce11ce01cdf1cde1cde1cdd1cdc1cdc1cdc1cdb1cda1cd91a571cd8,0x1cec1ceb1ceb1cea1ce917d81ce81ce81ce71ce61ce61ce51ce41ce41ce31ce3,0x17e617e517e517e417e317e217e21cf21cf11cf11cf01cef1cef1cee13741ced,0xf0c0f0c17ef17ef17ee17ed17ed17ec17eb17ea17ea17e917e817e817e717e6]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
    by_cases hcut1 : φ ≤ ((109:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((109:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
