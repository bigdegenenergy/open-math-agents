import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
  | 0 => #[0x3f2200,0x402200,0xe000e402301,0x390039412302,0x3e003e412303,0x560055422304,0x5b005a422305,0x6e006c432306,0x730071432307,0x830081442308,0x890086442409,0x98009445240a,0xa500a146240b,0xab00a646240c,0xb800b247240d,0xbd00b747240e,0xc400be48240e,0xca00c248240f,0xd500cd492410,0xdb00d2492411,0xe700dd4a2512,0xf100e64b2413,0xf200e74b2513,0xfd00f04c2514,0x10200f54c2515,0x10d00fe4d2516,0x11201024d2517,0x11c010b4e2518,0x12601134f2519,0x130011b50251a,0x136011f50251b,0x137012150261b,0x140012851261c,0x14a013052261d,0x150013452261e,0x153013853261e,0x159013b53261f,0x1620142542620,0x16c0149552621,0x1750150562622,0x1760152562722,0x17f0158572723,0x184015c572724,0x188015f582724,0x18d0162582725,0x1960168592726,0x19f016d5a2727,0x1a801735b2728,0x1ae01765b2729,0x1b2017b5c2829,0x1bb01805d282a,0x1bf017f5d272b,0x1c001835d282b,0x1c901875e282c,0x1d1018c5f282d,0x1da019060282e,0x1df019260282f,0x1e2019461282f,0x1e80196612830,0x1eb0197622830,0x1ec019b622930,0x1f2019d622931,0x1fa01a1632932,0x20201a4642933]
  | 1 => #[0x20b01a7652934,0x21301a9662935,0x21a01b0662a36,0x21d01b1672a36,0x21b01ac672936,0x22301b2672a37,0x22501b3682a37,0x22b01b4682a38,0x22d01b5692a38,0x23301b6692a39,0x23b01b86a2a3a,0x23d01bd6a2b3a,0x24201be6a2b3b,0x24501bf6b2b3b,0x24b01c06b2b3c,0x24d01c06c2b3c,0x25201c16c2b3d,0x25a01c76c2c3e,0x25c01c86d2c3e,0x26201c86d2c3f,0x26001c86c2c3f,0x26201ce6c2d3f,0x26001cd6b2d3f,0x25a01d16a2e3e,0x25801d0692e3e,0x24f01ce682e3d,0x24d01cd672e3d,0x24701cc672e3c,0x24901d0672f3c,0x24701cf662f3c,0x24001ce662f3b,0x23e01cc652f3b,0x23601ca642f3a,0x23301c8632f3a,0x22d01c6632f39,0x22b01c5622f39,0x22501c3622f38,0x22401c5613038,0x21e01c3613037,0x21b01c1603037,0x21201bd5f3036,0x20c01ba5f3035,0x20a01b85e3035,0x20701b65d3035,0x20101b45d3034,0x1f801af5c3033,0x1ef01aa5b3032,0x1ee01aa5a3132,0x1e701a75a3131,0x1e601a45a3031,0x1de01a1593130,0x1db019f583130,0x1d5019b58312f,0x1cc019557312e,0x1c2018f56312d,0x1b9018855312c,0x1b3018455312b,0x1b0018254312b,0x1a9017e54312a,0x1a6017b53312a,0x1a00177533129,0x1a10178533229,0x1970171523228,0x18e016a513227]
  | 2 => #[0x1840162503226,0x17d015d503225,0x17301554f3224,0x169014d4e3223,0x16301484e3222,0x15f01454d3222,0x15901404d3221,0x14e01374c3220,0x14901334c331f,0x145012f4b331f,0x13d01294b321e,0x13e012a4b331e,0x13301204a331d,0x12d011b4a331c,0x122011149331b,0x11b010c49331a,0x116010748331a,0x1100102483319,0x10400f7473318,0xfd00f1473317,0xf700ec473316,0xf100e6463316,0xea00e0463315,0xde00d5453314,0xd700cf453313,0xd700cf453413,0xd100c9453412,0xc300bc443311,0xc300bd443411,0xbc00b6443410,0xb500b044340f,0xae00a943340f,0xa700a243340e,0x9f009b43340d,0x8f008c42340c,0x88008542340b,0x81007e42340a,0x6e006c413409,0x660064413408,0x5e005c413407,0x560055413406,0x4e004e413505,0x3c003b403505,0x310031403404,0x270026403503,0x1b001b403502,0xf000f403501,0x403500,0x3f3500,0x3f3501,0x3f3502,0x3f3503,0x3f3504,0x1900183f3505,0x2b002a3f3506,0x3a00383f3507,0x4600443f3508,0x4600453f3608,0x52004f3f3609,0x5c005a3f360a,0x6600633f360b,0x70006d3f360c,0x7a00763f360d,0x83007f3f360e]
  | 3 => #[0x8c00873f360f,0x9500903f3610,0x9e00983f3611,0xa700a03f3612,0xaf00a83f3613,0xc000b7403614,0xc800bf403615,0xd000c6403616,0xd800cd403617,0xe000d4403618,0xe600db413718,0xee00e1413719,0xf600e841371a,0xfd00ef41371b,0x10a00fa42371c,0x112010142371d,0x119010742371e,0x125011243371f,0x12d0118433720,0x1380123443721,0x1400129443722,0x14b0132453723,0x1520138453724,0x15d0142463725,0x1650147463726,0x1700152473827,0x1780157473828,0x17a0159483728,0x1820160483829,0x18d016949382a,0x194016e49382b,0x19701714a382b,0x19e01764a382c,0x1a9017e4b382d,0x1b001834b382e,0x1b301864c382e,0x1bd018e4d382f,0x1c401924d3830,0x1ce019a4e3831,0x1d801a14f3832,0x1e101a8503833,0x1eb01ae513834,0x1ed01b1513934,0x1f601b7523935,0x1f501b5523835,0x20001be533936,0x20301c0543936,0x20901c4543937,0x20c01c6553937,0x21301ca553938,0x21501cc563938,0x21c01d0563939,0x21f01d2573939,0x22801d758393a,0x23201dc59393b,0x23401de5a393b,0x23601e05b393b,0x23d01e35b393c,0x24001e55c393c,0x24601e85c393d,0x24901ea5d393d,0x24a01ed5d3a3d,0x24d01ee5e3a3d,0x24b01eb5e393d]
  | 4 => #[0x25601f35f3a3e,0x25801f5603a3e,0x25a01f6613a3e,0x26101f9613a3f,0x26301fa623a3f,0x26501fc633a3f,0x26701fd643a3f,0x26a01ff653a3f,0x26c0200663a3f,0x26501fe663a3e,0x2690202673b3e,0x26801ff673a3e,0x2620200673b3d,0x25c01fd673b3c,0x25501fa673b3b,0x24f01f7673b3a,0x24801f5673b39,0x24201f2673b38,0x24001f0663b38,0x23901ed663b37,0x23301e9663b36,0x23001e8653b36,0x22a01e4653b35,0x22301e1653b34,0x22101df643b34,0x21b01db643b33,0x21401d8643b32,0x21201d6633b32,0x20b01d2633b31,0x20201cc623b30,0x1fc01c8623b2f,0x1fa01c8613c2f,0x1f401c4613c2e,0x1ed01be613b2d,0x1ea01bb603b2d,0x1eb01bd603c2d,0x1e501b9603c2c,0x1db01b15f3b2b,0x1dc01b25f3c2b,0x1d301ac5e3c2a,0x1cc01a75e3c29,0x1c901a55d3c29,0x1c301a05d3c28,0x1ba01995c3c27,0x1b401945c3c26,0x1b101925b3c26,0x1aa018d5b3c25,0x1a101855a3c24,0x198017e593c23,0x18e0176583c22,0x1880171583c21,0x185016e573c21,0x17f0169573c20,0x1750161563c1f,0x16f015c563c1e,0x16b0158553c1e,0x1650154553c1d,0x1610150543c1d,0x15b014b543c1c,0x1550146543c1b,0x1510142533c1b,0x14b013d533c1a,0x1410134523c19,0x137012b513c18]
  | 5 => #[0x12d0122503c17,0x127011d503c16,0x12201184f3c16,0x11c01134f3c15,0x11201094e3c14,0x10700ff4d3c13,0x10100fa4d3c12,0xfc00f54c3c12,0xf600f04c3c11,0xf100ea4b3c11,0xeb00e54b3c10,0xdf00da4a3c0f,0xd300ce493c0e,0xcd00c9493c0d,0xc000bd483c0c,0xb400b1473c0b,0xae00ab473c0a,0xa600a4463c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x820081443c07,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c02,0x3d3c03,0x3c3c03,0x3c3c04,0x3b3c05,0x3b3c06,0x3a3c07,0x3a3c08,0x393c08,0x393c09,0x383c0a,0x383c0b,0x373c0c,0x363c0d,0x30002363c0e,0xa0007353c0f,0x11000c353c10,0x170010343c11,0x1d0015343c12,0x230018333c13,0x28001c333c14,0x2d0020323c15,0x37002f323c16,0x500048323c17,0x3b0033313c17,0x54004b313c18,0x67005d313c19,0x6b0060303c1a,0x7c0070303c1b,0x8b007e303c1c,0x8000732f3c1c]
  | 6 => #[0x8f00822f3c1d,0x9d008f2f3c1e,0xaa009b2f3c1f,0xae009e2e3c20,0xbb00a92e3c21,0xc700b42e3c22,0xd300bf2e3c23,0xde00c92e3c24,0xd700c22d3c24,0xe200cc2d3c25,0xed00d62d3c26,0xf800df2d3c27,0x10200e92d3c28,0x10d00f12d3c29,0x11700fa2d3c2a,0x12101032d3c2b,0x12b010b2d3c2c,0x13401132d3c2d,0x13e011b2d3c2e,0x14801232d3c2f,0x151012b2d3c30,0x15f01362e3c31,0x168013e2e3c32,0x17101452e3c33,0x17e01502f3c34,0x18701562f3c35,0x1940161303c36,0x19d0167303c37,0x1a90171313c38,0x1b20177313c39,0x1b5017b323c39,0x1be0181323c3a,0x1c20184333c3a,0x1ca018a333c3b,0x1cd018d343c3b,0x1d90195353c3c,0x1d80193353b3c,0x1dd0198363c3c,0x1e3019b363b3d,0x1e801a1373c3d,0x1e6019e373b3d,0x1ea01a1383b3d,0x1f201a6383b3e,0x1f501a9393b3e,0x1f801ab3a3b3e,0x20301b33b3b3f,0x20601b63c3b3f,0x20901b83d3b3f,0x20c01bb3e3b3f,0x20f01bd3f3b3f,0x21201c0403b3f,0x21501c2413b3f,0x21801c4423b3f,0x21a01c6433b3f,0x21d01c8443b3f,0x21501c4443b3e,0x21801c6453b3e,0x21a01c8463b3e,0x21601c6473b3d,0x21801c8483b3d,0x21101c4483b3c,0x21201c3493a3c,0x21301c6493b3c,0x21401c54a3a3c]
  | 7 => #[0x20d01c14a3a3b,0x21001c34b3a3b,0x20801bf4b3a3a,0x20b01c14c3a3a,0x20401bd4c3a39,0x20601bf4d3a39,0x1ff01bb4d3a38,0x20201bd4e3a38,0x1fb01b94e3a37,0x1f401b44e3a36,0x1f601b74f3a36,0x1ef01b24f3a35,0x1e801ae4f3a34,0x1eb01b0503a34,0x1e401ac503a33,0x1dd01a7503a32,0x1d601a3503a31,0x1d901a5513a31,0x1d201a1513a30,0x1cb019c513a2f,0x1ca019a51392f,0x1c40197513a2e,0x1c3019651392e,0x1bc019151392d,0x1b6018c51392c,0x1af018851392b,0x1a8018351392a,0x1a2017e513929,0x19b0179513928,0x1940174513927,0x18e016f513926,0x187016a513925,0x17d0162503924,0x177015d503923,0x1700158503922,0x16a0153503921,0x163014e503920,0x15901454f391f,0x152013f4f381e,0x15301404f391e,0x14c013b4f391d,0x14101304e381c,0x13b012b4e381b,0x13501264e381a,0x13001224d381a,0x12a011d4d3819,0x12401174d3818,0x119010d4c3817,0x11301084c3816,0x10c01034c3815,0x10700fe4b3815,0x10100f84b3814,0xfb00f34b3813,0xf000e84a3812,0xea00e34a3811,0xde00d8493810,0xd800d249380f,0xcb00c748380e,0xbf00bb47380d,0xb800b547370c,0xb900b547380c,0xab00a846380b,0xa500a246370a,0x970095453709]
  | 8 => #[0x91008f453708,0x810080443707,0x7c007b443706,0x6b006a433705,0x650065433704,0x580057423704,0x520052423703,0x3a003a413702,0x380038413701,0xf000f403701,0x403700,0x3f3700,0x3e3700,0x3e3701,0x3d3702,0x3c3703,0x3c3704,0x3b3704,0x3b3605,0x3a3606,0x3a3607,0x393607,0x393608,0x383608,0x383609,0x37360a,0x36360b,0x36360c,0x35360d,0x34360e,0x34360f,0x33360f,0x333610,0x323611,0x313612,0x303613,0x303614,0x500042f3615,0x2f3515,0x300022e3516,0x800052e3517,0x800052d3517,0xc00082c3518,0x11000b2c3519,0x15000e2b351a,0x1900102a351b,0x1c00132a351c,0x1c001329351c,0x20001529351d,0x24001828351e,0x28001b27351f,0x4c003c273520,0x350026263520,0x540043263521,0x3b002b253421,0x5c004a253522,0x72005f253523,0x60004d243423,0x760061243424,0x680054233424,0x7c0067233425,0x6f005a223425,0x83006d223426,0x8a0072213427]
  | 9 => #[0x9b0082213428,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb200931d332c,0xc300a31d342d,0xc700a51c332e,0xd400b11c332f,0xcd00aa1b332f,0xdb00b61b3330,0xd300af1a3330,0xe100ba1a3331,0xda00b4193331,0xe700bf193332,0xf400ca193333,0xed00c4183333,0xfa00ce183334,0xf400c8173334,0xfe00d0173235,0x10000d3173335,0x10c00dd173336,0x10a00da173236,0x11000de163237,0x11c00e8163238,0x12700f1163239,0x12200ec153239,0x12e00f515323a,0x13900fe15323b,0x13600fb15313b,0x141010315313c,0x14c010c15313d,0x15c011816313e,0x159011516303e,0x168012017303f,0x16c012418303f,0x171012819303f,0x175012c1a303f,0x17301281a2f3f,0x177012c1b2f3f,0x17b01301c2f3f,0x17f01341d2f3f,0x176012d1d2f3e,0x17a01311e2f3e,0x177012d1e2e3e,0x17c01311f2e3e,0x172012a1f2e3d,0x176012e202e3d,0x17b0132212e3d,0x171012b212e3c,0x176012f222e3c,0x17a0133232e3c,0x171012c232e3b,0x1750130242e3b,0x172012d242d3b,0x1770131252d3b,0x16e012a252d3a,0x172012e262d3a,0x1690128262d39,0x16d012c272d39,0x1690129282d38,0x16d012d292d38]
  | 10 => #[0x1640127292d37,0x168012b2a2d37,0x16401282b2d36,0x16201252b2c36,0x15d01232c2c35,0x155011d2c2c34,0x15901212d2c34,0x155011f2e2c33,0x15901232f2c33,0x151011d2f2c32,0x14801162f2c31,0x14d011b302c31,0x1490119312c30,0x13e0110312b2f,0x1430114322b2f,0x1400112332b2e,0x137010c332b2d,0x13c0110342b2d,0x134010a342b2c,0x1300108352b2b,0x12d0107362b2a,0x1250100362b29,0x12a0105372b29,0x12200ff372b28,0x12000fd372a28,0x11d00fb382a27,0x11500f5382a26,0x10d00ee382a25,0x11200f3392a25,0x10a00ed392a24,0x11000f23a2a24,0x10700ec3a2a23,0xff00e53a2a22,0xfd00e43b2a21,0xfc00e33b2921,0xf500de3b2a20,0xfb00e33c2a20,0xf200db3c291f,0xea00d53c291e,0xe800d43d291d,0xe000ce3d291c,0xd800c73d291b,0xd700c73e291a,0xcf00c03e2919,0xc700b93e2918,0xbf00b23e2917,0xbe00b13e2817,0xc600b83f2817,0xbe00b13f2816,0xb600ab3f2815,0xae00a43f2814,0xa6009c3f2813,0x9e00953f2812,0xa7009e402812,0x9f0097402811,0x970090402810,0x8e008840270f,0x8f008940280f,0x87008140280e,0x7e007940270d,0x76007240270c,0x6e006a40270b,0x65006240270a,0x5d005a402709]
  | 11 => #[0x540052402708,0x4b0049402707,0x420041402706,0x390038402705,0x2f002e402604,0x250024402603,0x1a001a402602,0xe000e402601,0x402600,0x3f2600,0x3f2601,0x3f2502,0x3f2503,0x3e2503,0x3e2504,0x3e2505,0x3e2506,0x3d2507,0x3d2508,0x3d2509,0x3c250a,0x3c240a,0x900063c250b,0x3b250c,0x3b240c,0x1c00183b240d,0x3500303b240e,0x3a240e,0x2d00273a240f,0x24001e392410,0x3c0035392411,0x4e0046392412,0x380030382412,0x4b0042382413,0x5b0051382414,0x49003f372414,0x58004d372315,0x57004b362316,0x660059362317,0x660058352318,0x740065352319,0x660058342319,0x75006534231a,0x76006533231b,0x83007133231c,0x75006332221c,0x82006f32221d,0x8f007a32221e,0x84007031221e,0x91007b31221f,0x86007030221f,0x93007c302220,0x96007d2f2221,0x98007e2e2222,0xa400892e2223,0x98007d2d2123,0xa500872d2124,0xa800892c2125,0x9e00802b2125,0xab008b2b2126,0xae008c2a2127,0xba00962a2128,0xb1008e292128,0xbd0098292129]
  | 12 => #[0xb50090282129,0xbe009628202a,0xb6008f27202a,0xc1009827202b,0xb9009126202b,0xc5009b26202c,0xbd009325202c,0xc9009d25202d,0xc1009624202d,0xcd009f24202e,0xd100a123202f,0xc60096221f2f,0xd2009f221f30,0xd600a2211f31,0xda00a4201f32,0xdf00a71f1f33,0xd800a01e1f33,0xe300a91e1f34,0xdc00a31d1f34,0xd8009e1d1e34,0xe400a71d1e35,0xdd00a11c1e35,0xe900a91c1e36,0xe200a31b1e36,0xed00ac1b1e37,0xe700a61a1e37,0xeb00a8191e38,0xec00a6181d39,0xf100a8171d3a,0xea00a3161d3a,0xf600ab161d3b,0xef00a5151d3b,0xfb00ad151d3c,0xef00a2141c3c,0xe9009d131c3c,0xf500a5131c3d,0xee009f121c3d,0xfa00a8121c3e,0xf300a2111c3e,0xee009c111b3e,0xe70096101b3e,0xf3009f101b3f,0xed0098101a3f,0xe7009110193f,0xdb008910193e,0xd5008210183e,0xc8007910183d,0xcf007f11183d,0xc2007611183c,0xc3007512173c,0xb6006c12173b,0xbe007313173b,0xb0006913173a,0xa9006113163a,0xab0066141739,0xa3005e141639,0x940053141638,0x9e005c151638,0x8e0050151637,0x89004d161636,0x800045161536,0x6d0037161535,0x7a0041171535,0x660033171534]
  | 13 => #[0x74003e181534,0x60002f181533,0x59002b191532,0x2a000c191431,0x45001c1a1431,0x59002a1b1431,0x3d00181b1430,0x3500131c142f,0x2b000e1d142e,0x1d142d,0x2000081e142d,0x1e142c,0x1f132c,0x20132b,0x20132a,0x211329,0x221329,0x221328,0x221228,0x231327,0x241226,0x251225,0x261224,0x271223,0x271222,0x281222,0x281121,0x291121,0x291120,0x2a111f,0x2b111e,0x2c111d,0x2c111c,0x2d111c,0x2d111b,0x2e111a,0x2e101a,0x2f1019,0x301018,0x301017,0x311017,0x311016,0x321015,0x320f15,0x321014,0x331014,0x330f13,0x340f12,0x350f11,0x350f10,0x360f10,0x360f0f,0x370f0e,0x370f0d,0x370e0d,0x380e0c,0x390e0b,0x390e0a,0x3a0e0a,0x3a0e09,0x3a0e08,0x3b0e08,0x3b0e07,0x3c0e06]
  | 14 => #[0x3c0e05,0x3c0d05,0x3d0d04,0x3d0d03,0x3e0d02,0x3e0d01,0x3f0d01,0x3f0d00,0x3f0c00,0x400d00,0xc000c400c01,0x380038410c02,0x3b003a410c03,0x40003e410c04,0x560053420c05,0x5a0057420c06,0x5e0059420b07,0x63005d420b08,0x6f0069430b08,0x74006c430b09,0x78006f430b0a,0x7d0072430b0b,0x8c007d440b0c,0x900080440b0d,0x950082440b0e,0x990084440b0f,0x98007f440a0f,0x9d0081440a10,0xa90087450a11,0xae0088450a12,0xb20088450a13,0xb70089450a14,0xb5007e450914,0xbc0089450a15,0xc10089450a16,0xbe007e450916,0xc3007e450917,0xc7007e450918,0xcc007e450919,0xd1007e45091a,0xd5007e45091b,0xd6007d45081c,0xdb007d45081d,0xdf007d45081e,0xe4007d45081f,0xe9007d450820,0xe8007d450721,0xed007d450821,0xf2007d450822,0xf1007d450723,0xec0070440723,0xf00070440724,0xf40070440725,0xf90070440726,0xf80063430727,0xf10061430627,0xf60061430628,0xfa0061430629,0xf50056420629,0xf9005642062a,0xfd005642062b,0xfd005641062c,0x101005641062d,0xf7004841052d]
  | 15 => #[0xf6004840052e,0xfa004840052f,0xf900483f0530,0xfd00483f0531,0xeb003a3e0431,0xee003a3e0432,0xed003a3d0433,0xf1003a3d0434,0xec003a3c0434,0xea00393b0435,0xda002b3b0336,0xd5002b3a0336,0xd9002b3a0337,0xd4002b390337,0xd7002b390338,0xd2002a380338,0xb6001c380238,0xd0002a370339,0xb3001b370239,0xb1001b36023a,0xab001a35023a,0xaf001b35023b,0xa9001a34023b,0xa3001933023b,0x74000b33013c,0x6d000a32013c,0x69000931013d,0x60000830013d,0x30003d,0x5700072f013d,0x5c00072f013e,0x2f003e,0x2e003e,0x2d003e,0x2c003e,0x2c003f,0x2b003f,0x2a003f,0x29003f,0x28003f,0x27003f,0x26003f,0x25003f,0x24003f,0x24003e,0x23003e,0x22003e,0x22003d,0x21003d,0x21003c,0x20003c,0x20003b,0x1f003b,0x1f003a,0x1f0039,0x1f0038,0x1f0037,0x1f0036,0x1f0035,0x1f0034,0x1f0033,0x1f0032,0x1f0031,0x200030]
  | 16 => #[0x200130,0x20012f,0x20002e,0x20012e,0x21012d,0x21012c,0x21012b,0x22012b,0x22022a,0x220229,0x230229,0x230228,0x230227,0x240226,0x240326,0x240325,0x250224,0x250324,0x250323,0x260323,0x260322,0x270321,0x270320,0x28041f,0x29041e,0x29041d,0x2a041c,0x2b041b,0x2b041a,0x2c0419,0x2c0418,0x2c0518,0x2d0517,0x2e0517,0x2e0516,0x2e0515,0x2f0515,0x300514,0x300513,0x300613,0x310612,0x320611,0x320610,0x33060f,0x34060f,0x34060e,0x34060d,0x35060d,0x36060c,0x36060b,0x36070b,0x37070a,0x380709,0x380708,0x390707,0x3a0707,0x3a0706,0x3a0705,0x3b0805,0x3c0804,0x3c0703,0x3c0803,0x3d0802,0x3e0801]
  | 17 => #[0x3e0800,0x3f0800,0x400800,0xb000b400801,0x380038410901,0x380038410902,0x4f004f420903,0x610061430904,0x630061430905,0x700070440905,0x720070440906,0x7d007d450906,0x81007d450a07,0x8e0089460a08,0x900089460909,0x910089460a09,0x9d0094470a0a,0xa8009e480a0b,0xac009e480a0c,0xb700a8490a0d,0xba00a8490a0e,0xc100b14a0a0e,0xc600b14a0b0f,0xcc00b94b0b0f,0xd000b94b0b10,0xda00c24c0b11,0xe300ca4d0b12,0xe700ca4d0b13,0xf000d14e0b14,0xf400d14e0b15,0xf900d94f0b15,0xfd00d94f0b16,0xfe00d94f0c16,0x10700e0500c17,0x10b00e0500c18,0x11300e7510c19,0x11700e7510c1a,0x11c00ed520c1a,0x12000ed520c1b,0x12a00f4530d1c,0x12e00f4530d1d,0x13400fa540c1e,0x13600fa540d1e,0x13a00fa540d1f,0x13e0100550d1f,0x1420100550d20,0x14a0106560d21,0x14e0106560d22,0x1540106560e23,0x158010c570e23,0x15c010c570e24,0x160010c570e25,0x1680112580e26,0x16c0112580e27,0x1730118590e28,0x1770118590e29,0x17a0118590f29,0x17f0118590f2a,0x182011d5a0f2a,0x186011d5a0f2b,0x18a011d5a0f2c,0x19101235b0f2d,0x19901235b102e,0x19a01235b0f2f]
  | 18 => #[0x19d01235b102f,0x1a201235b1030,0x1a601235b1031,0x1ad01285c1032,0x1b101285c1132,0x1b501285c1133,0x1b901285c1134,0x1be01285c1135,0x1c201285c1136,0x1c601285c1137,0x1c801235b1237,0x1cc01235b1238,0x1d001235b1239,0x1d901235b133a,0x1d2011d5a123a,0x1d6011d5a133a,0x1db011d5a133b,0x1dd011859133c,0x1e1011859143c,0x1e6011859143d,0x1e3011258143d,0x1e5010c57143e,0x1e3010656143e,0x1e7010a56153e,0x1e5010a55153e,0x1e9010a55153f,0x1e7010a54153f,0x1e4010a53153f,0x1e9011453163f,0x1e6011452163f,0x1e3011451163f,0x1e1011450163f,0x1e2011d4f173f,0x1de01134f163f,0x1e0011d4e173f,0x1d7011c4d173e,0x1d5011c4c173e,0x1d801254c183e,0x1d601254b183e,0x1d301244a183e,0x1cd01244a183d,0x1cb012349183d,0x1c8012348183d,0x1c2012248183c,0x1bf012147183c,0x1c3012947193c,0x1c0012846193c,0x1ba012846193b,0x1b7012645193b,0x1b1012545193a,0x1ae012444193a,0x1ab012343193a,0x1a50122431939,0x1a80129431a39,0x1a50127421a39,0x19e0126421a38,0x19b0124411a38,0x1950122411a37,0x1920121401a37,0x18b011f401a36,0x187011c3f1a36,0x181011a3f1a35,0x18401203f1b35,0x180011e3e1b35]
  | 19 => #[0x179011b3e1b34,0x16f01163d1b33,0x16801133d1b32,0x16401103c1b32,0x15d010d3c1b31,0x15601093c1b30,0x154010b3b1c30,0x14d01073b1c2f,0x14601033b1c2e,0x14200ff3a1c2e,0x13a00fb3a1c2d,0x12e00f3391c2c,0x12700ef391c2b,0x12900f2391d2b,0x12200ee391d2a,0x11a00e9391d29,0x11500e4381d29,0x10d00df381d28,0x10600da381d27,0xfe00d4381d26,0xf600cf381d25,0xe800c3371d24,0xea00c6371e24,0xe100c0371e23,0xd900b9371e22,0xd000b2371e21,0xc700ab371e20,0xbe00a4371e1f,0xb5009d371e1e,0xae0097371f1d,0xa4008f371f1c,0x9a0086371f1b,0x8f007d371f1a,0x850074371f19,0x79006a371f18,0x6d005e371f17,0x5f0052371f16,0x610054372016,0x620057382015,0x540049382014,0x43003a382013,0x2e0026382012,0x34002c392011,0x160010392010,0x39200f,0x39200e,0x39210e,0x3a210d,0x3a210c,0x3a210b,0x3a210a,0x3b210a,0x3b2109,0x3b2108,0x3c2107,0x3c2106,0x3c2206,0x3d2205,0x3d2204,0x3d2203,0x3e2202,0x3e2201,0x92008f452409,0xa0009d46240a]
  | 20 => #[0xb200ae47240c,0xd000c949240f,0xe100d84a2411,0xec00e24b2512,0xf700ec4c2513,0x10700f94d2515,0x11701064e2517,0x121010f4f2518,0x12b0117502519,0x13a012351251b,0x13b012551261b,0x144012c52261c,0x14e013453261d,0x157013b54261e,0x15d013f54261f,0x1660146552620,0x16f014c562621,0x1790155572722,0x1910165592725,0x19a016a5a2726,0x1a201705b2727,0x1b101785c2729,0x1b5017d5d2829,0x1c301855e282b,0x1cc01895f282c,0x1d4018e60282d,0x1dd019261282e,0x1f4019f632931,0x1fd01a2642932,0x20501a5652933,0x20d01a8662934,0x25e01cc6a2d3f,0x25501cf682e3e,0x25301ce672e3e,0x24b01cc662e3d,0x24501cb662e3c,0x24401ce652f3c,0x23c01cb642f3b,0x23101c7622f3a,0x22801c3612f39,0x22001c0602f38,0x22101c3603038,0x21f01c25f3038,0x21901bf5f3037,0x21601be5e3037,0x21001bb5e3036,0x20401b55c3035,0x1fe01b25c3034,0x1fb01b05b3034,0x1f501ad5b3033,0x1f201ab5a3033,0x1ec01a75a3032,0x1e901a5593032,0x1eb01a8593132,0x1e401a5593131,0x1e001a0583031,0x1d8019d573130,0x1d2019957312f,0x1cf019656312f,0x1c9019356312e,0x1c6019055312e,0x1bf018c55312d,0x1bc018a54312d,0x1b6018654312c]
  | 21 => #[0x1ad017f53312b,0x1a3017852312a,0x1990171513129,0x19a0172513229,0x194016e513228,0x191016b503228,0x18a0166503227,0x18701634f3227,0x180015f4f3226,0x17601574e3225,0x17001524e3224,0x16c014e4d3224,0x166014a4d3223,0x15b01414c3222,0x155013c4c3221,0x14a01334b3220,0x140012b4a331f,0x13901254a321e,0x136012249331e,0x12f011c49331d,0x128011749331c,0x11d010d48331b,0x111010347331a,0x10b00fd473319,0xff00f2463318,0xf800ec463317,0xec00e1453316,0xe500db453315,0xd100c9443313,0xd100c9443413,0xca00c3443412,0xbc00b6433411,0xb500af433410,0x9f009a42340e,0x97009342340d,0x7e007b41340b,0x76007341340a,0x450044403406,0x96009140360f,0x9f0099403610,0xa700a1403611,0xaf00a8403612,0xb800b0403613,0xce00c5413615,0xd600cc413616,0xde00d3413617,0xe600da413618,0xec00e0423718,0xf300e7423719,0xfb00ed42371a,0x10800f943371b,0x10f00ff43371c,0x116010643371d,0x122011044371e,0x12a011744371f,0x131011d443720,0x1350121453720,0x13d0127453721,0x144012d453722,0x1480131463722,0x14f0136463723,0x156013c463724,0x15a0140473724,0x1610145473725]
  | 22 => #[0x16c014e483726,0x1780159493827,0x17f015e493828,0x17e015d493728,0x1860163493829,0x18901674a3829,0x190016c4a382a,0x194016f4b382a,0x19b01744b382b,0x1a5017c4c382c,0x1ac01814c382d,0x1af01844d382d,0x1b601894d382e,0x1b9018c4e382e,0x1c001904e382f,0x1ca01984f3830,0x1d4019f503831,0x1dd01a6513832,0x1e401aa513833,0x1e701ac523833,0x1f101b3533834,0x1f201b5533934,0x1f901b9533935,0x1fa01b9543835,0x1fc01bc543935,0x20501c2553936,0x20801c4563936,0x20f01c8563937,0x21101ca573937,0x21801ce573938,0x21b01d0583938,0x22101d4583939,0x22401d6593939,0x22d01db5a393a,0x23901e25c393b,0x24201e75d393c,0x24401e85e393c,0x24d01ed5f393d,0x24f01f05f3a3d,0x25101f2603a3d,0x25001ef60393d,0x25c01f8623a3e,0x26e0201673a3f,0x2700203683a3f,0x26a0200683a3e,0x26b0204683b3e,0x2650201683b3d,0x25e01ff683b3c,0x25801fc683b3b,0x25101f9683b3a,0x24b01f6683b39,0x23c01ee673b37,0x22c01e6663b35,0x21d01dd653b33,0x20501ce633b30,0x1fd01ca623c2f,0x1a7018a5a3c25,0x1470139523c1a,0x13d0130513c19,0x1330127503c18,0x118010f4e3c15,0x393c0a,0x383c0c,0x373c0d]
  | 23 => #[0xa0007363c0f,0x170010353c11,0x1d0015353c12,0x230018343c13,0x31002a343c14,0x34002c333c15,0x4d0045333c16,0x64005b323c18,0x75006b323c19,0x78006d313c1a,0x88007c313c1b,0x960089313c1c,0x99008c303c1d,0xa60098303c1e,0xb300a3303c1f,0xbf00ae303c20,0xc300b12f3c21,0xce00bc2f3c22,0xda00c62f3c23,0xe500d02f3c24,0xef00d92f3c25,0xf400dc2e3c26,0xfa00e22f3c26,0x10400eb2f3c27,0x10800ee2e3c28,0x11200f72e3c29,0x11c00ff2e3c2a,0x12201052f3c2a,0x12b010d2f3c2b,0x13501152f3c2c,0x13001102e3c2c,0x13e011d2f3c2d,0x14801242f3c2e,0x151012c2f3c2f,0x15a01332f3c30,0x168013f303c31,0x1710146303c32,0x179014d303c33,0x17e0150313c33,0x1860157313c34,0x18f015e313c35,0x19c0168323c36,0x1a4016e323c37,0x1a80172333c37,0x1b10178333c38,0x1b4017b343c38,0x1bd0181343c39,0x1c9018a353c3a,0x1cc018d363c3a,0x1d40193363c3b,0x1d80196373c3b,0x1e0019b373c3c,0x1e2019c383b3c,0x1e3019e383c3c,0x1ed01a4393b3d,0x1ef01a6393c3d,0x1f201a93a3c3d,0x1f001a63a3b3d,0x1fb01ae3b3b3e,0x1fe01b13c3b3e,0x20101b33d3b3e,0x21f01ca453b3f,0x22201cc463b3f,0x21d01ca473b3e]
  | 24 => #[0x22001cc483b3e,0x22201ce493b3e,0x21b01ca493b3d,0x21d01cc4a3b3d,0x22001ce4b3b3d,0x21801ca4b3b3c,0x21701c74b3a3c,0x21b01cc4c3b3c,0x21a01c94c3a3c,0x21501c74d3a3b,0x21001c54e3a3a,0x20c01c34f3a39,0x20501bf4f3a38,0x20701c1503a38,0x20001bd503a37,0x1f901b9503a36,0x1fc01bb513a36,0x1f501b7513a35,0x1ee01b3513a34,0x1f101b5523a34,0x1ea01b1523a33,0x1e301ac523a32,0x1dc01a8523a31,0x1d501a3523a30,0x1ce019f523a2f,0x1cd019d52392f,0x1d101a1533a2f,0x1ca019d533a2e,0x1c6019852392e,0x1c3019653392d,0x1bc019253392c,0x1b9018f52392c,0x1b5018d53392b,0x1af018953392a,0x1ab018652392a,0x1a50181523929,0x19e017c523928,0x1980177523927,0x1910172523926,0x18b016e523925,0x1840169523924,0x17a0160513923,0x174015b513922,0x16d0156513921,0x1670151513920,0x15d014950391f,0x156014350381e,0x156014350391e,0x14501344f381c,0x13f012f4f381b,0x139012a4f381a,0x12e01214e3819,0x128011c4e3818,0x11d01124d3817,0x117010d4d3816,0x10600fd4c3814,0xf500ee4b3812,0xe400de4a3810,0xd200cd49380e,0xc500c148380d,0xbf00bc48370c,0xb300b047380b,0x9f009d463709,0x10000d4193334]
  | 25 => #[0x10400d6183235,0x10600d9183335,0x11200e2183336,0x11600e4173237,0x12100ed173238,0x12d00f6173239,0x13300fa16323a,0x13e010316323b,0x13b010016313b,0x146010816313c,0x14b010c17313c,0x156011417313d,0x160011c17313e,0x15e011917303e,0x165012018313e,0x162011d18303e,0x17901301b303f,0x18401371e2f3f,0x17e01341f2f3e,0x1820138202f3e,0x1800135202e3e,0x1840138212e3e,0x17f0136222e3d,0x1830139232e3d,0x17e0137242e3c,0x182013a252e3c,0x1790134252e3b,0x17d0138262e3b,0x17b0134262d3b,0x17f0138272d3b,0x1760132272d3a,0x17a0136282d3a,0x1760133292d39,0x17a01372a2d39,0x17101312a2d38,0x17501352b2d38,0x16d012f2b2d37,0x17101322c2d37,0x168012c2c2d36,0x16a012d2d2c36,0x166012b2e2c35,0x16201292f2c34,0x15e0127302c33,0x162012b312c33,0x15a0125312c32,0x151011f312c31,0x1560123322c31,0x1520121332c30,0x1480118332b2f,0x14d011d342b2f,0x1440117342b2e,0x149011b352b2e,0x1410115352b2d,0x1460119362b2d,0x13d0113362b2c,0x13a0112372b2b,0x132010b372b2a,0x1370110382b2a,0x12f010a382b29,0x12c0108392b28,0x12a0106392a28,0x1220100392a27,0x12000ff3a2a26,0x11800f93a2a25]
  | 26 => #[0x11d00fe3b2a25,0x11500f83b2a24,0x10d00f13b2a23,0x11300f73c2a23,0x10b00f03c2a22,0x10300ea3c2a21,0x10200e83c2921,0x10100e93d2a20,0xf800e13d291f,0xf600e13e291e,0xee00da3e291d,0xe700d43e291c,0xe500d43f291b,0xde00cd3f291a,0xd600c73f2919,0xce00c03f2918,0xc700b93f2917,0xcd00c0402817,0xc500b9402816,0xbe00b2402815,0xb600ac402814,0xae00a5402813,0x9f0098412810,0x97009141270f,0x98009241280f,0x90008b41280e,0x88008341270d,0x81007c41270c,0x79007541270b,0x71006e41270a,0x6a0067412709,0x620060412708,0x5b0059412707,0x3d2505,0x3d2506,0x3c2508,0x3c2509,0x3b250b,0x3a240d,0x39240f,0x1b0014382411,0x34002c372413,0x45003a362315,0x440038352316,0x56004a352317,0x560049342318,0x570048332319,0x67005833231a,0x68005832231b,0x77006532231c,0x67005631221c,0x76006331221d,0x78006430221e,0x7b00652f221f,0x8900722f2220,0x8b00732e2221,0x8e00742d2222,0x9100762c2223,0x8e00732c2123,0x9b007e2c2124,0x9400772a2125,0xa200822a2126,0xa50084292127,0xa90086282128]
  | 27 => #[0xac0088272129,0xad008726202a,0xb1008925202b,0xb5008c24202c,0xb9008e23202d,0xc5009823202e,0xbe009122202e,0xca009a22202f,0xc2009321202f,0xbe008f211f2f,0xca0099211f30,0xcf009b201f31,0xc700941f1f31,0xd3009e1f1f32,0xcc00971e1f32,0xd0009a1d1f33,0xd5009c1c1f34,0xd100981c1e34,0xd6009a1b1e35,0xdb009d1a1e36,0xe000a0191e37,0xd9009a181e37,0xe500a3181e38,0xde009c171e38,0xe500a0171d39,0xde009a161d39,0xe3009d151d3a,0xe900a0141d3b,0xee00a2131d3c,0xe20097121c3c,0xe7009a111c3d,0xed009d101c3e,0x6f003a191533,0x6900371a1532,0x5200271c1430,0x4c00231d142f,0x40001b1f142d,0xf00021f142c,0x27000c20132c,0x21132a,0x231328,0x231228,0x241327,0x251226,0x261225,0x271224,0x281223,0x2a1120,0x2b111f,0x2c111e,0x2e111b,0x2f101a,0x301019,0x321016,0x341014,0x340f13,0x350f12,0x370f0f,0x380e0d,0x390e0c,0x3e0d03,0x450043410c05,0x820075430b0c,0x870077430b0d]
  | 28 => #[0xa10082440a11,0xa60084440a12,0xab0085440a13,0xb00086440a14,0xae007c440914,0xb50086440a15,0xba0087440a16,0xb7007d440916,0xbc007d440917,0xc1007d440918,0xc6007d440919,0xca007d44091a,0xcf007e44091b,0xd0007144081c,0xd5007144081d,0xda007144081e,0xde007144081f,0xe30071440820,0xdd0063430721,0xe20071430821,0xe70071430822,0xe60063430723,0xeb0063430724,0xea0063420725,0xef0063420726,0xf30063420727,0xe70056410627,0xeb0056410628,0xf00056410629,0xef005640062a,0xf4005640062b,0xf300563f062c,0xf700563f062d,0xe700483e052d,0xec00483e052e,0xf000483e052f,0xea00483d052f,0xef00483d0530,0xf300483d0531,0xe000393c0431,0xe400393c0432,0xde00393b0432,0xe200393b0433,0xe100393a0434,0xdc0038390434,0xe00038390435,0xcb002a380336,0xc90029370337,0xc30029360337,0xc70029360338,0xa4001a350238,0xc50028350339,0xc00027340339,0xa20019340239,0x9f001933023a,0x9d001832023b,0x96001731023b,0x5b000730013c,0x5100062f013c,0x4c00052e013d,0x2d003d,0x3e00032d013d,0x4600042d013e,0x2b003e]
  | 29 => #[0x2a003e,0x23003f,0x22003f,0x21003e,0x20003e,0x20003d,0x1f003d,0x1f003c,0x1e003c,0x1e003b,0x1e003a,0x1d003a,0x1d0039,0x1d0038,0x1d0037,0x1d0036,0x1d0035,0x1d0034,0x1d0033,0x1e0033,0x1e0032,0x1e0031,0x1e0030,0x1f0130,0x1f012f,0x1f002e,0x1f012e,0x20012d,0x20012c,0x21022a,0x210229,0x220228,0x230226,0x230326,0x240224,0x240324,0x260321,0x27041f,0x28041e,0x29041c,0x2a041b,0xdd00c24c0b12,0xea00ca4d0b14,0x10f00e0500c19,0x12600ed520d1c,0x13000f4530c1e,0x13200f4530d1e,0x13e00fa540d20,0x1460100550d21,0x14a0100550d22,0x1580106560e24,0x164010c570e26,0x168010c570e27,0x1700112580e28,0x1740112580e29,0x1770112580f29,0x17b0112580f2a,0x1830118590f2b,0x1870118590f2c,0x18b0118590f2d,0x196011d5a102e,0x197011d5a0f2f,0x19a011d5a102f,0x19f011d5a1030]
  | 30 => #[0x1a3011d5a1031,0x1a7011d5a1032,0x1ab011d5a1132,0x1af011d5a1133,0x1b4011d5a1134,0x1b8011d5a1135,0x1bc011d5a1136,0x1c1011d5a1137,0x1c5011d5a1237,0x1c9011d5a1238,0x1c70118591238,0x1cb0118591239,0x1d4011859133a,0x1cd011258123a,0x1d1011258133a,0x1d6011258133b,0x1d3010c57133b,0x1d8010c57133c,0x1dc010c57143c,0x1de010656143d,0x1dc010055143d,0x1e0010055143e,0x1de00ff54143e,0x1df010a53153e,0x1e2010a52153f,0x1df010a51153f,0x1dd010950153f,0x1dc01134e163f,0x1d901134d163f,0x1dd011d4d173f,0x1d601134c163f,0x1da011c4c173f,0x1d8011c4b173f,0x1d2011c4b173e,0x1cf011b4a173e,0x1cd011b49173e,0x1d0012449183e,0x1cd012348183e,0x1c5012247183d,0x1c2012146183d,0x1b9011f45183c,0x1ba012644193c,0x1b1012443193b,0x1ae012342193b,0x1a8012242193a,0x1a4012041193a,0x19e011f411939,0x19e0124401a39,0x1980122401a38,0x19401203f1a38,0x18a011c3e1a37,0x183011a3e1a36,0x18001183d1a36,0x17901153d1a35,0x17801183c1b35,0x17101153c1b34,0x16d01133b1b34,0x16601103b1b33,0x15f010d3b1b32,0x15b01093a1b32,0x15401063a1b31,0x14d01023a1b30,0x14b0103391c30,0x1440100391c2f]
  | 31 => #[0x13800f8381c2e,0x13100f3381c2d,0x12900ef381c2c,0x12400ea371c2c,0x11d00e6371c2b,0x11f00e9371d2b,0x11700e4371d2a,0x10f00df371d29,0x10a00da361d29,0x10200d5361d28,0xfa00cf361d27,0xf200c9361d26,0xe900c3361d25,0xe100bd361d24,0xe300c0361e24,0xda00b9361e23,0xd200b2361e22,0xca00ac351e22,0xc900ab361e21,0xc000a4361e20,0xb8009d351e20,0xb6009d361e1f,0xad0095361e1e,0x9c0086351f1d,0xa5008f361f1d,0x9b0086361f1c,0x90007d361f1b,0x850073361f1a,0x790068361f19,0x6c005d361f18,0x5e0050361f17,0x520046372015,0x400036372014,0x28001f372013,0x372012,0x382011,0x382010,0x38200f,0x39210d,0x39210c,0x3b2107,0x3c2205,0x3f2800,0x402800,0xe000e402801,0x390039412802,0x3f003f412803,0x560055422804,0x5c005b422805,0x6e006d432806,0x740073432907,0x850083442908,0x840082442808,0x8a0088442909,0x99009645290a,0xa700a346290b,0xad00a846290c,0xba00b547290d,0xc000ba47290e,0xc600c048290e,0xcc00c548290f,0xd800d0492910,0xde00d6492a11,0xe900e04a2a12]
  | 32 => #[0xf500eb4b2a13,0x10000f44c2a14,0x10500f94c2a15,0x11001024d2a16,0x11601074d2a17,0x12001104e2a18,0x12a01194f2a19,0x12b011a4f2b19,0x1350122502b1a,0x13a0126502a1b,0x13b0127502b1b,0x144012f512b1c,0x14e0137522b1d,0x154013b522b1e,0x158013f532b1e,0x15d0143532b1f,0x167014b542b20,0x1700152552b21,0x17a0159562b22,0x17b015b562c22,0x1840162572c23,0x18a0165572c24,0x18d0169582c24,0x193016c582c25,0x19c0173592c26,0x1a501795a2c27,0x1ae017f5b2c28,0x1b301825b2c29,0x1b701855c2c29,0x1bf018b5d2c2a,0x1c5018e5d2c2b,0x1c601905d2d2b,0x1cf01965e2d2c,0x1d8019b5f2d2d,0x1e001a0602d2e,0x1e601a3602d2f,0x1e901a5612d2f,0x1ef01a7612d30,0x1f201a9622d30,0x1f901af622e31,0x20101b3632e32,0x20001b0632d32,0x20a01b8642e33,0x21201bb652e34,0x21b01bf662e35,0x22101c1662e36,0x22301c2672e36,0x22901c4672e37,0x22d01ca682f37,0x23301cb682f38,0x23101c7682e38,0x23501cd692f38,0x23b01ce692f39,0x24401d16a2f3a,0x24a01d26a2f3b,0x24c01d36b2f3b,0x25401d96b303c,0x25201d46b2f3c,0x25601da6c303c,0x25c01db6c303d,0x26201dd6c303e,0x26401dd6d303e,0x26601e26d313e,0x26c01e36d313f]
  | 33 => #[0x26a01e36c313f,0x26b01e76c323f,0x26901e66b323f,0x26101e46a323e,0x25f01e369323e,0x26101e769333e,0x25801e468333d,0x25601e367333d,0x25001e167333c,0x24d01e066333c,0x24701de66333b,0x24501dd65333b,0x23c01d964333a,0x23a01d863333a,0x23401d5633339,0x23501d9633439,0x23301d7623439,0x22c01d4623438,0x22a01d3613438,0x22401d0613437,0x22101ce603437,0x21801c95f3436,0x21201c65f3435,0x20f01c45e3435,0x20d01c25d3435,0x20601bf5d3434,0x1ff01bc5c3533,0x1f401b45b3432,0x1f501b75b3532,0x1f301b45a3532,0x1ec01b15a3531,0x1e301ab593530,0x1e001a8583530,0x1da01a458352f,0x1d0019e57352e,0x1c7019756352d,0x1be019055352c,0x1b7018c55352b,0x1b4018954352b,0x1af018754362a,0x1ac018453362a,0x1a4017e533529,0x1a5017f533629,0x19b0178523628,0x1910170513627,0x1880168503626,0x1810163503625,0x177015b4f3624,0x16d01524e3623,0x166014d4e3622,0x163014a4d3622,0x15c01454d3621,0x152013c4c3620,0x14b01364c361f,0x14701324b361f,0x140012d4b361e,0x141012e4b371e,0x13601254a371d,0x12f011f4a371c,0x124011549371b,0x11e010f49371a,0x119010b48371a,0x1120105483719,0x10600fa473718]
  | 34 => #[0x10000f4473717,0xf900ef473716,0xf300e9463716,0xed00e3463715,0xe000d7453714,0xd900d1453713,0xd200cb453712,0xc500be443711,0xbe00b8443810,0xb700b244380f,0xaf00aa43370f,0xa800a443380e,0xa1009d43380d,0x91008d42380c,0x89008642380b,0x82007f42380a,0x6f006d413809,0x670065413808,0x5f005d413807,0x570056413806,0x4f004e413805,0x3c003b403805,0x320031403804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3900,0x3f3901,0x3f3902,0x3f3903,0x3f3904,0x1b001a3f3905,0x2d002c3f3906,0x3b003a3f3907,0x4700463f3908,0x5300513f3909,0x5d005b3f390a,0x6800653f390b,0x71006e3f390c,0x7b00773f390d,0x8500803f390e,0x8e00893f390f,0x9700913f3910,0xa0009a3f3a11,0xa900a23f3a12,0xb100aa3f3913,0xb200aa3f3a13,0xc200ba403a14,0xca00c2403a15,0xd200c9403a16,0xda00d0403a17,0xe200d7403a18,0xe800dd413a18,0xf000e4413a19,0xf800eb413a1a,0x10000f2413a1b,0x10c00fd423a1c,0x1140104423a1d,0x11c010a423a1e,0x1280115433a1f,0x12f011c433a20,0x13b0126443a21]
  | 35 => #[0x142012c443a22,0x14e0136453a23,0x155013c453a24,0x1610147463b25,0x168014d463b26,0x167014b463a26,0x1730156473b27,0x17b015c473b28,0x17e015f483b28,0x1850165483b29,0x190016d493b2a,0x1970173493b2b,0x19a01764a3b2b,0x1a2017b4a3b2c,0x1ac01834b3b2d,0x1b301884b3b2e,0x1b6018b4c3b2e,0x1c001934d3b2f,0x1c701984d3b30,0x1d1019f4e3b31,0x1db01a74f3b32,0x1e501ae503b33,0x1ef01b5513b34,0x1f001b7513c34,0x1fa01be523c35,0x1f901bc523b35,0x20401c4533c36,0x20601c7543c36,0x20d01cb543c37,0x21001cd553c37,0x21701d1553c38,0x21a01d3563c38,0x22101d7563c39,0x22301d9573c39,0x22d01df583c3a,0x23601e5593c3b,0x23801e65a3c3b,0x23b01e85b3c3b,0x24201ec5b3c3c,0x24401ee5c3c3c,0x24b01f15c3c3d,0x24d01f35d3c3d,0x25001f45e3c3d,0x25901f95f3c3e,0x25b01fb603c3e,0x25d01fc613c3e,0x2650202613d3f,0x2660201623c3f,0x2680204623d3f,0x26a0205633d3f,0x2680202633c3f,0x26c0207643d3f,0x26e0208653d3f,0x270020a663d3f,0x26a0207663d3e,0x26c0209673d3e,0x2650206673d3d,0x25f0203673d3c,0x2580200673d3b,0x25201fd673d3a,0x24b01fa673d39,0x24501f7673d38,0x24201f5663d38,0x23c01f2663d37]
  | 36 => #[0x23501ee663d36,0x23301ec653d36,0x22c01e9653d35,0x22601e5653d34,0x22401e5643e34,0x21e01e2643e33,0x21d01e0643d33,0x21601dc643d32,0x21701de643e32,0x21501dc633e32,0x20d01d6633d31,0x20501d2623e30,0x1fe01cc623d2f,0x1ff01ce623e2f,0x1fc01cb613e2f,0x1f601c7613e2e,0x1f001c3613e2d,0x1ed01c0603e2d,0x1e701bc603e2c,0x1dd01b55f3e2b,0x1d401ae5e3e2a,0x1ce01aa5e3e29,0x1cb01a75d3e29,0x1c501a35d3e28,0x1bb019b5c3e27,0x1b501975c3e26,0x1b201945b3e26,0x1ac018f5b3e25,0x1a301885a3e24,0x1990180593e23,0x1900178583e22,0x1890173583e21,0x1860170573e21,0x180016b573e20,0x1760163563e1f,0x170015e563e1e,0x16c015a553e1e,0x1660155553e1d,0x1630152543e1d,0x15c014d543e1c,0x1560148543e1b,0x1530144533e1b,0x14c013f533e1a,0x1420136523e19,0x138012c513e18,0x12e0123503e17,0x128011e503e16,0x12301194f3e16,0x11d01144f3e15,0x113010a4e3e14,0x10801004d3e13,0x10200fb4d3e12,0xfd00f64c3e12,0xf700f04c3e11,0xf100eb4b3e11,0xeb00e64b3e10,0xdf00db4a3e0f,0xd300cf493e0e,0xcd00ca493e0d,0xc100be483e0c,0xb400b1473e0b,0xae00ac473e0a,0xa600a4463e0a,0xa0009e463e09]
  | 37 => #[0x9b0099463e08,0x920090453e08,0x820081443e07,0x7d007c443e06,0x6b006b433e05,0x660065433e04,0x580058423e04,0x520052423e03,0x3a003a413e02,0x380038413e01,0x100010403e01,0x403e00,0x3f3e00,0x3e3e01,0x3d3e02,0x3d3e03,0x3c3e03,0x3c3e04,0x3b3e05,0x3b3e06,0x3a3e07,0x3a3e08,0x393e08,0x393e09,0x383e0a,0x383e0b,0x373e0c,0x80005363e0d,0xf000b363e0e,0x160010353e0f,0x1d0015353e10,0x230019343e11,0x29001d343e12,0x28001d333d13,0x330025333e14,0x320024323d15,0x3d0034323e16,0x54004b323e17,0x3d0035313d17,0x56004c313d18,0x6a0060313e19,0x6d0062303d1a,0x7d0072303d1b,0x8d0080303d1c,0x8100752f3d1c,0x9000832f3d1d,0x9e00902f3d1e,0xac009c2f3d1f,0xb0009f2e3d20,0xbc00ab2e3d21,0xc800b62e3d22,0xd400c02e3d23,0xdf00cb2e3d24,0xd800c42d3d24,0xe400ce2d3d25,0xef00d82d3d26,0xf900e12d3d27,0x10400ea2d3d28,0x10e00f32d3d29,0x11800fc2d3d2a,0x12201042d3d2b,0x12c010d2d3d2c,0x13601152d3d2d,0x13f011d2d3d2e]
  | 38 => #[0x14901252d3d2f,0x152012c2d3d30,0x16001382e3d31,0x16901402e3d32,0x17301472e3d33,0x18001522f3d34,0x18901592f3d35,0x1950163303d36,0x19e0169303d37,0x1ab0173313d38,0x1b7017d323d39,0x1c00183323d3a,0x1e5019e363c3d,0x1eb01a3383c3d,0x1f301a9383c3e,0x1f701ab393c3e,0x1fa01ae3a3c3e,0x20501b63b3c3f,0x20801b83c3c3f,0x20b01bb3d3c3f,0x20e01bd3e3c3f,0x21101c03f3c3f,0x21401c2403c3f,0x21701c4413c3f,0x21601c84a3b3c,0x20f01c44a3b3b,0x21101c64b3b3b,0x20a01c14b3b3a,0x20c01c44c3b3a,0x1690152503821,0x162014d503820,0x15801444f381f,0x14c013a4f381d,0xef00e84a3712,0xd700d249370f,0xcb00c648370e,0xbe00ba47370d,0xab00a846370b,0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3e3600,0x3e3601,0x3d3602,0x3c3603,0x3c3604,0x3b3604,0x37350a,0x35350d,0x34350e,0x34350f,0x33350f,0x333510,0x323511,0x313512,0x303513,0x303514,0x2d3417,0xd00092b341a,0x11000b2a341b,0x15000e2a341c,0x15000e29341c,0x19001029341d]
  | 39 => #[0x1c001328341e,0x21001527341f,0x490039273420,0x2f0021263420,0x510040263421,0x590047253422,0x6f005c253423,0x73005e243324,0x650051233324,0x7a0064233325,0x6c0057223325,0x80006a223326,0x87006f213327,0x98007f213328,0x8e0075203328,0x9f0084203329,0xa500891f332a,0xb400971f332b,0xab008e1e332b,0xba009b1e332c,0xc000a01d332d,0xc400a21c322e,0xd200ae1c322f,0xca00a71b322f,0xd800b31b3230,0xd100ac1a3230,0xde00b71a3231,0xd700b1193231,0xe400bc193232,0xf100c7193233,0xeb00c1183233,0xf700cb183234,0xf100c5173234,0xfb00cd173135,0x10700d7173136,0x10d00db163137,0x11900e5163138,0x12500ee163139,0x11f00e9153139,0x12b00f215313a,0x12800ef15303a,0x13300f815303b,0x13f010015303c,0x14a010815303d,0x1470105152f3d,0x1560111162f3e,0x165011d172f3f,0x16a0121182f3f,0x167011d182e3f,0x16b0121192e3f,0x17001251a2e3f,0x17401291b2e3f,0x179012c1c2e3f,0x17601291c2d3f,0x17d01301d2e3f,0x17001261d2d3e,0x175012a1e2d3e,0x179012d1f2d3e,0x17001271f2d3d,0x174012b202d3d,0x178012e212d3d,0x16c0125212c3c,0x1710128222c3c,0x175012c232c3c]
  | 40 => #[0x16c0126232c3b,0x170012a242c3b,0x174012d252c3b,0x16b0127252c3a,0x170012b262c3a,0x1660125262c39,0x16b0128272c39,0x1680125272b39,0x1640123282b38,0x1680127292b38,0x15f0121292b37,0x16401252a2b37,0x15f01222b2b36,0x15b01202c2b35,0x15001172c2a34,0x157011e2d2b34,0x15101192e2a33,0x155011d2f2a33,0x14d01172f2a32,0x14401112f2a31,0x1490115302a31,0x1450113312a30,0x13d010d312a2f,0x1410111322a2f,0x13e0110332a2e,0x13c010d33292e,0x133010733292d,0x138010b34292d,0x130010534292c,0x12d010435292b,0x12a010236292a,0x12100fc362929,0x1270101372929,0x11e00fa372928,0x11d00f8372828,0x11c00f9382927,0x11300f3382926,0x11200f1382826,0x10a00ea382825,0x10f00ef392825,0x10700e9392824,0x10d00ee3a2824,0x10500e83a2823,0xfd00e23a2822,0xfa00e13b2821,0xf200da3b2820,0xf800e03c2820,0xf100da3c281f,0xef00d83c271f,0xe700d13c271e,0xe600d13d271d,0xde00cb3d271c,0xd600c43d271b,0xd500c43e271a,0xcd00bd3e2719,0xc500b63e2718,0xbd00b03e2717,0xbc00ae3e2617,0xc400b63f2617,0xbc00af3f2616,0xb400a83f2615,0xac00a13f2614,0xa4009a3f2613,0x9c00933f2612]
  | 41 => #[0xa5009c402612,0x9d0095402611,0x96008e402610,0x8d008740250f,0x8e008740260f,0x86008040260e,0x7d007840250d,0x75007140250c,0x6d006940250b,0x64006140250a,0x5c0059402509,0x530051402508,0x4a0048402407,0x4a0049402507,0x410040402506,0x380037402405,0x2e002e402404,0x240024402403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3f2401,0x3f2302,0x3f2303,0x3e2303,0x3e2304,0x3e2305,0x3e2306,0x3d2307,0x3d2308,0x3d2309,0x3c230a,0x3c220a,0x3c220b,0x3b220c,0x1600123b220d,0x32002c3b220e,0x3a220e,0x2900233a220f,0x1e0018392210,0x380031392211,0x4b0042392212,0x310028382112,0x45003c382113,0x56004b382114,0x420038372114,0x540049372115,0x530047362116,0x620055362117,0x620054352118,0x700061352119,0x620053342119,0x6e005e34201a,0x6f005d33201b,0x7d006933201c,0x70005d32201c,0x7e006a32201d,0x8b007532201e,0x7f006a31201e,0x8c007531201f,0x81006b30201f,0x8e0076302020,0x9000772f2021]
  | 42 => #[0x8e00742f1f21,0x9000752e1f22,0x9d00802e1f23,0x9300762d1f23,0x9f00812d1f24,0xa200822c1f25,0x9800792b1f25,0xa500842b1f26,0xa800852a1f27,0xb1008c2a1e28,0xa80083291e28,0xb4008d291e29,0xab0085281e29,0xb7008f281e2a,0xaf0087271e2a,0xbb0091271e2b,0xb30089261e2b,0xbf0093261e2c,0xb6008b251e2c,0xc20095251e2d,0xba008d241e2d,0xc20092241d2e,0xc60094231d2f,0xbe008d221d2f,0xca0096221d30,0xce0099211d31,0xd3009b201d32,0xd7009d1f1d33,0xd300981f1c33,0xcb00921e1c33,0xd7009a1e1c34,0xd000941d1c34,0xdb009d1d1c35,0xd400961c1c35,0xe0009f1c1c36,0xd900991b1c36,0xe500a11b1c37,0xde009b1a1c37,0xd900961a1b37,0xdd0098191b38,0xe2009a181b39,0xe7009d171b3a,0xe00097161b3a,0xec009f161b3b,0xe70099161a3b,0xe00093151a3b,0xec009c151a3c,0xe50096141a3c,0xde0090131a3c,0xd8008a13193c,0xea0098131a3d,0xdd008c12193d,0xe9009412193e,0xe2008f11193e,0xe1008a10183f,0xda008310173f,0xd3007c10163f,0xc6007310163e,0xbf006b10153e,0xb1006210153d,0xb9006911153d,0xab005f11153c,0xac005e12143c,0x9d005412143b]
  | 43 => #[0xa7005b13143b,0x98005113143a,0x92004e141439,0x890045141339,0x770039141338,0x830042151338,0x710036151337,0x6b0032161336,0x550023161335,0x65002f171335,0x580025171235,0x3c0014171234,0x520021181234,0x33000f181233,0x28000a191232,0x191131,0x1900041a1231,0x3c00151b1231,0x1b1130,0x1c112f,0x1d112e,0x1d112d,0x1e112d,0x1e112c,0x1f102c,0x20102b,0x20102a,0x211029,0x221029,0x221028,0x231027,0x241026,0x240f26,0x250f25,0x260f24,0x270f23,0x270f22,0x280f22,0x280e21,0x290f21,0x290f20,0x2a0e1f,0x2b0e1e,0x2c0e1d,0x2c0e1c,0x2d0e1c,0x2d0e1b,0x2e0e1a,0x2e0d1a,0x2f0d19,0x300d18,0x300d17,0x310d17,0x310d16,0x320d15,0x320d14,0x330d14,0x330d13,0x340c12,0x350c11,0x350c10,0x360c10,0x360c0f,0x370c0e]
  | 44 => #[0x370c0d,0x370b0d,0x380b0c,0x390b0b,0x390b0a,0x3a0b0a,0x3a0b09,0x3a0b08,0x3b0b08,0x3b0b07,0x3c0b06,0x3c0b05,0x3c0a05,0x3d0a04,0x3d0a03,0x3e0a02,0x3e0a01,0x3f0a01,0x3f0a00,0x3f0900,0x400a00,0xb000b400901,0x3a0039410903,0x3f003d410904,0x550051420905,0x590054420906,0x5c0055420807,0x610058420808,0x6d0063430808,0x710065430809,0x75006743080a,0x7a006843080b,0x88007044080c,0x8c007044080d,0x90007044080e,0x95007044080f,0x93007044070f,0x970070440710,0xa4007d450711,0xa8007d450712,0xac007d450713,0xb0007d450714,0xad007d450614,0xb1007d450615,0xb5007d450616,0xb9007d450617,0xbe007d450618,0xc2007d450619,0xc6007d45061a,0xca007d45061b,0xc9007d45051c,0xcd007d45051d,0xd1007d45051e,0xd5007d45051f,0xd9007d450520,0xd5007d450421,0xd8007d450422,0xdc007d450423,0xd60070440423,0xda0070440424,0xdd0070440425,0xe10070440426,0xdf0061430427,0xd30061430327]
  | 45 => #[0xd60061430328,0xd90061430329,0xd4004f420329,0xd7004f42032a,0xda004f42032b,0xc6004f42022b,0xd9003841032c,0xdc003841032d,0xc6003841022d,0xc4001d40022e,0xc6001d40022f,0xc4001d3f0230,0xc6001d3f0231,0x99000e3e0131,0x9a000e3e0132,0x97000e3d0133,0x99000e3d0134,0x95000e3c0134,0x3c0034,0x91000e3b0135,0x3b0035,0x3b0036,0x3a0036,0x3a0037,0x390037,0x390038,0x380038,0x370039,0x36003a,0x35003a,0x35003b,0x34003b,0x33003b,0x33003c,0x32003c,0x31003d,0x2f003d,0x27013f,0x26013f,0x25013f,0x24013f,0x24013e,0x24023e,0x23023e,0x22023e,0x22023d,0x21033d,0x21023d,0x21033c,0x20033c,0x20033b,0x20043b,0x1f043b,0x1f043a,0x1f0439,0x1f0438,0x1f0538,0x1f0537,0x1f0536,0x1f0535,0x1f0635,0x1f0634,0x1f0633,0x1f0632]
  | 46 => #[0x1f0631,0x200630,0x200730,0x20072f,0x20072e,0x21072d,0x21082c,0x21082b,0x22082b,0x22082a,0x220829,0x230829,0x230828,0x230827,0x240826,0x240926,0x240925,0x250924,0x250923,0x260923,0x260922,0x270a21,0x270a20,0x270920,0x280a1f,0x290a1e,0x290a1d,0x2a0a1c,0x2b0a1b,0x2b0b1a,0x2c0b19,0x2c0b18,0x2d0b17,0x2e0b17,0x2e0b16,0x2e0b15,0x2f0b15,0x300b14,0x300b13,0x300c13,0x310c12,0x320c11,0x320c10,0x330c0f,0x340c0f,0x340c0e,0x340d0d,0x350d0d,0x360d0c,0x360d0b,0x370d0a,0x380d09,0x380d08,0x390d07,0x3a0d07,0x3a0d06,0x3a0e05,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f0e00]
  | 47 => #[0x3f0f00,0x400f00,0xc000c400e01,0x380038410f01,0x380038410f02,0x4f004f420f03,0x610061430f04,0x650062430f05,0x710070440f05,0x740071440f06,0x7f007d451006,0x83007f451007,0x90008b461008,0x94008e461009,0xa1009947100a,0xac00a348100b,0xb000a648100c,0xbc00af49100d,0xc000b149100e,0xc600b74a100e,0xcb00bb4a110f,0xd200c14b110f,0xd600c34b1110,0xe000ca4c1111,0xea00d04d1112,0xee00d14d1113,0xf800d64e1114,0xfd00dc4e1215,0x10200e04f1215,0x10500db4f1116,0x10600e14f1216,0x10f00e5501217,0x11400e5501218,0x11d00e8511219,0x12100e851121a,0x12600ed52121a,0x12a00ed52121b,0x12b00f252131b,0x13400f453131c,0x13900f453131d,0x14100fa54131e,0x14600fa54131f,0x14a010055131f,0x14e0100551320,0x1560106561321,0x15b0106561322,0x1610106561423,0x165010c571423,0x16a010c571424,0x16e010c571425,0x1760112581426,0x17b0112581427,0x1830118591428,0x1880118591429,0x18a0118591529,0x18e011859152a,0x192011d5a152a,0x196011d5a152b,0x19b011d5a152c,0x1a301235b152d,0x1aa01235b162e,0x1ac01235b152f,0x1af01235b162f,0x1b401235b1630]
  | 48 => #[0x1b901235b1631,0x1c001285c1632,0x1c301285c1732,0x1c801285c1733,0x1cd01285c1734,0x1d201285c1735,0x1d701285c1736,0x1dc01285c1737,0x1dc01285b1837,0x1e101285b1838,0x1e601285b1839,0x1eb01285b183a,0x1e801285a183a,0x1ec01325a193a,0x1f101325a193b,0x1f3013259193c,0x1fc013b591a3d,0x1f9013b581a3d,0x1f6013158193d,0x1fc013b571a3e,0x1f9013b561a3e,0x1fd0143561b3e,0x1fa0143551b3e,0x2000143551b3f,0x1fd0143541b3f,0x1fb0143531b3f,0x1fe014b531c3f,0x1fb014b521c3f,0x1f9014a511c3f,0x1f6014a501c3f,0x1f401494f1c3f,0x1f401504e1d3f,0x1ec014f4d1d3e,0x1e9014e4c1d3e,0x1e6014d4b1d3e,0x1e4014c4a1d3e,0x1e101524a1e3d,0x1de0151491e3d,0x1db0150481e3d,0x1d5014f481e3c,0x1d2014d471e3c,0x1cf014c461e3c,0x1c9014a461e3b,0x1cc0151461f3b,0x1c9014f451f3b,0x1c2014d451f3a,0x1bf014b441f3a,0x1bc014a431f3a,0x1b60148431f39,0x1b30146421f39,0x1ac0143421f38,0x1ac0147412038,0x1a50144412037,0x1a20142402037,0x19b013f402036,0x197013c3f2036,0x19101393f2035,0x18d01373e2035,0x18601333e2034,0x18801383e2134,0x17d01313d2133,0x176012d3d2132,0x172012a3c2132,0x16b01263c2131]
  | 49 => #[0x16401223c2130,0x160011f3b2130,0x159011b3b212f,0x154011a3b222e,0x14f01163a222e,0x14801113a222d,0x13b010839222c,0x134010339222b,0x12c00fe39222a,0x12500f8392229,0x11f00f4382229,0x12100f6382329,0x11900f1382328,0x11100eb382327,0x10900e5382326,0x10100df382325,0xf300d3372324,0xeb00cc372323,0xe200c5372322,0xe400c7372422,0xdb00c0372421,0xd200b9372420,0xc900b237241f,0xc000aa37241e,0xb600a237241d,0xac009937241c,0xa2009137241b,0x99008937251a,0x8e0080372519,0x8d007e372419,0x830075372518,0x77006a372517,0x6a005e372516,0x6a0060382515,0x5d0053382514,0x4d0044382513,0x3c0034382612,0x3e0037392511,0x290023392610,0x39260f,0x39260e,0x3a260d,0x3a260c,0x3a260b,0x3a260a,0x3b260a,0x3b2609,0x3b2708,0x3c2707,0x3c2706,0x3d2705,0x3d2704,0x3d2703,0x3e2702,0x3e2701,0x3f2a00,0x402a00,0xf000f402a01,0x390039412a02,0x3f003f412a03,0x560056422b04,0x5c005b422b05,0x6f006e432a06,0x6f006e432b06]
  | 50 => #[0x750073432b07,0x850083442b08,0x8b0088442b09,0x9a0097452b0a,0xa800a4462b0b,0xad00a9462b0c,0xbb00b6472b0d,0xc000bb472b0e,0xc700c2482c0e,0xcd00c7482c0f,0xd900d2492c10,0xdf00d7492c11,0xea00e24a2c12,0xf600ec4b2c13,0x10100f64c2c14,0x10600fb4c2c15,0x11101044d2c16,0x11701094d2c17,0x12101124e2c18,0x12c011c4f2d19,0x1360125502d1a,0x13c0129502d1b,0x1460131512d1c,0x150013a522d1d,0x156013e522d1e,0x1590142532d1e,0x15f0146532d1f,0x169014d542d20,0x1730156552e21,0x17b015c562d22,0x17c015e562e22,0x1860165572e23,0x18b0169572e24,0x18f016c582e24,0x1950170582e25,0x19e0177592e26,0x1a7017d5a2e27,0x1b001835b2e28,0x1b601875b2e29,0x1ba018c5c2f29,0x1c301925d2f2a,0x1c701935d2e2b,0x1c901955d2f2b,0x1d1019b5e2f2c,0x1da01a05f2f2d,0x1e301a6602f2e,0x1e901a9602f2f,0x1ec01ab612f2f,0x1f201ad612f30,0x1f401b0622f30,0x1fc01b5623031,0x20401ba633032,0x20301b7632f32,0x20d01be643033,0x21501c2653034,0x21e01c6663035,0x22401c9663036,0x22601ca673036,0x22c01cc673037,0x23001d1683137,0x23601d3683138,0x23501cf683038,0x23901d5693138,0x23f01d7693139]
  | 51 => #[0x24701da6a313a,0x24d01db6a313b,0x24f01dc6b313b,0x25501de6b313c,0x25701e26b323c,0x25901e36c323c,0x25f01e56c323d,0x26501e66c323e,0x26801e76d323e,0x26901eb6d333e,0x26f01ed6d333f,0x26d01ec6c333f,0x26b01eb6b333f,0x26d01ef6b343f,0x26401ed6a343e,0x26201eb69343e,0x25a01e868343d,0x25901eb67353d,0x25101e567343c,0x25301e967353c,0x25101e866353c,0x24a01e566353b,0x24801e465353b,0x23f01e064353a,0x23d01de63353a,0x23701dc633539,0x23401da623539,0x22e01d8623538,0x22b01d6613538,0x22d01d9613638,0x22601d6613637,0x22201d1603537,0x22401d4603637,0x21b01cf5f3636,0x21501cc5f3635,0x21201ca5e3635,0x20f01c85d3635,0x20901c45d3634,0x20001bf5c3633,0x1f701b95b3632,0x1f401b75a3632,0x1ee01b35a3631,0x1e401ad593630,0x1e101aa583630,0x1db01a658362f,0x1dc01a858372f,0x1d301a257372e,0x1c9019b56372d,0x1c0019455372c,0x1b9019055372b,0x1b6018d54372b,0x1b0018854372a,0x1ad018553372a,0x1a60181533729,0x19c0179523728,0x1920171513727,0x1880169503726,0x1820164503725,0x178015c4f3724,0x179015d4f3824,0x16f01554e3823,0x16e01544e3723,0x16801504e3822,0x164014c4d3822]
  | 52 => #[0x15e01474d3821,0x153013e4c3820,0x14c01384c381f,0x14801354b381f,0x142012f4b381e,0x13701254a381d,0x13001204a381c,0x125011649381b,0x11e011049381a,0x11a010c48381a,0x1130106483819,0x10700fb473818,0x10000f5473817,0xf900ef473816,0xf400ea463816,0xed00e4463815,0xe000d8453814,0xda00d2453913,0xd300cc453912,0xc500bf443911,0xbe00b9443910,0xb700b244390f,0xb000ab43390f,0xa800a443390e,0xa1009d43390d,0x91008e42390c,0x8a008742390b,0x82007f42390a,0x6f006d413909,0x670065413908,0x5f005e413907,0x570056413906,0x4f004e413905,0x3c003c403905,0x320031403904,0x270027403903,0x270027403a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3f3a04,0x1b001a3f3a05,0x2d002c3f3a06,0x3b003a3f3a07,0x4800463f3a08,0x5300513f3a09,0x5e005b3f3a0a,0x6800653f3a0b,0x72006f3f3a0c,0x7c00783f3a0d,0x8500813f3a0e,0x8e00893f3a0f,0x9700923f3a10,0xa1009b3f3b11,0xa900a33f3b12,0xb200ab3f3b13,0xc300bb403b14,0xcb00c2403b15,0xd300ca403b16]
  | 53 => #[0xdb00d1403b17,0xe300d8403b18,0xe900de413b18,0xf100e5413b19,0xf900ec413b1a,0x10000f3413b1b,0x10d00fe423b1c,0x1150105423b1d,0x11c010b423b1e,0x1290116433b1f,0x130011d433b20,0x13c0127443b21,0x143012d443b22,0x14f0137453b23,0x156013d453b24,0x1620148463c25,0x169014e463c26,0x1740157473c27,0x17c015d473c28,0x17f0160483c28,0x1860166483c29,0x191016f493c2a,0x1980174493c2b,0x19b01774a3c2b,0x1a3017d4a3c2c,0x1ad01854b3c2d,0x1b4018a4b3c2e,0x1b7018d4c3c2e,0x1c101954d3c2f,0x1c9019a4d3c30,0x1d301a14e3c31,0x1dd01a94f3c32,0x1e601b0503c33,0x21b01d6563d38,0x22201da563d39,0x22401dc573d39,0x22e01e1583d3a,0x23701e7593d3b,0x23a01e95a3d3b,0x23c01eb5b3d3b,0x24301ee5b3d3c,0x24501f05c3d3c,0x24c01f45c3d3d,0x24f01f55d3d3d,0x25101f75e3d3d,0x25a01fc5f3d3e,0x25c01fe603d3e,0x25f01ff613d3e,0x2670209673e3d,0x2600206673e3c,0x25a0203673e3b,0x2530200673e3a,0x24c01fc673e39,0x24601f9673e38,0x24301f7663e38,0x23d01f4663e37,0x23601f1663e36,0x23401ef653e36,0x22d01eb653e35,0x22701e7653e34,0x20f01d8633e31,0x100010403d01,0x3f3d00,0x3d3d02]
  | 54 => #[0x3d3d03,0x3b3d05,0x3b3d06,0x3a3d07,0x3a3d08,0x393d08,0x393d09,0x383d0a,0x383d0b,0x373d0c,0x20001363d0d,0x90007363d0e,0x11000c353d0f,0x170010353d10,0x1d0015343d11,0x230019343d12,0x2e0021333d14,0x390031323d16,0x520049323d17,0x69005f313d19,0x21101bd403a3f,0x21301bf413a3f,0x21601c1423a3f,0x21901c3433a3f,0x21b01c5443a3f,0x21401c1443a3e,0x21601c3453a3e,0x21901c5463a3e,0x21401c3473a3d,0x21701c5483a3d,0x20f01c1483a3c,0x20e01c04b393b,0x20901bf4c393a,0x20201ba4c3939,0x20501bd4d3939,0x1fe01b84d3938,0x20001bb4e3938,0x1f901b64e3937,0x1f201b24e3936,0x1f501b44f3936,0x1ee01b04f3935,0x1e701ac4f3934,0x1ea01ae503934,0x1e301aa503933,0x1dc01a5503932,0x1d501a1503931,0x1d701a1513831,0x1d0019d513830,0x1c9019851382f,0x1c2019451382e,0x1bb018f51382d,0x1b5018b51382c,0x1ae018651382b,0x1a7018151382a,0x1a1017c513829,0x19a0178513828,0x1930173513827,0x18d016e513826,0x1860169513825,0x1850168513725,0x17c0161503824,0x175015b503723,0x16e0156503722,0x1680151503721]
  | 55 => #[0x162014c503720,0x15801434f371f,0x151013e4f371e,0x14b01394f371d,0x14001304e371c,0x13a012a4e371b,0x13401254e371a,0x13001214d371a,0x129011c4d3719,0x12301174d3718,0x118010d4c3717,0x118010c4c3617,0x11201074c3616,0x10b01024c3615,0x10700fd4b3615,0x10000f74b3614,0xfa00f24b3613,0xef00e74a3612,0xe900e24a3611,0xdd00d7493610,0xd700d249360f,0xcb00c648360e,0xbe00ba47360d,0xb800b447360c,0xab00a846360b,0xa500a246360a,0xa400a246350a,0x960094453609,0x91008f453608,0x810080443507,0x7b007a443506,0x6b006a433505,0x650065433504,0x570057423504,0x520051423503,0x3a003a413502,0x380038413501,0x3e3500,0x3e3501,0x3d3502,0x3d3402,0x3c3503,0x3c3504,0x3b3404,0x3b3405,0x3a3406,0x3a3407,0x393407,0x393408,0x383408,0x383409,0x37340a,0x36340b,0x36340c,0x35340d,0x34340e,0x34340f,0x33340f,0x333310,0x323311,0x313312,0x303313,0x303314,0x2f3315]
  | 56 => #[0x2e3316,0x2e3317,0x2d3317,0x2c3318,0x100012c3319,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x6000329321c,0x9000629321d,0xd000828321e,0x10000b27321f,0x410031273220,0x230015263220,0x490039263221,0x310021253221,0x520040253222,0x690056253223,0x5a0047243223,0x70005b243224,0x61004d233224,0x770061233225,0x690054223225,0x7b0063223126,0x810069213127,0x930079213128,0x88006f203128,0x99007e203129,0xa000831f312a,0xaf00911f312b,0xa600881e312b,0xb500961e312c,0xac008d1d312c,0xbb009a1d312d,0xc1009f1c312e,0xbf009c1c302e,0xcf00ab1c312f,0xc800a41b312f,0xc500a11b302f,0xd300ad1b3030,0xcb00a61a3030,0xd900b11a3031,0xd200aa193031,0xdf00b6193032,0xec00c1193033,0xe500ba183033,0xf200c5183034,0xeb00bf173034,0xf500c6172f35,0xf800ca173035,0x10500d4173036,0x10200d0172f36,0x10800d5162f37,0x11400de162f38,0x11f00e7162f39,0x11a00e2152f39,0x12500eb152f3a,0x12300e8152e3a,0x13100f4152f3b,0x12e00f1152e3b,0x13900f9152e3c,0x1440101152e3d,0x14100fe152d3d]
  | 57 => #[0x153010e162e3e,0x151010a162d3e,0x1600115172d3f,0x1640119182d3f,0x1610116182c3f,0x166011a192c3f,0x16a011e1a2c3f,0x16f01211b2c3f,0x17301251c2c3f,0x17001211c2b3f,0x17501251d2b3f,0x16b011f1d2b3e,0x16f01221e2b3e,0x17401261f2b3e,0x16a01201f2b3d,0x16c0120202a3d,0x16f0124202b3d,0x1730127212b3d,0x1700124212a3d,0x167011d212a3c,0x16b0121222a3c,0x1700125232a3c,0x167011f232a3b,0x16b0123242a3b,0x16f0126252a3b,0x1660120252a3a,0x16b0124262a3a,0x168012126293a,0x15f011a262939,0x164011e272939,0x15f011c282938,0x1640120292938,0x15b011a292937,0x15f011e2a2937,0x15b011c2b2936,0x15901192b2836,0x157011a2c2935,0x15401172c2835,0x14c01112c2834,0x15001152d2834,0x14c01132e2833,0x15101172f2833,0x14901112f2832,0x140010b2f2831,0x145010f302831,0x141010e312830,0x137010531272f,0x13b010932272f,0x138010733272e,0x130010133272d,0x135010634272d,0x12c010034272c,0x12900ff35272b,0x12600fd36272a,0x12400fb36262a,0x11c00f5362629,0x12100f9372629,0x11900f3372628,0x11700f2382627,0x10f00ec382626,0x10600e6382625,0x10c00eb392625,0x10400e5392624,0x10a00ea3a2624]
  | 58 => #[0x10000e23a2523,0x10200e43a2623,0xfa00de3a2622,0xf600db3b2521,0xee00d53b2520,0xf400db3c2520,0xed00d43c251f,0xe500ce3c251e,0xe300ce3d251d,0xdc00c73d251c,0xda00c63d241c,0xd400c13d251b,0xd200c03e241a,0xca00b93e2419,0xc200b33e2418,0xba00ac3e2417,0xc200b33f2417,0xba00ad3f2416,0xb200a63f2415,0xaa009f3f2414,0xa200983f2413,0x9a00913f2412,0xa30099402312,0x9b0093402311,0x94008c402310,0x8c008540230f,0x84007e40230e,0x7c007740230d,0x74006f40230c,0x6c006840230b,0x63006040230a,0x63006040220a,0x5b0058402209,0x520050402208,0x490048402207,0x40003f402206,0x370036402205,0x2e002d402204,0x240024402203,0x1a0019402202,0x190019402102,0xe000e402101,0x402100,0x3f2100,0x3f2101,0x3f2102,0x3f2103,0x3e2103,0x3e2104,0x3e2004,0x3e2005,0x3e2006,0x3d2007,0x3d2008,0x3d2009,0x3c200a,0x3c200b,0x3b200c,0x700033b1f0d,0x2c00273b1f0e,0x3a1f0e,0x21001a3a1f0f,0x10000a391f10,0x32002a391f11]
  | 59 => #[0x45003c391f12,0x2b0022381f12,0x410037381f13,0x520047381f14,0x3d0033371f14,0x4d0042371e15,0x4b003f361e16,0x5c004e361e17,0x5b004c351e18,0x6a0059351e19,0x5a004b341e19,0x6a0058341e1a,0x6a0058331e1b,0x780064331e1c,0x680054321d1c,0x760061321d1d,0x83006c321d1e,0x770061311d1e,0x85006c311d1f,0x790061301d1f,0x86006d301d20,0x88006d2f1d21,0x8a006e2e1d22,0x9700792e1d23,0x89006b2d1c23,0x9600762d1c24,0x9900772c1c25,0x8e006e2b1c25,0x9b00782b1c26,0x9e007a2a1c27,0xaa00842a1c28,0xa1007b291c28,0xad0085291c29,0xa4007d281c29,0xad0082281b2a,0xa4007a271b2a,0xb00084271b2b,0xa7007c261b2b,0xb30085261b2c,0xab007e251b2c,0xb70087251b2d,0xae0080241b2d,0xbb0089241b2e,0xbe008b231b2f,0xb2007e221a2f,0xbe0088221a30,0xc2008a211a31,0xc6008c201a32,0xca008e1f1a33,0xc500881f1933,0xc200871e1a33,0xce00901e1a34,0xc100831d1934,0xcd008c1d1935,0xc600851c1935,0xd2008e1c1936,0xca00881b1936,0xd600901b1937,0xcf008a1a1937,0xc900841a1837,0xcd0086191838,0xd20088181839,0xd7008a17183a,0xcf008416183a]
  | 60 => #[0xdb008c16183b,0xd5008616173b,0xce008015173b,0xda008815173c,0xd3008214173c,0xcb007c13173c,0xd8008413173d,0xd0007e12173d,0xc9007712163d,0xd6007f12163e,0xce007911163e,0xcc007410153f,0xc4006c10143f,0xbb006310133f,0xad005a10133e,0x9e005110133d,0x94004710123d,0x9e004f11123d,0x8f004411123c,0x8e004312113c,0x99004c12123c,0x89004212123b,0x7d003812113b,0x89004013113b,0x78003513113a,0x720032141139,0x640027141039,0x4c0019141038,0x5e0024151038,0x440015151037,0x3c0011161036,0x161035,0x33000d171035,0x170f35,0x170f34,0x180f34,0x180f33,0x190f32,0x190e31,0x1a0f31,0x1b0f31,0x1b0e30,0x1c0e2f,0x1d0e2e,0x1d0e2d,0x1e0e2d,0x1e0e2c,0x1f0d2c,0x200d2b,0x200d2a,0x210d29,0x220d29,0x220d28,0x230d27,0x240d26,0x240c26,0x250c25,0x260c24,0x270c23,0x270c22,0x280c22,0x280b21,0x290b21,0x290b20]
  | 61 => #[0x2a0b1f,0x2b0b1e,0x2c0b1d,0x2c0b1c,0x2d0b1c,0x2d0b1b,0x2e0b1a,0x2e0a1a,0x2f0a19,0x300a18,0x300a17,0x310a17,0x310a16,0x320a15,0x320915,0x320a14,0x330a14,0x330913,0x340912,0x350911,0x350910,0x360910,0x36090f,0x37090e,0x37090d,0x37080d,0x38080c,0x39080b,0x39080a,0x3a080a,0x3a0809,0x3a0808,0x3b0808,0x3b0807,0x3c0806,0x3c0805,0x3c0705,0x3d0704,0x3d0703,0x3e0702,0x3e0701,0x3f0701,0x3f0700,0x3f0600,0x400600,0xa000a400601,0x380038410602,0x390038410603,0x3d003a410604,0x53004f420605,0x57004f420606,0x59004f420507,0x5d004f420508,0x6a0061430508,0x6e0061430509,0x71006143050a,0x75006143050b,0x83007044050c,0x81007044040c,0x85007044040d,0x88007044040e,0x8c007044040f,0x8f0070440410,0x9b007d450411]
  | 62 => #[0x9f007d450412,0xa2007d450413,0xa6007d450414,0xa1007d450314,0xa4007d450315,0xa7007d450316,0xab007d450317,0xae007d450318,0xb1007d450319,0xa8007d450219,0xb4007d45031a,0xb8007d45031b,0xad007d45021b,0xb0007d45021c,0xb2007d45021d,0xb5007d45021e,0xb8007d45021f,0xba007d450220,0xa2007d450121,0xa3007d450122,0xa4007d450123,0xa00070440123,0xa10070440124,0xa20070440125,0x700070440025,0xa30070440126,0x610061430027,0x610061430028,0x610061430029,0x4f004f420029,0x4f004f42002a,0x4f004f42002b,0x38003841002c,0x38003841002d,0x40002e,0x40002f,0x3f0030,0x3f0031,0x3e0031,0x3e0032,0x3d0033,0x3d0034,0x8f00142e023e,0x8700132d023e,0x7f00112c023e,0x8500122c023f,0xa3001f2b033f,0x7c00112b023f,0x9c001d2a033f,0x94001b29033f,0x8c001928033f,0xaa002728043f,0xa2002427043f,0x9a002226043f,0x92001f25043f,0x89001c24043f,0x80001a24043e,0x9b002724053e,0x92002423053e,0x89002122053e,0x7f001d22053d,0x97002b22063d,0x8d002721063d,0x83002321063c]
  | 63 => #[0x78001e20063c,0x6b001920063b,0x83002720073b,0x7700211f073b,0x6a001c1f073a,0x5b00161f0739,0x7200231f0839,0x64001c1f0838,0x5200151f0837,0x3d000c1f0836,0x1a00021f0835,0x4400101f0935,0x2600051f0934,0x1f0933,0x1f0932,0x1f0a31,0x200930,0x200a30,0x200a2f,0x200a2e,0x210a2d,0x210b2c,0x210b2b,0x220b2b,0x220b2a,0x220b29,0x230b29,0x230b28,0x230b27,0x240b26,0x240c25,0x250c24,0x250c23,0x260c23,0x260c22,0x260d22,0x270d21,0x270d20,0x280d1f,0x290d1e,0x290d1d,0x2a0d1c,0x2b0d1b,0x2b0e1a,0x2c0e19,0x2c0e18,0x2d0e17,0x2e0e17,0x2e0e16,0x2e0e15,0x2f0f15,0x300f14,0x300e13,0x300f13,0x310f12,0x320f11,0x320f10,0x330f0f,0x340f0f,0x340f0e,0x34100d,0x35100d,0x36100c,0x36100b]
  | 64 => #[0x37100a,0x381009,0x381008,0x391007,0x3a1007,0x3a1006,0x3a1105,0x3b1105,0x3c1104,0x3c1103,0x3d1102,0x3e1101,0x3e1100,0x3f1100,0x3f1200,0x401200,0xd000c401101,0x380038411201,0x380038411202,0x4f004f421203,0x610061431204,0x650064431205,0x710070441205,0x750073441206,0x80007e451306,0x840081451307,0x91008d461308,0x960090461309,0xa2009c47130a,0xae00a648130b,0xb200a948130c,0xbe00b349130d,0xc200b649130e,0xc900bc4a130e,0xce00c04a140f,0xd400c64b140f,0xd800c94b1410,0xe200d14c1411,0xec00d84d1412,0xf100db4d1413,0xfb00e14e1414,0xff00e34e1415,0x10400e84f1415,0x10800e94f1416,0x10900ed4f1516,0x11300f2501517,0x11700f4501518,0x12100f9511519,0x12500fb51151a,0x12a00fe52151a,0x12e00ff52151b,0x138010853161c,0x13d010953161d,0x144010654151e,0x146010c54161e,0x14a010d54161f,0x14e010f55161f,0x1530110551620,0x15b0111561621,0x1600112561622,0x167011a561723,0x16a011b571723,0x16f011c571724,0x174011c571725]
  | 65 => #[0x17c011d581726,0x181011d581727,0x189011e591728,0x18e011e591729,0x1900127591829,0x195012759182a,0x19801275a182a,0x19d01275a182b,0x1a201285a182c,0x1aa01285b182d,0x1af01285b182e,0x1b401285b182f,0x1b601315b192f,0x1bb01315b1930,0x1c001315b1931,0x1c801315c1932,0x1d0013b5c1a33,0x1d201325c1934,0x1d5013b5c1a34,0x1da013b5c1a35,0x1df013b5c1a36,0x1e4013b5c1a37,0x1e401445b1b37,0x1ea01445b1b38,0x1ef01445b1b39,0x1f401445b1b3a,0x1f201445a1b3a,0x1f4014d5a1c3a,0x1fa014d5a1c3b,0x1fd014d591c3c,0x202014d591c3d,0x1ff014d581c3d,0x2020155581d3d,0x2050155571d3e,0x2030154561d3e,0x2000154551d3e,0x209015c551e3f,0x207015c541e3f,0x204015b531e3f,0x202015b521e3f,0x2020161511f3f,0x1ff0161501f3f,0x1fd01604f1f3f,0x1fa015f4e1f3f,0x1f2015d4d1f3e,0x1f401644d203e,0x1f201634c203e,0x1ef01624b203e,0x1ec01614a203e,0x1e6015f4a203d,0x1e3015e49203d,0x1e6016449213d,0x1e3016348213d,0x1dd016148213c,0x1da015f47213c,0x1d7015e46213c,0x1d1015c46213b,0x1ce015a45213b,0x1c8015845213a,0x1c7015c44223a,0x1c4015a43223a,0x1be0157432239,0x1ba0155422239,0x1b40152422238]
  | 66 => #[0x1b10150412238,0x1aa014d412237,0x1a7014b402237,0x1a2014c402336,0x19f014a3f2336,0x19801463f2335,0x19401433e2335,0x18d01403e2334,0x18201393d2333,0x17b01353d2332,0x17d01393d2432,0x17901353c2432,0x17201313c2431,0x16a012d3c2430,0x16601293b2430,0x15f01253b242f,0x15801203b242e,0x153011c3a242e,0x14c01173a242d,0x141011139252c,0x138010939242b,0x13a010b39252b,0x132010639252a,0x12a0100392529,0x12500fc382529,0x11d00f6382528,0x11500f0382527,0x10d00ea382526,0xf600d7372524,0xf800da372624,0xef00d3372623,0xe700cc372622,0xde00c5372621,0xd500bd372620,0xcc00b537261f,0xc300ae37261e,0xbb00a737271d,0xb1009f37271c,0xa7009637271b,0x9c008d37271a,0x910083372719,0x860079372718,0x7a006e372717,0x6d0062372716,0x6f0063372816,0x6f0064382815,0x610058382814,0x52004a382813,0x400038382812,0x43003c392811,0x2e0028392810,0x39280f,0x39280e,0x3a290d,0x3a290c,0x3a280b,0x3a290b,0x3a290a,0x3b290a,0x3b2909,0x3b2908,0x3c2907,0x3c2906,0x3d2905]
  | 67 => #[0x3d2904,0x3d2903,0x3d2a03,0x3e2a02,0x3e2a01,0x940091452909,0xa2009e46290a,0xb400b047290c,0xd200cc49290f,0xe400dc4a2a11,0xef00e64b2a12,0xfa00f04c2a13,0x10a00fe4d2a15,0x11a010c4e2a17,0x12401144f2a18,0x12f011e502b19,0x13e012a512a1b,0x13f012b512b1b,0x1480133522b1c,0x152013b532b1d,0x15c0143542b1e,0x1610147542b1f,0x16b014e552b20,0x1740155562b21,0x17e015e572c22,0x196016f592c25,0x19f01765a2c26,0x1a8017c5b2c27,0x1ba01885d2c29,0x1c901935e2d2b,0x1d201985f2d2c,0x1db019d602d2d,0x1e301a2612d2e,0x1fc01b1632e31,0x20301b2642d32,0x20401b5642e32,0x20d01b9652e33,0x21501bd662e34,0x26401e16c313e,0x26701e26b313f,0x26701e56a323f,0x25d01e268323e,0x25c01e567333e,0x25401e266333d,0x24b01df65333c,0x24201db64333b,0x23701d662333a,0x23101d4623339,0x23001d5613439,0x22701d1603438,0x22501cf5f3438,0x21f01cc5f3437,0x21c01ca5e3437,0x21601c75e3436,0x20a01c05c3435,0x20401bd5c3434,0x20101bb5b3434,0x1fc01ba5b3533,0x1f901b85a3533,0x1f101b25a3432,0x1f001b2593532,0x1ea01ae593531,0x1e701ac583531,0x1dd01a6573530]
  | 68 => #[0x1d701a257352f,0x1d4019f56352f,0x1ce019b56352e,0x1cb019955352e,0x1c4019555352d,0x1c1019254352d,0x1bb018e54352c,0x1b1018653352b,0x1a8018152362a,0x19e0178513529,0x19f0179513629,0x1980175513628,0x1950171503628,0x18e016d503627,0x18b016a4f3627,0x18401654f3626,0x17a015c4e3625,0x17301574e3624,0x17001544d3624,0x169014f4d3623,0x15f01464c3622,0x15801414c3621,0x14e01384b3620,0x143012e4a361f,0x13c01294a361e,0x139012649371e,0x132012049371d,0x12b011b49371c,0x120011148371b,0x114010647371a,0x10d0100473719,0x10100f5463718,0xfa00ef463717,0xee00e4453716,0xe700de453715,0xd300cb443713,0xcc00c5443712,0xbe00b7433711,0xb700b1433810,0xaf00aa43380f,0xa0009c42380e,0x98009542380d,0x7f007c41380b,0x77007541380a,0x460045403806,0x98009340390f,0xa0009b403910,0xa900a3403a11,0xb200ab403a12,0xb900b2403913,0xba00b3403a13,0xd100c8413a15,0xd900cf413a16,0xe000d6413a17,0xee00e3423a18,0xf600e9423a19,0xfd00f0423a1a,0x10a00fc433a1b,0x1110102433a1c,0x1190109433a1d,0x1250113443a1e,0x12c011a443a1f,0x1340120443a20,0x1380124453a20]
  | 69 => #[0x13f012a453a21,0x1460130453a22,0x14b0134463a22,0x152013a463a23,0x1590140463a24,0x15d0144473a24,0x165014b473b25,0x1700154483b26,0x16f0152483a26,0x17b015d493b27,0x1820162493b28,0x1890168493b29,0x18c016b4a3b29,0x19301704a3b2a,0x19701744b3b2a,0x19e01794b3b2b,0x1a801814c3b2c,0x1af01864c3b2d,0x1b201894d3b2d,0x1b9018e4d3b2e,0x1bc01914e3b2e,0x1c301964e3b2f,0x1cd019d4f3b30,0x1d701a5503b31,0x1e101ac513b32,0x1e801b0513b33,0x1eb01b3523b33,0x1f501ba533b34,0x1f601bc533c34,0x1fd01c0533c35,0x1fe01c0543b35,0x1ff01c2543c35,0x20901c9553c36,0x20c01cb563c36,0x21301cf563c37,0x21501d1573c37,0x21c01d5573c38,0x21f01d7583c38,0x22601db583c39,0x22801dd593c39,0x23101e35a3c3a,0x23d01ea5c3c3b,0x24601ef5d3c3c,0x24901f15e3c3c,0x25201f65f3c3d,0x25401f8603c3d,0x25f01fe623c3e,0x26b0204643c3f,0x273020b673d3f,0x275020d683d3f,0x26e020a683d3e,0x2680207683d3d,0x2610205683d3c,0x25a0202683d3b,0x25401ff683d3a,0x24d01fc683d39,0x23e01f3673d37,0x22f01eb663d35,0x22001e4653e33,0x20801d4633e30,0x1a9018c5a3e25,0x148013b523e1a,0x13e0132513e19,0x1340128503e18]
  | 70 => #[0x11901104e3e15,0x393e0a,0x383e0c,0x80005373e0d,0x160010363e0f,0x230019353e11,0x29001d353e12,0x28001d343d13,0x35002f343e14,0x36002f333d15,0x510049333e16,0x66005c323d18,0x78006d323e19,0x7a006f313d1a,0x89007d313d1b,0x97008a313d1c,0x9b008d303d1d,0xa80099303d1e,0xb400a5303d1f,0xc000b0303d20,0xc400b32f3d21,0xd000bd2f3d22,0xdb00c72f3d23,0xe600d12f3d24,0xf100db2f3d25,0xf500de2e3d26,0xfb00e42f3d26,0x10500ed2f3d27,0x10a00f02e3d28,0x11400f92e3d29,0x11e01012e3d2a,0x12301062f3d2a,0x12d010e2f3d2b,0x13601162f3d2c,0x13101122e3d2c,0x140011e2f3d2d,0x14901262f3d2e,0x152012e2f3d2f,0x15c01352f3d30,0x1690141303d31,0x1720148303d32,0x17b014f303d33,0x17f0152313d33,0x1880159313d34,0x1910160313d35,0x19d016a323d36,0x1a60170323d37,0x1aa0174333d37,0x1b2017a333d38,0x1b6017d343d38,0x1be0183343d39,0x1ca018c353d3a,0x1fd01b13b3c3e,0x20001b33c3c3e,0x20301b63d3c3e,0x21901c7423c3f,0x21c01c9433c3f,0x21f01cb443c3f,0x21601ca4d3b3b,0x21201c84e3b3a,0x16d0155513821,0x1660150513820,0x15c014850381f,0xd100cd49370e]
  | 71 => #[0xc500c148370d,0xb200af47370b,0xfe00d1193234,0x10100d3183135,0x10d00dc183136,0x11300e1173137,0x11f00ea173138,0x12a00f3173139,0x13000f716313a,0x12e00f416303a,0x13900fc16303b,0x144010516303c,0x149010917303c,0x153011117303d,0x150010e172f3d,0x15b0115172f3e,0x1600119182f3e,0x16e0125192f3f,0x17e01301e2d3f,0x18101341e2e3f,0x17d0131202d3e,0x1810135212d3e,0x17c0132222d3d,0x1810136232d3d,0x1790130242c3c,0x17d0133252c3c,0x1790131262c3b,0x17d0135272c3b,0x174012f272c3a,0x1780132282c3a,0x1730130292c39,0x17501302a2b39,0x16d012b2a2b38,0x171012e2b2b38,0x16801282b2b37,0x16d012c2c2b37,0x16401262c2b36,0x168012a2d2b36,0x16401282e2b35,0x15e01232f2a34,0x16001262f2b34,0x15a0121302a33,0x15e0125312a33,0x156011f312a32,0x14e0119312a31,0x152011d322a31,0x14e011c332a30,0x1460116332a2f,0x14b011a342a2f,0x1430114342a2e,0x145011635292e,0x13d011035292d,0x142011436292d,0x13a010e36292c,0x137010d37292b,0x12f010737292a,0x134010b38292a,0x12c0105382929,0x1290104392928,0x1270102392828,0x12100fe392927,0x11e00fd3a2926,0x11d00fb3a2826,0x11500f53a2825]
  | 72 => #[0x11a00fa3b2825,0x11200f43b2824,0x10a00ee3b2823,0x11000f33c2823,0x10800ed3c2822,0x10000e63c2821,0xfe00e63d2820,0xf700e03d281f,0xf500de3d271f,0xf400de3e271e,0xec00d73e271d,0xe500d13e271c,0xe300d13f271b,0xdc00cb3f271a,0xd400c43f2719,0xcc00be3f2718,0xc500b73f2717,0xcb00bd402617,0xc400b7402616,0xbc00b0402615,0xb500aa402614,0xad00a3402613,0x9e0097412610,0x96008f41250f,0x97009041260f,0x8f008941260e,0x87008241250d,0x80007b41250c,0x78007441250b,0x71006d41250a,0x690066412509,0x62005f412508,0x5a0058412407,0x5a0058412507,0x3d2305,0x3d2306,0x3c2308,0x3c2309,0x3b220b,0x3a220d,0x39220f,0x10000a382211,0x33002b382212,0x2b0022372113,0x400035362115,0x3e0033352116,0x520045352117,0x510044342118,0x510043332119,0x60005033201a,0x61004f32201b,0x62005031201c,0x71005e31201d,0x73005e30201e,0x75005f2f201f,0x83006c2f2020,0x86006d2e2021,0x8300692e1f21,0x85006b2d1f22,0x88006c2c1f23,0x9500782c1f24,0x8e006f2a1f25,0x9b007b2a1f26,0x9f007d291f27]
  | 73 => #[0x9f007b281e28,0xa2007d271e29,0xa6007f261e2a,0xaa0081251e2b,0xae0083241e2c,0xb20086231e2d,0xba008b231d2e,0xb20083221d2e,0xb60086211d2f,0xc3008f211d30,0xc70092201d31,0xbf008b1f1d31,0xcb00941f1d32,0xc3008d1e1d32,0xd000971e1d33,0xc4008b1d1c33,0xc8008d1c1c34,0xcd00901b1c35,0xd200921a1c36,0xd60095191c37,0xca0089181b37,0xd60092181b38,0xcf008c171b38,0xdb0094171b39,0xd4008e161b39,0xd90091151b3a,0xe5009a151b3b,0xd9008e141a3b,0xd7008a121a3c,0xd0008412193c,0xe30093121a3d,0xd6008611193d,0x4b001d191233,0x4400191a1232,0x1a1131,0x1a00041c1130,0x1d112f,0x1f112d,0x1f112c,0x20102c,0x21102a,0x231028,0x241027,0x251026,0x250f26,0x260f25,0x270f24,0x280f23,0x290e21,0x2a0f20,0x2b0e1f,0x2c0e1e,0x2e0e1b,0x2f0d1a,0x300d19,0x320d16,0x340d14,0x340d13,0x350c12,0x370c0f,0x380b0d,0x390b0c,0x3e0a03,0x430040410905]
  | 74 => #[0x7e006a43080c,0x83006b43080d,0x9c0070440711,0xa00070440712,0xa40070440713,0xa90070440714,0xa60070440614,0xaa0070440615,0xae0070440616,0xb20070440617,0xb70070440618,0xbb0070440619,0xbf007044061a,0xc4007044061b,0xc3007044051c,0xc7007044051d,0xcb007044051e,0xcf007044051f,0xd30070440520,0xc90061430421,0xcd0061430422,0xd10061430423,0xd40061430424,0xd3004f420425,0xd6004f420426,0xda004f420427,0xc80038410327,0xcb0038410328,0xcf0038410329,0xcd002c40032a,0xd0002c40032b,0xbc001d40022b,0xce002c3f032c,0xd1002c3f032d,0xbc001d3f022d,0xb6001d3e022d,0xb9001d3e022e,0xbc001d3e022f,0xb6001d3d022f,0xb9001d3d0230,0xbc001d3d0231,0x8f000e3c0131,0x91000e3c0132,0x8b000e3b0132,0x8d000e3b0133,0x8a000e3a0134,0x390034,0x87000d390135,0x390035,0x380036,0x370037,0x360037,0x360038,0x350038,0x350039,0x340039,0x33003a,0x32003b,0x31003b,0x30003c,0x2f003c,0x2e003d,0x23013f,0x22013f]
  | 75 => #[0x22013e,0x21023e,0x20023e,0x20023d,0x1f023d,0x1f033d,0x1f033c,0x1e033c,0x1e033b,0x1e043b,0x1e043a,0x1d043a,0x1d0439,0x1d0438,0x1d0538,0x1d0537,0x1d0536,0x1d0535,0x1d0635,0x1d0634,0x1d0633,0x1e0633,0x1e0632,0x1e0631,0x1e0630,0x1e0730,0x1f0730,0x1f072f,0x1f072e,0x20072d,0x20082c,0x21082a,0x210829,0x220828,0x230826,0x230926,0x240924,0x260a21,0x270a1f,0x280a1e,0x290a1c,0x2a0a1b,0x750072441006,0xe400cc4c1112,0xf200d34d1114,0x11800e6501219,0x13000f252131c,0x13d00f453131e,0x14a00fa541320,0x1530100551321,0x1570100551322,0x1660106561424,0x173010c571426,0x177010c571427,0x1800112581428,0x1840112581429,0x1860112581529,0x18b011258152a,0x193011859152b,0x198011859152c,0x19d011859152d,0x1a7011d5a162e,0x1a9011d5a152f,0x1ac011d5a162f]
  | 76 => #[0x1b1011d5a1630,0x1b6011d5a1631,0x1bb011d5a1632,0x1bd011e5a1732,0x1c2011e5a1733,0x1c7011e5a1734,0x1cc011e5a1735,0x1d1011e5a1736,0x1d6011e5a1737,0x1d901285a1837,0x1de01285a1838,0x1dc0128591838,0x1e10128591839,0x1e6012859183a,0x1e3012858183a,0x1e6013158193a,0x1ec013158193b,0x1e9013157193b,0x1ee013157193c,0x1f4013a561a3d,0x1f1013156193d,0x1f2013a551a3d,0x1f7013a551a3e,0x1f4013a541a3e,0x1f50143531b3e,0x1f80142521b3f,0x1f60142511b3f,0x1f30142501b3f,0x1f101494e1c3f,0x1ee01484d1c3f,0x1ec01474c1c3f,0x1ef014f4c1d3f,0x1ec014e4b1d3f,0x1e1014b491d3e,0x1de014a481d3e,0x1d8014f471e3d,0x1d5014d461e3d,0x1cc014a451e3c,0x1c90149441e3c,0x1c00146431e3b,0x1c3014c431f3b,0x1c0014a421f3b,0x1b90148421f3a,0x1b60146411f3a,0x1b00144411f39,0x1ad0142401f39,0x1a6013f401f38,0x1a2013d3f1f38,0x1a501423f2038,0x19b013d3e2037,0x194013a3e2036,0x19001373d2036,0x18901343d2035,0x18501313c2035,0x17e012d3c2034,0x17c012f3b2134,0x175012b3b2133,0x16e01273b2132,0x16a01233a2132,0x163011f3a2131,0x15c011b3a2130,0x1570117392130,0x150011339212f,0x146010e38222e]
  | 77 => #[0x13e010938222d,0x137010438222c,0x13200ff37222c,0x12a00fa37222b,0x12200f437222a,0x11a00ef372229,0x11700ed362329,0x10e00e7362328,0x10600e0362327,0xfe00da362326,0xf500d4362325,0xed00cd362324,0xe400c6362323,0xdb00bf362322,0xd600ba352422,0xd400ba362421,0xcb00b2362420,0xc300ab352420,0xc100aa36241f,0xb800a236241e,0xa5009135241d,0xae009a36241d,0xa3009136241c,0x99008736241b,0x8f007f36251a,0x840075362519,0x820073362419,0x77006a362518,0x6a005d362517,0x5b0051372515,0x4b0041372514,0x37002e372513,0x1a0013372612,0x1f0018382511,0x382610,0x38260f,0x39260d,0x39260c,0x3b2707,0x3c2705,0x940092452b09,0xa2009f462b0a,0xb500b1472b0c,0xc700c1482b0e,0xd300cd492c0f,0xe500dd4a2c11,0xf000e74b2c12,0xfb00f14c2c13,0x10b00ff4d2c15,0x11b010d4e2c17,0x12601164f2c18,0x1300120502d19,0x140012d512d1b,0x14a0135522d1c,0x154013d532d1d,0x15d0145542d1e,0x1630149542d1f,0x16c0151552d20,0x177015a562e21,0x1800161572e22,0x1980173592e25,0x1a101795a2e26,0x1aa01805b2e27,0x1b9018a5c2e29]
  | 78 => #[0x1bd018e5d2f29,0x1cc01975e2f2b,0x1d4019d5f2f2c,0x1dd01a3602f2d,0x1e601a8612f2e,0x1fe01b7633031,0x20501b9642f32,0x20701bc643032,0x20f01c0653033,0x21801c4663034,0x26701ea6c333e,0x26901ea6a333f,0x26b01ee6a343f,0x26001ea68343e,0x25e01e967343e,0x25801e767343d,0x25501e666343d,0x25701ea66353d,0x24f01e466343c,0x24e01e665353c,0x24601e264353b,0x23b01dd62353a,0x23201d9613539,0x22901d4603538,0x22801d55f3638,0x22101d25f3637,0x22001cf5f3537,0x21f01d05e3637,0x21801cd5e3636,0x20d01c65c3635,0x20601c25c3634,0x20401c05b3634,0x1fd01bd5b3633,0x1fb01ba5a3633,0x1f101b4593632,0x1eb01b1593631,0x1e801ae583631,0x1df01a8573630,0x1d801a457362f,0x1d601a356372f,0x1d0019f56372e,0x1cd019d55372e,0x1c6019855372d,0x1c3019654372d,0x1bd019154372c,0x1b3018a53372b,0x1a9018252372a,0x1a0017b513729,0x1990176513728,0x1960173503728,0x18f016e503727,0x18c016b4f3727,0x18501664f3726,0x17b015e4e3725,0x17401594e3724,0x17201574d3824,0x16b01514d3823,0x16a01504d3723,0x16001484c3822,0x15a01434c3821,0x14f013a4b3820,0x14401314a381f,0x13e012b4a381e,0x139012749381e]
  | 79 => #[0x133012149381d,0x12c011c49381c,0x120011148381b,0x115010747381a,0x10e0101473819,0x10200f6463818,0xfb00f0463817,0xef00e5453816,0xe800de453815,0xd400cc443913,0xcd00c6443912,0xbf00b8433911,0xb700b2433910,0xa0009c42390e,0x99009542390d,0x80007d41390b,0x77007541390a,0x460045403906,0x980093403a0f,0xa1009b403a10,0xaa00a4403b11,0xb200ac403b12,0xba00b3403b13,0xd100c9413b15,0xd900d0413b16,0xe100d7413b17,0xef00e3423b18,0xf600ea423b19,0xfe00f1423b1a,0x10b00fd433b1b,0x1120103433b1c,0x11a010a433b1d,0x1260114443b1e,0x12d011b443b1f,0x1340121443b20,0x1390125453b20,0x140012b453b21,0x1470131453b22,0x14b0135463b22,0x153013b463b23,0x15a0141463b24,0x15e0145473b24,0x166014c473c25,0x1710155483c26,0x17b015e493c27,0x1830164493c28,0x18a0169493c29,0x18d016c4a3c29,0x19401724a3c2a,0x19801754b3c2a,0x19f017a4b3c2b,0x1a901834c3c2c,0x1b001884c3c2d,0x1b3018b4d3c2d,0x1ba01904d3c2e,0x1bd01934e3c2e,0x1c401984e3c2f,0x1ce019f4f3c30,0x1d801a7503c31,0x1e201ae513c32,0x1e901b2513c33,0x1ec01b5523c33,0x22001da583d38,0x22701de583d39]
  | 80 => #[0x22901e0593d39,0x23301e55a3d3a,0x23f01ed5c3d3b,0x24801f25d3d3c,0x24a01f45e3d3c,0x25301f95f3d3d,0x25601fb603d3d,0x2610201623d3e,0x269020a683e3d,0x2620207683e3c,0x25c0204683e3b,0x2550201683e3a,0x24f01fe683e39,0x23f01f6673e37,0x23001ed663e35,0x393d0a,0x383d0c,0x20001373d0d,0x11000c363d0f,0x1d0015353d11,0x230019353d12,0x33002c343d14,0x4f0047333d16,0x76006c323d19,0x21e01c7453a3f,0x22001c9463a3f,0x21b01c7473a3e,0x21e01c9483a3e,0x22101cb493a3e,0x21901c7493a3d,0x21c01c94a3a3d,0x21e01cb4b3a3d,0x21301c54d393b,0x20f01c34e393a,0x20a01c14f3939,0x20301bd4f3938,0x20601bf503938,0x1ff01bb503937,0x1f801b7503936,0x1fa01b9513936,0x1f301b5513935,0x1ef01b3523934,0x1e801af523933,0x1e101aa523932,0x1db01a6523931,0x1d901a4523831,0x1d3019f523830,0x1cc019b52382f,0x1cf019e53382f,0x1c8019953382e,0x1c5019752382e,0x1c1019553382d,0x1bb019053382c,0x1b8018d52382c,0x1b4018c53382b,0x1ae018753382a,0x1aa018452382a,0x1a4017f523829,0x19d017b523828,0x1970176523827,0x1900171523826,0x18a016c523825,0x189016b523725,0x1830167523824]
  | 81 => #[0x179015e513723,0x1720159513722,0x16c0154513721,0x165014f513720,0x15b014750371f,0x155014250371e,0x14501344f371c,0x13e012e4f371b,0x13801294f371a,0x12e01204e3719,0x128011b4e3718,0x11d01114d3717,0x11c01114d3617,0x116010b4d3616,0x10500fc4c3614,0xf400ed4b3612,0xe300dd4a3610,0xd100cc49360e,0xc500c148360d,0xbf00bb48360c,0xb200af47360b,0x9f009d463609,0xf900cb193034,0xfc00cc182f35,0xfe00cf183035,0x10b00d9183036,0x10e00da172f37,0x11900e3172f38,0x12500ec172f39,0x12b00f0162f3a,0x12800ed162e3a,0x13600f9162f3b,0x13300f5162e3b,0x13e00fe162e3c,0x1430102172e3c,0x14e010a172e3d,0x14b0107172d3d,0x1580112172e3e,0x155010e172d3e,0x15a0112182d3e,0x169011d192d3f,0x17701291d2c3f,0x17901291e2b3f,0x178012a202b3e,0x17c012e212b3e,0x1750127222a3d,0x177012b222b3d,0x17b012f232b3d,0x179012b232a3d,0x1740129242a3c,0x178012c252a3c,0x174012a262a3b,0x178012e272a3b,0x16f0128272a3a,0x173012c282a3a,0x171012828293a,0x16c0126292939,0x171012a2a2939,0x16801242a2938,0x16c01282b2938,0x16401222b2937,0x16801262c2937,0x15f01202c2936,0x16101202d2836]
  | 82 => #[0x16401242d2936,0x16001222e2935,0x15d011f2e2835,0x159011d2f2834,0x156011b302833,0x15a011f312833,0x1520119312832,0x1490114312831,0x14e0118322831,0x14b0116332830,0x140010d33272f,0x145011234272f,0x13d010c34272e,0x142011035272e,0x13a010a35272d,0x13e010f36272d,0x136010936272c,0x133010837272b,0x12b010237272a,0x12f010438262a,0x12700fe382629,0x12400fd392628,0x11c00f7392627,0x11a00f63a2626,0x11200f03a2625,0x11700f63b2625,0x10f00f03b2624,0x10600e73b2523,0x10d00ef3c2623,0x10500e93c2622,0xfc00e13c2521,0xfb00e03d2520,0xf300da3d251f,0xf100da3e251e,0xea00d43e251d,0xe200ce3e251c,0xe100cc3e241c,0xe100ce3f251b,0xd900c63f241a,0xd100c03f2419,0xc900ba3f2418,0xc900bb402417,0xc200b5402416,0xba00ae402415,0xb300a8402414,0xab00a1402413,0xa4009a402412,0x9c0094412310,0x95008e41230f,0x8d008741230e,0x86008141230d,0x7f007a41230c,0x77007341230b,0x70006c41230a,0x6f006c41220a,0x680065412209,0x61005e412208,0x590057412207,0x3d2005,0x3d2006,0x3c2008,0x3c2009,0x3b200b,0x3a1f0d]
  | 83 => #[0x391f0f,0x381f11,0x24001b371f13,0x37002c361e15,0x340028351e16,0x4a003c351e17,0x49003a341e18,0x480039331e19,0x5a004a331e1a,0x5b0049321e1b,0x6b0057321e1c,0x580045311d1c,0x690054311d1d,0x6a0054301d1e,0x6c00552f1d1f,0x7a00622f1d20,0x7d00622e1d21,0x7f00632d1d22,0x8100652c1d23,0x7e00612c1c23,0x8c006d2c1c24,0x8300632a1c25,0x91006f2a1c26,0x940071291c27,0x970072281c28,0x9b0074271c29,0x9a0071261b2a,0x9e0073251b2b,0xa20075241b2c,0xa50077231b2d,0xb20081231b2e,0xa9007a221b2e,0xb60084221b2f,0xad007c211b2f,0xa90077211a2f,0xb60080211a30,0xba0082201a31,0xb1007b1f1a31,0xbe00851f1a32,0xb5007d1e1a32,0xb5007a1d1933,0xba00801d1a33,0xc600891d1a34,0xb9007c1c1934,0xbe007f1b1935,0xc200811a1936,0xc70083191937,0xb90076181837,0xc6007f181838,0xbe0079171838,0xca0082171839,0xc3007b161839,0xc8007e15183a,0xd4008615183b,0xc6007914173b,0xc8007811173d,0xc1007011163d,0x190f33,0x1a0f32,0x1a0e31,0x1c0e30,0x1d0e2f,0x1f0e2d,0x1f0e2c]
  | 84 => #[0x200d2c,0x210d2a,0x230d28,0x240d27,0x250d26,0x250c26,0x260c25,0x270c24,0x280c23,0x2a0b20,0x2b0b1f,0x2c0b1e,0x2e0b1b,0x2f0a1a,0x300a19,0x320a16,0x340a14,0x340913,0x350912,0x37090f,0x38080d,0x39080c,0x3e0703,0x41003d410605,0x79006143050c,0x77006143040c,0x7b006143040d,0x930070440411,0x970070440412,0x9a0070440413,0x9e0070440414,0x990070440314,0x9c0070440315,0xa00070440316,0xa30070440317,0xa70070440318,0xaa0070440319,0xa10070440219,0xae007044031a,0xb1007044031b,0xa6007044021b,0xa9007044021c,0xac007044021d,0xaf007044021e,0xb1007044021f,0xb40070440220,0x980061430121,0x990061430122,0x9b0061430123,0x9c0061430124,0x99004f420125,0x4f004f420025,0x9a004f420126,0x4f004f420027,0x380038410027,0x380038410028,0x380038410029,0x40002a,0x40002b,0x3f002c,0x3f002d,0x3e002d,0x3e002e,0x3e002f]
  | 85 => #[0x3d002f,0x3d0030,0x3d0031,0x3c0031,0x3c0032,0x3b0032,0x3b0033,0x3a0034,0x3700032c013e,0x76000f2b023e,0x6c000d2a023e,0x73000f2a023f,0x69000d29023f,0x5e000a28023f,0x83001627033f,0x79001426033f,0x6f001125033f,0x7f001923043f,0x74001622043f,0x6a001322043e,0x7f001d21053e,0x73001920053e,0x67001520053d,0x78001e1f063d,0x6b00191f063c,0x5e00141e063c,0x4d000e1e063b,0x6b001c1e073b,0x5c00161e073a,0x4a000f1d073a,0x3200071d0739,0x5500151d0839,0x40000d1d0838,0x2000031d0837,0x1d0836,0x1d0835,0x1d0935,0x1d0934,0x1d0933,0x1e0933,0x1e0932,0x1e0a31,0x1e0930,0x1e0a30,0x1f0a30,0x1f0a2f,0x1f0a2e,0x200a2d,0x200b2c,0x210b2a,0x210b29,0x220b28,0x230b26,0x230c26,0x240c24,0x260d21,0x270d1f,0x280d1e,0x290d1c,0x2a0d1b,0x760073441306,0xe700d34c1412,0xf500dd4d1414,0x11c00f6501519]
  | 86 => #[0x134010552161c,0x140010453151e,0x142010a53161e,0x14f010e541620,0x1580110551621,0x15c0111551622,0x16b011a561724,0x179011c571726,0x17e011c571727,0x186011d581728,0x18b011d581729,0x18d0126581829,0x192012658182a,0x19a012759182b,0x19f012759182c,0x1a4012759182d,0x1ac01285a182e,0x1b101285a182f,0x1b301315a192f,0x1b801315a1930,0x1bd01315a1931,0x1c201315a1932,0x1ca013a5a1a33,0x1cd01315a1934,0x1cf013a5a1a34,0x1d4013b5a1a35,0x1da013b5a1a36,0x1df013b5a1a37,0x1e201445a1b37,0x1e701445a1b38,0x1e40143591b38,0x1ea0144591b39,0x1ef0144591b3a,0x1ec0143581b3a,0x1ef014c581c3a,0x1f5014c581c3b,0x1f2014c571c3b,0x1f7014c571c3c,0x1fa014c561c3d,0x1fd0154561d3d,0x1fb0154551d3d,0x1fe0154541d3e,0x1fb0153531d3e,0x1ff015a511e3f,0x1fc0159501e3f,0x1fa01594f1e3f,0x1f8015e4d1f3f,0x1f5015d4c1f3f,0x1f2015c4b1f3f,0x1ec015b4b1f3e,0x1ea015f49203e,0x1e7015e48203e,0x1de015b47203d,0x1db015a46203d,0x1de016046213d,0x1d5015c45213c,0x1d2015b44213c,0x1c8015743213b,0x1c5015542213b,0x1bf015342213a,0x1be015641223a,0x1b70153412239,0x1b40151402239,0x1ae014e402238]
  | 87 => #[0x1aa014c3f2238,0x19f01463e2237,0x19b01473e2336,0x19701443d2336,0x19001403d2335,0x18c013d3c2335,0x185013a3c2334,0x18101363b2334,0x17a01323b2333,0x173012e3b2332,0x171012e3a2432,0x169012a3a2431,0x16201253a2430,0x15e0122392430,0x156011d39242f,0x14a011438242e,0x142010f38242d,0x13c010c38252c,0x138010837252c,0x12e010037242b,0x130010337252b,0x12800fd37252a,0x12000f7372529,0x11a00f2362529,0x11200ec362528,0x10a00e5362527,0x10100df362526,0x10300e1362626,0xfb00db362625,0xf000d2362524,0xf200d4362624,0xe900cd362623,0xe000c5362622,0xd900bf352622,0xd700be362621,0xce00b6362620,0xc600af352620,0xc400ae36261f,0xbb00a636261e,0xaa009735271d,0xb2009f36271d,0xa8009636271c,0x9d008d36271b,0x92008336271a,0x870079362719,0x7a006d362718,0x6d0061362717,0x600056372815,0x500047372814,0x3d0035372813,0x22001b372812,0x280021382811,0x382810,0x38280f,0x39290d,0x39290c,0x3b2907,0x3c2905]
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
  k < 5626 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5600 : ∀ i : Fin 26, validPacked (5600+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5626) : validPacked i := by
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
def localPhase0 : Phase := ⟨439,36,384,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x17001600150014001400130012001200110010000f000e000d000c000c000b,0x230022002100210020001f001e001d001c001c001b001b001a001900190018,0x2e002e002d002d002c002b002b002a00290028002700260026002500250024,0x3900380037003700360036003600350035003400330032003100300030002f,0x42004100410041004000400040003f003f003e003e003e003d003c003b003a,0x4c004b004a004a004a00490049004900480047004700470046004500440043,0x510051005000500050005000500050004f004e004e004e004e004d004d004d,0x55005500540053005400540053005300530052005200520052005100520052,0x57005700560056005600560056005600560055005500550055005500550055,0x5d005c005b005a005a00590059005900590058005800580058005700570057,0x650065006400630063006200620061006000600060005f005f005f005e005d,0x6f006e006e006d006d006c006c006b006a006a006900680068006700670066,0x7a007900780077007700760076007500750074007400730072007200710070,0x8500840083008300820082008100800080007f007f007e007e007d007c007b,0x92009100910090008f008e008e008d008c008b008a00890088008700870086,0xa000a0009f009e009d009c009b009a00990098009700960096009500940093,0xac00ac00ab00aa00a900a800a800a700a600a500a500a400a300a300a200a1,0xb700b600b500b500b400b300b300b200b100b000b000b000af00ae00ae00ad,0xc200c100c100c000c000bf00be00be00bd00bc00bc00bb00ba00b900b800b7,0xce00cd00cc00cc00cb00ca00c900c800c800c700c600c600c500c400c400c3,0xd700d600d600d500d500d400d400d300d200d200d100d100d000cf00cf00ce,0xe100e100e000e000df00de00dd00dd00dc00dc00db00da00d900d800d800d8,0xea00e900e800e800e800e700e700e600e600e500e500e500e400e300e300e2,0xf400f400f400f300f200f100f100f000ef00ee00ee00ed00ed00eb00ec00eb,0xfd00fc00fc00fb00fa00f900f900f900f800f700f700f600f600f500f500f5,0x10401040104010301030102010201010101010001000100010000fe00ff00fe,0x108010701070107010701070107010601060106010601060105010501050105,0x10c010c010c010c010a010a010b010a010a0109010901090108010801080108,0x1100110010f010f010f010f010e010e010e010e010d010d010d010d010d010c,0x118011701170116011601160115011401130113011301120112011101110110,0x123012201210120011f011e011e011d011d011c011c011b011a011a01190119,0x12f012e012e012d012c012b012b012a01290128012801270126012601250124,0x13c013b013a013901380137013601350134013401330132013101300130012f,0x1490148014701460145014401440143014201410140013f013f013e013e013d,0x1560156015501540153015201510150014f014e014e014d014c014b014b014a,0x1630162016101600160015f015f015f015e015d015c015b015a015901580157,0x16f016e016e016d016d016c016b016b016a0169016801670166016501650164,0x17b017a01790178017701760176017501750174017301730172017101710170,0x185018501840184018301820182018101810180017f017e017d017c017c017b,0x18f018e018e018d018d018c018c018b018b018a018a01890189018801870186,0x196019601950195019501940194019301930192019201910191019001900190,0x19c019c019b019b019b019a019a019a01990199019901980198019701970197,0x1a301a401a301a301a201a201a201a101a001a0019f019f019e019e019d019c,0x1ad01ac01ac01ac01ac01ab01ab01aa01aa01a901a801a701a701a601a601a5,0x1b301b201b201b201b101b101b101b001b001af01af01af01ae01ae01ae01ad,0x1b901b901b901b801b801b801b701b701b601b501b501b501b401b401b301b3,0x1c201c101c101c101c001bf01bf01be01be01bd01bc01bb01bb01ba01ba01ba,0x1cb01ca01c901c901c801c801c801c701c601c601c501c501c401c301c301c3,0x1d301d401d301d201d101d001d001cf01cf01ce01ce01ce01cd01cc01cc01cb,0x1dd01dd01dc01dc01db01db01da01da01d901d901d801d801d701d701d601d5,0x1e701e601e501e501e401e301e301e201e201e101e101e001df01df01df01de,0x1f301f301f201f101f001ef01ef01ee01ed01ed01ec01eb01ea01e901e901e8,0x1ff01fe01fe01fd01fc01fb01fa01f901f901f801f801f701f601f501f501f4,0x20c020b020b020a020902080207020602060205020402030202020102010200,0x21a02190219021802170216021502140213021202110210020f020e020e020d,0x227022602250224022302220222022102210220021f021e021d021c021c021b,0x2330232023202310230022f022f022e022d022c022c022b022a022902290228,0x24202410240023f023e023e023d023c023b023a023902380237023602350234,0x24d024c024b024b024a02490249024802480247024602450244024302430242,0x259025802580257025602550254025302530252025202510250024f024f024e,0x25f025f025e025e025d025d025d025c025b025b025b025a025a025902590259,0x26202630262026202620261026102610261026102600260026002600260025f,0x266026602660265026502650265026502640264026402640264026302630262,0x26c026c026c026b026a026a026a026902690269026902680268026802670266,0x2760275027402740274027302720272027102710270026f026f026e026d026d,0x28102800280027f027e027d027d027d027c027b027b027a0279027802770277,0x28b028b028a0289028802870287028602860285028402840283028302820281,0x29502940294029302930292029202910290028f028f028e028e028d028c028c,0x2a302a202a102a0029f029f029e029d029c029b029a029a0299029802970296,0x2af02ae02ad02ac02ab02aa02aa02a902a802a802a802a702a602a502a502a4,0x2bc02bb02bb02ba02b902b802b702b602b602b502b402b302b202b102b102b0,0x2c702c602c602c502c402c402c302c202c102c102c002c002bf02be02be02bd,0x2d202d102d102d002cf02ce02ce02cd02cc02cb02ca02ca02c902c902c902c8,0x2e102e002df02de02dd02dc02dc02db02da02d902d802d702d602d502d402d3,0x2ee02ed02ec02eb02ea02ea02e902e802e702e602e602e502e402e402e302e2,0x2fb02fa02f902f902f802f702f602f502f502f402f402f302f202f102f002ef,0x309030903080307030603050304030303020301030002ff02fe02fd02fc02fc,0x3140313031203110310030f030f030e030e030d030d030d030c030b030a030a,0x31d031c031c031b031b031b031a031a031a0319031903180317031703160315,0x3240324032403230323032203220321032103210320031f031f031e031e031d,0x32a032a03290329032903290329032903280328032703270327032703260325,0x32b032b032b032b032b032b032a032a032a032a032a032a032a032a032a032a,0x330032f032f032f032f032e032e032d032d032d032c032c032c032c032c032b,0x338033703370336033403350334033403330332033203320331033103300330,0x341034103410340033f033e033e033d033c033c033b033a033a033a03390338,0x34c034c034b034a034903480348034703470346034603450344034303420342,0x35703560356035503550354035403530353035203510350034f034e034e034d,0x36503640363036203610360035f035e035e035d035d035c035b035a03590358,0x373037203710370036f036f036e036d036c036b036a03690368036703660365,0x38203810380037f037e037d037c037b037a0379037803770377037603750374,0x38e038d038d038c038b038a038a038903870388038703860385038403830383,0x39b039a039903980397039603960395039403940393039203910390038f038f,0x3a703a603a603a503a503a403a303a203a103a0039f039e039d039d039c039c,0x3b303b203b103b003af03ae03ad03ad03ac03ab03ab03aa03aa03a903a803a8,0x3bd03bc03bc03bc03bb03ba03b903b903b803b703b603b503b503b403b403b3,0x3c603c603c503c503c503c403c303c203c203c103c103c103c003bf03be03be,0x3d103d003cf03cf03ce03cd03cd03cc03cb03ca03c903c903c903c803c803c7,0x3da03d903d903d903d803d803d703d603d603d503d403d403d303d303d203d1,0x3e403e303e303e303e203e103e103e003e003e003df03de03dd03dc03db03da,0x3e903e903e803e803e803e703e703e703e703e603e603e603e503e503e403e4,0x3f003ef03ef03ee03ee03ed03ed03ed03ed03ec03ec03eb03eb03ea03ea03e9,0x3f503f503f503f303f403f303f303f303f203f203f103f103f003f003f003f0,0x3fa03fa03fa03f903f903f903f903f803f803f703f703f703f603f603f603f6,0x403040304020401040003ff03ff03fe03fe03fd03fd03fc03fc03fc03fb03fb,0x40e040d040d040c040b040b040a040904080408040704060405040504040404,0x41a04190419041804170417041604160415041404140413041204110410040f,0x42804270426042504240423042204210420041f041e041d041c041c041b041a,0x4360435043504340433043204310430042f042e042d042c042b042a042a0429,0x445044404430442044104410440043f043e043d043c043b043a043904380437,0x4530452045104510450044f044e044d044c044b044a04490448044704460446,0x4610460045f045e045d045c045b045b045a0459045904580457045604550454,0x46e046d046d046c046b046a0469046804670466046604650464046304630462,0x4790478047704760476047504750474047404730472047204710470046f046f,0x48204820481048104810480047f047e047e047d047d047c047c047b047b047a,0x48a048a04890488048804870487048704870486048604850485048404830483,0x4910490049004900490048f048e048d048d048c048c048c048c048b048b048b,0x497049704960495049504950495049404940494049404940493049204910491,0x49e049e049d049d049d049c049b049b049b049a049a049a0499049904980497,0x4a604a504a404a404a404a304a304a204a204a204a104a004a0049f049f049f,0x4b004af04af04ae04ad04ad04ac04ab04aa04a904a904a904a904a804a704a6,0x4bb04bb04ba04b904b804b804b704b704b604b504b404b304b204b204b104b0,0x4c604c604c504c404c304c204c204c104c104c004c004c004bf04be04bd04bc,0x4d104d004d004cf04ce04cd04cc04cb04cb04ca04ca04ca04c904c804c704c7,0x4db04da04da04d904d904d804d804d704d604d604d504d404d304d304d204d2,0x4e604e504e404e304e204e204e104e104e004df04df04de04dd04dd04dc04dc,0x4f204f104f104f004ef04ee04ed04ec04eb04eb04ea04e904e904e804e804e7,0x4fd04fd04fc04fb04fb04fa04f904f804f704f604f504f504f404f3]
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

def localPhase1 : Phase := ⟨475,37,384,64⟩
def refs1 : Array ℕ := #[0xb04fe00090009000800070007000600050004000400030002000200010000,0x170504001505030014050200120012050100100010000e0500000c000c04ff,0x50d0023050c0021050b050a0509001d0508001c0507001b0506001900190505,0x514002e051305130512002b002b002b00290511002705100026050f0025050e,0x390039051a003705190036003605180035051700330032051605150515002f,0x43004100410041051e00400040051d003f051c051c003e051b003c003b003b,0x4c004b004a004a004a00490049004900480047004700470046004500440043,0x510051005000500050005000500050004e004e004e004e004e004d004d004d,0x55005500540054005400540054005400540051005100510051005100510051,0x580058051f051f051f051f051f005600560056005600560056005600560055,0x52405240523052205220522005a005a005a0521052005200520052000580058,0x52a052905280527052705270063052605260061006105250525052505250524,0x53505340533053205310530052f052e052e006b006b052d052d052c052b052b,0x54105400540053f053f053e053d053c053b053a053905380538007305370536,0x54d054d054c054c054b054a0549054805480547054605450544054305420541,0x558055705570556009005550555055405530552055105500550054f054f054e,0x5610561009f009f0560055f009b055e055d055c0097055b055b055a00950559,0xac00ac00ab00aa00aa0565056500a700a600a500a50564056300a300a20562,0xb700b600b500b500b400b300b300b200b100b000b000b000af00ae00ae00ad,0x568056705670566056600bf00be00be00bd00bc00bc00bb00ba00b900b800b7,0x5730572057105710570056f056e056d056d056c056b056b00c5056a056a0569,0x57f057e057d057c057c057b057a057905780577057605760575057405740573,0x58b058a05890589058805880587058605850584058305820581058005800580,0x59505940593059305920591059105900590058f058f058f058e058d058c058c,0x5a005a005a0059f059e059d059d059c059b059a059905990599059805970596,0x5a605a500ff00ff05a405a305a305a305a205a205a200f800f805a105a105a1,0x106010601050105010505a905a905a905a9010201020102010105a705a805a7,0x5aa05aa05aa05aa010801080108010801080107010701070107010701060106,0x5ae05ae05ae05ae05ad05ad05ac05ad05ad05ac05ac05ac05ab05aa05aa05aa,0x5b205b205b105b105b105b105b005b005b005b005af05af05af05af05af05ae,0x1170117011705b405b405b401140114011305b305b3011101110111011105b2,0x12301220121012005b7011e011e011d05b6011c011c011a011a011a011905b5,0x12f05b8012e012d012c012b012b012a01290128012801270126012601250124,0x13c013c013a013901380137013701350134013401330132013101300130012f,0x14901480147014601450144014405bc01420142014005bb013f05ba013e05b9,0x1560156015501540154015201510150014f014e014e014d014c014b014b014a,0x1630162016101600160015f015f015f015e015d015c015b015a015901590157,0x16f05bf05bf016d05be016c016b05bd016a0168016801670166016501650164,0x5c805c70178017805c605c505c5017505c405c3017305c205c10171017105c0,0x5d105d105d005d005cf05ce05ce05cd05cd05cc017e05cb05ca05c905c9017b,0x5dc05db05da05d905d905d805d805d705d705d605d505d405d405d305d305d2,0x5e405e405e305e305e305e205e205e105e105e005e005df05df05dd05de05dd,0x5ec05ec05eb05eb05ea05e905e905e905e805e805e805e705e705e605e505e5,0x5f505f405f305f305f205f105f105f105f005ef05ef05ef05ee05ee05ee05ed,0x1b005fc05fc05fb05fb05fb05fa05fa05fa05f905f905f805f705f605f605f5,0x1b501b501b501b401b401b401b301b301b301b201b201b101b101b101b001b0,0x601060106000600060005ff05ff05ff05fe05fe05fd05fd05fd05fd01b601b6,0x60a060906090609060906080608060706050606060506040603060306020602,0x6110610060f060f060e060e060e060d060d060c060b060b060b060a060a060a,0x61a061906180617061606160616061506150614061406140613061206120611,0x625062506240624062306230622062106200620061f061e061d061d061c061b,0x62f062e062d062d062c062b062b062a062a0629062906280627062706270626,0x1f3063701f101f106360635063506340633063301eb063206310630063001e8,0x63e01fe01fe063d01fc063c063b01f9063a01f801f8063901f601f5063801f4,0x20c020b020b020a020902080207020602060204020402030202020102010200,0x21a02190219021802170216021502140213021202110210020f020e020e020d,0x227022602250224022302220222022102210220021f021e021d021c021c021b,0x2330232023202310230022f022f022e022d022c022c022b022a022902290228,0x24202410240023f023e023e023d023c023b023a023902380237023602350234,0x24d024c024b024b024a02490249024802480247024602450244024302430242,0x6430258025806420641064002530253063f0251025102510250024e024e024e,0x648064806470647064606460646025b06450645025b06440644064306430643,0x64e064d064c064c064c064b064b064b064b064b0649064a0649064906490648,0x650065002670267026702670266026602660266026502650265064f064f064e,0x65206520652065106510651026b026b026b026b026a026a026a026a06500650,0x65a065906580658065802750657065706560656027206550655065406530653,0x66506640664066306620661066006600660065f065f065e065d065c065b065b,0x66e066e066d066c066b066a066a066906690669066806680667066706660665,0x67a0679067806770677067606760675067406730672067106710670066f066f,0x68706860685068406830682068106810680067f067e067e067d067c067b067a,0x69106910690068f068e068d068d068c068b068b068b068a0689068806880687,0x69b069a069a069906980697069602b602b602b502b506950694069306930692,0x2c702c602c602c502c402c402c302c206a006a0069f069f069e069d069d069c,0x6a302d102d106a206a102ce02ce02cd02cd02cb02ca02ca02c902c902c902c8,0x6a902e002e006a802dd06a706a702db02db06a602d802d706a502d502d406a4,0x6b306b206b106b006af06af06ae02e906ad06ac06ac06ab06aa06aa02e302e3,0x6bd06bc02fa02fa06bb06ba06b906b806b806b706b706b606b502f206b406b4,0x6c606c506c4030806c3030606c2030406c106c106c006c006bf06bf06be06be,0x6d206d106d0031206cf06cf031006ce06cd06cc06cb06cb06ca06c906c806c7,0x6da031d031d06d906d806d806d706d606d606d506d406d406d306d306d306d2,0x6de06de06de0324032406dd06dd03220322032206dc06db06db06db031f06da,0x32a032a03290329032903290329032903280328032803280328032806df0326,0x32b032b032b032b032b032b032a032a032a032a032a032a032a032a032a032a,0x330032f032f032f032f032e032e032d032d032d032c032c032c032c032c032b,0x338033703370336033403350334033403330332033203320331033103300330,0x6e006e0034103400340033e033e033e033c033c033b033a033a033a03390338,0x6e6034c06e506e4034a0348034806e3034706e2034603450345034406e106e1,0x6ee06ed06ed06ec06ec06eb06eb06ea06ea06e906e80350035006e706e7034d,0x36506f3036306f203610361035f06f1035e06f0035d06ef035b035b03590359,0x6f903720372037006f8036f06f706f6036d036b036a06f503680368036606f4,0x38203810380037f037e037d037d037b037a0379037806fb037706fa03750374,0x6fd038d038d038c038b038a038a038903870388038703860385038406fc0383,0x39b039a0399039806ff06fe06fe0395039403940393039103910390038f038f,0x70b070a070a0709070907080707070607050704070307020701070107000700,0x71607150715071407130712071107110710070f070f070e070e070d070c070c,0x71f071e071e071e071d071c071c071c071b071a071907180718071707170716,0x72a072a07290728072807270726072507250724072307230722072107200720,0x73307320731073107310730072f072f072e072e072d072d072d072c072b072b,0x3dd073a073a0739073907390738073807370737073607360736073607350734,0x3e603e603e603e507400740073f073f073f03e203e2073e073d073c073b073b,0x74103eb03eb03ea03ea03ea03ea03e903e903e903e803e803e803e803e703e7,0x74607460745074407440744074307430743074303ee07420742074207410741,0x74b074b074a0749074907490749074907480748074707470746074607460746,0x75007500750074f074f074f074f074e074e074d074d074d074c074c074c074c,0x75a075a07590758075707560756075507550754075407530753075207510751,0x76107600760040c075f075f0409075e075d075d04060406075c075c075b075b,0x76704190419076604170765041604160764041404140412041207630762040f,0x42804270426042504240423042204210420041f041e041d041c041c0768041a,0x4360435043504340433043204310430042f042e042d042c042b042a042a0429,0x445044404430442044104410440043f043e043d043c043b043a043904380437,0x4530452045104510450044f044e044d044c044a044a04490448044704460446,0x4610460045f045d045d076a045b045b07690459045904580457045604550454,0x770076f076f046b046b076e076d0468076c0466046604640464076b076b0462,0x7780777077607750775077407740773077304730472077204700470046f0771,0x7800780077f077f077f077e077d077c077c077b077b077a077a077907790479,0x788078807870786078607850785078507850784078407830783078207810781,0x7910790078f078f078f078e078d078c078c078b078b078b078b078a07890789,0x797079707960796079607950795079407930793079307930793079207910791,0x79b079b04a104a1049f049f079a079907990799079807980798079807970797,0x7a507a407a307a207a207a207a107a007a0079f079e079d079d079c079b079b,0x7aa07aa07aa07a907a907a907a807a807a707a707a707a607a607a607a507a5,0x7b407b307b207b207b107b107b107b007af07af07ae07ad07ad07ad07ac07ab,0x7be07be07bd07bc07bb07bb07ba07b907b907b807b707b707b607b607b507b4,0x7c907c807c707c707c607c507c407c307c207c107c107c107c007c007bf07bf,0x7d507d407d307d207d207d107d007cf07ce07ce07cd07cc07cb07cb07ca07ca,0x7df04e504e407de07dd07dd07dc07dc07db07da07da07d907d807d707d607d6,0x4f204f104f107e707e604ee04ed07e507e407e407e304e907e207e107e107e0,0x4fd04fd04fc04fb04fb04fa07e904f804f707e804f504f504f404f2]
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

def localPhase2 : Phase := ⟨439,36,448,32⟩
def refs2 : Array ℕ := #[0x7f607f507f407f307f207f107f107f007ef07ee07ee07ed07ec07ec07eb07ea,0x8010800080007ff07ff07fe07fd07fd07fc07fb07fa07f907f807f707f707f6,0x80e080d080c080c080b080a0809080808070806080508050804080308030802,0x81908190818081808170816081608150814081308120811081108100810080f,0x82408230822082208210821082108200820081f081e081d081c081b081b081a,0x82d082c082c082c082b082b082b082a082a0828082908280827082608260825,0x836083508350835083508340834083408330831083208310830082f082e082e,0x83c083c083b083b083b083b083b083b083a0838083908380838083708370837,0x84008400840083f08400840083f083f083f083e083d083e083e083c083d083d,0x843084308420842084208420842084208420841084008400840084008400840,0x849084808480847084708460846084608460845084408440844084308430843,0x8520852085108500850084f084e084d084c084c084c084b084b084b084a0849,0x85d085c085b085a085a08590859085808570857085608550855085408540853,0x86708660865086408640863086308620862086108610860085f085f085e085e,0x872087108700870086f086f086e086d086d086c086c086b086b086a08690868,0x87f087e087e087d087c087b087b087a08790878087708760875087408740873,0x88b088b088a0889088808870887088608850885088408830883088208810880,0x8970897089608950894089308930892089108900890088f088e088e088d088c,0x8a308a208a108a108a0089f089f089e089d089c089b089b089a089908990898,0x8ad08ac08ac08ab08ab08aa08a908a908a808a708a708a608a508a408a408a3,0x8ba08b908b808b808b708b608b508b408b408b308b208b208b108b008af08ae,0x8c308c208c208c108c108c008c008bf08be08be08bd08bd08bc08bb08bb08ba,0x8ce08ce08cd08cd08cc08cb08ca08ca08c908c908c808c708c608c408c508c4,0x8d708d608d508d508d508d408d408d308d308d208d208d208d108d008d008cf,0x8e108e108e108e008df08de08de08dd08dc08db08db08da08da08d808d908d8,0x8e908e908e908e808e708e608e608e608e508e408e408e308e308e208e208e2,0x8f008ef08ef08ee08ee08ed08ed08ec08ec08eb08eb08eb08eb08ea08ea08ea,0x8f508f408f408f408f408f408f408f308f308f308f308f308f108f108f208f1,0x8f808f808f808f808f708f708f708f708f708f608f608f608f508f508f508f5,0x8fc08fc08fb08fb08fb08fb08fa08fa08fa08fa08f908f908f908f908f908f8,0x904090309030902090209020901090008ff08ff08ff08fe08fe08fd08fd08fc,0x91109110910090f090e090d090c090b090b090a090a09090908090709060905,0x91c091b091b091a091909180918091709160915091509140913091309130912,0x9290928092709260925092409230922092109210920091f091e091d091d091c,0x9360935093409330932093109310930092f092e092d092c092c092b092b092a,0x9430943094209410940093f093e093d093c093b093b093a0939093809380937,0x950094f094e094d094d094c094c094c094b094a094909480947094609450944,0x95c095b095b095a095a09590958095809570956095509540953095209520951,0x96809670966096509640963096309620962096109600960095f095e095e095d,0x9720972097109710970096f096f096e096e096d096c096b096a096909690968,0x97c097b097b097a097a09790979097809780977097709760976097509740973,0x98309830982098209820981098109800980097f097f097e097e097d097d097d,0x989019c09880988098809870987098709860986098609850985098409840984,0x1a301a301a301a301a201a201a201a101a001a0019f098b098a019e019d0989,0x9910990099009900990098f098f098e098e098d01a701a701a7098c098c01a5,0x99701b209960996099509950995099409940993099309930992099209920991,0x1b901b901b901b801b801b801b701b701b601b501b501b501b401b401b30997,0x99b01c1099a099a09990998099801be01be01be01bc01bb01bb01ba01ba01ba,0x1cb01ca01c901c901c801c801c801c701c601c601c501c501c401c301c3099c,0x1d301d401d301d201d101d001d001cf01cf01ce01ce01ce01cd01cc01cc01cb,0x1dd01dd01dc01dc01db01db01da01da01d901d901d801d801d701d701d601d5,0x1e601e6099f099f099e099d01e301e201e201e101e101e001df01df01df01de,0x1f301f301f201f101f001ef01ef01ee01ed01ed01ec01eb01ea01e901e909a0,0x1ff01fe01fe09a501fb01fb09a409a309a309a209a201f701f609a101f501f4,0x9aa09a909a909a809a709a60207020602060205020402030202020102010200,0x21a09b00219021802170216021502140213021209af09ae09ad09ac09ac09ab,0x2270226022609b909b809b709b709b609b609b509b409b309b209b109b1021b,0x9c209c109c109c009bf09be09be09bd09bc09bb09bb022b022a09ba02290228,0x9cf09ce09cd09cc09cb09cb09ca09c909c809c7023909c609c5023609c409c3,0x9d909d809d709d709d609d5024909d409d4024709d309d209d109d009d009cf,0x9e309e209e209e209e109e109e009df09df09de09de09dd09dc09db09db09da,0x9e909e909e9025f09e709e809e709e609e509e509e509e409e409e309e309e3,0x9ed09ed09ed0263026309ec09eb09eb09eb09eb09ea09ea09ea09ea09ea09e9,0x9f109f109f109ef09ef09f009ef09ef09ee09ee09ee09ee09ee09ed09ed09ed,0x9f709f709f709f609f409f509f409f309f309f309f309f209f209f209f209f1,0xa0009ff09fe09fe09fe09fd09fc09fc09fb09fb09fa09f909f909f809f809f8,0xa0b0a0a0a0a0a090a080a070a060a060a050a040a040a030a020a010a010a01,0xa140a140a130a120a110a100a100a0f0a0f0a0e0a0d0a0d0a0c0a0c0a0c0a0b,0xa1f0a1e0a1e0a1d0a1d0a1c0a1c0a1b0a1a0a190a180a170a170a160a150a15,0xa2d0a2c0a2c0a2b0a2a0a2a0a290a280a270a260a250a240a230a220a210a20,0xa3a0a390a380a370a360a350a350a340a330a330a330a320a310a300a2f0a2e,0xa470a460a460a450a440a430a420a410a410a400a3f0a3e0a3d0a3c0a3c0a3b,0xa530a520a520a510a500a500a4f0a4e0a4d0a4c0a4b0a4b0a4a0a490a490a48,0xa5e0a5d0a5d0a5c0a5b0a5a0a5a0a590a580a570a560a560a550a550a550a54,0xa6c0a6b0a6a0a690a680a670a670a660a650a640a630a630a620a610a600a5f,0xa790a780a770a760a750a750a740a730a720a710a710a700a6f0a6f0a6e0a6d,0xa870a860a850a850a840a830a820a810a810a800a7f0a7e0a7d0a7c0a7b0a7a,0xa950a950a940a930a920a910a900a8f0a8e0a8d0a8c0a8b0a8a0a890a880a88,0xaa00a9f0a9f0a9e0a9d0a9c0a9b0a9a0a9a0a990a990a990a980a970a960a96,0xaaa0aa90aa90aa80aa80aa80aa70aa70aa70aa60aa50aa40aa30aa30aa20aa1,0xab30ab30ab30ab20ab20ab10ab00aaf0aaf0aaf0aae0aad0aad0aac0aab0aaa,0xab60ab60ab60ab60ab60ab60ab60ab6032d032d0ab50ab50ab50ab50ab50ab4,0xab80ab80ab70ab70ab70ab70ab70ab70ab70ab70ab70ab70ab70ab70ab60ab6,0xabd0abc0abc0abc0abc0abb0abb0ab90ab90aba0ab90ab90ab90ab90ab90ab8,0xac40ac30ac20ac20ac10ac10ac10ac10ac00abf0abf0abf0abe0abe0abd0abd,0xacd0acd0acd0acc0acb0aca0ac90ac80ac70ac70ac70ac60ac60ac60ac50ac4,0xad80ad80ad70ad60ad50ad40ad40ad30ad30ad20ad20ad10ad00acf0ace0ace,0xae30ae20ae20ae10ae10ae00adf0ade0ade0add0add0adc0adb0ada0ada0ad9,0xaf10af00aef0aee0aed0aec0aeb0aea0aea0ae90ae90ae80ae70ae60ae50ae4,0xafe0afd0afc0afb0afa0afa0af90af80af70af60af60af50af40af30af20af1,0xb0d0b0c0b0b0b0a0b090b080b070b060b050b040b030b020b020b010b000aff,0xb180b170b170b1604450b150b150b140b120b130b120b110b100b0f0b0e0b0e,0xb250b240b230b220b210b200b200b1f0b1e0b1e0b1d0b1c0b1b0b1a0b190b19,0xb300b2f0b2f0b2e0b2e0b2d0b2c0b2c0b2b0b2a0b290b280b270b270b260b26,0xb3b0b3a0b390b380b370b370b360b360b350b340b340b330b330b320b310b31,0xb460b450b440b440b430b420b410b410b400b3f0b3e0b3d0b3d0b3c0b3c0b3b,0xb4f0b4f0b4e0b4e0b4e0b4d0b4c0b4b0b4b0b4a0b4a0b4a0b490b480b480b47,0xb5b0b5a0b5a0b5a0b590b580b580b570b560b550b540b530b530b520b510b50,0xb630b620b620b620b610b610b600b5f0b5f0b5e0b5d0b5d0b5c0b5c0b5b0b5b,0x3e403e303e303e303e203e103e103e003e003e003df03df0b6403dc03dc0b63,0xb660b6603e80b650b6503e703e703e703e703e603e603e603e503e503e403e4,0xb6e0b6d0b6d0b6c0b6c0b6b0b6b0b6b0b6b0b6a0b690b680b680b670b670b66,0xb750b750b750b730b740b730b720b720b710b710b700b700b6e0b6e0b6f0b6e,0xb7c0b7c0b7b0b7a0b7a0b7a0b7a0b790b790b780b770b770b760b760b760b76,0xb840b840b840b830b820b820b810b800b800b7f0b7f0b7e0b7e0b7e0b7d0b7d,0xb8f0b8f0b8e0b8d0b8c0b8c0b8b0b8a0b890b890b880b870b860b860b850b85,0xb9b0b9a0b9a0b990b980b980b970b960b950b940b940b930b920b910b910b90,0xba80ba70ba60ba50ba40ba30ba20ba10ba00b9f0b9f0b9e0b9d0b9d0b9c0b9b,0xbb50bb40bb40bb30bb20bb10bb10bb00baf0bae0bad0bac0bab0baa0baa0ba9,0xbc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bbb0bba0bb90bb80bb70bb6,0xbd10bd00bcf0bcf0bce0bcd0bcd0bcc0bcb0bca0bc90bc80bc70bc60bc50bc5,0xbdf0bde0bdd0bdc0bdb0bda0bd90bd90bd80bd70bd70bd60bd50bd40bd30bd2,0xbec0beb0beb0bea0be90be80be80be70be60be50be40be30be20be10be10be0,0xbf70bf60bf50bf40bf40bf30bf30bf20bf20bf10bf00bf00bef0bee0bed0bed,0xc000c000bff0bff0bff0bfe0bfd0bfc0bfc0bfb0bfb0bfa0bfa0bf90bf90bf8,0xc080c080c070c060c060c050c050c050c050c040c040c030c030c020c010c01,0xc0f0c0e0c0e0c0e0c0e0c0d0c0c0c0b0c0b0c0a0c0a0c0a0c0a0c090c090c09,0xc150c150c140c130c130c130c130c110c110c110c120c110c100c0f0c0f0c0f,0xc1c0c1c0c1b0c1b0c1b0c1a0c190c190c190c180c180c180c170c170c160c15,0xc220c210c210c210c210c200c200c1f0c1f0c1f0c1e0c1e0c1e0c1d0c1d0c1d,0xc2c0c2b0c2a0c290c280c280c280c270c260c250c250c250c250c240c230c22,0xc360c360c350c340c330c330c320c320c310c300c300c2f0c2e0c2e0c2d0c2c,0xc410c410c400c3f0c3e0c3d0c3d0c3c0c3c0c3b0c3a0c3a0c390c380c380c37,0xc4c0c4b0c4a0c490c480c470c470c460c460c450c450c450c440c430c420c42,0xc560c550c550c540c540c530c520c510c500c500c500c4f0c4e0c4e0c4d0c4d,0xc610c600c600c5f0c5e0c5e0c5d0c5c0c5b0c5a0c5a0c590c580c580c570c57,0xc6c0c6b0c6b0c6a0c690c680c680c670c660c660c650c640c640c630c630c62,0x7ea07ea0c760c760c750c740c740c730c720c710c710c700c6f0c6f0c6e0c6d]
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

def localPhase3 : Phase := ⟨439,36,480,32⟩
def refs3 : Array ℕ := #[0xc830c820c810c810c800c7f0c7e0c7d0c7c0c7b0c7b0c7a0c790c790c780c77,0xc8e0c8d0c8d0c8c0c8c0c8b0c8a0c8a0c890c880c870c860c850c840c840c83,0xc990c980c970c970c960c950c950c940c930c930c920c920c910c900c900c8f,0xca40ca40ca30ca30ca20ca10ca10ca00c9f0c9e0c9d0c9c0c9c0c9b0c9b0c9a,0xcaf0cae0cad0cad0cac0cac0cac0cab0cab0caa0ca90ca80ca70ca60ca60ca5,0xcb80cb70cb70cb70cb60cb60cb60cb50cb50cb30cb40cb30cb20cb10cb10cb0,0xcc10cc00cc00cc00cc00cbf0cbf0cbf0cbe0cbc0cbd0cbc0cbb0cba0cb90cb9,0xcc70cc70cc60cc60cc60cc60cc60cc60cc50cc40cc30cc30cc30cc20cc20cc2,0xccb0ccb0ccb0cca0ccb0ccb0cca0cca0cca0cc90cc80cc80cc80cc70cc80cc8,0xcce0cce0ccd0ccd0ccd0ccd0ccc0ccc0ccc0ccb0ccb0ccb0ccb0ccb0ccb0ccb,0xcd40cd30cd20cd10cd10cd00cd00cd00cd00ccf0ccf0ccf0ccf0cce0cce0cce,0xcdd0cdc0cdb0cda0cda0cd90cd90cd80cd70cd70cd70cd60cd60cd60cd50cd4,0xce80ce70ce70ce60ce60ce50ce50ce40ce30ce30ce20ce10ce10ce00cdf0cde,0xcf30cf20cf10cf00cf00cef0cef0cee0cee0ced0cec0ceb0cea0cea0ce90ce9,0xcff0cfe0cfd0cfc0cfb0cfa0cf90cf80cf80cf70cf70cf60cf60cf50cf50cf4,0xd0b0d0a0d0a0d090d080d070d070d060d050d040d040d030d020d010d010d00,0xd170d170d160d150d140d130d130d120d110d110d100d0f0d0f0d0e0d0d0d0c,0xd240d230d220d210d200d1f0d1f0d1e0d1d0d1c0d1c0d1b0d1a0d1a0d190d18,0xd300d2f0d2e0d2e0d2d0d2c0d2c0d2b0d2a0d290d290d290d280d270d260d25,0xd3a0d390d390d380d380d370d360d360d350d340d340d330d320d310d310d30,0xd460d450d440d440d430d420d410d400d400d3f0d3e0d3e0d3d0d3c08b00d3b,0xd4f0d4e0d4e0d4d0d4d0d4c0d4c0d4b0d4a0d4a0d490d490d480d470d470d46,0xd590d590d580d580d570d560d550d550d540d540d530d520d510d5008c40d50,0x8d708d70d600d600d600d5f0d5f0d5e0d5e0d5d0d5d0d5d0d5c0d5b0d5b0d5a,0xd6308e108e10d620d6108de08de08dd08dc08db08db08da08da08d808d808d8,0xd6b0d6b0d6b0d6a0d690d680d680d680d670d660d660d650d650d6408e20d64,0x8f008f008f008ee08ee0d6f0d6f0d6e0d6e0d6d0d6d0d6d0d6d0d6c0d6c0d6c,0x8f508f408f408f408f408f408f408f308f308f308f308f308f108f108f108f1,0xd7008f808f808f808f708f708f708f708f708f608f608f608f508f508f508f5,0xd740d740d730d730d730d7308fa0d720d7208fa08f90d710d7108f908f90d70,0x9040d7b0d7b0d7a0d7a0d7a0d790d780d770d770d770d760d760d750d750d74,0x91109110910090f090e090d090d090b090b0d7c0d7c09090908090809050905,0x91c091b091b091a091909180918091709160915091509140913091309130912,0x9290928092709260925092409230922092109210920091f091e091d091d091c,0x9360935093409330932093109310930092f092e092d092c092c092b092b092a,0x9430943094209410940093f093e093d093c093b093b093a0939093809380937,0x9500d800d7f094d094d0d7e0d7e094c094b0d7d094909480947094609450944,0xd8b0d8a0d8a0d890d890d880d870d870d860d850d840d830d820d810d810951,0xd93096709660d920d91096309630d900d9009610d8f0d8f0d8e0d8d0d8d0d8c,0x9720972097109710970096f096f096e096e096d096c096b096a096909690d93,0x97c018e097b097a097a09790979097809780977097709760976097509740973,0x1960196019501950195019401940193019301920192097e097e01900190097d,0x19c019c019b019b019b019a019a019a01990199019901980198019701970197,0x1a301a401a301a301a201a201a201a101a001a0019f019f019e019e019d019c,0x1ad01ac01ac01ac01ac01ab01ab01aa01aa01a901a801a801a801a601a601a5,0x1b30d9401b201b201b101b101b101b001b001af01af01af01ae01ae01ae01ad,0xd9b0d9b0d9b0d9a0d9a0d9a0d990d990d980d970d970d970d960d960d9501b3,0x1c20d9f01c101c101c001bf01bf01bd01bd01bd0d9e0d9d0d9d0d9c0d9c0d9c,0xda80da70da60da60da50da50da50da40da30da30da20da20da10da00da001c3,0xdb00db00db00daf0dae05900dad0dac0dac0dab0dab0dab0daa0da90da90da8,0xdb80db80db70db70db60db60db50db50db40db40db30db30db20db20db10db1,0xdc20dc20dc10dc10dc00dbf0dbf0dbe0dbe0dbd0dbd0dbc0dba0dbb0dba0db9,0xdcf0dcf0dce0dcd0dcc0dcb0dca0dc90dc80dc80dc70dc60dc50dc40dc40dc3,0xddb0dda0dd90dd80dd70dd70dd60dd50dd50dd40dd40dd30dd20dd10dd10dd0,0xde500b000b000af00ae0de40de30de20de20de10de00ddf0dde0ddd0ddd0ddc,0xdf40df30df30df20df10df00def0dee0ded0dec0deb0dea0de90de80de70de6,0xe000dff0dff0dfe0dfd0dfc0dfc0dfb0dfb0dfa0df90df80df70df60df60df5,0xe0d0e0c0e0c0e0b0e0a0e090e080e070e060e050e050e040e030e020e020e01,0xe1c0e1b0e1a0e190e180e180e170e160e150e140e130e120e110e100e0f0e0e,0xe290e280e270e260e250e240e230e220e220e210e200e1f0e1e0e1d0e1d0e1c,0xe350e340e340e330e320e310e300e2f0e2f0e2e0e2e0e2d0e2c0e2b0e2b0e2a,0xe3c0e3c0e3c0e3b0e390e3a0e390e380e370e370e370e360e360e350e350e35,0xe410e410e410e400e400e3f0e3e0e3e0e3e0e3e0e3d0e3d0e3d0e3d0e3d0e3c,0xe450e450e450e440e440e440e430e430e420e420e420e420e420e410e410e41,0xe4b0e4b0e4b0e4a0e490e490e480e470e470e470e470e460e460e460e460e45,0xe560e550e540e540e540e530e520e510e500e4f0e4e0e4d0e4d0e4c0e4c0e4c,0xe610e600e600e5f0e5e0e5d0e5d0e5d0e5c0e5b0e5a0e590e580e570e570e57,0xe6c0e6c0e6b0e6a0e690e680e680e670e670e660e650e640e620e630e620e61,0xe770e760e750e740e740e730e730e720e710e700e700e6f0e6f0e6e0e6d0e6d,0xe840e830e830e820e810e800e7f0e7e0e7d0e7c0e7b0e7b0e7a0e790e790e78,0xe900e8f0e8f0e8e0e8d0e8c0e8c0e8b0e890e8a0e890e880e870e860e860e85,0xe9c0e9b0e9b0e9a0e990e990e980e970e970e960e950e940e930e920e920e91,0xea90ea80ea70ea60ea50ea50ea40ea30ea20ea20ea10ea10ea00e9f0e9e0e9d,0xeb50eb40eb40eb30eb20eb10eb00eaf0eae0ead0eac0eac0eab0eab0eab0eaa,0xec20ec10ec00ebf0ebe0ebd0ebd0ebc0ebb0eba0eb90eb90eb80eb70eb70eb6,0xecf0ece0ecd0ecc0ecb0ecb0eca0ec90ec80ec70ec70ec60ec50ec50ec40ec3,0xedc0edb0eda0eda0ed90ed80ed70ed60ed60ed50ed50ed40ed30ed20ed10ed0,0xeea0eea0ee90ee80ee70ee60ee50ee40ee30ee20ee10ee00edf0ede0edd0edd,0xef50ef40ef40ef30ef20ef10ef00eef0eef0eee0eee0eee0eed0eec0eeb0eeb,0xeff0efe0efe0efd0efd0efd0efc0efc0efc0efb0efa0ef90ef80ef80ef70ef6,0xf080f080f070f060f060f050f050f040f040f040f030f020f020f010f000eff,0xf0b0f0b0f0b0f0b0f0b0f0b0f0b0ab80ab90aba0f0a0f0a0f0a0f0a0f0a0f09,0xf0d0f0d0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0b0f0b,0xf120f110f110f110f110f100f0f0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0d,0xf1b0f1a0f190f190f180f180f180f180f170f160f160f150f140f130f120f12,0xf240f240f240f230f220f210f200f1f0f1e0f1e0f1e0f1d0f1d0f1d0f1c0f1b,0xf2f0f2f0f2e0f2d0f2c0f2b0f2b0f2a0f2a0f290f290f280f270f260f250f25,0xf3a0f390f390f380f380f370f360f350f350f340f340f330f320f310f310f30,0xf480f470f460f450f440f430f420f410f410f400f400f3f0f3e0f3d0f3c0f3b,0xf560f550f540f530f520f520f510f500f4f0f4e0f4d0f4c0f4b0f4a0f490f48,0xf650f640f630f620f610f600f5f0f5e0f5d0f5c0f5b0f5a0f5a0f590f580f57,0xf710f700f700f6f0f6e0f6d0f6d0f6c0f6b0f6b0f6a0f690f680f670f660f66,0xf7e0f7d0f7d0f7c0f7b0f7a0f790f780f770f770f760f750f740f730f720f72,0xf8a0f890f880f870f870f860f850f850f840f830f820f810f800f800f7f0f7f,0xf960f950f940f930f920f920f910f910f900f8f0f8f0f8e0f8e0f8d0f8c0f8b,0xfa00f9f0f9f0f9f0f9e0f9d0f9c0f9c0f9b0f9a0f9a0f990f990f980f970f96,0xfa80fa80fa70fa70fa70fa60fa50fa40fa40fa30fa30fa30fa20fa10fa10fa1,0xb5b0b5a0b5a0b5a0b590b580b580b570b560b550b540b540b540b520b520fa9,0x3da03d90b6203d903d80b610b600b5f0b5f0b5e0b5d0b5d0b5c0b5c0b5b0b5b,0xfae0fad0fad0fad0fac0fab0fab0faa0faa0faa03de03de03dd03db03db03da,0xfb50fb50fb40fb40fb40fb30fb20fb20fb20fb10fb10fb10fb00fb00faf0fae,0xfbe0fbd0fbc0fbb0fbb0fba0fba0fba0fba0fb90fb80fb70fb70fb60fb60fb5,0xfc40fc40fc40fc20fc30fc20fc10fc10fc00fc00fbf0fbf0fbe0fbe0fbe0fbe,0xfcb0fcb0fca0fc90fc90fc90fc90fc80fc80fc70fc70fc70fc60fc60fc50fc5,0xfd30fd30fd30fd20fd10fd10fd00fcf0fcf0fce0fce0fcd0fcd0fcd0fcc0fcc,0xf370f370fdd0fdc0fdb0fdb0fda0fd90fd80fd80fd70fd60fd50fd50fd40fd4,0xfe90fe80fe80fe70fe60fe60fe50fe50fe40fe30fe20fe10fe00fdf0fdf0fde,0xff60ff50ff40ff30ff20ff10ff00fef0fee0fed0fed0fec0feb0feb0fea0fe9,0x100310021002100110000fff0fff0ffe0ffd0ffc0ffb0ffa0ff90ff80ff80ff7,0x101210111010100f100e100d100c100b100a1009100910081007100610051004,0x101f101e101d101d101c101b101b101a10191018101710161015101410131013,0x102d102c102b102a102910281027102710261025102510241023102210211020,0x103a103910391038103710361035103410331032103210311030102f102f102e,0x104510441043104210421041104110401040103f103e103e103d103c103b103b,0x104e104e104d104d104d104c104b104a104a1049104910481048104710471046,0x1056105610551054105410531053105310531052105110501050104f104f104f,0x105d105c105c105c105c105b105a105910591058105810581058105710571057,0x1062106210621061106110611061106010601060105f105f105e105d105d105d,0x1068106810671067106710661066106610661065106510651064106410631062,0x106f106e106e106e106e106d106c106b106b106b106a106a106a106910691069,0x107910781078107710761076107610751074107310721072107210711070106f,0x108310831082108110801080107f107f107e107d107d107c107b107b107a1079,0x108e108e108d108c108b108a1089108810881087108710871086108510851084,0x10991098109810971096109510941093109310921092109210911090108f108f,0x10a210a110a110a010a0109f109f109e109d109d109c0e7c0e7b109b109a109a,0x10ad10ac10ab10aa10a910a910a810a810a710a610a610a510a410a410a310a3,0x10b910b810b710b610b510b410b410b310b210b210b110b010b010af10af10ae,0xc770c7710c410c410c310c210c110c010bf10be10be10bd10bc10bc10bb10ba]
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

def localPhase4 : Phase := ⟨475,37,448,32⟩
def refs4 : Array ℕ := #[0x7f610c507f407f307f207f107f107f007ef07ee07ee07ed07ec07ec07eb07ea,0x80110cb080010ca07ff10c907fd07fd10c807fb07fb07f910c707f707f710c6,0x10d4080e10d3080c10d210d110d0080810cf080610ce080510cd0803080310cc,0x10db081910da10da10d9081608160816081410d8081210d7081110d6081010d5,0x824082410e0082210df0821082110de082010dd081e081d10dc081c081c081a,0x82e082c082c082c10e5082b082b10e4082a10e310e2082810e1082608260826,0x836083508350835083508340834083408330831083208310830082f082e082e,0x83c083c083b083b083b083b083b083b08380838083908380838083708370837,0x8400840084008400840084008400840084010e6083c10e610e6083c083c083c,0x844084410e810e810e810e810e808420842084210e710e710e710e710e70840,0x10ec10ec084910eb10eb10eb08470847084710ea10e910e910e910e908440844,0x10f210f110f110f010f010f010ef10ee10ee084d084d10ed10ed10ed10ed10ec,0x10fc10fc10fb10fa10f910f810f710f610f60858085810f510f510f410f310f3,0x1108110711071106110611051104110311021101110010ff10ff086010fe10fd,0x1114111411131113111211111110110f110f110e110d110c110b110a11091108,0x111f111e111e111d087d111c111c111b111a1119111811171117111611161115,0x11281128088a1127112611250887112411231123088411221122112108821120,0x8970897089608950895112c112c0892089108900890112b112a088e088d1129,0x8a308a208a108a108a0089f089f089e089d089c089b089b089a089908990898,0x112f112e112e112d112d08aa08a908a908a808a708a708a608a508a408a408a3,0x113a1139113811381137113608b61135113511341133113308b1113211311130,0x11461145114411431143114211411140113f113e113d113d113c113b113b113a,0x1152115111501150114f114f114e114d114c114b114a114a1149114711481147,0x115c115b115a115a115911581158115711571156115611561155115411531153,0x1167116711671166116511641164116311621161116011601160115f115e115d,0x116c116c08ea08ea116b116a116a116a11691169116908e508e5116811681168,0x8f3116f08f208f108f1116e116e116e116e08ed08ed08ed08ec116d116d116d,0x117011701170117008f508f508f508f508f508f408f408f408f408f4116f08f3,0x1173117311731173117211721172117211721172117211721171117011701170,0x1177117711761176117611761175117511751175117411741174117411741173,0xd7b090309031179117911790900090008ff1178117808fd08fd08fd08fd1177,0x91109110910090f090d090d090c090b117b090a090a0908090809070906117a,0x91c117c091b091a091909180918091709160915091509140913091309130912,0x9290929092709260925092409240922092109210920091f091e091d091d091c,0x9360935093409330932093109311180092f092f092d117f092c117e092b117d,0x9430943094209410941093f093e093d093c093b093b093a0939093809380937,0x950094f094e094d094d094c094c094c094b094a094909480947094609460944,0x95c11831183095a118209590958118109570955095509540953095209520951,0x118c118b0d920965118a11891189096211881187096011861185095e095e1184,0x1195119511941194119311921192119111911190096b118f118e118d118d0968,0x11a0119f119e119d119d119c119c119b119b119a119911981198119711971196,0x11a811a811a711a711a711a611a611a511a511a411a411a311a311a111a211a1,0x11b005ec11af11af11ae11ad11ad11ad11ac11ac11ac11ab11ab11aa11a911a9,0x5f505f505f305f305f205f105f105f105f005ef05ef11b311b205ee05ee11b1,0x99411b611b611b511b511b511b411b411b405f805f805f805f705f705f705f5,0x11b801b511b811b711b711b70997099709970996099609950995099509940994,0x601060106000600060005ff05ff05ff05fe05fe05fd05fd05fd05fd01b611b9,0x11bb060911ba11ba11ba06070607060706050605060506040603060306020602,0x6110610060f060f060e060e060e060d060d060c060b060b060b060a060a11bb,0x61a061906180617061606160616061506150614061406140613061206120611,0x625062506240624062306230622062106200620061f061e061d061d061c061b,0x62e062e11be11be11bd11bc062b062a062a0629062906280627062706270626,0x1f3063701f101f106360635063506340633063301eb063206310630063009a0,0x63e01fe01fe11c101fb063c11c009a311bf09a209a2063901f609a1063801f4,0x9aa09a909a909a809a709a60207020602060204020402030202020102010200,0x21a09b00219021802170216021502140213021209af09ae09ad09ac09ac09ab,0x2270226022609b909b809b709b709b609b609b509b409b309b209b109b1021b,0x9c209c109c109c009bf09be09be09bd09bc09bb09bb022b022a09ba02290228,0x9cf09ce09cd09cc09cb09cb09ca09c909c809c7023909c609c5023609c409c3,0x9d909d809d709d709d609d5024909d409d4024709d309d209d109d009d009cf,0x11c509e209e211c411c311c309df09df11c209dd09dd09dd09dc09da09da09da,0x11ca11ca11ca064811c811c911c809e511c711c709e511c611c611c511c511c5,0x11d011cf11cf064d064d11ce11cd11cd11cd11cd11cb11cc11cb11cb11cb11ca,0x9f309f309f20268026809f211d111d111d111d109ef09ef09ef11d011d011d0,0x9f909f909f911d311d311d209f609f609f609f609f409f409f409f409f309f3,0xa0211d911d811d811d809ff11d711d711d611d609fc11d511d511d411d411d4,0x11e311e211e211e111e011df11de11de11de11dd11dd11dc11db11da11da11da,0x11ed11ed11ec11eb11ea11e911e911e811e811e711e611e611e511e511e411e3,0x11f911f811f711f611f611f511f511f411f311f211f111f011f011ef11ee11ee,0x12061205120512041203120212011201120011ff11fe11fd11fc11fb11fa11f9,0x121112111210120f120e120d120d120c120b120b120b120a1209120812071206,0x121b121a121a12191218121712160a410a410a400a4012151214121312131212,0xa530a520a520a510a500a500a4f0a4e12211220121f121f121e121d121d121c,0x12240a5d0a5d122312220a5a0a5a0a590a590a570a560a560a550a550a550a54,0x122b0a6b122a12290a68122812280a660a6612270a630a6312260a610a601225,0x123412330a7812321231123112300a74122f122e122e122d122c122c0a6e0a6e,0x123e123d0a860a86123c123b123b123a123a12391238123712360a7d12351235,0x1247124612450a9412440a9212430a90124212421241124112401240123f123f,0x1251125012500a9f124f124f124e124d124c124b124a124a1249124812480a97,0x12590aaa0aaa1258125712571256125512551254125312531252125212521251,0x125f125f125f125e125e125d125c0ab00ab00ab00ab0125b125b125b125a1259,0xab60ab60ab60ab60ab60ab60ab60ab6032d032d032c032c032c032c032c0ab5,0xab80ab80ab70ab70ab70ab70ab70ab70ab70ab70ab70ab70ab70ab70ab60ab6,0xabd0abc0abc0abc0abc0abb0abb0ab90ab90aba0ab90ab90ab90ab90ab90ab8,0xac40ac30ac20ac20ac10ac10ac10ac10ac00abf0abf0abf0abe0abe0abd0abd,0x126012600acd0acc0acc0aca0ac90ac90ac70ac70ac70ac60ac60ac60ac50ac4,0x12670ad8126612650ad60ad40ad412640ad312630ad20ad10ad1126212611261,0x126f126e126e126d126d126c126b126a126a126912690adc0adc126812680ad9,0xaf112750aef12740aed0aed0aeb12730aea12720ae912710ae712700ae50ae5,0x127b0afd0afd0afb127a0afa127912780af80af60af612770af40af40af21276,0xb0d0b0c0b0b0b0a0b090b080b080b060b050b040b03127d0b02127c0b000aff,0x127f0b170b170b1604450b150b150b140b120b130b120b110b100b0f127e0b0e,0xb250b240b230b221281128012800b1f0b1e0b1e0b1d0b1b0b1b0b1a0b190b19,0x128c128b128b128a128a12891288128812871286128512841283128312821282,0x12961295129512941293129312921292129112901290128f128f128e128d128d,0x12a0129f129e129e129d129c129c129c129b129a129912981298129712971296,0x12ac12ac12ab12aa12aa12a912a812a712a712a612a512a512a412a312a212a1,0x12b612b512b412b412b412b312b212b212b112b112b012af12af12ae12ad12ad,0xb6412bc12bc12bb12bb12bb12ba12ba12b912b912b812b812b812b812b712b7,0x3e603e603e603e507400740073f073f073f03e203e203e1073c073c12bd12bd,0x12be0b6803eb0b670b6703ea03ea03e903e903e903e803e803e803e803e703e7,0x12c512c412c312c212c212c212c112c112c112c112c012bf12bf12bf12be12be,0x12cb12cb12ca12c912c912c912c812c812c712c712c612c612c512c512c412c5,0x12d212d212d112d012d012d012d012cf12cf12ce12cd12cd12cc12cc12cc12cc,0x12dc12dc12dc12db12da12d912d812d712d712d612d612d512d512d412d312d3,0x12e312e312e20b8d12e112e10b8a12e012df12df0b870b8712de12de12dd12dd,0x12e80b9a0b9a12e70b9812e60b970b9612e50b940b940b920b9212e412e40b90,0xba80ba70ba60ba50ba40ba30ba20ba10ba00b9f0b9f0b9e0b9d0b9d12e90b9b,0xbb50bb40bb40bb30bb20bb10bb10bb00baf0bae0bad0bac0bab0baa0baa0ba9,0xbc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bbb0bba0bb90bb80bb70bb6,0xbd10bd00bcf0bcf0bce0bcd0bcd0bcc0bcb12ea0bc90bc80bc70bc60bc50bc5,0xbdf0bde0bdd0bdb0bdb12ec0bd90bd912eb0bd70bd70bd60bd50bd40bd30bd2,0x12f112f012f00be90be912ef12ef0be712ee0be50be40be20be212ed12ed0be0,0x12f912f812f712f612f612f512f512f412f40bf10bf012f30bee0bee0bed12f2,0x1301130113001300130012ff12fe12fd12fd12fc12fc12fb12fb12fa12fa0bf7,0x1309130913081307130713061306130613061305130513041304130313021302,0x13121311131013101310130f130e130d130d130c130c130c130c130b130a130a,0x1318131813171317131713161316131513131313131413131313131213121312,0x131c131c0c1e0c1e0c1d0c1d131b131a131a131a131913191319131913181318,0x1322132113210c230c230c230c2213201320131f131e131d131d131d131c131c,0x1328132813271326132613261325132513241324132413231323132313221322,0x133313321331133113301330132f132e132d132d132c132b132b132b132a1329,0x133d133d133c133b133a133a1339133813381337133613361335133513341333,0x134713461345134513441343134313421341134013401340133f133f133e133e,0x135213511350134f134f134e134d134c134b134b134b134a1349134913481348,0x135d0c600c60135c135b135b135a135913581357135713561355135413531353,0xc6c0c6b0c6b136513640c680c6813631362136213610c641360135f135f135e,0x7ea07ea0c760c760c750c740c740c7313670c710c7113660c6f0c6f0c6e0c6c]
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

def localPhase5 : Phase := ⟨475,37,480,32⟩
def refs5 : Array ℕ := #[0xc8313680c810c810c800c7f0c7e0c7d0c7c0c7b0c7b0c7a0c790c790c780c77,0xc8e136f0c8d136e0c8c136d0c8a0c8a136c0c88136b0c86136a0c840c841369,0x13770c9913760c971375137413740c9413730c9313720c9213710c900c901370,0x137e0ca4137d137d137c0ca10ca10ca10c9f137b0c9d137a0c9c13790c9b1378,0xcaf0caf13840cad13830cac0cac13820cab13810ca90ca81380137f137f0ca5,0xcb90cb70cb70cb713890cb60cb613880cb5138713860cb313850cb10cb10cb1,0xcc10cc00cc00cc00cc00cbf0cbf0cbf0cbe0cbc0cbd0cbc0cbb0cba0cb90cb9,0xcc70cc70cc60cc60cc60cc60cc60cc60cc40cc40cc30cc30cc30cc20cc20cc2,0xccb0ccb0ccb0ccb0ccb0ccb0ccb0ccb0ccb138a0cc70cc70cc70cc70cc70cc7,0xccf0ccf138c138c138c138c138b0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccb,0x139313931392139113911390138f138f138f138e138d138d138d138d0ccf0ccf,0x1398139713971396139613960cda139513950cd80cd813941394139413941393,0x13a213a20ce813a113a0139f139e139d139d0ce40ce4139c139c139b139a1399,0x13ae13ad13ad13ac13ac13ab13aa13a913a813a713a613a513a50ceb13a413a3,0x13ba13ba13b913b813b713b613b513b413b413b313b213b113b013af13af13ae,0x13c513c413c413c30d0913c213c213c113c013bf13be13bd13bd13bc13bc13bb,0x13cd13cd0d160d1613cc13cb0d1313ca13c913c90d1013c813c813c70d0e13c6,0xd240d230d220d210d2113d113d10d1e0d1d0d1c0d1c13d013cf0d1a0d1913ce,0xd300d2f0d2e0d2e0d2d0d2c0d2c0d2b0d2a0d290d290d290d280d270d260d25,0x13d413d313d313d213d20d370d360d360d350d340d340d330d320d310d310d30,0x13de13dd13dc13dc13db13da0d4213d913d913d813d713d70d3d13d6113213d5,0x13ea13e913e813e713e713e613e513e413e313e213e113e113e013df13df13de,0x13f513f413f313f313f213f213f113f013ef13ee13ed13ed13ec13eb114713eb,0x115c115c13fd13fd13fc13fb13fb13fa13fa13f913f913f913f813f713f613f6,0x14001167116713ff13fe11641164116311621161116011601160115f115f115d,0x140514050d6c0d6c14041403140314031402140214020d670d67140111681401,0x8f308f308f108f108f114071407140714070d6f0d6f0d6f0d6e140614061406,0x117011701170117008f508f508f508f508f508f408f408f408f408f408f308f3,0x1408117311731173117211721172117211721172117211721171117011701170,0x140c140c140b140b140b140b1175140a140a1175117414091409117411741408,0xd7b0d7b0d7b140e140e140e0d780d780d77140d140d0d750d750d750d75140c,0x91109110910090f090d090d090d090b117b0d7c0d7c0908090809080905117a,0x91c117c091b091a091909180918091709160915091509140913091309130912,0x9290929092709260925092409240922092109210920091f091e091d091d091c,0x9360935093409330932093109311180092f092f092d117f092c117e092b117d,0x9430943094209410941093f093e093d093c093b093b093a0939093809380937,0x9500d800d7f094d094d0d7e0d7e094c094b0d7d094909480947094609460944,0xd8b141114110d8914100d880d87140f0d860d840d840d830d820d810d810951,0x1417118b0d920d921416118911890d90141511870d8f141414130d8d0d8d1412,0x1195119511941194119311921192119111911190096b118f118e118d118d0d93,0x11a005db119e119d119d119c119c119b119b119a119911981198119711971196,0x5e405e405e305e305e305e205e205e105e105e005e011a311a305dd05de11a1,0x5ec05ec05eb05eb05ea05e905e905e905e805e805e805e705e705e605e505e5,0x5f505f405f305f305f205f105f105f105f005ef05ef05ef05ee05ee05ee05ed,0x1b005fc05fc05fb05fb05fb05fa05fa05fa05f905f905f905f605f605f605f5,0x1b50d9701b501b401b401b401b301b301b301b201b201b101b101b101b001b0,0x141c141c141b141b141b141a141a141a1419141914181418141814180d9801b6,0x60a1420060906090609060806080608060606060606141f141e141e141d141d,0x142814271426142614251425142514241424142314221422142214211421060a,0x1430142f142f142e142d142d142c142b142b142a142a142a142900ea00ea1428,0x143b143b143a143a143914391438143714361436143514341433143314321431,0x14451445144414441443144214421441144114401440143f143d143e143d143c,0xdcf144e0dcd0dcd144d144c144b144a144914490dc614481447144614460dc3,0x14550dda0dd914540dd7145314520dd514510dd40dd414500dd20dd1144f0dd0,0xde500b000b000af00ae0de40de30de20de20de00de00ddf0dde0ddd0ddd0ddc,0xdf40df30df30df20df10df00def0dee0ded0dec0deb0dea0de90de80de70de6,0xe000dff0dff0dfe0dfd0dfc0dfc0dfb0dfb0dfa0df90df80df70df60df60df5,0xe0d0e0c0e0c0e0b0e0a0e090e080e070e060e050e050e040e030e020e020e01,0xe1c0e1b0e1a0e190e180e180e170e160e150e140e130e120e110e100e0f0e0e,0xe290e280e270e260e250e240e230e220e220e210e200e1f0e1e0e1d0e1d0e1c,0x145a0e340e341459145814570e2f0e2f14560e2d0e2d0e2d0e2c0e2a0e2a0e2a,0x146014601460145f145d145e145d0e37145c145c0e37145b145b145a145a145a,0x1467146614661465146514641463146314631463146114621461146114611460,0xe470e470e460e460e460e4614681468146814680e430e430e43146714671467,0xe4d0e4d0e4d146a146a146a14691469146914690e480e480e480e480e470e47,0xe5814721471147114710e551470146f146e146d0e51146c146c146b146b146b,0x147d147c147c147b147a14791478147814781477147614751474147314731473,0x1488148814871486148514841484148314831483148214811480147f147e147d,0x1494149314921491149114901490148f148e148d148c148b148b148a14891489,0x149f149e149e149d149c149b149a149a14991498149714971496149514951494,0x14a914a90e9014a814a714a614a614a514a314a414a314a214a114a014a0149f,0x14b314b214b214b114b014b014af0e970e970e9614ae14ad14ac14ab14ab14aa,0xea90ea80ea70ea60ea50ea50ea40ea314b914b914b814b814b714b614b514b4,0x14bc0eb40eb414bb14ba0eb10eb00eaf0eaf0ead0eac0eac0eab0eab0eab0eaa,0x14c20ec10ec114c10ebe14c014c00ebc0ebc14bf0eb90eb914be0eb70eb714bd,0x14cc14cb14ca14c914c814c814c70eca14c614c514c514c414c314c30ec40ec4,0x14d614d50edb0edb14d414d314d214d114d114d014d014cf14ce0ed314cd14cd,0x14df14de14dd0ee914dc0ee714db0ee514da14da14d914d914d814d814d714d7,0x14ec14eb14eb14ea14e914e80ef214e714e614e514e414e414e314e214e114e0,0x14f40eff0eff14f314f214f214f114f014f014ef14ee14ee14ed14ed14ed14ec,0x14f814f814f70f070f07033103310f050f050f050f0514f614f614f614f514f4,0xf0b0f0b0f0b0f0b0f0b0f0b0f0b0ab80ab90aba0ab90ab90ab90ab90ab90f0a,0xf0d0f0d0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0b0f0b,0xf120f110f110f110f110f100f0f0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0d,0xf1b0f1a0f190f190f180f180f180f180f170f160f160f150f140f130f120f12,0x14f914f90f240f230f230f210f200f200f1e0f1e0f1e0f1d0f1d0f1d0f1c0f1b,0x15000f2f14ff14fe0f2d0f2b0f2b14fd0f2a14fc0f290f280f2814fb14fa14fa,0x150815071507150615061505150415031503150215020f330f33150115010f30,0xf48150d0f46150c0f440f440f42150b0f41150a0f4015090f3e0f3e0f3c0f3c,0x15130f550f550f5315120f52151115100f500f4e0f4d150f0f4b0f4b0f49150e,0xf650f640f630f620f610f600f600f5e0f5d0f5c0f5b15150f5a15140f580f57,0x15170f700f700f6f0f6e0f6d0f6d0f6c0f6b0f6b0f6a0f690f680f6715160f66,0xf7e0f7d0f7d0f7c151a151915180f780f770f770f760f740f740f730f720f72,0x152615251524152315231522152115211520151f151e151d151c151c151b151b,0x153115301530152f152e152e152d152d152c152b152b152a152a152915281527,0x153b153a153a153a153915381538153815371536153515341534153315321531,0x1546154615451544154415431542154115411540153f153f153e153d153c153c,0x12b612b512b412b412b412b312b212b212b112b112b012b012b012ae15471547,0x3dd073a12bc0739073912bb12ba12ba12b912b912b812b812b812b812b712b7,0xfb1154c154c154b154a154a1549154915490fac1548073e073d073d073b073b,0x15510fb70fb70fb60fb60fb61550154f154f154f154e154e154e154e154d0fb2,0x1557155715561555155515551554155415541554155315521552155215511551,0x155d155d155c155b155b155b155a155a15591559155815581557155715571557,0x156415641563156215621562156215611561156015601560155f155f155e155e,0x156e156e156e156d156c156b156a156915691568156815671567156615651565,0x1575157515740fdc157315730fd91572157115710fd60fd615701570156f156f,0x157a0fe80fe815790fe615780fe50fe515770fe30fe20fe00fe0157615760fde,0xff60ff50ff40ff30ff20ff10ff00fef0fee0fed0fed0fec0feb0feb157b0fe9,0x100310021002100110000fff0fff0ffe0ffd0ffc0ffb0ffa0ff90ff80ff80ff7,0x101210111010100f100e100d100c100b100a1009100910081007100610051004,0x101f101e101d101d101c101b101b101a1019157c101710161015101410131013,0x102d102c102b10291029157e10271027157d1025102510241023102210211020,0x1584158315831037103715821581103415801032103210301030157f157f102e,0x158c158b158a158915891588158815871587103f103e1586103c103c103b1585,0x159415941593159315931592159115901590158f158f158e158e158d158d1045,0x159c159c159b159a159a15991599159915991598159715961596159515951595,0x15a515a415a315a315a315a215a115a015a0159f159f159f159f159e159d159d,0x15aa15aa15a915a915a91063106315a815a715a715a615a615a615a515a515a5,0x106b106b15ad15ad15ac15ac15ac15ab15ab15ab106710671067106715aa15aa,0x15b315b215b210701070107015b115b015b015af15af15ae15ae15ae106b106b,0x15b915b915b915b815b815b815b715b715b615b615b515b415b415b415b315b3,0x15c315c215c115c115c015c015c015bf15be15be15bd15bc15bc15bc15bb15ba,0x15cd15cd15cc15cb15ca15ca15c915c815c815c715c615c615c515c515c415c3,0x15d815d715d615d615d515d415d315d215d115d015d015d015cf15cf15ce15ce,0x15e515e415e315e215e215e115e015df15de15de15dd15dc15db15da15d915d9,0x15ef10ac10ab15ee15ed15ed15ec15ec15eb15ea15ea15e915e815e715e615e6,0x10b910b810b715f715f610b410b415f515f415f415f310b015f215f115f115f0,0xc770c7710c410c410c310c210c110c015f910be10be15f810bc10bc10bb10b9]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((448:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((384:ℝ)*(Real.pi/2048)) ((448:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((475:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
  · have hR0_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((475:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((480:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((480:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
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
    · have hR1_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((480:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((480:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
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
