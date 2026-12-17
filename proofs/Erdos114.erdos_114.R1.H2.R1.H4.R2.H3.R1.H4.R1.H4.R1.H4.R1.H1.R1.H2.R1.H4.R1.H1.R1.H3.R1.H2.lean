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
  | 0 => #[0x3f2200,0x402200,0xe000e402301,0x380038412301,0x390039412302,0x3e003e412303,0x510050422303,0x560055422304,0x680067432305,0x6e006c432306,0x7e007c442307,0x830081442308,0x8d008a452308,0x92008f452409,0x98009445240a,0xa0009d46240a,0xa500a146240b,0xad00a947240b,0xb200ae47240c,0xbf00b948240d,0xc400be48240e,0xd000c949240f,0xd500cd492410,0xdc00d34a2410,0xe100d84a2411,0xec00e24b2512,0xf700eb4c2413,0xf700ec4c2513,0x10200f54d2514,0x10700f94d2515,0x11101024e2516,0x11701064e2517,0x121010f4f2518,0x12b0117502519,0x135011f51251a,0x13a012351251b,0x13f012852261b,0x144012c52261c,0x14e013453261d,0x153013853261e,0x157013b54261e,0x161014255261f,0x1660146552620,0x16f014c562621,0x1780153572622,0x1790155572722,0x182015b582723,0x188015f582724,0x18b0161592724,0x19401675a2725,0x19a016a5a2726,0x1a201705b2727,0x1ab01755c2728,0x1b101785c2729,0x1b4017a5d2729,0x1b5017d5d2829,0x1bb01805d282a,0x1c201825e272b,0x1c301855e282b,0x1cc01895f282c,0x1d1018c5f282d,0x1d4018e60282d,0x1dd019261282e,0x1e2019461282f]
  | 1 => #[0x1e5019662282f,0x1eb0197622830,0x1ef019d632930,0x1f4019f632931,0x1fd01a2642932,0x20501a5652933,0x20b01a7652934,0x20d01a8662934,0x21301a9662935,0x21d01b1672a36,0x21b01ac672936,0x22301b2672a37,0x22501b3682a37,0x22b01b4682a38,0x22d01b5692a38,0x23301b6692a39,0x23b01b86a2a3a,0x23d01bd6a2b3a,0x24201be6a2b3b,0x24b01c06b2b3c,0x25001c06b2b3d,0x25801c76b2c3e,0x25a01c76c2c3e,0x25e01c76b2c3f,0x26001cd6b2d3f,0x25e01cc6a2d3f,0x25c01cc692d3f,0x25901cb682d3f,0x25501cf682e3e,0x25301ce672e3e,0x25101cd662e3e,0x24b01cc662e3d,0x24901cb652e3d,0x24001c8642e3c,0x24201cd642f3c,0x24001cc632f3c,0x23901ca632f3b,0x23701c9622f3b,0x22f01c5612f3a,0x22601c2602f39,0x22301c05f2f39,0x21d01be5f2f38,0x21c01c05e3038,0x21601be5e3037,0x21401bc5d3037,0x20d01b95d3036,0x20b01b75c3036,0x20201b35b3035,0x1ff01b15a3035,0x1f901ae5a3034,0x1f001a9593033,0x1e701a3583032,0x1e801a6583132,0x1df01a0573131,0x1db019b563031,0x1d6019a563130,0x1d30198553130,0x1cc019455312f,0x1c3018e54312e,0x1b9018753312d,0x1b3018353312c,0x1b0018052312c,0x1a9017c52312b,0x1a6017951312b]
  | 2 => #[0x1a0017551312a,0x196016e503129,0x197016f503229,0x18d01684f3228,0x18301604e3227,0x17d015b4e3226,0x17901584d3226,0x17301534d3225,0x16c014e4d3224,0x168014b4c3224,0x16201464c3223,0x15e01424b3223,0x157013d4b3222,0x14d01344a3221,0x146012f4a3220,0x13c012749331f,0x130011c48321e,0x131011d48331e,0x12a011848331d,0x124011248331c,0x118010847331b,0x111010347331a,0x10d00fe46331a,0x10600f8463319,0xff00f2463318,0xf300e7453317,0xec00e1453316,0xdf00d5443315,0xd800cf443314,0xd100c9443313,0xcb00c3433413,0xc400bc433412,0xbc00b5433311,0xbc00b6433411,0xb500af433410,0xa600a142340f,0x9f009a42340e,0x97009342340d,0x86008341340c,0x7e007b41340b,0x76007341340a,0x6e006c413409,0x580056403408,0x4f004d403407,0x450044403406,0x3c003b403505,0x310031403404,0x270026403503,0x1b001b403502,0xf000f403501,0x403500,0x3f3500,0x3f3501,0x3f3502,0x3f3503,0x3f3504,0x1900183f3505,0x2b002a3f3506,0x3a00383f3507,0x4600443f3508,0x4600453f3608,0x52004f3f3609,0x6b006940360a,0x74007140360b]
  | 3 => #[0x7d007940360c,0x85008140360d,0x8e008940360e,0x96009140360f,0x9f0099403610,0xa700a1413610,0xaf00a8413611,0xb700b0413612,0xbf00b7413613,0xc600be413614,0xce00c5413615,0xd500cb423615,0xdc00d2423616,0xe400d9423617,0xf100e5433618,0xf100e6433718,0xf900ec433719,0x10000f343371a,0x10d00fe44371b,0x114010444371c,0x11b010a44371d,0x120010f45371d,0x127011545371e,0x12e011b45371f,0x133011f46371f,0x13a0125463720,0x141012b463721,0x14c0134473722,0x153013a473723,0x157013e483723,0x15e0143483724,0x169014d493725,0x1700152493726,0x17301554a3726,0x17b015c4a3827,0x18201614a3828,0x18501634b3728,0x18d016a4b3829,0x190016d4c3829,0x19701724c382a,0x1a1017a4d382b,0x1a8017f4d382c,0x1ab01824e382c,0x1b201874e382d,0x1b5018a4f382d,0x1bc018e4f382e,0x1bf019150382e,0x1c6019650382f,0x1cd019a503830,0x1d0019d513830,0x1d901a4523831,0x1e301ab533832,0x1ea01af533833,0x1ed01b1543833,0x1f301b5543834,0x1f701ba553934,0x1fe01be553935,0x20001be563835,0x20101c0563935,0x20a01c6573936,0x20d01c8583936,0x21401cc583937,0x21d01d2593938,0x22001d45a3938]
  | 4 => #[0x22601d75a3939,0x22901d95b3939,0x23201df5c393a,0x23b01e45d393b,0x23e01e55e393b,0x24701ea5f393c,0x24901ec60393c,0x25001ef60393d,0x25201f061393d,0x25301f3613a3d,0x25401f262393d,0x25601f5623a3d,0x25c01f8623a3e,0x25f01f9633a3e,0x26101fb643a3e,0x26a01ff653a3f,0x26c0200663a3f,0x26e0201673a3f,0x2700203683a3f,0x2720204693a3f,0x26c0202693a3e,0x26d0205693b3e,0x2670203693b3d,0x2600200693b3c,0x25a01fd693b3b,0x25301fb693b3a,0x25101f9683b3a,0x24b01f6683b39,0x24401f3683b38,0x24201f2673b38,0x23c01ee673b37,0x23501eb673b36,0x23301e9663b36,0x22c01e6663b35,0x22301e1653b34,0x21d01dd653b33,0x21b01db643b33,0x21401d8643b32,0x20b01d2633b31,0x20501ce633b30,0x20201cc623b30,0x1fc01c8623b2f,0x1fd01ca623c2f,0x1f401c4613c2e,0x1ed01be613b2d,0x1eb01bd603c2d,0x1e501b9603c2c,0x1db01b15f3b2b,0x1dc01b25f3c2b,0x1d301ac5e3c2a,0x1cc01a75e3c29,0x1c901a55d3c29,0x1c301a05d3c28,0x1ba01995c3c27,0x1b401945c3c26,0x1b101925b3c26,0x1a7018a5a3c25,0x1a101855a3c24,0x19e0182593c24,0x198017e593c23,0x18e0176583c22,0x1880171583c21,0x185016e573c21,0x17f0169573c20]
  | 5 => #[0x17b0166563c20,0x1750161563c1f,0x16b0158553c1e,0x1610150543c1d,0x1580147533c1c,0x1510142533c1b,0x1470139523c1a,0x13d0130513c19,0x137012b513c18,0x1330127503c18,0x129011d4f3c17,0x12201184f3c16,0x118010f4e3c15,0x11201094e3c14,0x10d01054d3c14,0x10700ff4d3c13,0xfc00f54c3c12,0xf100ea4b3c11,0xe500df4a3c10,0xdf00da4a3c0f,0xd900d4493c0f,0xd300ce493c0e,0xc600c3483c0d,0xc000bd483c0c,0xb400b1473c0b,0xae00ab473c0a,0xa600a4463c0a,0xa0009e463c09,0x920090453c08,0x820081443c07,0x7c007b443c06,0x710070433c06,0x6b006b433c05,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c02,0x3d3c03,0x3c3c04,0x3c3c05,0x3b3c05,0x3b3c06,0x3a3c07,0x3a3c08,0x393c09,0x393c0a,0x383c0b,0x383c0c,0x373c0d,0x30002373c0e,0xa0007363c0f,0x11000c363c10,0x170010353c11,0x1d0015353c12,0x2f0029353c13,0x31002a343c14,0x4b0044343c15,0x4d0045333c16,0x610058333c17]
  | 6 => #[0x720068333c18,0x810077333c19,0x75006b323c19,0x840079323c1a,0x920086323c1b,0x9f0092323c1c,0x960089313c1c,0xa30095313c1d,0xaf00a0313c1e,0xbb00ab313c1f,0xc700b6313c20,0xcb00b9303c21,0xd600c3303c22,0xe100cd303c23,0xeb00d6303c24,0xf600df303c25,0x10000e8303c26,0x10a00f1303c27,0x11400f9303c28,0x11d0102303c29,0x127010a303c2a,0x1300112303c2b,0x13a011a303c2c,0x1480126313c2d,0x151012d313c2e,0x15a0134313c2f,0x163013c313c30,0x16c0143313c31,0x1700147323c31,0x179014e323c32,0x1820154323c33,0x1860158333c33,0x18e015f333c34,0x1970165333c35,0x19b0169343c35,0x1a3016f343c36,0x1af0178353c37,0x1b8017e353c38,0x1bb0182363c38,0x1c40187363c39,0x1c7018b373c39,0x1cf0190373c3a,0x1d30193383c3a,0x1db0199383c3b,0x1de019c393c3b,0x1e601a1393c3c,0x1ea01a43a3c3c,0x1e801a13a3b3c,0x1ed01a73b3c3c,0x1f301a93b3b3d,0x1f601ac3c3b3d,0x1f801ae3c3c3d,0x1fa01af3d3b3d,0x20101b33d3b3e,0x20501b63e3b3e,0x20801b83f3b3e,0x20b01bb403b3e,0x21201c0403b3f,0x21501c2413b3f,0x21801c4423b3f,0x21a01c6433b3f,0x21d01c8443b3f,0x21f01ca453b3f,0x22201cc463b3f]
  | 7 => #[0x22501ce473b3f,0x22701d0483b3f,0x22a01d2493b3f,0x22201ce493b3e,0x22501d04a3b3e,0x22701d24b3b3e,0x22a01d44c3b3e,0x22201d04c3b3d,0x22501d24d3b3d,0x21e01ce4d3b3c,0x21f01cd4e3a3c,0x22001d04e3b3c,0x22101cf4f3a3c,0x21a01cc4f3a3b,0x21d01ce503a3b,0x21501ca503a3a,0x21801cc513a3a,0x21101c8513a39,0x20a01c4513a38,0x20c01c6523a38,0x20501c2523a37,0x1fe01be523a36,0x20101c0533a36,0x1fa01bc533a35,0x1f301b7533a34,0x1ec01b3533a33,0x1ef01b6543a33,0x1e801b1543a32,0x1e201ad543a31,0x1db01a8543a30,0x1d401a4543a2f,0x1d301a254392f,0x1cd019f543a2e,0x1cc019e54392e,0x1c6019954392d,0x1bf019554392c,0x1b8019054392b,0x1b2018b54392a,0x1ab0187543929,0x1a50182543928,0x1a1017f533928,0x19b017a533927,0x1940176533926,0x18e0171533925,0x188016c533924,0x17e0164523923,0x177015f523922,0x171015a523921,0x1670151513920,0x161014c51391f,0x15a014651381e,0x15a014751391e,0x150013e50391d,0x149013850381c,0x143013350381b,0x139012a4f381a,0x13301254f3819,0x12e01214e3819,0x128011c4e3818,0x12201174e3817,0x117010d4d3816,0x11101084d3815,0x10c01034c3815,0x10600fd4c3814]
  | 8 => #[0xfb00f34b3813,0xf500ee4b3812,0xea00e34a3811,0xe400de4a3810,0xde00d84a380f,0xd800d249380f,0xd200cd49380e,0xc500c148380d,0xbf00bc48370c,0xb900b547380c,0xb300b047380b,0xa500a246370a,0x9f009d463709,0x91008f453708,0x8b008a453707,0x810080443707,0x7c007b443706,0x6b006a433705,0x650065433704,0x520052423703,0x3a003a413702,0x380038413701,0xf000f403701,0x403700,0x3f3700,0x3e3700,0x3e3701,0x3d3702,0x3c3703,0x3c3704,0x3b3704,0x3b3605,0x3a3606,0x3a3607,0x393607,0x393608,0x383608,0x383609,0x37360a,0x36360b,0x36360c,0x35360d,0x34360e,0x34360f,0x33360f,0x333610,0x323611,0x313612,0x303613,0x303614,0x500042f3615,0x2f3515,0x300022e3516,0x800052e3517,0x800052d3517,0xc00082c3518,0x11000b2c3519,0x15000e2b351a,0x1900102a351b,0x1c00132a351c,0x1c001329351c,0x20001529351d,0x24001828351e,0x28001b27351f]
  | 9 => #[0x4c003c273520,0x350026263520,0x540043263521,0x3b002b253421,0x5c004a253522,0x72005f253523,0x60004d243423,0x760061243424,0x680054233424,0x7c0067233425,0x6f005a223425,0x83006d223426,0x8a0072213427,0x9b0082213428,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb200931d332c,0xc300a31d342d,0xc700a51c332e,0xd400b11c332f,0xcd00aa1b332f,0xdb00b61b3330,0xe800c11b3331,0xe100ba1a3331,0xee00c51a3332,0xfa00d01a3333,0xf400ca193333,0x10000d4193334,0x10a00db193235,0x10c00de193335,0x11200e2183336,0x11000df183236,0x11b00e9183237,0x12700f2183238,0x13200fb183239,0x13800ff17323a,0x13d010418323a,0x148010c18323b,0x143010717323b,0x145010918313b,0x150011118313c,0x15a011918313d,0x169012419313e,0x167012119303e,0x16b01251a303e,0x175012c1a303f,0x17901301b303f,0x17e01331c303f,0x18201371d303f,0x18401371e2f3f,0x188013b1f2f3f,0x18c013e202f3f,0x187013c212f3e,0x18b013f222f3e,0x18c013f232e3e,0x187013d242e3d,0x18b0140252e3d,0x186013e262e3c,0x18a0141272e3c,0x186013f282e3b]
  | 10 => #[0x187013f292d3b,0x17f0139292d3a,0x183013d2a2d3a,0x17e013b2b2d39,0x182013e2c2d39,0x17a01382c2d38,0x17e013c2d2d38,0x17501362d2d37,0x179013a2e2d37,0x17501382f2d36,0x17301352f2c36,0x1770138302c36,0x16f0133302c35,0x16b0131312c34,0x167012f322c33,0x16b0133332c33,0x163012d332c32,0x15f012b342c31,0x15b0129352c30,0x1510121352b2f,0x1560125362b2f,0x14e011f362b2e,0x1520123372b2e,0x14a011d372b2d,0x147011c382b2c,0x144011a392b2b,0x13c0115392b2a,0x13901133a2b29,0x131010d3a2b28,0x13401103b2a28,0x12d010a3b2a27,0x12501043b2a26,0x12a01093c2a26,0x12201033c2a25,0x11a00fd3c2a24,0x12001023d2a24,0x11800fc3d2a23,0x11000f63d2a22,0x10e00f53e2a21,0x10d00f33e2921,0x10700ef3e2a20,0xfe00e73e291f,0x10400ed3f291f,0xfc00e73f291e,0xf500e03f291d,0xed00da3f291c,0xf300e040291c,0xec00da40291b,0xe400d440291a,0xdd00ce402919,0xd500c7402918,0xce00c1402917,0xd300c6412817,0xcc00bf412816,0xc500b9412815,0xbd00b3412814,0xb600ac412813,0xae00a6412812,0xa7009f412811,0x9f0098412810,0x97009141270f,0x98009241280f,0x90008b41280e,0x88008341270d]
  | 11 => #[0x81007c41270c,0x79007541270b,0x71006e41270a,0x6a0067412709,0x620060412708,0x5b0059412707,0x530052412706,0x4c004b412705,0x450044412604,0x2f002e402604,0x250024402603,0x1a001a402602,0xe000e402601,0x402600,0x3f2600,0x3f2601,0x3e2502,0x3e2503,0x3e2504,0x3d2504,0x3d2505,0x3d2506,0x3d2507,0x3c2507,0x3c2508,0x3c2509,0x3b250a,0x3b240a,0x3b250b,0x3b250c,0x3a240c,0x3a240d,0x3a240e,0x39240e,0x39240f,0x38240f,0x382410,0x1b0014382411,0xe0008372412,0x34002c372413,0x310028362414,0x2b0021352315,0x440038352316,0x430037342317,0x430036332318,0x570048332319,0x430036322319,0x58004832231a,0x59004931231b,0x6a005831231c,0x58004730221c,0x69005630221d,0x6b00572f221e,0x7b00652f221f,0x6e00592e221f,0x7d00672e2220,0x8000682d2221,0x83006a2c2222,0x86006c2b2223,0x8300682b2123,0x86006b2a2124,0x9400772a2125,0x8a006d292125,0x980079292126]
  | 12 => #[0x9c007b282127,0x910072272127,0x9f007d272128,0xa30080262129,0x9a0077252129,0xa4007e25202a,0xa8008124202b,0xac008423202c,0xb1008622202d,0xbe009122202e,0xb5008921202e,0xc2009321202f,0xba008c20202f,0xb60087201f2f,0xbb008a1f1f30,0xc700941f1f31,0xbf008d1e1f31,0xcc00971e1f32,0xc400901d1f32,0xc900931c1f33,0xce00961b1f34,0xc900911b1e34,0xce00941a1e35,0xd30097191e36,0xd9009a181e37,0xd10093171e37,0xde009c171e38,0xd60096161e38,0xde009a161d39,0xd70094151d39,0xe3009d151d3a,0xdc0097141d3a,0xe900a0141d3b,0xe2009a131d3b,0xe7009d121d3c,0xe20097121c3c,0xdb0091111c3c,0xe7009a111c3d,0xe00094101c3d,0xed009d101c3e,0xe70096101b3e,0xf3009f101b3f,0xed0098101a3f,0xe7009110193f,0xdb008910193e,0xd5008210183e,0xc8007910183d,0xcf007f11183d,0xc2007611183c,0xc3007512173c,0xb6006c12173b,0xbe007313173b,0xb0006913173a,0xa9006113163a,0xab0066141739,0xa3005e141639,0x940053141638,0x9e005c151638,0x8e0050151637,0x990059161637,0x89004d161636,0x800045161536,0x8b004e171536,0x7a0041171535]
  | 13 => #[0x86004b181535,0x74003e181534,0x810048191534,0x6f003a191533,0x7c00451a1533,0x6900371a1532,0x7700421b1532,0x59002a1b1431,0x6800371c1431,0x5200271c1430,0x6300341d1430,0x4c00231d142f,0x5e00311e142f,0x46001f1e142e,0x40001b1f142d,0x39001720142c,0x27000c20132c,0x43001e21132c,0x1e000721132b,0x11000222132a,0x231329,0x241328,0x241228,0x251327,0x251226,0x261226,0x261225,0x271225,0x271224,0x281224,0x281223,0x291222,0x2a1121,0x2b1120,0x2b111f,0x2c111f,0x2c111e,0x2d111e,0x2d111d,0x2e111c,0x2f111b,0x2f111a,0x2f101a,0x301019,0x311018,0x311017,0x321017,0x321016,0x331015,0x330f15,0x341014,0x350f13,0x350f12,0x360f11,0x360f10,0x370f10,0x370f0f,0x380f0e,0x380f0d,0x380e0d,0x390e0c,0x3a0e0b,0x3a0e0a,0x3b0e09]
  | 14 => #[0x3b0e08,0x3c0e07,0x3c0e06,0x3c0e05,0x3d0d05,0x3d0d04,0x3d0d03,0x3e0d03,0x3e0d02,0x3e0d01,0x3f0d01,0x3f0d00,0x3f0c00,0x400d00,0xc000c400c01,0x150015400c02,0x3b003a410c03,0x40003e410c04,0x450043410c05,0x4a0047410c06,0x5a0057420c06,0x5e0059420b07,0x63005d420b08,0x680060420b09,0x6d0064420b0a,0x7d0072430b0b,0x820075430b0c,0x870077430b0d,0x8c007a430b0e,0x91007d430b0f,0x8f0079430a0f,0x94007b430a10,0x99007d430a11,0x9e007e430a12,0xa30080430a13,0xa80081430a14,0xa60079430914,0xad0083430a15,0xb30084430a16,0xb0007b430916,0xb5007b430917,0xba007c430918,0xbf007c430919,0xc4007c43091a,0xc9007d43091b,0xca007143081c,0xcf007143081d,0xd4007143081e,0xd3007042081f,0xd80070420820,0xd70063420721,0xdc0070420821,0xe10070420822,0xdb0063410723,0xe00063410724,0xe50063410725,0xe90063410726,0xe40063400726,0xe90063400727,0xe20056400627,0xe60056400628,0xe500553f0629,0xe900563f062a,0xe800553e062b]
  | 15 => #[0xed00553e062c,0xec00553d062d,0xe200473d052d,0xe000473c052e,0xe500473c052f,0xdf00463b052f,0xe400473b0530,0xe200463a0531,0xd400383a0431,0xd900393a0432,0xd30038390432,0xd70038390433,0xd10037380433,0xd60038380434,0xd00037370434,0xd50037370435,0xcf0036360435,0xbf0028360336,0xbd0028350337,0xb70027340337,0xbb0027340338,0xb50026330338,0x970018330238,0xb30025320339,0x8c0015310239,0x91001631023a,0x8a001530023a,0x8f001530023b,0x8700142f023b,0x7f00122e023b,0x4400042e013c,0x3500022d013c,0x1d00002c013c,0x2c00022c013d,0x300002b013d,0x2b003d,0x2a013e,0x2a003e,0x29003e,0x28003e,0x27003f,0x26003f,0x25003f,0x24003f,0x23003f,0x22003f,0x21003f,0x20003f,0x1f003e,0x1e003e,0x1e003d,0x1d003d,0x1d003c,0x1c003c,0x1c003b,0x1c003a,0x1c0039,0x1c0038,0x1b0038,0x1c0037,0x1c0036,0x1c0035,0x1c0034,0x1c0033]
  | 16 => #[0x1d0033,0x1d0032,0x1d0031,0x1d0030,0x1e0130,0x1e012f,0x1e002e,0x1e012e,0x1f012d,0x1f012c,0x20012b,0x20022a,0x210229,0x210228,0x220228,0x220227,0x220226,0x230326,0x230325,0x240224,0x240324,0x240323,0x250323,0x250322,0x260321,0x260320,0x270320,0x27041f,0x28041f,0x28041e,0x29041d,0x29041c,0x2a041c,0x2a041b,0x2b041a,0x2c0419,0x2c0418,0x2c0518,0x2d0517,0x2e0517,0x2e0516,0x2e0515,0x2f0515,0x300514,0x300513,0x300613,0x310612,0x320611,0x320610,0x33060f,0x34060f,0x34060e,0x34060d,0x35060d,0x36060c,0x36060b,0x36070b,0x37070a,0x380709,0x380708,0x390707,0x3a0707,0x3a0706,0x3a0705]
  | 17 => #[0x3b0805,0x3c0804,0x3c0703,0x3c0803,0x3d0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0xb000b400801,0x380038410901,0x380038410902,0x4f004f420903,0x51004f420904,0x630061430905,0x700070440905,0x720070440906,0x81007d450a07,0x8e0089460a08,0x900089460909,0x910089460a09,0x9d0094470a0a,0xa10094470a0b,0xa8009e480a0b,0xac009e480a0c,0xb700a8490a0d,0xba00a8490a0e,0xc100b14a0a0e,0xc600b14a0b0f,0xd000b94b0b10,0xd400b94b0b11,0xda00c24c0b11,0xdd00c24c0b12,0xe700ca4d0b13,0xea00ca4d0b14,0xf400d14e0b15,0xf700d14e0b16,0xfe00d94f0c16,0x10200d94f0c17,0x10b00e0500c18,0x10f00e0500c19,0x11700e7510c1a,0x11b00e7510c1b,0x12600ed520d1c,0x12a00ed520d1d,0x12b00ed520c1e,0x13200f4530d1e,0x13600f4530d1f,0x13e00fa540d20,0x14200fa540d21,0x14a0100550d22,0x1510100550e23,0x1550100550e24,0x1580106560e24,0x15d0106560e25,0x1610106560e26,0x1650106560e27,0x168010c570e27,0x16c010c570e28,0x171010c570e29,0x174010c570f29,0x178010c570f2a,0x17b0112580f2a,0x1800112580f2b]
  | 18 => #[0x1840112580f2c,0x1880112580f2d,0x190011258102e,0x1910112580f2f,0x194011258102f,0x19c0118591030,0x1980112581030,0x1a00118591031,0x1a40118591032,0x1a80118591132,0x1ac0118591133,0x1ae0112581134,0x1b50118591135,0x1b20112581135,0x1b70112581136,0x1bb0112581137,0x1bf0112581237,0x1c40112581238,0x1c1010c571238,0x1c6010c571239,0x1ce010c57133a,0x1c8010656123a,0x1cc010656133a,0x1d0010656133b,0x1ce010055133b,0x1d3010055133c,0x1d400ff54143c,0x1d900ff54143d,0x1d600ff53143d,0x1db00ff53143e,0x1d900ff52143e,0x1d600ff51143e,0x1da010a51153e,0x1d8010950153e,0x1dd010950153f,0x1da01094f153f,0x1d701094e153f,0x1d901134d163f,0x1d601134c163f,0x1d401124b163f,0x1d5011b4a173f,0x1ce011249163f,0x1d2011b49173f,0x1ca011a48173e,0x1c7011a47173e,0x1c4011946173e,0x1c8012246183e,0x1c5012145183e,0x1bf012045183d,0x1bc011f44183d,0x1b9011e43183d,0x1b3011d43183c,0x1b0011c42183c,0x1b4012442193c,0x1b1012341193c,0x1ab012141193b,0x1a7012040193b,0x19e011d3f193a,0x19401193e1939,0x19701203e1a39,0x18d011c3d1a38,0x189011a3c1a38,0x18201173c1a37,0x17e01153b1a37]
  | 19 => #[0x17801133b1a36,0x16d010d3a1a35,0x17001133a1b35,0x16901103a1b34,0x165010d391b34,0x15e0109391b33,0x1520103381b32,0x14b00ff381b31,0x13f00f8371b30,0x14200fc371c30,0x13a00f8371c2f,0x12e00ef361c2e,0x12600eb361c2d,0x11f00e6361c2c,0x11200dc351c2b,0x11400e0351d2b,0x10c00db351d2a,0x10400d5351d29,0xfc00cf351d28,0xf400c9351d27,0xed00c4341d27,0xe500bd341d26,0xdc00b7341d25,0xd300b0341d24,0xd500b3341e24,0xcc00ac341e23,0xc300a4341e22,0xb9009d341e21,0xaf0095341e20,0xa5008c341e1f,0x9b0083341e1e,0x92007c341f1d,0x9c0086351f1d,0x91007c351f1c,0x850072351f1b,0x790068351f1a,0x6c005c351f19,0x5d004f351f18,0x5e0050361f17,0x4e0041361f16,0x500044362016,0x3d0032362015,0x220019362014,0x362013,0x372012,0x372011,0x372010,0x382010,0x38200f,0x38200e,0x38210e,0x39210d,0x39210c,0x39210b,0x3a210a,0x3a2109,0x3a2108,0x3b2108,0x3b2107,0x3b2106,0x3c2206,0x3c2205,0x3d2204,0x3d2203]
  | 20 => #[0x3e2202,0x3e2201,0xcb00c449240e,0xe700dd4b2411,0xf200e84c2512,0x11c010b4f2517,0x1260113502518,0x12f011b512519,0x13e012752251b,0x149013053261c,0x152013754261d,0x15b013f55261e,0x16a0149562620,0x1730150572621,0x17d0158582722,0x19d016d5b2726,0x1a601735c2727,0x1be01825e282a,0x1c601875f282b,0x1d7019061282d,0x1ed0199632830,0x21501ab672935,0x23901b7692a3a,0x24801bf6a2b3c,0x25c01c76a2c3f,0x25701ca672d3f,0x24f01cc652e3e,0x24601ca642e3d,0x24401c9632e3d,0x23e01c7632e3c,0x23d01ca622f3c,0x23501c7612f3b,0x23201c6602f3b,0x22c01c4602f3a,0x22a01c25f2f3a,0x22101bf5e2f39,0x21f01bd5d2f39,0x21801bb5d2f38,0x21a01be5d3038,0x21701bd5c3038,0x21101ba5c3037,0x20e01b85b3037,0x20801b55b3036,0x20501b45a3036,0x1fc01af593035,0x1f301aa583034,0x1ed01a6583033,0x1ea01a4573033,0x1e401a1573032,0x1e1019f563032,0x1e201a1563132,0x1d9019b553131,0x1d80199553031,0x1d00195543130,0x1c6018f53312f,0x1c0018b53312e,0x1bd018852312e,0x1b6018452312d,0x1b3018251312d,0x1ad017d51312c,0x1aa017b50312c,0x1a3017650312b,0x199016f4f312a,0x18f01684e3129]
  | 21 => #[0x19001694e3229,0x18a01654e3228,0x18601624d3228,0x180015d4d3227,0x17601554c3226,0x16b014c4b3225,0x16501474b3224,0x15a013f4a3223,0x153013a4a3222,0x1500136493222,0x1490131493221,0x142012b493220,0x13e0127483220,0x138012348331f,0x12c011847321e,0x12d011947331e,0x126011447331d,0x11a010946331c,0x114010446331b,0x10800f945331a,0x10100f3453319,0xfa00ed453318,0xed00e2443317,0xe600db443316,0xd900cf433315,0xd200c9433314,0xca00c2433313,0xbd00b6423412,0xb500ae423311,0xb500af423411,0xae00a8423410,0x9e009941340f,0x96009141340e,0x8e008a41340d,0x6a006840340a,0x61005f403409,0x450044403506,0x4f004e403507,0x580057403508,0x590057403608,0x620060403609,0x8f008b41360d,0x97009241360e,0x9f009a41360f,0xbe00b7423612,0xc500be423613,0xcd00c4423614,0xdb00d1433615,0xe200d8433616,0xe900de433617,0xf600ea443618,0xf700eb443718,0xfe00f1443719,0x10500f844371a,0x10a00fd45371a,0x112010345371b,0x119010945371c,0x124011346371d,0x12c011946371e,0x137012347371f,0x13e0129473720,0x1490133483721,0x1500138483722,0x15b0142493723]
  | 22 => #[0x1620147493724,0x166014b4a3724,0x16c01504a3725,0x17701594b3726,0x18201634c3827,0x18901684c3828,0x18801664c3728,0x19301704d3829,0x19e01784e382a,0x1a4017d4e382b,0x1a801804f382b,0x1ae01854f382c,0x1b8018c50382d,0x1c2019451382e,0x1cc019b52382f,0x1d3019f523830,0x1d601a2533830,0x1dc01a6533831,0x1df01a9543831,0x1e601ad543832,0x1e901b0553832,0x1ef01b4553833,0x1f201b6563833,0x1f901ba563834,0x1fd01be573934,0x20401c2573935,0x20501c2583835,0x20601c5583935,0x21001cb593936,0x21901d05a3937,0x22201d65b3938,0x22b01db5c3939,0x22e01dd5d3939,0x23401e05d393a,0x23701e25e393a,0x24001e75f393b,0x24201e960393b,0x24b01ed61393c,0x25801f6633a3d,0x25601f363393d,0x26301fc653a3e,0x26501fe663a3e,0x27502056a3a3f,0x26e02036a3a3e,0x27002066a3b3e,0x26902046a3b3d,0x26302026a3b3c,0x25c01ff6a3b3b,0x24d01f8693b39,0x22f01e8673b35,0x22601e3663b34,0x1ea01bb603b2d,0x1c0019d5c3c28,0x194017b583c23,0x171015d553c1f,0x14e013e523c1b,0x11e01144e3c16,0x10200fa4c3c13,0xf700f04b3c12,0xba00b6473c0c,0x3b3c07,0x3a3c09,0x393c0b,0x383c0d]
  | 23 => #[0xa0007373c0f,0x170010363c11,0x2f0029363c12,0x490042353c14,0x5f0056343c16,0x6f0066343c17,0x7e0075343c18,0x8f0084333c1a,0x9c0090333c1b,0xa9009b333c1c,0xac009e323c1d,0xb800a9323c1e,0xc300b3323c1f,0xce00bd323c20,0xd900c7323c21,0xe300d0323c22,0xee00d9323c23,0xf200dc313c24,0xf800e2323c24,0xfc00e5313c25,0x10600ee313c26,0x10c00f3323c26,0x11000f6313c27,0x11500fc323c27,0x11f0104323c28,0x128010c323c29,0x1310114323c2a,0x13a011b323c2b,0x1440123323c2c,0x14d012a323c2d,0x15a0136333c2e,0x163013d333c2f,0x16c0144333c30,0x174014b333c31,0x179014f343c31,0x1810155343c32,0x18a015c343c33,0x18e015f353c33,0x1960166353c34,0x19f016c353c35,0x1a20170363c35,0x1ab0176363c36,0x1ae0179373c36,0x1b7017f373c37,0x1ba0182383c37,0x1c20188383c38,0x1ce0191393c39,0x1da01993a3c3a,0x1e501a13b3c3b,0x1e801a43c3c3b,0x1f001a93c3c3c,0x1f301ac3d3c3c,0x1f201aa3d3b3c,0x1f601af3e3c3c,0x1fd01b13e3b3d,0x1fe01b43e3c3d,0x20101b63f3c3d,0x20001b43f3b3d,0x20301b6403b3d,0x20d01bd413b3e,0x21001bf423b3e,0x21301c2433b3e,0x22c01d44a3b3f,0x22f01d64b3b3f]
  | 24 => #[0x22c01d64d3b3e,0x22f01d84e3b3e,0x22701d44e3b3d,0x22a01d64f3b3d,0x22501d4503b3c,0x22401d1503a3c,0x22801d6513b3c,0x22601d3513a3c,0x21f01d0513a3b,0x22201d2523a3b,0x21b01ce523a3a,0x21d01d0533a3a,0x21601cc533a39,0x21201ca543a38,0x20b01c6543a37,0x20401c2543a36,0x20601c4553a36,0x20001c0553a35,0x1f901bc553a34,0x1f201b8553a33,0x1eb01b4553a32,0x1ee01b6563a32,0x1e701b2563a31,0x1e001ae563a30,0x1da01a9563a2f,0x1d901a756392f,0x1d301a5563a2e,0x1d201a356392e,0x1cb019f56392d,0x1c5019a56392c,0x1c2019755392c,0x1bb019355392b,0x1b5018e55392a,0x1ae018a553929,0x1a80185553928,0x1a10180553927,0x19e017d543927,0x1980179543926,0x1910174543925,0x18b016f543924,0x1810167533923,0x17b0162533922,0x175015d533921,0x16b0155523920,0x164015052391f,0x15d014a52381e,0x154014251391d,0x14d013c51381c,0x13d012e50381a,0x12d01204f3818,0x11c01114e3816,0x10b01024d3814,0x10000f84c3813,0xef00e94b3811,0xc000bc48380c,0xad00aa47370a,0x760076443705,0xba009b1e332c,0xcb00ab1e342d,0xce00ac1d332e,0xdc00b81d332f,0xe200bc1c3330,0xf400cc1b3332,0x10000d61b3333]
  | 25 => #[0x10600da1a3334,0x11000e11a3235,0x11200e41a3335,0x11e00ed1a3336,0x11600e5193236,0x12100ee193237,0x12c00f7193238,0x1370100193239,0x142010819323a,0x14d011019323b,0x14a010d19313b,0x155011519313c,0x16401211a313d,0x16e01281a313e,0x172012c1b313e,0x17001291b303e,0x174012d1c303e,0x186013b1e303f,0x18a013e1f303f,0x1900142212f3f,0x1940145222f3f,0x1980149232f3f,0x18f0143232f3e,0x1930146242f3e,0x1940146252e3e,0x1980149262e3e,0x18f0144262e3d,0x1930147272e3d,0x18e0145282e3c,0x1920148292e3c,0x18e01462a2e3b,0x19201492b2e3b,0x18f01462b2d3b,0x18b01442c2d3a,0x18f01472d2d3a,0x18601422d2d39,0x18a01452e2d39,0x18601432f2d38,0x17d013d2f2d37,0x1820141302d37,0x1860145312d37,0x17d013f312d36,0x17b013c312c36,0x17f0140322c36,0x177013a322c35,0x17b013e332c35,0x1730138332c34,0x177013c342c34,0x16f0136342c33,0x173013a352c33,0x16b0135352c32,0x1680133362c31,0x1640131372c30,0x15a0129372b2f,0x15f012d382b2f,0x1570127382b2e,0x15b012b392b2e,0x1530126392b2d,0x15001243a2b2c,0x148011f3a2b2b,0x14d01233b2b2b,0x145011d3b2b2a,0x13e01183b2b29,0x142011c3c2b29]
  | 26 => #[0x13b01163c2b28,0x13901143c2a28,0x13701133d2a27,0x12f010d3d2a26,0x12701083d2a25,0x12d010c3e2a25,0x12501073e2a24,0x11d01013e2a23,0x12301063f2a23,0x11b01003f2a22,0x11400fa3f2a21,0x11300f83f2921,0x10c00f43f2a20,0x11200f9402a20,0x10900f240291f,0x10200ec40291e,0xfb00e640291d,0xf900e541291c,0xf100df41291b,0xea00d941291a,0xe300d3412919,0xdc00cd412918,0xd400c7412917,0xda00cc422817,0xd200c6422816,0xcb00c0422815,0xc400b9422814,0xbd00b3422813,0xb600ad422812,0xaf00a7422811,0xa700a0422810,0xa0009942270f,0xa0009a42280f,0x99009342280e,0x91008c42270d,0x8a008642270c,0x83008042270b,0x7c007942270a,0x3b2509,0x3a250b,0x3a250c,0x39240d,0x372411,0x362412,0x362413,0x352414,0x342315,0x28001e342316,0x27001c332317,0x44003631231a,0x46003730231b,0x5b004a30231c,0x4500342f221c,0x5a00482f221d,0x5c00492e221e,0x5f004b2d221f,0x70005a2d2220,0x73005c2c2221,0x77005e2b2222,0x7a00612a2223,0x77005d2a2123,0x7a005f292124,0x7e0062282125,0x8e006f282126]
  | 27 => #[0x870067262127,0x950074262128,0x8f006d242129,0x9a007624202a,0x9f007823202b,0xa3007b22202c,0xa8007e21202d,0xac008120202e,0xb100841f202f,0xad00801f1f2f,0xb200831e1f30,0xb700861d1f31,0xbc00891c1f32,0xc1008c1b1f33,0xc6008f1a1f34,0xc2008a1a1e34,0xc7008d191e35,0xcc0090181e36,0xcf0090151e38,0xcf008d141d39,0xd50090131d3a,0xdb0094121d3b,0x940056171636,0x910054191535,0x88004f1b1533,0x7600421d1431,0x72003f1e1430,0x6d003d1f142f,0x59002e1f142e,0x54002b20142d,0x4f002821142c,0x57002d22132c,0x3e001b22132b,0x39001823132a,0x340015241329,0x2f0012251328,0x1b0006251228,0x2a0010261327,0x70000271226,0x281225,0x291224,0x291223,0x2a1222,0x2b1121,0x2c1120,0x2d111f,0x2e111e,0x2e111d,0x2f111c,0x30111a,0x30101a,0x311019,0x321018,0x331017,0x331016,0x341015,0x340f15,0x351014,0x360f12,0x380f0f,0x390e0d,0x3a0e0c,0x3b0e0a,0x3c0e08]
  | 28 => #[0x3d0e05,0x4f004b410b07,0x720068420b0b,0x77006b420b0c,0x7d006e420b0d,0x820072420b0e,0x880075420b0f,0x860071420a0f,0xab0080420a16,0xa90078420916,0xae0079420917,0xb30079420918,0xb8007a420919,0xbd007b42091a,0xc2007b42091b,0xc4007042081c,0xc9007042081d,0xc2006f41081d,0xc7006f41081e,0xcd006f41081f,0xd20070410820,0xd10063410721,0xd70070410821,0xd6006f400822,0xd50063400723,0xda0063400724,0xd400623f0724,0xd900623f0725,0xde00623f0726,0xd700613e0726,0xdc00623e0727,0xd500553e0627,0xda00553e0628,0xd800543d0629,0xdd00543d062a,0xdc00543c062b,0xe100543c062c,0xe000533b062d,0xd500463b052d,0xd400453a052e,0xd900463a052f,0xd3004539052f,0xd80045390530,0xd10044380530,0xd70044380531,0xc80037380431,0xcd0037380432,0xc70036370432,0xcb0036370433,0xc50035360433,0xca0036360434,0xc30034350434,0xc80035350435,0xc20033340435,0xb20026340336,0xab0025330336,0xb00025330337,0xa90024320337,0xae0025320338,0xa70023310338,0x7f0013300238,0xa60022300339,0x9e00202f0339,0x7c00122f0239]
  | 29 => #[0x8200132f023a,0x7900112e023a,0x7600102d023b,0x6c000e2c023b,0x2b013c,0x2a013c,0x2a013d,0x29013d,0x29003d,0x28013d,0x28013e,0x27003e,0x26003e,0x25003e,0x1f003f,0x1e003f,0x1d003e,0x1c003e,0x1c003d,0x1b003d,0x1b003c,0x1a003b,0x1a003a,0x1a0039,0x1a0038,0x1a0037,0x1a0036,0x1b0036,0x1b0035,0x1b0034,0x1b0033,0x1c0032,0x1c0031,0x1c0030,0x1d0130,0x1d012f,0x1d002e,0x1d012e,0x1e012d,0x1e012c,0x1f012b,0x1f022a,0x200229,0x210227,0x220326,0x230224,0x230324,0x84007d450a08,0xb0009e480a0d,0xe100c24c0b13,0xee00ca4d0b15,0xf900d14e0c16,0x10600d94f0c18,0x10a00d94f0c19,0x11300e0500c1a,0x12100e7510d1c,0x12e00ed520d1e,0x13200ed520d1f,0x13a00f4530d20,0x13e00f4530d21,0x14600fa540d22,0x14d00fa540e23,0x15100fa540e24,0x1590100550e25]
  | 30 => #[0x15d0100550e26,0x1610100550e27,0x1690106560e28,0x16d0106560e29,0x1700106560f29,0x1750106560f2a,0x1790106560f2b,0x17c010c570f2b,0x181010c570f2c,0x185010c570f2d,0x18d010c57102e,0x18d010c570f2f,0x191010c57102f,0x195010c571030,0x19a010c571031,0x19e010c571032,0x1a2010c571132,0x1a6010c571133,0x1ab010c571134,0x1af010c571135,0x1b10106561136,0x1b60106561137,0x1ba0106561237,0x1be0106561238,0x1c00100551239,0x1c9010055133a,0x1c600fa54133a,0x1c200fa54123a,0x1cb00fa54133b,0x1c800f553133b,0x1cd00f553133c,0x1cb00f552133c,0x1cf00ff52143c,0x1d400ff52143d,0x1d100ff51143d,0x1ce00ff50143d,0x1d300ff50143e,0x1d100ff4f143e,0x1d501094f153e,0x1d201094e153e,0x1d501094d153f,0x1d201094c153f,0x1cf01094b153f,0x1d101124a163f,0x1cb011148163f,0x1cf011b48173f,0x1cd011a47173f,0x1c9011147163f,0x1ca011946173f,0x1c1011845173e,0x1be011744173e,0x1c2012044183e,0x1bf011f43183e,0x1bc011e42183e,0x1b6011d42183d,0x1b3011c41183d,0x1b0011b40183d,0x1aa011a40183c,0x1aa01203f193c,0x1a7011e3e193c,0x1a0011d3e193b,0x19d011b3d193b,0x19601193d193a,0x19301173c193a]
  | 31 => #[0x18c01153c1939,0x18c011a3b1a39,0x18501173b1a38,0x18101153a1a38,0x1760110391a37,0x16f010d391a36,0x16b010a381a36,0x1640107381a35,0x167010d381b35,0x15c0106371b34,0x1550103371b33,0x15000ff361b33,0x14900fc361b32,0x13d00f4351b31,0x13500f0351b30,0x13800f4351c30,0x13100f0351c2f,0x12900eb351c2e,0x12400e7341c2e,0x11c00e2341c2d,0x11400dd341c2c,0x10c00d7341c2b,0x10900d6331d2b,0x10100d0331d2a,0xf800ca331d29,0xf000c4331d28,0xe700be331d27,0xde00b7331d26,0xd500b0331d25,0xcc00a9331d24,0xce00ac331e24,0xc500a5331e23,0xbb009d331e22,0xb10095331e21,0xa7008c331e20,0x9c0083331e1f,0x91007a331e1e,0x870072331f1d,0x7a0067331f1c,0x790067341f1b,0x6c005b341f1a,0x5d004d341f19,0x4c003e341f18,0x4c003f351f17,0x38002c351f16,0x3b002f352016,0x1c0013352015,0x352014,0x362012,0x37200f,0x38210d,0x38210c,0x39210a,0x3b2206,0x3c2204,0x3d2202,0x3f2800,0x402800,0xe000e402801,0x380038412801,0x390039412802,0x3f003f412803,0x510051422803,0x560055422804]
  | 32 => #[0x690068432805,0x6e006d432806,0x7f007d442907,0x850083442908,0x8e008c452808,0x940091452909,0x99009645290a,0xa2009e46290a,0xa700a346290b,0xaf00ab47290b,0xb400b047290c,0xc100bc48290d,0xc600c048290e,0xd200cc49290f,0xd800d0492910,0xde00d64a2910,0xe400dc4a2a11,0xef00e64b2a12,0xfa00f04c2a13,0x10500f94d2a14,0x10a00fe4d2a15,0x11501074e2a16,0x11a010c4e2a17,0x12401144f2a18,0x12e011d502a19,0x12f011e502b19,0x1390127512b1a,0x13e012a512a1b,0x143012f522b1b,0x1480133522b1c,0x152013b532b1d,0x158013f532b1e,0x15c0143542b1e,0x165014a552b1f,0x16b014e552b20,0x1740155562b21,0x17d015c572b22,0x17e015e572c22,0x1870165582c23,0x18d0169582c24,0x190016c592c24,0x19901725a2c25,0x19f01765a2c26,0x1a8017c5b2c27,0x1b101825c2c28,0x1b701855c2c29,0x1ba01885d2c29,0x1bf018b5d2c2a,0x1c801905e2c2b,0x1c901935e2d2b,0x1d201985f2d2c,0x1d8019b5f2d2d,0x1db019d602d2d,0x1e301a2612d2e,0x1e901a5612d2f,0x1ec01a7622d2f,0x1f201a9622d30,0x1f401ab632d30,0x1fc01b1632e31,0x20401b5642e32,0x20301b2642d32,0x20d01b9652e33,0x21201bb652e34,0x21501bd662e34]
  | 33 => #[0x21b01bf662e35,0x22301c2672e36,0x22901c4672e37,0x22d01ca682f37,0x23301cb682f38,0x23101c7682e38,0x23501cd692f38,0x23b01ce692f39,0x24401d16a2f3a,0x24a01d26a2f3b,0x25401d96b303c,0x25201d46b2f3c,0x25a01da6b303d,0x26001dc6b303e,0x26201dd6c303e,0x26401e16c313e,0x26101e06b313e,0x26701e26b313f,0x26501e16a313f,0x26701e56a323f,0x26501e469323f,0x26301e368323f,0x25d01e268323e,0x25a01e167323e,0x25801e066323e,0x25a01e466333e,0x25401e266333d,0x25101e165333d,0x24901dd64333c,0x24601dc63333c,0x24001da63333b,0x23e01d862333b,0x23501d461333a,0x22c01d0603339,0x22e01d4603439,0x22b01d25f3439,0x22501cf5f3438,0x22201cd5e3438,0x21c01ca5e3437,0x21a01c95d3437,0x21301c65d3436,0x21101c45c3436,0x20701be5b3435,0x20501bc5a3435,0x1fe01b95a3434,0x1f701b6593533,0x1ec01ad583432,0x1ed01b0583532,0x1e401aa573531,0x1e101a7563531,0x1db01a3563530,0x1d801a1553530,0x1d1019d55352f,0x1c8019654352e,0x1be018f53352d,0x1b8018b53352c,0x1b4018852352c,0x1ae018452352b,0x1ab018151352b,0x1a5017e51362a,0x19a0175503529,0x19b0176503629,0x191016e4f3628,0x18701664e3627]
  | 34 => #[0x18101614e3626,0x17d015e4d3626,0x17601594d3625,0x17001544d3624,0x16c01504c3624,0x165014b4c3623,0x16201484b3623,0x15b01424b3622,0x15001394a3621,0x14a01344a3620,0x13f012a49361f,0x134012148361e,0x134012248371e,0x12d011c48371d,0x127011648371c,0x11b010c47371b,0x114010647371a,0x10f010146371a,0x10800fb463719,0x10100f5463718,0xf500ea453717,0xee00e4453716,0xe100d8443715,0xda00d1443714,0xd300cb443713,0xcc00c5433713,0xc500be433712,0xbe00b7433711,0xb700b1433810,0xa800a342380f,0xa700a242370f,0xa0009c42380e,0x98009542380d,0x87008441380c,0x7f007c41380b,0x77007541380a,0x6f006d413809,0x590058403808,0x50004e403807,0x460045403806,0x3c003b403805,0x320031403804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3900,0x3f3901,0x3f3902,0x3f3903,0x3f3904,0x1b001a3f3905,0x2d002c3f3906,0x3b003a3f3907,0x4700463f3908,0x5300513f3909,0x6c006a40390a,0x75007240390b,0x7e007b40390c,0x87008340390d,0x8f008b40390e,0x98009340390f,0xa0009b403910]
  | 35 => #[0xa800a3413910,0xb100ab413a11,0xb900b2413a12,0xc000b9413913,0xc100b9413a13,0xc900c1413a14,0xd100c8413a15,0xd700ce423a15,0xdf00d5423a16,0xe600dc423a17,0xf300e8433a18,0xfb00ef433a19,0x10200f5433a1a,0x10f0101443a1b,0x1160107443a1c,0x11d010d443a1d,0x1220112453a1d,0x1290118453a1e,0x131011e453a1f,0x1350122463a1f,0x13c0128463a20,0x143012e463a21,0x14f0138473a22,0x156013e473a23,0x15a0142483a23,0x1610147483a24,0x16c0152493b25,0x1730157493b26,0x1730156493a26,0x177015b4a3b26,0x17e01604a3b27,0x18501664a3b28,0x18901694b3b28,0x190016e4b3b29,0x19301714c3b29,0x19a01774c3b2a,0x1a4017f4d3b2b,0x1ab01844d3b2c,0x1ae01874e3b2c,0x1b5018c4e3b2d,0x1b8018f4f3b2d,0x1bf01944f3b2e,0x1c20196503b2e,0x1c9019b503b2f,0x1d001a0503b30,0x1d301a3513b30,0x1dd01aa523b31,0x1e701b1533b32,0x1ee01b5533b33,0x1f001b8543b33,0x1f701bc543b34,0x1fb01c0553c34,0x20201c5553c35,0x20401c5563b35,0x20501c7563c35,0x20e01cd573c36,0x21101cf583c36,0x21801d3583c37,0x22101d9593c38,0x22401db5a3c38,0x22b01df5a3c39,0x22d01e15b3c39,0x23601e75c3c3a,0x24001ec5d3c3b]
  | 36 => #[0x24201ee5e3c3b,0x24b01f35f3c3c,0x24d01f5603c3c,0x25401f8603c3d,0x25601f9613c3d,0x25901fb623c3d,0x25f01fe623c3e,0x26201ff633c3e,0x2640201643c3e,0x26e0208653d3f,0x26d0205653c3f,0x270020a663d3f,0x26f0207663c3f,0x273020b673d3f,0x275020d683d3f,0x277020e693d3f,0x270020b693d3e,0x26a0209693d3d,0x2630206693d3c,0x25d0203693d3b,0x2560200693d3a,0x25401ff683d3a,0x24d01fc683d39,0x24701f9683d38,0x24501f7673d38,0x23e01f3673d37,0x23801f0673d36,0x23501ee663d36,0x22f01eb663d35,0x22601e5653d34,0x22701e7653e34,0x22001e4653e33,0x21d01e0643d33,0x21601dc643d32,0x21701de643e32,0x20d01d6633d31,0x20801d4633e30,0x20501d2623e30,0x1fe01cc623d2f,0x1ff01ce623e2f,0x1f601c7613e2e,0x1f001c3613e2d,0x1ed01c0603e2d,0x1e701bc603e2c,0x1dd01b55f3e2b,0x1d401ae5e3e2a,0x1ce01aa5e3e29,0x1cb01a75d3e29,0x1c501a35d3e28,0x1bb019b5c3e27,0x1b501975c3e26,0x1b201945b3e26,0x1a9018c5a3e25,0x1a301885a3e24,0x19f0185593e24,0x1990180593e23,0x1900178583e22,0x1890173583e21,0x1860170573e21,0x180016b573e20,0x17c0168563e20,0x1760163563e1f,0x16c015a553e1e,0x1630152543e1d]
  | 37 => #[0x1590149533e1c,0x1530144533e1b,0x148013b523e1a,0x13e0132513e19,0x138012c513e18,0x1340128503e18,0x129011f4f3e17,0x12301194f3e16,0x11901104e3e15,0x113010a4e3e14,0x10e01064d3e14,0x10801004d3e13,0xfd00f64c3e12,0xf100eb4b3e11,0xe600e04a3e10,0xdf00db4a3e0f,0xda00d5493e0f,0xd300cf493e0e,0xc700c3483e0d,0xc100be483e0c,0xb400b1473e0b,0xae00ac473e0a,0xa600a4463e0a,0xa0009e463e09,0x920090453e08,0x820081443e07,0x7d007c443e06,0x720071433e06,0x6b006b433e05,0x580058423e04,0x520052423e03,0x3a003a413e02,0x380038413e01,0x100010403e01,0x403e00,0x3f3e00,0x3e3e01,0x3d3e02,0x3d3e03,0x3c3e04,0x3c3e05,0x3b3e05,0x3b3e06,0x3a3e07,0x3a3e08,0x393e09,0x393e0a,0x383e0b,0x383e0c,0x80005373e0d,0xf000b373e0e,0x160010363e0f,0x1d0015363e10,0x230019353e11,0x29001d353e12,0x31002b353d13,0x35002f343e14,0x4d0045343d15,0x510049333e16,0x64005b333e17,0x63005a333d17,0x73006a333d18,0x840079333e19,0x78006d323e19]
  | 38 => #[0x85007a323d1a,0x930087323d1b,0xa10094323d1c,0x97008a313d1c,0xa40096313d1d,0xb000a2313d1e,0xbc00ad313d1f,0xc800b7313d20,0xcc00ba303d21,0xd700c4303d22,0xe200ce303d23,0xec00d7303d24,0xf700e1303d25,0x10100ea303d26,0x10b00f2303d27,0x11500fb303d28,0x11f0103303d29,0x128010b303d2a,0x1320113303d2b,0x13b011b303d2c,0x1490127313d2d,0x152012f313d2e,0x15b0136313d2f,0x164013d313d30,0x16d0145313d31,0x1720149323d31,0x17a014f323d32,0x1830156323d33,0x187015a333d33,0x1900161333d34,0x1980167333d35,0x19c016b343d35,0x1a50171343d36,0x1b1017b353d37,0x1bd0184363d38,0x1c9018d373d39,0x1d10193373d3a,0x1f501ac3b3c3d,0x1fb01b13d3c3d,0x20301b63d3c3e,0x20601b93e3c3e,0x20901bb3f3c3e,0x20c01be403c3e,0x21401c2403c3f,0x21701c4413c3f,0x21901c7423c3f,0x21c01c9433c3f,0x21f01cb443c3f,0x22101cd453c3f,0x22401cf463c3f,0x22301d24f3b3c,0x21c01ce4f3b3b,0x21701cc503b3a,0x1700159523821,0x1660150513820,0x160014b51381f,0x150013d50381d,0xf500ed4b3712,0xdd00d84a370f,0xd700d249370f,0xd100cd49370e,0xc500c148370d,0xb800b547370c,0xb200af47370b]
  | 39 => #[0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3e3600,0x3e3601,0x3d3602,0x3c3603,0x3c3604,0x3b3604,0x37350a,0x35350d,0x34350e,0x34350f,0x33350f,0x333510,0x323511,0x313512,0x303513,0x303514,0x2d3417,0xd00092b341a,0x11000b2a341b,0x15000e2a341c,0x15000e29341c,0x19001029341d,0x1c001328341e,0x21001527341f,0x490039273420,0x2f0021263420,0x510040263421,0x590047253422,0x6f005c253423,0x73005e243324,0x650051233324,0x7a0064233325,0x6c0057223325,0x80006a223326,0x87006f213327,0x98007f213328,0x8e0075203328,0x9f0084203329,0xa500891f332a,0xb400971f332b,0xab008e1e332b,0xc000a01d332d,0xc400a21c322e,0xd200ae1c322f,0xca00a71b322f,0xd800b31b3230,0xe500be1b3231,0xde00b71a3231,0xeb00c21a3232,0xf800cd1a3233,0xf100c7193233,0xfe00d1193234,0x10700d8193135,0x10d00dc183136,0x11900e6183137,0x12400ef183138,0x13000f8183139,0x13500fc17313a,0x13800fd18303a,0x13b010018313a]
  | 40 => #[0x13e010117303b,0x143010518303b,0x14d010d18303c,0x158011518303d,0x1550112182f3d,0x164011d192f3e,0x16901211a2f3e,0x17301281a2f3f,0x177012c1b2f3f,0x179012c1c2e3f,0x17b01301c2f3f,0x17d01301d2e3f,0x18101341e2e3f,0x18501371f2e3f,0x189013b202e3f,0x1870137202d3f,0x1810135212d3e,0x1860138222d3e,0x18a013c232d3e,0x1850139242d3d,0x189013d252d3d,0x1810137262c3c,0x186013a272c3c,0x1810138282c3b,0x185013c292c3b,0x17c0136292c3a,0x180013a2a2c3a,0x17c01372b2c39,0x180013b2c2c39,0x17e01382c2b39,0x17501322c2b38,0x17901362d2b38,0x17101302d2b37,0x17501342e2b37,0x17101322f2b36,0x1750135302b36,0x16d0130302b35,0x167012b312a34,0x169012e312b34,0x1630129322a33,0x167012d332a33,0x15f0127332a32,0x15b0126342a31,0x1580124352a30,0x14f011e352a2f,0x1540122362a2f,0x14c011d362a2e,0x14f011e37292e,0x147011837292d,0x144011738292c,0x141011639292b,0x139011039292a,0x136010f3a2929,0x12e01093a2928,0x131010b3b2828,0x12b01083b2927,0x12301023b2926,0x12701053c2826,0x11f00ff3c2825,0x11800f93c2824,0x11d00fe3d2824,0x11500f83d2823,0x10e00f23d2822,0x10c00f13e2821]
  | 41 => #[0x10400eb3e2820,0xfd00e53e281f,0x10100e93f271f,0xfa00e33f271e,0xf200dd3f271d,0xeb00d73f271c,0xf100dd40271c,0xea00d740271b,0xe300d140271a,0xdb00cb402719,0xd400c5402718,0xcc00be402717,0xd200c3412617,0xca00bd412616,0xc300b7412615,0xbc00b1412614,0xb400aa412613,0xad00a4412612,0xa6009d412611,0x9e0097412610,0x96008f41250f,0x97009041260f,0x8f008941260e,0x87008241250d,0x80007b41250c,0x78007441250b,0x71006d41250a,0x690066412509,0x62005f412508,0x5a0058412407,0x5a0058412507,0x530052412506,0x4c004b412405,0x450044412404,0x2e002e402404,0x240024402403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3f2401,0x3e2302,0x3e2303,0x3e2304,0x3d2304,0x3d2305,0x3d2306,0x3d2307,0x3c2307,0x3c2308,0x3c2309,0x3b230a,0x3b220a,0x3b220b,0x3b220c,0x3a220c,0x3a220d,0x3a220e,0x39220e,0x39220f,0x38220f,0x382210,0x10000a382211,0x372212]
  | 42 => #[0x372112,0x2b0022372113,0x26001d362114,0x220018352115,0x3e0033352116,0x3d0031342117,0x3c002f332118,0x510043332119,0x3c002f322119,0x4f003f32201a,0x50003f31201b,0x62005031201c,0x51004030201c,0x63005030201d,0x6500512f201e,0x75005f2f201f,0x6700522e201f,0x7700602e2020,0x7a00622d2021,0x77005e2d1f21,0x79005f2c1f22,0x7c00612b1f23,0x8000632a1f24,0x8e006f2a1f25,0x830065291f25,0x910071291f26,0x950073281f27,0x8a006a271f27,0x950072271e28,0x990074261e29,0x8e006a251e29,0x9c0076251e2a,0xa10078241e2b,0xa5007b231e2c,0xa9007e221e2d,0xb20083221d2e,0xa9007b211d2e,0xb60086211d2f,0xae007e201d2f,0xb200811f1d30,0xbf008b1f1d31,0xb700831e1d31,0xc3008d1e1d32,0xbb00861d1d32,0xc000891c1d33,0xbb00841c1c33,0xc000861b1c34,0xc500891a1c35,0xca008c191c36,0xcf008f181c37,0xc20082171b37,0xcf008c171b38,0xc70085161b38,0xd4008e161b39,0xcc0088151b39,0xd90091151b3a,0xd2008b141b3a,0xde0094141b3b,0xd10087131a3b,0xd7008a121a3c,0xcf0084111a3c,0xc9007d11193c,0xdc008d111a3d,0xd6008611193d]
  | 43 => #[0xce008010193d,0xe1008a10183f,0xda008310173f,0xd3007c10163f,0xc6007310163e,0xbf006b10153e,0xb1006210153d,0xb9006911153d,0xab005f11153c,0xac005e12143c,0x9d005412143b,0xa7005b13143b,0x98005113143a,0x92004e141439,0x890045141339,0x770039141338,0x830042151338,0x710036151337,0x7e0040161337,0x6b0032161336,0x79003d171336,0x65002f171335,0x680030181235,0x520021181234,0x63002d191234,0x4b001d191233,0x5d002a1a1233,0x4400191a1232,0x5700271b1232,0x2600091b1131,0x3c00151b1231,0x5200241c1231,0x1a00041c1130,0x3d00151d1130,0x1d112f,0x3600121e112f,0x1e112e,0x1f112d,0x20112c,0x20102c,0x21102c,0x21102b,0x22102a,0x231029,0x241028,0x251027,0x251026,0x260f26,0x260f25,0x270f25,0x270f24,0x280f24,0x280f23,0x290f22,0x2a0e21,0x2a0f21,0x2b0f20,0x2b0e1f,0x2c0e1f,0x2c0e1e,0x2d0e1e,0x2d0e1d,0x2e0e1c,0x2f0e1b]
  | 44 => #[0x2f0e1a,0x2f0d1a,0x300d19,0x310d18,0x310d17,0x320d17,0x320d16,0x330d15,0x340d14,0x350d13,0x350c12,0x360c11,0x360c10,0x370c10,0x370c0f,0x380c0e,0x380c0d,0x380b0d,0x390b0c,0x3a0b0b,0x3a0b0a,0x3b0b09,0x3b0b08,0x3c0b07,0x3c0b06,0x3c0b05,0x3d0a05,0x3d0a04,0x3d0a03,0x3e0a03,0x3e0a02,0x3e0a01,0x3f0a01,0x3f0a00,0x3f0900,0x400a00,0xb000b400901,0x140014400902,0x3a0039410903,0x3f003d410904,0x430040410905,0x480044410906,0x590054420906,0x5c0055420807,0x610058420808,0x65005b420809,0x6a005d42080a,0x7a006843080b,0x7e006a43080c,0x83006b43080d,0x87006c43080e,0x8c006d43080f,0x8a006343070f,0x8e0063430710,0x930063430711,0x980063430712,0x9c0063430713,0xa10063430714,0x9e0061430614,0xa20061430615,0xa70061430616,0xab0061430617,0xb00061430618,0xb40061430619]
  | 45 => #[0xb9006143061a,0xbd006143061b,0xbc006143051c,0xc0006143051d,0xc5006143051e,0xc2004f42051f,0xc7004f420520,0xc3004f420421,0xc7004f420422,0xc5003a410423,0xc9003a410424,0xcd003a410425,0xd1003a410426,0xcb003a400426,0xcf003a400427,0xc2002c400327,0xc6002c400328,0xc3002c3f0329,0xc7002c3f032a,0xc4002c3e032b,0xb0001d3e022b,0xc8002c3e032c,0xc6002b3d032d,0xb0001d3d022d,0xad001d3c022e,0xb0001d3c022f,0xaa001c3b022f,0xad001c3b0230,0xaa001c3a0231,0x82000d3a0131,0x85000d3a0132,0x7e000d390132,0x81000d390133,0x7a000c380133,0x7d000d380134,0x76000c370134,0x370034,0x79000c370135,0x360035,0x360036,0x350037,0x340037,0x340038,0x330038,0x320039,0x310039,0x31003a,0x30003a,0x30003b,0x2f003b,0x2e003b,0x2e003c,0x2d003c,0x2c003c,0x2c003d,0x23013f,0x22013f,0x21013f,0x20013f,0x1f013e,0x1f023e,0x1e023e,0x1e023d,0x1e033d]
  | 46 => #[0x1d033d,0x1d023d,0x1d033c,0x1c033c,0x1c033b,0x1c043b,0x1c043a,0x1c0439,0x1c0438,0x1b0438,0x1b0538,0x1c0537,0x1c0536,0x1c0535,0x1c0635,0x1c0634,0x1c0633,0x1d0633,0x1d0632,0x1d0631,0x1d0630,0x1d0730,0x1e0730,0x1e072f,0x1e072e,0x1f072d,0x1f082c,0x20082b,0x20082a,0x210829,0x210828,0x220828,0x220827,0x220826,0x220926,0x230926,0x230925,0x240924,0x240923,0x250923,0x250922,0x260a21,0x260a20,0x270920,0x270a1f,0x280a1f,0x280a1e,0x290a1d,0x290a1c,0x2a0a1c,0x2a0a1b,0x2b0b1a,0x2c0b19,0x2c0b18,0x2d0b17,0x2e0b17,0x2e0b16,0x2e0b15,0x2f0b15,0x300b14,0x300b13,0x300c13,0x310c12,0x320c11]
  | 47 => #[0x320c10,0x330c0f,0x340c0f,0x340c0e,0x340d0d,0x350d0d,0x360d0c,0x360d0b,0x370d0a,0x380d09,0x380d08,0x390d07,0x3a0d07,0x3a0d06,0x3a0e05,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f0e00,0x3f0f00,0x400f00,0xc000c400e01,0x380038410f01,0x380038410f02,0x4f004f420f03,0x520051420f04,0x650062430f05,0x710070440f05,0x740071440f06,0x750072441006,0x83007f451007,0x90008b461008,0x94008e461009,0xa1009947100a,0xa5009c47100b,0xac00a348100b,0xb000a648100c,0xbc00af49100d,0xc000b149100e,0xc600b74a100e,0xcb00bb4a110f,0xd600c34b1110,0xda00c54b1111,0xe000ca4c1111,0xe400cc4c1112,0xee00d14d1113,0xf200d34d1114,0xfd00dc4e1215,0x10000d84e1116,0x10600e14f1216,0x10b00e24f1217,0x11400e5501218,0x11800e6501219,0x12100e851121a,0x12600e851121b,0x12700f051131b,0x13000f252131c,0x13400f352131d,0x13900f352131e,0x13d00f453131e,0x14200f453131f]
  | 48 => #[0x14a00fa541320,0x14f00fa541321,0x1570100551322,0x15e0100551423,0x1620100551424,0x1660106561424,0x16b0106561425,0x16f0106561426,0x1740106561427,0x177010c571427,0x17c010c571428,0x181010c571429,0x183010c571529,0x188010c57152a,0x18b011258152a,0x190011258152b,0x195011258152c,0x19a011258152d,0x1a1011458162e,0x1a3011258152f,0x1a6011458162f,0x1ae0118591630,0x1ab0114581630,0x1b30118591631,0x1b80118591632,0x1ba011e591732,0x1bf011e591733,0x1c2011e581734,0x1c9011e591735,0x1c7011e581735,0x1cc011e581736,0x1d1011e581737,0x1d40128581837,0x1d90128581838,0x1d60128571838,0x1db0128571839,0x1e1012857183a,0x1de012856183a,0x1e1013156193a,0x1e6013156193b,0x1e4013155193b,0x1e9013155193c,0x1e6013154193c,0x1ef013a541a3d,0x1ec013154193d,0x1ec013a531a3d,0x1f2013a531a3e,0x1ef0139521a3e,0x1ed0139511a3e,0x1f00142511b3e,0x1ed0141501b3e,0x1f30142501b3f,0x1f001414f1b3f,0x1ee01404e1b3f,0x1ee01484d1c3f,0x1ec01474c1c3f,0x1e901464b1c3f,0x1e601464a1c3f,0x1e40145491c3f,0x1e7014c491d3f,0x1de014a481d3e,0x1db0149471d3e,0x1d90148461d3e,0x1d60147451d3e]
  | 49 => #[0x1d3014c451e3d,0x1d0014b441e3d,0x1cd0149431e3d,0x1c60147431e3c,0x1c40146421e3c,0x1c10144411e3c,0x1ba0142411e3b,0x1ba0146401f3b,0x1b001423f1f3a,0x1a5013d3e1f39,0x19b01383d1f38,0x19a013a3c2038,0x19301373c2037,0x18f01353b2037,0x18801313b2036,0x17d012b3a2035,0x17601273a2034,0x1720124392034,0x1740128392134,0x16d0124392133,0x161011c382132,0x15a0118382131,0x14e0110372130,0x146010b37212f,0x13c010536222e,0x134010036222d,0x12d00fb36222c,0x11f00f135222b,0x11700eb35222a,0x10f00e5352229,0x11100e8352329,0x10900e1352328,0x10000db352327,0xfa00d5342327,0xf100cf342326,0xe900c8342325,0xe000c0342324,0xd600b9342323,0xcd00b1342322,0xcf00b4342422,0xc500ac342421,0xbb00a3342420,0xb1009b34241f,0xa6009134241e,0x9b008834241d,0xa5009135241d,0x9a008835241c,0x8f007d35241b,0x84007535251a,0x780069352519,0x760067352419,0x6a005d352518,0x6a005d362517,0x5b004f362516,0x4a003f362515,0x34002b362514,0x70002362513,0x1a0013372612,0x372511,0x372610,0x382610,0x38260f,0x38260e,0x39260d]
  | 50 => #[0x39260c,0x39260b,0x3a260a,0x3a2609,0x3a2708,0x3b2708,0x3b2707,0x3b2706,0x3c2706,0x3c2705,0x3d2704,0x3d2703,0x3e2702,0x3e2701,0x3f2a00,0x402a00,0xf000f402a01,0x380038412a01,0x390039412a02,0x3f003f412a03,0x510051422a03,0x560056422b04,0x690069432b05,0x6f006e432a06,0x6f006e432b06,0x7f007e442b07,0x850083442b08,0x8f008c452b08,0x940092452b09,0x9a0097452b0a,0xa2009f462b0a,0xa800a4462b0b,0xaf00ac472b0b,0xb500b1472b0c,0xc100bc482b0d,0xc700c1482b0e,0xc700c2482c0e,0xd300cd492c0f,0xd900d2492c10,0xdf00d84a2c10,0xe500dd4a2c11,0xf000e74b2c12,0xfb00f14c2c13,0x10600fb4d2c14,0x10b00ff4d2c15,0x11601094e2c16,0x11b010d4e2c17,0x12601164f2c18,0x1300120502d19,0x13a0129512d1a,0x140012d512d1b,0x1440131522d1b,0x14a0135522d1c,0x154013d532d1d,0x1590142532d1e,0x15d0145542d1e,0x167014d552d1f,0x16c0151552d20,0x177015a562e21,0x17f0160572d22,0x1800161572e22,0x1890168582e23,0x18f016c582e24,0x192016f592e24]
  | 51 => #[0x19b01765a2e25,0x1a101795a2e26,0x1aa01805b2e27,0x1b301865c2e28,0x1b9018a5c2e29,0x1bc018c5d2e29,0x1bd018e5d2f29,0x1c301925d2f2a,0x1ca01955e2e2b,0x1cc01975e2f2b,0x1d4019d5f2f2c,0x1da01a05f2f2d,0x1dd01a3602f2d,0x1e601a8612f2e,0x1ec01ab612f2f,0x1ee01ad622f2f,0x1f401b0622f30,0x1f701b2632f30,0x1fe01b7633031,0x20701bc643032,0x20501b9642f32,0x20f01c0653033,0x21501c2653034,0x21801c4663034,0x21e01c6663035,0x22601ca673036,0x22c01cc673037,0x23001d1683137,0x23601d3683138,0x23501cf683038,0x23901d5693138,0x23f01d7693139,0x24701da6a313a,0x24d01db6a313b,0x25501de6b313c,0x25701e26b323c,0x25d01e46b323d,0x26301e56b323e,0x26501e66c323e,0x26501e96b333e,0x26b01eb6b333f,0x26901ea6a333f,0x26701e969333f,0x26801ed69343f,0x26601ec68343f,0x26001ea68343e,0x25e01e967343e,0x25c01e866343e,0x25501e666343d,0x25301e565343d,0x25501e865353d,0x24a01e164343c,0x24c01e564353c,0x24a01e363353c,0x24301e163353b,0x24101df62353b,0x23801db61353a,0x22f01d7603539,0x22d01d55f3539,0x22601d25f3538,0x22401d05e3538,0x22501d35e3638,0x21f01d05e3637,0x21b01cc5d3537]
  | 52 => #[0x21c01ce5d3637,0x21601cb5d3636,0x21301c95c3636,0x20a01c45b3635,0x20801c25a3635,0x20101be5a3634,0x1f801b8593633,0x1ef01b2583632,0x1e501ac573631,0x1e201aa563631,0x1dc01a5563630,0x1d901a3553630,0x1d2019f55362f,0x1d401a155372f,0x1ca019a54372e,0x1c0019353372d,0x1ba018e53372c,0x1b7018c52372c,0x1b0018752372b,0x1ad018451372b,0x1a6018051372a,0x19c0178503729,0x19201704f3728,0x18801684e3727,0x18201634e3726,0x17e015f4d3726,0x177015a4d3725,0x17101554d3724,0x16e01534c3824,0x167014e4c3823,0x16301494b3723,0x15d01454b3822,0x152013c4a3821,0x14b01364a3820,0x140012d49381f,0x135012348381e,0x12e011d48381d,0x127011748381c,0x11c010d47381b,0x115010747381a,0x110010246381a,0x10900fc463819,0x10200f6463818,0xf600eb453817,0xef00e5453816,0xe200d9443815,0xdb00d2443814,0xd400cc443913,0xcd00c6433913,0xc600bf433912,0xbf00b8433911,0xb700b2433910,0xa800a342390f,0xa0009c42390e,0x99009542390d,0x88008541390c,0x80007d41390b,0x77007541390a,0x6f006d413909,0x5a0058403908,0x50004f403907,0x460045403906,0x3c003c403905,0x320031403904]
  | 53 => #[0x270027403903,0x270027403a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3f3a04,0x1b001a3f3a05,0x2d002c3f3a06,0x3b003a3f3a07,0x4800463f3a08,0x5300513f3a09,0x6c006a403a0a,0x750073403a0b,0x7e007b403a0c,0x870083403a0d,0x90008b403a0e,0x980093403a0f,0xa1009b403a10,0xa900a3413a10,0xb100ab413b11,0xb900b3413b12,0xc100ba413b13,0xc900c1413b14,0xd100c9413b15,0xd700cf423b15,0xdf00d6423b16,0xe700dd423b17,0xf400e9433b18,0xfb00ef433b19,0x10300f6433b1a,0x10f0101443b1b,0x1170108443b1c,0x11e010e443b1d,0x1230113453b1d,0x12a0119453b1e,0x131011f453b1f,0x1360123463b1f,0x13d0129463b20,0x144012f463b21,0x14f0139473b22,0x157013f473b23,0x15a0143483b23,0x1620148483b24,0x16d0153493c25,0x1740159493c26,0x178015c4a3c26,0x17f01624a3c27,0x18601674a3c28,0x18a016a4b3c28,0x19101704b3c29,0x19401734c3c29,0x19b01784c3c2a,0x1a501804d3c2b,0x1ac01864d3c2c,0x1af01884e3c2c,0x1b6018e4e3c2d,0x1ba01904f3c2d,0x1c001954f3c2e,0x1c30198503c2e]
  | 54 => #[0x1ca019d503c2f,0x1d101a2503c30,0x1d401a4513c30,0x1de01ac523c31,0x1e801b3533c32,0x1ef01b7533c33,0x1f201ba543c33,0x1f901be543c34,0x22501de5a3d38,0x22c01e25a3d39,0x22e01e45b3d39,0x23801e95c3d3a,0x24101ef5d3d3b,0x24301f05e3d3b,0x24c01f65f3d3c,0x24f01f7603d3c,0x25601fb603d3d,0x25801fc613d3d,0x25a01fe623d3d,0x2610201623d3e,0x2630202633d3e,0x2650204643d3e,0x26b020c693e3d,0x2650209693e3c,0x25e0206693e3b,0x2570203693e3a,0x2550201683e3a,0x24f01fe683e39,0x24801fb683e38,0x24601f9673e38,0x23f01f6673e37,0x23901f2673e36,0x23601f1663e36,0x23001ed663e35,0x21e01e2643e33,0x20f01d8633e31,0x100010403d01,0x3f3d00,0x3d3d02,0x3d3d03,0x3c3d05,0x3b3d05,0x3b3d06,0x3a3d07,0x3a3d08,0x393d09,0x393d0a,0x383d0b,0x383d0c,0x20001373d0d,0x90007373d0e,0x11000c363d0f,0x170010363d10,0x1d0015353d11,0x230019353d12,0x33002c343d14,0x4f0047333d16,0x820078333d19,0x76006c323d19,0x22001c9463a3f,0x22301cb473a3f,0x22501cd483a3f,0x22801cf493a3f,0x22101cb493a3e]
  | 55 => #[0x22301cd4a3a3e,0x22601cf4b3a3e,0x22801d14c3a3e,0x22101cd4c3a3d,0x22301cf4d3a3d,0x21c01cb4d3a3c,0x21b01cb50393b,0x21401c750393a,0x21701c951393a,0x20f01c5513939,0x20801c1513938,0x20b01c3523938,0x20401bf523937,0x1fd01bb523936,0x20001be533936,0x1f901b9533935,0x1f201b5533934,0x1eb01b1533933,0x1ee01b3543933,0x1e701af543932,0x1e001ab543931,0x1d801a5543830,0x1d201a054382f,0x1cb019c54382e,0x1c4019754382d,0x1be019354382c,0x1b7018e54382b,0x1b1018a54382a,0x1aa0185543829,0x1a40181543828,0x1a0017e533828,0x19a0179533827,0x1940174533826,0x18d016f533825,0x18c016e533725,0x187016b533824,0x17c0161523723,0x176015c523722,0x16f0158523721,0x165014f513720,0x15f014a51371f,0x159014551371e,0x14f013d50371d,0x149013850371c,0x143013350371b,0x13801294f371a,0x13201244f3719,0x12e01204e3719,0x128011b4e3718,0x12201164e3717,0x12101154e3617,0x116010b4d3616,0x11001064d3615,0x10b01024c3615,0x10500fc4c3614,0xfa00f24b3613,0xf400ed4b3612,0xe900e24a3611,0xe300dd4a3610,0xdd00d84a360f,0xd700d249360f,0xd100cc49360e,0xc500c148360d,0xbf00bb48360c]
  | 56 => #[0xb800b447360c,0xb200af47360b,0xa500a246360a,0xa400a246350a,0x9f009d463609,0x91008f453608,0x8b0089453507,0x810080443507,0x7b007a443506,0x6b006a433505,0x650065433504,0x520051423503,0x3a003a413502,0x380038413501,0x3e3500,0x3e3501,0x3d3502,0x3d3402,0x3c3503,0x3c3504,0x3b3404,0x3b3405,0x3a3406,0x3a3407,0x393407,0x393408,0x383408,0x383409,0x37340a,0x36340b,0x36340c,0x35340d,0x34340e,0x34340f,0x33340f,0x333310,0x323311,0x313312,0x303313,0x303314,0x2f3315,0x2e3316,0x2e3317,0x2d3317,0x2c3318,0x100012c3319,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x6000329321c,0x9000629321d,0xd000828321e,0x10000b27321f,0x410031273220,0x230015263220,0x490039263221,0x310021253221,0x520040253222,0x690056253223,0x5a0047243223,0x70005b243224,0x61004d233224,0x770061233225]
  | 57 => #[0x690054223225,0x7b0063223126,0x810069213127,0x930079213128,0x88006f203128,0x99007e203129,0xa000831f312a,0xaf00911f312b,0xa600881e312b,0xb500961e312c,0xac008d1d312c,0xbb009a1d312d,0xc1009f1c312e,0xbf009c1c302e,0xcf00ab1c312f,0xc500a11b302f,0xd300ad1b3030,0xe000b81b3031,0xd900b11a3031,0xe600bc1a3032,0xf300c71a3033,0xec00c1193033,0xf900cb193034,0x10200d2192f35,0x10500d5193035,0x10b00d9183036,0x10800d6182f36,0x11400e0182f37,0x11f00e9182f38,0x12a00f1182f39,0x13000f5172f3a,0x13300f7182e3a,0x13500fa182f3a,0x1400102182f3b,0x13800fa172e3b,0x13d00ff182e3b,0x1480107182e3c,0x152010e182e3d,0x150010b182d3d,0x161011a192e3e,0x15f0116192d3e,0x163011a1a2d3e,0x16d01211a2d3f,0x17101251b2d3f,0x17301251c2c3f,0x17701291d2c3f,0x17c012d1e2c3f,0x18001301f2c3f,0x1840134202c3f,0x1810130202b3f,0x17c012e212b3e,0x1800131222b3e,0x1850135232b3e,0x1800132242b3d,0x17d012f242a3d,0x1840136252b3d,0x1810132252a3d,0x17c0130262a3c,0x1810133272a3c,0x17c0131282a3b,0x1800135292a3b,0x177012f292a3a,0x17c01332a2a3a,0x179012f2a293a]
  | 58 => #[0x175012d2b2939,0x17901312c2939,0x171012b2c2938,0x175012f2d2938,0x16c01292d2937,0x171012d2e2937,0x16c012b2f2936,0x16a01282f2836,0x171012f302936,0x168012a302935,0x1660126302835,0x1620125312834,0x15f0123322833,0x1630127332833,0x15b0121332832,0x1570120342831,0x154011e352830,0x14a011635272f,0x14e011a36272f,0x146011536272e,0x14b011937272e,0x143011337272d,0x140011238272c,0x13d011139272b,0x135010b39272a,0x134010939262a,0x13101083a2629,0x12901023a2628,0x12e01073b2628,0x12701013b2627,0x11f00fb3b2626,0x12401003c2626,0x11c00fb3c2625,0x11500f53c2624,0x11a00fa3d2624,0x11100f23d2523,0x11300f43d2623,0x10b00ee3d2622,0x10800ec3e2521,0x10000e63e2520,0xf900e03e251f,0xff00e63f251f,0xf800e03f251e,0xf000da3f251d,0xe900d43f251c,0xe800d33f241c,0xef00da40251c,0xe800d440251b,0xdf00cd40241a,0xd800c7402419,0xd100c1402418,0xc900bb402417,0xd000c1412417,0xc900bb412416,0xc100b5412415,0xba00af412414,0xb300a8412413,0xac00a2412412,0xab00a1412312,0xa4009b412311,0x9c0094412310,0x95008e41230f,0x8d008741230e,0x86008141230d]
  | 59 => #[0x7f007a41230c,0x77007341230b,0x70006c41230a,0x6f006c41220a,0x680065412209,0x61005e412208,0x590057412207,0x520051412206,0x4b004a412205,0x450044412204,0x2e002d402204,0x240024402203,0x1a0019402202,0x190019402102,0xe000e402101,0x402100,0x3f2100,0x3f2101,0x3e2102,0x3e2103,0x3e2104,0x3d2004,0x3d2005,0x3d2006,0x3d2007,0x3c2007,0x3c2008,0x3c2009,0x3b200a,0x3b200b,0x3b200c,0x3a200c,0x3a1f0d,0x3a1f0e,0x391f0e,0x391f0f,0x381f0f,0x381f10,0x381f11,0x371f12,0x24001b371f13,0x1d0014361f14,0xa0004351e15,0x340028351e16,0x320025341e17,0x300023331e18,0x480039331e19,0x2f0021321e19,0x480038321e1a,0x490038311e1b,0x5c0049311e1c,0x450033301d1c,0x590045301d1d,0x5b00462f1d1e,0x6c00552f1d1f,0x5d00472e1d1f,0x6e00552e1d20,0x7000562d1d21,0x7200582c1d22,0x7500592b1d23,0x7100552b1c23,0x7400572a1c24,0x8300632a1c25,0x770058291c25]
  | 60 => #[0x860065291c26,0x8a0067281c27,0x7e005c271c27,0x8d0069271c28,0x91006b261c29,0x860061251c29,0x900068251b2a,0x94006a241b2b,0x98006d231b2c,0x9c006f221b2d,0xa9007a221b2e,0xa00071211b2e,0xad007c211b2f,0xa40074201b2f,0x9f006e201a2f,0xa400711f1a30,0xb1007b1f1a31,0xa800731e1a31,0xb5007d1e1a32,0xad00761d1a32,0xb100781c1a33,0xac00721c1933,0xb6007b1b1a34,0xb100751b1934,0xb500771a1935,0xba007a191936,0xbf007d181937,0xb0006f171837,0xbe0079171838,0xb50072161838,0xc3007b161839,0xba0074151839,0xc8007e15183a,0xc0007714183a,0xcd008014183b,0xbb006f11173c,0xc8007811173d,0xb9006a10163d,0xcc007410153f,0xc4006c10143f,0xbb006310133f,0xad005a10133e,0x9e005110133d,0x94004710123d,0x9e004f11123d,0x8f004411123c,0x8e004312113c,0x99004c12123c,0x89004212123b,0x7d003812113b,0x89004013113b,0x78003513113a,0x720032141139,0x640027141039,0x4c0019141038,0x5e0024151038,0x440015151037,0x580021161037,0x3c0011161036,0x52001e171036,0x33000d171035,0x36000e180f35,0x180f34,0x2e000b190f34]
  | 61 => #[0x190f33,0x2400071a0f33,0x1a0f32,0x1800031b0f32,0x1b0e31,0x1b0f31,0x1c0f31,0x1c0e30,0x1d0e30,0x1d0e2f,0x1e0e2f,0x1e0e2e,0x1f0e2d,0x200e2c,0x200d2c,0x210d2c,0x210d2b,0x220d2a,0x230d29,0x240d28,0x250d27,0x250d26,0x260c26,0x260c25,0x270c25,0x270c24,0x280c24,0x280c23,0x290c22,0x2a0b21,0x2b0b20,0x2b0b1f,0x2c0b1f,0x2c0b1e,0x2d0b1e,0x2d0b1d,0x2e0b1c,0x2f0b1b,0x2f0b1a,0x2f0a1a,0x300a19,0x310a18,0x310a17,0x320a17,0x320a16,0x330a15,0x330915,0x340a14,0x350913,0x350912,0x360911,0x360910,0x370910,0x37090f,0x38090e,0x38090d,0x38080d,0x39080c,0x3a080b,0x3a080a,0x3b0809,0x3b0808,0x3c0807,0x3c0806]
  | 62 => #[0x3c0805,0x3d0705,0x3d0704,0x3d0703,0x3e0703,0x3e0702,0x3e0701,0x3f0701,0x3f0700,0x3f0600,0x400600,0xa000a400601,0x130012400602,0x390038410603,0x3d003a410604,0x41003d410605,0x460040410606,0x57004f420606,0x59004f420507,0x5d004f420508,0x61004f420509,0x65004f42050a,0x75006143050b,0x79006143050c,0x77006143040c,0x7b006143040d,0x7e006143040e,0x82006143040f,0x860061430410,0x8a0061430411,0x8e0061430412,0x920061430413,0x960061430414,0x910061430314,0x940061430315,0x980061430316,0x9b0061430317,0x9f0061430318,0xa30061430319,0x990061430219,0xa6006143031a,0xaa006143031b,0x9f006143021b,0xa2006143021c,0xa5006143021d,0xa8006143021e,0xa5004f42021f,0xa8004f420220,0x92004f420121,0x94004f420122,0x900038410123,0x920038410124,0x940038410125,0x380038410025,0x950038410126,0x90000e400126,0x400027,0x400028,0x3f0029,0x3f002a,0x3e002b,0x3e002c,0x3d002d,0x3c002e]
  | 63 => #[0x3c002f,0x3b002f,0x3b0030,0x3a0031,0x3a0032,0x390032,0x390033,0x380033,0x380034,0x370035,0x62000b29023e,0x55000928023e,0x52000827023f,0x42000526023f,0x79001426033f,0x2e000225023f,0x6f001125033f,0x63000e24033f,0x56000b23033f,0x7f001923043f,0x74001622043f,0x69001221043f,0x5b000e20043f,0x3a00061f043e,0x6700141f053e,0x59000f1e053e,0x48000b1e053d,0x6c00191e063d,0x5e00131d063d,0x4d000e1d063c,0x3800071c063c,0x1100001c063b,0x4c000f1c073b,0x3400071c073a,0x1c0739,0x42000d1c0839,0x2300041c0838,0x1b0838,0x1c0837,0x1c0836,0x1c0835,0x1c0935,0x1c0934,0x1c0933,0x1d0933,0x1d0932,0x1d0a31,0x1d0930,0x1d0a30,0x1e0a30,0x1e0a2f,0x1e0a2e,0x1f0a2d,0x1f0b2c,0x200b2b,0x200b2a,0x210b29,0x210b28,0x220b28,0x220b27,0x220b26,0x220c26,0x230c26,0x230c25]
  | 64 => #[0x240c24,0x240c23,0x250c23,0x250c22,0x250d22,0x260d21,0x260d20,0x270d20,0x270d1f,0x280d1f,0x280d1e,0x290d1d,0x290d1c,0x2a0d1c,0x2a0d1b,0x2b0e1a,0x2c0e19,0x2c0e18,0x2d0e17,0x2e0e17,0x2e0e16,0x2e0e15,0x2f0f15,0x300f14,0x300e13,0x300f13,0x310f12,0x320f11,0x320f10,0x330f0f,0x340f0f,0x340f0e,0x34100d,0x35100d,0x36100c,0x36100b,0x37100a,0x381009,0x381008,0x391007,0x3a1007,0x3a1006,0x3a1105,0x3b1105,0x3c1104,0x3c1103,0x3d1102,0x3e1101,0x3e1100,0x3f1100,0x3f1200,0x401200,0xd000c401101,0x380038411201,0x380038411202,0x4f004f421203,0x530052421204,0x650064431205,0x710070441205,0x750073441206,0x760073441306,0x840081451307,0x91008d461308,0x960090461309]
  | 65 => #[0xa2009c47130a,0xa6009f47130b,0xae00a648130b,0xb200a948130c,0xbe00b349130d,0xc200b649130e,0xc900bc4a130e,0xce00c04a140f,0xd800c94b1410,0xdd00cc4b1411,0xe200d14c1411,0xe700d34c1412,0xf100db4d1413,0xf500dd4d1414,0xff00e34e1415,0x10300e54e1416,0x10900ed4f1516,0x10e00ef4f1517,0x11700f4501518,0x11c00f6501519,0x12500fb51151a,0x12a00fc51151b,0x134010552161c,0x139010652161d,0x13c010252151e,0x142010a53161e,0x146010b53161f,0x14f010e541620,0x154010f541621,0x15c0111551622,0x1630119551723,0x1680119551724,0x16b011a561724,0x170011b561725,0x175011b561726,0x17a011c561727,0x17e011c571727,0x182011d571728,0x187011d571729,0x1890125571829,0x18e012657182a,0x192012658182a,0x197012758182b,0x19c012758182c,0x1a1012758182d,0x1a6012758182e,0x1ab012758182f,0x1ad013058192f,0x1b50131591930,0x1b20130581930,0x1ba0131591931,0x1c00131591932,0x1c7013a591a33,0x1c70131581934,0x1ca013a581a34,0x1d2013a591a35,0x1cf013a581a35,0x1d4013a581a36,0x1d9013a581a37,0x1dc0143581b37,0x1e20143581b38,0x1df0143571b38,0x1e40143571b39,0x1ea0143571b3a]
  | 66 => #[0x1e70143561b3a,0x1ea014b561c3a,0x1ef014b561c3b,0x1ed014b551c3b,0x1f2014b551c3c,0x1f0014b541c3c,0x1f5014b541c3d,0x1f60153531d3d,0x1fb0153531d3e,0x1f90152521d3e,0x1f60152511d3e,0x1f40151501d3e,0x1fc0159501e3f,0x1fa01594f1e3f,0x1f701584e1e3f,0x1f501574d1e3f,0x1f201564c1e3f,0x1f5015d4c1f3f,0x1f2015c4b1f3f,0x1f0015b4a1f3f,0x1ed015a491f3f,0x1e40158481f3e,0x1e7015e48203e,0x1e4015d47203e,0x1e1015b46203e,0x1df015a45203e,0x1d8015845203d,0x1d5015744203d,0x1d5015b43213d,0x1cf015943213c,0x1cc015742213c,0x1c9015541213c,0x1c2015341213b,0x1bf015140213b,0x1b5014c3f213a,0x1b801513f223a,0x1ad014c3e2239,0x1a301463d2238,0x19f01443c2238,0x19801403c2237,0x194013e3b2237,0x18f013e3b2336,0x18401373a2335,0x17d01333a2334,0x1790130392334,0x172012c392333,0x1660124382332,0x1680127382432,0x1610123382431,0x155011a372430,0x14d011537242f,0x140010c36242e,0x139010636242d,0x133010436252c,0x12300f635242b,0x12500f935252b,0x11d00f335252a,0x11500ed352529,0x10c00e7352528,0x10400e0352527,0xfe00db342527,0xf500d4342526,0xf700d6342626,0xee00cf342625]
  | 67 => #[0xe300c5342524,0xe500c8342624,0xdc00c0342623,0xd200b8342622,0xc900b0342621,0xbf00a8342620,0xb5009f34261f,0xaa009634261e,0xa1008e34271d,0xaa009735271d,0x9f008d35271c,0x94008335271b,0x88007935271a,0x7b006d352719,0x6e0061352718,0x6d0061362717,0x5e0053362716,0x600055362816,0x500046362815,0x3b0033362814,0x1d0015362813,0x22001b372812,0x372811,0x372810,0x382810,0x38280f,0x38280e,0x39290d,0x39290c,0x39280b,0x39290b,0x3a290a,0x3a2909,0x3a2908,0x3b2908,0x3b2907,0x3b2906,0x3c2906,0x3c2905,0x3d2904,0x3d2903,0x3d2a03,0x3e2a02,0x3e2a01,0xcd00c749290e,0xe900e14b2a11,0xf400eb4c2a12,0x11f01104f2a17,0x1290119502a18,0x1330122512b19,0x142012e522a1b,0x14c0137532b1c,0x156013f542b1d,0x15f0146552b1e,0x16e0151562b20,0x1780159572b21,0x1820161582c22,0x1a201785b2c26,0x1ab017e5c2c27,0x1c2018d5e2c2a,0x1cc01955f2d2b,0x1dd019f612d2d,0x21d01c1672e35,0x24101d0692f3a]
  | 68 => #[0x25101d86a303c,0x25001d46a2f3c,0x26301e069313f,0x26101e267323f,0x25601de65323e,0x25801e365333e,0x24f01df64333d,0x24d01de63333d,0x24401db62333c,0x23b01d761333b,0x23901d560333b,0x23301d360333a,0x23001d15f333a,0x22a01cf5f3339,0x22901d05e3439,0x22601ce5d3439,0x22001cc5d3438,0x21d01ca5c3438,0x21701c75c3437,0x21401c55b3437,0x20e01c25b3436,0x20b01c05a3436,0x20201ba593435,0x1f901b5583434,0x1f401b4583533,0x1f101b1573533,0x1e901ab573432,0x1e801ab563532,0x1de01a5553531,0x1d5019e543530,0x1cb019853352f,0x1c5019353352e,0x1c2019152352e,0x1bb018c52352d,0x1b8018a51352d,0x1b1018551352c,0x1ae018250352c,0x1a8017e50352b,0x19f01784f362a,0x194016e4e3529,0x19501704e3629,0x18e016b4e3628,0x18b01684d3628,0x18401634d3627,0x17a015b4c3626,0x16f01524b3625,0x168014d4b3624,0x15e01444a3623,0x157013f4a3622,0x153013b493622,0x14c0135493621,0x1450130493620,0x141012c483620,0x13a012648361f,0x12f011c47361e,0x130011e47371e,0x129011847371d,0x11d010d46371c,0x116010746371b,0x10300f6453719,0xfc00f0453718,0xf000e5443717,0xe800de443716,0xdb00d2433715]
  | 69 => #[0xd400cb433714,0xbe00b7423712,0xb700b0423711,0xaf00aa423810,0x9f009a41370f,0x98009341380e,0x90008c41380d,0x6c006940380a,0x630061403809,0x630061403909,0x90008c41390d,0x98009441390e,0xa0009b41390f,0xc000b9423a12,0xc700bf423913,0xc700c0423a13,0xcf00c7423a14,0xdd00d4433a15,0xe400db433a16,0xec00e1433a17,0xf900ed443a18,0x10000f4443a19,0x10700fa443a1a,0x10c00ff453a1a,0x1140105453a1b,0x11b010c453a1c,0x1270116463a1d,0x12e011c463a1e,0x1390126473a1f,0x140012c473a20,0x14c0136483a21,0x153013c483a22,0x15d0145493a23,0x164014b493a24,0x168014e4a3a24,0x17001554a3b25,0x17b015e4b3b26,0x17a015d4b3a26,0x18501674c3b27,0x18c016c4c3b28,0x19601754d3b29,0x1a1017d4e3b2a,0x1a701824e3b2b,0x1ab01854f3b2b,0x1b2018a4f3b2c,0x1bc0192503b2d,0x1c50199513b2e,0x1cf01a1523b2f,0x1d601a5523b30,0x1d901a8533b30,0x1e001ac533b31,0x1e301af543b31,0x1ea01b3543b32,0x1ec01b6553b32,0x1f301ba553b33,0x1f601bc563b33,0x1fd01c1563b34,0x20101c5573c34,0x20701c9573c35,0x20901c9583b35,0x20a01cb583c35,0x21401d2593c36,0x21d01d85a3c37,0x22601dd5b3c38]
  | 70 => #[0x22f01e35c3c39,0x23201e55d3c39,0x23901e95d3c3a,0x23b01ea5e3c3a,0x24401f05f3c3b,0x24701f1603c3b,0x25001f6613c3c,0x25b01fd633c3d,0x2660202653c3e,0x2680204663c3e,0x2710208673c3f,0x279020f6a3d3f,0x273020d6a3d3e,0x26c020a6a3d3d,0x26502086a3d3c,0x25f02056a3d3b,0x25001fd693d39,0x23101ed673d35,0x22801e7663d34,0x21f01e2653d33,0x1c201a05c3e28,0x196017d583e23,0x173015f553e1f,0x14f0140523e1b,0x11f01154e3e16,0x10300fb4c3e13,0xf700f14b3e12,0xba00b7473e0c,0x3b3e07,0x3a3e09,0x393e0b,0x80005383e0d,0x160010373e0f,0x230019363e11,0x33002d363e12,0x4c0045353e14,0x610059343e16,0x720069343e17,0x710068343d17,0x800076343d18,0x900085333d1a,0x9d0091333d1b,0xaa009d333d1c,0xad009f323d1d,0xb900aa323d1e,0xc400b5323d1f,0xcf00bf323d20,0xda00c8323d21,0xe500d2323d22,0xef00db323d23,0xf300de313d24,0xf900e4323d24,0xfd00e7313d25,0x10700ef313d26,0x10d00f5323d26,0x11100f8313d27,0x11600fd323d27,0x1200105323d28,0x129010d323d29,0x1330115323d2a,0x13c011d323d2b,0x1450125323d2c,0x14e012c323d2d,0x15b0138333d2e]
  | 71 => #[0x164013f333d2f,0x16d0146333d30,0x176014d333d31,0x17a0150343d31,0x1830157343d32,0x18b015e343d33,0x18f0161353d33,0x1980168353d34,0x1a0016e353d35,0x1a40172363d35,0x1ac0178363d36,0x1b0017b373d36,0x1b80181373d37,0x1bc0184383d37,0x1c4018a383d38,0x1d00193393d39,0x1db019b3a3d3a,0x20501b9403c3d,0x20f01c0413c3e,0x21201c2423c3e,0x21401c4433c3e,0x22601d1473c3f,0x22901d3483c3f,0x22b01d5493c3f,0x22101d2513b3b,0x22301d4523b3b,0x21c01d0523b3a,0x174015c533821,0x16a0154523820,0x164014f52381f,0x153014151381d,0xc800a81e332d,0xcc00aa1d322e,0xd900b51d322f,0xdf00ba1c3230,0xf200c91b3232,0xfe00d31b3233,0x10400d71a3234,0x10d00de1a3135,0x11900e71a3136,0x11300e2193136,0x11f00eb193137,0x12a00f4193138,0x13500fd193139,0x140010519313a,0x13d010219303a,0x148010a19303b,0x152011219303c,0x161011e1a303d,0x15f011a1a2f3d,0x16d01251b2f3e,0x17101291c2f3e,0x17f01341d2f3f,0x18d013e212e3f,0x1910142222e3f,0x18f013e222d3f,0x1950145232e3f,0x18e013f242d3e,0x1920143252d3e,0x1960146262d3e,0x18d0140262d3d,0x1910144272d3d,0x18a013e282c3c,0x18e0141292c3c]
  | 72 => #[0x189013f2a2c3b,0x18d01432b2c3b,0x18801412c2c3a,0x18c01442d2c3a,0x184013e2d2c39,0x18801422e2c39,0x186013f2e2b39,0x182013d2f2b38,0x17901372f2b37,0x17d013b302b37,0x181013e312b37,0x1790139312b36,0x17d013d322b36,0x1750137322b35,0x179013b332b35,0x16f0132332a34,0x1710135332b34,0x1750139342b34,0x16b0131342a33,0x1700134352a33,0x168012f352a32,0x164012d362a31,0x160012c372a30,0x1590126372a2f,0x15d012a382a2f,0x1550125382a2e,0x158012639292e,0x150012139292d,0x14d01203a292c,0x145011a3a292b,0x14a011e3b292b,0x14201193b292a,0x13b01133b2929,0x13f01183c2929,0x13801123c2928,0x13601103c2828,0x13501113d2927,0x12e010b3d2926,0x12c01093d2826,0x12501043d2825,0x12a01083e2825,0x12201033e2824,0x11b00fd3e2823,0x12001023f2823,0x11900fc3f2822,0x11100f73f2821,0x10a00f13f2820,0x11000f6402820,0x10800f040281f,0x10700ef40271f,0x10000e940271e,0xf900e340271d,0xf700e341271c,0xef00dd41271b,0xe800d741271a,0xe100d1412719,0xda00cb412718,0xd200c5412717,0xd800ca422617,0xd100c4422616,0xca00be422615,0xc300b8422614,0xbc00b1422613,0xb400ab422612]
  | 73 => #[0xad00a5422611,0xa6009f422610,0x9f009842250f,0x9f009942260f,0x98009242260e,0x91008b42250d,0x8a008542250c,0x83007f42250b,0x7c007842250a,0x3b2309,0x3a220b,0x39220d,0x372211,0x362112,0x362113,0x352114,0x342115,0x1e0014342116,0x1b0011332117,0x39002a31201a,0x3a002b30201b,0x3c002b2f201c,0x5300402f201d,0x5500422e201e,0x5800432d201f,0x6a00532d2020,0x6d00552c2021,0x6900512c1f21,0x6c00532b1f22,0x7000552a1f23,0x730057291f24,0x77005a281f25,0x860067281f26,0x7f005f261f27,0x8a0068261e28,0x830060241e29,0x92006d241e2a,0x97006f231e2b,0x9b0072221e2c,0xa00075211e2d,0xa00073201d2e,0xa400761f1d2f,0xa900791e1d30,0xae007c1d1d31,0xb3007f1c1d32,0xb800821b1d33,0xb3007c1b1c33,0xb8007f1a1c34,0xbd0082191c35,0xc20085181c36,0xc70088171c37,0xbf007e151b38,0xc50081141b39,0xca0084131b3a,0xd7008e131b3b,0xca0081121a3b,0x73003a181335,0x76003a191235,0x6c00351b1233,0x4300191c1131,0x6300301d1231,0x5200241e1130,0x4d00211f112f,0x2f000f1f112e]
  | 74 => #[0x28000b20112d,0x1f000721112c,0x2e000e22102c,0x22102b,0x23102a,0x241029,0x251028,0x261027,0x261026,0x270f26,0x280f25,0x290f24,0x290f23,0x2a0f22,0x2b0e21,0x2b0f21,0x2c0f20,0x2d0e1f,0x2e0e1e,0x2e0e1d,0x2f0e1c,0x300e1a,0x300d1a,0x310d19,0x320d18,0x330d17,0x330d16,0x340d15,0x350d14,0x360c12,0x380c0f,0x390b0d,0x3a0b0c,0x3b0b0a,0x3c0b08,0x3d0b05,0x4d0047410807,0x6f005f42080b,0x73006242080c,0x78006442080d,0x7d006542080e,0x82006742080f,0x80006042070f,0x9f0056420616,0xa40056420617,0xa80056420618,0xad0056420619,0xb2005642061a,0xb6005642061b,0xb5004f42051c,0xba004f42051d,0xb3004841051d,0xb7004841051e,0xbc004841051f,0xc00048410520,0xbd003a410421,0xbb003a400422,0xbf003a400423,0xc3003a400424,0xbc003a3f0424,0xc0003a3f0425,0xc5003a3f0426,0xbe003a3e0426,0xc2003a3e0427]
  | 75 => #[0xb5002b3e0327,0xb9002b3e0328,0xb6002b3d0329,0xba002b3d032a,0xb7002b3c032b,0xa2001c3c022b,0xbb002b3c032c,0xb9002a3b032d,0xa3001c3b022d,0x9f001c3a022e,0xa3001c3a022f,0x9c001b39022f,0xa0001b390230,0x99001a380230,0x9d001b380231,0x74000c380131,0x77000c380132,0x6f000b370132,0x73000c370133,0x6a000a360133,0x6e000b360134,0x65000a350134,0x350034,0x6a000a350135,0x600009340135,0x340035,0x340036,0x330036,0x330037,0x320037,0x320038,0x310038,0x300038,0x300039,0x2f0039,0x2f003a,0x2e003a,0x2d003b,0x2c003b,0x2b003c,0x2a003c,0x2a003d,0x28003d,0x1f013f,0x1e013f,0x1d013e,0x1d023e,0x1c023e,0x1c023d,0x1c033d,0x1b033d,0x1b023d,0x1b033c,0x1a033b,0x1a043b,0x1a043a,0x1a0439,0x1a0438,0x1a0538,0x1a0537,0x1a0536,0x1b0536,0x1b0535,0x1b0635]
  | 76 => #[0x1b0634,0x1b0633,0x1c0632,0x1c0631,0x1c0630,0x1c0730,0x1d072f,0x1d072e,0x1e072d,0x1e082c,0x1f082b,0x1f082a,0x200829,0x210827,0x230924,0x870082451008,0xb500a848100d,0xe800cd4c1113,0xf800d84d1215,0x10100de4e1216,0x10f00e34f1218,0x11300e44f1219,0x11d00e650121a,0x12c00f151131c,0x13e00f352131f,0x14600f4531320,0x14b00f4531321,0x15300fa541322,0x15a00ff541423,0x15f00ff541424,0x1670100551425,0x16c0100551426,0x1700100551427,0x1790106561428,0x17d0106561429,0x1800109561529,0x185010a56152a,0x189010a56152b,0x18d010c57152b,0x192010c57152c,0x196010c57152d,0x19e011457162e,0x1a0010c57152f,0x1a3011457162f,0x1a80114571630,0x1ad0114571631,0x1b20114571632,0x1b5011e571732,0x1ba011e571733,0x1bf011e571734,0x1c4011e571735,0x1c6011e561736,0x1cb011e561737,0x1ce0127561837,0x1d30128561838,0x1d60127551839,0x1db012755183a,0x1d8012754183a,0x1dc013154193a,0x1e1013154193b,0x1de013053193b,0x1e4013053193c,0x1e1013052193c,0x1ea0139521a3d]
  | 77 => #[0x1e4013051193d,0x1e70139511a3d,0x1e50138501a3d,0x1ea0139501a3e,0x1e701384f1a3e,0x1eb01414f1b3e,0x1e801404e1b3e,0x1eb01404d1b3f,0x1e9013f4c1b3f,0x1e6013f4b1b3f,0x1e10144481c3f,0x1de0143471c3f,0x1e2014a471d3f,0x1df0149461d3f,0x1d30145441d3e,0x1d00144431d3e,0x1cd0143421d3e,0x1ca0148421e3d,0x1c70146411e3d,0x1c40145401e3d,0x1be0143401e3c,0x1ba01413f1e3c,0x1b7013f3e1e3c,0x1b0013d3e1e3b,0x1b301423e1f3b,0x1af01403d1f3b,0x1a9013d3d1f3a,0x1a5013b3c1f3a,0x19e01383c1f39,0x19a01363b1f39,0x19401333b1f38,0x19001303a1f38,0x19201353a2038,0x187012f392037,0x180012b392036,0x17c0128382036,0x1750125382035,0x16a011d372034,0x16c0121372134,0x165011d372133,0x160011a362133,0x1590115362132,0x14d010d352131,0x1450108352130,0x13d010335212f,0x137010135222e,0x13200fd34222e,0x12a00f734222d,0x12200f234222c,0x11a00ec34222b,0x11500e733222b,0x10c00e133222a,0x10400da332229,0x10600dd332329,0xfd00d6332328,0xf400d0332327,0xeb00c9332326,0xe200c1332325,0xd900ba332324,0xcf00b2332323,0xc500aa332322,0xc700ad332422,0xbd00a4332421,0xb3009b332420]
  | 78 => #[0xa8009233241f,0x9d008933241e,0x92007e33241d,0x85007333241c,0x84007334241b,0x79006934251a,0x6b005c342519,0x69005a342419,0x5b004e342518,0x5b004e352517,0x49003e352516,0x310028352515,0x352514,0x362612,0x37260f,0x38260d,0x38260c,0x39260a,0x3c2704,0x3d2702,0xce00c8492c0e,0xea00e24b2c11,0xf500ec4c2c12,0x12001124f2c17,0x12a011b502c18,0x1350124512d19,0x14e0139532d1c,0x1580141542d1d,0x1610149552d1e,0x1700154562d20,0x17a015d572e21,0x1830164582e22,0x1a4017c5b2e26,0x1ad01835c2e27,0x1c601945e2f2a,0x1ce019a5f2f2b,0x1e001a5612f2d,0x22001c8673035,0x24501d869313a,0x25301dd6a313c,0x26501e868333f,0x26401eb67343f,0x25901e765343e,0x25101e364343d,0x25201e764353d,0x25001e663353d,0x24801e063343c,0x24701e262353c,0x23f01de61353b,0x23c01dc60353b,0x23601da60353a,0x23301d85f353a,0x22a01d35e3539,0x22801d25d3539,0x22101cf5d3538,0x22001d05c3638,0x21a01cc5c3637,0x21601c85b3537,0x21701ca5b3637,0x21101c75b3636,0x20e01c55a3636,0x20501bf593635,0x1fc01ba583634,0x1f501b6583633]
  | 79 => #[0x1f201b4573633,0x1ec01b0573632,0x1e901ad563632,0x1e001a7553631,0x1d601a0543630,0x1cc019a53362f,0x1ce019c53372f,0x1c7019753372e,0x1c4019552372e,0x1bd019052372d,0x1ba018d51372d,0x1b4018951372c,0x1b0018650372c,0x1aa018150372b,0x1a0017a4f372a,0x19601724e3729,0x18f016d4e3728,0x18c016a4d3728,0x18501654d3727,0x17b015c4c3726,0x17001544b3725,0x169014e4b3724,0x16a01504b3824,0x16001474a3823,0x15f01454a3723,0x15901414a3822,0x155013d493822,0x14e0138493821,0x1470132493820,0x143012e483820,0x13c012848381f,0x131011f47381e,0x12a011947381d,0x11e010e46381c,0x117010846381b,0x10b00fd45381a,0x10400f7453819,0xfd00f1453818,0xf000e5443817,0xe900df443816,0xdc00d3433815,0xd400cc433814,0xbf00b8423912,0xb800b1423911,0xb000aa423910,0x3d003c403a05,0x470046403a06,0x50004f403a07,0x5a0058403a08,0x630061403a09,0x90008d413a0d,0x980094413a0e,0xa1009c413a0f,0xc000ba423b12,0xc800c1423b13,0xd000c8423b14,0xdd00d5433b15,0xe500db433b16,0xec00e2433b17,0xf900ee443b18,0x10100f5443b19,0x10800fb443b1a,0x10d0100453b1a,0x1140106453b1b]
  | 80 => #[0x11c010c453b1c,0x1270117463b1d,0x12f011d463b1e,0x13a0127473b1f,0x141012d473b20,0x14c0137483b21,0x153013d483b22,0x15e0146493b23,0x165014c493b24,0x16901504a3b24,0x17101564a3c25,0x17c015f4b3c26,0x18601684c3c27,0x18d016e4c3c28,0x19701764d3c29,0x1a2017e4e3c2a,0x1a801834e3c2b,0x1ac01864f3c2b,0x1b3018b4f3c2c,0x1bd0193503c2d,0x1c7019b513c2e,0x1d001a2523c2f,0x1d701a7523c30,0x1da01aa533c30,0x1e101ae533c31,0x1e401b1543c31,0x1eb01b5543c32,0x1ed01b8553c32,0x1f401bc553c33,0x1f701be563c33,0x1fe01c3563c34,0x22801e05b3d38,0x23101e65c3d39,0x23301e85d3d39,0x23a01eb5d3d3a,0x23c01ed5e3d3a,0x24601f25f3d3b,0x24801f4603d3b,0x25101f9613d3c,0x25c01ff633d3d,0x2680206653d3e,0x26a0207663d3e,0x26d020d6a3e3d,0x267020b6a3e3c,0x26002086a3e3b,0x2510200693e39,0x23201ef673e35,0x22901e9663e34,0x3b3d07,0x3a3d09,0x393d0b,0x20001383d0d,0x11000c373d0f,0x1d0015363d11,0x31002b363d12,0x4b0044353d14,0x600058343d16,0x22a01d14a3a3f,0x22d01d34b3a3f,0x22b01d34d3a3e,0x22d01d54e3a3e,0x22601d14e3a3d,0x22801d34f3a3d,0x22001cf52393b]
  | 81 => #[0x21c01cd53393a,0x21501c9533939,0x21001c8543938,0x20901c4543937,0x20301c0543936,0x20501c2553936,0x1f101b6553933,0x1ea01b2553932,0x1ed01b4563932,0x1e601b0563931,0x1e501ae563831,0x1de01aa563830,0x1d801a556382f,0x1d101a156382e,0x1ca019d56382d,0x1c4019856382c,0x1c1019655382c,0x1ba019155382b,0x1b4018d55382a,0x1ad0188553829,0x1a70184553828,0x1a0017f553827,0x19d017c543827,0x1970177543826,0x1900173543825,0x1900171543725,0x18a016e543824,0x1800165533723,0x1790160533722,0x173015b533721,0x1690153523720,0x163014e52371f,0x15d014952371e,0x153014051371d,0x14d013b51371c,0x13c012e50371a,0x12c011f4f3718,0x11b01104e3616,0x10a01014d3614,0xff00f74c3613,0xee00e84b3611,0xac00aa47360a,0x760075443505,0xc300a21e312d,0xc900a71d312e,0xc700a41d302e,0xd700b21d312f,0xcd00a81c302f,0xda00b41c3030,0xed00c31b3032,0xf900cd1b3033,0xff00d11a3034,0x10800d81a2f35,0x10b00db1a3035,0x11600e41a3036,0x10e00dc192f36,0x11900e5192f37,0x12500ee192f38,0x13000f6192f39,0x13a00ff192f3a,0x13800fb192e3a,0x1450107192f3b,0x1420103192e3b,0x14d010b192e3c]
  | 82 => #[0x15c01171a2e3d,0x15901131a2d3d,0x166011e1a2e3e,0x168011e1b2d3e,0x16c01221c2d3e,0x17601291c2d3f,0x17a012d1d2d3f,0x1880137212c3f,0x18c013b222c3f,0x1890137222b3f,0x18e013a232b3f,0x1890138242b3e,0x18d013b252b3e,0x191013f262b3e,0x1880139262b3d,0x1850136262a3d,0x18c013d272b3d,0x1890139272a3d,0x1850137282a3c,0x189013a292a3c,0x18401382a2a3b,0x188013c2b2a3b,0x184013a2c2a3a,0x185013a2d293a,0x17d01342d2939,0x18101382e2939,0x17d01362f2938,0x17501312f2937,0x1790134302937,0x17d0138312937,0x1750133312936,0x173012f312836,0x1790136322936,0x1710131322935,0x1730131332835,0x16b012c332834,0x16f0130342834,0x167012b342833,0x16c012e352833,0x1640129352832,0x1600128362831,0x15d0126372830,0x153011e37272f,0x157012238272f,0x150011d38272e,0x154012139272e,0x14d011c39272d,0x14a011a3a272c,0x14201153a272b,0x14701193b272b,0x13f01143b272a,0x13d01123b262a,0x136010c3b2629,0x13b01113c2629,0x133010b3c2628,0x131010a3d2627,0x12901053d2626,0x12200ff3d2625,0x12701043e2625,0x12000ff3e2624,0x11700f73e2523,0x11d00fe3f2623,0x11600f93f2622,0x10e00f13f2521]
  | 83 => #[0x10600ec3f2520,0x10c00f1402520,0x10500eb40251f,0xfe00e640251e,0xf600e040251d,0xf300de41241c,0xf500e041251c,0xed00da41251b,0xe500d341241a,0xde00cd412419,0xd700c7412418,0xd600c7422417,0xcf00c1422416,0xc800bb422415,0xc100b6422414,0xba00b0422413,0xb300aa422412,0xb200a9422312,0xab00a3422311,0xa4009c422310,0x9d009642230f,0x96009042230e,0x8f008a42230d,0x89008442230c,0x82007e42230b,0x7b007742230a,0x7b007742220a,0x3d2104,0x3b2009,0x3a200b,0x391f0d,0x371f11,0x361f12,0x361f13,0x351f14,0x341e15,0x341e16,0x331e17,0x2f0020311e1a,0x300020301e1b,0x4a0038301e1c,0x2b001b2f1d1c,0x4700342f1d1d,0x4900352e1d1e,0x4b00362d1d1f,0x5f00482d1d20,0x6100492c1d21,0x64004b2b1d22,0x67004c2a1d23,0x6300482a1c23,0x66004a291c24,0x6a004c281c25,0x7b005a281c26,0x710051261c27,0x82005e261c28,0x7a0056241c29,0x85005e241b2a,0x890061231b2b,0x8d0063221b2c,0x920066211b2d,0x960068201b2e,0x9b006b1f1b2f,0x9600661f1a2f,0x9a00681e1a30]
  | 84 => #[0x9f006b1d1a31,0xa4006e1c1a32,0xa800711b1a33,0xa3006a1b1933,0xad00731a1a34,0xa8006d1a1934,0xad0070191935,0xb20073181936,0xb70076171937,0xad006a151838,0xb2006d141839,0xb7007013183a,0xc5007a13183b,0x4b001b181035,0x4d001b190f35,0x4200151b0f33,0x1c0e31,0x3600101d0f31,0x1e0e30,0x1f0e2f,0x1f0e2e,0x200e2d,0x210e2c,0x220d2c,0x220d2b,0x230d2a,0x240d29,0x250d28,0x260d27,0x260d26,0x270c26,0x280c25,0x290c24,0x290c23,0x2a0c22,0x2b0b21,0x2c0b20,0x2d0b1f,0x2e0b1e,0x2e0b1d,0x2f0b1c,0x300b1a,0x300a1a,0x310a19,0x320a18,0x330a17,0x330a16,0x340a15,0x340915,0x350a14,0x360912,0x38090f,0x39080d,0x3a080c,0x3b080a,0x3c0808,0x3d0805,0x49003f410507,0x6a004f42050b,0x6e004f42050c,0x6b004f42040c,0x70004f42040d,0x74004f42040e,0x78004f42040f]
  | 85 => #[0x8f004f420316,0x93004f420317,0x97004f420318,0x9b004f420319,0x91004f420219,0x9f004f42031a,0xa3004f42031b,0x98004f42021b,0x9b004f42021c,0x9e004f42021d,0x97003841021d,0x9a003841021e,0x9e003841021f,0xa10038410220,0x8c0038410121,0x87000e400122,0x89000e400123,0x8c000e400124,0x84000e3f0124,0x87000e3f0125,0x3f0025,0x89000e3f0126,0x82000e3e0126,0x3e0027,0x3e0028,0x3d0029,0x3d002a,0x3c002b,0x3c002c,0x3b002d,0x3a002e,0x3a002f,0x39002f,0x390030,0x380030,0x380031,0x380032,0x370032,0x370033,0x360033,0x360034,0x350035,0x27013e,0x47000627023e,0x34000326023e,0x15000025023e,0x24023f,0x23023f,0x46000722033f,0x31000321033f,0x4c000a1f043f,0x3800051e043f,0x1d043e,0x48000a1d053e,0x3200051c053e,0x1c053d,0x4e000e1c063d,0x3900071b063d,0x1300001b063c,0x1a063b,0x600001a073b,0x1a073a,0x1a0739,0x1a0839]
  | 86 => #[0x1a0838,0x1a0837,0x1a0836,0x1b0836,0x1b0835,0x1b0935,0x1b0934,0x1b0933,0x1c0932,0x1c0a31,0x1c0930,0x1c0a30,0x1d0a2f,0x1d0a2e,0x1e0a2d,0x1e0b2c,0x1f0b2b,0x1f0b2a,0x200b29,0x210b27,0x230c24,0x880084451308,0xb700ac48130d,0xeb00d64c1413,0xfa00df4d1415,0x10500e84e1516,0x11300f14f1518,0x11700f24f1519,0x12100f850151a,0x130010251161c,0x13e010852161e,0x142010952161f,0x14b010c531620,0x150010d531621,0x159010f541622,0x15f0117541723,0x1640118541724,0x16d011a551725,0x172011a551726,0x177011b551727,0x17f011c561728,0x184011c561729,0x1860125561829,0x18b012556182a,0x190012556182b,0x193012657182b,0x198012657182c,0x19e012757182d,0x1a3012757182e,0x1a8012757182f,0x1aa013057192f,0x1af0130571930,0x1b50130571931,0x1ba0130571932,0x1c10139571a33,0x1c40131571934,0x1c70139571a34,0x1cc013a571a35,0x1cf0139561a36,0x1d4013a561a37,0x1d70142561b37,0x1dc0142561b38,0x1df0142551b39,0x1e40142551b3a]
  | 87 => #[0x1e20142541b3a,0x1e5014a541c3a,0x1ea014a541c3b,0x1e7014a531c3b,0x1ed014a531c3c,0x1ea014a521c3c,0x1f0014a521c3d,0x1ed014a511c3d,0x1f00151511d3d,0x1ee0151501d3d,0x1f101504f1d3e,0x1ee01504e1d3e,0x1ef01554b1e3f,0x1ed01544a1e3f,0x1ea0159481f3f,0x1e80158471f3f,0x1e50157461f3f,0x1dc0154451f3e,0x1dc015944203e,0x1d9015743203e,0x1d6015642203e,0x1d0015442203d,0x1cd015241203d,0x1d0015841213d,0x1cd015640213d,0x1c6015440213c,0x1c301513f213c,0x1bf014f3e213c,0x1b8014d3e213b,0x1b5014a3d213b,0x1ae01483d213a,0x1b1014c3d223a,0x1ad014a3c223a,0x1a601473c2239,0x1a201443b2239,0x19b01413b2238,0x198013e3a2238,0x18d0138392237,0x1880138392336,0x1840135382336,0x17c0131382335,0x1710129372334,0x1690125372333,0x1650121362333,0x15d011d362332,0x1600120362432,0x1530117352431,0x14c0112352430,0x144010d35242f,0x13c010735242e,0x137010334242e,0x12f00fd34242d,0x12800fa34252c,0x11e00f234242b,0x11b00ef33252b,0x11200e933252a,0x10a00e3332529,0x10100dc332528,0xf800d5332527,0xef00ce332526,0xf100d0332626,0xe800c9332625,0xdc00bf332524,0xde00c1332624]
  | 88 => #[0xd500b9332623,0xcb00b1332622,0xc100a9332621,0xb700a0332620,0xac009733261f,0xa1008d33261e,0x97008533271d,0x8b007a33271c,0x89007934271b,0x7c006d34271a,0x6e0061342719,0x5f0052342718,0x5f0053352717,0x4d0042352716,0x4f0045352816,0x3a0031352815,0x180010352814,0x362812,0x37280f,0x38290d,0x38290c,0x39290a,0x3c2904,0x3d2a02]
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
  k < 5656 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5632 : ∀ i : Fin 24, validPacked (5632+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5656) : validPacked i := by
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
  have hh := validCert_5632 ⟨i-5632,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨512,37,384,64⟩
def refs0 : Array ℕ := #[0xe000d000c000b000a00090009000800070006000500040003000200010000,0x1c001b001a001900190018001700160015001400140013001200110010000f,0x2800270026002600250024002300220021002100200020001f001e001e001d,0x33003300320032003100300030002f002e002d002c002b002b002a002a0029,0x40003f003e003e003d003d003c003b003b003a003900380037003600350034,0x49004800480048004700460046004500450044004400440043004200410041,0x520051005000500050004f004f004f004e004d004d004d004c004b004a0049,0x56005500540054005400540054005400530053005300530053005200520052,0x58005800570057005700570057005700570055005500560056005500550056,0x5c005c005b005a005a005a005a005900590059005900590059005900590058,0x62006200610060006000600060005f005f005e005e005d005d005d005d005c,0x6a006a00690068006700670067006600660066006600650065006400640063,0x740073007300720072007100710070006f006f006f006e006d006c006c006b,0x80007f007e007d007c007b007b007a007a0079007900780077007700760075,0x8c008c008b008a008900880087008600850084008400830083008200810080,0x980097009700960095009400940093009200910090008f008f008e008e008d,0xa400a400a300a300a200a100a0009f009e009d009c009b009b009a009a0099,0xaf00af00ae00ad00ad00ac00ac00ab00aa00a900a900a800a700a700a600a5,0xba00b900b800b800b700b600b600b500b400b300b300b300b200b100b100b0,0xc600c500c400c300c300c200c100c100c000bf00bf00be00bd00bc00bb00ba,0xd300d200d100d100d000cf00ce00cd00cd00cc00cb00ca00c900c800c800c7,0xdf00de00de00dd00dc00db00db00da00d900d900d800d700d600d500d400d3,0xec00eb00ea00e900e800e800e700e700e600e500e400e300e200e100e000e0,0xf700f600f500f500f400f300f300f200f200f100f100f000ef00ee00ed00ed,0x10101010100010000ff00fe00fe00fd00fd00fc00fb00fb00fb00fa00f900f8,0x109010801070107010601050105010501040104010301030103010201020102,0x110010f010f010f010f010e010e010e010d010d010d010c010c010b010a0109,0x112011201120112011201120111011101110111011101100110011001100110,0x116011601160116011501150114011501150114011401140113011301120112,0x11b011b011a0119011901190118011801180118011701170117011701170116,0x122012201220121012101210120011f011e011e011e011d011c011c011c011b,0x12d012c012c012b012a01290129012801270126012601250125012501240123,0x1390138013801370136013501350134013301320132013101300130012f012e,0x14501450144014301430142014201410140013f013e013d013c013b013b013a,0x151015101500150014f014e014d014c014b014b014a01490148014701470146,0x15f015e015d015c015c015b015a015901580157015701560155015401530152,0x16a016a01690168016801670167016701660165016401630162016101610160,0x1760175017501740174017301720172017101700170016f016e016d016c016b,0x1810180017f017f017e017d017d017c017c017b017a017a0179017801780177,0x18c018c018b018b018a01890189018801880187018601850184018301830182,0x1950194019401930193019201920191019101900190018f018f018e018e018d,0x19d019d019c019b019b019a019a019901990198019801970197019601960196,0x1a601a501a401a401a401a301a301a301a201a101a101a001a0019f019e019e,0x1b001af01ae01ad01ac01ac01ac01ab01aa01aa01a901a901a801a801a701a6,0x1b901b801b801b701b701b601b601b601b501b401b401b301b301b201b101b0,0x1bf01bf01be01be01be01bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01ba,0x1c601c501c501c401c401c401c401c301c201c201c101c101c101c001c001bf,0x1cf01ce01cd01cd01cd01cc01ca01cb01cb01ca01c901c801c801c701c701c7,0x1d701d601d601d501d401d401d401d301d301d201d101d101d101d001cf01cf,0x1de01df01de01dd01dc01dc01dc01db01db01da01da01d901d801d801d801d7,0x1e901e901e801e701e601e601e501e501e401e401e301e301e201e201e101e0,0x1f301f201f101f101f001ef01ef01ee01ee01ed01ed01ec01eb01eb01eb01ea,0x1ff01ff01fe01fd01fc01fb01fb01fa01f901f801f701f701f601f501f501f4,0x20c020b020b020a020902080207020602060205020402030202020102010200,0x219021802180217021602150214021302130212021202110210020f020e020d,0x22702260226022502240223022202210220021f021e021d021c021b021b021a,0x2340233023202310230022f022f022e022e022d022c022b022a022902290228,0x240023f023f023e023d023c023c023b023a0239023902380237023602360235,0x24f024e024d024c024b024b024a024902480247024602450244024302420241,0x25902590258025702570256025602550255025402530252025102500250024f,0x26402630263026202610260025f025f025f025e025e025d025c025b025b025a,0x26b026b026a0269026802680267026602660266026602650265026402640264,0x26e026f026e026e026e026d026d026d026d026d026c026c026c026c026c026b,0x2740274027302730273027302720272027202720271027102710270026f026e,0x279027802780277027702770277027602760276027502750275027502740274,0x27f027e027e027d027d027d027c027c027b027b027b027a027a027a02790279,0x2880288028702860285028402840283028302820282028102800280027f027f,0x291029102910290028f028e028e028d028d028d028c028c028b028a02890288,0x29b029a029a0299029902980298029702970296029502940294029302920292,0x2a802a702a602a502a402a402a302a202a102a102a0029f029e029d029c029b,0x2b402b402b302b202b102b002b002af02ae02ad02ad02ac02ab02aa02a902a8,0x2c002bf02bf02be02bd02bc02bb02ba02ba02b902b902b802b702b602b602b5,0x2cc02cb02cb02ca02c902c802c702c602c502c502c402c402c302c202c202c1,0x2d802d702d602d502d402d302d202d102d102d002cf02cf02ce02ce02ce02cd,0x2e702e602e602e502e402e302e202e102e002df02de02dd02dc02db02da02d9,0x2f302f202f102f002ef02ef02ee02ed02ec02eb02eb02ea02e902e902e802e8,0x2ff02fe02fe02fd02fc02fb02fa02f902f902f802f802f702f602f502f402f4,0x30a030903080308030703070306030603050305030403030302030203010300,0x3160315031403140313031303130312031103100310030f030e030d030c030b,0x31e031e031e031d031c031c031b031a031a0319031803180317031703170316,0x32603260325032503250324032403230323032303220321032103210320031f,0x32a032a03290329032903290329032903280328032803280328032803270327,0x32b032b032b032b032b032b032a032a032a032a032a032a032a032a032a032a,0x330032f032f032f032f032e032e032d032d032d032c032c032c032c032c032b,0x338033703370336033403350334033403330332033203320331033103300330,0x34403430343034203410340033f033f033e033d033c033b033a033a03390338,0x3510350034f034e034e034d034d034c034b034a034903480347034703460345,0x35e035d035c035b035a03590358035703570356035503540354035303530352,0x36b036a036903680367036703660365036403630362036103600360035f035f,0x3780377037603750374037403730372037203710370036f036e036d036c036b,0x385038403830382038103800380037f037e037e037d037c037c037b037a0379,0x392039103910390038f038e038e038d038b038c038b038a0389038803870386,0x39f039e039d039c039b039a039a039903980398039703960396039503940393,0x3ab03aa03aa03a903a903a803a703a603a503a403a303a203a103a103a003a0,0x3b603b503b503b403b303b203b103b103b003af03af03ae03ae03ad03ac03ac,0x3c003bf03bf03bf03be03bd03bd03bd03bc03bb03ba03b903b803b703b703b6,0x3cc03cb03ca03ca03c903c803c703c603c603c503c403c403c303c203c103c1,0x3d703d603d503d403d403d303d303d203d103d103d003cf03cf03ce03ce03cd,0x3e103e003df03df03de03de03dd03dc03dc03db03da03d903d903d903d803d7,0x3e903e903e803e803e703e703e703e603e603e603e503e403e203e303e203e1,0x3ee03ed03ed03ed03ec03ec03ec03ec03eb03eb03eb03ea03ea03ea03ea03e9,0x3f203f203f203f103f103f103f103f003f003f003f003ef03ef03ef03ee03ee,0x3f703f703f703f603f603f603f603f603f503f503f503f403f303f303f303f3,0x3fd03fd03fd03fc03fc03fc03fc03fb03fb03fa03fa03f903f803f803f803f8,0x4070407040604050404040304030402040204010401040003ff03ff03fe03fe,0x41104100410040f040e040d040c040c040b040b040a040a0409040904080408,0x41f041e041e041d041c041b041a041904180417041704160415041404130412,0x42e042d042c042b042a04290428042704260425042404230422042204210420,0x43c043b043b043a04390438043704360435043404330432043104300430042f,0x44b044a04490448044704470446044504440443044204410440043f043e043d,0x4590458045704560455045404530452045104500450044f044e044d044c044c,0x46604650464046304630462046104610460045f045e045d045c045c045b045a,0x47104700470046f046f046e046d046c046b046a046a04690469046804680467,0x47d047c047b047a047a04790478047704770476047504740473047304720472,0x487048704860485048504840483048204820481048104800480047f047f047e,0x4900490048f048e048e048d048d048c048c048b048b048a048a048904880488,0x499049804980497049704960495049404940493049304930493049204920491,0x4a004a0049f049e049e049e049d049c049c049c049b049b049b049a04990499,0x4a604a604a604a504a504a504a404a404a304a304a304a204a204a204a104a0,0x4ae04ae04ad04ac04ac04ab04ab04aa04aa04aa04a904a804a804a704a704a7,0x4b804b804b704b604b504b504b404b304b204b204b104b104b004b004af04ae,0x4c004c004bf04be04bd04bd04bc04bc04bb04bb04ba04b904b904b904b904b8,0x4c904c904c804c704c604c604c604c504c504c404c404c304c204c204c104c0,0x4d204d104d104d104d004cf04ce04cd04cd04cc04cc04cc04cb04cb04ca04ca,0x4dd04dc04dc04db04db04da04da04d904d804d804d704d604d504d504d404d3,0x4e904e804e704e604e504e504e404e404e304e204e204e104e004df04de04de,0x4f604f504f504f404f304f204f104f004ef04ee04ed04ec04ec04eb04eb04ea,0x5010501050004ff04ff04fe04fd04fc04fb04fa04f904f804f704f6]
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

def localPhase1 : Phase := ⟨549,37,384,64⟩
def refs1 : Array ℕ := #[0xf000d000c000b000a00090009000800070006000500040003000200010000,0x1c001b001a050400190503001700170015050200140013001200110011000f,0x50b0028050a0026050900240508002205070021050600200505001e001e001d,0x5100033050f00320031003000300030002e050e002c050d002b050c050c0029,0x400040003e003e0513003d003d003b003b0512003905110037003600360034,0x49051500480048004700460046004500450044004400440043004205140041,0x520051005005160516004f004f004f004e004d004d004d004c004b004a0049,0x55005500540054005400540054005400530053051705170517005200520052,0x59005905180518051805180518051800570055005500550055005500550055,0x5d005d05190519005b005b005b005b005a005a005a005a005a005a005a0059,0x51e0063051d051c051b051b051b051b0060051a051a051a005e005e005e005e,0x52705260525052405230523006805220522052105210520051f051f051f051e,0x53205310530052f052e052d052d052c052c00700070052b052a052905290528,0x53e053d053d053c053b053a0539053805370536053605350535007805340533,0x5490548054705470546054605450544054405430543054205410540053f053e,0x55505540554055300960552055205510550054f054e054d054d054c054b054a,0x5600560055f00a3055e055d055c055b009e055a05590558009b055705570556,0xaf00af00ae00ad00ad00ac00ac00ab00aa05630563056200a700a700a60561,0x565056400ad00ad00b700b600b600b500b400b300b300b300b200b100b100b0,0xc600c500c5056b056b056a056900c100c000bf00bf00be0568056705660565,0x578057705760575057405730572057105710570056f00cb056e056d056d056c,0x58205810580057f057f057e057e057d057c057c057b057b057a057905790578,0x58c058c058b058b058a05890588058805870587058605850584058305830583,0x5980597059605960595059405930592059105900590058f058e058d058d058d,0x5a005a0059f059f059e059e059e059d059d059c059c059c00fc059b059a0599,0x5a6010a010a010a05a505a505a5010605a405a405a305a3010405a205a205a1,0x111011101100110011005a905a805a805a805a8010e010e010e05a605a705a6,0x113011301130113011301130113011301120112011201120112011101110111,0x5ad05ad05ad05ad05ac05ac05ab05ac05ac05ab05ab05ab05aa05aa05aa05aa,0x5b005b001190119011901190118011805af05af05ae05ae05ae05ae05ae05ad,0x12205b205b20121012105b1011f011f011e011e011e011c011c011c011c011b,0x12d05b3012c012b012a01290129012801270126012601250125012501230123,0x13901380138013701370135013505b4013301330132013101300130012f012e,0x5b701450144014301430142014205b601400140013e013e013c05b505b5013a,0x151015105ba015005b9014e014e014c05b8014b014a01490149014701470146,0x15f015e015d015c015c015b015a015a015805bb015701560155015401540152,0x16a016a01690168016801670167016701660165016401630162016101610160,0x176017505bf0174017405be0172017205bd0170017005bc016e016c016c016b,0x18105c605c505c505c4017d017d05c305c3017b017a05c205c10178017805c0,0x5cf05cf05ce05ce05cd05cc05cc05cb05cb05ca018505c905c805c705c70181,0x5db05da05da05d905d905d805d805d705d605d505d405d305d305d205d105d0,0x5e305e305e205e205e105e005e005df05df05de05de05dd05dd05dc05dc05dc,0x5ed05ed05ec05eb05eb05ea05e905e905e805e805e705e605e605e505e505e4,0x5f305f405f305f205f105f105f005f005ef05ef05ef05ef05ee05ee05ee05ed,0x1bc05fd05fc05fc05fb05fb05fb01b801b805fa05f905f805f705f605f605f5,0x1c201c101c101c101c001c001c001bf01bf01bf01be01be01bd01bd01bd01bc,0x601060106000600060001c601c601c605ff05ff05ff05fe05fe05fe01c201c2,0x60a060906090609060806070607060606040605060406030603060306030602,0x61106100610060f060e060e060e060d060d060d060c060c060c060b060b060a,0x618061906180617061606160616061506140613061306130612061206120611,0x6240623062206220621062106200620061f061f061e061d061c061c061b061a,0x1f3062d062c062c062b062a062a062906290628062806270626062606260625,0x1ff063301fd01fd063201fb01fb063101f801f801f7063001f6062f062f062e,0x20c020b0637020a063602080207020602060204020402030635020102010634,0x219021802180217021602150214021302130212021206380210020e020e020d,0x22702260226022502240223022202210220021f021e021d021c021b021b021a,0x2340233023202310230022f022f022e022e022d022c022b022a022902290228,0x240023f023f023e023d023c023c023b023a0239023902380237023602360235,0x24f024e024d024c024b024b024a024902480247024602450244024302420241,0x63d063d02570257063c063b063b0255063a063902530252025102500250024f,0x64506440644064306420641064006400640025d025d063f063e025a025a025a,0x64a064a06490649064806480648064706470647064706460646064506450645,0x64e064f064e064d064d064c064c064c064c064c064b064b064b064b064b064a,0x6520652065106510651027402740274027402730273027302730650064f064e,0x657065606560655065406540654065306530653065302770277027706520652,0x65e065d065d065d065c065c065b065b065b065a065a06590658065806570657,0x6670667066606650665066406640663066306620661066106600660065f065e,0x673067306730672067106700670066f066e066e066d066c066b066a06690668,0x67e067d067d067c067b067a067a067906790678067706760676067506740674,0x68c068b068a068906880687068606860685068406830683068206810680067f,0x69706970696069506940693069306920691069102ae0690068f068e068e068d,0x6a306a206a206a106a0069f069e069d069d069c069c069b069a069906990698,0x2cc02cb02cb02ca02c802c802c702c602c502c502c402c402c306a506a506a4,0x2d802d702d702d502d402d302d302d102d102d002cf02cf02ce02ce02ce02cd,0x6ac06ab02e606aa02e402e302e302e102e106a902de06a806a702db02da06a6,0x6b506b406b306b206b106b102ee02ee02ec06b006b006af06ae02e906ad06ad,0x6bf06be06be02fe06bd06bc06bb06ba06ba06b906b906b806b702f606b606b6,0x6c7030a06c606c606c506c506c406c406c306c306c2030406c106c106c00301,0x6d006cf06ce06ce06cd06cd06cd06cc031206cb06cb031006ca06c906c806c8,0x31f031f031f06d3031d031d06d2031b031b03190319031906d106d106d106d0,0x326032603250325032503240324032403230323032206d506d50321032106d4,0x32a032a03290329032903290329032903280328032803280328032803270327,0x32b032b032b032b032b032b032a032a032a032a032a032a032a032a032a032a,0x330032f032f032f032f032e032e032d032d032d032c032c032c032c032c032b,0x339033703370336033403350334033403330332033203320331033103300330,0x6d8034403440342034206d703400340033e033e06d6033b033b033b03390339,0x6df035106de06dd06dd06dc06dc06db034c06da034a06d90348034803460346,0x6e906e8035d06e7035b06e6035906e5035706e406e306e206e206e106e106e0,0x6f306f206f1036806f0036706ef06ee036506ed036306ec06eb06eb06ea06ea,0x6fb03770377037506fa06fa037306f9037206f806f706f606f5036e06f406f3,0x385038407000382038106ff0380037f06fe037e037d06fd037c06fc037a0379,0x392039103910390038f038e038e038d038b038c038b038a0389038803870387,0x39f070707060705070407030703070203980398039703960396070103930393,0x70d070c070c070b070b070a0709070803a503a403a303a203a103a103a003a0,0x719071807180717071607150714071407130712071207110710070f070e070e,0x72407230723072307220721072107210720071f071e071d071c071b071b071a,0x7310730072f072f072e072d072c072b072a0729072807280727072607250725,0x73d073c073b073b073a07390739073807370736073507350734073307330732,0x746074507450744074403e007430743074207420741074107400740073f073e,0x3eb03eb03eb03ea074d074c074c074c074b074b074b074a0749074807470747,0x74e03ef03ef03ef03ef03ee03ee03ee03ed03ed03ed03ed03ec03ec03ec03ec,0x7520752075207510751075007500750075007500750074f074f074f074e074e,0x756075607560755075507550755075507540754075407540753075307530753,0x75c075c075c075a075b075a075a075907590758075807580757075707570757,0x40707650764076307620761076107600760075f075f075e075e075e075d075d,0x76c04100410076b040d040d076a076a040b0769076807680409076707660766,0x41f041e041e041d041c041b041a041904180417041704160415076e076d0412,0x42e042d042c042b042a04290428042704260425042404230422042204210420,0x43c043b043b043a04390438043704360435043404330432043104300430042f,0x44b044a04490448044704470446044504440443044204410440043f043e043d,0x770045804570456045504540453076f045104500450044f044e044d044c044c,0x46607730464046307720462046107710460045e045e045d045c045c045a045a,0x77b077a077a046f07790778046d046c0777046a046a07760776046807750774,0x78507840783078207820478078107800780077f0474077e077d077d077c077c,0x78e078e078d078d078d078c078b078a078a0789078907880788078707860785,0x7960796079507940794079307930793079307920792079107910790078f078f,0x79e079d079d079d079c079a079b079a07990798079807980798079707970797,0x7a607a607a507a507a407a407a407a307a207a207a207a107a107a0079f079e,0x4a907ab07ab07ab04a704a707aa07aa07a907a907a807a807a804a407a707a7,0x7b407b307b207b207b107b107b107b007b007ae07af07ae07ad07ac07ac04a9,0x7bc07bc07bc07bb07ba07ba07b907b907b807b707b707b707b607b607b507b4,0x7c507c507c407c407c307c307c307c207c107c107c007bf07bf07be07be07bd,0x7cf07cf07ce07cd07cc07cc07cc07cb07ca07c907c907c907c807c807c707c6,0x7d907d807d807d807d707d607d507d407d407d307d307d307d207d107d007d0,0x7e307e207e207e107e107e007e007df07de07de07dd07dc07db07db07da07da,0x7ee07ed07ec07eb07ea07ea07e907e907e807e707e707e607e507e507e407e4,0x7f404f504f507f307f204f204f107f104ee04ee04ed07f007f004eb04eb07ef,0x501050107f704ff04ff07f604fd07f504fb04fa04f904f804f704f6]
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

def localPhase2 : Phase := ⟨512,37,448,32⟩
def refs2 : Array ℕ := #[0x806080508040803080208010801080007ff07fe07fd07fc07fb07fa07f907f8,0x81308120812081108110810080f080e080d080c080c080b080a080908080807,0x820081f081e081e081d081c081b081a08190818081708170816081508150814,0x82b082b082a082a082908280828082708260825082408230823082208220821,0x8370836083508350834083408330832083208310830082f082e082e082d082c,0x841084008400840083f083e083e083d083d083b083c083b083a083908380838,0x849084808480848084808470847084708460844084508440843084208410841,0x84e084d084c084c084c084c084c084c084a084a084b084a084a084908490849,0x851085108510851085108510851085108510850084d084f084f084d084d084e,0x856085608550854085408540854085308530853085208520852085208520851,0x85c085c085c085b085b085b085b085a085a0859085808570857085708570856,0x8650865086408630862086208610860086008600860085f085f085e085e085d,0x86f086f086e086d086d086c086c086b086a086a086a08690868086708670866,0x87b087a08790878087708760876087508750874087408730872087208710870,0x88708870886088508840883088208810880087f087f087e087e087d087c087b,0x8930892089208910890088f088f088e088d088c088b088a088a088908890888,0x89f089f089e089d089c089b089b089a08990898089708960896089508950894,0x8aa08aa08a908a808a808a708a708a608a508a408a408a308a208a208a108a0,0x8b608b508b408b408b308b208b208b108b008af08ae08ae08ad08ac08ac08ab,0x8c108c008bf08be08be08bd08bc08bc08bb08ba08ba08b908b808b708b708b6,0x8ce08cd08cc08cc08cb08ca08ca08c908c908c808c708c608c508c408c308c2,0x8da08d908d908d808d708d608d608d508d408d408d308d208d108d008cf08ce,0x8e808e708e608e508e408e408e308e308e208e108e008df08de08dd08dc08db,0x8f308f208f108f108f008ef08ef08ee08ee08ed08ed08ec08eb08ea08e908e9,0x8fd08fd08fc08fc08fb08fa08fa08f908f908f808f708f708f708f608f508f4,0x90409040903090309020901090109010900090008ff08ff08ff08fe08fe08fe,0x90b090a090a0909090909080908090809070907090709060906090509050904,0x90e090e090e090e090e090e090d090d090d090d090d090b090b090b090c090b,0x91109110911091109100910091009100910091009100910090f090f090e090e,0x916091609150914091409140913091309130913091209120912091209120911,0x91e091d091d091c091c091c091b091a09190919091909180917091709170916,0x92a09290929092809270927092609250924092309230922092209210920091f,0x9350934093409330932093109310930092f092e092e092d092c092c092c092b,0x94109410940093f093f093e093e093d093c093b093a09390938093709370936,0x94d094d094c094c094b094a0949094809470947094609450944094309430942,0x95b095a095909580958095709560955095409530953095209510950094f094e,0x9660966096509640964096309630963096209610960095f095e095d095d095c,0x9720971097109700970096f096e096e096d096c096c096b096a096909680967,0x97e097d097c097b097a09790979097809780977097609760975097409740973,0x98909890988098809870986098609850985098409830982098109800980097f,0x9920991099109900990098f098f098e098e098d098d098c098c098b098b098a,0x99a099a09990998099809970997099609960995099509940994099309930993,0x9a201a509a109a109a109a009a009a0099f099e099e099d099d099c099b099b,0x1b001ae01ae01ad01ac01ac01ac01ab01aa01aa01a909a409a301a801a709a2,0x9ab09aa09aa09a909a909a809a809a809a709a609a601b301b301b309a501b0,0x9b101bf09b009b009b009af09af09ae09ae09ae09ad09ad09ad09ac09ac09ac,0x1c601c501c501c401c401c401c401c301c201c201c101c101c101c001c009b1,0x9b401ce09b309b309b309b201cb01cb01cb01cb01c901c801c801c701c701c7,0x1d701d601d601d501d401d401d401d301d301d201d101d101d101d001cf09b4,0x1de01df01de01dd01dc01dc01dc01db01db01da01da01d901d801d801d801d7,0x1e901e901e801e701e601e601e501e501e401e401e301e301e201e201e101e0,0x1f201f209b709b709b609b501ef01ee01ee01ed01ed01ec01eb01eb01eb01ea,0x1ff01ff01fe01fd01fc01fb01fb01fa01f901f801f701f701f601f501f509b8,0x20c020b020b09bf09be020809bd09bc09bc09bb09ba0203020209b902010200,0x9c409c309c309c209c109c00214021302130212021202110210020f020e020d,0x22709ca0226022502240223022202210220021f09c909c809c709c609c609c5,0x2340233023309d309d209d109d109d009d009cf09ce09cd09cc09cb09cb0228,0x9dc09db09db09da09d909d809d809d709d609d509d50238023709d402360235,0x9e909e809e709e609e509e509e409e309e209e1024609e009df024309de09dd,0x9f109f109f009ef09ef09ee025609ed09ed0254063909ec09eb09ea09ea09e9,0x9fa09f909f909f909f809f809f709f709f709f609f609f509f409f309f309f2,0xa010a010a00026b09ff09fe09fd09fc09fc09fc09fc09fb09fb09fa09fa09fa,0xa050a050a05026f026f0a040a030a030a030a030a020a020a020a020a020a01,0xa0b0a0b0a090a0a0a0a0a090a080a080a080a080a070a070a070a060a050a05,0xa110a100a100a0e0a0e0a0f0a0e0a0d0a0d0a0d0a0c0a0c0a0c0a0c0a0b0a0b,0xa170a160a160a150a150a150a140a140a130a130a130a120a120a120a110a11,0xa210a210a200a1f0a1e0a1d0a1c0a1b0a1b0a1a0a1a0a190a180a180a170a17,0xa2a0a2a0a2a0a290a280a270a270a260a260a250a240a240a230a220a220a21,0xa340a330a330a320a320a310a310a300a300a2f0a2e0a2d0a2d0a2c0a2b0a2b,0xa400a3f0a3f0a3e0a3d0a3d0a3c0a3b0a3a0a3a0a390a380a370a360a350a34,0xa4c0a4c0a4b0a4a0a490a480a480a470a460a450a450a440a430a420a410a40,0xa580a570a570a560a550a540a530a520a520a510a510a500a4f0a4e0a4e0a4d,0xa650a640a640a630a620a610a600a5f0a5e0a5d0a5c0a5c0a5b0a5a0a5a0a59,0xa710a700a6f0a6e0a6d0a6c0a6b0a6a0a6a0a690a680a680a670a670a670a66,0xa810a800a7f0a7e0a7d0a7c0a7b0a7a0a790a780a770a760a750a740a730a72,0xa8d0a8c0a8b0a8a0a890a890a880a870a860a850a850a840a830a830a820a82,0xa990a980a980a970a960a950a950a940a940a930a920a910a900a8f0a8e0a8e,0xaa40aa30aa20aa20aa10aa10aa00aa00a9f0a9f0a9e0a9d0a9c0a9c0a9b0a9a,0xaaf0aae0aae0aae0aad0aad0aac0aab0aaa0aa90aa90aa80aa70aa60aa60aa5,0xab70ab70ab70ab60ab50ab50ab40ab30ab30ab20ab10ab10ab00ab00ab00aaf,0xac00ac00abf0abe0abe0abd0abc0abb0abb0abb0abb0aba0aba0aba0ab90ab8,0xac10ac10ac10ac10ac10ac10ac10ac1032d032d032c032c032c032c032c032c,0xac30ac30ac20ac20ac20ac20ac20ac20ac20ac20ac20ac20ac20ac20ac10ac1,0xac80ac70ac70ac70ac70ac60ac60ac40ac40ac50ac40ac40ac40ac40ac40ac3,0xacf0ace0acd0acd0acc0acc0acc0acc0acb0aca0aca0aca0ac90ac90ac80ac8,0xada0ad90ad90ad80ad70ad60ad50ad50ad40ad30ad30ad20ad10ad10ad00acf,0xae80ae70ae60ae50ae50ae40ae40ae30ae20ae10ae00adf0ade0add0adc0adb,0xaf40af30af20af10af00aef0aee0aed0aed0aec0aec0aeb0aeb0aea0aea0ae9,0xb020b010b000aff0afe0afe0afd0afc0afb0afa0af90af80af70af60af50af5,0xb0e0b0d0b0c0b0b0b0a0b0a0b090b080b080b070b070b060b050b040b030b02,0xb1b0b1a0b190b180b170b160b160b150b140b140b130b120b120b110b100b0f,0xb280b270b270b260b250b240b240b230b210b220b210b200b1f0b1e0b1d0b1c,0xb350b340b330b320b310b300b300b2f0b2e0b2e0b2d0b2c0b2c0b2b0b2a0b29,0xb400b3f0b3f0b3e0b3e0b3d0b3c0b3c0b3b0b3a0b390b380b370b370b360b36,0xb4a0b490b490b480b470b470b460b460b450b440b440b430b430b420b410b41,0xb550b540b530b530b520b510b510b510b500b4f0b4e0b4d0b4c0b4b0b4b0b4a,0xb610b600b5f0b5f0b5e0b5d0b5c0b5b0b5b0b5a0b590b590b580b570b570b56,0xb6c0b6b0b6b0b6a0b6a0b690b690b680b670b670b660b650b650b640b630b62,0xb760b750b740b740b730b730b720b710b710b700b6f0b6e0b6e0b6e0b6d0b6c,0x3e903e903e803e803e703e703e703e603e603e603e503e503e303e303e30b76,0xb790b7803ed0b780b7703ec03ec03ec03eb03eb03eb03ea03ea03ea03ea03e9,0xb7f0b7e0b7e0b7d0b7d0b7d0b7d0b7c0b7c0b7c0b7b0b7a0b7a0b7a0b790b79,0xb860b860b860b850b850b850b840b840b830b830b830b820b800b800b810b80,0xb8e0b8e0b8d0b8c0b8c0b8c0b8c0b8b0b8b0b8a0b890b880b870b870b870b87,0xb980b980b980b970b960b950b940b930b930b920b920b910b900b900b8f0b8f,0xba30ba20ba10ba00b9f0b9e0b9d0b9d0b9c0b9c0b9b0b9b0b9a0b9a0b990b99,0xbb00baf0baf0bae0bad0bac0bab0baa0ba90ba80ba80ba70ba60ba50ba50ba4,0xbbe0bbd0bbc0bbb0bba0bb90bb80bb70bb60bb50bb50bb40bb30bb30bb20bb1,0xbcb0bca0bca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc10bc00bc00bbf,0xbda0bd90bd80bd70bd60bd50bd40bd30bd20bd10bd10bd00bcf0bce0bcd0bcc,0xbe80be70be60be50be40be30be30be20be10be00bdf0bde0bdd0bdc0bdb0bdb,0xbf50bf40bf30bf20bf20bf10bf00bf00bef0bee0bed0bec0beb0beb0bea0be9,0xc010c000c000bff0bff0bfe0bfd0bfc0bfb0bfa0bf90bf80bf80bf70bf70bf6,0xc0d0c0c0c0b0c0a0c0a0c090c080c070c070c060c050c040c030c030c020c02,0xc170c170c160c150c150c140c130c120c120c110c110c100c100c0f0c0f0c0e,0xc200c200c1f0c1e0c1e0c1d0c1d0c1c0c1c0c1b0c1b0c1a0c1a0c190c180c18,0xc290c280c280c270c270c260c250c240c240c230c230c230c230c220c220c21,0xc310c310c300c2f0c2f0c2f0c2e0c2d0c2d0c2d0c2c0c2b0c2b0c2a0c290c29,0xc370c370c370c360c360c360c350c350c340c340c340c330c330c330c320c31,0xc3e0c3e0c3e0c3d0c3d0c3c0c3c0c3b0c3b0c3b0c3a0c390c390c380c380c38,0xc470c470c460c450c440c440c440c430c420c420c410c410c400c400c3f0c3e,0xc4e0c4e0c4d0c4c0c4b0c4b0c4a0c4a0c490c490c490c480c480c480c480c47,0xc560c560c560c550c540c540c540c530c530c520c510c500c4f0c4f0c4f0c4e,0xc5f0c5e0c5d0c5d0c5c0c5b0c5b0c5a0c5a0c590c590c590c580c580c570c57,0xc6a0c690c690c680c680c670c660c650c640c640c640c630c620c620c610c60,0xc760c750c750c740c730c730c720c710c700c6f0c6f0c6e0c6d0c6c0c6b0c6b,0xc820c810c810c800c7f0c7e0c7e0c7d0c7c0c7b0c7a0c790c790c780c780c77,0x7f807f80c8d0c8d0c8c0c8b0c8b0c8a0c890c880c870c860c850c840c830c82]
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

def localPhase3 : Phase := ⟨512,37,480,32⟩
def refs3 : Array ℕ := #[0xc9d0c9c0c9b0c9a0c990c980c970c960c950c940c930c920c910c900c8f0c8e,0xcab0caa0caa0ca90ca90ca80ca70ca60ca50ca40ca30ca20ca10ca00c9f0c9e,0xcb70cb60cb50cb50cb40cb30cb20cb10cb00cb00caf0caf0cae0cad0cad0cac,0xcc20cc20cc10cc10cc00cbf0cbf0cbe0cbd0cbc0cbb0cba0cba0cb90cb90cb8,0xccf0cce0ccd0ccd0ccc0ccc0ccb0cca0cca0cc90cc80cc70cc60cc50cc40cc3,0xcd90cd80cd80cd80cd70cd60cd60cd50cd50cd30cd40cd30cd20cd10cd00cd0,0xce10ce00ce00ce00ce00cdf0cdf0cdf0cde0cdc0cdd0cdc0cdb0cda0cd90cd9,0xce60ce50ce40ce40ce40ce40ce40ce40ce30ce30ce20ce20ce20ce10ce10ce1,0xce80ce80ce80ce80ce80ce80ce80ce80ce80ce70ce50ce60ce60ce50ce50ce6,0xced0ced0cec0ceb0ceb0ceb0cea0ce90ce90ce90ce90ce90ce90ce90ce90ce8,0xcf40cf40cf30cf20cf20cf10cf10cf00cf00cef0cef0cee0cee0cee0cee0ced,0xcfd0cfc0cfb0cfa0cf90cf90cf90cf80cf80cf80cf80cf70cf70cf60cf60cf5,0xd070d070d070d060d060d050d050d040d030d030d030d020d010d000cff0cfe,0xd140d130d120d110d100d0f0d0f0d0e0d0e0d0d0d0c0d0b0d0a0d0a0d090d08,0xd1f0d1f0d1e0d1d0d1c0d1b0d1a0d190d180d170d170d160d160d150d150d14,0xd2a0d290d290d280d270d260d260d250d240d230d230d220d220d210d210d20,0xd350d350d340d340d330d320d320d310d300d2f0d2e0d2d0d2d0d2c0d2c0d2b,0xd410d400d3f0d3e0d3e0d3d0d3d0d3c0d3b0d3a0d3a0d390d380d380d370d36,0xd4d0d4c0d4b0d4b0d4a0d490d490d480d470d460d460d460d450d440d430d42,0xd580d570d560d550d550d540d530d530d520d510d510d500d4f0d4e0d4e0d4d,0xd640d630d620d620d610d600d600d5f0d5f0d5e0d5d0d5c0d5b0d5a08c40d59,0xd700d6f0d6f0d6e0d6d0d6c0d6c0d6b0d6a0d6a0d690d680d670d660d650d64,0xd7d0d7c0d7b0d7a0d790d790d780d780d770d760d750d740d730d7208db0d71,0x8f30d870d860d860d850d840d840d830d830d820d820d810d800d7f0d7e0d7e,0xd8a08fd08fc0d890d8808fa08fa08f908f908f808f708f708f708f608f608f4,0xd910d910d900d900d8f0d8e0d8e0d8e0d8d0d8d0d8c0d8c0d8c0d8b08fe0d8b,0x90b09090909090909090d950d950d950d940d940d940d930d930d920d920d91,0x90e090e090e090e090e090e090d090d090d090d090d090b090b090b090b090b,0xd9609110911091109100910091009100910091009100910090f090f090e090e,0xd9b0d9b0d9a0d990d990d9909130d980d98091309120d970d97091209120d96,0x91e091e091e0da10da10da10da00d9f0d9e0d9e0d9e0d9d0d9c0d9c0d9c0d9b,0x92a092909290928092709270927092509240da30da30922092209220da2091f,0x9350934093409330932093109310930092f092e092e092d092c092c092c092b,0x94109410940093f093f093e093e093d093c093b093a09390938093709370936,0x94d094d094c094c094b094a0949094809470947094609450944094309430942,0x95b095a095909580958095709560955095409530953095209510950094f094e,0x9660da70da6096409640da50da5096309620da40960095f095e095d095d095c,0xdb20db10db10db00db00daf0dae0dae0dad0dac0dac0dab0daa0da90da80967,0xdb9097d097c097c0db8097909790db70db709770db60db60db50db40db40db3,0x989098909880988098709860986098509850984098309820981098009800dba,0x9920194099109900990098f098f098e098e098d098d098c098c098b098b098a,0x19d019d019c019b019b019a019a019901990198019809940994019601960993,0x1a601a501a401a401a401a301a301a301a201a101a101a001a0019f019e019e,0x1b001af01ae01ad01ac01ac01ac01ab01aa01aa01a901a901a801a801a701a6,0x1b901b801b801b701b701b601b601b601b501b401b401b201b201b201b101b0,0x1bf0dbb01be01be01be01bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01ba,0xdc20dc10dc10dc00dc00dc00dc00dbf0dbe0dbe0dbd0dbd0dbd0dbc0dbc01bf,0x1cf0dc601cd01cd01cd01cc01ca01ca01ca01ca0dc50dc40dc40dc30dc30dc3,0xdcf0dce0dce0dcd0dcc0dcc0dcc0dcb0dcb0dca0dc90dc90dc90dc80dc701cf,0xdd60dd60dd60dd5059205920dd40dd30dd30dd20dd20dd10dd00dd00dd00dcf,0xddf0ddf0dde0ddd0ddc0ddc0ddb0ddb0dda0dda0dd90dd90dd80dd80dd70dd7,0xde90de90de80de80de70de60de60de50de50de40de40de30de10de20de10de0,0xdf60df60df50df40df30df20df10df00def0dee0ded0ded0dec0deb0deb0dea,0xe040e030e020e010e000dff0dfe0dfd0dfd0dfc0dfb0dfa0df90df80df80df7,0xe0e00b300b300b200b10e0d0e0c0e0b0e0b0e0a0e0a0e090e080e070e060e05,0xe1d0e1c0e1c0e1b0e1a0e190e180e170e160e150e140e130e120e110e100e0f,0xe290e280e280e270e260e250e250e240e240e230e220e210e200e1f0e1f0e1e,0xe360e350e350e340e330e320e310e300e2f0e2e0e2e0e2d0e2c0e2b0e2b0e2a,0xe450e440e430e420e410e410e400e3f0e3e0e3d0e3c0e3b0e3a0e390e380e37,0xe500e500e4f0e4e0e4e0e4d0e4c0e4b0e4b0e4a0e490e480e470e460e460e45,0xe5b0e5a0e5a0e590e580e570e560e560e560e550e550e540e530e520e520e51,0xe630e630e620e610e600e5f0e5e0e5d0e5d0e5d0e5d0e5c0e5c0e5b0e5b0e5b,0xe680e680e680e670e670e660e650e650e650e650e640e640e640e640e640e63,0xe6d0e6d0e6c0e6c0e6c0e6c0e6b0e6b0e6b0e6b0e6a0e6a0e6a0e690e680e68,0xe730e720e720e710e710e710e700e6f0e6f0e6f0e6e0e6e0e6e0e6e0e6d0e6d,0xe7b0e7a0e7a0e790e790e790e780e770e750e760e750e740e740e740e730e73,0xe850e850e840e830e820e810e810e800e800e7f0e7e0e7d0e7c0e7c0e7b0e7b,0xe8f0e8f0e8f0e8e0e8d0e8c0e8c0e8b0e8b0e8b0e8a0e890e880e870e860e85,0xe9a0e990e980e970e970e960e960e950e950e940e930e920e920e910e900e90,0xea70ea60ea60ea50ea40ea30ea20ea10ea00ea00e9f0e9e0e9d0e9c0e9b0e9a,0xeb40eb40eb30eb20eb10eb00eb00eaf0eae0ead0eac0eab0eaa0ea90ea80ea7,0xec00ebf0ebf0ebe0ebd0ebd0ebc0ebb0ebb0eba0eb90eb80eb70eb60eb60eb5,0xece0ecd0ecc0ecb0eca0ec90ec80ec70ec60ec60ec50ec50ec40ec30ec20ec1,0xeda0ed90ed80ed70ed60ed50ed40ed30ed30ed20ed10ed10ed00ed00ed00ecf,0xee80ee70ee70ee60ee50ee40ee30ee20ee10ee00edf0ede0edd0edc0edc0edb,0xef40ef30ef20ef10ef00ef00eef0eee0eed0eec0eec0eeb0eea0eea0ee90ee9,0xf000eff0eff0efe0efd0efc0efb0efa0efa0ef90ef90ef80ef70ef60ef50ef5,0xf0b0f0a0f090f090f080f080f070f070f060f060f050f040f030f030f020f01,0xf180f170f170f160f140f150f140f130f120f110f110f100f0f0f0e0f0d0f0c,0xf200f200f200f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1a0f1a0f190f190f190f18,0xf250f250f240f240f240f230f2303310331033103310333033303330f220f21,0xf260f260f260f260f260f260f260ac30ac40ac50ac40ac40ac40ac40ac40ac4,0xf280f280f270f270f270f270f270f270f270f270f270f270f270f270f260f26,0xf2d0f2c0f2c0f2c0f2c0f2b0f2a0f290f290f290f290f290f290f290f290f28,0xf360f350f340f340f330f330f330f330f320f310f310f300f2f0f2e0f2d0f2d,0xf410f400f400f3f0f3e0f3d0f3c0f3c0f3b0f3a0f3a0f390f380f380f370f36,0xf4f0f4e0f4d0f4c0f4c0f4b0f4b0f4a0f490f480f470f460f450f440f430f42,0xf5b0f5a0f590f580f570f560f550f540f540f530f530f520f520f510f510f50,0xf680f670f660f650f640f640f630f620f610f600f5f0f5e0f5d0f5d0f5c0f5c,0xf750f740f730f720f710f710f700f6f0f6f0f6e0f6d0f6c0f6b0f6a0f690f68,0xf820f810f800f7f0f7e0f7d0f7d0f7c0f7b0f7b0f7a0f790f790f780f770f76,0xf8f0f8e0f8e0f8d0f8c0f8b0f8b0f8a0f890f890f880f870f860f850f840f83,0xf9c0f9b0f9b0f9a0f990f980f970f960f950f950f940f930f930f920f910f90,0xfa80fa70fa60fa50fa50fa40fa30fa30fa20fa10fa00f9f0f9e0f9e0f9d0f9d,0xfb30fb20fb20fb10fb00fb00faf0faf0fae0fad0fad0fac0fac0fab0faa0fa9,0xfbd0fbc0fbc0fbc0fbb0fba0fba0fba0fb90fb80fb80fb70fb60fb50fb40fb3,0xfc70fc60fc50fc50fc40fc30fc30fc20fc20fc10fc00fc00fbf0fbe0fbe0fbe,0xb6c0b6b0b6b0b6a0b6a0b690b690b680b670b670b660fc90fc90b640b640fc8,0x3e103e00b7403df03de0b730b720b710b710b700b6f0b6e0b6e0b6e0b6d0b6c,0xfce0fcd0fcc0fcc0fcb0fcb0fcb0fca0fca0fca03e403e403e203e203e203e1,0xfd50fd40fd40fd40fd30fd30fd20fd20fd10fd10fd10fd00fd00fd00fcf0fce,0xfdb0fdb0fda0fd90fd90fd90fd90fd80fd80fd80fd70fd60fd60fd60fd50fd5,0xfe10fe10fe10fe00fe00fe00fdf0fdf0fde0fde0fde0fdd0fdc0fdc0fdc0fdc,0xfe90fe90fe80fe70fe70fe70fe70fe60fe60fe50fe50fe40fe30fe30fe20fe2,0xff30ff30ff30ff20ff10ff00fef0fee0fee0fed0fed0fec0feb0feb0fea0fea,0xffe0ffd0ffc0ffb0ffa0ff90ff80ff80ff70ff70ff60ff60ff50ff50ff40ff4,0x100c100b100b100a100910081007100610051004100310021001100010000fff,0x101a10191018101710161015101410131012101110111010100f100f100e100d,0x1027102610261025102410231023102210211020101f101e101d101c101c101b,0x1036103510341033103210311030102f102e102d102d102c102b102a10291028,0x10441043104210411040103f103f103e103d103c103b103a1039103810371037,0x10511050104f104e104e104d104c104c104b104a104910481047104710461045,0x105c105b105b105a105a10591058105710561055105510541054105310531052,0x10681067106610651065106410631062106210611060105f105e105e105d105d,0x10721072107110701070106f106e106d106d106c106c106b106b106a106a1069,0x107b107b107a1079107910781078107710771076107510741074107310731073,0x1084108310831082108210811080107f107f107e107e107e107e107d107d107c,0x108a108a108a1089108910891088108710871087108610861086108510841084,0x109110911090108f108f108f108e108e108d108d108d108c108c108c108b108a,0x1098109810981097109710961095109410941094109410931093109210921092,0x10a110a110a0109f109e109e109e109d109c109c109b109b109a109a10991098,0x10a910a910a810a710a610a610a510a510a410a410a410a310a310a310a210a1,0x10b110b110b110b010af10af10ae10ad10ad10ac10ac10ab10aa10aa10aa10a9,0x10ba10b910b910b910b810b710b610b510b510b410b410b410b310b310b210b2,0x10c610c510c510c410c410c310c310c210c110c110c010bf10be10bd10bc10bb,0x10d210d110d010cf10ce10ce10cd10cd10cc10cb10cb10ca10c910c810c710c7,0x10df10de10dd10dc10db10da10da10d910d810d710d610d510d510d410d410d3,0xc8e0c8e10eb10eb10ea10e910e810e710e610e510e410e310e210e110e010df]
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

def localPhase4 : Phase := ⟨549,37,448,32⟩
def refs4 : Array ℕ := #[0x807080508040803080208010801080007ff07fe07fd07fc07fb07fa07f907f8,0x8130812081210ee081110ed080f080f080d10ec080c080b080a080908090807,0x10f5082010f4081e10f3081c10f2081a10f1081810f0081710ef081508150814,0x10fa082b10f9082a0829082808280828082610f8082410f7082310f610f60821,0x83708370835083510fd083408340832083210fc083010fb082e082e082e082c,0x84110fe08400840083f083e083e083d083d083b083c083b083a083908390838,0x8490848084810ff10ff08470847084708460844084508440843084208410841,0x84d084d084c084c084c084c084c084c084a084a110111001100084908490849,0x852085208520852085208520852085208510850084d08500850084d084d084d,0x857085711031103085508550855085508540854110211021102110211020852,0x1108085d085d11071106110611061106085b1105110411040858085808580858,0x111111101110110f110e110e110d110c110c110b110b110a1109110911091108,0x111b111b111a111911181117111711161116086b086b11151114111311131112,0x11261125112511241123112211211120111f111e111e111d111d0873111c111c,0x11311130112f112f112e112e112d112c112c112b112b112a1129112811271126,0x113c113b113b05760891113a113a113911381137113611351135113411331132,0x114511451144089d1143114211421141089908991140113f0896113e113e113d,0x8aa08aa08a908a808a808a708a708a608a511481148114708a208a208a11146,0xd3c0d3d0d3e0d3e08b308b208b208b108b008af08ae08ae08ad08ac08ac08ab,0x8c108c008c0114c114c114b114a08bc08bb08ba08ba08b911490d3b0d3b0d3c,0x1159115811571156115511541154115311531152115108c71150114f114e114d,0x11631162116111601160115f115f115e115d115d115c115c115b115a115a1159,0x116d116d116c116c116b116a1169116911681168116711671166116411651164,0x117911781177117711761175117411731172117111711170116f116e116e116e,0x1181118111801180117f117f117f117e117e117d117d117d08f8117c117b117a,0x1187090509050905118611861186090211851185118411840900118311831182,0x90d118a090c090b090b11891188118811881188090809080908118711871187,0x90f090f090f090f090f090f090f090f090e090e090e090e090e090d118a090d,0x118d118d118d118d118c118c118c118c118c118c118c118c118b118b118b118b,0x11901190091409140914091409130913118f118f118e118e118e118e118e118d,0x91e11921192091c091c1191091a091a09190919091909170917091709170916,0x92a092a0929092809270927092609250924092309230922092209211193091f,0x9350934093409330933093109311194092f092f092e092d092c092c092c092b,0x119709410940093f093f093e093e1196093c093c093a093a0938119511950936,0x94d094d119a094c1199094a094a094811980947094609450945094309430942,0x95b095a0959095809580957095609560954119b09530952095109500950094e,0x9660966096509640964096309630963096209610960095f095e095d095d095c,0x9720971119f09700970119e096e096e119d096c096c119c096a096809680967,0x97e11a711a611a511a40979097911a311a30977097611a211a10974097411a0,0x11b011b011af11af11ae11ad11ad11ac11ac11ab098211aa11a911a811a8097e,0x11bc11bb11bb11ba11ba11b911b911b811b711b611b511b411b411b311b211b1,0x11c411c411c311c311c211c111c111c011c011bf11bf11be11be11bd11bd11bd,0x11ce05ed11cd11cc11cc11cb11ca11ca11c911c911c811c711c711c611c611c5,0x5f305f305f305f205f105f105f005f005ef05ef05ef11d011cf05ee05ee11ce,0x9ae11d411d311d311d211d211d209aa09aa11d105f805f805f705f705f705f5,0x11d701c111d611d611d511d511d509b109b109b109b009b009af09af09af09ae,0x601060106000600060001c601c601c605ff05ff05ff05fe05fe05fe01c211d7,0x11da060911d911d911d806060606060606040604060406030603060306030602,0x61106100610060f060e060e060e060d060d060d060c060c060c060b060b11da,0x618061906180617061606160616061506140613061306130612061206120611,0x6240623062206220621062106200620061f061f061e061d061c061c061b061a,0x1f2062d11dd11dd11dc11db062a062906290628062806270626062606260625,0x1ff063301fd01fd063201fb01fb063101f801f801f7063001f6062f062f11de,0x20c020b063709bf0208020809bd09bc09bc09ba09ba0203063509b902010634,0x9c409c309c309c209c109c00214021302130212021206380210020e020e020d,0x22709ca0226022502240223022202210220021f09c909c809c709c609c609c5,0x2340233023309d309d209d109d109d009d009cf09ce09cd09cc09cb09cb0228,0x9dc09db09db09da09d909d809d809d709d609d509d50238023709d402360235,0x9e909e809e709e609e509e509e409e309e209e1024609e009df024309de09dd,0x11e211e209ef09ef11e111e0063b09ed11df0639063909ec09eb09ea09ea09e9,0x11e911e811e811e711e611e611e511e511e509f509f511e411e309f209f209f2,0x11ee11ee11ee064a11ec11ed11ec11eb11eb11eb11eb11ea11ea11e911e911e9,0x11f211f211f20270027011f111f011f011f011f011ef11ef11ef11ef11ef11ee,0xa0d0a0d0a0c027502750a0b11f411f411f40a0a0a0a0a0a0a0a11f311f211f2,0x11f90a120a1211f811f611f711f611f511f511f511f50a0e0a0e0a0e0a0d0a0d,0x120011ff11ff11ff11fe11fe11fd11fd11fd11fc11fc11fb11fa11fa11f911f9,0x1209120912081207120712061205120412041203120212021201120112011200,0x121512151215121412131212121212111210120f120e120d120c120b120b120a,0x1220121f121f121e121d121c121c121b121b121a121912181218121712161216,0x122e122d122d122c122b122a1229122912281227122612251224122312221221,0x123a123a123912381237123612361235123412340a461233123212311230122f,0x124612451245124412431242124112401240123f123f123e123d123c123c123b,0xa650a640a640a630a610a610a600a5f0a5e0a5d0a5c0a5c0a5b124812481247,0xa710a700a700a6e0a6d0a6c0a6c0a6a0a6a0a690a680a680a670a670a670a66,0x124e124d0a7f124c0a7d0a7c0a7c0a7a0a7a124b0a770a77124a0a740a731249,0x125612550a8c1254125312530a880a880a8612521252125112500a83124f124f,0x1260125f125f0a98125e125d125d125c125c125b125a125912580a9012571257,0x12680aa41267126712661266126512651264126412630a9e1262126212610a9b,0x1270126f126f126f126e126e126d126c0aab126b126b0aa9126a126912691269,0xab80ab80ab812740ab60ab612730ab40ab40ab2127212721271127112711270,0xac00ac00abf0abe0abe0abd0abc0abc0abb0abb0abb127712770aba12761275,0xac10ac10ac10ac10ac10ac10ac10ac1032d032d032c032c032c032c032c032c,0xac30ac30ac20ac20ac20ac20ac20ac20ac20ac20ac20ac20ac20ac20ac10ac1,0xac80ac70ac70ac70ac70ac60ac60ac40ac40ac50ac40ac40ac40ac40ac40ac3,0xad00ace0acd0acd0acc0acc0acc0acc0acb0aca0aca0aca0ac90ac90ac80ac8,0x127a0ada0ada0ad80ad81279127812780ad40ad40ad40ad20ad20ad20ad00ad0,0x12820ae8128112801280127f127f127e0ae3127d0ae1127c0adf127b0adc0adc,0x128c128b0af3128a0af11289128812870aed1286128612851285128412841283,0x1297129612950aff12940afe129312920afc12910afa1290128f128e128d128d,0x129e0b0d0b0d0b0b129d129d0b09129c0b08129b129b129a12990b0512981297,0xb1b0b1a12a30b180b1712a20b160b1512a10b140b1312a00b12129f0b100b0f,0xb280b270b270b260b250b240b240b230b210b220b210b200b1f0b1e0b1d0b1d,0xb3512aa12a912a812a712a612a612a50b2e0b2e0b2d0b2c0b2c12a40b290b29,0x12af12ae12ae12ad12ad12ac12ab12ab0b3b0b3a0b390b380b370b370b360b36,0x12ba12b912b912b812b712b712b612b612b512b412b412b312b212b112b012b0,0x12c612c512c412c412c312c212c212c212c112c012bf12be12bd12bc12bc12bb,0x12d312d212d112d112d012cf12ce12cd12cc12cb12ca12ca12c912c812c812c7,0x12e112e012df12df12de12dd12dd12dc12db12da12d912d812d712d612d512d4,0x12e912e812e812e712e70b7512e612e612e512e512e412e412e312e312e212e2,0x3eb03eb03eb03ea074d074c074c074c074b074b074b03e712ea074807480748,0x12eb0b7a03ef0b7a0b7a03ee03ee03ee03ed03ed03ed03ed03ec03ec03ec03ec,0x12f112f012f012ef12ef12ee12ee12ee12ee12ee12ed12ec12ec12ec12eb12eb,0x12f712f712f712f612f612f612f512f512f412f412f412f412f212f212f312f2,0x12ff12ff12fe12fc12fd12fc12fc12fb12fb12fa12f912f912f812f812f812f8,0xb981307130713060b9513051304130313031302130213011301130113001300,0xba20ba20ba1130d0b9e0b9e130c130c0b9c130b130a130a0b9a130913081308,0xbb00baf0baf0bae0bad0bac0bab0baa0ba90ba80ba80ba70ba6130e130e0ba4,0xbbe0bbd0bbc0bbb0bba0bb90bb80bb70bb60bb50bb50bb40bb30bb30bb20bb1,0xbcb0bca0bca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc10bc00bc00bbf,0xbda0bd90bd80bd70bd60bd50bd40bd30bd20bd10bd10bd00bcf0bce0bcd0bcc,0x13100be70be60be50be40be30be3130f0be10be00bdf0bde0bdd0bdc0bdb0bdb,0xbf513130bf30bf213120bf10bf013110bef0bed0bed0bec0beb0beb0be90be9,0x131a131913190bff13180bfd0bfd0bfc13170bfa0bf9131613160bf713151314,0x132413231322132113210c081320131f131f131e0c04131d131c131c131b131b,0x132d132d132c132c132c132b132a132913291328132813271327132613251324,0x1335133513341333133313321332133213321331133113301330132f132e132e,0x133d133c133c133c133b133a1339133913381337133713371337133613361336,0x13451345134413441343134313431342134113411340133f133f133e133e133d,0xc3a0c390c390c390c380c3813491349134813481347134713470c3513461346,0x134f134e134e134e0c3f0c3f0c3f134d134d134c134b134b134a134a134a0c3a,0x135813581357135613551355135413541353135213521352135113511350134f,0x136213621361136113601360135f135e135d135d135c135b135b135a135a1359,0x136b136b136b136a136913691369136813671366136513651364136413641363,0x137613751374137413731372137113701370136f136f136f136e136d136c136c,0x1380137f137f137e137e137d137c137b137a137a137a13791378137813771377,0x138b138a138a1389138813881387138613851384138413831382138213811381,0x13910c810c811390138f0c7e0c7e138e0c7b0c7b0c7a138d138d0c780c78138c,0x7f807f80c8d0c8d13930c8b0c8b13920c890c870c870c860c850c840c830c82]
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

def localPhase5 : Phase := ⟨549,37,480,32⟩
def refs5 : Array ℕ := #[0xc9e0c9c0c9b0c9a0c990c980c970c960c950c940c930c920c910c900c8f0c8e,0xcab0caa0caa13960ca913950ca70ca70ca513940ca30ca20ca10ca00ca00c9e,0x139c0cb7139b0cb5139a0cb30cb30cb113990cb013980caf13970cad0cad0cac,0x13a10cc213a00cc10cc00cbf0cbf0cbf0cbd139f0cbb139e0cba139d139d0cb8,0xccf0ccf0ccd0ccd13a40ccc0ccc0cca0cca13a30cc813a20cc60cc50cc50cc3,0xcd913a50cd80cd80cd70cd60cd60cd50cd50cd30cd40cd30cd20cd10cd10cd0,0xce10ce00ce013a613a60cdf0cdf0cdf0cde0cdc0cdd0cdc0cdb0cda0cd90cd9,0xce50ce50ce40ce40ce40ce40ce40ce40ce30ce313a713a713a70ce10ce10ce1,0xce90ce90ce90ce90ce90ce90ce90ce90ce80ce70ce50ce50ce50ce50ce50ce5,0xcee0cee13a913a90cec0cec13a813a80cea0cea0cea0cea0cea0cea0cea0ce9,0x13af0cf513ae13ad13ac13ab13ab13ab0cf113aa13aa13aa0cef0cef0cef0cef,0x13b713b613b613b513b413b40cfa13b313b313b213b213b113b013b013b013af,0x13c213c213c113c013bf13be13be13bd13bd0d040d0413bc13bb13ba13b913b8,0x13ce13cd13cd13cc13cb13ca13c913c813c713c613c513c413c40d0b13c313c3,0x13da13d913d813d713d613d513d413d313d313d213d213d113d013cf13cf13ce,0x13e513e413e413e30d2813e213e213e113e013df13df13de13de13dd13dc13db,0x114b114b114c0d3413ec13eb13eb13ea0d300d3013e913e80d2d13e713e713e6,0xd410d400d3f0d3e0d3e0d3d0d3d0d3c0d3b1149114908b90d380d380d37114a,0x13ef13ee13ed13ed0d4a0d490d490d480d470d460d460d460d450d440d430d42,0xd580d570d5713f413f413f313f20d530d520d510d510d5013f113f013f013ef,0x140013ff13fe13fd13fc13fb13fb13fa13fa13f913f80d5d13f713f6114f13f5,0x140a140914081407140714061406140514041404140314031402140114011400,0x141314131412141214111410140f140f140e140e140d140d140c140b1164140b,0x1179141e141d141d141c141b141a141914181417141714161415141414141414,0x1421118111801420141f117f117f117e117e117d117d117d08f8117c117c117a,0x14270d920d920d921426142614260d8f14251425142414240d8d142311831422,0x90d090d090b090b090b142914281428142814280d950d950d95142714271427,0x90f090f090f090f090f090f090f090f090e090e090e090e090e090d090d090d,0x142a118d118d118d118c118c118c118c118c118c118c118c118b118b118b118b,0x142d142d0d990d990d990d9909130d98142c118f118e142b142b118e118e142a,0x91e142f142f0da10da1142e0d9f0d9f0d9e0d9e0d9e0d9c0d9c0d9c0d9c0d9b,0x92a092a09290928092709270927092509240da30da3092209220922091f091f,0x9350934093409330933093109311194092f092f092e092d092c092c092c092b,0x119709410940093f093f093e093e1196093c093c093a093a0938119511950936,0x94d094d119a094c1199094a094a094811980947094609450945094309430942,0x95b095a0959095809580957095609560954119b09530952095109500950094e,0x9660da70da6096409640da50da5096309620da40960095f095e095d095d095c,0xdb20db114330db00db014320dae0dae14310dac0dac14300daa0da80da80967,0xdb911a711a611a61438097909791437143709770db6143614350db40db41434,0x11b011b011af11af11ae11ad11ad11ac11ac11ab098211aa11a911a811a80db9,0x11bc05da11bb11ba11ba11b911b911b811b711b611b511b411b411b311b211b1,0x5e305e305e205e205e105e005e005df05df05de05de11be11be05dc05dc11bd,0x5ed05ed05ec05eb05eb05ea05e905e905e805e805e705e605e605e505e505e4,0x5f305f405f305f205f105f105f005f005ef05ef05ef05ef05ee05ee05ee05ed,0x1bc05fd05fc05fc05fb05fb05fb01b801b805fa05f905f905f605f605f605f5,0x1c20dbd01c101c101c001c001c001bf01bf01bf01be01be01bd01bd01bd01bc,0x143c143c143b143b143b0dc20dc20dc2143a143a143a1439143914390dbe01c2,0x60a143f060906090608060706070607060506050605143e143e143e143e143d,0xf814451445144414431443144314421442144214411441144114401440060a,0x144c144c144c144b144a144a14491448144714461446144600f700f700f700f8,0x14561455145414541453145314521452145114511450144f144e144e144d144d,0xde91460145f145f145e145d145d145c145c145b145b145a1458145914581457,0xdf614660df40df414650df20df114640dee0dee0ded14630dec146214621461,0xe040e0314690e010dff0dff0dfe0dfd0dfd0dfb0dfb0dfa14680df80df81467,0xe0e00b300b300b200b10e0d0e0c0e0b0e0b0e0a0e0a146a0e080e060e060e05,0xe1d0e1c0e1c0e1b0e1a0e190e180e170e160e150e140e130e120e110e100e0f,0xe290e280e280e270e260e250e250e240e240e230e220e210e200e1f0e1f0e1e,0xe360e350e350e340e330e320e310e300e2f0e2e0e2e0e2d0e2c0e2b0e2b0e2a,0xe450e440e430e420e410e410e400e3f0e3e0e3d0e3c0e3b0e3a0e390e380e37,0x14701470146f0e4e146e146d146c0e4b146b0e490e490e480e470e460e460e45,0x1478147714771476147514741473147314730e540e54147214710e510e510e51,0x147e147e147e147d147b147c147b147a147a147a147a14791479147814781478,0x1483148314831482148214811480148014801480147f147f147f147f147f147e,0xe6f0e6f0e6e0e6e0e6e0e6d1486148614861485148514851485148414831483,0x148b0e740e74148a14891489148814871487148714870e700e700e700e6f0e6f,0x149414931493149314921492149114901490148f148e148d148c148c148b148b,0x149c149c149b149a149a14991499149814981497149614961495149514951494,0x14a814a814a814a714a614a514a514a414a314a314a214a114a0149f149e149d,0x14b414b314b214b114b014af14af14ae14ae14ad14ac14ab14ab14aa14a914a9,0x14c014bf14bf14be14bd14bc14bb14bb14ba14b914b814b814b714b614b614b5,0x14cb14cb0eb414ca14c914c814c814c714c614c50eae14c414c314c214c214c1,0x14d714d614d614d514d414d414d314d214d214d114d014cf14ce14cd14cd14cc,0xece0ecd0ecc0ecb0ec90ec90ec80ec70ec60ec60ec50ec50ec414da14d914d8,0xeda0ed90ed90ed70ed60ed514db0ed30ed30ed20ed10ed10ed00ed00ed00ecf,0x14e114e00ee714df0ee50ee40ee40ee20ee214de0edf0edf14dd0edc0edc14dc,0x14ea14e914e814e714e614e60eef0eef0eed14e514e514e414e30eea14e214e2,0x14f414f314f30eff14f214f114f014ef14ef14ee14ee14ed14ec0ef714eb14eb,0x14fc0f0b14fb14fb14fa14fa14f914f914f814f814f70f0514f614f614f50f02,0x150615051505150415021503150215010f13150015000f1114ff14fe14fd14fd,0xf210f210f21150a0f1f0f1f15090f1d0f1d0f1b150815081507150715071506,0xf250f250f240f240f240f230f230f23033103310331033203320333150c150b,0xf260f260f260f260f260f260f260ac30ac40ac50ac40ac40ac40ac40ac40ac4,0xf280f280f270f270f270f270f270f270f270f270f270f270f270f270f260f26,0xf2d0f2c0f2c0f2c0f2c0f2b0f2a0f290f290f290f290f290f290f290f290f28,0xf370f350f340f340f330f330f330f330f320f310f310f300f2f0f2e0f2d0f2d,0x150f0f410f410f3f0f3f150e150d150d0f3b0f3b0f3b0f390f390f390f370f37,0x15170f4f1516151515151514151415130f4a15120f4815110f4615100f430f43,0x152115200f5a151f0f58151e151d151c0f54151b151b151a151a151915191518,0x152b152a15290f6515280f64152715260f6215250f6015241523152315221522,0x15330f740f740f72153215320f7015310f6f1530152f152e152d0f6b152c152b,0xf820f8115380f7f0f7e15370f7d0f7c15360f7b0f7a15350f7915340f770f76,0xf8f0f8e0f8e0f8d0f8c0f8b0f8b0f8a0f890f890f880f870f860f850f840f84,0xf9c153f153f153e153d153c153b153a0f950f950f940f930f9315390f900f90,0x154515441543154215421541154015400fa20fa10fa00f9f0f9e0f9e0f9d0f9d,0x155115501550154f154e154e154d154d154c154b154b154a1549154815471546,0x155c155b155b155b155a15591559155915581557155715561555155415531552,0x1567156615651565156415631563156215611560155f155f155e155d155d155d,0x12e112e012df12df12de12dd12dd12dc12db12da12d912d9156912d612d61568,0x746074512e8074407440b7512e612e612e512e512e412e412e312e312e212e2,0xfd1156e156e0fcf156d156c156c156c156b156b156a074a0749074707470747,0x15720fd60fd60fd60fd60fd51571157115701570157015700fd20fd2156f0fd2,0x1578157815771576157615751575157515751575157415731573157315721572,0x157d157d157d157c157c157c157b157b157a157a157a157a1579157915791579,0x158515851584158215831582158215811581158015801580157f157f157e157e,0xff3158d158d158c0ff0158b158a158915891588158815871587158715861586,0xffd0ffd0ffc15930ff90ff9159215920ff71591159015900ff5158f158e158e,0x100c100b100b100a100910081007100610051004100310021001159415940fff,0x101a10191018101710161015101410131012101110111010100f100f100e100d,0x1027102610261025102410231023102210211020101f101e101d101c101c101b,0x1036103510341033103210311030102f102e102d102d102c102b102a10291028,0x15961043104210411040103f103f1595103d103c103b103a1039103810371037,0x10511599104f104e1598104d104c1597104b1049104910481047104710451045,0x15a115a015a0105a159f159e10581057159d10551055159c159c1053159b159a,0x15ab15aa15a915a815a8106315a715a615a615a5105f15a415a315a315a215a2,0x15b415b415b315b315b315b215b115b015b015af15af15ae15ae15ad15ac15ab,0x15bc15bc15bb15ba15ba15b915b915b915b915b815b715b615b615b515b515b5,0x15c415c315c315c315c215c115c015c015bf15be15be15be15be15bd15bd15bd,0x15ca15ca15ca15ca108b108b108b15c915c815c815c715c615c615c515c515c4,0x1094109315cd15cd15cc15cc15cc15cc10901090108f108f108f108e15cb15cb,0x15d315d215d215d21099109915d115d015d015cf15cf15cf15ce15ce15ce1094,0x15dc15dc15dc15db15da15da15d915d915d815d715d615d615d515d515d415d3,0x15e615e615e515e515e415e415e415e315e215e215e115e015e015df15de15dd,0x15ef15ef15ef15ee15ed15ed15ec15eb15ea15e915e915e915e815e815e815e7,0x15f915f815f815f815f715f615f515f415f415f315f315f315f215f115f015f0,0x1604160316031602160216011601160015ff15ff15fe15fd15fc15fb15fa15fa,0x160f160e160d160c160b160b160a160a16091608160816071606160616051605,0x161510de10dd1614161310da10da161210d710d710d61611161110d410d41610,0xc8e0c8e10eb10eb161710e910e8161610e610e410e410e310e210e110e010df]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((549:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((549:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((549:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
