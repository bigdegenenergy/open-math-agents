import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def localGrid : Grid := ⟨768,24,24,24,512⟩
def localCaps : ℕ → ℚ
| 2 => 709/1000
  | 3 => 600/1000
  | 4 => 600/1000
  | 6 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f0000,0x400000,0x400001,0x410001,0x410002,0x420002,0x420003,0x420004,0x430004,0x430005,0x440005,0x190009440106,0x190009450106,0x1c0009450107,0x1f0009460108,0x210009470109,0x24000948010a,0x26000949010b,0x3100134a020c,0x3400134a020d,0x3400134b020d,0x3700134b020e,0x3700134c020e,0x3900134c020f,0x3900134d020f,0x3c00134d0210,0x43001b4d0310,0x43001b4e0310,0x46001b4e0311,0x46001b4f0311,0x49001c4f0312,0x49001c500312,0x4c001c500313,0x4c001c510313,0x4e001c510314,0x550024510414,0x580024520415,0x5b0024520416,0x61002c530516,0x64002c530517,0x64002c520517,0x690033520617,0x690033510617,0x690033500617,0x6e003a500717,0x6a003a500716,0x6a003a4f0716,0x6a003a4e0716,0x66003a4e0715,0x66003a4d0715,0x66003a4c0715,0x6200394c0714,0x66003f4c0814,0x66003f4b0814,0x62003e4b0813,0x62003e4a0813,0x5d003e4a0812,0x5d003e490812,0x59003d480811,0x57003f480910,0x57003f470910,0x53003e46090f,0x4e003c46090e,0x4e003c45090e]
  | 1 => #[0x4a003a45090d,0x4a003a44090d,0x45003744090c,0x420037430a0b,0x3d0034430a0a,0x3d0034420a0a,0x380030420a09,0x33002d420a08,0x33002d410a08,0x2e0029410a07,0x280025410a06,0x230020400a05,0x230021400b05,0x1e001c400b04,0x170016400b03,0x110010400b02,0x90009400b01,0x400b00,0x3f0b00,0x3f0c01,0x3f0c02,0xf000e3f0c03,0x1800163f0c04,0x1f001d3f0c05,0x2600223f0c06,0x2c00273f0c07,0x32002d3f0d08,0x3800323f0d09,0x3b0035400d09,0x400039400d0a,0x46003d400d0b,0x4b0040410d0c,0x500043410d0d,0x560049420e0e,0x5b004c420e0f,0x5b004c430e0f,0x60004f430e10,0x60004f440e10,0x650051440e11,0x6a0054450e12,0x6a0054460e12,0x6f0056460e13,0x6f0056470e13,0x76005c470f14,0x76005c480f14,0x7b005e480f15,0x7b005e490f15,0x7b005e4a0f15,0x8100604a0f16,0x8100604b0f16,0x8300634c1016,0x8800654c1017,0x8800654d1017,0x8800654e1017,0x8800654f1017,0x880065501017,0x8a0068501117,0x8a0068511117,0x840066511116,0x7f0064511115,0x7f0064501115,0x810066501215,0x7b0064501214,0x760061501213]
  | 2 => #[0x7600614f1213,0x71005e4f1212,0x6b005a4e1211,0x6600574e1210,0x6600574d1210,0x6100534d120f,0x5b00504c120e,0x5c00514c130e,0x57004d4b130d,0x5100494a130c,0x4b00444a130b,0x4b004449130b,0x46004049130a,0x46004048130a,0x40003b481309,0x40003b471309,0x3a0036471308,0x3a0036461308,0x340031461307,0x2e002c451306,0x280026441305,0x210020431404,0x1a001a421403,0x130013421402,0x130013411402,0xb000b411401,0xb000b401401,0x401400,0x3f1400,0x3e1400,0x3e1401,0x3d1401,0x3d1402,0x3c1402,0x3b1403,0x3b1404,0x3a1404,0x3a1405,0x391405,0x391406,0x381406,0x90006381507,0x140011371508,0x1c0018361509,0x28002336150a,0x23001e35150a,0x2e002835150b,0x33002c34150c,0x3c003434150d,0x41003833150e,0x49003e33150f,0x500044331510,0x550048321511,0x5c004d321512,0x630052321513,0x640054321613,0x660056331613,0x6d005a331614,0x74005f331615,0x750060341615,0x7c0064341616,0x7d0066351616,0x83006a351617,0x85006b361617]
  | 3 => #[0x86006c371617,0x88006d381617,0x89006e391617,0x8a006f3a1617,0x8c00703b1617,0x8d00723c1617,0x8e00733d1617,0x89006f3d1616,0x8a00713e1616,0x8b00723f1616,0x86006e3f1615,0x880072401715,0x880072411715,0x82006e411714,0x7d006a421713,0x770067421712,0x770067431712,0x710063431711,0x6c005f431710,0x6c005f441710,0x66005b44170f,0x60005644170e,0x5a005244170d,0x54004d44170c,0x4f004844170b,0x49004344170a,0x43003e441709,0x3c0039441708,0x3c0039431708,0x360033431707,0x30002e431706,0x290028431705,0x290028421705,0x220021421704,0x1b001b421703,0x140013411702,0xb000b411701,0xb000b401701,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1701,0x3d1702,0x3c1702,0x3b1703,0x3b1704,0x3a1704,0x3a1705,0x391705,0x391706,0x381706,0x371707,0x170014371708,0xe000b361708,0x1f001b361709,0x190015351709,0x26002135170a,0x21001c34170a,0x2c002734170b,0x28002333170b,0x32002c33170c,0x2f002832170c,0x38003132170d]
  | 4 => #[0x35002e31170d,0x3e003631170e,0x3b003330170e,0x44003a30170f,0x4100382f170f,0x4a003f2f1710,0x47003c2e1710,0x4f00432e1711,0x4d00412d1711,0x5300452d1612,0x5100432c1612,0x5900492c1613,0x5700472b1613,0x5e004d2b1614,0x5c004b2a1614,0x6400512a1615,0x62004f291615,0x690055291616,0x680053281616,0x6f0058281617,0x6900542a1516,0x62004f2a1515,0x6400502b1515,0x6600522c1515,0x60004f2d1514,0x6200502e1514,0x5b004b2e1513,0x5d004d2f1513,0x580049301512,0x5a004b311512,0x530046311511,0x4e0042321510,0x4b004134150f,0x46003d35150e,0x49003f36150e,0x41003936150d,0x40003836140d,0x3c003437140c,0x3e003738140c,0x37003138140b,0x3a003439140b,0x32002d39140a,0x2e00293a1409,0x2900263b1408,0x2500223c1407,0x1c001a3c1406,0x1800163d1405,0xa00093d1404,0x1500143e1404,0x500043e1403,0x3e1402,0x3f1401,0x3f1301,0x3f1300,0x400043f1302,0x1300123f1303,0x1b001a3f1304,0x2300213f1305,0x1e001c3e1305,0x2600233e1306,0x2d002a3e1307,0x30002d3d1308,0x30002c3d1208,0x3600323d1209]
  | 5 => #[0x33002e3c1209,0x3a00343c120a,0x3e00373b120b,0x44003c3b120c,0x42003a3a120c,0x48003f3a120d,0x46003d39120d,0x4c004239120e,0x50004438120f,0x550047371210,0x520045361210,0x570048361111,0x550046351111,0x5c004a351112,0x5a0049341112,0x5e004b331113,0x5c004a321113,0x63004e321114,0x61004c311114,0x65004f301115,0x64004d2f1115,0x5f00492e1015,0x66004d2e1016,0x64004b2d1016,0x62004a2c1016,0x69004e2c1017,0x67004c2b1017,0x65004b2a1017,0x640049291017,0x610046290f17,0x5f0045280f17,0x580040280f16,0x55003d280e16,0x57003e290e16,0x50003a290e15,0x52003c2a0e15,0x4b00372a0e14,0x4d00392b0e14,0x4600342b0e13,0x4800362c0e13,0x3e002d2c0d12,0x4100302d0d12,0x39002a2d0d11,0x3c002c2e0d11,0x3300262e0d10,0x3700292f0d10,0x2e00222f0d0f,0x310025300d0f,0x28001e300d0e,0x2c0021310d0e,0x1f0015310c0d,0x24001a320c0d,0x170010320c0c,0x1e0016330c0c,0xe0008330c0b,0x170010340c0b,0x340c0a,0xf0009350c0a,0x350c09,0x360c09,0x360c08,0x370c08,0x370b07,0x380b06]
  | 6 => #[0x390b06,0x390b05,0x3a0b05,0x3a0b04,0x3b0b04,0x3b0b03,0x3c0b02,0x3d0b02,0x3d0b01,0x3e0b01,0x3e0a00,0x3f0a00,0x400a00,0x90009400a01,0x90009410a01,0x100010410a02,0x100010420a02,0x170016420a03,0x1d001b420a04,0x1d001b430a04,0x230020430a05,0x22001f440905,0x270023440906,0x2d0027450907,0x32002b450908,0x37002f450909,0x37002f460909,0x3c003246090a,0x40003546090b,0x3f003247080b,0x43003447080c,0x48003647080d,0x4c003847080e,0x51003a47080f,0x55003b470810,0x520037470710,0x560037470711,0x5a0038470712,0x5e0039470713,0x620039460714,0x5f0033460614,0x620033460615,0x620033450615,0x660033440616,0x61002c430516,0x64002c430517,0x64002c420517,0x64002c410517,0x64002c400517,0x63002c3f0517,0x5c00243f0417,0x5b00243e0417,0x5900233d0417,0x5700233c0417,0x4f001b3c0317,0x4b001a3b0316,0x49001a3a0316,0x45001a3a0315,0x430019390315,0x410018380315,0x3d0018380314,0x34000f380214,0x30000f380213,0x2d000e370213]
  | 7 => #[0x29000c370212,0x24000b370211,0x110002370111,0x360110,0x36010f,0x36010e,0x37010d,0x37010c,0x37000c,0x37000b,0x38000a,0x380009,0x390008,0x390007,0x3a0006,0x3a0005,0x3b0005,0x3b0004,0x3c0004,0x3c0003,0x3c0002,0x3d0002,0x3d0001,0x3e0001,0x3e0000,0x3f0100,0x400100,0x60005400101,0x60005410101,0xa0007410102,0xa0007420102,0xe0009420103,0x120009420104,0x120009430104,0x150009430105,0x190010440205,0x1d0011440206,0x1d0011450206,0x200012450207,0x240012460208,0x270012470209,0x2b001248020a,0x2f001a48030a,0x32001b49030b,0x36001b4a030c,0x39001b4a030d,0x39001b4b030d,0x3c001b4b030e,0x3c001b4c030e,0x40001b4c030f,0x40001b4d030f,0x4800234d0410,0x4800234e0410,0x4b00244e0411,0x4b00244f0411,0x4f00244f0412,0x4f0024500412,0x520024500413,0x57002c510513,0x5a002c510514,0x5e002c520515,0x61002c520516,0x660033530616,0x690033530617]
  | 8 => #[0x6e003a520717,0x6e003a510717,0x720041500817,0x6e0040500816,0x6e00404f0816,0x6e00404e0816,0x6a00404e0815,0x6a00404d0815,0x6d00454c0915,0x6900454c0914,0x6900454b0914,0x6400444b0913,0x6400444a0913,0x6000424a0912,0x600042490912,0x5c0041480911,0x5e0045480a11,0x590043480a10,0x590043470a10,0x550041460a0f,0x50003f460a0e,0x50003f450a0e,0x4b003d450a0d,0x4b003d440a0d,0x47003a440a0c,0x430039430b0b,0x3e0036430b0a,0x3e0036420b0a,0x390032420b09,0x34002e420b08,0x34002e410b08,0x2f002a410b07,0x290026410b06,0x240022400c05,0x1e001c400c04,0x180017400c03,0x110011400c02,0xa0009400c01,0x400c00,0x3f0c00,0x3f0d01,0x3f0d02,0x10000f3f0d03,0x1800173f0d04,0x20001d3f0d05,0x2600233f0d06,0x2d00293f0d07,0x33002f3f0e08,0x3900333f0e09,0x3c0036400e09,0x41003a400e0a,0x47003e400e0b,0x4c0042410e0c,0x510045410e0d,0x5d004e430f0f,0x620051430f10,0x620051440f10,0x670054440f11,0x6c0057450f12,0x6c0057460f12,0x710059460f13,0x710059470f13,0x78005e471014,0x78005e481014]
  | 9 => #[0x7d0061481015,0x7d0061491015,0x7d00614a1015,0x8300634a1016,0x8300634b1016,0x8a00684d1117,0x8a00684e1117,0x8a00684f1117,0x8c006b501217,0x8c006b511217,0x860069511216,0x810066511215,0x7700634f1313,0x7200604f1312,0x6d005c4e1311,0x6700594e1310,0x6700594d1310,0x6200554d130f,0x4c004549140b,0x47004149140a,0x47004148140a,0x41003c481409,0x41003c471409,0x3b0037471408,0x3b0037461408,0x350032461407,0x2f002c451406,0x280026441405,0x3e1500,0x3e1501,0x3d1501,0x3d1502,0x3c1502,0x3b1503,0x3b1504,0x3a1504,0x3a1505,0x391505,0x391506,0x381506,0x42003a33160e,0x4a004033160f,0x520046331610,0x57004a321611,0x5e004f321612,0x8d00733b1717,0x8f00743c1717,0x9000753d1717,0x8a00723d1716,0x8b00733e1716,0x8d00743f1716,0x8700703f1715,0x2d002732160c,0x37002f32160d,0x34002c31160d,0x3d003431160e,0x3a003130160e,0x42003930160f,0x4000362f160f,0x48003d2f1610,0x46003b2e1610,0x4e00412e1611,0x4b003f2d1611,0x6d0056281517]
  | 10 => #[0x660051281516,0x680052291516,0x560048301412,0x590049311412,0x510044311411,0x540046321411,0x4c0040321410,0x4f0043331410,0x4a003f34140f,0x45003c35140e,0x48003e36140e,0x2900253b1308,0x2500223c1307,0x1b00193c1306,0x1700163d1305,0x900073d1304,0x1400133e1304,0x300033e1303,0x3e1302,0x3f1201,0x300033f1202,0x1200113f1203,0x1b001a3f1204,0x2300213f1205,0x1d001b3e1205,0x2500233e1206,0x2c00293e1207,0x3d00363b110b,0x43003b3b110c,0x4100383a110c,0x47003d3a110d,0x44003b39110d,0x4b004039110e,0x4f004338110f,0x530045371110,0x510043361110,0x580046341012,0x5c0049331013,0x5a0047321013,0x61004b321014,0x5f004a311014,0x63004c301015,0x61004a2f1015,0x6200482d0f16,0x6000472c0f16,0x66004b2c0f17,0x6500492b0f17,0x6300482a0f17,0x5e0043290e17,0x5c0041280e17,0x54003b290d16,0x4d0036290d15,0x4f00382a0d15,0x4800332a0d14,0x4b00362b0d14,0x4300302b0d13,0x4600332c0d13,0x3b002a2c0c12,0x3e002c2d0c12,0x3600262d0c11,0x3900292e0c11,0x3000232e0c10,0x3400262f0c10,0x2b001f2f0c0f]
  | 11 => #[0x2f0022300c0f,0x25001a300c0e,0x29001e310c0e,0x1b0012310b0d,0x210017320b0d,0x13000b320b0c,0x1a0012330b0c,0x60002330b0b,0x13000c340b0b,0x340b0a,0x90004350b0a,0x350b09,0x360b09,0x360b08,0x370b08,0x370a07,0x380a06,0x390a06,0x390a05,0x3a0a05,0x3a0a04,0x3b0a04,0x3b0a03,0x3c0a02,0x3d0a02,0x3d0a01,0x3e0a01,0x3e0900,0x3f0900,0x400900,0x90009400901,0x90009410901,0x10000f410902,0x10000f420902,0x160015420903,0x1c001a420904,0x1c001a430904,0x21001e430805,0x21001e440805,0x260022440806,0x2c0026450807,0x310029450808,0x35002d450809,0x35002d460809,0x3a002f46080a,0x38002d46070a,0x3d002f46070b,0x3d002f47070b,0x41003147070c,0x46003347070d,0x4a003447070e,0x4e003547070f,0x4f0031470610,0x530032470611,0x570032470612,0x5b0032470613,0x57002c470513,0x5a002c460514,0x5e002c460515,0x5e002c450515,0x61002c440516,0x5b0024430416,0x5e0024430417,0x5e0024420417]
  | 12 => #[0x5e0024410417,0x56001c400317,0x54001c3f0317,0x53001b3e0317,0x51001b3d0317,0x4500123c0217,0x4000123b0216,0x3e00113a0216,0x3c00113a0215,0x390011390215,0x290008390115,0x270007380115,0x240006380114,0x200006380113,0x1c0005370113,0x170003370112,0x370011,0x360010,0x36000f,0x36000e,0x37000d,0x3f0200,0x400200,0x70006400201,0x70006410201,0xc000a410202,0xc000a420202,0x10000d420203,0x170012420304,0x170012430304,0x1b0015430305,0x1b0015440305,0x1f0017440306,0x1f0017450306,0x230018450307,0x270019460308,0x2b001a470309,0x32002148040a,0x36002249040b,0x3a00224a040c,0x3d00234a040d,0x3d00234b040d,0x4100234b040e,0x4100234c040e,0x48002a4c050f,0x48002a4d050f,0x4c002b4d0510,0x4c002b4e0510,0x50002b4e0511,0x50002b4f0511,0x53002b4f0512,0x53002b500512,0x57002c500513,0x5b0032510613,0x5f0033510614,0x620033520615,0x6a003a520716,0x6a003a530716,0x6e003a530717,0x720041520817,0x720041510817,0x750047510917,0x750047500917,0x710046500916]
  | 13 => #[0x7100464f0916,0x7100464e0916,0x6d00454e0915,0x6d00454d0915,0x70004a4d0a15,0x70004a4c0a15,0x6b00494c0a14,0x6b00494b0a14,0x6700484b0a13,0x6700484a0a13,0x6200474a0a12,0x620047490a12,0x600049480b11,0x5b0047480b10,0x5b0047470b10,0x570044460b0f,0x520042460b0e,0x520042450b0e,0x4d003f450b0d,0x4d003f440b0d,0x48003c440b0c,0x44003b430c0b,0x3f0037430c0a,0x3f0037420c0a,0x3a0033420c09,0x35002f420c08,0x35002f410c08,0x2f002b410c07,0x2a0027410c06,0x250022400d05,0x1f001d400d04,0x180017400d03,0x110011400d02,0xa000a400d01,0x400d00,0x3f0d00,0x3f0e01,0x3f0e02,0x10000f3f0e03,0x1900183f0e04,0x20001e3f0e05,0x2700243f0e06,0x2d002a3f0e07,0x3d0037400f09,0x42003b400f0a,0x480040400f0b,0x4d0043410f0c,0x520047410f0d,0x58004b420f0e,0x5d004e420f0f,0x5e005043100f,0x630053431010,0x630053441010,0x680056441011,0x6e0059451012,0x6e0059461012,0x73005c461013,0x73005c471013,0x7f0064481115,0x7f0064491115,0x7f00644a1115,0x8400664a1116,0x8400664b1116,0x8400664c1116]
  | 14 => #[0x8a00684c1117,0x8c006b4e1217,0x8c006b4f1217,0x88006c511316,0x820069511315,0x820069501315,0x7d0066501314,0x770063501313,0x68005a4e1410,0x68005a4d1410,0x6300564d140f,0x5d00524c140e,0x58004e4b140d,0x52004a4a140c,0x4c00454a140b,0x290027441505,0x220021431504,0x1b001a421503,0x130013421502,0x130013411502,0xb000b411501,0xb000b401501,0x401500,0x3f1500,0x160012371608,0x1d001a361609,0x29002436160a,0x24002035160a,0x2f002935160b,0x34002e34160c,0x3d003534160d,0x86006d361717,0x88006e371717,0x89006f381717,0x8b0071391717,0x8c00723a1717,0x391606,0x381606,0x371607,0xb0008361608,0x170013351609,0x1f001b34160a,0x2b002534160b,0x27002133160b,0x31002b33160c,0x60004c2a1415,0x62004e2b1415,0x6400502c1415,0x5f004d2d1414,0x61004e2e1414,0x5a00492e1413,0x5c004b2f1413,0x46003c36130e,0x3f003636130d,0x3a003337130c,0x3d003638130c,0x36002f38130b,0x39003239130b,0x31002c39130a,0x2d00283a1309,0x700063d1204,0x1400123e1204,0x3e1203,0x3e1202]
  | 15 => #[0x3f1200,0x2200203f1105,0x1d001b3e1105,0x2500223e1106,0x2c00283e1107,0x2f002b3d1108,0x3600303d1109,0x32002d3c1109,0x3900333c110a,0x46003c3a100d,0x43003939100d,0x4a003e39100e,0x4e004138100f,0x520043371010,0x4f0041361010,0x560046361011,0x540044351011,0x5a0048351012,0x5a0046330f13,0x580044320f13,0x5e0048320f14,0x5d0047310f14,0x610049300f15,0x5f00482f0f15,0x5d00462e0f15,0x64004a2e0f16,0x5f00452d0e16,0x5d00432c0e16,0x6400472c0e17,0x6200462b0e17,0x6000442a0e17,0x5b003f290d17,0x59003d280d17,0x520039280d16,0x510037290c16,0x4a0033290c15,0x4c00352a0c15,0x4500302a0c14,0x4800322b0c14,0x40002d2b0c13,0x43002f2c0c13,0x3800262c0b12,0x3b00292d0b12,0x3200232d0b11,0x3600262e0b11,0x2d001f2e0b10,0x3100222f0b10,0x28001b2f0b0f,0x2c001f300b0f,0x220017300b0e,0x26001b310b0e,0x16000d310a0d,0x1d0013320a0d,0xd0006320a0c,0x16000e330a0c,0x330a0b,0xe0008340a0b,0x340a0a,0x350a0a,0x350a09,0x360a09,0x360a08,0x370a08,0x370907]
  | 16 => #[0x380906,0x390906,0x390905,0x3a0905,0x3a0904,0x3b0904,0x3b0903,0x3c0902,0x3d0902,0x3d0901,0x3e0801,0x3e0800,0x3f0800,0x400800,0x90009400801,0x90009410801,0x10000f410802,0x10000f420802,0x160015420803,0x1b0019420704,0x1b0019430704,0x20001d430705,0x20001d440705,0x250021440706,0x2a0024450707,0x2f0027450708,0x34002a450709,0x34002a460709,0x37002946060a,0x3b002b46060b,0x3b002b47060b,0x3f002d47060c,0x43002e47060d,0x47002f47060e,0x48002a47050f,0x4c002b470510,0x50002b470511,0x53002b470512,0x520024470413,0x550024460414,0x580024460415,0x580024450415,0x53001c440316,0x53001c430316,0x56001c430317,0x56001c420317,0x56001c410317,0x4b0013400217,0x4a00133f0217,0x4800133e0217,0x4600123d0217,0x3600093d0117,0x3400093c0117,0x3000093b0116,0x2e00083a0116,0x2c00083a0115,0x390015,0x380015,0x380014,0x380013,0x370013,0x370012,0x3a0106,0x3a0105]
  | 17 => #[0x3b0105,0x3b0104,0x3c0104,0x3c0103,0x3c0102,0x3d0102,0x3d0101,0x3e0101,0x3e0200,0x3f0300,0x400300,0x70007400301,0x70007410301,0xd000c410302,0xd000c420302,0x12000f420303,0x180015430404,0x1d0018440405,0x21001a450406,0x26001c460407,0x2a001e460408,0x2a001e470408,0x300024470509,0x300024480509,0x34002648050a,0x34002649050a,0x39002749050b,0x3900274a050b,0x3d00284a050c,0x3d00284b050c,0x4100294b050d,0x4100294c050d,0x44002a4c050e,0x44002a4d050e,0x4b00304d060f,0x4f00314e0610,0x4f00314f0610,0x5300324f0611,0x530032500611,0x570032500612,0x5a0038510712,0x5e0039510713,0x5e0039520713,0x620039520714,0x620039530714,0x66003a530715,0x66003a540715,0x6e0040540816,0x720041550817,0x750047550917,0x750047540917,0x750047530917,0x79004c530a17,0x79004c520a17,0x74004b520a16,0x74004b510a16,0x70004a500a15,0x73004f4f0b15,0x6e004e4e0b14,0x6e004e4d0b14,0x69004c4d0b13,0x69004c4c0b13,0x65004a4c0b12,0x65004a4b0b12]
  | 18 => #[0x6000494a0b11,0x62004c4a0c11,0x5d0049490c10,0x580047480c0f,0x530044470c0e,0x4e0041460c0d,0x49003e460c0c,0x49003e450c0c,0x46003d450d0b,0x46003d440d0b,0x400039440d0a,0x3b0035430d09,0x360031430d08,0x360031420d08,0x30002c420d07,0x2b0027420d06,0x2b0027410d06,0x250022410d05,0x250023410e05,0x1f001e410e04,0x1f001e400e04,0x190018400e03,0x120011400e02,0xa000a400e01,0x400e00,0x3f0e00,0x3f0f02,0x1100103f0f03,0x1a00183f0f04,0x21001f3f0f05,0x2800253f0f06,0x2e002a3f0f07,0x3400303f0f08,0x3a00343f0f09,0x3e0038401009,0x43003d40100a,0x49004140100b,0x4e004541100c,0x54004941100d,0x54004942100d,0x59004c42100e,0x5e005042100f,0x650055441110,0x6a0058441111,0x6a0058451111,0x6f005b451112,0x6f005b461112,0x74005e461113,0x74005e471113,0x7a0061471114,0x7a0061481114,0x8100664a1215,0x8600694b1216,0x8600694c1216,0x8c006b4c1217,0x8c006b4d1217,0x8d006e501317,0x8d006e511317,0x820069521315,0x84006b511415,0x7e0068511414,0x790065511413,0x790065501413,0x730062501412]
  | 19 => #[0x6e005e4f1411,0x68005a4f1410,0x6300564e140f,0x5d00524d140e,0x58004e4c140d,0x52004a4b140c,0x53004b4b150c,0x4d00464a150b,0x47004249150a,0x41003d481509,0x3b0038471508,0x350032461507,0x2f002d461506,0x2f002d451506,0x290027451505,0x220021441504,0x1b001a431503,0x3d1601,0x3d1602,0x3c1602,0x3b1603,0x3b1604,0x3a1604,0x3a1605,0x391605,0xb0009381607,0x1d0019381608,0x23001f371609,0x38003135160c,0x45003c34160e,0x59004c331611,0x600051331612,0x750061331715,0x770062341715,0x7d0067341716,0x7f0068351716,0x3f1600,0x3e1601,0x3c1603,0x5d004b2b1514,0x5b00492a1514,0x60004d291515,0x6b0053281417,0x6d0055291417,0x660050291416,0x6700512a1416,0x6900532b1416,0x6600512d1415,0x5a00492f1313,0x550045301312,0x570047311312,0x520044321311,0x4d0041331310,0x500043341310,0x48003d34130f,0x4b004035130f,0x44003a35130e,0x42003937130d,0x38003139120b,0x30002b39120a,0x34002e3a120a,0x2c00273a1209,0x2800243b1208,0x2400213c1207]
  | 20 => #[0x1a00183c1206,0x1700153d1205,0x3f1101,0x3f1100,0x401100,0xa000a401101,0x120012401102,0x1a0019401103,0x1b00193f1104,0x2900263f1106,0x2800263f1006,0x2f002b3f1007,0x32002d3e1008,0x3800323e1009,0x3e00373e100a,0x3b00353d100a,0x41003a3d100b,0x45003c3c100c,0x4b00403c100d,0x48003e3b100d,0x4e00433b100e,0x4d00413b0f0e,0x5000433a0f0f,0x540045390f10,0x520043380f10,0x580047380f11,0x5c0049370f12,0x5a0047360f12,0x60004b360f13,0x5c0047350e13,0x600049340e14,0x5e0047330e14,0x64004b330e15,0x620049320e15,0x600048310e15,0x67004b310e16,0x65004a300e16,0x6300482f0e16,0x6600482f0d17,0x6500472e0d17,0x6300452d0d17,0x6100442c0d17,0x5f00422b0d17,0x5c003e2b0c17,0x5a003d2a0c17,0x5300392a0c16,0x5000352a0b16,0x4900312a0b15,0x42002c2a0b14,0x44002e2b0b14,0x3d00292b0b13,0x3f002b2c0b13,0x3400222c0a12,0x3700252d0a12,0x2f001f2d0a11,0x3200222e0a11,0x29001b2e0a10,0x2d001f2f0a10,0x2400172f0a0f,0x28001b300a0f,0x1d0013300a0e,0x230017310a0e,0x10000831090d,0x19000f32090d]
  | 21 => #[0x32090c,0x11000933090c,0x33090b,0x5000134090b,0x34090a,0x35090a,0x350909,0x360909,0x360908,0x370808,0x370807,0x380806,0x390806,0x390805,0x3a0805,0x3a0804,0x3b0804,0x3b0803,0x3c0802,0x3d0702,0x3d0701,0x3e0701,0x3e0700,0x3f0700,0x400700,0x90008410701,0xf000f410702,0xf000f420702,0x150014420703,0x1a0017430604,0x1f001b440605,0x24001f450606,0x290022450607,0x2e0025460608,0x300024460509,0x34002647050a,0x39002748050b,0x3d002848050c,0x41002948050d,0x41002949050d,0x44002a49050e,0x44002349040f,0x480023490410,0x4b0024490411,0x4f0024490412,0x49001c490312,0x4c001c490313,0x4e001c490314,0x4e001c480314,0x51001c480315,0x51001c470315,0x490013470216,0x490013460216,0x4b0013460217,0x4b0013450217,0x3a0009440117,0x3a0009430117,0x3a0009420117,0x3a0009410117,0x400017,0x3f0017,0x3e0016,0x3d0016,0x3d0015]
  | 22 => #[0x3c0015,0x3b0015,0x3b0014,0x3a0014,0x3a0013,0x390012,0x390011,0x390010,0x38000f,0x38000e,0x38000d,0x38010d,0x38010c,0x39010c,0x39010b,0x39010a,0x390109,0x3a0108,0x3a0207,0x3a0206,0x3b0206,0x3b0205,0x3c0204,0x3c0203,0x3d0202,0x3d0302,0x3e0301,0x4b00304e060f,0x570032510612,0x720041540817,0x750047520917,0x79004c510a17,0x74004b500a16,0x74004b4f0a16,0x70004a4f0a15,0x70004a4e0a15,0x73004f4d0b15,0x6e004e4c0b14,0x69004c4b0b13,0x69004c4a0b13,0x65004a4a0b12,0x65004a490b12,0x600049490b11,0x62004c480c11,0x5d0049480c10,0x5d0049470c10,0x580047460c0f,0x530044460c0e,0x530044450c0e,0x4e0041450c0d,0x4e0041440c0d,0x49003e440c0c,0x46003d430d0b,0x400039430d0a,0x400039420d0a,0x3b0035420d09,0x360031410d08,0x30002c410d07,0x250023400e05,0x260024400f05,0x2c0029400f06,0x32002e400f07,0x370033400f08,0x3d0037410f09]
  | 23 => #[0x3e0038411009,0x43003d41100a,0x49004142100b,0x4e004542100c,0x4e004543100c,0x54004943100d,0x59004c44100e,0x5e005044100f,0x5e005045100f,0x630053451010,0x650055461110,0x6a0058461111,0x6a0058471111,0x6f005b471112,0x6f005b481112,0x74005e481113,0x74005e491113,0x7a00614a1114,0x7f00644b1115,0x7f00644c1115,0x8100664c1215,0x8100664d1215,0x8600694d1216,0x8600694e1216,0x8d006e521317,0x8d006e531317,0x88006c531316,0x820069531315,0x84006b521415,0x7e0068521414,0x730062511412,0x6e005e501411,0x160013391607,0x2d002837160a,0x32002d36160b,0x3b003436160c,0x40003835160d,0x48003f35160e,0x4f004435160f,0x56004a351610,0x5d004f351611,0x630054351612,0x6a0059351613,0x70005d351614,0x72005f361614,0x780063361615,0x7a0065361715,0x7b0066371715,0x82006a371716,0x83006c381716,0x9100763e1717,0x9300773f1717,0x940078401717,0x8e0075401716,0x8e0075411716,0x8e0075421716,0x880072421715,0x880072431715,0x82006e441714,0x7d006a441713,0x7d006a451713,0x770067451712,0x710063451711,0x6c005f461710]
  | 24 => #[0x66005b46170f,0x60005646170e,0x5a005246170d,0x54004d46170c,0x4f004846170b,0x4f004845170b,0x49004345170a,0x43003e451709,0x3c0039451708,0x360033441707,0x30002e441706,0x220021431704,0x140013421702,0x3e1600,0x6f0057291517,0x6e00562a1417,0x6b00552c1416,0x6800532e1415,0x6300502f1414,0x640052301414,0x5e004d301413,0x5f004e311413,0x5e004c311313,0x590049321312,0x5b004b331312,0x540046331311,0x560048341311,0x520045351310,0x4d004236130f,0x49003f37130e,0x44003c38130d,0x40003839130c,0x3c00353a130b,0x3b00343a120b,0x3700313b120a,0x30002b3b1209,0x2c00283c1208,0x2800253d1207,0x20001e3d1206,0x200023f1102,0x1200113f1103,0x2400213e1006,0x2b00273e1007,0x2e002a3d1008,0x35002f3d1009,0x31002c3c1009,0x3800323c100a,0x3c00343b100b,0x4200393b100c,0x3f00373a100c,0x48003c390f0e,0x4c003f380f0f,0x500041370f10,0x4e003f360f10,0x540043360f11,0x520041350f11,0x580046350f12,0x560044340f12,0x580043330e13,0x5c0046320e14,0x5a0044310e14,0x5f0046300e15,0x5d00442f0e15,0x6100472e0e16]
  | 25 => #[0x5d00412a0d17,0x58003b290c17,0x560039280c17,0x4f0035280c16,0x4e0033290b16,0x46002f290b15,0x90008400701,0x1f001b430605,0x24001f440606,0x2e0025450608,0x34002646050a,0x39002747050b,0x3d002847050c,0x41002947050d,0x44002a47050e,0x44002347040f,0x44002348040f,0x480023480410,0x480023470410,0x4b0024470411,0x4f0024470412,0x49001c470312,0x4c001c470313,0x4e001c460314,0x51001c460315,0x51001c450315,0x490013440216,0x490013430216,0x4b0013430217,0x4b0013420217,0x3a0009400117,0x3900093f0117,0x3700093e0117,0x3d0017,0x3c0017,0x3b0016,0x3a0016,0x3a0015,0x370010,0x37000f,0x37000e,0x37010b,0x38010a,0x380109,0x390108,0x390207,0x3a0205,0x3b0204,0x3c0202,0x3d0301,0x3e0300,0x3f0400,0x400400,0x80007400401,0x80007410401,0xe000d410502,0xe000d420502,0x140012420503,0x190016430504,0x1e001a440505,0x23001d450506,0x270020460507,0x2e0025470608,0x320027470609]
  | 26 => #[0x320027480609,0x37002948060a,0x37002949060a,0x3b002b49060b,0x3b002b4a060b,0x3f002d4a060c,0x3f002d4b060c,0x43002e4b060d,0x4600334c070d,0x4a00344c070e,0x4a00344d070e,0x4e00354d070f,0x5200374e0710,0x5200374f0710,0x5600374f0711,0x560037500711,0x5a0038500712,0x5d003e510812,0x62003e510813,0x62003e520813,0x66003f520814,0x66003f530814,0x6a0040530815,0x6d0045540915,0x710046540916,0x79004c550a17,0x79004c540a17,0x7c0051530b17,0x7c0051520b17,0x770050520b16,0x770050510b16,0x73004f500b15,0x7500534f0c15,0x7000524e0c14,0x7000524d0c14,0x6b00504d0c13,0x6b00504c0c13,0x67004e4c0c12,0x67004e4b0c12,0x64004f4a0d11,0x5f004c490d10,0x5a0049480d0f,0x550047470d0e,0x500043460d0d,0x4b0040460d0c,0x4b0040450d0c,0x47003e450e0b,0x47003e440e0b,0x41003a440e0a,0x3c0036430e09,0x370032430e08,0x370032420e08,0x31002d420e07,0x2b0028420e06,0x2b0028410e06,0x20001e410f04,0x20001e400f04,0x190018400f03,0x120011400f02,0xa000a400f01,0x400f00,0x3f0f00,0x3f0f01,0x3f1002]
  | 27 => #[0x1100103f1003,0x1a00193f1004,0x2200203f1005,0x3500313f1008,0x3b00353f1009,0x4a004240110b,0x4f004641110c,0x55004a41110d,0x55004a42110d,0x5a004e42110e,0x5f005242110f,0x5f005243110f,0x650055431110,0x71005e451212,0x71005e461212,0x760061461213,0x760061471213,0x7b0064471214,0x7b0064481214,0x810066491215,0x88006c4b1316,0x88006c4c1316,0x8d006e4c1317,0x8d006e4d1317,0x8d006e4e1317,0x8d006e4f1317,0x8f0071511417,0x8a006e511416,0x7a0067501513,0x750063501512,0x6f00604f1511,0x69005c4f1510,0x69005c4e1510,0x6400584e150f,0x6400584d150f,0x5e00544d150e,0x59004f4c150d,0x2f002d451606,0x290027451605,0x290027441605,0x220021441604,0x220021431604,0x1b001a431603,0x130013421602,0xb000b411601,0x401600,0x30002a35170b,0x39003235170c,0x36002f34170c,0x3e003734170d,0x46003e34170e,0x44003b33170e,0x4b004233170f,0x530048331710,0x5a004d331711,0x610053331712,0x680058331713,0x6e005c331714,0x5700472c1513,0x5500452b1513,0x5f004c2e1314,0x39003137120c,0x3c003438120c,0x35002e38120b]
  | 28 => #[0x500043d1104,0x1300123e1104,0x3e1103,0x3e1102,0x190018401003,0x4000383d0f0b,0x43003a3c0f0c,0x49003f3c0f0d,0x47003c3b0f0d,0x5a0047370e12,0x580045360e12,0x5e0048360e13,0x5e0044310d15,0x640048310d16,0x620046300d16,0x6000452f0d16,0x6000412d0c17,0x5e00402c0c17,0x5600392a0b17,0x3e00282a0a14,0x41002a2b0a14,0x3900252b0a13,0x3c00272c0a13,0x2500172e0910,0x2a001a2f0910,0x1f00132f090f,0x24001730090f,0x19000e30090e,0x1f001331090e,0x34080b,0x34080a,0x35080a,0x350809,0x360809,0x360808,0x390705,0x3a0705,0x3a0704,0x3b0704,0x3b0703,0x3c0702,0x400600,0x80008410601,0xf000e410602,0xf000e420602,0x150013420603,0x270020450507,0x2c0022460508,0x3a002248040c,0x3d002348040d,0x3d002349040d,0x41002349040e,0x43001b490310,0x46001b490311,0x450013480214,0x470013480215,0x470013470215,0x390009460116,0x3a0009460117,0x3a0009450117,0x420017,0x410017,0x200006390112,0x1d0005390111]
  | 29 => #[0x180004390110,0x8000038010f,0x38010e,0xe000338020d,0x38020c,0xe000339020c,0x39020b,0x39020a,0x390209,0x390309,0x3a0308,0x3a0307,0x3a0306,0x3b0306,0x3b0305,0x3c0304,0x3c0303,0x3d0402,0x3e0401,0x3f0500,0x400500,0x80008400501,0x80008410501,0x290022460607,0x38002d49070a,0x3d002f49070b,0x3d002f4a070b,0x4100314a070c,0x4100314b070c,0x4600334b070d,0x55003b4e0810,0x55003b4f0810,0x59003d4f0811,0x59003d500811,0x5d003e500812,0x690045520914,0x690045530914,0x6d0045530915,0x74004b540a16,0x7c0051540b17,0x7a0055510c16,0x750053500c15,0x6e00534d0d13,0x6e00534c0d13,0x6900514c0d12,0x6900514b0d12,0x560049470e0e,0x510045460e0d,0x4c0042460e0c,0x4c0042450e0c,0x370033420f08,0x32002e420f07,0x2c0029420f06,0x2c0029410f06,0x260024410f05,0x3f1000,0x3f1001,0x3600313f1108,0x3c00363f1109,0x3f0039401109,0x44003e40110a,0x61005343120f,0x660057431210,0x660057441210]
  | 30 => #[0x6b005a441211,0x6b005a451211,0x820069491315,0x8200694a1315,0x8f00714f1417,0x8f0071501417,0x85006d511515,0x80006a511514,0x7a0067511513,0x42003e481609,0x3c0038471608,0x360033461607,0x2f002d461606,0x240020371709,0x2a002536170a,0x4400392e1510,0x4c003f2e1511,0x4a003d2d1511,0x5200432d1512,0x4f00412c1512,0x60004c2b1315,0x62004d2c1315,0x64004f2d1315,0x5d004a2d1314,0x47003c34120f,0x49003e35120f,0x42003835120e,0x45003b36120e,0x3e003536120d,0x40003837120d,0x2700233b1108,0x2300203c1107,0x1900173c1106,0x1600143d1105,0x401000,0xa000a401001,0x120012401002,0x31002c3e0f08,0x3700313e0f09,0x3d00363e0f0a,0x3a00333d0f0a,0x4f00413a0e0f,0x530043390e10,0x500041380e10,0x560045380e11,0x5e0046340d14,0x5c0044330d14,0x620047330d15,0x600046320d15,0x6300442f0c17,0x6200432e0c17,0x58003a2b0b17,0x4c00312a0a16,0x45002c2a0a15,0x30001e2c0912,0x3300202d0912,0x2b001a2d0911,0x2e001e2e0911,0x1a000e31080e,0x5000131080d,0x13000a32080d,0x32080c,0x9000333080c,0x33080b]
  | 31 => #[0x360709,0x360708,0x370708,0x370707,0x380706,0x390706,0x3d0602,0x3d0601,0x3e0601,0x3e0600,0x3f0600,0x2e0020460409,0x2e0020470409,0x32002147040a,0x36002248040b,0x39001b49030d,0x3c001b49030e,0x40001b49030f,0x410013490212,0x430013490213,0x450013490214,0x380009480115,0x380009470115,0x390009470116,0x450017,0x440017,0x430017,0x2c00083b0114,0x2a00083a0114,0x2700083a0113,0x27000d390210,0x1e000938020f,0x17000738020e,0x19000b39030c,0x10000639030b,0x39030a,0x3b0405,0x3c0404,0x3c0403,0x43002e4c060d,0x4e00354e070f,0x7c0051510b17,0x770050500b16,0x7700504f0b16,0x73004f4e0b15,0x7500534d0c15,0x7000524c0c14,0x6b00504b0c13,0x6b00504a0c13,0x67004e4a0c12,0x67004e490c12,0x62004c490c11,0x64004f480d11,0x5f004c480d10,0x5f004c470d10,0x5a0049460d0f,0x550047460d0e,0x550047450d0e,0x500043450d0d,0x500043440d0d,0x4b0040440d0c,0x47003e430e0b,0x41003a430e0a,0x41003a420e0a]
  | 32 => #[0x3c0036420e09,0x370032410e08,0x31002d410e07,0x260024401005,0x2c002a401006,0x32002f401007,0x380034401008,0x4a004242110b,0x4f004642110c,0x4f004643110c,0x55004a43110d,0x5a004e44110e,0x5f005244110f,0x5f005245110f,0x650055451110,0x71005e471212,0x71005e481212,0x760061481213,0x760061491213,0x7b00644a1214,0x8100664b1215,0x88006c4d1316,0x88006c4e1316,0x8f0071521417,0x8f0071531417,0x8a006e531416,0x84006b531415,0x750063511512,0x6f0060501511,0x130013411602,0xb000b401601,0x33002e36170b,0x3c003536170c,0x41003935170d,0x49004035170e,0x50004635170f,0x57004c351710,0x5e0051351711,0x650056351712,0x6b005b351713,0x72005f351714,0x730061361714,0x63004f301314,0x5c004b301313,0x3f003739120c,0x1c001a3e1005,0x3a00333b0f0b,0x4100383b0f0c,0x3e00353a0f0c,0x44003a3a0f0d,0x420038390f0d,0x560043350e12,0x540041340e12,0x5a00412f0d15,0x5e00432e0d16,0x5c00422d0d16,0x520035280b17,0x4b0031280b16,0x80008400601,0x23001d440506,0x2c0022450508,0x3a002247040c,0x3d002347040d,0x41002347040e]
  | 33 => #[0x43001b470310,0x43001b480310,0x46001b470311,0x450013460214,0x470013460215,0x470013450215,0x390009430116,0x3e0017,0x60000370110,0x37010f,0x37010e,0x37020d,0x37020c,0x37020b,0x38020a,0x380209,0x380309,0x390308,0x390307,0x3a0305,0x3b0304,0x3c0302,0x3d0401,0x3e0400,0x7a0055500c16,0x7a00554f0c16,0x7500534e0c15,0x6e00534b0d13,0x6e00534a0d13,0x6900514a0d12,0x690051490d12,0x64004f490d11,0x560049460e0e,0x560049450e0e,0x510045450e0d,0x510045440e0d,0x4c0042440e0c,0x370033410f08,0x32002e410f07,0x390035401108,0x3f0039411109,0x44003e41110a,0x61005345120f,0x660057451210,0x660057461210,0x6b005a461211,0x6b005a471211,0x8200694b1315,0x8200694c1315,0x8200694d1315,0x85006d521515,0x80006a521514,0x1e001a381708,0x2e002937170a,0x6600512e1315,0x61004e2f1314,0x4c004036120f,0x47003d37120e,0x43003a38120d,0x2b00273c1108,0x2800243d1107,0x1f001d3d1106,0x2d00293d0f08,0x34002e3d0f09]
  | 34 => #[0x30002b3c0f09,0x3700303c0f0a,0x4a003d380e0f,0x4e003f370e10,0x4c003d360e10,0x520041360e11,0x50003f350e11,0x580041310d14,0x5c0043300d15,0x540037290b17,0x4a002f290a16,0x43002a290a15,0x1e001a430505,0x32002146040a,0x36002247040b,0x39001b47030d,0x3c001b47030e,0x40001b47030f,0x40001b48030f,0x410013470212,0x430013470213,0x380009450115,0x390009440116,0x1e0009370210,0x190007360210,0x18000737020f,0xf000337020e,0x37030c,0x37030b,0x38030a,0x3a0405,0x3b0404,0x3c0402,0x3e0500,0x2a0024460707,0x2f0027460708,0x2f0027470708,0x34002a470709,0x34002a480709,0x38002d48070a,0x4800364c080d,0x4c00384c080e,0x4c00384d080e,0x51003a4d080f,0x600042500912,0x600042510912,0x640044510913,0x640044520913,0x70004a530a15,0x70004a540a15,0x7c0051550b17,0x7e0056530c17,0x7e0056520c17,0x7a0055520c16,0x7700574f0d15,0x7200554e0d14,0x7200554d0d14,0x6500514a0e11,0x60004f490e10,0x5b004c480e0f,0x480040440f0b,0x42003b440f0a,0x3d0037430f09,0x370033430f08]
  | 35 => #[0x2f002c3f1107,0x50004841120c,0x56004c41120d,0x56004c42120d,0x5b005042120e,0x61005342120f,0x770063461313,0x770063471313,0x7d0066471314,0x7d0066481314,0x8f00714d1417,0x8f00714e1417,0x8b0070511516,0x54004c4b160c,0x4e00474a160b,0x48004349160a,0xd000b381707,0x1b001a421603,0x3b003331150e,0x38003030150e,0x41003730150f,0x3e00342f150f,0x47003b2f1510,0x64004e281416,0x63004d291316,0x65004f2a1316,0x6700512b1316,0x550045311212,0x500042321211,0x4c003f331210,0x4e0041341210,0x37003039110b,0x2f002939110a,0x33002d3a110a,0x2b00263a1109,0x3e1002,0x4200393c0e0c,0x48003d3c0e0d,0x45003b3b0e0d,0x4b003f3b0e0e,0x580044370d12,0x560042360d12,0x5c0045360d13,0x5a0044350d13,0x5b0041310c15,0x610044310c16,0x5f0042300c16,0x5d00412f0c16,0x5c003d2d0b17,0x5a003c2c0b17,0x5300342a0a17,0x3a00232a0914,0x3d00262b0914,0x3500202b0913,0x3800232c0913,0x2000122e0810,0x2500162f0810,0x1a000d2f080f,0x20001230080f,0x12000830080e,0x33070c,0x33070b,0x34070b,0x34070a]
  | 36 => #[0x35070a,0x350709,0x390605,0x3a0605,0x3a0604,0x3b0604,0x3b0603,0x3c0602,0x26001c450407,0x2f001a47030a,0x32001b48030b,0x36001b48030c,0x39001b48030d,0x3c0013490210,0x3e0013490211,0x350009490113,0x370009490114,0x370009480114,0x470016,0x460016,0x460017,0x3300093d0115,0x3100093c0115,0x2e00093b0115,0x2f000f390212,0x2b000e390211,0x27001138030f,0x21000e38030e,0x1a000b38030d,0x11000638030c,0x390409,0x3a0408,0x3a0407,0x3a0406,0x3b0406,0x3c0504,0x3c0503,0x3d0502,0x3e0501,0x250021450706,0x3a002f49080a,0x3f003249080b,0x3f00324a080b,0x4300344a080c,0x4300344b080c,0x4800364b080d,0x53003e4d090f,0x57003f4e0910,0x57003f4f0910,0x5c00414f0911,0x5c0041500911,0x670048520a13,0x6b0049520a14,0x6b0049530a14,0x770050540b16,0x7e0056540c17,0x7c0059510d16,0x770057500d15,0x6f00564d0e13,0x6f00564c0e13,0x6a00544c0e12,0x6a00544b0e12,0x58004b470f0e,0x520047460f0d]
  | 37 => #[0x4d0043460f0c,0x4d0043450f0c,0x480040450f0b,0x2c002a421006,0x2c002a411006,0x260024411005,0x20001f411004,0x20001f401004,0x3f003a401209,0x45003f40120a,0x4b004340120b,0x670059441310,0x6d005c441311,0x6d005c451311,0x720060451312,0x720060461312,0x8a006e4b1416,0x8a006e4c1416,0x8f00714c1417,0x910073511517,0x6500594e160f,0x6500594d160f,0x5f00554d160e,0x5900514c160d,0x2f002d431606,0x290027431605,0x290027421605,0x220021421604,0x2a002434150b,0x25001f33150b,0x30002933150c,0x2c002532150c,0x36002e32150d,0x32002b31150d,0x5e004b291415,0x690051281317,0x6b0052291317,0x5d004a2e1214,0x5800462f1213,0x530043301212,0x43003936110e,0x3c003336110d,0x3f003637110d,0x38003037110c,0x3b003338110c,0x33002d38110b,0x1800163c1006,0x1500133d1005,0x200013d1004,0x1200113e1004,0x3e1003,0x3600303e0e09,0x3c00353e0e0a,0x3900323d0e0a,0x3f00373d0e0b,0x510040390d10,0x4f003e380d10,0x540042380d11,0x5b0042340c14,0x590041330c14,0x5f0044330c15,0x5d0042320c15,0x6000402f0b17,0x5e003f2e0b17]
  | 38 => #[0x5500362b0a17,0x48002c2a0916,0x4100282a0915,0x33001e2c0813,0x2b00192c0812,0x2f001c2d0812,0x2600152d0811,0x2a00192e0811,0x1a000d30070f,0x5000130070e,0x13000931070e,0x31070d,0xa000332070d,0x32070c,0x360609,0x360608,0x370608,0x370607,0x380606,0x390606,0x3c0502,0x3d0501,0xe000d410402,0xe000d420402,0x130011420403,0x2b001a460309,0x34001349020d,0x37001349020e,0x39001349020f,0x330009490111,0x340009490112,0x480015,0x470015,0x3600093e0116,0x3400093d0116,0x3b00113b0214,0x3900113a0214,0x3600113a0213,0x340016390311,0x300015390310,0x20001139040c,0x18000c39040b,0xd000539040a,0x3a0507,0x3a0506,0x3b0506,0x3b0505,0x2c0026460807,0x310029460808,0x310029470808,0x35002d470809,0x35002d480809,0x3a002f48080a,0x4500374b090c,0x4a003a4b090d,0x4a003a4c090d,0x4e003c4c090e,0x4e003c4d090e,0x5e0045500a11,0x620047500a12,0x620047510a12,0x670048510a13,0x73004f530b15,0x73004f540b15]
  | 39 => #[0x7e0056550c17,0x81005a530d17,0x81005a520d17,0x7c0059520d16,0x79005b4f0e15,0x7400594e0e14,0x7400594d0e14,0x620051490f10,0x5d004e480f0f,0x43003d44100a,0x3e0038431009,0x380034431008,0x380034421008,0x32002f421007,0x2a00273f1206,0x30002d3f1207,0x3600323f1208,0x3c00373f1209,0x5c005142130e,0x62005542130f,0x62005543130f,0x670059431310,0x84006b491415,0x84006b4a1415,0x910073501517,0x760065501612,0x7000614f1611,0x6a005d4f1610,0x6a005d4e1610,0x48004344160a,0x42003e441609,0x3c0038441608,0x360033431607,0x150011351509,0x1e001934150a,0x5b00492b1414,0x5900472a1414,0x5e00492b1215,0x60004b2c1215,0x62004d2d1215,0x5b00482d1214,0x4a003d331110,0x4c003f341110,0x45003a34110f,0x48003c35110f,0x41003635110e,0x2a00253a1009,0x2600223b1008,0x22001f3c1007,0x30002b3e0e08,0x47003b3c0d0d,0x4400393b0d0d,0x4a003d3b0d0e,0x4d003e3a0d0f,0x560041370c12,0x54003f360c12,0x590042360c13,0x570041350c13,0x58003d310b15,0x5e0040310b16,0x5c003e300b16,0x5a003d2f0b16,0x5900392d0a17,0x5700372c0a17]
  | 40 => #[0x4e002f2a0917,0x3c00232a0815,0x35001e2a0814,0x3800212b0814,0x30001b2b0813,0x2000102d0711,0x2500142e0711,0x19000c2e0710,0x1f00102f0710,0x1200072f070f,0x33060c,0x33060b,0x34060b,0x34060a,0x35060a,0x350609,0x390506,0x390505,0x3a0505,0x3a0504,0x3b0504,0x3b0503,0x2b001247020a,0x2e001348020b,0x31001348020c,0x34001348020d,0x2f000949010f,0x310009490110,0x490013,0x490014,0x480014,0x4400123d0216,0x4200123d0215,0x4000123c0215,0x3e00123b0215,0x3f00193a0313,0x380017390312,0x2e001838040f,0x28001538040e,0x21001238040d,0x1a000d38040c,0x14000b39050a,0x390509,0x3a0508,0x3b0605,0x3c0604,0x3c0603,0x1c001a430804,0x260022450806,0x37002f480909,0x3c003248090a,0x3c003249090a,0x40003549090b,0x4000354a090b,0x4500374a090c,0x5500414d0a0f,0x5900434e0a10,0x5900434f0a10,0x5e00454f0a11,0x69004c520b13,0x6e004e520b14,0x6e004e530b14,0x7a0055540c16,0x81005a540d17]
  | 41 => #[0x7e005c510e16,0x79005b500e15,0x7100594c0f13,0x6c00574c0f12,0x6c00574b0f12,0x6700544a0f11,0x54004946100d,0x4e004546100c,0x4e004545100c,0x49004145100b,0x49004144100b,0x270025411105,0x20001f411104,0x20001f401104,0x4b004440130b,0x51004941130c,0x57004d41130d,0x57004d42130d,0x790065461413,0x790065471413,0x7e0068471414,0x7e0068481414,0x9100734e1517,0x9100734f1517,0x81006c511614,0x7b0069511613,0x7b0069501613,0x220021441704,0x1b001b431703,0x59005144160d,0x54004c44160c,0x4e004744160b,0x5000412d1412,0x4e003f2c1412,0x5500452c1413,0x5300432b1413,0x61004b291216,0x63004c2a1216,0x65004e2b1216,0x5600442f1113,0x510041301112,0x530043311112,0x4f0040321111,0x36002e37100c,0x39003138100c,0x32002b38100b,0x35002e39100b,0x2e002839100a,0x31002b3a100a,0x3d0f04,0x1200103e0f04,0x3e0f03,0x3e0f02,0x3b00333e0d0a,0x3800313d0d0a,0x3e00353d0d0b,0x4100373c0d0c,0x4f003e390c10,0x4d003c380c10,0x52003f380c11,0x59003f340b14,0x57003d330b14,0x5c0040330b15,0x5a003f320b15]
  | 42 => #[0x5d003c2f0a17,0x5b003a2e0a17,0x5100312b0917,0x4300272a0816,0x2a00162b0713,0x2e00192c0713,0x2500132c0712,0x2900162d0712,0x11000630060f,0x30060e,0x6000131060e,0x31060d,0x32060d,0x32060c,0x350509,0x360509,0x360508,0x370508,0x370507,0x380506,0x3b0403,0x270012460209,0x29000948010c,0x2b000948010d,0x2b000949010d,0x2d000949010e,0x490011,0x490012,0x4600133e0216,0x4a001b3c0315,0x48001a3b0315,0x44001a3b0314,0x4200193a0314,0x3a001d390411,0x36001c390410,0x27001738050d,0x1f001338050c,0x24001639050c,0x1d001239050b,0x700033a0608,0x3a0607,0x3a0606,0x3b0606,0x270023450906,0x2d0027460907,0x32002b460908,0x32002b470908,0x37002f470909,0x47003a4a0a0c,0x47003a4b0a0c,0x4b003d4b0a0d,0x4b003d4c0a0d,0x50003f4c0a0e,0x50003f4d0a0e,0x600049500b11,0x65004a500b12,0x65004a510b12,0x69004c510b13,0x750053530c15,0x750053540c15,0x81005a550d17,0x83005e530e17,0x83005e520e17,0x7e005c520e16]
  | 43 => #[0x7b005e4f0f15,0x76005c4e0f14,0x76005c4d0f14,0x7100594d0f13,0x630053491010,0x5e005048100f,0x59004c47100e,0x390035431108,0x390035421108,0x330030421107,0x2d002a421106,0x2d002a411106,0x3700333f1308,0x3d00383f1309,0x40003b401309,0x46004040130a,0x68005a441410,0x6e005e441411,0x6e005e451411,0x730062451412,0x730062461412,0x8b00704c1516,0x9100734c1517,0x9100734d1517,0x870070511615,0x3c0039471708,0x360033461707,0x30002e461706,0x30002e451706,0x290028451705,0x290028441705,0x6a005d441610,0x65005944160f,0x5f005544160e,0x3c1503,0x3d00322f140f,0x4500392f1410,0x4200372e1410,0x4a003e2e1411,0x48003b2d1411,0x62004c281316,0x67004e281217,0x68004f291217,0x60004a2d1115,0x5900452d1114,0x5b00472e1114,0x44003834100f,0x46003a35100f,0x3f003535100e,0x42003736100e,0x3b003136100d,0x3e003437100d,0x2500203b0f08,0x21001e3c0f07,0x1700153c0f06,0x1400123d0f05,0x2f002a3e0d08,0x35002f3e0d09,0x4500393c0c0d,0x4200373b0c0d,0x48003a3b0c0e,0x4b003c3a0c0f,0x53003d370b12,0x51003c360b12]
  | 44 => #[0x57003f360b13,0x55003d350b13,0x550039310a15,0x5b003c310a16,0x59003a300a16,0x5700392f0a16,0x5500342d0917,0x5300332c0917,0x4a002a2a0817,0x37001d2a0715,0x2f00192a0714,0x32001b2b0714,0x1700092d0611,0x1e000d2e0611,0xf00052e0610,0x18000a2f0610,0x2f060f,0x32050c,0x33050c,0x33050b,0x34050b,0x34050a,0x35050a,0x370407,0x380406,0x390406,0x390405,0x3a0404,0x15000f430204,0x210009460109,0x24000947010a,0x26000948010b,0x49000e,0x49000f,0x490010,0x4b0013410217,0x50001b3e0316,0x4e001b3d0316,0x4b001b3d0315,0x4500203a0413,0x3f001e390412,0x3b0022390510,0x33001e38050f,0x2d001b38050e,0x21001639060b,0x19001039060a,0xc0006390609,0x3b0705,0x3c0704,0x3c0703,0x51003a4e080f,0x7e0056510c17,0x7700574d0d15,0x7200554c0d14,0x650051480e11,0x60004f480e10,0x60004f470e10,0x5b004c460e0f,0x480040430f0b,0x42003b430f0a,0x42003b420f0a,0x3d0037420f09,0x270025401105,0x2d002a401106]
  | 45 => #[0x330030401107,0x50004843120c,0x56004c43120d,0x5b005044120e,0x61005344120f,0x770063481313,0x770063491313,0x7d00664a1314,0x8b0070531516,0x85006d531515,0x170014391707,0x6900522c1316,0x590049331212,0x530044331211,0x550046341211,0x500043351210,0x3a00333a110b,0x3600303b110a,0x2f002a3b1109,0x1b00193e0f05,0x2300203e0f06,0x2a00273e0f07,0x3d00333a0e0c,0x4300383a0e0d,0x400036390e0d,0x47003a390e0e,0x52003e340d12,0x560040330d13,0x5a0042320d14,0x57003e2f0c15,0x5b003f2e0c16,0x59003e2d0c16,0x4e0031280a17,0x47002d280a16,0x21001a440406,0x2a001e450408,0x2f001a46030a,0x32001b47030b,0x36001b47030c,0x3c0013470210,0x3c0013480210,0x3e0013470211,0x350009470113,0x370009460114,0x380009460115,0x440016,0x430016,0x23000e37030f,0x1c000b37030e,0x13000737030d,0x380409,0x390408,0x390407,0x53003e4e090f,0x7c0059500d16,0x7c00594f0d16,0x7700574e0d15,0x6f00564b0e13,0x6f00564a0e13,0x6a00544a0e12,0x6a0054490e12,0x650051490e11,0x58004b450f0e,0x520047450f0d]
  | 46 => #[0x520047440f0d,0x4d0043440f0c,0x3f003a411209,0x45003f41120a,0x4b004342120b,0x50004842120c,0x670059461310,0x6d005c461311,0x6d005c471311,0x720060471312,0x720060481312,0x8a006e4d1416,0x8a006e4e1416,0x910073531517,0x3c1703,0x2f002d441606,0x6c00542a1317,0x61004d301214,0x5a0048301213,0x5c004a311213,0x570047321212,0x46003b37110e,0x42003938110d,0x3e003639110c,0x1f001c3d1006,0x2f002a3c0e09,0x36002f3c0e0a,0x3900313b0e0b,0x3f00363b0e0c,0x4c003c370d10,0x4a003a360d10,0x50003e360d11,0x4e003c350d11,0x540040350d12,0x55003d310c14,0x59003f300c15,0x500032290a17,0x45002a290916,0x3e0026290915,0x1d0018430405,0x270019450308,0x34001347020d,0x37001347020e,0x39001347020f,0x39001348020f,0x330009470111,0x340009470112,0x460015,0x450015,0x2e0013370311,0x290011370310,0x24000f360310,0x12000837040c,0x37040b,0x38040a,0x390507,0x81005a510d17,0x79005b4d0e15,0x7400594c0e14,0x620051480f10,0x620051470f10,0x5d004e460f0f,0x58004b460f0e,0x43003d42100a]
  | 47 => #[0x3e0038421009,0x380034411008,0x32002f411007,0x2e002b401206,0x340030401207,0x3a0035401208,0x5c005144130e,0x62005544130f,0x62005545130f,0x670059451310,0x84006b4b1415,0x84006b4c1415,0x84006b4d1415,0x910073521517,0x700061501611,0x48004345160a,0x42003e451609,0x3c0038451608,0x360033441607,0x80005361508,0x64004e2e1215,0x5f004b2f1214,0x4f0041351110,0x4a003e36110f,0x2e00283b1009,0x2a00263c1008,0x2700233d1007,0x22001f3e0e06,0x2900263e0e07,0x2c00273d0e08,0x33002d3d0e09,0x4100363a0d0d,0x3f0034390d0d,0x450038390d0e,0x49003a380d0f,0x4f003b340c12,0x53003d330c13,0x57003f320c14,0x54003a2f0b15,0x58003b2e0b16,0x56003a2d0b16,0x4a002c280917,0x430028280916,0x2b001246020a,0x2e001347020b,0x31001347020c,0x2f000947010f,0x2f000948010f,0x310009480110,0x310009470110,0x470013,0x460014,0x370010380215,0x3a0017380313,0x370016370313,0x320014370312,0x2a001537040f,0x23001237040e,0x1c000e37040d,0x8000238050a,0x380509,0x390508,0x5500414e0a0f,0x7e005c500e16]
  | 48 => #[0x7e005c4f0e16,0x79005b4e0e15,0x7100594a0f13,0x6c00574a0f12,0x6c0057490f12,0x670054490f11,0x670054480f11,0x54004944100d,0x4e004544100c,0x49004143100b,0x43003d43100a,0x270025401205,0x4b004442130b,0x51004942130c,0x51004943130c,0x57004d43130d,0x790065481413,0x790065491413,0x7e00684a1414,0x81006c521614,0x760065511612,0x59005146160d,0x54004c46160c,0x4e004746160b,0x4e004745160b,0x371507,0x6700502c1216,0x5a0048311113,0x560045321112,0x580047331112,0x510042331111,0x530044341111,0x3c003439100c,0x3900313a100b,0x35002f3b100a,0x1b00183e0e05,0x35002d3c0d0a,0x38002f3b0d0b,0x3e00343b0d0c,0x3b00323a0d0c,0x4a003a370c10,0x480037360c10,0x4e003b360c11,0x4c0039350c11,0x52003d350c12,0x52003a310b14,0x56003b300b15,0x4c002e290917,0x410025290816,0x390021290815,0x240012450208,0x29000947010c,0x2b000947010d,0x2d000947010e,0x470011,0x470012,0x35001a370411,0x2f0018370410,0x2c0016360410,0x22001337050d,0x1a000e37050c,0xd000537050b,0x390608,0x390607]
  | 49 => #[0x83005e510e17,0x7b005e4d0f15,0x76005c4c0f14,0x7100594b0f13,0x630053471010,0x5e005046100f,0x59004c46100e,0x59004c45100e,0x54004945100d,0x390035411108,0x330030411107,0x3a0036401308,0x40003b411309,0x46004041130a,0x68005a461410,0x6e005e461411,0x6e005e471411,0x730062471412,0x730062481412,0x8b00704e1516,0x870070531615,0x870070521615,0x6a005d461610,0x65005946160f,0x5f005546160e,0x6a00512a1217,0x62004c2e1115,0x5d00492f1114,0x5f004b301114,0x580046301113,0x49003c36100f,0x45003a37100e,0x40003738100d,0x2900253c0f08,0x2600223d0f07,0x1e001b3d0f06,0x22001f3e0d06,0x2800253e0d07,0x2b00263d0d08,0x32002c3d0d09,0x2e00283c0d09,0x4000343a0c0d,0x3d0032390c0d,0x430036390c0e,0x470038380c0f,0x4d0038340b12,0x51003a330b13,0x55003b320b14,0x5100362f0a15,0x5500372e0a16,0x5300362d0a16,0x450027280817,0x3e0023280816,0x34001b290715,0x190010430205,0x24000946010a,0x26000947010b,0x47000e,0x47000f,0x48000f,0x480010,0x470010,0x41001e380413,0x3e001d370413]
  | 50 => #[0x39001c370412,0x35001e370510,0x32001c360510,0x2f001b37050f,0x29001837050e,0x15000b37060b,0x10000938060a,0x380609]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (670/1000) (0/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 3208 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3200 : ∀ i : Fin 8, validPacked (3200+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3208) : validPacked i := by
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
  have hh := validCert_3200 ⟨i-3200,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨192,64,0,12⟩
def refs0 : Array ℕ := #[0xe000e000d000c000b000a0009000800070006000500040003000200010000,0x1a0019001800170016001500140013001200120011001100100010000f000f,0x24002400240024002300220022002100200020001f001e001e001d001c001b,0x28002800280028002700270027002700270027002600260025002500250024,0x30002f002e002e002e002d002c002b002a002a002a002a002a002900290029,0x3b003a003a0039003900380037003700360035003400330032003100310030,0x46004600450044004300430042004200410040003f003e003d003d003c003c,0x52005100500050004f004f004e004d004d004c004b004a004a004900480047,0x5a005a00590058005800570057005600560055005400540053005300520052,0x640064006300620061006100600060005f005f005e005e005d005d005c005b,0x6e006e006e006d006c006c006b006a00690069006800670067006600660065,0x7600760075007500750074007400740074007300720071007100710070006f,0x7b007a007a007a007a007a0079007800780078007800780077007700760076,0x83008200820081008100810080007f007f007e007e007e007d007c007b007b,0x8f008e008d008c008b008a0089008900880088008700860085008500840083,0x9c009b009a0099009800970096009500950094009400930093009200910090,0xaa00aa00a900a800a700a600a500a400a300a200a100a0009f009e009d009c,0xb300b300b200b200b100b100b000b000af00af00ae00ae00ad00ac00ab00ab,0xbb00ba00ba00ba00b900b900b900b800b700b600b500b500b500b400b400b3,0xc200c100c100c100c000c000bf00bf00bf00be00bd00bd00bd00bc00bc00bb,0xca00c900c800c800c700c700c600c500c500c500c400c400c300c300c300c2,0xd200d100d100d000d000cf00ce00ce00ce00cd00cd00cd00cc00cb00cb00ca,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0xe700e600e500e400e300e300e200e100e100e000df00de00de00dd00dc00db,0xf600f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e7,0x10601050104010301020101010000ff00fe00fd00fc00fb00fa00f900f800f7,0x1100110010f010f010e010e010d010c010c010b010a010a0109010801070106,0x113011301130113011301130113011301130113011201120112011101110110,0x115011401140111011101120113011301130113011301130113011301130113,0x11f00b4011e011d011c011c011b011b011a0119011801180117011701160116,0x12a012a01290129012801270126012501240123012201210120012000b300b3,0x1350135013401330132013201310130012f012e012e012d012d012c012b012b,0x13e013d013c013b013b013a0139013801380137013601360134013401350135,0x14901490148014801470147014601450144014301420142014101410140013f,0x1540154015301530152015201510150014f014f014e014e014d014c014b014a,0x15d015c015b015b015b015b015a015a015a0159015801570157015601560155,0x1620161016101600160015f015e015e015e015e015e015e015e015d015d015d,0x16c016b016a0169016801680167016601660165016401640163016301620162,0x17b017a0179017801770176017501740173017201710170016f016e016d016c,0x18b018a0189018801870186018501840183018201810180017f017e017d017c,0x1980198019701960196019501940193019201910190018f018e018d018c018b,0x1a301a201a101a101a001a0019f019f019e019e019d019c019b019b019a0199,0x1aa01aa01aa01a901a801a701a701a601a601a601a501a501a501a401a401a3,0x1b101b001b001af01af01af01ae01ae01ae01ad01ac01ac01ab01ab01ab01aa,0x1b901b801b801b701b701b701b601b501b501b401b401b401b301b301b201b2,0x1c301c201c101c001c001c001bf01bf01be01bd01bd01bc01bb01ba01ba01ba,0x1cb01cb01ca01ca01c901c901c801c701c601c601c501c501c401c401c301c3,0x1d801d701d601d501d401d301d201d101d001cf01ce01ce01cd01cc01cc]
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

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 768) : refOK localPhase0 refs0 i := by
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
  have hh := refChecked0_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨192,64,12,12⟩
def refs1 : Array ℕ := #[0x1e701e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d9,0x1f3001a01f201f101f001ef01ee01ed01ec01ec01eb01eb01ea01e901e801e8,0x1fc01fc01fc01fc01fb01fb01fb01fa01f901f901f801f701f701f601f501f4,0x20002000200002901ff01ff01ff01ff01ff01ff01fe01fe01fd01fd01fd01fc,0x206020502040204020402030202002c02010201020102010201020002000200,0x2110210020f020e020e020d020c020c020b020a020902090208020702070206,0x21c021c021b021a021902190218021802170216021502140213021302120212,0x227022602250225022402240223022202220221004c02200220021f021e021d,0x22f022f022e022d022d022c022c022b022b022a022902290228022802270227,0x237023702360062006100610235023502340234023302330232023202310230,0x241024102410240023f023f023e023d023c023c023b023a023a023902390238,0x247024702460246024602450245024500740073007202440244024402430242,0x24b024a024a024a024a024a0249024802480078007800780078007802470247,0x24f024e024e024d024d024d024c007f007f007e007e007e007d007d024b024b,0x2560255025402530252008a008900890088008800870087025102510250024f,0x9c009b009a009900980097009600950095025b025b025a025a025902580257,0xaa00aa00a902670266026502640263026202610260025f025e025d025c009c,0x26a026a02690269026800b100b000b000af00af00ae00ae00ad00ac00ab00ab,0xbb00ba00ba00ba00b900b900b900b800b700b7026c026c026c026b026b026a,0xc200c100c100c100c000c000bf00bf00bf00be00bd00bd00bd00bc00bc00bb,0x27302720271027102700270026f026e026e026e026d00c400c300c300c300c2,0xd200d100d100d000d000cf00ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0xe700e600e500e400e300e300e200e100e100e000df00de00de00dd00dc00db,0xf600f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e7,0x27c027b027a02790278027702760275027400fd00fc00fb00fa00f900f800f7,0x1100110010f010f010e010e010d010c010c010b010a010a0109027e027d027c,0x113011301130113011301130113011301130113011201120112011101110110,0x11501140114028102810280027f027f027f027f027f027f027f027f027f0113,0x2860285028402830282011c011b011b011a0119011801180117011701160116,0x12a012a01290129012801270126012501240124028a02890288028802870287,0x1350135013401340292029202910290028f028e028e028d028d028c028b012b,0x13e013e029a0299029902980297029602960295029402940293013401350135,0x2a202a202a102a102a002a0029f029e029d029c029b0142014101410140013f,0x2aa02aa02a902a902a802a802a702a602a502a502a402a4014d014c014b02a3,0x2b0015d02af02af02af02af02ae02ae02ae02ad02ac02ab02ab015601560155,0x2b302b2016101600160016002b102b102b102b102b102b102b102b002b002b0,0x2bd02bc02bb02ba02b902b902b802b702b702b602b502b502b402b402b302b3,0x2cc02cb02ca02c902c802c702c602c502c402c302c202c102c002bf02be02bd,0x2dc02db02da02d902d802d702d602d502d402d302d202d102d002cf02ce02cd,0x2e902e902e802e702e702e602e502e402e302e202e102e002df02de02dd02dc,0x2f401a302f302f302f202f202f102f102f002f002ef02ee02ed02ec02eb02ea,0x2fb02fb02fb02fa02f902f902f902f802f702f702f602f602f602f502f502f4,0x3020301030103000300030002ff02ff02ff02fe02fd02fd02fc02fc02fc02fb,0x30803070307030603060306030501b601b60304030403040303030303020302,0x31103100310030f030f030f030e030e030d030c030c030c030b030a03090309,0x1cb01cb01ca01ca01c901c901c801c803140314031303130312031203110311,0x1d901d801d701d601d501d401d301d201d101d001cf01ce01ce01cd01cc01cc]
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

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 768) : refOK localPhase1 refs1 i := by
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
  have hh := refChecked1_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨192,64,24,12⟩
def refs2 : Array ℕ := #[0x3230323032203210320031f031e031d031c031b031a03190318031703160315,0x32e032e032d032c032b032a032903280327032703260326032501ea03240324,0x33703370337033703360336033603350334033403330332033203310330032f,0x33b033b033b0200033a033a033a033a033a033a033903390338033803380337,0x3420341034003400340033f033e033e033d033c033c033c033c033b033b033b,0x34d034c0210034b034b034a0349034903480347034603460345034403430342,0x35803580357035603550355035403540353035203510350034f034f034e034e,0x36303620361036103600360035f035e035e035d0221035c035c035b035a0359,0x22f022f036a0369036903680368036703670366036503650364036403630363,0x37303730372037103700370036f036f036e036e036d036d036c036c036b0230,0x37b037b037b037a023f023f023e037903780378037703760376037503750374,0x382038203810381038102450245024502450380037f037e037e037e037d037c,0x38403830383024a024a024a0249024802480248024802480248024803820382,0x388024e024e024d024d024d024c038703870386038603860385038503840384,0x2560255025402530252038e038d038d038c038c038b038b038a038a03890388,0x39703960395039403930392039103900390038f038f025a025a025902580257,0x39800aa00a902670266026502640263026202610260025f025e025d025c0397,0x26a026a0269026902680268039e039e039d039d039c039c039b039a03990399,0xbb00ba00ba00ba00b900b900b900b800b700b7026c026c026c026b026b026a,0x3a203a103a103a103a003a0039f00bf00bf00be00bd00bd00bd00bc00bc00bb,0x27302720271027102700270026f026e026e026e026d026d03a303a303a303a2,0xd200d100d100d000d000cf00ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0xe700e600e500e400e300e300e200e100e100e000df00de00de00dd00dc00db,0x3a7039803a603a503a400f100f000ef00ee00ed00ec00eb00ea00e900e800e7,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x1100110010f010f010e010e010d010c010c010b010a010a0109027e027d027c,0x27f027f027f027f027f027f027f027f027f027f028001120112011101110110,0x3ad01140114028102810280027f027f027f027f027f027f027f027f027f027f,0x2860285028402830282028203b303b303b203b103b003b003af03af03ae03ae,0x3bb03bb03ba03ba03b903b803b703b603b503b503b402890288028802870287,0x3c003c00293029303bf03bf03be03bd03bc028e028e028d028d028c028b028b,0x3c503c503c403c303c303c203c1029602960295029402940293029303c003c0,0x3cd03cd03cc03cc03cb03cb03ca03c9029d029c029b029b03c803c803c703c6,0x3d703d703d603d603d503d503d403d303d202a502a402a403d103d003cf03ce,0x2b002b003de03de03de03de03dd03dd03dd03dc03db03da03da03d903d903d8,0x3e303e202b203e103e103e103e003e003e003e003e003e003e003df02b002b0,0x3ed03ec03eb03ea03e903e903e803e703e703e603e503e503e403e403e303e3,0x3fc03fb03fa03f903f803f703f603f503f403f303f203f103f003ef03ee03ed,0x40c040b040a040904080407040604050404040304020401040003ff03fe03fd,0x41904190418041704170416041504140413041204110410040f040e040d040c,0x4230423042204220421042104200420041f041f041e041d041c02ed041b041a,0x429042904290428042704270427042602f802f8042504250425042404240423,0x430042f042f042e042e042e042d042d042d042c042b042b042a042a042a0429,0x437043604360435043504350434043404340433043204320431043104300430,0x31103100310043d043d043d043c043c043b043a043a043a043904380438030a,0x1cb01cb01ca01ca01c901c901c801c803140314031303130312031203110311,0x315044804470446044504440443044204410440043f043e043e01cd01cc01cc]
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

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 768) : refOK localPhase2 refs2 i := by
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
  have hh := refChecked2_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨192,32,36,12⟩
def refs3 : Array ℕ := #[0x45504540453045204520451045104500450044f044e044d044c044b044a0449,0x46304630462046204610460045f045e045d045c045b045a0459045804570456,0x46e046d046d046d046c046b046b046a046a0469046804670467046604650464,0x472047204720471047104700470047004700470046f046f046f046f046f046e,0x478047704770477047604760475047504740474047304730472047204720472,0x48204810480047f047f047e047d047c047c047b047a047a0479047904780478,0x48b048b048a048a048904880487048604850485048404840483048304820482,0x49904980497049704960496049504940493049204910490048f048e048d048c,0x4a004a0049f049e049e049d049d049c049c049b049a03650364036404990499,0x3730373037204a904a804a804a704a604a504a504a404a404a304a304a204a1,0x4b3037b037b037b04b204b204b104b004af04af04ae04ad04ad04ac04ab04aa,0x38203820382038203810381038104b704b704b604b504b504b404b404b404b3,0x4ba0383038303830383038304b904b904b904b904b904b904b804b804b80248,0x4c104c004c004bf04bf04bf04be04bd04bd04bc04bc04bc04bb038403840384,0x4c904c904c804c804c704c704c604c504c404c404c304c3038a04c203880388,0x3970396039403940392039204d0039004cf038f04ce04cd04cc04cb04ca04ca,0x39804da04d903a503a404d804d704d604d504d404d304d204d1025d025c0397,0x26a026a02690269026804dd039e039e039d04dc039c039c039a039a039904db,0x4e104e104e000ba00b900b900b900b800b800b804df04df04df04de04de026a,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0x4e400e600e500e400e300e300e200e100e100e000df00de00de00dd00db00db,0x398039804d903a503a404d704d704d504d504e604d304d204d104e504e404e4,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e7010c010c010b010a010a0109027e027d027c,0x27f027f027f027f027f027f027f027f027f027f0280028002800281028104e9,0x3ae04ee04ed04ed04ec04ec04eb04eb04ea04ea04ea04ea04ea027f027f027f,0x4f404f304f304f204f204f104f003b303b303b103b103b004ef03af03af03ae,0x4fd04fd04fc04fb04fa03b803b703b604f903b503b404f804f704f604f504f4,0x50305030502029303bf03bf03be03bd03bc050105010500050004ff04fe04fe,0x50c050c050b050a050903c103c1050805080507050605060505050505040503,0x51705170516051605150514051305120511051105100510050f050e050d050d,0x521052105210520051f051e051e051d051d051c051b051a051a051905190518,0x529052905290528052805280528052705270526052505250524052405230522,0x52f052e052d052d052d052d052c052c052c052c052c052c052b052b052a0529,0x53805370536053505340534053305320532053105300530052f052f052f052f,0x5470546054505440543054205410540053f053e053d053c053b053a05390538,0x5570556055505540553055205510550054f054e054d054c054b054a05490548,0x56105610560055f055f055e055e055d055d055c055b055a0559055905580557,0x56a056a05690569056805680567056605650565056405640563056304560562,0x5710571057105710570056f056f056e056e056e056d056c056c056b056b056a,0x579057805780577057705770576057605760575057405740573057305730572,0x57f057e057e057d057d057d057c057c057c057b057b057a057a057a05790579,0x587058605860585058505850584058405840583058205820581058005800580,0x5900590058f058f058e058e058d058c058b058a058905890588058805870587,0x4490449059a059a059905980597059605960595059505940593059205910591]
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

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 768) : refOK localPhase3 refs3 i := by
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
  have hh := refChecked3_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨224,32,36,12⟩
def refs4 : Array ℕ := #[0x45504540453045204520451045104500450044f044e044d044c044b044a0449,0x4640463059b046204610460045f045f045d045d045b045b0459045904570457,0x46d046d046d046d046c046b046b046a046904690468059c0467046604650464,0x4730473047304730472059d059d059d059d059d046f046f046f046f046f046d,0x5a205a105a105a005a005a0059f059f059f0475059e059e059e047304730473,0x5ac05ab05aa05a905a905a805a705a605a605a505a505a505a405a405a305a3,0x5b705b705b605b505b405b405b305b305b205b105b005af05ae05ae05ad05ad,0x4990498049704970496049604950494049405ba035d0490049005b905b8048d,0x5be05be05bd05bc05bc05bb05bb049c049c049b049a03650364036404990499,0x5c905c905c805c705c605c605c505c505c405c305c205c205c105c105c005bf,0x5d405d305d205d205d105d105d105d005d005cf05ce05cd05cd05cc05cb05ca,0x24902490249024902480248024803820382038205d705d705d705d605d605d5,0x5db05da05da05da05da05da05d905d905d905d805d805d805d805d805d80249,0x4c104c005df04bf04bf05de04bd04bd04bd05dd05dd05dd05dc04ba04ba05db,0x4c904c904c804c804c704c704c604c504c404c404c304c304c204c2038804c1,0x3970396039503940393039204d0039004cf038f04ce04cd04cc04cb04ca04ca,0x4da04da05e003a403a404d704d704d504d504e604d304d204d1025d025c0397,0x5e705e705e605e605e505e505e405e405e305e305e205e205e105e104db04db,0x5ee05ee05ee05ed05ec05eb05eb05ea05ea05ea05e905e905e905e805e805e7,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0x607060706060606060506040603060306020602060106010600060005ff05ff,0x4e400e600e500e400e3060c00e200e1060b00df00df060a060a060900db0608,0x3a7039803a603a503a404d804d704d604d504e604d304d204d104e5060d04e4,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e7010c010c010b010a010a0109027e027d027c,0x27f027f027f027f027f027f027f027f027f027f0280028002800281028104e9,0x4ef06100610061004ee04ee060f060f060f04eb04eb04eb04eb060e027f027f,0x4f5061a061906180617061706160615061406130612061206110611061104ef,0x1400623062204fc06210620061f061f061e061e061d061d061c061c061b061b,0x5030503050202930294029403be03bd03bd0298050106260626062506240624,0x62b062b062a062903c303c203c1050805080628062706270502050205030503,0x634063406330633063203cb03ca03c906310630062f062f062e062e062d062c,0x63e063d063d0522063c063c063b063a063a03d2063906390638063706360635,0x640064006400640052a052a052a05290529052903da03da03da063f063f063e,0x645064403e20643064306430642064206420642064106410641064103df0640,0x53805370536053505340534053305320532053105300530052f052f06450645,0x5470546054505440543054205410540053f053e053d053c053b053a05390538,0x5570556055505540553055205510550054f054e054d054c054b054a05490548,0x6490649056006480648055e0647055d055d055c055b055a0559064605580557,0x65206510650064f064e064e064d064d064c064c064b064b064a064a05620562,0x659065906580658065706570657065606560656065506540654065306530651,0x65f065e065e057a057a057a065d065d065d065c065b065b065a065a065a0659,0x6650664066406640663066306620662066206610661066006600660065f065f,0x66603100310043d043d043d043c043c043b043a043a043a0439043804380438,0x66b066b066a066a0669066901c701c701c60314066806680667066703110666,0x4490672059a06710599067005970596066f0595066e05930593066d066c066c]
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

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 768) : refOK localPhase4 refs4 i := by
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
  have hh := refChecked4_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨192,32,48,6⟩
def refs5 : Array ℕ := #[0x67e0561067d067c067c067b067b067a067a0679067806770676067506740673,0x68c068c068b068b068a0689068806870686068506840683068206810680067f,0x697069606960696069506940694069306930692069106900690068f068e068d,0x69a069a069a0699069906990471047104710471069806980698069806980697,0x69f069e069e069e069d069d069c069c069b069b04740474069a069a069a069a,0x6a806a7048106a606a606a506a406a306a306a206a106a106a006a0069f069f,0x6b106b106b006b006af06ae06ad06ac06ab06ab06aa06aa06a906a906a806a8,0x6bd06bc06bb06bb06ba06ba06b906b806b70492049206b606b506b406b306b2,0x6c306c3050b050a050a06c206c206c106c106c006bf049a06be06be06bd06bd,0x6cc06cc06cb06ca06c906c906c806c706c606c606c506c504a304a304a206c4,0x4b306d306d306d306d206d206d106d006cf06cf06ce06cd06cd04ac04ab04aa,0x6d906d906d906d906d806d806d806d706d706d606d506d506d406d404b404b3,0x5dc06db06db06db06db06db06da06da06da06da06da06da04b804b804b804b8,0x6df06de06de06dd06dd06dd06dc04bd04bd04bc04bc04bc04bb04bb04bb04bb,0x4c904c904c804c804c704c704c604c606e406e406e306e306e206e106e006e0,0x4e406ed06ec06ec06eb06eb06ea06e906e806e706e606e504cc04cb04ca04ca,0x39804da04d903a503a404d804d704d604d504d404d304d204d104e5060d04e4,0x6f506f506f406f406f306f206f106f106f006ef06ee039c039a039a039904db,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0xe700e600e500e400e300e300e200e100e100e000df00de00de00dd00db00db,0x398039804d903a503a404d704d704d504d504e604d300eb00ea00e900e700e7,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e706fb06fb06fa010a010a0109027e027d027c,0x27f027f027f027f027f027f027f027f027f027f0280028002800281028104e9,0x3ae04ee04ed04ed04ec04ec04eb04eb04ea04ea04ea04ea04ea04ea04ea027f,0x4f404f304f304f204f204f104f004f004f006fc03b103b004ef03af03af03ae,0x4fd04fd04fc04fb04fa06ff06fe06fd04f903b503b404f804f704f604f504f4,0x50305030502050207030703070207010700050105010500050004ff04fe04fe,0x50c050c050b050a050a06c206c206c106c10704050605060505050505040503,0x51705170516051605150515070807070706070607050510050f050e050d050d,0x521052105210520051f051e051e051d051d070b070a07090709051905190518,0x711071107110710052805280528052705270526070f070f070e070e070d070c,0x52f052e052e052e052e052e07120712052c052c052c052c052b052b052b0711,0x53805370536053505340534071607150715071407130713052f052f052f052f,0x7210720071f071e071d054205410540053f053e071c071b071a071907180717,0x5570556055505540553072807270726072507240723054c054b054a05490722,0x72f072f072e067c055f055e055e055d055d072d072c072b072a072a07290557,0x734056a05690569073307330732073107300730056405640563056304560562,0x7370737073707370736056f056f056e056e056e056d056d056d073507350734,0x73c05780578057705770577073b073b073b073a073907390573057305730738,0x57f057e057e057d057d057d057c057c057c057b057b073d073d073d073c073c,0x740073f073f073e073e05850584058405840583058205820581058005800580,0x749074807470747074607460745074407430743074207420741074107400740,0x673067307520752075105990750074f074f074e074e074d074c074b074a074a]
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

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 768) : refOK localPhase5 refs5 i := by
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
  have hh := refChecked5_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨192,32,54,6⟩
def refs6 : Array ℕ := #[0x67e05610757055f055f055e055e055d067a0679067806770756075507540753,0x75e068c068b068b068a06890688075d075c075b075a0759075806810680067f,0x69707650765076507640763076306930693069206910762076207610760075f,0x69a069a069a0699069906990699069906990699076607660698069806980697,0x769076807680768069d069d069c069c069b069b069b069b0767076707670767,0x6a806a706a7076d076d076c076b076a06a306a206a106a106a006a007690769,0x6b106b106b006b006af06ae07710770076f076f076e076e06a906a906a806a8,0x77706bc06bb06bb06ba06ba06b906b806b707760776077507740773077206b2,0x7790779050b050a050a06c206c206c106c106c006bf06bf0778077807770777,0x77e077e077d06ca06c906c906c806c706c606c606c506c5077c077c077b077a,0x78307820782078206d206d206d106d006cf06cf06ce06cd06cd07810780077f,0x784078406d906d906d806d806d806d706d706d606d506d506d406d406d40783,0x5dc06db06db06db06db06db06da06da06da06da06da06da0785078507850785,0x6df06de06de06dd06dd06dd06dc07880788078707870787078604bb04bb04bb,0x789078904c804c804c704c704c604c606e406e406e306e306e206e106e006e0,0x4e406ed06ec06ec06eb06eb06ea06e906e806e706e606e5078c078b078a078a,0xf504da04d903a503a404d804d704d604d504d404d304d204d104e5060d04e4,0x6f506f506f406f406f306f206f106f106f006ef06ee06ee078e078e00f7078d,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0x4e400e600e500e400e300e300e200e100e100e000df00de00de00dd00db00db,0x398039804d903a503a404d704d704d504d504e604d304d204d104e504e404e4,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e706fb06fb06fa07930793079207910790078f,0x4ea04ea04ea04ea04ea027f027f027f027f027f0280028002800281028104e9,0x3ae04ee04ed04ed04ec04ec04eb04eb04ea04ea04ea04ea04ea04ea04ea04ea,0x4f404f304f304f204f204f104f004f004f006fc06fc07970796079507950794,0x4fd04fd04fc04fb04fa06ff06fe06fd079d079c079b079a0799079804f504f4,0x5030503050205020703070307020701070007a107a107a007a0079f079e04fe,0x7a5050c050b050a050a06c206c206c106c1070407a407a407a307a307a20777,0x7aa07aa07a905160515051507080707070607060705070507a807a707a607a6,0x7b007b007b007af07ae07ad051e051d051d070b070a0709070907ac07ac07ab,0x71107110711071007100710071007b207b207b1070f070f070e070e070d070c,0x7b507b4052e052e052e052e07120712071207120712071207b307b3052b0711,0x71707b907b807b707b607b607160715071507140713071307b507b507b507b5,0x7c00720071f071e071d07bf07be07bd07bc07bb07ba071b071a071907180717,0x7ca07c907c807c707c607280727072607250724072307c507c407c307c207c1,0x72f072f072e067c067c067b067b067a067a0679072c072b072a072a072907ca,0x734073407d107d107d007d007cf07310730073007ce07ce07cd07cd07cc07cb,0x7d507d507370737073607d407d407d307d307d307d2056d056d073507350734,0x73c07da07da07d907d907d907d8073b073b073a0739073907d707d707d707d6,0x57f057e057e057d057d057d057c057c057c057b057b073d073d073d073c073c,0x740073f073f073e073e073e07dd07dd07dd07dc07db05820581058005800580,0x749074907e307e307e207e207e107440743074307e007e007df07df07de07de,0x7530753075207520751075107e607e507e507e407e4074d074c074b074a074a]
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

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 768) : refOK localPhase6 refs6 i := by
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
  have hh := refChecked6_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨224,32,48,6⟩
def refs7 : Array ℕ := #[0x67e0561067d067c067c067b067b067a067a0679067806770676067506740673,0x68d068c07e8068b068a0689068807e706860686068406840682068206800680,0x765069606960696069506940694069306920692069104680690068f068e068d,0x474047404740474069a069a0472047204720472069806980698069806980765,0x47907eb07eb07ea07ea07ea07e907e907e9069c047504750475047404740474,0x7f507f407f307f207f207f107f007ef07ef07ee07ee07ee07ed07ed07ec07ec,0x800080007ff07fe07fd07fd07fc07fc07fb07fa07f907f807f707f707f607f6,0x6bd06bc06bb06bb06ba06ba06b906b806b805ba05ba06b606b60802080106b3,0x80608060805080408040803080306c106c106c006bf049a06be06be06bd06bd,0x80e080e080d080c080b080b080a080a080908080807080705c105c105c005c0,0x5d405d4081408140813081308130812081208110810080f080f05cc05cb05ca,0x4b904b904b904b904b804b804b806d906d906d9081608160816081505d605d5,0x81a0819081908190819081908180818081808170817081705d805d805d804b9,0x6df06de081c06dd06dd081b078804bd04bd05dd05dd05dd05dc05dc05dc081a,0x4c904c904c804c804c704c704c604c606e406e406e306e306e106e106e006df,0x4e406ed081e06ec081d06eb06ea06e906e806e706e606e504cc04cb04ca04ca,0x4da04da05e003a403a404d704d704d504d504e604d304d204d104e5060d04e4,0x824082408230823082208220821082108200820081f05e205e105e104db04db,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0x607060706060606060506040603060306020602060106010600060005ff05ff,0xe700e600e500e400e3060c00e200e1060b00df00df060a060a060900db0608,0x3a7039803a603a503a404d804d704d604d504e604d300eb00ea00e900e800e7,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e706fb06fb06fa010a010a0109027e027d027c,0x27f027f027f027f027f027f027f027f027f027f0280028002800281028104e9,0x4ef06100610061004ee04ee060f060f060f04eb04eb04eb04eb04eb04ea027f,0x4f5061a061906180617061706160616082b082a0612061206110611061104ef,0x1400623062204fc06210621082c082c061e061e061d061d061c061c061b061b,0x503050305020502062706270702070107010298050106260626062506240624,0x62b062b062a06290629082d06c206c106c106c0062706270502050205030503,0x63406340633063306320632083208310830082f082e062f062e062e062d062c,0x63e063d063d0522063c063c063b063a063a063a083408340833063706360635,0x52c052c052c052c052a052a052a052905290529083708370837083608360835,0x64506440644083908390839083808380642064206410641064106410641052c,0x53805370536053505340534071607150715071407130713052f052f06450645,0x7210720071f071e071d054205410540053f053e071c071b071a071907180717,0x5570556055505540553072807270726072507240723054c054b054a05490722,0x83c083c072e083b0648055e0647055d055d072d072c072b072a083a07290557,0x84006510650064f083f083f083e083e083d083d064b064b064a064a05620562,0x845084508440844084306570657065606560656065506550655084208420841,0x57c065e065e057a057a057a057905790579057808460846065a065a065a0845,0x6650664066406640663066306620662066206610661084708470847057c057c,0x84801c201c2030f030f043d043c043c043b043a043a043a0439043804380438,0x850084f084e084e084d084d084c084c084b084b084a084a0849084901c30848,0x673085707520856075108550750074f0854074e0853074c074c085208510851]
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

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 768) : refOK localPhase7 refs7 i := by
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
  have hh := refChecked7_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨224,32,54,6⟩
def refs8 : Array ℕ := #[0x67e05610757055f055f055e055e055d067a0679067806770756075507540753,0x75f068c07e8068b068a068906880688075c075c075a075a0758068206800680,0x76507650765076507640763076306930692069206910691076207610760075f,0x474047404740474069a069a069a069a069a069a076607660698069806980765,0x6a008590859085807ea07ea07e907e907e9069c069c069c069c069b069b069b,0x7f507f4085f085e085e085d085c085b07ef07ee07ee07ee07ed07ed085a085a,0x800080007ff07fe07fd07fd08640864086308620861086007f707f707f607f6,0x77706bc06bb06bb06ba06ba06b906b806b805bb05bb077507750866086506b3,0x86708670805080408040803080306c106c106c006bf06bf0778077807770777,0x86b086b086a080c080b080b080a080a08090808080708070869086908680868,0x8700870086f086f0813081308130812081208110810080f080f086e086d086c,0x6da06da04b904b904b804b804b806d906d906d9081608160816081508150871,0x81a0819081908190819081908180818081808170817081708170817081706da,0x6df06de081c06dd06dd081b078807880788087308730873087205dc05dc081a,0x789078904c804c804c704c704c604c606e406e406e306e306e106e106e006df,0x4e406ed081e06ec081d06eb06ea06e906e806e706e606e5078c078b078a078a,0x87404da05e003a403a404d704d704d504d504e604d304d204d104e5060d04e4,0x824082408230823082208220821082108200820081f081f08750875078d078d,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0x607060706060606060506040603060306020602060106010600060005ff05ff,0x4e400e600e500e400e3060c00e200e1060b00df00df060a060a060900db0608,0x3a7039803a603a503a404d804d704d604d504e604d304d204d104e5060d04e4,0x27c027b027a02790278027702760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e706fb06fb06fa07930793079207910790078f,0x4ea04ea04ea04ea04ea027f027f027f027f027f0280028002800281028104e9,0x4ef06100610061004ee04ee060f060f060f04eb04eb04eb04eb04eb04ea04ea,0x4f5061a061906180617061706160616082b082a087708770876087608760796,0x1400623062204fc06210621082c082c087a087a0879087908780878061b061b,0x5030503050205020627062707020701070103c207a1087d087d087c087b0624,0x87e062b062a06290629082d06c206c106c106c006bf06bf0778077807770777,0x88308830882063306320632083208310830082f082e082e088108810880087f,0x83508880888070c08870887063b063a063a063a083408340833088608850884,0x52c052c052c052c052b052b052b071107110711083708370837083608360835,0x88b088a0644083908390839083808380838083808890889088908890641052c,0x71707b907b807b707b607b607160715071507140713071307b507b5088b088b,0x7c00720071f071e071d07bf07be07bd07bc07bb07ba071b071a071907180717,0x7ca07c907c807c707c607280727072607250724072307c507c407c307c207c1,0x83c083c072e083b083b067b088c067a067a0679072c072b072a083a072907ca,0x84008410892089108900890088f083e083d083d088e088e088d088d07cb07cb,0x895089508440844084308430843089408940894089306550655084208420841,0x57c057b057b073d073d073d073c057905790578084608460896089608960895,0x6650664066406640663066306620662066206610661084708470847057c057c,0x84801c201c2030f030f030f030e030e030d030c030c043a0439043804380438,0x8500850089d089d089c089c089b084c084b084b089a089a0899089908980897,0x75308a107520856075108a007e607e5089f07e4089e074c074c085208510851]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 768) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨192,32,60,6⟩
def refs9 : Array ℕ := #[0x8a408a308a2055f055f055e055e055d055d072d072c072b072a083a07540753,0x75e075e08ab08ab08aa08a908a8075d075c075b075a0759075808a708a608a5,0x8b108b00765076507640763076308af08af08ae08ad08ac08ac07610760075f,0x7670767076708b208b208b206990699069906990766076607660766076608b1,0x76907680768076808b508b508b408b408b308b3069b069b0767076707670767,0x8ba08b906a7076d076d076c076b076a076a08b808b708b708b608b607690769,0x8be08be08bd08bd08bc06ae07710770076f076f076e076e08bb08bb08ba08ba,0x77707a207a307a307a407a4070406b806b707760776077507740773077208bf,0x779077908c00509050903c103c1050806c106c006bf06bf0778077807770777,0x77e077e077d08c508c408c408c308c208c106c606c506c5077c077c077b077a,0x78307820782078208c908c908c808c708c608c606ce06cd06cd07810780077f,0x78407840784078408cb08cb08cb08ca06d706d606d506d506d406d406d40783,0x87208cc08cc06db06db06db06da06da06da06da06da06da0785078507850785,0x6df06de06de06dd06dd06dd06dc078807880787078707870786078607860786,0x789078908cf08cf08ce08ce08cd08cd06e406e406e306e306e206e106e006e0,0x4e406ed06ec06ec06eb06eb06ea06e906e806e706e606e5078c078b078a078a,0xf5087408d000f300f200f100f004d604d504d404d304d204d104e5060d04e4,0x6f506f506f406f406f306f206f106f106f006ef06ee06ee078e078e00f7078d,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0x4e406ed081e06ec081d081d08d100e100e100e000df00de00de00dd00db00db,0x398039804d903a503a404d704d704d504d504e604d304d204d104e504e404e4,0x78f08d608d508d408d308d202760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e706fb06fb06fa07930793079207910790078f,0x4ea04ea04ea04ea04ea04ea04ea04ea04ea04ea08d7028002800281028104e9,0x79408da08d908d908d808d804eb04eb04ea04ea04ea04ea04ea04ea04ea04ea,0x8dd08dc08dc08db04f204f104f004f004f006fc06fc07970796079507950794,0x8e208e208e108e008df06ff06fe06fd079d079c079b079a0799079808de08dd,0x77707770778077808e308e307020701070007a107a107a007a0079f079e079e,0x7a507a5049f049e049e049d049d06c106c1070407a407a407a307a307a20777,0x7aa07aa07a907a908e708e708e608e508e407060705070507a807a707a607a6,0x7b007b007b007af07ae07ad07ad08eb08eb08ea08e908e8070907ac07ac07ab,0x8f108f108f108f007100710071007b207b207b108ef08ef08ee08ee08ed08ec,0x7b507b407b407b407b407b408f208f2071207120712071207b307b307b308f1,0x8f707b907b807b707b607b608f608f508f508f408f308f307b507b507b507b5,0x7c00901090008ff08fe08fd08fc07bd07bc07bb07ba08fb08fa08f908f808f7,0x7ca07c907c807c707c609070906090509040903090207c507c407c307c207c1,0x45404540908045204520451067b067a067a0679067806770756075607540753,0x90d073407d107d107d007d007cf090c090b090b090a090a090907cd07cc07cb,0x7d507d507d507d5091109100910090f07d307d307d207d207d2090e090e090d,0x73c07da07da07d907d907d907d807d807d8091409130913091207d707d707d6,0x915057e057e057d057d057d057c057c057c057b057b073d073d073d073c073c,0x7de0919091909180918091807dd07dd07dd07dc07db07db0917091609160916,0x91e074907e307e307e207e207e1091d091c091c091b091b091a07df07de07de,0x753075309260926092509250924092307e507e407e4092209210920091f091f]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 768) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨192,32,66,6⟩
def refs10 : Array ℕ := #[0x8a408a308a2092709270416041604140414072d072c072b072a083a072907ca,0x92f092f092e08ab08aa08a908a8092d092c092b092a0929092808a708a608a5,0x8b108b008b008b0093509340934093308af08ae08ad08ac08ac093209310930,0x7670767076708b208b208b208b208b208b208b20936093607660766076608b1,0x93909380938093808b508b508b408b408b308b308b308b30937093709370937,0x8ba08b908b9093d093d093c093b093a076a08b808b708b708b608b609390939,0x8be08be08bd08bd08bc094209410940093f093f093e076e08bb08bb08ba08ba,0x77707a207a307a307a407a407040947094609450945094409430773077208bf,0x779077908c00509050903c103c1050805080628062706270502050207770777,0x77e077e077d08c508c408c408c308c208c108c1094a094a094909490948077a,0x78307820782078208c908c908c808c708c608c6094f094e094e094d094c094b,0x78407840784078408cb08cb08cb08ca08ca0952095109510950095006d40783,0x87208cc08cc08cc08cc08cc09530953095306da06da06da0785078507850785,0x6df06de06de06dd06dd06dd06dc078807880787078707870786078607860786,0x789078908cf08cf08ce08ce08cd08cd09570957095609560955095406e006e0,0x4e406ed06ec06ec06eb06eb06ea06e906e806e706e606e5078c078b078a078a,0xf5087408d000f300f200f100f000ef00ee00ed00ec00eb00ea04e5060d04e4,0x6f506f506f406f406f306f206f106f106f006ef06ee06ee078e078e00f7078d,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0xda00da00d900d900d800d800d700d700d600d600d500d500d400d400d300d3,0x4e406ed081e06ec081d081d08d1095b095b095a09590958095800dd00db00db,0x398039804d903a503a404d704d704d504d504e604d304d204d104e504e404e4,0x78f08d608d508d408d308d209610960095f095e095d095c03a9039b03a80399,0x96204e90115011504e804e804e706fb06fb06fa07930793079207910790078f,0x4ea04ea04ea04ea04ea04ea04ea04ea04ea04ea08d708d708d704ec04ec0962,0x79408da08d908d908d808d809640964096309630963096304ea04ea04ea04ea,0x8dd08dc08dc08db08db0967096609660966096506fc07970796079507950794,0x8e208e208e108e008df096d096c096b096a09690968079a0799079808de08dd,0x77707770778077808e308e3097209710970096f096f096e07a0079f079e079e,0x7a507a5049f049e049e049d049d049c049c06b906ba06ba06bb07a307a20777,0x977097707a907a908e708e708e608e508e408e40976097609750974097307a6,0x97d097d097d097c097b097a07ad08eb08eb08ea08e908e808e8097909790978,0x8f108f108f108f008f008f008f0097f097f097e08ef08ef08ee08ee08ed08ec,0x982098107b407b407b407b408f208f208f208f208f208f20980098007b308f1,0x8f709870986098509840984098308f508f508f408f308f30982098209820982,0x98e0901090008ff08fe08fd08fc098d098c098b098a0989098808f908f808f7,0x75308a10926099509250994090609050904090309020993099209910990098f,0x323032303220452045204510451045004500998099709960756075607540753,0x90d090d099c099c099b099b099a090c090b090b090a090a0909090903240999,0x99f099f099f07d5091109100910090f090f090f099e099e099e099d090e090d,0x73c07da07da07d907d907d907d807d807d809140913091309120912091209a0,0x91509a209a209a109a109a1065f057c057c057b057b073d073d073d073c073c,0x9a709a609a609180918091809a509a509a509a409a309a30917091609160916,0x91e091e09aa09aa09a909a909a8091d091c091c091b091b091a091a09a709a7,0x7ca07ca07c807c80925092509240923092309ae09ae09ad09ac09ab091f091f]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 768) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 6 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨192,32,72,6⟩
def refs11 : Array ℕ := #[0x9b109b009af092709270416041604140414055c055b055a05590646055807ca,0x92f092f092e092e09b909b809b709b609b5092b092a0929092809b409b309b2,0x9bf09be08b008b00935093409340933093309bd09bc09bb09bb09ba09310930,0x9370937093709c009c009c008b208b208b208b20936093609360936093609bf,0x93909380938093809c309c309c209c209c109c108b308b30937093709370937,0x9c708b908b9093d093d093c093b093a093a09c609c509c509c409c409390939,0x9ca09ca09c908bd08bc094209410940093f093f093e093e09c809c809c709c7,0x50305040505050507a407a4070409470946094509450944094309cd09cc09cb,0x9d009d009cf09ce09ce03c103c1050805080628062706270502050205030503,0x9d509d509d409d309d209d208c308c208c108c1094a094a09490949094809d1,0x9d709d609d609d608c908c908c808c708c608c6094f094e094e094d094c094b,0x78407840784078408cb08cb08cb08ca08ca09520951095109500950095009d7,0x87208cc08cc08cc08cc08cc09530953095309530953095309d809d809d80785,0x9db09da09da09d906dd06dd06dc078807880787078707870786078607860786,0x789078908cf08cf08ce08ce08cd08cd09570957095609560955095409dc09dc,0xe700e600e406ec06eb06eb06ea06e906e806e706e606e5078c078b078a078a,0xf5087408d000f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e7,0x6f506f506f406f406f306f206f106f106f006ef06ee06ee078e078e00f7078d,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0x9de09de09dd00d900d800d800d700d700d600d600d500d500d400d400d300d3,0x4e406ed081e06ec081d081d08d1095b095b095a09590958095809e009df09df,0xaa00aa04d903a503a404d704d704d504d504e604d304d204d104e504e404e4,0x78f08d608d508d408d308d209610960095f095e095d095c09e200ad09e100ab,0x962096203ad03ad09e409e409e306fb06fb06fa07930793079207910790078f,0x963096304ea04ea04ea04ea04ea04ea04ea04ea08d708d708d704ec04ec0962,0x79408da08d908d908d808d80964096409630963096309630963096309630963,0x9e908dc08dc08db08db09670966096609660965096509e809e709e609e609e5,0x9ee09ee08e108e008df096d096c096b096a0969096809ed09ec09eb09ea09e9,0x6bd06bd06be077808e308e3097209710970096f096f096e096e09f009ef09ef,0x9f109f1036a03690369049d049d049c049c06b906ba06ba06bb06bb06bc06bd,0x977097709f509f509f409f409f309f208e408e4097609760975097409730973,0x97d097d097d097c097b097a097a09f909f909f809f709f608e8097909790978,0x9ff09ff09ff09fe08f008f008f0097f097f097e09fd09fd09fc09fc09fb09fa,0x982098109810981098109810a000a0008f208f208f208f209800980098009ff,0xa070a060a0509850984098409830a040a040a030a020a020a01098209820982,0x98e0a0f0a0e0a0d0a0c0a0b0a0a098d098c098b098a098909880a090a080a07,0x673085709260995092509940a150a140a130a120a110a10099209910990098f,0x3230323032203210321031f031f031d031d0998099709960676067606740673,0xa1b0a1b0a1a0a1a099b099b099a0a190a180a180a170a170a16090903240999,0x99f099f099f099f0a1e0a1d0a1d0a1c0a1c090f099e099e099e099d099d0a1b,0x73c07da07da07d907d907d907d807d807d809140913091309120912091209a0,0xa200a1f09a209a109a109a1065f065f065f065e065e057a057a073d073c073c,0x9a709a609a60a240a240a240a230a230a2309a409a309a30a220a210a210a21,0xa2a0a2a0a290a2909a909a909a80a280a270a270a260a260a25091a09a709a7,0x7ca07ca07c807c807c607c60a2e0a2d0a2d0a2c09ae09ad09ac09ab0a2b0a2b]
def localHeights11 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs11 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_0 : ∀ i : Fin 32, refOK localPhase11 refs11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_32 : ∀ i : Fin 32, refOK localPhase11 refs11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_64 : ∀ i : Fin 32, refOK localPhase11 refs11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_96 : ∀ i : Fin 32, refOK localPhase11 refs11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_128 : ∀ i : Fin 32, refOK localPhase11 refs11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_160 : ∀ i : Fin 32, refOK localPhase11 refs11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_192 : ∀ i : Fin 32, refOK localPhase11 refs11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_224 : ∀ i : Fin 32, refOK localPhase11 refs11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_256 : ∀ i : Fin 32, refOK localPhase11 refs11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_288 : ∀ i : Fin 32, refOK localPhase11 refs11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_320 : ∀ i : Fin 32, refOK localPhase11 refs11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_352 : ∀ i : Fin 32, refOK localPhase11 refs11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_384 : ∀ i : Fin 32, refOK localPhase11 refs11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_416 : ∀ i : Fin 32, refOK localPhase11 refs11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_448 : ∀ i : Fin 32, refOK localPhase11 refs11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_480 : ∀ i : Fin 32, refOK localPhase11 refs11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_512 : ∀ i : Fin 32, refOK localPhase11 refs11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_544 : ∀ i : Fin 32, refOK localPhase11 refs11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_576 : ∀ i : Fin 32, refOK localPhase11 refs11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_608 : ∀ i : Fin 32, refOK localPhase11 refs11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_640 : ∀ i : Fin 32, refOK localPhase11 refs11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_672 : ∀ i : Fin 32, refOK localPhase11 refs11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_704 : ∀ i : Fin 32, refOK localPhase11 refs11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_736 : ∀ i : Fin 32, refOK localPhase11 refs11 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked11 (i : ℕ) (hi : i < 768) : refOK localPhase11 refs11 i := by
  by_cases h0 : i < 32
  · have hh := refChecked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked11_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 6 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨192,32,78,6⟩
def refs12 : Array ℕ := #[0x9b109b009af0a300a3002e602e60a2f0a2f055c055b055a0559064605580557,0xa380a380a370a3709b909b809b709b609b50a360a350a340a330a320a3109b2,0x9bf09be09be09be0a3d0a3c0a3c0a3b093309bd09bc09bb09bb09ba0a3a0a39,0x9370937093709c009c009c009c009c009c009c00a3e0a3e09360936093609bf,0xa410a400a400a4009c309c309c209c209c109c109c109c10a3f0a3f0a3f0a3f,0x9c70a450a450a440a440a430a42093a093a09c609c509c509c409c40a410a41,0x9ca09ca09c909c90a4a0a490a480a470a46093f093e093e09c809c809c709c7,0x5030504050505050506050605070a4d0a4c0a4b09450944094309cd09cc09cb,0x9d009d009cf09ce09ce02970297029602960295029406270502050205030503,0x9d509d509d409d309d209d20a510a500a4f0a4f0a4e0a4e09490949094809d1,0x9d709d609d609d60a550a550a540a530a520a52094f094e094e094d094c094b,0xa570a570a570a570a5608cb08cb08ca08ca09520951095109500950095009d7,0x87208cc08cc08cc08cc08cc09530953095309530953095309d809d809d809d8,0x9db09da09da09d909d909d90a5a0a590a590a58078707870786078607860786,0x789078908cf08cf08ce08ce08cd08cd09570957095609560955095409dc09dc,0xe700e600e400e4060c060c0a5c060b0a5b06e706e606e5078c078b078a078a,0xf5087408d000f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e7,0x6f506f506f406f406f306f206f106f106f006ef06ee06ee078e078e00f7078d,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0x9de09de09dd09dd0a5f0a5f0a5e0a5e0a5d00d600d500d500d400d400d300d3,0x4e406ed081e06ec081d081d08d1095b095b095a09590958095809e009df09df,0xaa00aa00a90267026602640264026204d504e604d304d204d104e504e404e4,0x78f08d608d508d408d308d209610960095f095e095d095c09e200ad09e100ab,0x962096203ad03ad09e409e409e30a630a630a620a610a610a6007910790078f,0x963096309630963096309630963096304ea04ea08d708d708d704ec04ec0962,0x9e50a660a650a650a640a640964096409630963096309630963096309630963,0x9e90a6a0a6a0a690a690a680a67096609660965096509e809e709e609e609e5,0x9ee09ee0a700a6f0a6e0a6d0a6c0a6b096a0969096809ed09ec09eb09ea09e9,0x6bd06bd06be06be0a740a740a730a720a71096f096f096e096e09f009ef09ef,0x9f109f1036a0369036903680368036703670495049606ba06bb06bb06bc06bd,0xa790a7909f509f509f409f409f309f20a780a780a770a770a760a7509730973,0xa7f0a7f0a7f0a7e0a7d0a7c097a09f909f909f809f709f609f60a7b0a7b0a7a,0x9ff09ff09ff09fe09fe09fe09fe0a810a810a8009fd09fd09fc09fc09fb09fa,0xa010a830a830981098109810a000a000a000a000a000a000a820a82098009ff,0xa070a060a050a870a860a860a850a840a840a030a020a020a010a010a010a01,0xa8f0a8e0a0e0a0d0a0c0a0b0a0a0a8d0a8c0a8b0a8a0a890a880a090a080a07,0x673085707520856075108a00a94089f0a130a120a110a100a930a920a910a90,0x1e701e701e603210321031f031f031d031d044f044e044d044c044c044a0673,0xa1b0a1b0a1a0a1a0a990a990a980a970a960a960a170a170a160a1601e80a95,0x99f099f099f099f0a1e0a1d0a1d0a1c0a1c0a1c0a9b0a9b0a9b0a9a0a9a0a1b,0x5790578057807d907d907d907d807d807d809140913091309120912091209a0,0xa200a1f0a1f0a9c0a9c0a9c04300430065f065e065e057a057a057a05790579,0xaa20aa10aa10a240a240a240a230a230a230aa00a9f0a9f0a9e0a9d0a9d0a21,0xa2a0a2a0a290a290aa60aa60aa50aa40aa30aa30a260a260a250a250aa20aa2,0x557055705550555055307c60a2e0a2d0a2d0a2c0a2c0aaa0aa90aa80aa70aa7]
def localHeights12 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs12 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_0 : ∀ i : Fin 32, refOK localPhase12 refs12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_32 : ∀ i : Fin 32, refOK localPhase12 refs12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_64 : ∀ i : Fin 32, refOK localPhase12 refs12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_96 : ∀ i : Fin 32, refOK localPhase12 refs12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_128 : ∀ i : Fin 32, refOK localPhase12 refs12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_160 : ∀ i : Fin 32, refOK localPhase12 refs12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_192 : ∀ i : Fin 32, refOK localPhase12 refs12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_224 : ∀ i : Fin 32, refOK localPhase12 refs12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_256 : ∀ i : Fin 32, refOK localPhase12 refs12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_288 : ∀ i : Fin 32, refOK localPhase12 refs12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_320 : ∀ i : Fin 32, refOK localPhase12 refs12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_352 : ∀ i : Fin 32, refOK localPhase12 refs12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_384 : ∀ i : Fin 32, refOK localPhase12 refs12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_416 : ∀ i : Fin 32, refOK localPhase12 refs12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_448 : ∀ i : Fin 32, refOK localPhase12 refs12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_480 : ∀ i : Fin 32, refOK localPhase12 refs12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_512 : ∀ i : Fin 32, refOK localPhase12 refs12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_544 : ∀ i : Fin 32, refOK localPhase12 refs12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_576 : ∀ i : Fin 32, refOK localPhase12 refs12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_608 : ∀ i : Fin 32, refOK localPhase12 refs12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_640 : ∀ i : Fin 32, refOK localPhase12 refs12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_672 : ∀ i : Fin 32, refOK localPhase12 refs12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_704 : ∀ i : Fin 32, refOK localPhase12 refs12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_736 : ∀ i : Fin 32, refOK localPhase12 refs12 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked12 (i : ℕ) (hi : i < 768) : refOK localPhase12 refs12 i := by
  by_cases h0 : i < 32
  · have hh := refChecked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked12_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 6 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨192,32,84,6⟩
def refs13 : Array ℕ := #[0xaae0aad0aac0aab0aab02e602e60a2f0a2f041204110410040f040e040d0557,0xa380a380a370a370ab50ab40ab30ab20ab10ab00a350a340a330a320a310aaf,0xabb0aba09be09be0a3d0a3c0a3c0a3b0a3b0ab90ab80ab70ab70ab60a3a0a39,0xa3f0a3f0a3f0abc0abc0abc09c009c009c009c00a3e0a3e0a3e0a3e0a3e0abb,0xa410a400a400a400abf0abf0abe0abe0abd0abd09c109c10a3f0a3f0a3f0a3f,0x9c70a450a450a440a440a430a420ac30ac30ac20ac10ac10ac009c40a410a41,0x9ca09ca09c909c90a4a0a490a480a470a460a460ac60ac60ac50ac50ac409c7,0x3c00504050505050506050605070a4d0a4c0a4b0a4b0acb0aca0ac90ac80ac7,0xacc0acc09cf09ce09ce02970297029602960295029402940293029303c003c0,0x9d509d509d409d309d209d20a510a500a4f0a4f0a4e0a4e0acf0acf0ace0acd,0x9d709d609d609d60a550a550a540a530a520a520ad40ad30ad30ad20ad10ad0,0xa570a570a570a570a560a560a560ad70ad70ad60ad5095109500950095009d7,0x87208cc08cc08cc08cc08cc09530953095309530953095309d809d809d809d8,0x9db09da09da09d909d909d90a5a0a590a590a580a580a580ad80ad80ad80ad8,0x789078908cf08cf08ce08ce08cd08cd09570957095609560955095409dc09dc,0xe700e600e400e4060c060c0a5c060b0a5b0ade0add0adc0adb0ada0ad9078a,0xf5087408d000f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e7,0x6f506f506f406f406f306f206f106f106f006ef06ee06ee078e078e00f7078d,0x4e104e104e004e006f906f906f906f806f806f806f706f706f706f606f606f5,0x3a203a103a103a103a003a003a0039f039f039f04e304e304e304e204e204e1,0x27302720271027102710270026f026e026e026d026d026d03a303a303a303a2,0xd300d100d100d000d000d000ce00ce00ce00cd00cd00cd00cc00cb00cb0273,0x9de09de09dd09dd0a5f0a5f0a5e0a5e0a5d0a5d0ae10ae10ae00ae00adf00d3,0x4e406ed081e06ec081d081d08d1095b095b095a09590958095809e009df09df,0xaa00aa00a90267026602640264026202620ae20260025f025e025d04e404e4,0xae50ae40ae308d408d308d209610960095f095e095d095c09e200ad09e100ab,0x962096203ad03ad09e409e409e30a630a630a620a610a610a600ae70ae60ae5,0x9630963096309630963096309630963096309630ae80ae80ae808d804ec0962,0x9e50a660a650a650a640a640aea0aea0ae90ae90ae90ae90963096309630963,0x9e90a6a0a6a0a690a690a680a670a670a670aed0aed0aec0aeb09e609e609e5,0x9ee09ee0a700a6f0a6e0a6d0a6c0a6b0af30af20af10af00aef0aee09ea09e9,0x49906bd06be06be0a740a740a730a720a710af70af70af60af60af50af409ef,0xaf80af8022e022d036903680368036703670495049604960497049704980499,0xa790a790afd0afd0afc0afc0afb0afa0a780a780a770a770a760a750af90af9,0xa7f0a7f0a7f0a7e0a7d0a7c0a7c0b010b010b000aff0afe09f60a7b0a7b0a7a,0xb070b070b070b0609fe09fe09fe0a810a810a800b050b050b040b040b030b02,0xa010a830a830a830a830a830b080b080b080a000a000a000a820a820a820b07,0xb0e0b0d0b0c0a870a860a860a850a840a840b0b0b0a0b0a0b090b090b090a01,0xa8f0a8e0b160b150b140b130b120b110a8c0a8b0a8a0a890a880b100b0f0b0e,0x4490672059a0671059908a00a94089f0b1b089e0b1a0b190b180b170a910a90,0x1e701e701e601e501e501e301e30b1c0b1c044f044e044d044c044c044a0449,0xb220b220b210b210b200a990a980a970a960a960b1f0b1f0b1e0b1e000f0b1d,0x99f099f099f099f0a1e0a1d0a1d0a1c0a1c0a1c0a9b0a9b0a9b0a9a0a9a0b22,0x57905780578057705770577073b073b073b09140913091309120912091209a0,0xb260b250b250b240b240a9c043004300430042f042f0b230b230b2305790579,0xaa20aa10aa10b280b280b280b270b270b270aa00a9f0a9f0a9e0a9d0a9d0a9d,0xb2e0b2e0b2d0b2d0b2c0b2c0aa50aa40aa30aa30b2b0b2b0b2a0b2a0b290b29,0x557055705550555055305530b310b300b300b2f0b2f0aaa0aa90aa80aa70aa7]
def localHeights13 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs13 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_0 : ∀ i : Fin 32, refOK localPhase13 refs13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_32 : ∀ i : Fin 32, refOK localPhase13 refs13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_64 : ∀ i : Fin 32, refOK localPhase13 refs13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_96 : ∀ i : Fin 32, refOK localPhase13 refs13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_128 : ∀ i : Fin 32, refOK localPhase13 refs13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_160 : ∀ i : Fin 32, refOK localPhase13 refs13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_192 : ∀ i : Fin 32, refOK localPhase13 refs13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_224 : ∀ i : Fin 32, refOK localPhase13 refs13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_256 : ∀ i : Fin 32, refOK localPhase13 refs13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_288 : ∀ i : Fin 32, refOK localPhase13 refs13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_320 : ∀ i : Fin 32, refOK localPhase13 refs13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_352 : ∀ i : Fin 32, refOK localPhase13 refs13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_384 : ∀ i : Fin 32, refOK localPhase13 refs13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_416 : ∀ i : Fin 32, refOK localPhase13 refs13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_448 : ∀ i : Fin 32, refOK localPhase13 refs13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_480 : ∀ i : Fin 32, refOK localPhase13 refs13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_512 : ∀ i : Fin 32, refOK localPhase13 refs13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_544 : ∀ i : Fin 32, refOK localPhase13 refs13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_576 : ∀ i : Fin 32, refOK localPhase13 refs13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_608 : ∀ i : Fin 32, refOK localPhase13 refs13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_640 : ∀ i : Fin 32, refOK localPhase13 refs13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_672 : ∀ i : Fin 32, refOK localPhase13 refs13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_704 : ∀ i : Fin 32, refOK localPhase13 refs13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_736 : ∀ i : Fin 32, refOK localPhase13 refs13 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked13 (i : ℕ) (hi : i < 768) : refOK localPhase13 refs13 i := by
  by_cases h0 : i < 32
  · have hh := refChecked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked13_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 6 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨224,32,60,6⟩
def refs14 : Array ℕ := #[0x8a408a308a2055f055f055e055e055d055d072d072c072b072a083a07540753,0x75f075e0b3208ab08aa08a908a80688075c075c075a075a0758075808a608a6,0x8b008b00765076507640763076308af08ae08ae08ad08ad08ac07610760075f,0x69b069b069b069b07670767069a069a069a069a0766076607660766076608b0,0x6a0085908590858085808580b330b330b3308b4069c069c069c069b069b069b,0xb370b36085f085e085e085d085c085b085b0b350b350b350b340b34085a085a,0xb3d0b3d0b3c0b3b0b3a07fd0864086408630862086108600b390b390b380b38,0x77707a207a307a307a407a4070406b806b805bb05bb07750775086608650772,0x86708670b400b3f0b3f0b3e0b3e050806c106c006bf06bf0778077807770777,0x86b086b086a0b440b430b430b420b420b410808080708070869086908680868,0x8700870086f086f0b470b470b470b460b460b450810080f080f086e086d086c,0x6da06da06da06da078507850785078406d906d9081608160816081508150871,0xb490b480b4808190819081908180818081808170817081708170817081706da,0x6df06de081c06dd06dd081b0788078807880873087308730872087208720b49,0x789078908cf08cf08ce08ce08cd08cd06e406e406e306e306e106e106e006df,0x4e406ed081e06ec081d06eb06ea06e906e806e706e606e5078c078b078a078a,0x87408740b4a00f200f200f000f004d504d504e604d304d204d104e5060d04e4,0x824082408230823082208220821082108200820081f081f08750875078d078d,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0x607060706060606060506040603060306020602060106010600060005ff05ff,0x4e406ed081e06ec081d06eb08d100e1060b00df00df060a060a060900db0608,0x3a7039803a603a503a404d804d704d604d504e604d304d204d104e5060d04e4,0x78f08d608d508d408d308d202760275027403ac03ab03aa03a9039b03a80399,0x4e904e90115011504e804e804e706fb06fb06fa07930793079207910790078f,0x4ea04ea04ea04ea04ea04ea04ea04ea04ea04ea08d7028002800281028104e9,0x7960b4b0b4b0b4b08da08da060f060f060f04eb04eb04eb04eb04eb04ea04ea,0x8de0b4e0b4d0b4c0617061706160616082b082a087708770876087608760796,0x3c70b520b5108e10b500621082c082c087a087a08790879087808780b4f0b4f,0x77707770778077806bf06bf07020701070103c207a1087d087d087c087b087b,0x87e087e0b550b540b540b53049d06c106c106c006bf06bf0778077807770777,0x8830883088208820b590b590b580b570b56082f082e082e088108810880087f,0x83508880888070c088708870b5c0b5b0b5b0b5b0b5a0b5a0833088608850884,0x712071207120712052b052b052b0711071107110b5f0b5f0b5f0b5e0b5e0b5d,0x88b088a088a0b610b610b610b600b6008380838088908890889088908890712,0x8f707b907b807b707b607b608f608f508f508f408f308f307b507b5088b088b,0x7c00901090008ff08fe08fd08fc07bd07bc07bb07ba08fb08fa08f908f808f7,0x7ca07c907c807c707c609070906090509040903090207c507c407c307c207c1,0xb630b6309080b620b620451088c067a067a0679067806770756075507540753,0xb6708410892089108900890088f088f0b660b660b650b650b64088d07cb07cb,0x89508950b6c0b6c0b6b0b6b0b6b0b6a089408940893089308930b690b690b68,0x57c057b057b073d073d073d073c073c073c07da0b6e0b6e0b6d089608960895,0x4370664066406640663066306620662066206610661084708470847057c057c,0x89701c101c101c001c001c0030e030e030d030c030c030c030b030a030a030a,0xb720850089d089d089c089c089b089b0b710b710b700b700b6f089908980897,0x75308a1092609950925099409240923089f07e4089e092109210b740b730b73]
def localHeights14 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs14 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_0 : ∀ i : Fin 32, refOK localPhase14 refs14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_32 : ∀ i : Fin 32, refOK localPhase14 refs14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_64 : ∀ i : Fin 32, refOK localPhase14 refs14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_96 : ∀ i : Fin 32, refOK localPhase14 refs14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_128 : ∀ i : Fin 32, refOK localPhase14 refs14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_160 : ∀ i : Fin 32, refOK localPhase14 refs14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_192 : ∀ i : Fin 32, refOK localPhase14 refs14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_224 : ∀ i : Fin 32, refOK localPhase14 refs14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_256 : ∀ i : Fin 32, refOK localPhase14 refs14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_288 : ∀ i : Fin 32, refOK localPhase14 refs14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_320 : ∀ i : Fin 32, refOK localPhase14 refs14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_352 : ∀ i : Fin 32, refOK localPhase14 refs14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_384 : ∀ i : Fin 32, refOK localPhase14 refs14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_416 : ∀ i : Fin 32, refOK localPhase14 refs14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_448 : ∀ i : Fin 32, refOK localPhase14 refs14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_480 : ∀ i : Fin 32, refOK localPhase14 refs14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_512 : ∀ i : Fin 32, refOK localPhase14 refs14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_544 : ∀ i : Fin 32, refOK localPhase14 refs14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_576 : ∀ i : Fin 32, refOK localPhase14 refs14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_608 : ∀ i : Fin 32, refOK localPhase14 refs14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_640 : ∀ i : Fin 32, refOK localPhase14 refs14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_672 : ∀ i : Fin 32, refOK localPhase14 refs14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_704 : ∀ i : Fin 32, refOK localPhase14 refs14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_736 : ∀ i : Fin 32, refOK localPhase14 refs14 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked14 (i : ℕ) (hi : i < 768) : refOK localPhase14 refs14 i := by
  by_cases h0 : i < 32
  · have hh := refChecked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked14_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 6 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

def localPhase15 : Phase := ⟨224,32,66,6⟩
def refs15 : Array ℕ := #[0x8a408a308a2092709270416041604140414072d072c072b072a083a072907ca,0x930092f0b7508ab08aa08a908a808a8092c092c092a092a0928075808a608a6,0x8b008b008b008b0093509340934093308ae08ae08ad08ad08ac093209310930,0x69b069b069b069b0767076707670767076707670936093607660766076608b0,0x8b60b770b770b76085808580b330b330b3308b408b408b408b408b308b308b3,0xb370b360b7d0b7c0b7c0b7b0b7a0b79085b0b350b350b350b340b340b780b78,0xb3d0b3d0b3c0b3b0b3a0b3a0b810b810b800b7f0b7e08600b390b390b380b38,0x77707a207a307a307a407a40704094709470803080309440944086608650772,0x86708670b400b3f0b3f0b3e0b3e050805080628062706270502050207770777,0x86b086b086a0b440b430b430b420b420b410b850b840b840b830b830b820868,0x8700870086f086f0b470b470b470b460b460b450b8a0b890b890b880b870b86,0x6da06da06da06da0785078507850784078407840b8c0b8c0b8c0b8b08150871,0xb490b480b480b480b480b480b8d0b8d0b8d08170817081708170817081706da,0x6df06de081c06dd06dd081b0788078807880873087308730872087208720b49,0x789078908cf08cf08ce08ce08cd08cd09570957095609560954095406e006df,0x4e406ed081e06ec081d06eb06ea06e906e806e706e606e5078c078b078a078a,0x87408740b4a00f200f200f000f000ee00ee0b8e00ec00eb00ea04e5060d04e4,0x824082408230823082208220821082108200820081f081f08750875078d078d,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0x607060706060606060506040603060306020602060106010600060005ff05ff,0x4e406ed081e06ec081d06eb08d1095b06e9095909590b8f0b8f060900db0608,0x3a7039803a603a503a404d804d704d604d504e604d304d204d104e5060d04e4,0x78f08d608d508d408d308d209610960095f095e095d095c03a9039b03a80399,0x96204e90115011504e804e804e706fb06fb06fa07930793079207910790078f,0x4ea04ea04ea04ea04ea04ea04ea04ea04ea04ea08d708d708d704ec04ec0962,0x7960b4b0b4b0b4b08da08da0b900b900b9009640964096404eb04eb04ea04ea,0x8de0b4e0b4d0b4c0b940b940b930b930b920b91087708770876087608760796,0x3c70b520b5108e10b500b500b970b970b960b960b950879087808780b4f0b4f,0x77707770778077806bf06bf097209710971082d096f0b98087d087c087b087b,0x87e087e0b550b540b540b53049d049c049c049b049a049a06be077807770777,0xb9d0b9d088208820b590b590b580b570b560b9c0b9b0b9b0b9a0b9a0b99087f,0xb5d0ba30ba308ec0ba20ba20b5c0b5b0b5b0b5b0b5a0b5a0ba10ba00b9f0b9e,0x71207120712071207b307b307b308f108f108f10b5f0b5f0b5f0b5e0b5e0b5d,0xba60ba5088a0b610b610b610b600b600b600b600ba40ba40ba40ba408890712,0x8f709870986098509840984098308f508f508f408f308f3098209820ba60ba6,0x98e0901090008ff08fe08fd08fc098d098c098b098a0989098808f908f808f7,0x75308a10926099509250994090609050904090309020993099209910990098f,0xba80ba803220b620b6204510ba7045004500998099709960756075507540753,0xb670b680bac0bab0baa0baa0ba9088f0b660b660b650b650b640b6409990999,0xbb00bb00baf0b6c0b6b0b6b0b6b0b6a0b6a0b6a0bae0bae0bae0bad0b690b68,0x57c057b057b073d073d073d073c073c073c07da0b6e0b6e0b6d0b6d0b6d0bb0,0x4370436043604360435043504340662066206610661084708470847057c057c,0xbb20bb10bb101c001c001c001bf01bf01be01bd01bd01bd030b030a030a030a,0xb720b720bb60bb60bb50bb50bb4089b0b710b710b700b700b6f0b6f0bb30bb2,0x7ca07c907c807c709250994092409230a1409ae0a1209ac09ac0bb70b730b73]
def localHeights15 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs15 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_0 : ∀ i : Fin 32, refOK localPhase15 refs15 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_32 : ∀ i : Fin 32, refOK localPhase15 refs15 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_64 : ∀ i : Fin 32, refOK localPhase15 refs15 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_96 : ∀ i : Fin 32, refOK localPhase15 refs15 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_128 : ∀ i : Fin 32, refOK localPhase15 refs15 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_160 : ∀ i : Fin 32, refOK localPhase15 refs15 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_192 : ∀ i : Fin 32, refOK localPhase15 refs15 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_224 : ∀ i : Fin 32, refOK localPhase15 refs15 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_256 : ∀ i : Fin 32, refOK localPhase15 refs15 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_288 : ∀ i : Fin 32, refOK localPhase15 refs15 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_320 : ∀ i : Fin 32, refOK localPhase15 refs15 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_352 : ∀ i : Fin 32, refOK localPhase15 refs15 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_384 : ∀ i : Fin 32, refOK localPhase15 refs15 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_416 : ∀ i : Fin 32, refOK localPhase15 refs15 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_448 : ∀ i : Fin 32, refOK localPhase15 refs15 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_480 : ∀ i : Fin 32, refOK localPhase15 refs15 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_512 : ∀ i : Fin 32, refOK localPhase15 refs15 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_544 : ∀ i : Fin 32, refOK localPhase15 refs15 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_576 : ∀ i : Fin 32, refOK localPhase15 refs15 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_608 : ∀ i : Fin 32, refOK localPhase15 refs15 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_640 : ∀ i : Fin 32, refOK localPhase15 refs15 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_672 : ∀ i : Fin 32, refOK localPhase15 refs15 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_704 : ∀ i : Fin 32, refOK localPhase15 refs15 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_736 : ∀ i : Fin 32, refOK localPhase15 refs15 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked15 (i : ℕ) (hi : i < 768) : refOK localPhase15 refs15 i := by
  by_cases h0 : i < 32
  · have hh := refChecked15_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked15_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked15_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked15_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked15_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked15_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked15_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked15_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked15_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked15_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked15_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked15_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked15_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked15_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked15_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked15_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked15_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked15_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked15_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked15_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked15_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked15_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked15_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked15_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked15 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 i := by
  have ok := refChecked15 i hi
  have eq : localGrid.bin 6 1 localPhase15 i = packedBin (refAt refs15 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights15
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass15 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights15 i).1+(localHeights15 i).2) := by decide +kernel

def localPhase16 : Phase := ⟨224,32,72,6⟩
def refs16 : Array ℕ := #[0x9b109b009af092709270416041604140414055c055b055a05590646055807ca,0x930092f0b75092e09b909b809b709b709b5092c092a092a0928092809b309b3,0x9be09be08b008b0093509340934093309bd09bd09bc09bc09bb09ba09310930,0x8b308b308b308b30937093707670767076707670936093609360936093609be,0x8b60b770b770b760b760b760bb80bb80bb809c208b408b408b408b308b308b3,0xbbb0b360b7d0b7c0b7c0b7b0b7a0b790b790bba0bba0bba0bb90bb90b780b78,0xbc00bc00bbf0b3b0b3a0b3a0b810b810b800b7f0b7e0bbe0bbd0bbd0bbc0bbc,0x50305040505050507a407a407040947094708030803094409440bc20bc109cc,0xbc50bc50bc40bc30bc30b3e0b3e050805080628062706270502050205030503,0xbc90bc90bc80bc70bc60bc60b420b420b410b850b840b840b830b830b820b82,0xbcb0bcb0bca0bca0b470b470b470b460b460b450b8a0b890b890b880b870b86,0x6da06da06da06da0785078507850784078407840b8c0b8c0b8c0b8b0b8b0bcc,0xb490b480b480b480b480b480b8d0b8d0b8d0bcd0bcd0bcd0bcd0bcd0bcd06da,0x9db09da0bce09d906dd081b0788078807880873087308730872087208720b49,0x789078908cf08cf08ce08ce08cd08cd09570957095609560954095409dc09db,0xe700e600e506ec081d06eb06ea06e906e806e706e606e5078c078b078a078a,0x87408740b4a00f200f200f000f000ee00ee0b8e00ec00eb00ea00e900e800e7,0x824082408230823082208220821082108200820081f081f08750875078d078d,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0xbd00bd00bcf0606060506040603060306020602060106010600060005ff05ff,0x4e406ed081e06ec081d06eb08d1095b06e9095909590b8f0b8f0bd209df0bd1,0xbd300aa03a603a503a404d804d704d604d504e604d304d204d104e5060d04e4,0x78f08d608d508d408d308d209610960095f095e095d095c09e200ad09e100ab,0x962096203ad03ad09e409e409e306fb06fb06fa07930793079207910790078f,0x963096304ea04ea04ea04ea04ea04ea04ea04ea08d708d708d704ec04ec0962,0x7960b4b0b4b0b4b08da08da0b900b900b900964096409640964096409630963,0x9ea0b4e0b4d0b4c0b940b940b930b930b920b910bd50bd50bd40bd40bd409e7,0x62d0bd80b5108e10b500b500b970b970b960b960b950b950bd70bd70bd60bd6,0x6bd06bd06be077806bf06bf097209710971082d096f0b980b980bda0bd90bd9,0xbdd0bdd0bdc0bdb0bdb0b53049d049c049c049b049a049a06be06be06bd06bd,0xb9d0b9d0be20be20be10be10be00bdf0b560b9c0b9b0b9b0b9a0b9a0b990bde,0xb5d0ba30ba308ec0ba20ba20be50be40be40be40be30be30ba10ba00b9f0b9e,0x8f208f208f208f207b307b307b308f108f108f10be80be80be80be70be70be6,0xba60ba50ba50bea0bea0bea0be90be90b600b600ba40ba40ba40ba40ba408f2,0xa070a060a0509850984098409830a040a040a030a020a020a0109820ba60ba6,0x98e0a0f0a0e0a0d0a0c0a0b0a0a098d098c098b098a098909880a090a080a07,0x673085709260995092509940a150a140a130a120a110a10099209910990098f,0xba80ba8032203200320031f031e031d031d0998099709960676067506740673,0xbf10bf00bef0bee0baa0baa0ba90ba90bed0bed0bec0bec0beb0b6409990999,0xbb00bb00baf0baf0bf30bf30bf30bf20bf20b6a0bae0bae0bae0bad0bad0bf0,0x57c057b057b073d073d073d073c073c073c07da0b6e0b6e0b6d0b6d0b6d0bb0,0x3080307043604360435043504340434043404330433066006600847057c057c,0xbb20bb10bb10bf70bf70bf70bf60bf60bf501bd01bd01bd0bf4030903090309,0xbfc0bfc0bfb0bfb0bb50bb50bb40bb40bfa0bfa0bf90bf90bf80b6f0bb30bb2,0x7ca07c907c807c707c609070a2e0a2d09050a2c0a1209ac09ac0bb70bfd0bfd]
def localHeights16 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs16 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_0 : ∀ i : Fin 32, refOK localPhase16 refs16 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_32 : ∀ i : Fin 32, refOK localPhase16 refs16 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_64 : ∀ i : Fin 32, refOK localPhase16 refs16 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_96 : ∀ i : Fin 32, refOK localPhase16 refs16 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_128 : ∀ i : Fin 32, refOK localPhase16 refs16 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_160 : ∀ i : Fin 32, refOK localPhase16 refs16 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_192 : ∀ i : Fin 32, refOK localPhase16 refs16 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_224 : ∀ i : Fin 32, refOK localPhase16 refs16 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_256 : ∀ i : Fin 32, refOK localPhase16 refs16 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_288 : ∀ i : Fin 32, refOK localPhase16 refs16 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_320 : ∀ i : Fin 32, refOK localPhase16 refs16 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_352 : ∀ i : Fin 32, refOK localPhase16 refs16 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_384 : ∀ i : Fin 32, refOK localPhase16 refs16 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_416 : ∀ i : Fin 32, refOK localPhase16 refs16 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_448 : ∀ i : Fin 32, refOK localPhase16 refs16 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_480 : ∀ i : Fin 32, refOK localPhase16 refs16 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_512 : ∀ i : Fin 32, refOK localPhase16 refs16 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_544 : ∀ i : Fin 32, refOK localPhase16 refs16 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_576 : ∀ i : Fin 32, refOK localPhase16 refs16 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_608 : ∀ i : Fin 32, refOK localPhase16 refs16 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_640 : ∀ i : Fin 32, refOK localPhase16 refs16 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_672 : ∀ i : Fin 32, refOK localPhase16 refs16 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_704 : ∀ i : Fin 32, refOK localPhase16 refs16 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_736 : ∀ i : Fin 32, refOK localPhase16 refs16 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked16 (i : ℕ) (hi : i < 768) : refOK localPhase16 refs16 i := by
  by_cases h0 : i < 32
  · have hh := refChecked16_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked16_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked16_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked16_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked16_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked16_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked16_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked16_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked16_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked16_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked16_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked16_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked16_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked16_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked16_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked16_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked16_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked16_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked16_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked16_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked16_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked16_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked16_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked16_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked16 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 i := by
  have ok := refChecked16 i hi
  have eq : localGrid.bin 6 1 localPhase16 i = packedBin (refAt refs16 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights16
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass16 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights16 i).1+(localHeights16 i).2) := by decide +kernel

def localPhase17 : Phase := ⟨224,32,78,6⟩
def refs17 : Array ℕ := #[0x9b109b009af0a300a3002e602e60a2f0a2f055c055b055a0559064605580557,0xa390a380bfe0a3709b909b809b709b709b509b50a350a350a330a330a3109b3,0x9be09be09be09be0a3d0a3c0a3c0a3b09bd09bd09bc09bc09bb09ba0a3a0a39,0x8b308b308b308b30937093709370937093709370a3e0a3e09360936093609be,0x9c40c000c000bff0b760b760bb80bb80bb809c209c209c209c209c109c109c1,0xbbb0c060c050c040c040c030c020b790b790bba0bba0bba0bb90bb90c010c01,0xbc00bc00bbf0c0a0c090c090c080c080c070b7f0b7e0bbe0bbd0bbd0bbc0bbc,0x5030504050505050506050605070a4d0a4d0b3e0803094409440bc20bc109cc,0xbc50bc50bc40bc30bc30c0b0c0b029602960295029406270502050205030503,0xbc90bc90bc80bc70bc60bc60c0f0c0f0c0e0c0d0c0c0c0c0b830b830b820b82,0xbcb0bcb0bca0bca0c120c120c120c110c110c100b8a0b890b890b880b870b86,0x95309530953095309d8078507850784078407840b8c0b8c0b8c0b8b0b8b0bcc,0xb490b480b480b480b480b480b8d0b8d0b8d0bcd0bcd0bcd0bcd0bcd0bcd0953,0x9db09da0bce09d909d90c140a590a590a590c13087308730872087208720b49,0x789078908cf08cf08ce08ce08cd08cd09570957095609560954095409dc09db,0xe700e600e500e400e3060c0a5c060b0a5b06e706e606e5078c078b078a078a,0x87408740b4a00f200f200f000f000ee00ee0b8e00ec00eb00ea00e900e800e7,0x824082408230823082208220821082108200820081f081f08750875078d078d,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0xbd00bd00bcf0bcf0c180c170c160c160c150602060106010600060005ff05ff,0x4e406ed081e06ec081d06eb08d1095b06e9095909590b8f0b8f0bd209df0bd1,0xbd300aa0c190267026602650264026304d504e604d304d204d104e5060d04e4,0x78f08d608d508d408d308d209610960095f095e095d095c09e200ad09e100ab,0x962096203ad03ad09e409e409e30a630a630a620a610a610a6007910790078f,0x963096309630963096309630963096304ea04ea08d708d708d704ec04ec0962,0x9e70c1a0c1a0c1a0a660a660b900b900b900964096409640964096409630963,0x9ea0c1f0c1e0c1d0c1c0c1c0c1b0b930b920b910bd50bd50bd40bd40bd409e7,0x62d0bd80c220a700c210c210c200c200b960b960b950b950bd70bd70bd60bd6,0x6bd06bd06be06be049a049a0a730a720a72082d096f0b980b980bda0bd90bd9,0xbdd0bdd0bdc0bdb0bdb0c2303680367036703660365049a06be06be06bd06bd,0xc280c280be20be20be10be10be00bdf0c270c260c250c250c240c240b990bde,0xbe60c2e0c2e09fa0c2d0c2d0be50be40be40be40be30be30c2c0c2b0c2a0c29,0x8f208f208f208f209800980098009ff09ff09ff0be80be80be80be70be70be6,0xc310c300c300bea0bea0bea0be90be90be90be90c2f0c2f0c2f0c2f0ba408f2,0xa070a060a050a870a860a860a850a840a840a030a020a020a010a010c310c31,0xa8f0a8e0a0e0a0d0a0c0a0b0a0a0a8d0a8c0a8b0a8a0a890a880a090a080a07,0x673085707520856075108a00a94089f0a130a120a110a100a930a920a910a90,0xc320c3201e603200320031f031e031d031d044f044e044d044c044b044a0673,0xbf10bf00bef0bee0c350c350c340c340c330c330bec0bec0beb0beb0a950a95,0xbb00bb00baf0baf0bf30bf30bf30bf20bf20bf20c370c370c370c360c360bf0,0x65f065e065e073d073d073d073c073c073c07da0b6e0b6e0b6d0b6d0b6d0bb0,0x3080307030703070306030603050305043404330433066006600660065f065f,0xc390c380c380bf70bf70bf70bf60bf60bf501bc01bc01bc01bb01ba01ba0309,0xbfc0bfc0bfb0bfb0c3d0c3d0c3c0c3c0c3b0c3b0bf90bf90bf80bf80c3a0c39,0x557055605550554055309070a2e0a2d09050a2c09030aa90aa90c3f0c3e0c3e]
def localHeights17 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs17 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_0 : ∀ i : Fin 32, refOK localPhase17 refs17 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_32 : ∀ i : Fin 32, refOK localPhase17 refs17 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_64 : ∀ i : Fin 32, refOK localPhase17 refs17 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_96 : ∀ i : Fin 32, refOK localPhase17 refs17 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_128 : ∀ i : Fin 32, refOK localPhase17 refs17 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_160 : ∀ i : Fin 32, refOK localPhase17 refs17 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_192 : ∀ i : Fin 32, refOK localPhase17 refs17 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_224 : ∀ i : Fin 32, refOK localPhase17 refs17 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_256 : ∀ i : Fin 32, refOK localPhase17 refs17 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_288 : ∀ i : Fin 32, refOK localPhase17 refs17 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_320 : ∀ i : Fin 32, refOK localPhase17 refs17 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_352 : ∀ i : Fin 32, refOK localPhase17 refs17 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_384 : ∀ i : Fin 32, refOK localPhase17 refs17 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_416 : ∀ i : Fin 32, refOK localPhase17 refs17 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_448 : ∀ i : Fin 32, refOK localPhase17 refs17 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_480 : ∀ i : Fin 32, refOK localPhase17 refs17 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_512 : ∀ i : Fin 32, refOK localPhase17 refs17 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_544 : ∀ i : Fin 32, refOK localPhase17 refs17 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_576 : ∀ i : Fin 32, refOK localPhase17 refs17 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_608 : ∀ i : Fin 32, refOK localPhase17 refs17 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_640 : ∀ i : Fin 32, refOK localPhase17 refs17 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_672 : ∀ i : Fin 32, refOK localPhase17 refs17 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_704 : ∀ i : Fin 32, refOK localPhase17 refs17 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_736 : ∀ i : Fin 32, refOK localPhase17 refs17 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked17 (i : ℕ) (hi : i < 768) : refOK localPhase17 refs17 i := by
  by_cases h0 : i < 32
  · have hh := refChecked17_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked17_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked17_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked17_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked17_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked17_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked17_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked17_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked17_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked17_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked17_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked17_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked17_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked17_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked17_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked17_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked17_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked17_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked17_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked17_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked17_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked17_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked17_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked17_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked17 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 i := by
  have ok := refChecked17 i hi
  have eq : localGrid.bin 6 1 localPhase17 i = packedBin (refAt refs17 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights17
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass17 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights17 i).1+(localHeights17 i).2) := by decide +kernel

def localPhase18 : Phase := ⟨224,32,84,6⟩
def refs18 : Array ℕ := #[0xaae0aad0aac0aab0aab02e602e60a2f0a2f041204110410040f040e040d0557,0xa390a380bfe0a370ab50ab40ab30ab30ab10ab10a350a350a330a330a310a31,0xaba0aba09be09be0a3d0a3c0a3c0a3b0ab90ab90ab80ab80ab70ab60a3a0a39,0x9c109c109c109c10a3f0a3f09370937093709370a3e0a3e0a3e0a3e0a3e0aba,0x9c40c000c000bff0bff0bff0c400c400c400abe09c209c209c209c109c109c1,0xbbb0c060c050c040c040c030c020c430c430c420c420c420c410bb90c010c01,0xbc00bc00bbf0c0a0c090c090c080c080c070c480c470c460c450c450c440bbc,0x3c00504050505050506050605070a4d0a4d0b3e0b3e0acb0acb0c4a0c490ac8,0xc4b0c4b0bc40bc30bc30c0b0c0b029602960295029402940293029303c003c0,0xbc90bc90bc80bc70bc60bc60c0f0c0f0c0e0c0d0c0c0c0c0c4d0c4d0c4c0c4c,0xbcb0bcb0bca0bca0c120c120c120c110c110c100c520c510c510c500c4f0c4e,0x95309530953095309d809d809d80a570a570a570c530b8c0b8c0b8b0b8b0bcc,0xb490b480b480b480b480b480b8d0b8d0b8d0bcd0bcd0bcd0bcd0bcd0bcd0953,0x9db09da0bce09d909d90c140a590a590a590c130c130c130c550c550c550c54,0x789078908cf08cf08ce08ce08cd08cd09570957095609560954095409dc09db,0xe700e600e500e400e3060c0a5c060b0a5b0ade0add0adc0adb0ada0ad9078a,0x87408740b4a00f200f200f000f000ee00ee0b8e00ec00eb00ea00e900e800e7,0x824082408230823082208220821082108200820081f081f08750875078d078d,0x5ee05ee05ee05ee082908280828082708270827082608260826082508250824,0x26e026d026d026d03a303a303a303a203a203a205f105f105f105f005f005ef,0x5f805f705f605f605f605f505f405f305f305f305f205f205f2026f026f026e,0x5ff05fe05fe05fd05fd05fd05fc05fb05fb05fa05fa05fa05f905f905f905f8,0xbd00bd00bcf0bcf0c180c170c160c160c150c150c580c580c570c570c5605ff,0x4e406ed081e06ec081d06eb08d1095b06e9095909590b8f0b8f0bd209df0bd1,0xbd300aa0c190267026602650264026302620ae20260025f025e025d060d04e4,0xae50ae40ae308d408d308d209610960095f095e095d095c09e200ad09e100ab,0x962096203ad03ad09e409e409e30a630a630a620a610a610a600ae70ae60ae5,0x9630963096309630963096309630963096309630ae80ae80ae808d804ec0962,0x9e70c1a0c1a0c1a0a660a660c590c590c590aea0aea0aea0964096409630963,0x9ea0c1f0c1e0c1d0c1c0c1c0c1b0c1b0c5d0c5c0c5b0c5b0c5a0bd40bd409e7,0x62d0bd80c220a700c210c210c200c200c600c600c5f0c5f0c5e0c5e0bd60bd6,0x49906bd06be06be049a049a0a730a720a720b530af70c630c630c620c610bd9,0xc660c660c650c640bdb0c230368036703670366036503650364036404990499,0xc280c280c6c0c6c0c6b0c6b0c6a0c690c270c260c250c250c240c240c680c67,0xbe60c2e0c2e09fa0c2d0c2d0c6f0c6e0c6e0c6e0c6d0c6d0c2c0c2b0c2a0c29,0xa000a000a000a0009800980098009ff09ff09ff0c720c720c720c710c710c70,0xc310c300c300c740c740c740c730c730c730be90c2f0c2f0c2f0c2f0c2f0a00,0xb0e0b0d0b0c0a870a860a860a850a840a840b0b0b0a0b0a0b090b090c750c31,0xa8f0a8e0b160b150b140b130b120b110a8c0a8b0a8a0a890a880b100b0f0b0e,0x4490672059a0671059908a00a94089f0b1b089e0b1a0b190b180b170a910a90,0xc320c3201e601e401e401e30c760b1c0b1c044f044e044d044c044b044a0449,0xc7d0c7c0c7b0c7a0c790c350c340c340c330c330c780c780c770c770b1d0b1d,0xbb00bb00baf0baf0bf30bf30bf30bf20bf20bf20c370c370c370c360c360c7c,0x65f065e065e057a057a057a05790579057907da0b6e0b6e0b6d0b6d0b6d0bb0,0x1b901b801b801b801b7030603050305030504320432043104310431065f065f,0xc390c380c380c800c800c800c7f0c7f0c7e01bc01bc01bc01bb01ba01ba01ba,0xc870c870c860c860c850c850c3c0c3c0c3b0c3b0c840c840c830c830c820c81,0x557055605550554055307280b310b3007260b2f07240aa90aa90c3f0c3e0c3e]
def localHeights18 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs18 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_0 : ∀ i : Fin 32, refOK localPhase18 refs18 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_32 : ∀ i : Fin 32, refOK localPhase18 refs18 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_64 : ∀ i : Fin 32, refOK localPhase18 refs18 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_96 : ∀ i : Fin 32, refOK localPhase18 refs18 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_128 : ∀ i : Fin 32, refOK localPhase18 refs18 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_160 : ∀ i : Fin 32, refOK localPhase18 refs18 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_192 : ∀ i : Fin 32, refOK localPhase18 refs18 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_224 : ∀ i : Fin 32, refOK localPhase18 refs18 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_256 : ∀ i : Fin 32, refOK localPhase18 refs18 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_288 : ∀ i : Fin 32, refOK localPhase18 refs18 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_320 : ∀ i : Fin 32, refOK localPhase18 refs18 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_352 : ∀ i : Fin 32, refOK localPhase18 refs18 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_384 : ∀ i : Fin 32, refOK localPhase18 refs18 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_416 : ∀ i : Fin 32, refOK localPhase18 refs18 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_448 : ∀ i : Fin 32, refOK localPhase18 refs18 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_480 : ∀ i : Fin 32, refOK localPhase18 refs18 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_512 : ∀ i : Fin 32, refOK localPhase18 refs18 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_544 : ∀ i : Fin 32, refOK localPhase18 refs18 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_576 : ∀ i : Fin 32, refOK localPhase18 refs18 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_608 : ∀ i : Fin 32, refOK localPhase18 refs18 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_640 : ∀ i : Fin 32, refOK localPhase18 refs18 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_672 : ∀ i : Fin 32, refOK localPhase18 refs18 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_704 : ∀ i : Fin 32, refOK localPhase18 refs18 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_736 : ∀ i : Fin 32, refOK localPhase18 refs18 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked18 (i : ℕ) (hi : i < 768) : refOK localPhase18 refs18 i := by
  by_cases h0 : i < 32
  · have hh := refChecked18_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked18_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked18_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked18_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked18_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked18_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked18_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked18_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked18_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked18_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked18_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked18_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked18_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked18_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked18_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked18_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked18_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked18_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked18_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked18_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked18_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked18_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked18_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked18_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked18 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase18 localHeights18 i := by
  have ok := refChecked18 i hi
  have eq : localGrid.bin 6 1 localPhase18 i = packedBin (refAt refs18 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights18
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass18 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights18 i).1+(localHeights18 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((670/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c3]
  have hsmall : ((0/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> try exact norm_nonneg _
  by_cases hcut0 : γ ≤ ((60:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((48:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((24:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((12:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((12:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((12:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((36:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((36:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((36:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((224:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
              91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
              91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((54:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((54:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((54:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((54:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((54:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((54:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
            91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((224:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((72:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((66:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((66:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
            91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((66:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((78:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((84:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hL1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
              91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase13,localGrid] using And.intro hL1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
              91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((72:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((66:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((66:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((66:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
            91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((78:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
            91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((84:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
              91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
