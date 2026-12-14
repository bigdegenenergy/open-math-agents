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
  | 0 => #[0x3f0800,0x400800,0x90009400801,0x90009410801,0x10000f410802,0x10000f420902,0x160015420903,0x1c001a430904,0x22001f440905,0x270023450906,0x2d0027460907,0x32002b460908,0x32002b470908,0x380030470a09,0x380030480a09,0x3d0034480a0a,0x3d0034490a0a,0x420037490a0b,0x4200374a0a0b,0x47003a4a0a0c,0x47003a4b0a0c,0x4b003d4b0a0d,0x4b003d4c0a0d,0x50003f4c0a0e,0x50003f4d0a0e,0x5700444d0b0f,0x5b00474e0b10,0x5b00474f0b10,0x6000494f0b11,0x600049500b11,0x65004a500b12,0x65004a510b12,0x69004c510b13,0x69004c520b13,0x6b0050520c13,0x700052520c14,0x700052530c14,0x750053530c15,0x750053540c15,0x7a0055540c16,0x7c0059540d16,0x81005a550d17,0x81005a540d17,0x83005e540e17,0x83005e530e17,0x83005e520e17,0x7e005c520e16,0x7e005c510e16,0x810060510f16,0x7b005e500f15,0x7b005e4f0f15,0x76005c4e0f14,0x76005c4d0f14,0x7100594d0f13,0x7100594c0f13,0x6c00574c0f12,0x6e00594b1012,0x6800564a1011,0x630053491010,0x5e005048100f,0x59004c47100e,0x54004946100d,0x4e004546100c,0x4e004545100c]
  | 1 => #[0x4a004245110b,0x4a004244110b,0x44003e44110a,0x3f0039431109,0x390035431108,0x390035421108,0x330030421107,0x2d002a421106,0x2d002a411106,0x270025411105,0x20001f411104,0x20001f401104,0x1a0019401203,0x130012401202,0xa000a401201,0x401200,0x3f1200,0x3f1201,0x300033f1202,0x1200113f1203,0x1b001a3f1204,0x1b001a3f1304,0x2300213f1305,0x2a00283f1306,0x31002e3f1307,0x3700333f1308,0x3d00383f1309,0x40003b401309,0x46004040130a,0x4b004440130b,0x51004941130c,0x57004d41130d,0x57004d42130d,0x5d005242140e,0x63005642140f,0x63005643140f,0x68005a431410,0x68005a441410,0x6e005e441411,0x6e005e451411,0x730062451412,0x730062461412,0x790065461413,0x790065471413,0x7e0068471414,0x7e0068481414,0x84006b491415,0x85006d4a1515,0x8b00704b1516,0x8b00704c1516,0x9100734c1517,0x9100734d1517,0x9100734e1517,0x9100734f1517,0x910073501517,0x910073511517,0x8d0073511616,0x870070521615,0x870070511615,0x81006c511614,0x7b0069511613,0x7b0069501613,0x760065501612,0x7000614f1611]
  | 2 => #[0x6a005d4f1610,0x6a005d4e1610,0x6500594e160f,0x6500594d160f,0x5f00554d160e,0x5900514c160d,0x54004c4b160c,0x4e00474a160b,0x4f00484a170b,0x49004349170a,0x43003e481709,0x3c0039471708,0x360033461707,0x30002e461706,0x30002e451706,0x290028451705,0x290028441705,0x220021441704,0x220021431704,0x1b001b431703,0x140013421702,0xb000b411701,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1701,0x3d1702,0x3c1702,0x3b1703,0x3b1704,0x3a1704,0x3a1705,0x391705,0x391706,0x381706,0xd000b381707,0x1e001a381708,0x170014371708,0x240020371709,0x1f001b361709,0x2a002536170a,0x30002a35170b,0x39003235170c,0x36002f34170c,0x3e003734170d,0x46003e34170e,0x44003b33170e,0x4b004233170f,0x530048331710,0x5a004d331711,0x610053331712,0x680058331713,0x6e005c331714,0x750061331715,0x770062341715,0x7d0067341716,0x7f0068351716,0x86006d361717,0x88006e371717,0x89006f381717,0x8b0071391717,0x8c00723a1717,0x8d00733b1717]
  | 3 => #[0x8f00743c1717,0x9000753d1717,0x8a00723d1716,0x8b00733e1716,0x8d00743f1716,0x8700703f1715,0x880072401715,0x880072411715,0x82006e411714,0x7d006a421713,0x770067431712,0x760065431612,0x700061431611,0x6a005d441610,0x65005944160f,0x5f005544160e,0x59005144160d,0x54004c44160c,0x4e004744160b,0x48004344160a,0x42003e441609,0x3c0038441608,0x360033431607,0x2f002d431606,0x290027431605,0x290027421605,0x220021421604,0x1b001a421603,0x130013411602,0xb000b411501,0xb000b401501,0x401500,0x3f1500,0x3e1501,0x3d1501,0x3d1502,0x3c1502,0x3c1503,0x3b1504,0x3a1505,0x391506,0x381506,0x90006381507,0x140011371508,0x1c0018361509,0x150011351509,0x23001e35150a,0x1e001934150a,0x2a002434150b,0x25001f33150b,0x30002933150c,0x2a002432140c,0x34002c32140d,0x31002931140d,0x3a003131140e,0x37002e30140e,0x3f003530140f,0x3d00322f140f,0x4500392f1410,0x4200372e1410,0x4a003e2e1411,0x48003b2d1411,0x5000412d1412,0x4e003f2c1412]
  | 4 => #[0x5500452c1413,0x5300432b1413,0x5b00492b1414,0x5900472a1414,0x5e004a2a1315,0x5c0048291315,0x63004d291316,0x62004c281316,0x690051281317,0x67004e281217,0x68004f291217,0x61004b291216,0x63004c2a1216,0x61004a2a1116,0x63004b2b1116,0x5c00472b1115,0x5e00482c1115,0x60004a2d1115,0x5900452d1114,0x5b00472e1114,0x5600442f1113,0x510041301112,0x530043311112,0x510041311012,0x4d003e321011,0x48003b331010,0x4b003d341010,0x44003834100f,0x46003a35100f,0x3f003535100e,0x42003736100e,0x3b003136100d,0x3e003437100d,0x36002e37100c,0x39003138100c,0x32002b38100b,0x34002d390f0b,0x2c0026390f0a,0x30002a3a0f0a,0x2800233a0f09,0x2500203b0f08,0x21001e3c0f07,0x1700153c0f06,0x1400123d0f05,0x3d0f04,0x1200103e0f04,0x3e0e03,0x3e0e02,0x3f0e01,0x3f0e00,0x400e00,0xa000a400e01,0x120011400e02,0x180017400d03,0x1800173f0d04,0x20001d3f0d05,0x2600233f0d06,0x2d00293f0d07,0x2f002a3e0d08,0x35002f3e0d09,0x3a00323e0c0a,0x37002f3d0c0a,0x3c00333d0c0b,0x3f00353c0c0c]
  | 5 => #[0x4500393c0c0d,0x4200373b0c0d,0x48003a3b0c0e,0x4b003c3a0c0f,0x4d003b390b10,0x4a0039380b10,0x50003c380b11,0x53003d370b12,0x51003c360b12,0x57003f360b13,0x55003d350b13,0x59003f340b14,0x56003b340a14,0x540039330a14,0x59003c330a15,0x57003a320a15,0x550039310a15,0x5b003c310a16,0x59003a300a16,0x5700392f0a16,0x5900372f0917,0x5700352e0917,0x5500342d0917,0x5300332c0917,0x4c002c2b0817,0x4a002a2a0817,0x4300272a0816,0x3e00212a0716,0x37001d2a0715,0x2f00192a0714,0x32001b2b0714,0x2300102b0613,0x2800132c0613,0x1d000d2c0612,0x2300102d0612,0x1700092d0611,0x1e000d2e0611,0xf00052e0610,0x18000a2f0610,0x2f050f,0x30050f,0x30050e,0x31050e,0x31050d,0x32050d,0x32050c,0x33050c,0x33050b,0x34050b,0x34040a,0x35040a,0x350409,0x360409,0x360408,0x370408,0x370407,0x380406,0x390406,0x390305,0x3a0305,0x3a0304,0x3b0304,0x3b0303,0x3c0302]
  | 6 => #[0x3d0302,0x3d0301,0x3e0301,0x3e0300,0x3f0300,0x400200,0x70006410201,0xc000a410202,0xc000a420202,0x10000d420203,0x15000f430204,0x190010440205,0x150009440105,0x190009450106,0x1c0009450107,0x1f0009460108,0x210009460109,0x210009470109,0x24000947010a,0x26000948010b,0x48000b,0x48000c,0x48000d,0x49000d,0x49000e,0x49000f,0x490010,0x490011,0x490012,0x490013,0x490014,0x480014,0x480015,0x470015,0x390009470116,0x390009460116,0x3a0009460117,0x3a0009450117,0x3a0009440117,0x4b0013440217,0x4b0013430217,0x4b0013420217,0x4b0013410217,0x56001c400317,0x54001c3f0317,0x50001b3e0316,0x4e001b3d0316,0x4b001b3d0315,0x4a001b3c0315,0x5100233c0415,0x4f00223b0415,0x4b00223b0414,0x4900213a0414,0x4500203a0413,0x440025390512,0x3f0024390511,0x3b0022390510,0x33001e38050f,0x31002038060e,0x2b001c38060d,0x24001738060c,0x28001b39060c,0x21001639060b,0x19001039060a]
  | 7 => #[0xc0006390609,0x11000b390709,0xe00083a0708,0x3a0707,0x3a0706,0x3b0706,0x3b0705,0x3c0704,0x3c0703,0x3d0702,0x3d0802,0x3e0801,0x3f0900,0x400900,0x90009400901,0x90009410901,0x10000f410902,0x230020440a05,0x280025450a06,0x2e0029460a07,0x33002d460a08,0x33002d470a08,0x48003c4a0b0c,0x48003c4b0b0c,0x4d003f4b0b0d,0x4d003f4c0b0d,0x5200424c0b0e,0x5200424d0b0e,0x62004c500c11,0x67004e500c12,0x67004e510c12,0x6b0050510c13,0x770057530d15,0x770057540d15,0x83005e550e17,0x860062520f17,0x810060520f16,0x78005e4e1014,0x78005e4d1014,0x73005c4d1013,0x73005c4c1013,0x6e00594c1012,0x5a004e47110e,0x55004a46110d,0x4f004646110c,0x4f004645110c,0x2e002b421206,0x2e002b411206,0x270025411205,0x21001f411204,0x21001f401204,0x400043f1302,0x1300123f1303,0x52004a41140c,0x58004e41140d,0x58004e42140d,0x85006d491515,0x920076511617,0x48004349160a,0x42003e481609,0x3c0038471608,0x8a006f3a1617,0x8c00703b1617,0x8d00723c1617]
  | 8 => #[0x8e00733d1617,0x89006f3d1616,0x8a00713e1616,0x8b00723f1616,0x86006e3f1615,0x870070401615,0x870070411615,0x81006c411614,0x7b0069421613,0x47004244150a,0x41003d441509,0x3b0038441508,0x350032431507,0x2f002d431506,0x290027431505,0x290027421505,0x220021421504,0x1b001a421503,0x130013411502,0x3b1404,0x3a1405,0x391406,0x381406,0x50003381407,0x12000f371408,0x1b0017361409,0x13000f351409,0x22001d35140a,0x1c001734140a,0x28002234140b,0x23001e33140b,0x2e002733140c,0x3b00312f130f,0x4300382f1310,0x4100352e1310,0x49003b2e1311,0x4600392d1311,0x4e003f2d1312,0x4c003d2c1312,0x5300432c1313,0x5100412b1313,0x5900472b1314,0x5700452a1314,0x5a0046291215,0x5f0049281216,0x64004b281117,0x66004c291117,0x5f0048291116,0x5a00442b1015,0x5c00452c1015,0x5e00472d1015,0x5700432d1014,0x5900442e1014,0x5400422f1013,0x4f003f301012,0x460038330f10,0x49003b340f10,0x420036340f0f,0x450038350f0f,0x3e0033350f0e,0x400035360f0e,0x390030360f0d,0x3c0032370f0d,0x35002c370f0c]
  | 9 => #[0x380030380f0c,0x310029380f0b,0x33002b390e0b,0x2b0025390e0a,0x2f00283a0e0a,0x2700223a0e09,0x23001f3b0e08,0x20001c3c0e07,0x1600143c0e06,0x1300113d0e05,0x3d0e04,0x11000f3e0e04,0x3e0d02,0x3f0d01,0x3f0d00,0x400d00,0xa000a400d01,0x110011400d02,0x180017400c03,0x1800163f0c04,0x1f001d3f0c05,0x2600223f0c06,0x2c00273f0c07,0x2e00293e0c08,0x34002d3e0c09,0x3800303e0b0a,0x35002d3d0b0a,0x3b00313d0b0b,0x3e00333c0b0c,0x4300373c0b0d,0x4100343b0b0d,0x4600383b0b0e,0x4900393a0b0f,0x4a0038390a10,0x480036380a10,0x4e0039380a11,0x51003a370a12,0x4f0038360a12,0x54003b360a13,0x520039350a13,0x520036340914,0x500035330914,0x560037330915,0x540036320915,0x520034310915,0x570037310916,0x550036300916,0x5300342f0916,0x4f002f2f0816,0x5500322f0817,0x5300302e0817,0x51002f2d0817,0x4e002d2c0817,0x4900282c0717,0x4700262b0717,0x4400252a0717,0x38001b2a0616,0x3000172a0615,0x1f000b2a0514,0x24000e2b0514,0x1900082b0513,0x1f000c2c0513,0x1200052c0512,0x1a00092d0512]
  | 10 => #[0x800012d0511,0x1400062e0511,0x2e0510,0x2e0410,0x2f0410,0x2f040f,0x30040f,0x30040e,0x31040e,0x31040d,0x32040d,0x32040c,0x33030c,0x33030b,0x34030b,0x34030a,0x35030a,0x350309,0x360309,0x360308,0x370308,0x370307,0x380306,0x390306,0x390205,0x3a0205,0x3a0204,0x3b0204,0x3b0203,0x3c0202,0x3d0202,0x3d0201,0x3e0201,0x3e0100,0x3f0100,0x400100,0x60005410101,0xa0007410102,0xa0007420102,0xe0009420103,0x120009430104,0x440005,0x450006,0x450007,0x460008,0x460009,0x470009,0x47000a,0x370009480114,0x380009480115,0x380009470115,0x4b0013460217,0x4b0013450217,0x56001c420317,0x56001c410317,0x5800243e0416,0x5600233d0416,0x5300233d0415,0x5100293b0514,0x4f00283a0514,0x4b00273a0513,0x3f0027390610,0x37002338060f,0x2b001f39070c]
  | 11 => #[0x24001a39070b,0x1c001439070a,0x3b0805,0x3c0804,0x3c0803,0x5700444e0b0f,0x81005a530d17,0x83005e510e17,0x7e005c500e16,0x8100604f0f16,0x7b005e4e0f15,0x7b005e4d0f15,0x76005c4c0f14,0x7100594b0f13,0x7100594a0f13,0x6c00574a0f12,0x6e0059491012,0x680056491011,0x680056481011,0x630053481010,0x630053471010,0x5e005046100f,0x59004c46100e,0x59004c45100e,0x54004945100d,0x54004944100d,0x4e004544100c,0x4a004243110b,0x44003e43110a,0x44003e42110a,0x3f0039421109,0x390035411108,0x330030411107,0x270025401105,0x280026401305,0x2e002c401306,0x340031401307,0x3a0036401308,0x40003b411309,0x46004041130a,0x4b004442130b,0x51004942130c,0x51004943130c,0x57004d43130d,0x5d005244140e,0x63005644140f,0x63005645140f,0x68005a451410,0x68005a461410,0x6e005e461411,0x6e005e471411,0x730062471412,0x730062481412,0x790065481413,0x790065491413,0x7e00684a1414,0x84006b4b1415,0x84006b4c1415,0x85006d4c1515,0x85006d4d1515,0x8b00704d1516,0x8b00704e1516,0x910073521517,0x910073531517]
  | 12 => #[0x8d0073531616,0x870070531615,0x81006c521614,0x760065511612,0x700061501611,0x140013411702,0xb000b401701,0x3c1703,0x170014391707,0x2e002937170a,0x33002e36170b,0x3c003536170c,0x41003935170d,0x49004035170e,0x50004635170f,0x57004c351710,0x5e0051351711,0x650056351712,0x6b005b351713,0x72005f351714,0x730061361714,0x7a0065361715,0x7b0066371715,0x82006a371716,0x83006c381716,0x9100763e1717,0x9300773f1717,0x940078401717,0x8e0075401716,0x8e0075411716,0x8e0075421716,0x880072421715,0x880072431715,0x82006e441714,0x7d006a441713,0x7d006a451713,0x770067451712,0x760065451612,0x700061451611,0x6a005d461610,0x65005946160f,0x5f005546160e,0x59005146160d,0x54004c46160c,0x4e004746160b,0x4e004745160b,0x48004345160a,0x42003e451609,0x3c0038451608,0x360033441607,0x2f002d441606,0x220021431604,0x130013421602,0x3e1500,0x3a1504,0x391505,0x371507,0x80005361508,0x6a00512a1217,0x65004e2b1216,0x6700502c1216,0x65004d2c1116,0x62004c2e1115,0x5d00492f1114]
  | 13 => #[0x5f004b301114,0x580046301113,0x5a0048311113,0x560045321112,0x560044331012,0x4f0040331011,0x510042341011,0x4d003f351010,0x49003c36100f,0x45003a37100e,0x40003738100d,0x3c003439100c,0x3900313a100b,0x3700303a0f0b,0x34002d3b0f0a,0x2c00273b0f09,0x30002b3c0f09,0x2900253c0f08,0x2600223d0f07,0x1e001b3d0f06,0x1b00193e0f05,0x3f0e02,0x10000f3f0d03,0x1a00183e0d05,0x22001f3e0d06,0x2800253e0d07,0x2b00263d0d08,0x32002c3d0d09,0x2e00283c0d09,0x33002c3c0c0a,0x36002e3b0c0b,0x3d00323b0c0c,0x3a00303a0c0c,0x4000343a0c0d,0x3d0032390c0d,0x430036390c0e,0x470038380c0f,0x480037370b10,0x460035360b10,0x4c0038360b11,0x490036350b11,0x4f003a350b12,0x4d0038340b12,0x51003a330b13,0x55003b320b14,0x4f0036310a14,0x530037300a15,0x5100362f0a15,0x5500372e0a16,0x5300362d0a16,0x5100312b0917,0x4e002f2a0917,0x470028290817,0x450027280817,0x3e0023280816,0x38001d280716,0x3b001f290716,0x34001b290715,0x70006400201,0x190010430205,0x190009440106,0x1f0009450108,0x24000946010a,0x26000947010b]
  | 14 => #[0x47000b,0x47000c,0x47000d,0x47000e,0x47000f,0x48000f,0x480010,0x470010,0x470011,0x470012,0x470013,0x460014,0x460015,0x450015,0x390009440116,0x390009430116,0x3a0009430117,0x3a0009420117,0x3a0009410117,0x4b0013400217,0x4a00133f0217,0x4800133e0217,0x51001b3d0317,0x4f001b3c0317,0x4b001a3b0316,0x49001a3a0316,0x45001a3a0315,0x430019390315,0x4b0021390415,0x490020380415,0x45001f380414,0x41001e380413,0x3e001d370413,0x3f0022370512,0x3a0020370511,0x35001e370510,0x32001c360510,0x2f001b37050f,0x2d001d37060e,0x27001837060d,0x1f001337060c,0x15000b37060b,0x10000938060a,0x380609,0x380709,0x390708,0x390707,0x3a0705,0x3b0704,0x3c0702,0x3d0801,0x3e0800,0x860062510f17,0x810060500f16,0x78005e4c1014,0x73005c4b1013,0x73005c4a1013,0x6e00594a1012,0x5a004e46110e,0x5a004e45110e,0x55004a45110d,0x55004a44110d,0x4f004644110c,0x270025401205]
  | 15 => #[0x52004a43140c,0x58004e43140d,0x85006d4b1515,0x920076531617,0x9000743e1617,0x9100753f1617,0x920076401617,0x8d0073401616,0x8d0073411616,0x8d0073421616,0x870070421615,0x870070431615,0x81006c441614,0x7b0069441613,0x7b0069451613,0x47004245150a,0x41003d451509,0x3b0038451508,0x350032441507,0x2f002d441506,0x220021431504,0x130013421502,0x3a1404,0x391405,0x371407,0x10000361408,0x68004e2a1117,0x5f00492e1015,0x5b00462f1014,0x5d0048301014,0x560043301013,0x580045311013,0x540043321012,0x4b003d350f10,0x47003a360f0f,0x430038370f0e,0x3f0035380f0d,0x3b0032390f0c,0x36002e3a0e0b,0x32002c3b0e0a,0x2b00263b0e09,0x2f002a3c0e09,0x2800233c0e08,0x2500213d0e07,0x1d001a3d0e06,0x1b00183e0e05,0x3f0d02,0xf000e3f0c03,0x1900173e0c05,0x21001e3e0c06,0x2700233e0c07,0x2a00253d0c08,0x30002a3d0c09,0x2d00273c0c09,0x32002a3c0b0a,0x35002c3b0b0b,0x3b00303b0b0c,0x38002d3a0b0c,0x3e00323a0b0d,0x3b002f390b0d,0x410033390b0e,0x450035380b0f,0x460034370a10,0x430031360a10]
  | 16 => #[0x490035360a11,0x470033350a11,0x4d0036350a12,0x4a0035340a12,0x4e0036330a13,0x510037320a14,0x4c0032310914,0x500033300915,0x4d00312f0915,0x5100332e0916,0x4f00312d0916,0x4b002c2d0816,0x420023290717,0x3f0021280717,0x310017280616,0x350019290616,0x2d0015290615,0x60005400101,0x430005,0x440006,0x450008,0x46000a,0x370009460114,0x380009460115,0x380009450115,0x53001b3e0317,0x5200233b0416,0x5000223a0416,0x4d00223a0415,0x4b0026380514,0x460025380513,0x440024370513,0x390023370610,0x360021360610,0x33002037060f,0x23001737070c,0x19001037070b,0x15000e38070a,0x3a0805,0x3b0804,0x3c0802,0x3f0a00,0x400a00,0x90009400a01,0x90009410a01,0x100010410a02,0x100010420a02,0x170016420a03,0x1d001b430a04,0x230021440b05,0x290026450b06,0x2f002a460b07,0x34002e460b08,0x34002e470b08,0x390032470b09,0x390032480b09,0x3e0036480b0a,0x3e0036490b0a,0x430039490b0b,0x4300394a0b0b,0x49003e4a0c0c,0x49003e4b0c0c,0x4e00414b0c0d,0x4e00414c0c0d]
  | 17 => #[0x5300444c0c0e,0x5300444d0c0e,0x5800474d0c0f,0x5d00494e0c10,0x5d00494f0c10,0x62004c4f0c11,0x64004f500d11,0x690051500d12,0x690051510d12,0x6e0053510d13,0x6e0053520d13,0x720055520d14,0x720055530d14,0x79005b530e15,0x79005b540e15,0x7e005c540e16,0x860062540f17,0x860062530f17,0x880065521017,0x830063521016,0x830063511016,0x7d0061501015,0x7d00614f1015,0x74005e4d1113,0x74005e4c1113,0x6f005b4c1112,0x6f005b4b1112,0x6a00584a1111,0x650055491110,0x5f005248110f,0x56004c46120d,0x50004846120c,0x50004845120c,0x4b004345120b,0x4b004344120b,0x45003f44120a,0x3f003a431209,0x3a0035431208,0x3a0035421208,0x340030421207,0x1a0019401303,0x130012401302,0xb000a401301,0x401300,0x3f1300,0x3f1301,0x2b00283f1406,0x31002e3f1407,0x3800343f1408,0x3e00393f1409,0x41003c401409,0x47004140140a,0x4c004540140b,0x6f0060441511,0x6f0060451511,0x750063451512,0x750063461512,0x7a0067461513,0x7a0067471513,0x80006a471514,0x80006a481514,0x9200764e1617,0x9200764f1617,0x920076501617]
  | 18 => #[0x6000564d170e,0x5a00524c170d,0x54004d4b170c,0x85006b361617,0x86006c371617,0x88006d381617,0x89006e391617,0x69005c441510,0x64005844150f,0x5e005444150e,0x59004f44150d,0x53004b44150c,0x4d004644150b,0x130013411402,0xb000b411401,0xb000b401401,0x401400,0x3f1400,0x3e1401,0x3d1401,0x3d1402,0x3c1402,0x3c1403,0x11000d351309,0x20001b35130a,0x1a001534130a,0x27002134130b,0x22001c33130b,0x2d002633130c,0x29002232130c,0x33002b32130d,0x2f002731130d,0x38002f31130e,0x35002c30130e,0x3e003330130f,0x4c003d2d1212,0x4a003b2c1212,0x5200412c1213,0x4f003f2b1213,0x5700442b1214,0x5500422a1214,0x5c00472a1215,0x5d0046281116,0x620048281017,0x640049291017,0x5d0045291016,0x5f00472a1016,0x6000482b1016,0x5b00442d0f15,0x5400402d0f14,0x5600422e0f14,0x52003f2f0f13,0x4d003c300f12,0x4f003e310f12,0x4b003b320f11,0x440036330e10,0x470038340e10,0x400033340e0f,0x430036350e0f,0x3c0030350e0e,0x3f0033360e0e,0x37002e360e0d,0x3b0030370e0d,0x33002b370e0c]
  | 19 => #[0x37002e380e0c,0x2f0028380e0b,0x2600203a0d09,0x22001d3b0d08,0x1f001b3c0d07,0x1500123c0d06,0x1200103d0d05,0x3d0d04,0x10000f3e0d04,0x3e0d03,0x3e0c02,0x3f0c01,0x3f0c00,0x400c00,0xa0009400c01,0x110011400c02,0x170016400b03,0x1700153f0b04,0x1e001c3f0b05,0x2500213f0b06,0x2b00263f0b07,0x2d00273e0b08,0x33002c3e0b09,0x37002e3e0a0a,0x34002b3d0a0a,0x39002f3d0a0b,0x3c00303c0a0c,0x4200343c0a0d,0x3f00323b0a0d,0x4400353b0a0e,0x4700363a0a0f,0x480034390910,0x460032380910,0x4b0035380911,0x4e0036370912,0x4c0034360912,0x510037360913,0x4f0035350913,0x4f0032340814,0x4d0030330814,0x520033330815,0x500031320815,0x4e0030310815,0x530032310816,0x510031300816,0x4d002b300716,0x4a002a2f0716,0x50002c2f0717,0x4e002b2e0717,0x4c00292d0717,0x4300222c0617,0x4100202b0617,0x3e001e2a0617,0x3700182a0517,0x3000142a0516,0x2800102a0515,0xf00032a0414,0x1800062b0414,0x2b0413,0x1100042c0413,0x2c0412,0x800012d0412,0x2d0311,0x2e0311]
  | 20 => #[0x2e0310,0x2f0310,0x2f030f,0x30030f,0x30030e,0x31030e,0x31030d,0x32030d,0x32030c,0x33020c,0x33020b,0x34020b,0x34020a,0x35020a,0x350209,0x360209,0x360208,0x370208,0x370107,0x380106,0x390106,0x390105,0x3a0105,0x3a0104,0x3b0104,0x3b0103,0x3c0102,0x3d0102,0x3d0101,0x3e0001,0x3e0000,0x3f0000,0x400000,0x410001,0x410002,0x420002,0x420003,0x430004,0x310009490110,0x330009490111,0x340009490112,0x350009490113,0x370009490114,0x450013490214,0x450013480214,0x470013480215,0x470013470215,0x490013470216,0x53001c470316,0x53001c460316,0x56001c460317,0x56001c450317,0x56001c440317,0x56001c430317,0x5e0024420417,0x5e0024410417,0x5e0024400417,0x5c00243f0417,0x63002c3f0517,0x5e002b3e0516,0x5c002b3d0516,0x58002b3d0515,0x57002a3c0515,0x55002a3b0515]
  | 21 => #[0x55002f3b0614,0x53002f3a0614,0x4f002e3a0613,0x48002b390612,0x47002e390711,0x42002c390710,0x3a002738070f,0x34002438070e,0x2e002038070d,0x27001b38070c,0x2e002239080c,0x27001d39080b,0x1f001739080a,0x15000f390809,0x12000c3a0808,0x3a0807,0x3a0906,0x3b0906,0x3b0905,0x3c0904,0x3c0903,0x3d0902,0x3e0901,0x5800474e0c0f,0x880065511017,0x830063501016,0x8300634f1016,0x7d00614e1015,0x7d00614d1015,0x74005e4b1113,0x74005e4a1113,0x6f005b4a1112,0x6f005b491112,0x6a0058491111,0x6a0058481111,0x650055481110,0x650055471110,0x5f005246110f,0x56004c44120d,0x50004844120c,0x4b004343120b,0x45003f43120a,0x45003f42120a,0x3f003a421209,0x3a0035411208,0x340030411207,0x2f002c401406,0x350032401407,0x3b0037401408,0x41003c411409,0x47004141140a,0x4c004542140b,0x52004a42140c,0x6f0060461511,0x6f0060471511,0x750063471512,0x750063481512,0x7a0067481513,0x7a0067491513,0x80006a4a1514,0x920076521617,0x69005c461510,0x64005846150f,0x5e005446150e]
  | 22 => #[0x59004f46150d,0x53004b46150c,0x4d004646150b,0x4d004645150b,0x3e1400,0x65004b2a1017,0x62004a2c1016,0x5d00462e0f15,0x5900432f0f14,0x5b0045300f14,0x540041300f13,0x560043310f13,0x520040320f12,0x540042330f12,0x4d003d330f11,0x50003f340f11,0x49003b350e10,0x450038360e0f,0x410036370e0e,0x3d0033380e0d,0x3a0031390e0c,0x2a00243b0d09,0x2700223c0d08,0x2400203d0d07,0x1c00193d0d06,0x3f0c02,0xe000d3f0b03,0x1800163e0b05,0x20001c3e0b06,0x2600223e0b07,0x2900233d0b08,0x2f00293d0b09,0x2b00253c0b09,0x3000283c0a0a,0x3300293b0a0b,0x39002e3b0a0c,0x36002b3a0a0c,0x3c002f3a0a0d,0x39002d390a0d,0x3f0031390a0e,0x420032380a0f,0x430030370910,0x40002e360910,0x460031360911,0x44002f350911,0x4a0033350912,0x470031340912,0x4b0032330913,0x4a002f320814,0x48002d310814,0x4c002e300815,0x49002c2f0815,0x4d002e2e0816,0x4600272d0716,0x3c001d290617,0x39001b280617,0x300014280517,0x290010280516,0x2c0012290516,0x24000e290515,0x400001,0x310009470110,0x310009480110,0x330009470111]
  | 23 => #[0x340009470112,0x350009470113,0x450013460214,0x470013460215,0x470013450215,0x490013440216,0x53001c440316,0x53001c430316,0x5b00243e0417,0x5900233d0417,0x5700233c0417,0x5e002b3c0517,0x58002a3b0516,0x5700293a0516,0x5300293a0515,0x510028390515,0x4f0027380515,0x4f002c380614,0x4b002b380613,0x49002a370613,0x440028370612,0x42002b370711,0x3d0028370710,0x3a0026360710,0x37002537070f,0x31002137070e,0x2a001d37070d,0x26001b37080c,0x1d001437080b,0x19001238080a,0xb0006380809,0x390808,0x390807,0x3a0905,0x3b0904,0x3c0902,0x3d0901,0x3e0a00,0x3f0b00,0x400b00,0x90009400b01,0x90009410b01,0x110010410b02,0x110010420b02,0x170016420b03,0x1e001c420b04,0x1e001c430b04,0x230021430b05,0x240022440c05,0x2a0027440c06,0x2a0027450c06,0x2f002b450c07,0x35002f460c08,0x3a0033470c09,0x3f0037480c0a,0x44003b490c0b,0x4b00404a0d0c,0x5000434a0d0d,0x5000434b0d0d,0x5500474b0d0e,0x5500474c0d0e,0x5a00494c0d0f,0x5a00494d0d0f,0x5f004c4d0d10]
  | 24 => #[0x5f004c4e0d10,0x64004f4e0d11,0x6500514f0e11,0x6a00544f0e12,0x6a0054500e12,0x6f0056500e13,0x6f0056510e13,0x740059510e14,0x79005b520e15,0x810060530f16,0x880065501017,0x8400664f1116,0x8400664e1116,0x7f00644e1115,0x7f00644d1115,0x7f00644c1115,0x7a00614c1114,0x7a00614b1114,0x71005e491212,0x6b005a481211,0x660057481210,0x660057471210,0x61005346120f,0x5b005046120e,0x5b005045120e,0x56004c45120d,0x46004042130a,0x40003b421309,0x3a0036421308,0x3a0036411308,0x340031411307,0x2e002c411306,0x210020401304,0x3f1401,0x500053f1402,0x1300123f1403,0x1c001b3f1404,0x2400223f1405,0x4d004640150b,0x53004b41150c,0x59004f41150d,0x5e005442150e,0x64005842150f,0x64005843150f,0x69005c431510,0x85006d481515,0x870070491615,0x8700704a1615,0x8d00734a1616,0x8d00734b1616,0x8d00734c1616,0x9200764c1617,0x9200764d1617,0x870070501615,0x81006c501614,0x7d006a4f1713,0x7700674f1712,0x7100634e1711,0x6c005f4e1710,0x6c005f4d1710,0x66005b4d170f,0x6000564c170e,0x5a00524b170d,0x54004d4a170c]
  | 25 => #[0x4f004849170b,0x49004348170a,0x43003e471709,0x3c0039461708,0x1b001b421703,0x26002135170a,0x58004b321711,0x5f0051321712,0x660056321713,0x6d005a331614,0x74005f331615,0x750060341615,0x7c0064341616,0x7d0066351616,0x83006a351617,0x80006a411514,0x7a0067421513,0x750063421512,0x750063431512,0x6f0060431511,0x41003c441409,0x3b0037441408,0x3b0037431408,0x350032431407,0x2f002c431406,0x280026431405,0x280026421405,0x210020421404,0x1a001a421403,0x3c1302,0x3b1303,0x3b1304,0x3a1304,0x3a1305,0x391305,0x391306,0x381306,0x371307,0x10000d371308,0x361308,0x190015361309,0x27002032120c,0x31002932120d,0x2d002531120d,0x37002d31120e,0x33002a30120e,0x3c003130120f,0x39002f2f120f,0x4200352f1210,0x3f00332e1210,0x4700392e1211,0x4400372d1211,0x5500422b1114,0x5200402a1114,0x5a00452a1115,0x580043291115,0x5f0045280f17,0x580040280f16,0x5a0042290f16,0x5c00432a0f16,0x55003f2a0f15,0x5700412b0f15,0x5900422c0f15,0x57003f2c0e15]
  | 26 => #[0x52003d2d0e14,0x54003f2e0e14,0x4d003a2e0e13,0x4f003c2f0e13,0x4b0039300e12,0x4d003b310e12,0x460037310e11,0x490039320e11,0x420034320e10,0x3e0031340d0f,0x3a002e350d0e,0x3d0031360d0e,0x36002b360d0d,0x320029370d0c,0x35002c380d0c,0x2d0026380d0b,0x310029390d0b,0x2a0023390d0a,0x24001e3a0c09,0x21001c3b0c08,0x1e001a3c0c07,0x1300113c0c06,0x11000f3d0c05,0x3d0c04,0xf000d3e0c04,0x3e0c03,0x3e0b02,0x3f0b01,0x3f0b02,0xe000d3f0a03,0x1600153f0a04,0x1d001b3f0a05,0x1700143e0a05,0x1f001b3e0a06,0x2500213e0a07,0x2700223d0a08,0x2e00273d0a09,0x2a00233c0a09,0x2f00263c090a,0x3100273b090b,0x37002b3b090c,0x3400283a090c,0x3a002c3a090d,0x37002a39090d,0x3d002e39090e,0x40002f38090f,0x3d002b38080f,0x40002c370810,0x3d002a360810,0x43002d360811,0x41002b350811,0x46002e350812,0x44002c340812,0x47002e330813,0x430029330713,0x410027320713,0x46002a320714,0x440028310714,0x470029300715,0x4500272f0715,0x4200252e0715,0x4800282e0716,0x4000212d0616,0x3d001f2c0616]
  | 27 => #[0x340016290517,0x26000c280417,0x1c0008280416,0x21000a290416,0x170005290415,0x290315,0x2a0315,0x2a0314,0x2b0314,0x2b0313,0x2c0313,0x2c0312,0x2d0312,0x2d0211,0x2e0211,0x2e0210,0x2f0210,0x2f020f,0x30020f,0x30020e,0x31020e,0x31010d,0x32010d,0x32010c,0x33010c,0x33010b,0x34010b,0x34010a,0x35010a,0x350109,0x360109,0x360108,0x370008,0x370007,0x380006,0x390006,0x390005,0x3a0005,0x3a0004,0x3b0004,0x3b0003,0x3c0002,0x3d0002,0x3d0001,0x420004,0x450009,0x26000946010b,0x29000947010c,0x2b000947010d,0x2d000947010e,0x2f000947010f,0x3c0013470210,0x3e0013470211,0x410013470212,0x430013470213,0x4c001c470313,0x4e001c460314,0x51001c460315,0x51001c450315,0x5b0024440416,0x5b0024430416,0x5e0024430417,0x64002c410517,0x64002c400517]
  | 28 => #[0x61002c3e0517,0x5f002b3d0517,0x6300323c0617,0x5e00313b0616,0x5c00303a0616,0x58002f3a0615,0x56002f390615,0x5a0035390715,0x580034380715,0x540032380714,0x4f0031380713,0x4d002f370713,0x48002d370712,0x46002f370811,0x37002636080f,0x31002236080e,0x2d002037080d,0x30002437090d,0x29001e37090c,0x20001837090b,0x1c001538090a,0x10000a380909,0x90005390908,0x390a07,0x3a0a06,0x3a0a05,0x3b0a05,0x3b0a04,0x3c0a04,0x3c0a03,0x3c0a02,0x3d0a02,0x3d0a01,0x3e0a01,0x3e0b00,0xa0009410c01,0x110011410c02,0x110011420c02,0x180017420c03,0x1e001c420c04,0x1e001c430c04,0x240022430c05,0x250022440d05,0x2b0027440d06,0x2b0027450d06,0x30002c450d07,0x360031460d08,0x3b0035470d09,0x400039480d0a,0x46003d490d0b,0x4c00424a0e0c,0x5100454a0e0d,0x5100454b0e0d,0x5600494b0e0e,0x5600494c0e0e,0x5b004c4c0e0f,0x5b004c4d0e0f,0x60004f4d0e10,0x60004f4e0e10,0x6500514e0e11,0x6c0057500f12,0x710059500f13,0x710059510f13,0x76005c510f14]
  | 29 => #[0x7b005e520f15,0x830063531016,0x880065531017,0x8a0068521117,0x8a0068511117,0x8a0068501117,0x840066501116,0x8100664e1215,0x8100664d1215,0x8100664c1215,0x7b00644c1214,0x7b00644b1214,0x7600614b1213,0x7600614a1213,0x71005e4a1212,0x670059471310,0x62005546130f,0x5c005146130e,0x5c005145130e,0x57004d45130d,0x57004d44130d,0x51004944130c,0x4b004443130b,0x46004043130a,0x2f002c411406,0x280026401405,0x210020401404,0x1a001a401403,0x130013401402,0x2400223f1505,0x2b00293f1506,0x32002f3f1507,0x3800353f1508,0x3f003a3f1509,0x41003d401509,0x47004240150a,0x760065461612,0x7b0069461613,0x7b0069471613,0x81006c471614,0x81006c481614,0x870070481615,0x8e0075511716,0x880072511715,0x880072501715,0x82006e501714,0x7d006a501713,0x520046331610,0x57004a321611,0x5e004f321612,0x640054321613,0x660056331613,0x8d00703d1517,0x87006d3d1516,0x88006e3e1516,0x8a006f3f1516,0x84006c3f1515,0x85006d401515,0x85006d411515,0x58004e44140d,0x52004a44140c,0x4c004544140b,0x47004144140a,0x1a0019421303]
  | 30 => #[0x130012411302,0xb000a411301,0x3e1300,0x3e1301,0x3d1301,0x3d1302,0x391206,0x381206,0x371207,0xe000b371208,0x361208,0x170013361209,0xe000a351209,0x1e001935120a,0x18001334120a,0x25001f34120b,0x20001a33120b,0x2b002433120c,0x37002c2f110f,0x4000332f1110,0x3d00312e1110,0x4500372e1111,0x4200352d1111,0x4a003b2d1112,0x4800382c1112,0x4f003e2c1113,0x4d003c2b1113,0x5700422a1015,0x550040291015,0x5b0043281016,0x5c0041280e17,0x55003d280e16,0x57003e290e16,0x5900402a0e16,0x52003c2a0e15,0x54003e2b0e15,0x51003b2e0d14,0x4b00372e0d13,0x4d00392f0d13,0x490036300d12,0x4b0038310d12,0x440034310d11,0x470036320d11,0x400031320d10,0x420033330d10,0x3c002e340c0f,0x38002c350c0e,0x3b002e360c0e,0x340029360c0d,0x300026370c0c,0x33002a380c0c,0x2c0024380c0b,0x2f0027390c0b,0x280021390c0a,0x22001c3a0b09,0x1f001a3b0b08,0x1c00183c0b07,0x12000f3c0b06,0xf000d3d0b05,0x3d0b04,0xe000c3e0b04,0x3e0b03,0x3e0a02,0x3f0a01]
  | 31 => #[0x3f0a02,0xd000c3f0903,0x1600143f0904,0x1d001a3f0905,0x1600133e0905,0x1d001a3e0906,0x24001f3e0907,0x2600203d0908,0x2c00253d0909,0x26001f3c0809,0x2d00233c080a,0x2f00243b080b,0x3500283b080c,0x3200253a080c,0x3800293a080d,0x34002739080d,0x3a002a39080e,0x37002639070e,0x400029360711,0x3d0027350711,0x43002a350712,0x400028340712,0x3f0023330613,0x3c0021320613,0x420024320614,0x3f0022310614,0x420023300615,0x3f00212f0615,0x3600192e0515,0x3c001c2e0516,0x39001a2d0516,0x3600182c0516,0x3d001b2c0517,0x3a001a2b0517,0x2d00102a0417,0x2a000e290417,0x140003280317,0x280316,0xe0001290316,0x290215,0x2a0215,0x2a0214,0x2b0214,0x2b0213,0x2c0213,0x2c0112,0x2d0112,0x2d0111,0x2e0111,0x2e0110,0x2f0110,0x2f010f,0x30010f,0x30010e,0x31000e,0x31000d,0x32000d,0x32000c,0x33000c,0x33000b,0x34000b,0x34000a,0x35000a,0x350009]
  | 32 => #[0x360009,0x360008,0x120009420104,0x150009430105,0x210009450109,0x2b001246020a,0x2e001346020b,0x2e001347020b,0x31001347020c,0x34001347020d,0x37001347020e,0x3c001b47030e,0x40001b47030f,0x43001b470310,0x46001b470311,0x49001c470312,0x520024470413,0x550024460414,0x580024460415,0x580024450415,0x5e002c450515,0x61002c440516,0x61002c430516,0x64002c430517,0x64002c420517,0x690033410617,0x690033400617,0x6800333f0617,0x6600333e0617,0x6500323d0617,0x6900393d0717,0x6800393c0717,0x6200373b0716,0x6000363a0716,0x5c00363a0715,0x5e003a390815,0x5c0039380815,0x570037380814,0x520036380813,0x500034370813,0x4b0032370812,0x490033370911,0x3a002a36090f,0x34002636090e,0x330027370a0d,0x2b0021370a0c,0x23001b370a0b,0x1f0018380a0a,0x14000e380a09,0xe0009390a08,0x390b07,0x3a0b06,0x3a0b05,0x3b0b05,0x3b0b04,0x3c0b04,0x3c0b03,0x3c0b02,0x3d0b02,0x3d0b01,0x3e0b01,0x3e0c00,0xa000a410d01,0x110011410d02]
  | 33 => #[0x110011420d02,0x180017420d03,0x1f001d420d04,0x1f001d430d04,0x250022430d05,0x250023440e05,0x2b0028440e06,0x2b0028450e06,0x31002d450e07,0x370032460e08,0x3c0036470e09,0x41003a480e0a,0x47003e490e0b,0x5200474b0f0d,0x58004b4b0f0e,0x58004b4c0f0e,0x5d004e4c0f0f,0x5d004e4d0f0f,0x6200514d0f10,0x6200514e0f10,0x6700544e0f11,0x6700544f0f11,0x6c00574f0f12,0x6e0059501012,0x73005c501013,0x73005c511013,0x78005e511014,0x7d0061521015,0x840066531116,0x8a0068531117,0x8c006b511217,0x8c006b501217,0x860069501216,0x8600694f1216,0x8600694e1216,0x7d00664c1314,0x7d00664b1314,0x7700634b1313,0x7700634a1313,0x7200604a1312,0x720060491312,0x6d005c481311,0x670059481310,0x4c004543140b,0x47004143140a,0x47004142140a,0x41003c421409,0x3b0037421408,0x3b0037411408,0x350032411407,0x3f1501,0x600053f1502,0x1300133f1503,0x1c001b3f1504,0x54004c41160c,0x59005141160d,0x5f005542160e,0x65005942160f,0x65005943160f,0x6a005d431610,0x700061441611,0x9400784f1717,0x940078501717,0x940078511717]
  | 34 => #[0x24002035160a,0x2f002935160b,0x34002e34160c,0x3d003534160d,0x42003a33160e,0x4a004033160f,0x86006b381517,0x87006c391517,0x89006d3a1517,0x8a006e3b1517,0x8c006f3c1517,0x790065421413,0x730062421412,0x730062431412,0x6e005e431411,0x46004044130a,0x40003b441309,0x3a0036441308,0x3a0036431308,0x340031431307,0x2e002c431306,0x280026431305,0x280026421305,0x210020421304,0x3e1200,0x3e1201,0x3d1201,0x3d1202,0x3c1202,0x3b1203,0x3b1204,0x3a1204,0x3a1205,0x391205,0xa0006351109,0x1d001735110a,0x16001134110a,0x23001d34110b,0x1e001833110b,0x29002233110c,0x25001e32110c,0x2f002732110d,0x2b002331110d,0x35002b31110e,0x31002830110e,0x3a002f30110f,0x3b002e2e1010,0x4300352e1011,0x4000322d1011,0x4800382d1012,0x4600362c1012,0x4d003c2c1013,0x4b00392b1013,0x52003f2b1014,0x50003d2a1014,0x53003d290f15,0x520039280d16,0x54003b290d16,0x56003d2a0d16,0x4f00382a0d15,0x52003a2b0d15,0x54003c2c0d15,0x4f00392d0d14,0x4f00382e0c14]
  | 35 => #[0x4800342e0c13,0x4a00362f0c13,0x460033300c12,0x480035310c12,0x420031310c11,0x440033320c11,0x3d002e320c10,0x400031330c10,0x39002b340b0f,0x350029350b0e,0x39002c360b0e,0x320026360b0d,0x2e0024370b0c,0x310027380b0c,0x2a0021380b0b,0x2e0025390b0b,0x26001f390b0a,0x21001a3a0a09,0x1d00183b0a08,0x1b00163c0a07,0x10000d3c0a06,0xe000b3d0a05,0x3d0a04,0xd000b3e0a04,0x3e0a03,0x3e0902,0x3f0901,0x3f0902,0x3f0802,0xc000b3f0803,0x1500133f0804,0x1c00193f0805,0x1500123e0805,0x1c00183e0806,0x23001e3e0807,0x24001e3d0808,0x23001c3d0708,0x2900203d0709,0x24001c3c0709,0x2b00213c070a,0x2d00213b070b,0x3300253b070c,0x2f00223a070c,0x3500263a070d,0x32002339070d,0x34002239060e,0x3c0024360611,0x390022350611,0x3e0024350612,0x37001d340512,0x39001d330513,0x36001b320513,0x3c001e320514,0x39001c310514,0x3c001d300515,0x39001b2f0515,0x2e00122e0415,0x3400152e0416,0x3100132d0416,0x2e00112c0416,0x3400142c0417,0x3100122b0417,0x25000a2b0317,0x2000082a0317]
  | 36 => #[0x1b0006290317,0x280217,0x280216,0x290216,0x290116,0x290115,0x2a0115,0x2a0114,0x2b0114,0x2b0113,0x2c0013,0x2c0012,0x2d0012,0x2d0011,0x2e0011,0x2e0010,0x2f0010,0x2f000f,0x30000f,0x30000e,0x3e0101,0x15000f420204,0x1d0011440206,0x200012450207,0x240012450208,0x270019450308,0x2b001a450309,0x2b001a460309,0x2f001a46030a,0x32001b46030b,0x32001b47030b,0x36001b47030c,0x39001b47030d,0x41002347040e,0x44002347040f,0x480023470410,0x4b0024470411,0x4f0024470412,0x53002b470512,0x57002c470513,0x5a002c460514,0x5e002c460515,0x620033450615,0x660033440616,0x660033430616,0x690033430617,0x690033420617,0x6e003a420717,0x6e003a410717,0x6e003a400717,0x6c003a3f0717,0x6b003a3e0717,0x6d003f3d0817,0x6c003f3c0817,0x66003d3b0816,0x64003c3a0816,0x6300403a0915,0x61003f390915,0x5f003e380915,0x5b003c380914,0x55003a380913,0x530039370913,0x4b0037370a11,0x3d002d360a0f]
  | 37 => #[0x360029360a0e,0x350029370b0d,0x25001d370b0b,0x21001a380b0a,0x160011380b09,0x11000d390b08,0x390c07,0x3a0c06,0x3a0c05,0x3b0c05,0x3b0c04,0x3c0c04,0x3c0c03,0x3c0c02,0x3d0c02,0x3d0c01,0x3e0c01,0x3e0d00,0xa000a410e01,0x120011410e02,0x120011420e02,0x190018420e03,0x1f001e420e04,0x1f001e430e04,0x250023430e05,0x32002e450f07,0x370033460f08,0x3d0037470f09,0x42003b480f0a,0x480040490f0b,0x4d00434a0f0c,0x5200474a0f0d,0x5400494b100d,0x59004c4b100e,0x59004c4c100e,0x5e00504c100f,0x5e00504d100f,0x6300534d1010,0x6300534e1010,0x6800564e1011,0x6800564f1011,0x6e00594f1012,0x74005e511113,0x7a0061511114,0x7f0064521115,0x840066521116,0x8c006b531217,0x8c006b521217,0x8d006e501317,0x88006c501316,0x88006c4f1316,0x88006c4e1316,0x8200694e1315,0x8200694d1315,0x8200694c1315,0x730062491412,0x6e005e481411,0x68005a481410,0x68005a471410,0x63005646140f,0x5d005246140e,0x5d005245140e,0x58004e45140d,0x3b0038411508]
  | 38 => #[0x350032411507,0x2f002d411506,0x290027401505,0x220021401504,0x1b001a401503,0x130013401502,0x2c00293f1606,0x3200303f1607,0x3900353f1608,0x3f003b3f1609,0x42003e401609,0x48004340160a,0x4e004740160b,0x8e00754c1716,0x9400784c1717,0x9400784d1717,0x9400784e1717,0x3b1604,0x3a1604,0x3a1605,0x391605,0x391606,0x381606,0xb0009381607,0x160012371608,0x1d001a361609,0x29002436160a,0x7a0062341516,0x7b0064351516,0x820067351517,0x830068361517,0x85006a371517,0x85006b3d1416,0x87006c3e1416,0x88006d3f1416,0x83006a3f1415,0x84006b401415,0x84006b411415,0x7e0068411414,0x670059441310,0x62005544130f,0x5c005144130e,0x4b004444130b,0x2e002b431206,0x270025431205,0x270025421205,0x21001f421204,0x1a0019421203,0x130012411202,0xa000a411201,0x3c1102,0x3b1103,0x3b1104,0x3a1104,0x3a1105,0x391105,0x391106,0x381106,0x371107,0xb0008371108,0x361108,0x150011361109,0x21001b34100b,0x1c001533100b]
  | 39 => #[0x27002033100c,0x23001b32100c,0x2d002532100d,0x29002131100d,0x33002931100e,0x2f002630100e,0x38002d30100f,0x35002a2f100f,0x3e00312f1010,0x4600352d0f12,0x4300332c0f12,0x4b00392c0f13,0x4800372b0f13,0x50003c2b0f14,0x4e003a2a0f14,0x50003a290e15,0x59003d280d17,0x4f0035280c16,0x510037290c16,0x5300392a0c16,0x4c00352a0c15,0x4f00372b0c15,0x5100382c0c15,0x4c00362d0c14,0x4c00342e0b14,0x4500302e0b13,0x4700322f0b13,0x430030300b12,0x460032310b12,0x3f002d310b11,0x420030320b11,0x3b002b320b10,0x3e002e330b10,0x370028340a0f,0x330026350a0e,0x2f0024360a0d,0x2f0025380a0c,0x28001f380a0b,0x2c0023390a0b,0x24001d390a0a,0x1f00183a0909,0x1c00163b0908,0x1900153c0907,0xe000b3c0906,0xc00093d0905,0x3d0904,0xb000a3e0904,0x3e0803,0x3e0802,0x3f0801,0x3f0701,0x3f0702,0xb000a3f0703,0x1400113f0704,0x1a00173f0705,0x1300103e0705,0x1b00173e0706,0x21001c3e0707,0x2100193d0608,0x27001d3d0609,0x2200193c0609,0x28001e3c060a,0x2a001e3b060b,0x3000213b060c]
  | 40 => #[0x2c001e3a060c,0x2e001d3a050d,0x2b001a39050d,0x30001d39050e,0x37001e360511,0x34001c350511,0x3a001f350512,0x300016340412,0x330017330413,0x2f0015320413,0x350017320414,0x320015310414,0x350016300415,0x2b000e300315,0x27000c2f0315,0x23000a2e0315,0x2a000d2e0316,0x26000b2d0316,0x2100092c0316,0x28000c2c0317,0xd00012b0217,0x2a0217,0x290217,0x290117,0x280117,0x280116,0x290016,0x290015,0x2a0015,0x2a0014,0x2b0014,0x2b0013,0x370108,0x3e0200,0x3f0200,0x70007410301,0xd000c410302,0xd000c420302,0x12000f420303,0x170012420304,0x170012430304,0x1b0015430305,0x1b0015440305,0x1f0017440306,0x230018450307,0x2a001e450408,0x2e0020450409,0x2e0020460409,0x32002146040a,0x36002246040b,0x36002247040b,0x3a002247040c,0x41002947050d,0x44002a47050e,0x48002a47050f,0x4c002b470510,0x50002b470511,0x570032470612,0x5b0032470613,0x5f0033460614,0x620033460615,0x66003a450715,0x6a003a440716,0x6a003a430716]
  | 41 => #[0x6e003a430717,0x720041420817,0x720041410817,0x720041400817,0x7000403f0817,0x6f00403e0817,0x7300463e0917,0x7100453d0917,0x6f00443c0917,0x6900423b0916,0x6800413a0916,0x6b00463a0a16,0x6600453a0a15,0x640044390a15,0x630042380a15,0x5e0040380a14,0x58003e380a13,0x56003d370a13,0x4e003a370b11,0x3f0030360b0f,0x37002c370c0d,0x280020370c0b,0x23001d380c0a,0x190014380c09,0x14000f390c08,0x390d07,0x3a0d06,0x3a0d05,0x3b0d05,0x3b0d04,0x3c0d04,0x3c0d03,0x3c0d02,0x3d0d02,0x3d0d01,0x3e0d01,0x3e0e00,0x400f00,0xa000a400f01,0xa000a410f01,0x120011410f02,0x120011420f02,0x190018420f03,0x20001e420f04,0x20001e430f04,0x260024430f05,0x260024440f05,0x2c0029440f06,0x2c0029450f06,0x32002f451007,0x380034461008,0x3e0038471009,0x43003d48100a,0x49004149100b,0x4e00454a100c,0x5400494a100d,0x5f00524c110f,0x5f00524d110f,0x6500554d1110,0x6500554e1110,0x6a00584e1111,0x6a00584f1111,0x6f005b4f1112,0x6f005b501112]
  | 42 => #[0x74005e501113,0x7b0064511214,0x810066521215,0x860069521216,0x860069531216,0x8d006e521317,0x8d006e511317,0x84006b4e1415,0x84006b4d1415,0x7e00684c1414,0x7e00684b1414,0x7900654b1413,0x7900654a1413,0x7300624a1412,0x5e005445150e,0x59004f45150d,0x4d004643150b,0x47004243150a,0x47004242150a,0x41003d421509,0x3b0038421508,0x3f1600,0x3f1601,0x600063f1602,0x1400133f1603,0x1d001c3f1604,0x2400233f1605,0x82006e471714,0x82006e481714,0x880072481715,0x880072491715,0x8800724a1715,0x8e00754a1716,0x8e00754b1716,0xb000b411601,0xb000b401601,0x401600,0x3e1600,0x3e1601,0x3d1601,0x3d1602,0x3c1602,0x3b1603,0x5c004d321512,0x630052321513,0x650054331513,0x6b0058331514,0x72005d331515,0x74005e341515,0x860069391417,0x87006b3a1417,0x88006c3b1417,0x8a006d3c1417,0x8b006e3d1417,0x7d0066411314,0x770063421313,0x720060421312,0x720060431312,0x6d005c431311,0x670059431310,0x3f003a441209,0x3a0035441208,0x340030431207,0x1a0019421103]
  | 43 => #[0x120012411102,0xa000a411101,0xa000a401101,0x401100,0x3f1100,0x3e1100,0x3e1101,0x3d1101,0x3d1102,0x3a1004,0x3a1005,0x391005,0x391006,0x381006,0x371007,0x70004371008,0x361008,0x13000e361009,0x40001351009,0x1b001535100a,0x13000e34100a,0x200019320f0c,0x2b0022320f0d,0x27001e310f0d,0x310027310f0e,0x2d0023300f0e,0x36002b300f0f,0x3300272f0f0f,0x3b002e2f0f10,0x38002c2e0f10,0x4100322e0f11,0x3e002f2d0f11,0x4300332d0e12,0x4100302c0e12,0x4800362c0e13,0x4600342b0e13,0x4d00392b0e14,0x4b00372a0e14,0x560039280c17,0x4b0031280b16,0x4e0033290b16,0x5000352a0b16,0x4900312a0b15,0x4b00332b0b15,0x4e00352c0b15,0x4900322d0b14,0x4800302e0a14,0x42002c2e0a13,0x44002e2f0a13,0x40002c300a12,0x43002e310a12,0x3c002a310a11,0x3f002c320a11,0x380028320a10,0x3b002a330a10,0x34002534090f,0x30002335090e,0x2c002036090d,0x2d002238090c,0x25001c38090b,0x2a002039090b,0x22001a39090a,0x1c00153a0809,0x1900143b0808]
  | 44 => #[0x1700123c0807,0xb00083c0806,0x900073d0805,0x3d0704,0x700053e0704,0x3e0703,0x3e0702,0x3f0700,0x3f0601,0x3f0602,0x900083f0603,0x1200103f0604,0x1900163f0605,0x11000e3e0605,0x1900153e0606,0x1700123e0506,0x1e00173e0507,0x1e00163d0508,0x24001a3d0509,0x1f00163c0509,0x25001a3c050a,0x27001a3b050b,0x2d001d3b050c,0x29001a3a050c,0x2a00183a040d,0x26001539040d,0x2c001839040e,0x2e001838040f,0x2f0018370410,0x2c0016360410,0x2a0011360311,0x26000f350311,0x2c0011350312,0x28000f340312,0x2a000f330313,0x26000d320313,0x2c0010320314,0x28000e310314,0x1c0006300215,0x1600042f0215,0xd00012e0215,0x1800042e0216,0x1200022d0216,0x500002c0216,0x2c0117,0x2b0117,0x2a0117,0x290017,0x280017,0x280016,0x31010e,0x370207,0x380206,0x390206,0x400300,0x70007400301,0x80007410401,0xe000d410402,0xe000d420402,0x130011420403,0x180015420404,0x180015430404,0x1d0018430405,0x1d0018440405]
  | 45 => #[0x21001a440406,0x23001d440506,0x270020450507,0x2c0022450508,0x300024450509,0x300024460509,0x34002646050a,0x39002746050b,0x39002747050b,0x3d002847050c,0x43002e47060d,0x47002f47060e,0x4b003047060f,0x4f0031470610,0x560037470711,0x5a0038470712,0x5e0039470713,0x620039460714,0x66003a460715,0x6a0040450815,0x6e0040440816,0x6e0040430816,0x720041430817,0x750047420917,0x750047410917,0x750047400917,0x7400463f0917,0x76004b3e0a17,0x74004a3d0a17,0x7300493c0a17,0x6d00473b0a16,0x6e004b3a0b16,0x6900493a0b15,0x670048390b15,0x650047380b15,0x600044380b14,0x5b0042380b13,0x590040370b13,0x560041370c12,0x50003d370c11,0x480037360c10,0x410033360c0f,0x39002e370d0d,0x290022370d0b,0x25001f380d0a,0x1b0016380d09,0x160012390d08,0x10000390e07,0x3a0e06,0x3a0e05,0x3b0e05,0x3b0e04,0x3c0e04,0x3c0e03,0x3c0e02,0x3d0e02,0x3d0e01,0x3e0e01,0x3f0f00,0x401000,0xa000a401001,0xa000a411001,0x120012411002,0x120012421002]
  | 46 => #[0x190018421003,0x20001f431004,0x260024441005,0x2c002a451006,0x32002f461007,0x380034471008,0x3f0039471109,0x3f0039481109,0x44003e48110a,0x44003e49110a,0x4a004249110b,0x4a00424a110b,0x4f00464a110c,0x4f00464b110c,0x55004a4b110d,0x55004a4c110d,0x5a004e4c110e,0x5a004e4d110e,0x6600574e1210,0x6600574f1210,0x6b005a4f1211,0x6b005a501211,0x71005e501212,0x71005e511212,0x760061511213,0x760061521213,0x7b0064521214,0x7b0064531214,0x810066531215,0x810066541215,0x88006c541316,0x8d006e551317,0x8d006e541317,0x8f0071541417,0x8f0071531417,0x8f0071521417,0x8a006e521416,0x8a006e511416,0x84006b501415,0x84006b4f1415,0x7e00684e1414,0x7e00684d1414,0x7900654d1413,0x7a00674c1513,0x7500634c1512,0x7500634b1512,0x6f00604a1511,0x69005c491510,0x64005848150f,0x5e005447150e,0x53004b45150c,0x41003d431509,0x3b0038431508,0x350032421507,0x2f002d421606,0x2f002d411606,0x290027411605,0x220021411604,0x220021401604,0x1b001a401603,0x130013401602,0x59005142160d,0x66005b43170f,0x6c005f431710]
  | 47 => #[0x6c005f441710,0x710063441711,0x710063451711,0x770067461712,0x7d006a461713,0x7d006a471713,0x880072521715,0x82006e511714,0x7d006a511713,0x770067501712,0x7100634f1711,0x6c005f4f1710,0x66005b4e170f,0x360033461607,0x2f002d461606,0x2f002d451606,0x290027451605,0x290027441605,0x220021441604,0x1b001a431603,0x1d0019381608,0x23001f371609,0x38003135160c,0x3c003434150d,0x44003b34150e,0x41003833150e,0x49003e33150f,0x500044331510,0x57004a331511,0x5e004f331512,0x7a0061351416,0x810066361417,0x830067371417,0x840068381417,0x89006b3d1317,0x8400683d1316,0x8500693e1316,0x87006b3f1316,0x8100683f1315,0x820069401315,0x820069411315,0x71005e431212,0x6b005a431211,0x660057441210,0x61005344120f,0x5b005044120e,0x3f0039441109,0x390035441108,0x330030431107,0x2d002a431106,0x270025431105,0x270025421105,0x20001f421104,0x3f1000,0x3e1001,0x3d1001,0x3d1002,0x3c1002,0x3c1003,0x3b1004,0x390f06,0x380f06,0x380f07,0x370f08]
  | 48 => #[0x10000c360f09,0x350f09,0x180013350f0a,0x10000b340f0a,0x1f0019340f0b,0x190013330f0b,0x25001e330f0c,0x1e0016320e0c,0x290020320e0d,0x24001c310e0d,0x2f0024310e0e,0x2b0020300e0e,0x340028300e0f,0x3000252f0e0f,0x39002c2f0e10,0x3600292e0e10,0x3e002f2e0e11,0x3b002d2d0e11,0x4600332c0d13,0x4300302b0d13,0x4b00362b0d14,0x4800332a0d14,0x4d0036290d15,0x520035280b17,0x540037290b17,0x4a002f290a16,0x4c00312a0a16,0x4e00322b0a16,0x48002e2b0a15,0x4a00302c0a15,0x4c00322d0a15,0x46002e2d0a14,0x45002c2e0914,0x41002a2f0913,0x3d0028300912,0x3f002a310912,0x3c0029320911,0x380027330910,0x380025340810,0x31002134080f,0x34002435080f,0x2d001f35080e,0x29001d36080d,0x2a001f38080c,0x23001938080b,0x2200193a070a,0x1900123a0709,0x1700113b0708,0x1500103c0707,0x700043c0706,0x500033d0705,0x3d0604,0x300023e0604,0x3e0603,0x3e0602,0x3f0600,0x3f0500,0x400500,0x80008400501,0xe000d400502,0x140012400503,0x11000e3f0504,0x1800143f0505,0x1e00183f0506]
  | 49 => #[0x1c00153f0406,0x2100183f0407,0x2100173e0408,0x26001a3e0409,0x2b001c3e040a,0x2700193d040a,0x2c001b3d040b,0x2700163d030b,0x2800153c030c,0x2d00163c030d,0x2900143b030d,0x2d00163b030e,0x2e00153a030f,0x300015390310,0x2c0013380310,0x28000d380211,0x29000c370212,0x25000b360212,0x29000c360213,0x26000b350213,0x27000b340214,0x100001340114,0x40000330114,0x110001330115,0x60000320115,0x310115,0x70000310116,0x300116,0x2f0116,0x2f0016,0x2f0017,0x2e0017,0x2d0017,0x2c0017,0x2b0017,0x2a0017,0x2a0016,0x2c0113,0x31020d,0x32020d,0x32020c,0x3a0404,0x3b0404,0x3b0403,0x3c0402,0x3d0402,0x3d0401,0x3e0401,0x3e0400,0x3f0400,0x80008410501,0xe000d410502,0xe000d420502,0x140012420503,0x190016430504,0x1e001a440505,0x23001d450506,0x24001f450606,0x290022450607,0x2e0025460608,0x320027460609,0x320027470609,0x37002947060a,0x3b002b48060b]
  | 50 => #[0x3d002f48070b,0x41003148070c,0x46003348070d,0x46003349070d,0x4a003449070e,0x4e003549070f,0x520037490710,0x59003d490811,0x5d003e490812,0x62003e490813,0x66003f490814,0x690045480914,0x6d0045480915,0x6d0045470915,0x710046470916,0x710046460916,0x79004c460a17,0x79004c450a17,0x79004c440a17,0x79004c430a17,0x79004c420a17,0x7c0051410b17,0x7c0051400b17,0x7a00503f0b17,0x74004f3e0b16,0x73004e3d0b16,0x7500523d0c16,0x7000503d0c15,0x6f004f3c0c15,0x6d004e3b0c15,0x68004c3b0c14,0x66004b3a0c14,0x6100483a0c13,0x5c0047390d12,0x560044390d11,0x510040390d10,0x49003a380d0f,0x420036380d0e,0x22001d390e09,0x1e001a3a0e08,0x12000f3a0e07,0xc000a3b0e06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f02,0x3e0f01,0x5f00524e110f,0x8d006e531317,0x8f0071511417,0x8a006e501416,0x8a006e4f1416,0x7a00674a1513,0x7500634a1512,0x750063491512,0x6f0060491511,0x6f0060481511,0x69005c481510,0x69005c471510,0x290027401605,0x2f002d401606,0x360033401607,0x3c0038401608,0x42003e411609]
  | 51 => #[0x48004341160a,0x4e004742160b,0x54004c42160c,0x54004c43160c,0x59005143160d,0x66005b45170f,0x6c005f451710,0x6c005f461710,0x710063461711,0x710063471711,0x770067471712,0x770067481712,0x7d006a481713,0x7d006a491713,0x82006e4a1714,0x8800724b1715,0x8800724c1715,0x8800724d1715,0x8e00754d1716,0x8e00754e1716,0x940078521717,0x940078531717,0x8e0075531716,0x880072531715,0x82006e521714,0x770067511712,0x710063501711,0x3c1603,0x160013391607,0x2d002837160a,0x32002d36160b,0x3b003436160c,0x40003835160d,0x3f003735150d,0x46003d35150e,0x4e004335150f,0x550048351510,0x5b004e351511,0x620052351512,0x680057351513,0x6f005b351514,0x70005d361514,0x770061361515,0x780062371515,0x7e0066371516,0x7e0065381416,0x8d006f3e1417,0x8e00703f1417,0x8d006e401317,0x88006c401316,0x88006c411316,0x88006c421316,0x820069421315,0x820069431315,0x7d0066441314,0x770063441313,0x770063451313,0x720060451312,0x71005e451212,0x6b005a451211,0x660057461210,0x4b004346120b,0x45003f45120a,0x44003e45110a]
  | 52 => #[0x3f0039451109,0x390035451108,0x330030441107,0x2d002a441106,0x20001f431104,0x120012421102,0x3e1000,0x370f07,0x360f08,0x5600392a0b17,0x5100342c0a16,0x4f00342e0a15,0x4b00322f0a14,0x4a0030300914,0x43002c300913,0x46002e310913,0x42002d320912,0x45002f330912,0x3e002b330911,0x41002d340911,0x3b0029340910,0x3e002c350910,0x3b0028350810,0x34002537080e,0x31002438080d,0x2b00213a080b,0x29001e3a070b,0x26001d3b070a,0x1f00183b0709,0x1d00173c0708,0x1c00163d0707,0x1300103d0706,0x3f0501,0x3f0502,0x800063f0503,0xf000c3e0505,0x15000f3e0406,0x1b00143e0407,0x1b00123d0408,0x2100163d0409,0x1c00123c0409,0x2200153c040a,0x2300153b040b,0x1e000f3b030b,0x2400123b030c,0x1f000f3a030c,0x2500123a030d,0x20000f39030d,0x26001139030e,0x27001138030f,0x290011370310,0x24000f360310,0x1f0009360211,0x1a0007350211,0x200009350212,0x1c0007340212,0x1d0007330213,0x1f0007320214,0x310114,0x300115,0x2f0115,0x2e0116,0x2d0116,0x2d0016]
  | 53 => #[0x1e001a430505,0x24001f440606,0x2e0025450608,0x37002946060a,0x3b002b47060b,0x3d002f47070b,0x41003147070c,0x46003347070d,0x4a003447070e,0x4e003547070f,0x4e003548070f,0x520037480710,0x520037470710,0x59003d470811,0x5d003e470812,0x62003e470813,0x66003f460814,0x690045460914,0x6d0045460915,0x6d0045450915,0x710046440916,0x710046430916,0x79004c410a17,0x79004c400a17,0x77004c3f0a17,0x7900503e0b17,0x77004f3d0b17,0x76004e3c0b17,0x6f004c3b0b16,0x71004f3a0c16,0x6b004d3a0c15,0x6a004c390c15,0x68004a380c15,0x630048380c14,0x5d0045380c13,0x5b0044370c13,0x580044370d12,0x520040370d11,0x4c003c370d10,0x4a003a360d10,0x460038370d0f,0x400033370d0e,0x2b0024370e0b,0x270021380e0a,0x1d0018380e09,0x180014390e08,0x3a0f05,0x3b0f04,0x3c0f02,0x3d0f01,0x3e0f00,0x270025441105,0x2d002a451106,0x330030461107,0x390035461108,0x390035471108,0x45003f49120a,0x4b004349120b,0x4b00434a120b,0x5000484a120c,0x5000484b120c,0x56004c4b120d,0x56004c4c120d,0x5b00504c120e]
  | 54 => #[0x5b00504d120e,0x6100534d120f,0x720060511312,0x770063511313,0x770063521313,0x7d0066521314,0x7d0066531314,0x820069531315,0x820069541315,0x8f0071551417,0x8b0070511516,0x85006d501515,0x85006d4f1515,0x80006a4e1514,0x80006a4d1514,0x7a00674d1513,0x54004c45160c,0x42003e431609,0x3c0038431608,0x3c0038421608,0x360033421607,0x43003e401709,0x49004340170a,0x4f004840170b,0x54004d41170c,0x5a005241170d,0x5a005242170d,0x60005642170e,0x66005b42170f,0x1b0018381508,0x22001e371509,0x28002336150a,0x2e002835150b,0x37003035150c,0x33002c34150c,0x630052331413,0x6a0056331414,0x70005b331415,0x72005c341415,0x780060341416,0x820066381317,0x840067391317,0x8500683a1317,0x8700693b1317,0x88006a3c1317,0x7f00653f1215,0x810066401215,0x810066411215,0x7b0064411214,0x760061421213,0x650055441110,0x5f005244110f,0x5a004e44110e,0x380034441008,0x32002f431007,0x2c002a431006,0x260024431005,0x260024421005,0x20001f421004,0x390e06,0x380e06,0x380e07,0x370e08,0xc0008360e09]
  | 55 => #[0x350e09,0x160010350e0a,0xb0007340e0a,0x1d0016340e0b,0x160010330e0b,0x23001b330e0c,0x2c0021310d0e,0x28001e300d0e,0x310025300d0f,0x2e00222f0d0f,0x3700292f0d10,0x3300262e0d10,0x3c002c2e0d11,0x39002a2d0d11,0x4100302d0d12,0x3e002d2c0d12,0x43002f2c0c13,0x40002d2b0c13,0x4800322b0c14,0x4500302a0c14,0x4a0033290c15,0x4e0031280a17,0x500032290a17,0x45002a290916,0x48002c2a0916,0x4a002e2b0916,0x44002a2b0915,0x46002c2c0915,0x49002e2d0915,0x42002a2d0914,0x4100272e0814,0x3d00262f0813,0x390024300812,0x3c0026310812,0x380024320811,0x30001e330710,0x340021340710,0x2d001d34070f,0x31002035070f,0x29001b35070e,0x2d001e36070e,0x26001936070d,0x1f001538070b,0x1f00153a060a,0x16000e3a0609,0x14000d3b0608,0x12000d3c0607,0x3c0606,0x3c0506,0x3d0505,0x3d0504,0x3e0504,0x3e0503,0x3e0502,0x400400,0x80007400401,0xe000d400402,0x130011400403,0xf000c3f0404,0x14000f3f0305,0x1900123f0306,0x1e00143f0307,0x1e00133e0308,0x2300153e0309]
  | 56 => #[0x2700173e030a,0x2300143d030a,0x22000f3d020b,0x22000e3c020c,0x26000f3c020d,0x22000d3b020d,0x26000e3b020e,0x27000e3a020f,0x180004390110,0x120002380110,0x180004380111,0x170003370112,0x100002360112,0x170003360113,0x100002350113,0x340014,0x330014,0x330015,0x320015,0x310015,0x310016,0x300016,0x2a0116,0x2c0212,0x2d0212,0x34040b,0x390506,0x390505,0x3a0505,0x3a0504,0x3b0504,0x3b0503,0x3c0502,0x3d0502,0x3d0501,0x3e0501,0x3e0500,0x400600,0x80008410601,0xf000e410602,0xf000e420602,0x150013420603,0x1a0017430604,0x20001d440705,0x250021450706,0x2a0024450707,0x2f0027460708,0x34002a460709,0x34002a470709,0x38002d47070a,0x3f003248080b,0x43003448080c,0x48003648080d,0x48003649080d,0x4c003849080e,0x51003a49080f,0x55003b490810,0x57003f490910,0x5c0041490911,0x600042490912,0x640044490913,0x690045490914,0x6b0049490a14,0x6b0049480a14]
  | 57 => #[0x70004a480a15,0x70004a470a15,0x74004b470a16,0x74004b460a16,0x7c0051460b17,0x7c0051450b17,0x7c0051440b17,0x7c0051430b17,0x7c0051420b17,0x7e0056410c17,0x7e0056400c17,0x7d00553f0c17,0x7700533e0c16,0x7800563d0d16,0x7300543d0d15,0x7100533c0d15,0x6f00523b0d15,0x6a004f3b0d14,0x69004e3a0d14,0x63004b3a0d13,0x5e004a390e12,0x580046390e11,0x530043390e10,0x4a003d380e0f,0x440038380e0e,0x24001f390f09,0x1f001b3a0f08,0x1400113a0f07,0x3a0f06,0xe000c3b0f06,0x3b1005,0x3c1004,0x6100534e120f,0x8b00704f1516,0x85006d4e1515,0x80006a4c1514,0x7a00674b1513,0x4e004743160b,0x48004343160a,0x48004342160a,0x42003e421609,0x3c0038411608,0x360033411607,0x43003e411709,0x49004341170a,0x4f004842170b,0x54004d42170c,0x54004d43170c,0x5a005243170d,0x60005644170e,0x66005b44170f,0x140012391507,0x2c002737150a,0x31002b36150b,0x3a003336150c,0x670055351413,0x6d0059351414,0x6f005b361414,0x75005f361415,0x770060371415,0x7d0064371416,0x8b006c3e1317,0x8c006d3f1317,0x810066421215]
  | 58 => #[0x810066431215,0x7b0064441214,0x760061441213,0x760061451213,0x650055461110,0x4a004246110b,0x380034451008,0x32002f441007,0x2c002a441006,0x3a0f04,0x390f05,0x370e07,0x360e08,0x5300342a0a17,0x4d002f2c0916,0x4b00302e0915,0x47002e2f0914,0x4300292f0814,0x46002b300814,0x3f0028300813,0x42002a310813,0x3f0028320812,0x41002a330812,0x3b0027330811,0x3e0029340811,0x370023350710,0x34002236070f,0x26001a3a060b,0x24001a3b060a,0x1d00143b0609,0x1b00143c0608,0x1a00143d0607,0x11000d3d0606,0xe000a3d0506,0x3f0401,0x3f0402,0x500043f0403,0x800043e0305,0x12000b3e0306,0x1800103e0307,0x17000e3d0308,0x1d00113d0309,0x17000d3c0309,0x1e00103c030a,0x1700083b020b,0x1d000b3b020c,0x1600083a020c,0x1d000a3a020d,0x17000739020d,0x1d000a39020e,0x1e000938020f,0x60000370110,0x360110,0x40000360111,0x350111,0x30000350112,0x340112,0x330113,0x320014,0x310014,0x300015,0x2f0015,0x2e0016,0x80008400601]
  | 59 => #[0x20001d430705,0x250021440706,0x2f0027450708,0x38002d46070a,0x3f003247080b,0x43003447080c,0x48003647080d,0x4c003847080e,0x51003a47080f,0x51003a48080f,0x55003b480810,0x57003f470910,0x57003f480910,0x5c0041470911,0x600042470912,0x640044470913,0x6b0049460a14,0x70004a460a15,0x70004a450a15,0x74004b440a16,0x74004b430a16,0x7c00543e0c17,0x7a00533d0c17,0x7900533c0c17,0x7200503b0c16,0x7300533a0d16,0x6e00513a0d15,0x6c004f390d15,0x6b004e380d15,0x65004b380d14,0x600049380d13,0x5e0047370d13,0x5a0047370e12,0x540043370e11,0x4e003f370e10,0x4c003d360e10,0x48003a370e0f,0x2d0026370f0b,0x280022380f0a,0x1f001a380f09,0x190015390f08,0x80005390f07,0x21001f431204,0x270025441205,0x2e002b451206,0x340030461207,0x3a0035461208,0x3a0035471208,0x3f003a471209,0x3f003a481209,0x45003f48120a,0x5100494a130c,0x5100494b130c,0x57004d4b130d,0x57004d4c130d,0x5c00514c130e,0x5c00514d130e,0x6200554d130f,0x6700594e1310,0x6700594f1310,0x6d005c4f1311,0x6d005c501311,0x720060501312,0x790065521413]
  | 60 => #[0x7e0068521414,0x7e0068531414,0x84006b531415,0x84006b541415,0x8a006e541416,0x910073541517,0x8b0070521516,0x7b00694d1613,0x7b00694c1613,0x7600654c1612,0x7600654b1612,0x7000614a1611,0x6a005d491610,0x65005948160f,0x5f005547160e,0x1b001b401703,0x140013401702,0x3f1701,0x700063f1702,0x1400133f1703,0x1d001c3f1704,0x2500233f1705,0x2c002a3f1706,0x3300303f1707,0x3a00363f1708,0x40003c3f1709,0x5d004d331412,0x810065371317,0x8300673e1216,0x8500683f1216,0x6f005b431112,0x6a0058431111,0x49004144100b,0x43003d44100a,0x3e0038441009,0x1a0013340d0b,0x12000c330d0b,0x210019330d0c,0x1b0013320d0c,0x27001d320d0d,0x220019310d0d,0x3000232e0c10,0x3900292e0c11,0x3600262d0c11,0x3e002c2d0c12,0x3b002a2c0c12,0x46002f290b15,0x4a002c280917,0x4c002e290917,0x3f00252b0815,0x4200272c0815,0x4400292d0815,0x3e00252d0814,0x3800212f0713,0x34001f300712,0x380021310712,0x340020320711,0x29001a36060e,0x22001536060d,0x1c001138060b,0x1000093b0508,0xe00093c0507,0x3e0402,0xd000c400302]
  | 61 => #[0x12000f400303,0xd000a3f0304,0x19000d3e0208,0x1e000f3e0209,0x2200103e020a,0x1d000d3d020a,0x1b00063c010d,0x1500043b010d,0x1a00063b010e,0x1900053a010f,0x370012,0x360012,0x360013,0x350013,0x2a0216,0x34050a,0x35050a,0x350509,0x360509,0x360508,0x370508,0x370607,0x380606,0x390606,0x390605,0x3a0605,0x3a0604,0x3b0604,0x3b0603,0x3c0602,0x3d0602,0x3d0601,0x3e0701,0x3e0700,0x400700,0x90008410701,0xf000f410702,0xf000f420702,0x150014420703,0x1b0019430704,0x21001e440805,0x260022450806,0x2c0026450807,0x310029460808,0x35002d460809,0x35002d470809,0x3a002f47080a,0x3c003247090a,0x40003548090b,0x45003748090c,0x4a003a48090d,0x4a003a49090d,0x4e003c49090e,0x53003e49090f,0x590043490a10,0x5e0045490a11,0x620047490a12,0x670048490a13,0x6e004e490b14,0x6e004e480b14,0x73004f480b15,0x73004f470b15,0x770050470b16,0x770050460b16]
  | 62 => #[0x7e0056460c17,0x7e0056450c17,0x7e0056440c17,0x7e0056430c17,0x7e0056420c17,0x81005a410d17,0x81005a400d17,0x8000593f0d17,0x7900573e0d16,0x7a00593d0e16,0x7500573d0e15,0x7300563c0e15,0x7200553b0e15,0x6c00533b0e14,0x6b00513a0e14,0x65004e3a0e13,0x60004c390f12,0x5a0049390f11,0x540045390f10,0x4c003f380f0f,0x46003a380f0e,0x35002e39100b,0x2e002839100a,0x250020391009,0x21001d3a1008,0x1600123a1007,0x3a1006,0x10000e3b1006,0x3c1104,0x3c1103,0x130012421202,0x40003b471309,0x40003b481309,0x46004048130a,0x46004049130a,0x4b004449130b,0x4b00444a130b,0x6200554e130f,0x6e005e501411,0x730062511412,0x84006b551415,0x8a006e551416,0x910073551517,0x910073561517,0x8b0070531516,0x85006d511515,0x81006c4f1614,0x7b00694e1613,0x7600654d1612,0x7000614b1611,0x6a005d4a1610,0x65005949160f,0x5f005548160e,0x59005147160d,0x30002e421706,0x290028421705,0x290028411705,0x220021411704,0x1b001b411703,0x8e0075521716,0x5900514d160d,0x54004c4c160c,0x4e00474b160b,0x4800434a160a]
  | 63 => #[0x42003e491609,0x3c0038481608,0x360033471607,0x4f0043331410,0x560048331411,0x78005f351316,0x800063361317,0x8600673c1217,0x8800683d1217,0x8200663d1216,0x7a0061411114,0x74005e421113,0x6f005b421112,0x59004c44100e,0x2c0029430f06,0xc0008380d08,0x370d08,0x70003360d09,0x13000d350d0a,0x29001e310c0e,0x25001a300c0e,0x2f0022300c0f,0x2b001f2f0c0f,0x3400262f0c10,0x3f002b2c0b13,0x3d00292b0b13,0x44002e2b0b14,0x42002c2a0b14,0x47002d280a16,0x4600292b0816,0x4000242d0715,0x3900202d0714,0x3c00222e0714,0x3b0023300713,0x2c0019330610,0x30001c340610,0x28001834060f,0x2c001b35060f,0x25001635060e,0x17000c38050b,0x1d001239050b,0x14000b39050a,0x1b00113a050a,0x11000a3a0509,0x3c0406,0x3d0405,0x3d0404,0x3e0404,0x3e0403,0x3f0301,0x170012400304,0x190010400205,0x16000d3f0206,0x1b000f3f0207,0x1f00103f0208,0x2300113f0209,0x1a00083e010a,0x1e00083e010b,0x1800063d010b,0x1c00073d010c,0x2000083d010d,0x1f00073c010e,0x1e00063b010f,0x3b000f]
  | 64 => #[0x3a0010,0x390011,0x380012,0x370013,0x360014,0x350014,0x340015,0x320016,0x300017,0x2f0117,0x2e0117,0x2d0117,0x1500032c0217,0x2b0216,0x1c00072b0316,0x1100032b0315,0x2d0411,0x2e0411,0x34060a,0x35060a,0x350609,0x360609,0x360608,0x370608,0x3a0704,0x3b0703,0x3d0701,0x10000f420802,0x160015430803,0x1c001a430804,0x1c001a440804,0x37002f470909,0x3c003248090a,0x45003749090c,0x4b003d490a0d,0x50003f490a0e,0x50003f4a0a0e,0x5500414a0a0f,0x5900434a0a10,0x5e00454a0a11,0x6200474a0a12,0x65004a4a0b12,0x69004c4a0b13,0x6e004e4a0b14,0x73004f4a0b15,0x73004f490b15,0x750053490c15,0x7a0055490c16,0x7a0055480c16,0x7a0055470c16,0x7e0056470c17,0x81005a450d17,0x81005a440d17,0x81005a430d17,0x81005a420d17,0x83005e410e17,0x83005e400e17,0x7e005c400e16,0x7d005b3f0e16,0x7b005a3e0e16,0x7600583e0e15,0x6e00543c0e14,0x7000573c0f14,0x6b00543c0f13]
  | 65 => #[0x6900533b0f13,0x6300503b0f12,0x62004e3a0f12,0x5c004b3a0f11,0x5600473a0f10,0x4e0041390f0f,0x50004339100f,0x4a003e39100e,0x43003939100d,0x31002b3a100a,0x2a00253a1009,0x1e001a3b1107,0x11000f3b1106,0x3b1105,0xc000a3c1105,0x3d1103,0x790065531413,0x8700704f1615,0x81006c4e1614,0x30002e411706,0x220021401704,0x360033401707,0x3c0039401708,0x4f004841170b,0x60005643170e,0x82006e491714,0x7d006a521713,0x5f00554e160e,0x4b004134150f,0x520046341510,0x510045341410,0x58004a341411,0x5f004f341412,0x650054341413,0x6c0058341414,0x73005d351415,0x7b0063361416,0x790060361316,0x7b0061371316,0x8900693e1217,0x860069401216,0x7b0064421214,0x7a0061421114,0x7a0061431114,0x74005e431113,0x6f005b441112,0x6a0058441111,0x650055451110,0x5f005245110f,0x49004145100b,0x43003d45100a,0x3e0038451009,0x30000340d0a,0x48002a2c0816,0x3f00242f0714,0x3e0025310713,0x3a0024320712,0x370022330711,0x33001f350610,0x30001e36060f,0x1900113b0509,0x1800113c0508,0xa00063d0406,0x11000b3f0205]
  | 66 => #[0x1400053d010a,0x1700053c010c,0x1400033a010e,0x3a000f,0x390010,0x380010,0x380011,0x1600042a0316,0x160015420803,0x2d0027450907,0x37002f460909,0x550041490a0f,0x65004a490b12,0x69004c490b13,0x750053480c15,0x7a0055460c16,0x82005d3f0e17,0x6e00563b0f14,0x6d00543a0f14,0x6700513a0f13,0x4e004138100f,0x47003c38100e,0x1700143a1107,0x3a1106,0x2e002b461206,0x670059501310,0x8b0070501516,0x7600654a1612,0x700061491611,0x6a005d481610,0x65005947160f,0x59005145160d,0x290028401705,0x30002e401706,0x82006e4b1714,0x8e00754f1716,0x7b0069521613,0x6a005d501610,0xc000a3a1506,0x260022381509,0x41003936150d,0x45003c35140e,0x4c004135140f,0x530047351410,0x5a004c351411,0x600051351412,0x7c0063381316,0x8a006a3f1217,0x8c006b401217,0x860069411216,0x860069421216,0x7a0061441114,0x74005e441113,0x74005e451113,0x6f005b451112,0x6a0058451111,0x49004146100b,0x390e05,0x350d09,0x47002b2e0815,0x410026300714,0x3d0026330712,0x3a0025340711,0x24001639050c]
  | 67 => #[0x2200163a050b,0x2100163b050a,0x1700113d0507,0xc00093e0405,0x3f0302,0x3f0303,0xd00063e0206,0x14000a3e0207,0x18000b3d0209,0x1100043c010b,0xf00023b010c,0xc00013a010d,0x12000339010f,0x39000f,0x370010,0x370011,0x350012,0x340013,0x370507,0x380506,0x260022440806,0x40003547090b,0x4e003c48090e,0x53003e48090f,0x590043480a10,0x5e0045480a11,0x620047480a12,0x670048480a13,0x6e004e470b14,0x73004f460b15,0x770050450b16,0x7e00583e0d17,0x7d00583d0d17,0x7600553c0d16,0x7700573b0e16,0x7000543a0e15,0x690050390e14,0x64004d390e13,0x62004b380e13,0x5c0048380e12,0x580047380f11,0x520043380f10,0x4a003d370f0f,0x2a002438100a,0x1b0017391008,0x1a0019431103,0x21001f441204,0x270025451205,0x4b00434b120b,0x5000484c120c,0x57004d4d130d,0x760065491612,0x700061481611,0x6a005d471610,0x5f005545160e,0x360033411707,0x3c0039411708,0x49004342170a,0x4f004843170b,0x5a005244170d,0x60005645170e,0x66005b46170f,0x6c005f471710,0x710063481711]
  | 68 => #[0x770067491712,0x7d006a4a1713,0x82006e4c1714,0x8800724e1715,0x8e0075501716,0x940078541717,0x8e0075541716,0x880072541715,0x82006e531714,0x3b1505,0x21001e391508,0x35002f37150b,0x3d003637150c,0x49003f36150e,0x48003e36140e,0x4f004436140f,0x550049361410,0x5c004e361411,0x620052361412,0x690057361413,0x71005c371414,0x780061381415,0x7e0064391316,0x7f00653a1316,0x8c006b411217,0x860069431216,0x810066441215,0x810066451215,0x7b0064451214,0x7a0061451114,0x74005e461113,0x6f005b461112,0x6a0058461111,0x6a0058471111,0x5f005247110f,0x54004947100d,0x4e004547100c,0x43003d46100a,0x3e0038461009,0x3a0e04,0x360d08,0x2e001f39060d,0x3e0205,0x1200083d0208,0x1000063c0209,0x900013c010a,0x200003b010b,0x3a010c,0x39010d,0xa000139010e,0x8000038010f,0x38000f,0x360010,0x360011,0x350011,0x340012,0x330013,0x3c0603,0x90008400701,0x21001e430805,0x310029450808,0x3a002f46080a,0x3c003246090a,0x45003747090c]
  | 69 => #[0x4a003a47090d,0x4e003c47090e,0x5e0045470a11,0x620047470a12,0x670048470a13,0x6e004e460b14,0x73004f450b15,0x770050440b16,0x770050430b16,0x7b00573c0d17,0x7500543b0d16,0x7500563a0e16,0x6e0053390e15,0x6d0051380e15,0x67004f380e14,0x60004a370e13,0x560045370f11,0x500041370f10,0x2e002837100b,0x20001b381009,0xb0008391007]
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
  k < 4437 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4416 : ∀ i : Fin 21, validPacked (4416+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4437) : validPacked i := by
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
  have hh := validCert_4416 ⟨i-4416,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨192,32,90,6⟩
def refs0 : Array ℕ := #[0xc000b000a0009000900080008000700070006000500040003000200010000,0x1a001a00190019001800170016001500140013001200110010000f000e000d,0x26002500250025002400230023002200210020001f001e001e001d001c001b,0x2a002a002a0029002900290029002900290029002800280027002700270026,0x3100300030002f002e002e002d002d002c002c002c002c002b002b002b002b,0x3a003900390038003800370036003500350034003300330032003200310031,0x4300430042004200410040003f003e003d003d003c003c003b003b003a003a,0x50004f004e004e004d004d004c004b004a0049004900480047004600450044,0x59005900580057005700560056005500540053005200520051005100500050,0x64006400630062006100610060005f005e005e005d005d005c005c005b005a,0x6f006e006e006e006d006d006c006b006a006a006900680068006700660065,0x7500750075007500740074007400730073007200710071007000700070006f,0x79007800780078007800780077007700770077007700770076007600760076,0x80007f007f007e007e007e007d007c007c007b007b007b007a007a007a007a,0x8a008a00890089008800870086008600850085008400840083008200810081,0x97009600950095009400940093009200910090008f008e008d008c008b008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb100b100b000b000af00ae00ad00ad00ac00ab00aa00aa00a900a900a800a7,0xb700b700b600b600b500b500b500b400b400b400b300b300b300b200b200b1,0xbd00bc00bc00bc00bb00bb00bb00ba00ba00ba00b900b900b900b800b800b7,0xc500c400c300c300c300c200c100c000c000bf00bf00bf00be00be00be00bd,0xcd00cc00cc00cb00cb00ca00c900c900c900c800c800c800c700c600c600c5,0xd400d400d300d300d200d200d100d100d000d000cf00cf00ce00ce00cd00cd,0xe000df00de00dd00dc00dc00db00da00da00d900d800d700d700d600d500d5,0xeb00eb00ea00e900e800e700e700e600e600e500e400e300e200e100e000e0,0xfb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee00ed00ec,0x10501050104010401030103010201010101010000ff00ff00fe00fd00fc00fb,0x109010901080108010801080108010801080108010701070107010601060105,0x10f010e010d010c010b010b010a010a01090109010901090109010901090109,0x11901180118011701160115011401140114011301130112011101100110010f,0x12701270126012501240123012201210120011f011e011d011c011b011a0119,0x131013101300130012f012f012e012d012c012b012b012a012a012901280128,0x13a013a01390138013801370137013601360135013401340133013301320131,0x1440144014301430142014201410140013f013f013e013e013d013c013b013b,0x14f014f014f014e014d014c014b014a014a0149014801470147014601460145,0x157015701570156015601560156015501550154015301530152015201510150,0x15c015b015b015b015b015a0159015901590159015901590158015801580157,0x165016401630162016101610160015f015f015e015d015d015c015c015c015c,0x1740173017201710170016f016e016d016c016b016a01690168016701660165,0x1840183018201810180017f017e017d017c017b017a01790178017701760175,0x18f018f018e018d018d018c018b018a018a0189018801870186018601850184,0x19a019a01990199019801980197019601950195019401930192019201910190,0x1a001a001a001a0019f019e019e019d019d019d019c019c019c019b019b019a,0x1a901a801a801a701a601a601a501a501a501a401a301a301a201a201a201a1,0x1af01ae01ae01ad01ad01ad01ac01ac01ac01ab01ab01aa01aa01aa01a901a9,0x1b801b701b701b601b601b601b501b501b501b401b301b301b201b101b101b0,0x1c101c001bf01bf01be01be01bd01bc01bb01bb01ba01ba01b901b901b801b8,0x1cb01cb01ca01c901c801c701c701c601c601c501c401c301c201c2]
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

def localPhase1 : Phase := ⟨192,32,96,12⟩
def refs1 : Array ℕ := #[0x1d501d401d301d201d201d10008000700070006000501d001cf01ce01cd01cc,0x1a001a0019001901db01da01d901d801d701d6001200110010000f000e000d,0x1e101e0002500250024002300230022002201df01de01dd01dd01dc001c001b,0x2b002b002b01e201e201e200290029002900290028002800280028002801e1,0x3100300030003001e401e401e3002d002c002c002c002c002b002b002b002b,0x3a003900390038003801e901e801e701e701e601e500330032003200310031,0x430043004200420041004001ed01ec01eb01eb01ea01ea003b003b003a003a,0x50004f004e004e004d004d004c01f201f101f001f001ef01ee004600450044,0x590059005800570057005600560055005501f401f300520051005100500050,0x640064006300620061006101f701f601f5005e005d005d005c005c005b005a,0x6f01f801f8006e006d006d006c006b006a006a006900680068006700660065,0x7500750075007500740074007400730073007200710071007000700070006f,0x790078007800780078007801f901f901f90077007700770076007600760076,0x80007f007f007e007e007e007d007c007c007b007b007b007a007a007a007a,0x1fb01fb01fa01fa008700870086008600850085008400840083008200810081,0x97009600950095009400940093009200910090008f008e008d008c008b01fc,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb100b100b000b000af00ae00ad00ad00ac00ab00aa00aa00a900a900a800a7,0xb700b700b600b600b500b500b500b400b400b400b300b300b300b200b200b1,0xbd00bc00bc00bc00bb00bb00bb00ba00ba00ba00b900b900b900b800b800b7,0x20402030202020202020201020001ff01ff01fe01fe01fe01fd00be00be00bd,0xcd00cc00cc00cb00cb00cb0208020802080207020702070206020502050204,0x20a020a020900d300d200d200d100d100d000d000cf00cf00ce00ce00cd00cd,0xe000df00de00dd02120212021102100210020f020e020d020d020c020b020b,0x2180218021702160215021402140213021300e500e400e300e200e100e000e0,0x2220221022000f800f700f600f500f400f3021f021e021d021c021b021a0219,0x22b010501040104022a022a0229022802280227022602260225022402230222,0x109010901090109010901090109010901090109022c022c022c010b010b022b,0x10f010e010d010d022f022f022e022e022d022d022d022d022d022d022d0109,0x237011801180117011702360235023502350234023402330232023102310230,0x245024502440243024202410240023f023e023d023c023b023a023902380237,0x24e024e024d024d024c024c012e024b024a0249024902480248024702460246,0x2570257025602550255025402540253025302520251025102500250024f024e,0x261026102600260025f025f025e025d025c025c025b025b025a025902580258,0x26b026b026b026a02690268014c026702670266026502640264026302630262,0x2750274027402730273027302730272027202710270026f026e026e026d026c,0x2790278027802780278015b0277027702770277027702770276027602760275,0x28202810280027f027e027e027d027c027c027b027a027a0279027902790279,0x29202910290028f028e028d028c028b028a0289028802870286028502840283,0x2a202a102a0029f029e029d029c029b029a0299029802970296029502940293,0x2ac02ac02ab02aa02aa02a902a902a802a802a702a602a502a402a402a302a2,0x19a019a019901990198019801970196019501950194019402af02af02ae02ad,0x2b102b102b102b102b0019e019e019d019d019d019c019c019c019b019b019a,0x2b501a801a801a701a701a702b402b402b402b301a301a301a201a201a202b2,0x2b902b802b802b702b701ad01ac01ac01ac01ab01ab02b602b602b602b502b5,0x1b801b701b701b601b601b602bc02bc02bc02bb02ba02ba01b201b101b101b1,0x1c101c102c102c102c002c002bf01bc01bb01bb01ba01ba02be02be02bd02bd,0x1cc000001cb01cb01ca01ca02c402c302c302c202c201c501c401c301c201c2]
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

def localPhase2 : Phase := ⟨224,32,90,6⟩
def refs2 : Array ℕ := #[0xc000b000a0009000900080008000700070006000500040003000200010000,0x1b001a02c500190018001700160016001400140012001200100010000e000e,0x25002500250025002400230023002200200020001f001f001e001d001c001b,0x2c602c602c602c6002a002a002a002a002a002a002800280027002700270025,0x3202c902c902c802c802c802c702c702c7002d002d002d002d002c002c002c,0x2d302d202d102d002d002cf02ce02cd02cd02cc02cc02cc02cb02cb02ca02ca,0x2de02de02dd02dc02db02db02da02da02d902d802d702d602d502d502d402d4,0x50004f004e004e004d004d004c004b004b02e102e10048004802e002df0045,0x2e502e502e402e302e302e202e2005500540053005200520051005100500050,0x2ef02ef02ee02ed02ec02ec02eb02eb02ea02e902e802e802e702e702e602e6,0x2fa02f902f802f802f702f702f702f602f602f502f402f302f302f202f102f0,0x7700770077007700760076007600750075007502fd02fd02fd02fc02fc02fb,0x3010300030003000300030002ff02ff02ff02fe02fe02fe02fe02fe02fe0077,0x80007f0304007e007e0303007c007c007c0302030203020079007900790301,0x8a008a00890089008800870086008600850085008400840082008200810080,0x97009603060095030500940093009200910090008f008e008d008c008b008b,0xa500a5030800a200a200a000a0009e009e0307009c009b009a009900980097,0x30f030f030e030e030d030d030c030c030b030b030a030a0309030900a700a7,0x31503150315031503140313031303120312031203110311031103100310030f,0xc000bf00bf00bf00be00be00be00bd00bd00bd031803180318031703170316,0x31f031e031d031d031d031c031b031a031a031a03190319031900c100c100c0,0x32703260326032503250324032303220322032103210321032003200320031f,0x32f032f032e032e032d032c032b032b032a032a032903290328032803270327,0xe000df00de00dd00dc033400db00da033300d800d803320332033100d50330,0x33900eb033800e900e8033700e7033600e600e500e400e300e200e1033500e0,0xfb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee00ed00ec,0x10501050104010401030103010201010101010000ff00ff00fe00fd00fc00fb,0x109010901080108010801080108010801080108010701070107010601060105,0x111033d033d033c033b033b033a033a033a010a010a010a010a010a01090109,0x11a034603450344034303430342034203410340033f033f033e033e033e0111,0x350034f034e0126034d034c034b034b034a034a034903490348034803470347,0x13101310130013003550355012e012d012d0354012b03530353035203510351,0x35a035a03590358035803570137013601360356035503550130013001310131,0x36503650364036403630363036203610360035f035e035e035d035d035c035b,0x36f036e036e0150036d036d036c036b036b036b036a036a0369036803670366,0x37303730373037303720372037201570157015703710371037103700370036f,0x379037803780377037703760375037503750375037403740374037403740373,0x165016401630162016101610160015f015f015e015d015d015c015c03790379,0x1740173017201710170016f016e016d016c016b016a01690168016701660165,0x1840183018201810180017f017e017d017c017b017a01790178017701760175,0x37d037d018e037c037c018c037b018a018a0189018801870186037a01850184,0x3870386038503840383038303820382038103810380037f037e037e01900190,0x38d038d038c038c038b038b038b038a038a038a038903890389038803880386,0x3940393039301aa039203920391039103910390038f038f038e038e038e038d,0x39a039903990399039803980397039703970396039603950395039503940394,0x3a303a203a203a103a103a103a003a0039f039e039e039e039d039c039c039b,0x3ac03ab03aa03aa03a903a903a803a803a703a703a603a603a503a503a403a3,0x3b301cb03b201ca03b101c801c703b001c603af01c401c403ae03ad03ad]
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

def localPhase3 : Phase := ⟨224,32,96,12⟩
def refs3 : Array ℕ := #[0x1d501d401d301d201d201d10008000700070006000501d001cf01ce01cd01cc,0x1b001a02c5001901db01da01d901d901d701d70012001200100010000e000e,0x1e001e000250025002400230023002201df01df01de01de01dd01dc001c001b,0x2c002c002c002c002b002b002a002a002a002a0028002800280028002801e0,0x3202c902c903b503b503b503b402c702c7002d002d002d002d002c002c002c,0x2d302d202d102d002d003b903b803b703b703b603b602cc02cb02cb02ca02ca,0x2de02de02dd02dc02db02db03be03be03bd03bc03bb03ba02d502d502d402d4,0x50004f004e004e004d004d004c01f201f203bf03bf01ef01ef02e002df0045,0x2e502e502e402e302e302e202e20055005501f401f300520051005100500050,0x2ef02ef02ee02ed02ec02ec03c103c103c002e902e802e802e702e702e602e6,0x2fa02fa03c202f802f702f702f702f602f602f502f402f302f302f202f102f0,0x7700770077007700760076007600750075007502fd02fd02fd02fc02fc02fb,0x3010300030003000300030003c303c303c302fe02fe02fe02fe02fe02fe0077,0x80007f0304007e007e0303007c007c007c0302030203020079007900790301,0x1fb01fb01fa01fa008700870086008600850085008400840082008200810080,0x97009603060095030500940093009200910090008f008e008d008c008b01fc,0xa500a5030800a200a200a000a0009e009e0307009c009b009a009900980097,0x30f030f030e030e030d030d030c030c030b030b030a030a0309030900a700a7,0x31503150315031503140313031303120312031203110311031103100310030f,0xc000bf00bf00bf00be00be00be00bd00bd00bd031803180318031703170316,0x3ca03c903c803c803c803c703c603c503c503c503c403c403c400c100c100c0,0x3270326032603250325032503ce03cd03cd03cc03cc03cc03cb03cb03cb03ca,0x3d003d003cf032e032d032c032b032b032a032a032903290328032803270327,0xe000df00de00dd021203d50211021003d4020e020e03d303d303d2020b03d1,0x3d9021803d80216021503d7021403d6021300e500e400e300e200e1033500e0,0x2220221022000f800f700f600f500f400f3021f021e021d021c021b021a0219,0x22b010501040104022a022a0229022802280227022602260225022402230222,0x109010901090109010901090109010901090109022c022c022c010b010b022b,0x111033d033d033d010e010e03da03da03da022e022e022e022e022e022d0109,0x23803460345034403e003e003df03df03de03dd03dc03dc03db03db03db0232,0x3e903e803e7024403e6034d03e503e503e403e403e303e303e203e203e103e1,0x24e024e024d024d03ee03ee012e024b024b03ed024903ec03ec03eb03ea03ea,0x3f303f303f203f103f103f002540253025303ef03ee03ee024d024d024e024e,0x3fe03fe03fd03fd03fc03fc03fb03fa03f903f803f703f703f603f603f503f4,0x40804070407026c0406040604050404040404040403040304020401040003ff,0x277015901590159015801580158027402740274040b040a040a040904090408,0x410040f040f040e040e0377040d040d040d040d040c040c040c040c040c0277,0x28202810280027f027e027e027d027c027c027b027a027a0279027904100410,0x29202910290028f028e028d028c028b028a0289028802870286028502840283,0x2a202a102a0029f029e029d029c029b029a0299029802970296029502940293,0x414041402ab0413041302a9041202a802a802a702a602a502a4041102a302a2,0x387038603850384038303830382038203810381038003800415041502ad02ad,0x4180418041704170416038b038b038a038a038a038903890389038803880386,0x1ac0393039301aa01aa01aa01a901a901a901a8038f038f038e038e038e0418,0x41c041b041b041b041a03980397039703970396039604190419041901ac01ac,0x3a303a203a203a103a103a1041f041f041e041d041d041d039d039c039c039c,0x3ac03ac0425042504240424042303a803a703a703a603a60422042204210420,0x1cc03b301cb03b201ca042802c402c3042702c2042601c401c403ae03ad03ad]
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

def localPhase4 : Phase := ⟨192,32,108,12⟩
def refs4 : Array ℕ := #[0x4350434043304320432043101d104300430042f042e042d042c042b042a0429,0x44304430442044204410440043f043e043d043c043b043a0439043804370436,0x44e044d01e001e0044c044b044b044a044a0449044804470447044604450444,0x4500450045001e201e201e201e201e201e201e2044f044f044f044f044f044e,0x45504540454045404530453045201e304510451045104510450045004500450,0x45c045b045b045a045a04590458045701e701e601e501e50456045604550455,0x464046404630463046204610460045f045e01eb01ea01ea045d045d045c045c,0x46c046b046a046a04690469046801f201f101f001f001ef01ee046704660465,0x4700470046f046e046e005600560055005501f401f301f3046d046d046c046c,0x640064006300620061006101f701f601f501f5047404740473047304720471,0x6f01f801f801f8047c047c047b047a04790479047804770477047604750065,0x47e047e047e047e047d0074007400730073007200710071007000700070006f,0x790078007800780078007801f901f901f901f901f901f9047f047f047f047f,0x80007f007f007e007e007e007d007c007c007b007b007b007a007a007a007a,0x8a008a00890089008800880482048204810481048000840083008200810081,0x97009600950095009400940093009200910090008f008e008d008c008b008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb100b100b000b000af00ae00ad00ad00ac00ab00aa00aa00a900a900a800a7,0xb700b700b600b600b500b500b500b400b400b400b300b300b300b200b200b1,0x4860485048504850484048404840483048300ba00b900b900b900b800b800b7,0x20402030202020202020201020001ff01ff01fe01fe01fe01fd01fd01fd0486,0xcd00cc00cc00cb00cb00cb0208020802080207020702070206020502050204,0x20a020a02090209048c048c048b048b048a048a0489048904880488048700cd,0x4910490048f048e048d0212021102100210020f020e020d020d020c020b020b,0x218021802170216021502140214021302130496049504940493049204910491,0x2220221022004a204a104a0049f049e049d049c049b049a0499049804970219,0x22b022b04a904a904a804a804a704a604a604a504a404a404a3022402230222,0x22d022d022d022d022d022d022d022d022d022d04aa022c022c010b010b022b,0x23004af04ae04ae04ad04ad04ac04ac04ab04ab04ab04ab022d022d022d022d,0x4b704b604b604b504b504b404b304b304b304b204b204b104b0023102310230,0x4c204c202440243024204c104c004bf04be04bd04bc04bb04ba04b904b804b7,0x4cc04cc04cb04cb04ca04ca04c904c804c704c604c604c504c504c404c304c3,0x4d504d504d404d304d304d204d204d104d104d004cf04cf04ce04ce04cd04cc,0x4df04df04de04de04dd04dd04dc04db04da04da04d904d904d804d704d604d6,0x4e904e904e904e804e704e604e604e504e504e404e304e204e204e104e104e0,0x4f20275027504f104f104f104f104f004f004ef04ee04ee04ed04ec04eb04ea,0x4f704f604f604f604f604f604f504f504f404f404f404f404f304f304f304f2,0x50004ff04fe04fd04fc04fc04fb04fa04fa04f904f804f804f704f704f704f7,0x50f050e050d050c050b050a0509050805070506050505040503050205010500,0x51f051e051d051c051b051a0519051805170516051505140513051205110510,0x2ac02ac02ab02aa02aa02a902a905250525052405230522052105210520051f,0x526019a019901990198019801970196019501950194019402af02af02ae02ad,0x52d052d052d052d052c052b052a052905290529052805280528052705270526,0x536053505350534053405340533053305330532053105310530052f052f052e,0x53d053c053c053b053b053b053a053a05390538053805370537053705360536,0x54505440544054305430543054205420542054105400540053f053e053e053e,0x54d054d054c054c054b054b054a054905480548054705470546054605450545,0x429042905560556055505550554055305530552055205510550054f054e054e]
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

def localPhase5 : Phase := ⟨224,32,108,12⟩
def refs5 : Array ℕ := #[0x4350434043304320432043101d104300430042f042e042d042c042b042a0429,0x44404430557044204410440043f043f043d043d043b043b0439043904370437,0x44d044d01e001e0044c044b044b044a04490449044804480447044604450444,0x45104510451002c002b002b002b002b002b002b044f044f044f044f044f044d,0x456055a055a055905590559055803b403b401e301e301e301e3045104510451,0x5630562056105600560055f055e055d03b703b603b603b6055c055c055b055b,0x56b056b056a05690568056805670567056603bc03bb03ba0565056505640564,0x46c046b046a046a04690469046801f201f203bf03bf01ef01ef056d056c0466,0x5700570056f056e056e02e202e20055005501f401f301f3046d046d046c046c,0x2ef02ef02ee02ed02ec02ec03c103c103c00574057305730572057205710571,0x2fa02fa03c203c2057b057b057b057a057a05790578057705770576057502f0,0x1f901f901f901f9047f0076007600750075007502fd02fd02fd02fc02fc02fb,0x3010300030003000300030003c303c303c3057c057c057c057c057c057c01f9,0x80007f0304007e007e0303007c007c007c0302030203020079007900790301,0x8a008a00890089008800880482048204810481048000840082008200810080,0x97009603060095030500940093009200910090008f008e008d008c008b008b,0xa500a5030800a200a200a000a0009e009e0307009c009b009a009900980097,0x30f030f030e030e030d030d030c030c030b030b030a030a0309030900a700a7,0x31503150315031503140313031303120312031203110311031103100310030f,0x1ff01fe01fe01fe01fd01fd01fd0486048600bd031803180318031703170316,0x3ca03c903c803c803c803c703c603c503c503c503c403c403c40200020001ff,0x3270326032603250325032503ce03cd03cd03cc03cc03cc03cb03cb03cb03ca,0x3d003d003cf03cf058305820581058105800580057f057f057e057e057d0327,0x4910490048f048e048d03d50211021003d4020e020e03d303d303d2020b03d1,0x3d9021803d80216021503d7021403d602130496049504940493049205840491,0x2220221022004a204a104a0049f049e049d049c049b049a0499049804970219,0x22b022b04a904a904a804a804a704a604a604a504a404a404a3022402230222,0x22d022d022d022d022d022d022d022d022d022d04aa022c022c010b010b022b,0x23205860586058604af04af05850585058504ac04ac04ac022e022e022d022d,0x4b8058f058e058d058c058c058b058b058a058905880588058703db03db0232,0x35c059503e7024403e603e60594059405930593059205920591059105900590,0x4cc04cc04cb04cb0599059904c904c804c8035704c605980598059705960596,0x59e059e059d059c059c059b04d204d104d1059a0599059904cb04cb04cc04cc,0x5a905a905a805a805a705a705a605a505a405a305a205a205a105a105a0059f,0x5b305b205b204ea05b105b105b005af05af05af05ae05ae05ad05ac05ab05aa,0x4f402770277027702760276027602750275027505b505b505b505b405b405b3,0x5bb05ba05ba05b905b905b905b805b805b705b705b605b605b605b605b604f4,0x50004ff04fe04fd04fc04fc04fb04fa04fa04f904f804f804f704f705bb05bb,0x50f050e050d050c050b050a0509050805070506050505040503050205010500,0x51f051e051d051c051b051a0519051805170516051505140513051205110510,0x414041402ab0413041302a9041205250525052405230522052105bc0520051f,0x5bd038603850384038303830382038203810381038003800415041502ad02ad,0x5c405c405c305c305c205c2041605c105c105c105c005c005c005bf05bf05be,0x53901ab01ab02b602b602b602b502b502b5053505c705c705c605c505c505c4,0x5ce05cd05cd05cd05cc05cc05cb05cb05ca05c905c905c805c805c805390539,0x5d605d505d505d405d405d405d305d305d205d105d105d105d005cf05cf05cf,0x5de05de05dd05dd05dc05dc05db042305da05da05d905d905d805d805d705d6,0x42905e5055605e4055505e30554055305e2055205e10550055005e005df05df]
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

def localPhase6 : Phase := ⟨192,64,120,12⟩
def refs6 : Array ℕ := #[0x5f405f405f305f205f105f005ef05ee05ed05ec05eb05ea05e905e805e705e6,0x5ff05ff05fe05fd05fc05fb05fa05f905f805f805f705f705f605f605f505f5,0x608060806080608060706070607060606050605060406030603060206010600,0x4520452045201e30451045104510451045104510609060901e401e401e40608,0x60d060c060b060b055a0559060a060a05580558055805580558045204520452,0x6140613061306120612055f055e055e055d061106100610060f060e060e060d,0x61b061b061a0569056805680567056705660619061806170616061606150615,0x491046b046a046a0469046904680620062002e202e2061f061f061e061d061c,0x4700470046f046e046e06250625062406240623062206220621062104910491,0x62c062c062b062a062906290628062806270627062604740473047304720471,0x62e01f801f8062d047c047c047b047a04790479047804770477047504750487,0x47e047e047d047d047d0634063406340634063306320631063106310630062f,0x7a0078007800780078007801f9047f047f047f047f047f047f047f047e047e,0x63a063906390638063806380637007d007d06360636063606350635007a007a,0x642008a0641008906400088063f063f063e063e063d063d063c063c063b063a,0x970096030600950305009406440092009200900090008e008e008c0643008b,0xa600a600a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb100b100b000b000af00af00ad00ad00ac00ac00aa00aa064500a900a800a8,0x64b064a064a064a064900b500b500b4064806480647064706470646064600b1,0x48604850485048504840484048304830483064e064d064d064d064c064c064b,0x20402030202020202010201020001ff01ff01ff01fe01fe01fd01fd01fd0486,0x62c06530653065206520651065006500650064f064f02070206020502050204,0x654020a02090209048c048c048b048b048a048a048904890488048804870487,0x4910490048f048e048d048d065c065b065b065a065906580658065706560655,0x6670666066506640663066206610660065f065e065d04940493049205840491,0x6710670066f066e066d066c066b066a0669049c049b049a0499049804970668,0x67706770676067606750675067404a604a604a504a404a404a3067306720671,0x4ab04ab04ab04ab04ab04ab04ab04ab022d022d04aa04aa04aa022f022f0677,0x67c067b067b067a067a067906780678067804ab04ab04ab04ab04ab04ab04ab,0x68806870686068506840684068306830682068106800680067f067e067d067d,0x6920692069106910690068f068e068d068c068c068b068a0689068904b704b7,0x5e605e6069b069b069a069a0699069806970696069606950695069406930693,0x6a306a306a206a106a106a0069f069e069e069d069c069c069b069b05e605e6,0x6af06af06ae06ad06ac06ac06ab06aa06a906a806a706a706a606a606a506a4,0x6bb06bb06ba06ba06b906b906b806b706b606b506b406b406b306b206b106b0,0x6c006c004f504f504f404f404f304f304f304f206bf06be06be06bd06bd06bc,0x6c406c306c306c206c206c206c106c105b805b805b805b805b806c006c006c0,0x6cf06ce06cd06cc06cb06cb06ca06c906c906c806c706c706c606c606c506c4,0x6de06dd06dc06db06da06d906d806d706d606d506d406d306d206d106d006cf,0x51f051e051d06eb06ea06e906e806e706e606e506e406e306e206e106e006df,0x414041402ab0413041302a90412052506ec052405230522052105bc0520051f,0x6f306f306f206f206f106f106f006f006ef06ef037f06ee037e041502ad06ed,0x6fa06fa06fa06f906f806f806f806f706f706f606f506f506f506f406f406f3,0x53a06ff06ff06fe0537053705360536053606fd06fc06fc06fb05c605c606fa,0x705070407040703070307030702070205cb07010701070107000700053a053a,0x6b0070d070d070c070c070c070b070b070a0709070907090708070707070706,0x715071507140714071307130712071207110710070f070f070e070e06b006b0,0x5e6072207210720071f071e071d071c071b071a071907180718071707160716]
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

def localPhase7 : Phase := ⟨192,64,132,12⟩
def refs7 : Array ℕ := #[0x72e072e072d072c072b072a072907280727072607250724072304ce04cd04cc,0x7390739073807370736073507340733073207320731073107300730072f072f,0x740074007400740073f073f073f073e073d073d073c060306030602073b073a,0x452045204520452074207420742074207420742074107410453045304530740,0x747060c060b060b060b07460745074507440744074407440744074307430743,0x6140613061306120612074e074d074d074c074b074a074a0749074807480747,0x61b061b061a07570756075607550755075407530752075107500750074f0615,0x4910490048f048f075c075c075b075a075a0759075907580758061e061d061c,0x7600760075f075e075e075d075d062406240623062206220621062104910491,0x62c062c062b062a062906290628062806270627062606260763076307620761,0x62e062e062e0769076807680767076607650765076403250325047504750487,0x47e047e047d047d047d0634063406340634063306320631063106310630062f,0x76b076a076a00780078007801f9047f047f047f047f047f047f047f047e047e,0x63a063906390638063806380637076e076e076d076d076d076c076c076b076b,0x642008a0641008906400088063f063f063e063e063d063d063c063c063b063a,0x970096030600950305009406440092009200900090008e008e008c0643008b,0xa600a600a400a300a200a100a0009f009e009d009c009b009a009900980097,0x76f00b100b000b000af00af00ad00ad00ac00ac00aa00aa064500a900a800a8,0x64b064a064a064a06490649064907730772077207710771077107700770076f,0x48604850485048504840484048304830483064e064d064d064d064c064c064b,0x77807770776077607750775077401ff01ff01ff01fe01fe01fd01fd01fd0486,0x62c06530653065206520651065006500650064f064f064f077a077907790778,0x6540654077e077e077d077d077c077c077b077b02ec02ec02ed048804870487,0x46c046b046a078107800780077f065b065b065a065906580658065706560655,0x78a0789078807870786066206610660065f065e065d0785078407830782046c,0x79407930792066e066d066c066b066a066907910790078f078e078d078c078b,0x79c079c079b079b067506750674079a079a0799079807980797079607950794,0x678067806780678067804ab04ab04ab04ab04ab079d079d079d04ad04ad079c,0x7a207a107a107a007a0079f079e079e079e0678067806780678067806780678,0x7ab07aa07a907a807a707a707a607a607a507a406800680067f067f07a307a3,0x7b607b607b507b507b407b307b207b107b007b007af07ae07ad07ad07ac07ac,0x429042907bf07bf07be07be07bd07bc07bb07ba07ba07b907b907b807b707b7,0x7c707c707c607c507c507c407c307c207c207c107c007c007bf07bf04290429,0x5d605d60546054607d107d007cf07ce07cd07cc07cb07cb07ca07ca07c907c8,0x7db07db07da07da07d907d907d807d707d606b607d507d507d407d307d205d7,0x7e307e307e207e204f504f507e107e107e107e007df07de07de07dd07dd07dc,0x6c507e607e607e507e507e507e407e407e407e407e406c106c107e307e307e3,0x7f107f007ef07ee07ed07ed07ec07eb07eb07ea07e907e907e807e807e706c5,0x80007ff07fe07fd07fc07fb07fa07f907f807f707f607f507f407f307f207f1,0x51f051e051d06eb06ea06e906e806e706e606e506e406e306e206e106e00801,0x37d037d018e037c037c018c080302a80802052405230522052105bc0520051f,0x80d080d080c080c080b080a0809080908080808080708060805080501900804,0x8130813081308120811081108110810081006f7080f080f080f080e080e080d,0x81b081a081a081906fe06fe0818081808180817081608160815081508150814,0x82208210821082008200820081f081f081f081e081e081d081c081c081b081b,0x5aa0829082904e204e208280827082708260825082508250824082308230707,0x8300830082f082f082e082e082d082d082c082c082b082b082a082a05aa05aa,0x4cc083d083c083b083a08390838083708360835083408330833083208310831]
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

def localPhase8 : Phase := ⟨192,64,144,12⟩
def refs8 : Array ℕ := #[0x8490849084808470846084508440843084208410840083f083e0250024f024e,0x852085208510850084f084e084d073307320732084c084c084b084b084a084a,0x85b085b085b085b085a085a085a085908580858085708560856085508540853,0x743074307430743085d085d085d085d085d085d085c085c045304530453085b,0x74708620861086108610860085f085f085e085e085e085e085e074307430743,0x86a0869086908680868086708660866086508640863074a0749074807480747,0x86e086e086d086c086b086b077c077c077b07530752075107500750074f074f,0xe000df00de048f075c075c075b075a075a075907590758075808710870086f,0x7600760075f075e075e075d075d087508750874087308730872087200e000e0,0x87b087b087a0879087808780877087708760627062606260763076307620761,0x62e062e062e0769076807680767076607650765076403250325087c087c00cd,0x47e047e047d047d047d0634063406340634063306320631063106310630062f,0x76b076a076a076a076a076a087f087e087e087e087e087e087e087e087d047e,0x63a063906390638063806380637076e076e076d076d076d076c076c076b076b,0x642008a0641008906400088063f063f063e063e063d063d063c063c063b063a,0x970096030600950305009406440092009200900090008e008e008c0643008b,0xa600a600a400a300a200a100a0009f009e009d009c009b009a009900980097,0x76f076f0885088508840884088308830882088208810881088000a900a800a8,0x64b064a064a064a06490649064907730772077207710771077107700770076f,0x88708860886048504840484048304830483064e064d064d064d064c064c064b,0x778077707760776077507750774088a088a088a088908890888088808880887,0x64088e088e088d088d088c088b088b088b064f064f064f077a077907790778,0x8900890088f077e077d077d077c077c077b077b02ec02ec02ed02ed00650065,0x50046b046a078107800780077f089708970896089508940894089308920891,0x78a078907880787078608a108a0089f089e089d089c089b089a089908980050,0x7940793079208ad08ac08ab08aa08a908a808a708a608a508a408a308a2078b,0x8b7079c079b079b08b608b608b508b408b408b308b208b208b108b008af08ae,0x79e079e079e079e079e06780678067806780678067906790679067a067a08b7,0x8bb08ba08ba08b908b908b8079e079e079e079e079e079e079e079e079e079e,0x8c608c508c408c308c208c208c108c108c008bf08be08be08bd08bd08bc08bc,0x8d108d108d008d008cf08ce08cd08cc08cb08cb08ca08c908c808c808c708c7,0x1cc01cc08da08da08d908d908d808d708d608d508d508d408d408d308d208d2,0x8e408e308e208e108e108e008df08de08de08dd08dc08db08da08da01cc01cc,0x420042002be02be08ed07d108ec08eb08ea08e908e808e808e708e708e608e5,0x8f708f708f608f608f508f508f408f308f208f208f108f108f008ef08ee0421,0x900090008ff08ff08ff08ff08fe08fd08fd08fc08fb08fa08fa08f908f908f8,0x905090409030902090209020901090109010901090107e407e4090009000900,0x90f090e090d090c090b090b090a090909090908090709070906090609050905,0x80007ff07fe07fd07fc07fb07fa07f907f807f707f60913091209110910090f,0x2a202a10914051c051b06e906e806e706e606e506e406e306e206e106e00801,0x9190918091709160916018b037b018a0915018902a602a502a4041102a302a2,0x9230923092209220921080b09200920091f091f091e091d091c091c091b091a,0x814081408140929092809280928092709270927092609260925092409240923,0x93209310931093009300930092f092e092e092d092c092c092b092b092b092a,0x9380937093709360936093609350935093509340934081e0933093309320932,0x3ff093e093e026402640264093d093d093c093b093b093b093a093909390939,0x9440944094309430942094208cc08cc0941094109400940093f093f03ff03ff,0x24e09510950094f094e094d094c094b094a0949094809470947094609450945]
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

def localPhase9 : Phase := ⟨192,64,156,12⟩
def refs9 : Array ℕ := #[0x95a095a09590847084608450958095709560955095409530952013301320131,0x965096509640963096209610960095f095e095e095d095d095c095c095b095b,0x96c096c096c096c096b096b096b096a08580858085709690969096809670966,0x96f096f096f096f096e096e096e096e096e085d085c085c096d096d096d096c,0x974097309720972097209710970085f085e085e085e085e085e096f096f096f,0x979097809780977097708670866086608650864086308630976097509750974,0x86e086e086d086c086b086b077c077c077b097e097d097c097b097b097a097a,0xe000df00de00de0985098509840983098309820982098109810980097f086f,0x9880988098709860986075d075d087508750874087308730872087200e000e0,0x87b087b087a0879087808780877087708760876098c098c098b098b098a0989,0x62e062e062e0769076807680767076607650765076403250325087c087c00cd,0x87d087d099009900990098f098f098f098f098e098d0631063106310630062f,0x76b076a076a076a076a076a087f087e087e087e087e087e087e087e087d087d,0x63a063906390638063806380637076e076e076d076d076d076c076c076b076b,0x642008a0641008906400088063f063f063e063e063d063d063c063c063b063a,0x970096030600950305009406440092009200900090008e008e008c0643008b,0x99809980997099609950994099309920991009d009c009b009a009900980097,0x76f076f08850885088408840883088308820882088108810880099a09990999,0x64b064a064a064a06490649064907730772077207710771077107700770076f,0x887088608860886099f099f099e099e099e099d099c099c099c099b099b064b,0x9a309a209a109a109a007750774088a088a088a088908890888088808880887,0x64088e088e088d088d088c088b088b088b09a609a609a609a509a409a409a3,0x8900890088f088f09aa09aa075507550754075409a909a909a809a809a70065,0x50004f004e09b109b009b009af09ae09ae09ad09ac09ab09ab089308920891,0x9bc09bb09ba09b909b809b709b609b509b409b309b2089b089a089908980050,0x8ae09c809c709c609c509c409c309c209c109c009bf09be08a408a308a209bd,0x9cf08b7067c067c09ce09ce09cd09cc09cc09cb09ca09ca09c908b008af08ae,0x9d009d0079e079e079e079e079e079e079e079e079f079f079f07a007a009cf,0x9d409d309d309d209d209d109d009d009d009d009d009d009d009d009d009d0,0x9df09de09dd09dc09db09db09da09da09d909d809d709d709d609d609d509d5,0x9e809e809e709e709e609e509e4082d09e309e3094009e209e109e109e009e0,0x9f109f109f009f009ef09ee09ed09ec09ec09eb09eb09ea09e909e9,0x9fa08e409f909f809f809f709f609f509f509f409f309f309f209f100000000,0x3a303a301b901b90a030a030a020a010a0009ff09fe09fe09fd09fd09fc09fb,0xa0e0a0e0a0d0a0c0a0b0a0b0a0a0a090a080a080a070a070a060a050a0403a4,0xa160a160a150a150a150a150a1408fe08fe0a130a120a110a110a100a100a0f,0xa1b0a1a0a1a0a190a190a190a180a180a180a180a180a180a180a170a160a16,0x90f090e090d090c090b090b090a0a1f0a1f0a1e0a1d0a1d0a1c0a1c0a1b0a1b,0x6de07ff07fe07fd07fc07fb07fa07f907f807f707f60913091209110910090f,0xa220a2102a0029f029e029d051905180517051605150514051305120a2006df,0xa2d09190a2c0a2b0a2b0a2a0a290a280a270a260a250a240a23037a01850a22,0xa370a370a360a360a350a350a340a340a330a330a320a310a300a300a2f0a2e,0xa3d0a3d0a3d0a3c0a3b0a3b0a3b0a3a0a3a0a3a0a390a3909260a380a380a37,0xa440a430a430a420a420a420a41092f092f0a400a3f0a3f0a3e0a3e0a3e0a3d,0xa4c0a4b0a4a0a490a490a490a480a480a480a470a470a470a460a450a440a44,0x3660a520a520147014701470a510a510a500a4f0a4f0a4f0a4e0a4d0a4d0a4d,0xa570a570a560a560a550a5507b107b10a540a5408ca08ca0a530a5303660366,0x1310a640a630a620a610a600a5f0a5e0a5d0a5c0a5b0a5a0a5a0a590a580a58]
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

def localPhase10 : Phase := ⟨192,64,168,12⟩
def refs10 : Array ℕ := #[0xa720a720a710a700a6f0a6e0a6d0a6c0a6b0a6a0a690a680a670a660a650131,0xa7a0a7a0a790a780962096109600a770a760a760a750a750a740a740a730a73,0xa820a820a820a820a81096b096b096a0a800a800a7f0a7e0a7e0a7d0a7c0a7b,0xa850a850a85096f096e096e096e096e096e096e0a840a840a830a830a830a82,0xa8709730972097209720971097009700a860a860a860a860a860a850a850a85,0x97909780978097709770a8d0a8c0a8c0a8b0a8a0a890a8902f90a880a880a87,0xa930a930a920a910a900a90048b048b048a0a8f0a8e097c097b097b097a097a,0xa9500df00de00de0985098509840983098309820982098109810980097f0a94,0x98809880987098609860a9a0a9a0a990a990a980a970a970a960a960a950a95,0x87b087b087a0879087808780877087708760876098c098c098b098b098a0989,0xa9e0a9e0a9e0a9d0a9c0a9c0a9b076607650765076403250325087c087c00cd,0x87d087d099009900990098f098f098f098f098e098d0aa10aa10aa10aa00a9f,0x76b076a076a076a076a076a087f087e087e087e087e087e087e087e087d087d,0x63a063906390638063806380637076e076e076d076d076d076c076c076b076b,0x642008a0641008906400088063f063f063e063e063d063d063c063c063b063a,0xa950aa40aa30aa200dc009406440092009200900090008e008e008c0643008b,0x998099809970996099509940993099209910aaa0aa90aa80aa70aa60aa50a95,0x76f076f08850885088408840883088308820882088108810880099a09990999,0xab00aaf0aaf0aaf0aae0aae0aae0aad0aac0aac0aab0771077107700770076f,0xab1088608860886099f099f099e099e099e099d099c099c099c099b099b0ab0,0x9a309a209a109a109a009a00ab50ab40ab40ab40ab30ab30ab20ab20ab20ab1,0xabb0aba0aba0ab90ab90ab80ab70ab70ab70ab60ab609a609a509a409a409a3,0xabc0abc0463046304620462056705670566075409a909a909a809a809a709a7,0xac40ac30ac20ac10ac00ac00abf09ae09ae09ad09ac09ab09ab0abe04650abd,0xad00acf0ace0acd0acc0acb0aca0ac909b409b309b20ac80ac70ac60ac50ac4,0xadd0adc0adb0ada0ad90ad80ad70ad60ad509c009bf09be0ad40ad30ad20ad1,0x9cf09cf07a207a20ae50ae50ae40ae30ae30ae20ae10ae10ae00adf0ade0add,0xae60ae609d009d009d009d009d009d009d009d008b808b808b808b907a009cf,0xaea0ae90ae90ae80ae80ae70ae60ae60ae60ae60ae60ae60ae60ae60ae60ae6,0xaf50af40af30af20af10af10af00af00aef0aee0aed0aed0aec0aec0aeb0aeb,0xafe0afe054c0afd0afc0afb0afa07120af90af9082b0af80af70af70af60af6,0xb070b0709f209f20b060b060b050b040b030b020b020b010b010b000aff0aff,0xb110b110b100b0f0b0e0b0d0b0c0b0b0b0b0b0a0b090b090b0809f20b070b07,0xb1c0b1c0b1b0b1b0b1a0b1a0b190b180b170b160b150b150b140b140b130b12,0xb270b270b260a0d0b250b250b240b230b220b220b210b210b200b1f0b1e0b1d,0xa170a170b2e0b2e0b2e0b2e0b2d0b2d0b2d0b2c0b2b0b2a0b2a0b290b290b28,0xa1b0a1a0a1a0b310b310b310b300b300b300b300b300b300b300b2f0b2f0a17,0x90f090e090d090c090b090b090a0a1f0a1f0a1e0a1d0a1d0a1c0a1c0a1b0a1b,0x50f050e06dc06db06da06d906d806d706d606d50b3207f507f409110910090f,0x1840183018201810180017f017e017d017c029902980b350b340b3305110510,0xb430b430b420b410b400b3f0b3e0b3d0b3c0b3b0b3a0b390b380b370b360184,0xb4d0b4d0b4c0b4c0b4b0b4b0b4a0b4a0b490b490b480b470b460b460b450b44,0xb530b530b530b520b510b510b510b500b500b500b4f0b4f0b4f0b4e0b4e0b4d,0xb5a0b590b590b580b580b580b570b570b570b560b550b550b540b540b540b53,0xb600b5f0a4b0b5e0b5e0b5e0b5d0b5d0b5d0b5c0b5c0b5c0b5b0b5b0b5a0b5a,0xb680b670b670b660b660b660b650b650b640b630b630b630b620b610b610b61,0xb6d0b6d0b6c0b6c0b6b0b6b068d068d0b6a0b6a07af07af0b690b690b680b68,0x1310a640b790b780b770b760b750b740b730b720b710b700b700b6f0b6e0b6e]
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

def localPhase11 : Phase := ⟨192,32,180,12⟩
def refs11 : Array ℕ := #[0xb850a720b840b830b830b820b820b810b810b800b7f0b7e0b7d0b7c0b7b0b7a,0xb920a7b0a790a790b910b900b8f0b8e0b8d0b8c0b8b0b8a0b890b880b870b86,0xb9d0b9c0b9c0b9c0b9b0b9a0b9a0b990b990b980b970b960b960b950b940b93,0xba00ba00ba00b9f0b9f0b9f0b9f0b9f0b9f0b9f0b9e0b9e0b9e0b9e0b9e0b9d,0xba60ba50ba50ba50ba40ba40ba30ba30ba20ba20ba20ba20ba10ba00ba00ba0,0xbaf0bae0bae0bad0bad0bac0bab0baa0baa0ba90ba80ba80ba70ba70ba60ba6,0xbb30bb302090209048c05830bb20581058005800bb10bb10bb00bb00baf0baf,0xa950aa40aa30aa30bbc0bbc0bbb0bba0bb90bb80bb80bb70bb60bb50a940bb4,0x98809880987098609860a9a0a9a0a990a990a980a970a970a960a960a950a95,0xbbf0bbf0bbe0879087808780bbd087708760876098c098c098b098b098a0989,0xa9f0a9e0a9e0a9e0a9c0a9c0a9b0bc50bc40bc40bc3032403240bc20bc10bc0,0x87d087d087d087d099009900990098f098f098e098d098d0aa10aa10aa10a9f,0xbc6076a076a076a076a076a087f087f087f087f087f087f087e087e087e087e,0xbcb0bca0bca0bc90bc90bc9076e0bc80bc80bc70bc70bc7076b076b076b076b,0x1fb008a0089008900880088048204820481048104800480063c0bcc063a063a,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bcf0bce0bcd01fc01fc,0x9980bd409970996099509940993099209910aaa0aa90aa80aa70aa60aa50a95,0xbdb0bdb0bda0bda0bd90bd80bd7088308820bd608810881099a099a09990bd5,0xab00ab00aaf0aaf0aae0aae0aae0aad0aad0aad0bdd0bdd0bdd0bdc0bdc0bdb,0xab10be10be10be10be00be00be00bdf0bdf0bdf0bde0bde0bde099b099b0ab0,0xbe60be50be40be40be40be30be20ab40ab40ab30ab30ab30ab20ab20ab20ab1,0xbeb0bea0bea0be90be90ab90ab70ab70ab70ab60ab60ab60be80be70be70be6,0xbee0bee004204630462046205670567056605660bed0bed0bec0bec0beb0beb,0xbf50b7b0b7c0b7d0ac00ac00abf0bf40bf40bf30bf20bf10bf10bf00bef0bef,0xbff0bff0bfe0bfd0bfc0aca0aca0bfb0bfb0bfa0bf90bf80bf70bf60bf50bf5,0xc0f0c0e0c0d0c0c0c0b0c0a0c090c080c070c060c050c040c030c020c010c00,0xc160c1608bb08bb0c150c150c140c130c130c120ae10ae10ae00c110c100c0f,0xc170c170ae60ae60ae60ae60ae60ae60ae60ae609d109d109d109d208b90c16,0xc1c0c1b0c1a0c1a0c190c190c180c180c170c170c170c170c170c170c170c17,0xc250c240c240c230c230c220c210c210c210c200aee0c1f0c1e0c1d0c1d0c1c,0xc2e0c2e0c2d02c102c00c2c0c2b05db07100c2a070f0c290c280c270c260c25,0xc370c370b080b080c360c360c350c340c330c320c320c310c310c300c2f0c2f,0xc420c420c410c400c3f0c3e0c3e0c3d0c3d0c3c0c3b0c3b0c3a0c3a0c390c38,0xc4d0c4d0c4c0c4c0c4b0c4b0c4a0c490c480c480c470c460c450c440c430c43,0xc580c580c580c570c560c550c540c530c530c520c510c500c500c4f0c4f0c4e,0xc610c610c610c600c600c600c600c5f0c5f0c5e0c5d0c5c0c5b0c5b0c5a0c59,0xa1c0c640c640c640c640c640c630c630c630c630c630c630c620c620c620c61,0x7f107f007ef07ee07ed07ed0c65090909090a1e0a1d0a1d0a1c0a1c0a1c0a1c,0x29202910290028f028e050a05090c680c670c6606d406d306d206d107f207f1,0xc710c700c6f0c6e0c6d0c6c0c6b0c6a0c69017b017a02970296029502940293,0xc7b0c7b0c7a0c790c780c770c770c760c760c750c740c730c720c720c390c38,0xc860c860c850c850c840c840c830c820c810c810c800c7f0c7e0c7e0c7d0c7c,0xc8c0c8c0c8c0c8c0c8b0c8a0c8a0c890c890c890c880c880c880c870c870c86,0xc940c930c930c920c920c920c910c910c910c900c8f0c8f0c8e0c8e0c8e0c8d,0xc9b0c9a0c990c980c980c980c970c970c970c960c960c950c950c950c940c94,0xca30ca20ca20ca10ca10ca10ca00ca00ca00c9f0c9e0c9e0c9d0c9c0c9c0c9c,0xca60ca60243024302420242059404c0059305930ca50ca50ca40ca40ca30ca3,0xb7a0b7a0cae0cae0cad0cad0cac0cab0cab0caa0caa0ca90b700ca80ca70ca7]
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

def localPhase12 : Phase := ⟨224,32,180,12⟩
def refs12 : Array ℕ := #[0xb850a720b840b830b830b820b820b810b810b800b7f0b7e0b7d0b7c0b7b0b7a,0xb930a7b0caf0a790b910b900b8f0b8f0b8d0b8d0b8b0b8b0b890b890b870b87,0xb9c0b9c0b9c0b9c0b9b0b9a0b9a0b990b980b980b970b970b960b950b940b93,0xcb00cb00cb00cb00ba00ba00ba00ba00ba00ba00b9e0b9e0b9e0b9e0b9e0b9c,0xba70cb30cb30cb20cb20cb20cb10cb10cb10ba30ba30ba30ba30cb00cb00cb0,0xcb90cb80cb70cb60cb60cb50cb40a8b0a8b0a890a890a890a880a880a870a87,0xa930a930a920a910a900a90048b048b048a0a8f0a8e057f057e057e0cba0cba,0xa950aa40aa30aa30bbc0bbc0bbb0bba0bba0cbb0cbb0bb70bb70980097f0a94,0xcbe0cbe0cbd0cbc0cbc0cbb0cbb0a990a990a980a970a970a960a960a950a95,0xcc60cc60cc500ce00cf00cf0cc40cc40cc30cc20cc10cc10cc00cc00cbf0cbf,0xcd00cd00ccf0ccf0cce0cce0cce0ccd0ccd0ccc0ccb0cca0cca0cc90cc80cc7,0x87f087f087f087f087e087e087e087d087d087d0cd30cd30cd30cd20cd20cd1,0xcd70cd60cd60cd60cd60cd60cd50cd50cd50cd40cd40cd40cd40cd40cd4087f,0xbcb0bca0cda0bc90bc90cd90bc80bc80bc80cd80cd80cd80bc60bc60bc60cd7,0x1fb008a00890089008800880482048204810481048004800bcc0bcc063a0bcb,0xa950aa40aa30aa200dc03340bd303330bd20bd10bd00bcf0bce0bcd01fc01fc,0xbd40bd40cdc0995099509930993099109910cdb0aa90aa80aa70aa60aa50a95,0xce40ce40ce30ce30ce20ce20ce10ce00cdf0cdf0cde0cde0cdd0cdd0bd50bd5,0xcea0cea0cea0cea0ce90ce80ce80ce70ce70ce70ce60ce60ce60ce50ce50ce4,0xab40ab30ab30ab30ab20ab20ab20ab10ab10ab10ced0ced0ced0cec0cec0ceb,0xcf40cf30cf20cf20cf20cf10cf00cef0cef0cef0cee0cee0cee0ab50ab50ab4,0xcfc0cfb0cfb0cfa0cfa0cf90cf80cf70cf70cf60cf60cf60cf50cf50cf50cf4,0xd000d000cff0cfe04610cfd045f045f045e045e06170617061606160cfc0cfc,0xbf50b7b0b7c0b7d0ac00d050abf0bf40d040bf20bf20d030d030d020bef0d01,0xd080bff0d070bfd0bfc0acb0aca0ac90bfb0bfa0bf90bf80bf70bf60d060bf5,0xc0f0c0e0c0d0c0c0c0b0c0a0c090c080c070c060c050c040c030c020c010c00,0xc160c1608bb08bb0c150c150c140c130c130c120ae10ae10ae00c110c100c0f,0xc170c170ae60ae60ae60ae60ae60ae60ae60ae609d109d109d109d208b90c16,0xc1e0d0a0d0a0d0a0c1b0c1b0d090d090d090c180c180c180c180c180c170c17,0xd140d130d120d110d100d100d0f0d0f0d0e0d0d0d0c0d0c0d0b0d0b0d0b0c1e,0x8e60d1c0d1b0c2d0d1a0d19054a054a0d180d180d170d17070e070e0d160d15,0xc370c370b080b080b090b090c350c340c3409f70c320d1f0d1f0d1e0d1d0d1d,0xd260d260d250d240b0f0d230c3e0c3d0c3d0d220d210d210d200d200c380c38,0xd320d320d310d310d300d300d2f0d2e0d2d0d2c0d2b0d2a0d290d290d280d27,0xd3c0d3b0d3b0c590d3a0d3a0d390d380d380d380d370d370d360d350d340d33,0xc630c630c630c630c620c620c620c610c610c610d3f0d3e0d3e0d3d0d3d0d3c,0xa1b0a1a0a1a0b310b310b310b300b300b300b300b2f0b2f0b2f0b2f0b2f0c63,0x7f107f007ef07ee07ed07ed0c65090909090a1e0a1d0a1d0a1c0a1c0a1b0a1b,0x29202910290028f028e050a05090c680c670c6606d406d306d206d107f207f1,0xc710c700c6f0c6e0c6d0c6c0c6b0c6a0c69017b017a02970296029502940293,0xd420d420c7a0d410b410c770d400c760c760c750c740c730c720c3a0c390c38,0xd4c0d4b0d4a0d490d480d480d470d470d460d460d450d440d430d430c7c0c7c,0xd530d530d520d520d510d500d500d4f0d4f0d4f0d4e0d4e0d4e0d4d0d4d0d4b,0xd580d570d570d560d560d560c940c940c940c930d550d550d540d540d540d53,0xd5e0d5d0b5f0b5f0d5c0d5c0d5b0d5b0d5b0d5a0d5a0d590d590d590d580d58,0xd660d650d650d640d640d640d630d630d620d610d610d610d600d5f0d5f0d5f,0xd6c0d6c0d6b0d6b0d6a0d6a04bf04bf04be04be0d690d690d680d680d670d66,0xb7a0d720cae0d710cad0d700cac0cab0d6f0caa0d6e0b700b700b6f0d6d0d6d]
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

def localPhase13 : Phase := ⟨192,32,192,12⟩
def refs13 : Array ℕ := #[0xd770d760d750d740d740d730d730d040d040abf0d050ac00b7d0b7c0b7b0bf5,0xb920b920d810d810d800d7f0d7e0d7d0d7c0d7b0d7a0d790d780b880b870b86,0xd880d870d870d870d860d850d850d840d840d830d820b960b960b950b940b93,0xba10ba10ba10d890d890d890d890d890d890b9f0b9e0b9e0b9e0b9e0b9e0d88,0xd8b0d8a0d8a0ba50ba40ba40ba30ba30ba20ba20ba20ba20ba10ba10ba10ba1,0xbaf0bae0bae0bad0bad0bac0bab0d8f0d8f0d8e0d8d0d8d0d8c0d8c0d8b0d8b,0xd910d9100d300d300d2032d0d90032b032a05800bb10bb10bb00bb00baf0baf,0xa950aa40aa30aa30bbc0bbc0bbb0bba0bb90bb80bb80bb70bb60d940d930d92,0x98809880987098609860a9a0a9a0a990a990a980a970a970a960a960a950a95,0xbbf0bbf0bbe0d9c0d9b0d9b0d9a0d990d980d980d970d970d960d960d950989,0xa9f0a9e0a9e0a9e0a9c0a9c0a9b0bc50bc40bc40bc3032403240bc20bc10bc0,0x87d087d087d087d099009900990098f098f098e098d098d0aa10aa10aa10a9f,0xbc6076a076a076a076a076a087f087f087f087f087f087f087e087e087e087e,0xbcb0bca0bca0bc90bc90bc9076e0bc80bc80bc70bc70bc7076b076b076b076b,0x1fb01fb01fa01fa0087008700860086008500850084008400830bcc063a063a,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bcf0bce0bcd01fc01fc,0xeb0d9d00ea0996099509940993099209910aaa0aa90aa80aa70aa60aa50a95,0xbdb0bdb0bda0bda0bd90bd80bd70bd70da20da10da00da00d9f0d9f00ec0d9e,0xda60da60da50da50da40da40da40da30da30aad0bdd0bdd0bdd0bdc0bdc0bdb,0xda90da80da80be10be00be00be00bdf0bdf0bdf0bde0bde0bde0da70da70da6,0xdad0be50be40be40be40be30be20dac0dac0dab0dab0dab0daa0daa0daa0da9,0xbeb0bea0bea0be90be90be90db10db10db10db00db00db00daf0dae0dae0dad,0xbee0bee004200420041004103be03be03bd03bd0db40db40db30db30db20beb,0xb7a0b7b0b7c0b7d0b7e0b7e0b800dba0dba0db90db80db70db70db60db50db5,0xdbe0dbe0dbd0dbc0dbb0d6e0d6e0d6f0d6f0cac0d700cad0d710cae0b7a0b7a,0xdcb0dca0dc90dc80dc70dc60c090c080c070dc50dc40dc30dc20dc10dc00dbf,0xdd40dd409d409d40dd30dd30dd20dd10dd10dd00dcf0dcf0dce0dcd0dcc0dcb,0xdd50dd50c170c170c170c170c170c170c170c170ae70ae70ae70ae809d20dd4,0xdda0dd90dd80dd80dd70dd70dd60dd60dd50dd50dd50dd50dd50dd50dd50dd5,0xde30de20de20de10de10de00ddf0ddf0ddf0dde0dde0ddd0ddc0ddb0ddb0dda,0xdec0dec0deb01bf01be0dea0549042305da0de90de80de70de60de50de40de3,0xc380c380d200d200df50df50df40df30df20df10df10df00def0dee0ded0ded,0xdfe0dfe0dfd0dfc0dfc0dfb0dfb0dfa0dfa0df90df80df80df70df70df60c71,0xe080e080e070e070e060e060e050e040e030e030e020c470e010e000dff0dff,0xe120e120e120e110e100e0f0e0f0e0e0e0e0e0d0e0c0e0b0e0b0e0a0e0a0e09,0xc610c610c610c600c600c600c600c5f0c5f0c5e0c5d0c5d0e150e150e140e13,0x9060e160e160e160e160c640c630c630c630c630c630c630c620c620c620c61,0x50006ce06cd0e180e170e1707ec07eb07eb07ea090709070906090609060906,0x1740173017201710e19028d028c050805070506050505040503050205010500,0xc380e240e230e220e210e200e1f0e1e0e1d0e1c0e1b0e1a0178017701760175,0xe2e0e2e0e2d0e2c0e2c0e2b0e2b0e2a0e2a0e290e280e270e260e260e250c37,0xe390e380e370e370e360e360e350e340e330e330e320c800e310e310e300e2f,0xe400e400e400e400e3f0e3e0e3d0e3c0e3c0e3c0e3b0e3b0e3b0e3a0e3a0e39,0xe480e470e470e460e460e460e450e450e450e440e430e430e420e420e420e41,0xe4e0e4d0c9a0e4c0e4c0e4c0e4b0e4b0e4b0e4a0e4a0e490e490e490e480e48,0xe560e550e550e540e540e540e530e530e530e520e510e510e500e4f0e4f0e4f,0xe590e59012501250124012403e504c0059305930e580e580e570e570e560e56,0xbf50bf50bf60bf60bf80bf80bfa0e5f0e5f0e5e0e5e0e5d0e5c0e5b0e5a0e5a]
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

def localPhase14 : Phase := ⟨224,32,192,12⟩
def refs14 : Array ℕ := #[0xd770d760d750d740d740d730d730d040d040abf0d050ac00b7d0b7c0b7b0bf5,0xb930b920e600d810d800d7f0d7e0d7e0d7c0d7c0d7a0d7a0d780b890b870b87,0xd870d870d870d870d860d850d850d840d830d830d820b970b960b950b940b93,0xba20ba20ba20ba20ba10ba10ba10ba10ba10ba00b9e0b9e0b9e0b9e0b9e0d87,0xd8c0e610e610cb20cb20cb20cb10cb10cb10ba30ba30ba30ba30ba20ba20ba2,0xcb90cb80cb70cb60cb60cb50cb40e640e640e630e630e6302fb02fb0e620e62,0xe680e680e670e660e650e6500d100d100d00a8f0a8e057f057e057e0cba0cba,0xa950aa40aa30aa30bbc0bbc0bbb0bba0bba0cbb0cbb0bb70bb70e6a0e690d93,0xcbe0cbe0cbd0cbc0cbc0cbb0cbb0a990a990a980a970a970a960a960a950a95,0xcc60cc60cc50e720e710e710e700e700e6f0e6e0e6d0e6d0e6c0e6c0e6b0cbf,0xcd00cd00ccf0ccf0cce0cce0cce0ccd0ccd0ccc0ccb0cca0cca0cc90cc80cc7,0x87f087f087f087f087e087e087e087d087d087d0cd30cd30cd30cd20cd20cd1,0xcd70cd60cd60cd60cd60cd60cd50cd50cd50cd40cd40cd40cd40cd40cd4087f,0xbcb0bca0cda0bc90bc90cd90bc80bc80bc80cd80cd80cd80bc60bc60bc60cd7,0x1fb01fb01fa01fa0087008700860086008500850084008400820bcc063a0bcb,0xa950aa40aa30aa200dc03340bd303330bd20bd10bd00bcf0bce0bcd01fc01fc,0xd9d0d9d0e730995099509930993099109910cdb0aa90aa80aa70aa60aa50a95,0xce40ce40ce30ce30ce20ce20ce10ce10e760e760e750e750e740e740d9e0d9e,0xe7a0e7a0e7a0e7a0e790e780e780e770e770ce70ce60ce60ce60ce50ce50ce4,0xdac0dab0dab0ab30ab20ab20ab20ab10ab10ab10ced0ced0ced0e7c0e7c0e7b,0xe7f0cf30cf20cf20cf20cf10cf00e7e0e7e0e7e0e7d0e7d0e7d0be20be20dac,0xcfc0cfb0cfb0cfa0cfa0cfa0e830e820e820e810e810e810e800e800e800e7f,0xd000d000cff0cff00400e8501ec01ec01eb01eb03ba03ba056505650e840cfc,0xb7a0b7b0b7c0b7d0b7e0b7f0b800dba0b810db80db80e880e880e870db50e86,0xe8c0dbe0e8b0dbc0dbb0e8a0d6e0e890d6f0cac0d700cad0d710cae0d720b7a,0xdcb0dca0dc90dc80dc70dc60c090c080c070dc50dc40dc30dc20dc10dc00dbf,0xdd40dd409d409d40dd30dd30dd20dd10dd10dd00dcf0dcf0dce0dcd0dcc0dcb,0xdd50dd50c170c170c170c170c170c170c170c170ae70ae70ae70ae809d20dd4,0xddc0e8e0e8e0e8e0dd90dd90e8d0e8d0e8d0dd60dd60dd60dd60dd60dd50dd5,0xde40e980e970e960e950e950e940e940e930e920e910e900e8f0e8f0e8f0ddc,0x9fc0e9d0e9c0deb0e9b0d1a02bf02bf0548054805d905d90e9a0e9a0e990e99,0xc380c380d200d200d210d210df40df30df30d230df10ea10ea00e9f0e9e0e9e,0xea80ea80ea70ea60ea60ea50dfb0dfa0dfa0ea40ea30ea30ea20ea20c710c71,0xeb30eb30eb20eb20eb10eb10eb00eaf0eae0ead0eac0d2b0eab0eab0eaa0ea9,0xebd0ebc0ebc0e130ebb0ebb0eba0eb90eb90eb90eb80eb80eb70eb60eb50eb4,0xc630c630c630c630c620c620c620c610c610c610d3f0d3f0d3f0ebe0ebe0ebd,0x905090409040a190a190b310b300b300b300b300b2f0b2f0b2f0b2f0b2f0c63,0x50006ce06cd0e180e170e1707ec07eb07eb07ea090709070906090609050905,0x1740173017201710e19028d028c050805070506050505040503050205010500,0xc380e240e230e220e210e200e1f0e1e0e1d0e1c0e1b0e1a0178017701760175,0xec20ec20e2d0ec10ec10e2b0ec00e2a0e2a0e290e280e270e260ebf0e250c37,0xecb0eca0ec90ec80ec70ec70ec60ec60ec50ec50ec40d450ec30ec30e2f0e2f,0xed20ed20ed10ed10ed00ed00d510ecf0ecf0ecf0ece0ece0ece0ecd0ecd0ecc,0xc970c960c960c950c950c950e480e480e480e470ed40ed40ed30ed30ed30ed2,0xeda0ed90d5d0d5d0ed80ed80ed70ed70ed70ed60ed60ed50ed50ed50c970c97,0xee20ee10ee10ee00ee00ee00edf0edf0ede0edd0edd0edd0edc0edb0edb0edb,0xee70ee70ee60ee60ee50ee5023f04bf04be04be059205920ee40ee40ee30ee2,0xbf50d060bf60bf70bf80bf90bfa0e5f0bfb0e5e0aca0e5c0e5c0ee90ee80ee8]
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

def localPhase15 : Phase := ⟨192,32,204,6⟩
def refs15 : Array ℕ := #[0xeef0eee0eed0eec0eec0eeb0eeb0eea0eea0abf0d050ac00ac10ac20ac30ac4,0xefa0efa0ef90ef90ef80ef70ef60ef50ef40ef30d7a0d790d780ef20ef10ef0,0xf030f020f020f020f010f000f000eff0d840d830d820efe0efe0efd0efc0efb,0xf050f050f050d890d890d890d890d890d890d890f040f040f040f040f040f03,0xd8b0d8a0d8a0d8a0f060f0602fe02fe02ff02ff02ff02ff0f050f050f050f05,0xf0c0f0b0f0b0f0a0f0a0f090f080f070d8f0d8e0d8d0d8d0d8c0d8c0d8b0d8b,0xd910d9100d300d300d2032d0d90032b032a032a0f0e0f0e0f0d0f0d0f0c0f0c,0x970096030603060f100f100f0f0bba0bb90bb80bb80bb70bb60d940d930d92,0xf180f180f170f160f160f150f150f140f140f130f120f120f110f1100970097,0xbbf0bbf0bbe0d9c0d9b0d9b0d9a0d990d980d980d970d970d960d960d950f19,0xa9f0a9e0a9e0a9e0a9c0a9c0a9b0bc50bc40bc40bc3032403240bc20bc10bc0,0x87d087d087d087d099009900990098f098f098e098d098d0aa10aa10aa10a9f,0xbc6076a076a076a076a076a087f087f087f087f087f087f087e087e087e087e,0xbcb0bca0bca0bc90bc90bc9076e0bc80bc80bc70bc70bc7076b076b076b076b,0x1fb01fb01fa01fa00870087008604820481048104800480063c0bcc063a063a,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bcf0bce0bcd01fc01fc,0xeb0d9d00ea00e900e803370993099209910aaa0aa90aa80aa70aa60aa50a95,0xbdb0bdb0bda0bda0bd90bd80bd70bd70da20da10da00da00d9f0d9f00ec0d9e,0xda60da60da50da50da40da40da40da30da30da30f1a0bdd0bdd0bdc0bdc0bdb,0xda90da80da80da80f1b0f1b0be00bdf0bdf0bdf0bde0bde0bde0da70da70da6,0xdad0f1d0f1c0f1c0be40be30be20dac0dac0dab0dab0dab0daa0daa0daa0da9,0xdb20f1f0f1f0f1e0f1e0be90db10db10db10db00db00db00daf0dae0dae0dad,0xf220f220f210f210f200f2003be03be03bd03bd0db40db40db30db30db20db2,0xb7a0a650a660a670a680a680a6a0dba0dba0db90db80db70db70db60db50db5,0xdbe0dbe0dbd0dbc0dbb0b710b710b730b730cac0d700cad0d710cae0b7a0b7a,0xdcb0dca0dc90dc80dc70dc60f280f270f260f250f240f230dc20dc10dc00dbf,0xf2e0f2e0aea0aea0dd30dd30dd20dd10dd10dd00f2d0f2d0f2c0f2b0f2a0f29,0xdd50dd50dd50dd50dd50dd50dd50dd50c170c170ae70ae70ae70ae80ae80f2e,0xf310dd90dd80dd80dd70dd70f300f300f2f0f2f0f2f0f2f0dd50dd50dd50dd5,0xde30f380f380f370f370f360f350ddf0ddf0dde0dde0f340f330f320f320f31,0xdec0dec0deb01bf01be0f3b01bc03a803a70f3a0f390de70de60de50de40de3,0xc710c710ea20ea20f3e0f3e0df40df30df20df10df10df00df00f3d0f3c0f3c,0xf420dfe0dfd0dfc0dfc0dfb0dfb0f410f410f400f3f0f3f0b370df70df60c71,0xe080e080f490f490f480f480f470f460e030e030e020e020f450f440f430f43,0xe120e120e120e110e100e0f0e0f0f4d0f4d0f4c0f4b0f4a0f4a0e0a0e0a0e09,0xb2c0c610c610c600c600c600c600c5f0c5f0c5e0c5d0c5d0e150e150e140e13,0x7e80f4e0f4e0f4e0f4e0f4e0b2e0b2e0b2e0b2e0b2e0b2e0b2d0b2d0b2d0b2c,0x28304ff04fe06cc06cb06cb06ca06c906c906c806c706c706c607e807e807e8,0xf520f510f500f4f0170016f016e016d028a0289028802870286028502840283,0xb070f610f600f5f0f5e0f5d0f5c0f5b0f5a0f590f580f570f560f550f540f53,0xf6b0f6b0f6a0f690f690f680f680f670f670f660f650f640f630f630f620b07,0xf760f760f750f750f740f740f730f720f710f710f700f700f6f0f6e0f6d0f6c,0xf7c0f7c0f7c0f7c0f7b0f7a0e3e0f790f790f790f780f780f780f770f770f76,0xf840f830f830f820f820f820f810f810f810f800f7f0f7f0f7e0f7e0f7e0f7d,0xf8a0f890e4d0f880f880f880f870f870f870f860f860f850f850f850f840f84,0xf920f910f910f900f900e540f8f0f8f0f8f0f8e0f8d0f8d0f8c0f8b0f8b0f8b,0xf970f970f960f960f950f95034b024003e403e40f940f940f930f930f920f92,0xac40ac40ac60ac60ac80ac80f9d0f9c0e5f0e5e0e5e0f9b0f9a0f990f980f98]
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

def localPhase16 : Phase := ⟨192,16,210,6⟩
def refs16 : Array ℕ := #[0xeef0eee0eed0eec0eec0eeb0eeb0eea0eea09af0f9e09b009b1004e004f0ac4,0xefb0efa0fa50ef90ef80ef70ef60ef50ef40ef30fa40fa30fa20fa10fa00f9f,0xf030f030f030f030f010f010f010eff0eff0eff0fa70fa70fa70fa60efd0efb,0xfaa0faa0faa0faa0fab0faa0faa0fab0faa0d890fa90fa90fa90fa90fa90fa8,0xfad0f060f060f060fac0fac02ff0f050f050f050f050faa0faa0faa0faa0faa,0xfb20fb10fb10f090f090fb00f070faf0faf0fae0fae0fae063506350fad0fad,0xd9100d400d3032e032d032d032b032b0fb50fb50fb40fb40fb30fb30fb20fb2,0x970096030603060f100f100fba0fb90fb90fb80fb70fb60fb60d940d920d92,0xf180f180f170f160f160f150f150f140f140f130f120f120f110f1100970097,0xbbf0bbf0bbe0d9c0d9b0d9b0d9a0d990d980d980d970d970d960d960d950f19,0xa9f0a9f0a9e0a9e0a9c0a9c0a9b0bc50bc50bc40bc3032403240bc20bc10bc0,0x87e087d087d087d099009900990098f098f098f098d098d098d0aa10aa10a9f,0xbc60fbb0fbb0fbb0fbb0fbb0cd40cd4087f087f087f087f087f087e087e087e,0xbcb0cda0cda0bc90bc90cd90bc80bc80bc80bc70bc70cd80bc60bc60bc60bc6,0x1fb0fc001fa0fbf00870fbe00860fbd00850fbc0084008400820bcc0bcb0bcb,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bce0bce0fc201fc0fc1,0xeb0d9d00ea00e800e800e700e7033600e600e500e400e30aa70aa60aa50a95,0xfc30bdb0bda0bda0bd80bd80bd70bd70da10da10da00da00d9f0d9f00ec0d9e,0xda60da60da50da50da40da40da40da30da30da30f1a0f1a0f1a0fc40fc40fc3,0xda90da80da80da80f1b0f1b0f1b0fc60fc60fc60fc50fc50bde0bde0da70da6,0xdad0f1d0f1c0f1c0fc90fc90fc80fc70fc70fc70dab0dab0daa0daa0daa0da9,0xdb20f1f0f1f0f1e0f1e0fcc0fcb0fcb0fcb0fca0fca0db00daf0dae0dae0dad,0xf220f220f210f210f200f2002da02da02d902d90fcd0fcd0db30db30db20db2,0xb7a0a650a660a670a680a680a6a0a6b0a6b0a6d0a6d0fce0fce0db60db50db5,0xfd00fcf0dbd0dbb0dbb0b710b710b730b740b750b770b770b790b7901310b7a,0xf290fd70fd60fd50fd40fd30f280f270f260f250f230f230fd20fd20fd10fd1,0xf2e0f2e0aea0aea0fdb0fdb0fda0fd90fd90fd80f2d0f2d0f2c0f2b0f2a0f29,0xf2f0f2f0dd50dd50dd50dd50dd50dd50dd50dd50fdc0fdc0fdc0c190ae80f2e,0xf310fdd0fdd015a015a015a03740f300f300f2f0f2f0f2f0f2f0f2f0f2f0f2f,0xfe20f380f380f370f370f360fe10f350f350fe00fe00fdf0fde0f320f320f32,0xfeb0feb0fea0fe90fe80fe701bc03a803a70f3a0f390fe60fe50fe40fe30fe2,0x18401840ff10ea20ea30f3e0ff00fef0fee0fed0fed0fec0df00f3d0f3c0f3c,0xff60ff60ff50ff40ff40ff30ff30ff20ff20f400f3f0f3f0b370b370b360184,0x100010000fff0ffe0ffd0ffd0f460ffc0ffb0ffb0ffa0ff90ff80ff80f430ff7,0xe110e11100610061005100510040f4c100310030f4a10021002100110011000,0x100b100b100a100a100a100a10090c5e100810080e150e140e14100710070e12,0x100f100e100e100d100d100d0a140a140a140a14100c100c0b2c0b2c100b100b,0x2831011101004fd04fd04fc04fb06ca06ca06c806c806c8100f100f100f100f,0x10151014101310120170016f016e016d016c016b016a01690168016702840283,0xb070f610f60101a01c903b1101903b010180f590f580f570f560f5510171016,0xb000b000a0f690f690f680f68101e101d101c101b101b00030f630f620b07,0x10261026102510251024102310221022102110210f700f7010201020101f101f,0x102d102d102d102c102b102b102b102a102a102a102910291028102710271026,0x10341034103310330f810f800f800f80103210321031103010301030102f102e,0x103c103b103a103a103a1039103810370f850f85103610361035103510351034,0x10441043104310421041104110401040103f103e103e103d0f8a0f8a0f8a103c,0x104a104a104910490f950f95034b034b10481048104710471046104510441044,0xac40ac40ac60ac60ac80ac8104f0f9c0f9c104e104d104c104c104b0f980f98]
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

def localPhase17 : Phase := ⟨208,16,210,6⟩
def refs17 : Array ℕ := #[0xeef0eee0eed0eec0eec0eeb0eeb0eea0eea09af0f9e09b009b1004e004f0ac4,0xefb0efb0fa50fa50ef80ef80ef60ef60ef40ef40fa40fa40fa20fa20fa00f9f,0xf030f030f030f030f010f010f0110500eff0eff0fa70fa70fa70fa60efd0efb,0xfaa0faa0faa0faa0faa0faa0faa0faa0faa0d890fa90fa90fa90fa90fa90f03,0xfad0d8a0d8a0f060f060f0602ff02ff02ff02ff0f050f050f050f050f050faa,0xfb20f0b0fb10f0a0f0a0f090f080f070f07105210520fae105110510d8b0d8b,0xd910d9100d300d300d2032d0d90032b032a032a0f0e0f0e0f0d0f0d0f0c0f0c,0x970096030603060f100f100f0f10540fb90fb80fb810530fb60d940d930d92,0x1056105610550f160f160f150f150f140f140f130f120f120f110f1100970097,0xbc00bc00e720bbe105810580d9a0d9a0e6e0d98105710570e6c0d960d950d95,0xccf0ccf0a9f0a9f1059105910590ccc0ccc0bc50cca0bc30bc30cc80bc20cc6,0x87f087e087e087e087e087d087d087d099009900cd30cd20cd2098d098d0cd0,0xbc60cd60cd60cd60cd60fbb0cd40cd40cd40cd40cd40cd40cd4087f087f087f,0xbcb0cda0cda0bc90cd90cd90bc80bc8105a0cd80cd80cd80bc60bc60bc60cd7,0x1fb0fc001fa0fbf00870fbe00860fbd00850fbc0084105b00820bcc0bcb0bcb,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bce0bce0fc201fc0fc1,0xd9d0d9d00ea00e800e800e700e700e600e600e500e400e30aa70aa60aa50a95,0x105e105d105c105c0bd80bd80ce10ce10da10da10e750e750d9f0e740d9e0d9e,0x1063106310631063106210621062106110611061106010601060105f105f105e,0xdaa0daa0daa0da90da90da80da80da80f1b0f1b106610651064106410641063,0xdaf106810680f1d0f1d0f1d106710670fc80fc80be20dac0dac0dac0dab0dab,0x106f106e106e106d106d106d106c106c106c106b106a10690e7f0e7f0daf0daf,0xf2210731072107210711071003f003f02d802d802d702d710701070106f106f,0xb7a0a650a660a670a680a680a6a0a6b0a6b0a6d0a6d0fce0a6f0e870db50db5,0xfd00fd00dbd0dbb0dbb0b710b710b730b730b750b760b770b780b7901310b7a,0xf290fd70fd60fd50fd40fd30f280f270f260f250f240f2310740fd20fd10fd1,0xf2e0f2e0aea0aea0fdb0fdb0fda0fd90fd90fd80f2d0f2d0f2c0f2b0f2a0f29,0xf2f0f2f0dd50dd50dd50dd50dd50dd50dd50dd50fdc0fdc0fdc0c190ae80f2e,0xf3210750fdd0fdd0fdd015a015903730f300f300f300f300f300f2f0f2f0f2f,0xfe310791079107810780f3710770fe10fe1107610760fe006bc0f330f330f33,0x107c107c0fea0fea0fe80fe801bc01bc01bb03a703a60f39107b0fe5107a0fe3,0x18401840ff10ea20ea30f3e0ff00fef0fef0fed0fed107e0df00f3d107d0f3c,0xf420ff60ff50ff40ff4107f107f0f410f410f400f3f0f3f0b370b370b360184,0x1084108410830f4910820f480f470f46108110810ffa0ffa10800ff80f430f43,0xe120e120e110e110e0f0e0f0e0f0f4d0f4d0f4c0f4b0f4a0f4a108610861085,0xb2c0b2c100b100b100b100b100a0c5f0c5f0c5e0c5d0e150e150e150e140e13,0x6c6108710870f4e0f4e0f4e0a150a150a150a150a140a140b2d0b2d0b2c0b2c,0x2831011101004fd04fc04fc04fb06c906c906c806c806c806c606c606c606c6,0x10151014101310120170016f016e016d016c016b016a01690168016702840283,0xb070f610f60101a01c903b1101903b010180f590f580f570f560f5510171016,0xb000b10890f690f690f680f68101d101d1088101b101b00030f630f620b07,0xf760f76108b108b10231023102210220f710f710f700f700f6f0f6f101f108a,0xf7c0f7c0f7c0f7c0f7b0f7a0f7a108d108d108d108c108c0f780f770f770f76,0x10351035103510340f820f820f810f810f810f80108f108f103110311031108e,0xf8b0f890f89103b103b103b109010900f870f860f860f850f850f8510361036,0xf920f910f910f900f901042109310931093109210910f8d0f8c0f8c0f8b0f8b,0xf970f970f960f960f950f95034b034b034a034a10951095109410450f920f92,0xac40ac40ac60ac60ac80ac80f9d0f9c0f9c104d104d104c109710960f980f98]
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

def localPhase18 : Phase := ⟨224,16,204,12⟩
def refs18 : Array ℕ := #[0xeef0eef0eed10980eec0eeb0eeb0eea0eea0abf0d050ac00ac10ac20ac30ac4,0xefb0efb0fa50fa50ef80ef80ef60d7e0d7c0d7c0d7a0d7a0d780d780ef10ef1,0xf030f030f030f020f010d860d860d840d840d840d820d820d820efd0efd1099,0xba10ba10ba10d890d890d890d890d890d890d890fa90fa90fa90f040f040f03,0xd8b109a109a0d8a0d8a0d8a02fe02fe02fe02ff02ff02ff02ff0f050f050ba1,0xf0c109c0f0b109b109b0bad0e640bab0bab0d8e0d8e0d8d0e620e620d8c0d8c,0xe680d910e660e6600d200d20d900d90109f032a03290f0e109e109e109d109d,0xa950aa40aa30aa30bbc0bbc0bbb0bba0bba0bb80bb80bb70bb70d940d930d93,0x10561056105510a110a110a010a00f140f140f130f120a970a960a960a950a95,0xcc60cc60cc50e720e710e710e700e700e6f0e6e0e6d0e6d0e6c0e6c0e6b0e6b,0xcd00cd00ccf0ccf10a20cce0cce0ccd0ccd0ccc0ccb0cca0cca0cc90cc80cc7,0xcd4087f087f087f087f087e087e087e087d087d10a30cd30cd30cd20cd20cd1,0xcd70cd60cd60cd60cd60cd60cd50cd50cd50cd50cd50cd50cd40cd40cd40cd4,0x10a503040304030303030303007c10a410a40cd80cd80cd80cd70cd70cd70cd7,0x1fb0fc001fa0fbf00870fbe00860fbd00850fbc0084105b0082008200800080,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bcf0bce0fc201fc0fc1,0xd9d0d9d0e7300e810a600e700e700e600e600e500e400e300e200e103350a95,0x10ab10ab10aa10aa10a90ce20ce110a80e760e760e750e750e740e740d9e10a7,0xe7b0e7a0e7a0e7a0e790e780e780e770e770e7710ad10ad10ad10ac10ac10ab,0xdac0dac0dab0dab0daa0daa0daa0da90da90da910ae10ae10ae106610660e7b,0xe7f10b210b110b110b1106810b010af10af10af106710670fc80be20be20dac,0xe8410b710b710b610b610b610b510b410b410b310b30e810e800e800e800e7f,0x107310731072107210b810b8003e003e003d003d02d602d6056505650e840e84,0x1310a650a660a670a680a690a6a0a6b0a6c0a6d0a6d0a6f0a6f0e870db50e86,0xfd00fd00dbd0dbc0dbb10b90b710b730b730b750b760b770b780b790a640131,0xf290fd70fd60fd50fd40fd30f280f270f260f250f240f2310740fd210ba0fd1,0xf2e0f2e0aea0aea0fdb0fdb0fda0fd90fd90fd80f2d0f2d0f2c0f2b0f2a0f29,0xf300f2f0dd50dd50dd50dd50dd50dd50dd50dd50fdc0fdc0fdc0c190ae80f2e,0xf33040b107510750fdd0fdd015803730373037303730f300f300f300f300f30,0xfe310be10be10bd10bd107810771077107710bc10bc107606bb10bb10bb0f33,0xb13107c10c10fea10c010c010bf10bf01bb01bb03a603a6107b107b107a107a,0x18401840ff10ea20ea30ea30ff00fef0fef10c310c3107e0ea110c2107d107d,0xf420f4210c710c60ff4107f107f0f410f4110c510c410c40ff10b370b360184,0x1085108510cd10cc1082108210cb0f4710ca108110c910c91080108010c810c8,0xebc0e130e130e120eba0e100e1010d110d10f4d10d00f4b0f4b10cf10cf10ce,0xb2d0c620c610c610c610c610c600c600c600c5f0ebe0ebe0c5d0c5d0e150ebc,0x7e8090309030903090309030a170a170a170b2e0b2e0b2e0b2e0b2e0b2d0b2d,0x28304ff04fe06cc06cb06cb06ca06c906c906c806c706c706c607e807e807e8,0xf520f510f500f4f0170016f016e016d028a0289028802870286028502840283,0xb070f610f600f5f0f5e0f5d0f5c0f5b0f5a0f590f580f5710d310d20f540f53,0xf6b0f6b0f6a0f6910d40f680f680f670f670f660f650f640f630f630f620b07,0xf7610d810d710d710d610d60f720f720f710f7110d510d50f6f0f6e0f6c0f6c,0x10dd0f7d0f7d0f7d10dc10dc0e3f10db10db10db10da10da10da10d910d90f76,0xe490e490f840f840f830f830f830f820f820f8210de10de10de0f7f0f7f10dd,0xf8c10e210e110e110e10e4d10e010e010df10df0f870f870f870f860e4a0e49,0x10e910e810e810e710e710e710e610e510e510e410e40f8e10e310e310e30f8c,0xf970f970f9610eb012301230122024003e403e40f940f9410ea0f9310e910e9,0xac40ac40ac60ac60ac80ac80f9d0f9c0bfb0e5e0e5e0f9a0f9a0f9910ec10ec]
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

def localPhase19 : Phase := ⟨240,16,204,12⟩
def refs19 : Array ℕ := #[0xeef0eef0eed10980eec10ef0eeb10ee0eea10ed0d050ac00ac10ac20ac30ac4,0xefb0efb0fa50fa50ef80ef810f20d7e10f10d7c10f00d7a0d780d780ef10ef1,0xf030f030f020f020f010d860d860d840d840d840d820d820d820efd0efd1099,0xba20ba10ba10ba10ba10ba10ba10ba10ba10ba10f040f040f040f040f040f03,0xd8c0e61109a109a109a0d8a0077007702fe02fe02fe02fe02ff02ff02ff0ba2,0x109d10f4109c10f3109b0cb50e640e640e640e630e630d8e02fb0e620e620e62,0xe680e680e670e660e650e6500d100d1109f109f10f603290328109e10f510f5,0xa950aa40aa30aa30bbc0bbc0bbb0bba0bba0cbb0cbb0bb70bb70e6a0e690d93,0x10f810f810f710a110a110a010a0105410540f0f0f100a970a960a960a950a95,0xcc70cc710fd0cc510fc0e7110fb10fb0e6f0e6f10fa0e6d10f910f90e6b0e6b,0xcd10cd10cd10cd0110210a210a2110111010ccd110011000ccb10ff0cc910fe,0xcd50cd40cd40cd4087f087f087f087f087e087e110410a310a30cd30cd31103,0x110711061106110611061106110511051105110511050cd50cd50cd50cd50cd5,0x10a50304030403030303030310a410a410a40cd8110811080cd70cd70cd70cd7,0x1fb0fc001fa0fbf00870fbe00860fbd00850fbc0084105b0082008200800080,0xa950aa40aa20aa2033403340bd303330bd20bd10bd00bcf0bce0bcd01fc01fc,0xd9d110a0e7300e810a600e7110900e600e600e500e400e300e200e103350a95,0x11101110110f110f110e110d10a810a80e76110c110b110b0e740e7410a710a7,0x111511150e7b0e7b111411141114111311131113111211121112111111111110,0xbe20be20be20dac0dac0dac0dab0dab0daa0daa111711161116111610ae1115,0xe801119111910b210b210b211181118111810b010b010af10af0e7e0e7d0e7d,0x56411211120111f111f111f111e111e10b5111d111d111c111b111a111a111a,0x107311261125112510b810b8003e112411231123003c003c1122112205640564,0x1310a650a660a670a680a690a6a0a6c0a6c0a6d0a6e0a6f0a6f0a710e860e86,0x11280fd00dbd0dbc0dbb10b90b7111270b730b750b760b770b780b790a640131,0xf290fd70fd60fd50fd40fd30f280f270f260f250f240f2310740fd210ba0fd1,0xf2e0f2e0aea0aea0fdb0fdb0fda0fd90fd90fd80f2d0f2d0f2c0f2b0f2a0f29,0xf300f300dd60dd60dd60dd50dd50dd50dd50dd50fdc0fdc0fdc0c190ae80f2e,0x10bb05b4040b040b107510750274037203720372037303730373037303730f30,0x107a07d310be07d510bd10bd06b606b706b706b906b910bc06ba05b305b310bb,0xb130b1310c110c10b1510c00b170b171129112901ba01ba0422042204210421,0x18401840ff10ea20ea30ea30ea40dfa0fef10c310c30d240ea110c20b11107d,0x112b112b10c710c610c6112a107f0f410f4110c510c410c40ff10ff101840184,0x10ce10ce1133113211311131113010cb112f10ca112e112e112d112d112c10c8,0xebd0ebc0ebc0e130ebb0eba0eba1138113810d1113710d010d0113611351134,0xb2e0c630c620c620c620c620c610c610c610c600d3f0d3f0ebe0ebe0c5d0ebd,0x7e7090309030903090309030a170a170a170a170a170a170a170b2e0b2e0b2e,0x28304ff04fe06cc06cb06cb06ca06c906c906c806c706c706c607e807e707e7,0xf520f510f500f4f0170016f016e016d028a0289028802870286028502840283,0xb070f610f600f5f0f5e0f5d11390f5b0f5a0f590f580f5710d310d20f540f53,0x113c113c0f6a0f6910d40f68113b0f670f670f660f650f640f63113a0f620b07,0x10d810d810d710d710d6114111401140113f113f10d510d5113e113d0f6c0f6c,0x1146114610dd10dd114511450ed0114411441144114311431143114210d910d8,0xe4b0e4a0e4a0e490e490e490f840f840f830f83114811471147114710de1146,0x10e3114b0ed9114a114a114a11491149114910e010e010e010df10df0e4b0e4b,0x1151115011500ee00ee00ee0114f114f10e6114e114e114e114d114c114c114c,0x1153115310eb10eb012311520121023f023e023e03e303e310ea10ea11511151,0xac40ac50ac60ac70ac80ac80f9d0f9c0bfb0e5e0aca0f9a0f9a115410ec10ec]
def localHeights19 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs19 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_0 : ∀ i : Fin 32, refOK localPhase19 refs19 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_32 : ∀ i : Fin 32, refOK localPhase19 refs19 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_64 : ∀ i : Fin 32, refOK localPhase19 refs19 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_96 : ∀ i : Fin 32, refOK localPhase19 refs19 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_128 : ∀ i : Fin 32, refOK localPhase19 refs19 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_160 : ∀ i : Fin 32, refOK localPhase19 refs19 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_192 : ∀ i : Fin 32, refOK localPhase19 refs19 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_224 : ∀ i : Fin 32, refOK localPhase19 refs19 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_256 : ∀ i : Fin 32, refOK localPhase19 refs19 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_288 : ∀ i : Fin 32, refOK localPhase19 refs19 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_320 : ∀ i : Fin 32, refOK localPhase19 refs19 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_352 : ∀ i : Fin 32, refOK localPhase19 refs19 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_384 : ∀ i : Fin 32, refOK localPhase19 refs19 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_416 : ∀ i : Fin 32, refOK localPhase19 refs19 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_448 : ∀ i : Fin 32, refOK localPhase19 refs19 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_480 : ∀ i : Fin 32, refOK localPhase19 refs19 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_512 : ∀ i : Fin 32, refOK localPhase19 refs19 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_544 : ∀ i : Fin 32, refOK localPhase19 refs19 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_576 : ∀ i : Fin 32, refOK localPhase19 refs19 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_608 : ∀ i : Fin 32, refOK localPhase19 refs19 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_640 : ∀ i : Fin 32, refOK localPhase19 refs19 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_672 : ∀ i : Fin 32, refOK localPhase19 refs19 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_704 : ∀ i : Fin 32, refOK localPhase19 refs19 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked19_736 : ∀ i : Fin 32, refOK localPhase19 refs19 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked19 (i : ℕ) (hi : i < 768) : refOK localPhase19 refs19 i := by
  by_cases h0 : i < 32
  · have hh := refChecked19_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked19_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked19_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked19_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked19_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked19_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked19_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked19_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked19_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked19_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked19_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked19_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked19_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked19_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked19_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked19_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked19_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked19_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked19_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked19_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked19_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked19_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked19_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked19_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked19 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase19 localHeights19 i := by
  have ok := refChecked19 i hi
  have eq : localGrid.bin 6 1 localPhase19 i = packedBin (refAt refs19 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights19
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass19 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights19 i).1+(localHeights19 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((168:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((108:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((132:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((120:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          by_cases hcut4 : φ ≤ ((224:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
              91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
              91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((144:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((156:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((156:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hφ hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
              91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((156:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hφ hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
              91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((204:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((192:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((180:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((224:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
              91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
              91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((224:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((210:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
            91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : φ ≤ ((208:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hL2.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : φ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hL3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
            91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase19.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase19,localGrid] using And.intro hR3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase19 localHeights19
            91371 checked19 mass19 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
