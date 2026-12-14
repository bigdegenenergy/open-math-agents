import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
  | 0 => #[0x3f0e00,0x400e00,0xa000a400d01,0x110011400d02,0x180017400d03,0x1f001d400d04,0x250022400d05,0x2b0027410d06,0x30002c410d07,0x35002f410c08,0x35002f420c08,0x3a0033420c09,0x3f0037420c0a,0x3f0037430c0a,0x44003b430c0b,0x49003e440c0c,0x4e0041440c0d,0x4e0041450c0d,0x520042450b0e,0x520042460b0e,0x570044460b0f,0x5b0047470b10,0x5b0047480b10,0x600049480b11,0x65004a490b12,0x65004a4a0b12,0x6700484a0a13,0x6700484b0a13,0x6b00494b0a14,0x6b00494c0a14,0x70004a4c0a15,0x70004a4d0a15,0x70004a4e0a15,0x74004b4e0a16,0x7100464f0916,0x710046500916,0x750047500917,0x750047510917,0x720041520817,0x720041530817,0x6e003a530717,0x6a003a530716,0x6a003a520716,0x66003a520715,0x620033520615,0x5f0033510614,0x5b0032510613,0x5b0032500613,0x570032500612,0x5700324f0612,0x53002b4f0512,0x50002b4f0511,0x50002b4e0511,0x4c002b4e0510,0x4c002b4d0510,0x48002a4d050f,0x48002a4c050f,0x44002a4c050e,0x44002a4b050e,0x4100294b050d,0x4100294a050d,0x3a00224a040c,0x36002249040b,0x32002148040a]
  | 1 => #[0x2e0020470409,0x2a001e460408,0x270019460308,0x230018450307,0x1f0017450306,0x1f0017440306,0x1b0015440305,0x1b0015430305,0x170012430304,0x170012420304,0x12000f420303,0xd000c420302,0xd000c410302,0x70007410301,0x70006400201,0x400200,0x3f0200,0x3e0200,0x3e0201,0x3d0201,0x3d0202,0x3c0202,0x3c0103,0x3c0104,0x3b0104,0x3b0105,0x3a0105,0x3a0106,0x390107,0x390108,0x380109,0x380009,0x38000a,0x37000b,0x37000c,0x37000d,0x36000e,0x36000f,0x360010,0x370011,0x370012,0x370013,0x380013,0x380014,0x380015,0x390015,0x3a0015,0x3a0016,0x3000093b0116,0x3400093c0117,0x3600093d0117,0x3700093e0117,0x4a00133f0217,0x4b0013400217,0x4b0013410217,0x4b0013420217,0x56001c420317,0x56001c430317,0x53001c430316,0x53001c440316,0x51001c450315,0x580024460415,0x550024460414,0x520024470413]
  | 2 => #[0x4f0024470412,0x53002b470512,0x50002b470511,0x4c002b470510,0x48002a47050f,0x44002a47050e,0x41002947050d,0x3f002d47060c,0x3b002b47060b,0x3b002b46060b,0x37002946060a,0x320027460609,0x320027450609,0x2e0025450608,0x2f0027450708,0x2a0024450707,0x250021440706,0x20001d440705,0x20001d430705,0x1b0019430704,0x1b0019420704,0x150014420703,0xf000f420702,0xf000f410702,0x90008410701,0x90009400801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0801,0x3d0802,0x3c0802,0x3b0803,0x3b0904,0x3a0904,0x3a0905,0x390905,0x390906,0x380906,0x370907,0x370908,0x360908,0x360909,0x350909,0x350a0a,0x340a0a,0xe0008340a0b,0x330a0b,0x16000e330a0c,0xd0006320a0c,0x1d0013320a0d,0x16000d310a0d,0x230017310a0e,0x1d0013300a0e,0x28001b300a0f,0x2400172f0a0f,0x3100222f0b10,0x2d001f2e0b10,0x3600262e0b11,0x3200232d0b11,0x3b00292d0b12,0x3800262c0b12,0x3f002b2c0b13]
  | 3 => #[0x3d00292b0b13,0x44002e2b0b14,0x4500302a0c14,0x4c00352a0c15,0x4a0033290c15,0x510037290c16,0x4f0035280c16,0x59003d280d17,0x5b003f290d17,0x6000442a0e17,0x6200462b0e17,0x6400472c0e17,0x5d00432c0e16,0x5f00452d0e16,0x6100472e0e16,0x5b00432e0e15,0x5d00442f0e15,0x5f00482f0f15,0x610049300f15,0x5d0047310f14,0x5e0048320f14,0x580044320f13,0x5a0046330f13,0x560044340f12,0x580046350f12,0x540044351011,0x560046361011,0x4f0041361010,0x520043371010,0x4e004138100f,0x4a003e39100e,0x43003939100d,0x46003c3a100d,0x3f00373a100c,0x4200393b100c,0x3c00343b100b,0x3900333c110a,0x32002d3c1109,0x3600303d1109,0x2f002b3d1108,0x2c00283e1107,0x2500223e1106,0x1d001b3e1105,0x2200203f1105,0x1b00193f1104,0x1200113f1103,0x200023f1102,0x300033f1202,0x3f1201,0x3f1200,0x3e1202,0x3e1203,0x1400123e1204,0x700063d1204,0x1700153d1205,0x1a00183c1206,0x2500223c1307,0x2900253b1308,0x2d00283a1309,0x31002c39130a,0x39003239130b,0x36002f38130b,0x3d003638130c,0x3a003337130c]
  | 4 => #[0x3f003636130d,0x46003c36130e,0x44003a35130e,0x48003d34130f,0x4d0041331310,0x4f0043331410,0x4c0040321410,0x540046321411,0x510044311411,0x590049311412,0x560048301412,0x5c004b2f1413,0x5a00492e1413,0x61004e2e1414,0x5f004d2d1414,0x6400502c1415,0x62004e2b1415,0x60004c2a1415,0x6700512a1416,0x660050291416,0x660051281516,0x6d0056281517,0x680052291516,0x62004f291615,0x6400512a1615,0x5c004b2a1614,0x5e004d2b1614,0x5700472b1613,0x5900492c1613,0x5100432c1612,0x5300452d1612,0x4b003f2d1611,0x4e00412e1611,0x46003b2e1610,0x48003d2f1610,0x4000362f160f,0x42003930160f,0x3a003130160e,0x3d003431160e,0x34002c31160d,0x37002f32160d,0x2d002732160c,0x31002b33160c,0x27002133160b,0x2b002534160b,0x1f001b34160a,0x24002035160a,0x170013351609,0x1d001a361609,0xb0008361608,0x160012371608,0x371607,0x381606,0x391606,0x391605,0x3a1605,0x3a1604,0x3b1604,0x3b1703,0x3c1702,0x3d1702,0x3d1701,0x3e1701,0x3e1700]
  | 5 => #[0x3f1700,0x401700,0xb000b401701,0xb000b411701,0x140013411702,0x1b001b421703,0x220021421704,0x290028421705,0x290028431705,0x30002e431706,0x360033431707,0x3c0039431708,0x3c0039441708,0x43003e441709,0x49004344170a,0x4f004844170b,0x54004d44170c,0x5a005244170d,0x60005644170e,0x66005b44170f,0x6c005f441710,0x6c005f431710,0x710063431711,0x770067431712,0x770067421712,0x7d006a421713,0x82006e411714,0x880072411715,0x880072401715,0x8700703f1715,0x8d00743f1716,0x8b00733e1716,0x8a00723d1716,0x9000753d1717,0x8f00743c1717,0x8d00733b1717,0x8c00723a1717,0x8b0071391717,0x89006f381717,0x88006e371717,0x86006d361717,0x85006c351717,0x7f0068351716,0x7d0066351616,0x7c0064341616,0x750060341615,0x74005f331615,0x6d005a331614,0x660056331613,0x640054321613,0x5e004f321612,0x57004a321611,0x520046331610,0x4a004033160f,0x42003a33160e,0x3d003534160d,0x34002e34160c,0x2f002935160b,0x29002436160a,0xb0009381607,0x391505,0x3a1505,0x3a1504,0x3b1504]
  | 6 => #[0x3b1503,0x3c1502,0x3d1502,0x3d1501,0x3e1501,0x3e1500,0x3f1500,0x401500,0xb000b401501,0xb000b411501,0x130013411502,0x130013421502,0x1b001a421503,0x220021431504,0x290027441505,0x2f002d451506,0x350032461507,0x3b0038461508,0x3b0037471408,0x41003c471409,0x41003c481409,0x47004148140a,0x47004149140a,0x4c004549140b,0x4c00454a140b,0x52004a4a140c,0x58004e4b140d,0x5d00524c140e,0x6300564d140f,0x68005a4d1410,0x68005a4e1410,0x6e005e4e1411,0x7300624f1412,0x7200604f1312,0x7700634f1313,0x770063501313,0x7d0066501314,0x820069501315,0x820069511315,0x88006c511316,0x8d006e511317,0x8c006b501217,0x8c006b4f1217,0x8c006b4e1217,0x8c006b4d1217,0x8a00684c1117,0x8400664c1116,0x8400664b1116,0x8400664a1116,0x7f00644a1115,0x7f0064491115,0x7f0064481115,0x7a0061481114,0x7a0061471114,0x74005e471113,0x73005c461013,0x6e0059461012,0x6e0059451012,0x680056441011,0x630053441010,0x630053431010,0x5e005043100f,0x5e005042100f,0x59004c42100e]
  | 7 => #[0x54004941100d,0x520047410f0d,0x4d0043410f0c,0x480040400f0b,0x42003b400f0a,0x3d0037400f09,0x3a00343f0f09,0x3400303f0f08,0x2e002a3f0f07,0x2700243f0e06,0x20001e3f0e05,0x1900183f0e04,0x10000f3f0e03,0x3f0e02,0x3f0e01,0x3f0d00,0x400d00,0xa0009400c01,0x110011400c02,0x180017400c03,0x1e001c400c04,0x240022400c05,0x2a0027410c06,0x2f002b410c07,0x34002e410b08,0x34002e420b08,0x390032420b09,0x3e0036420b0a,0x3e0036430b0a,0x430039430b0b,0x48003c440b0c,0x4d003f440b0d,0x4d003f450b0d,0x50003f450a0e,0x50003f460a0e,0x550041460a0f,0x590043470a10,0x590043480a10,0x5e0045480a11,0x620047490a12,0x6200474a0a12,0x6400444a0913,0x6400444b0913,0x6900454b0914,0x6900454c0914,0x6d00454c0915,0x6d00454d0915,0x6d00454e0915,0x6e00404e0816,0x6e00404f0816,0x6e0040500816,0x720041500817,0x720041510817,0x6e003a510717,0x6e003a520717,0x690033530617,0x660033530616,0x660033520616,0x5e002c520515,0x5a002c510514,0x57002c510513,0x57002c500513,0x53002b500512,0x4f00244f0412]
  | 8 => #[0x4b00244f0411,0x4b00244e0411,0x4800234e0410,0x4800234d0410,0x4400234d040f,0x4400234c040f,0x4100234c040e,0x3c001b4b030e,0x39001b4b030d,0x39001b4a030d,0x36001b4a030c,0x32001b49030b,0x2f001a48030a,0x2b001a470309,0x240012460208,0x200012450207,0x1d0011450206,0x1d0011440206,0x190010440205,0x190010430205,0x15000f430204,0x15000f420204,0x10000d420203,0xa0007420102,0xa0007410102,0x60005410101,0x60005400101,0x400100,0x3f0100,0x3e0100,0x3e0101,0x3d0101,0x3d0102,0x3c0002,0x3c0003,0x3c0004,0x3b0004,0x3b0005,0x3a0005,0x3a0006,0x390007,0x390008,0x1c0005370113,0x200006380113,0x240006380114,0x270007380115,0x290008390115,0x2c00083a0115,0x2e00083a0116,0x3e00113a0216,0x4000123b0216,0x4500123c0217,0x4600123d0217,0x51001b3d0317,0x53001b3e0317,0x54001c3f0317,0x56001c400317,0x56001c410317,0x5e0024420417,0x5e0024430417,0x5b0024430416,0x5b0024440416,0x580024450415,0x5e002c450515]
  | 9 => #[0x5e002c460515,0x5a002c460514,0x57002c470513,0x570032470612,0x530032470611,0x4f0031470610,0x4b003047060f,0x47002f47060e,0x4a003447070e,0x46003347070d,0x41003147070c,0x3d002f47070b,0x3d002f46070b,0x38002d46070a,0x34002a460709,0x34002a450709,0x310029450808,0x2c0026450807,0x260022440806,0x21001e440805,0x21001e430805,0x1c001a430804,0x1c001a420804,0x160015420803,0x10000f420802,0x10000f410902,0x90009410901,0x90009400901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0901,0x3d0902,0x3c0902,0x3b0a03,0x3b0a04,0x3a0a04,0x3a0a05,0x390a05,0x390a06,0x380a06,0x370a07,0x370a08,0x360a08,0x360a09,0x350a09,0x90004350b0a,0x340b0a,0x13000c340b0b,0x60002330b0b,0x1a0012330b0c,0x13000b320b0c,0x210017320b0d,0x1b0012310b0d,0x26001b310b0e,0x220017300b0e,0x2c001f300b0f,0x28001b2f0b0f,0x3400262f0c10,0x3000232e0c10,0x3900292e0c11,0x3600262d0c11,0x3e002c2d0c12]
  | 10 => #[0x3b002a2c0c12,0x43002f2c0c13,0x40002d2b0c13,0x4800322b0c14,0x4800332a0d14,0x4f00382a0d15,0x4d0036290d15,0x54003b290d16,0x520039280d16,0x5c0041280e17,0x5e0043290e17,0x6300482a0f17,0x6500492b0f17,0x66004b2c0f17,0x6000472c0f16,0x6200482d0f16,0x64004a2e0f16,0x5d00462e0f15,0x61004a2f1015,0x63004c301015,0x5f004a311014,0x61004b321014,0x5a0047321013,0x5c0049331013,0x580046341012,0x5a0048351012,0x530045371110,0x4f004338110f,0x4b004039110e,0x44003b39110d,0x47003d3a110d,0x4100383a110c,0x43003b3b110c,0x3d00363b110b,0x3600323d1209,0x30002c3d1208,0x2c00293e1207,0x2500233e1206,0x1d001b3e1205,0x2300213f1205,0x1b001a3f1204,0x1200113f1203,0x3f1300,0x3f1301,0x3e1302,0x300033e1303,0x1400133e1304,0x900073d1304,0x1700163d1305,0x1b00193c1306,0x32002d39140a,0x3a003439140b,0x37003138140b,0x3e003738140c,0x3c003437140c,0x40003836140d,0x48003e36140e,0x45003c35140e,0x4a003f34140f,0x6200502e1514,0x60004f2d1514,0x6600522c1515,0x6400502b1515,0x62004f2a1515]
  | 11 => #[0x6900542a1516,0x6f0058281617,0x680053281616,0x690055291616,0x26002135170a,0x190015351709,0x1f001b361709,0xe000b361708,0x170014371708,0x371707,0x381706,0x391706,0x391705,0x3a1705,0x3a1704,0x3b1704,0x89006e391617,0x88006d381617,0x86006c371617,0x85006b361617,0x83006a351617,0x33002c34150c,0x2e002835150b,0x23001e35150a,0x28002336150a,0x1c0018361509,0x140011371508,0x90006381507,0x381506,0x391506,0xb000b411401,0x130013411402,0x130013421402,0x1a001a421403,0x210020431404,0x280026441405,0x2f002c451406,0x350032461407,0x3b0037461408,0x57004d4b130d,0x5c00514c130e,0x6200554d130f,0x6700594d1310,0x6700594e1310,0x6d005c4e1311,0x7b0064501214,0x810066501215,0x810066511215,0x860069511216,0x8c006b511217,0x8a0068501117,0x8a00684f1117,0x8a00684e1117,0x8a00684d1117,0x8300634b1016,0x8300634a1016,0x7d00614a1015,0x7d0061491015,0x7d0061481015,0x78005e481014,0x78005e471014,0x73005c471013,0x6c0057450f12,0x670054440f11]
  | 12 => #[0x620051440f10,0x620051430f10,0x5d004e430f0f,0x5d004e420f0f,0x58004b420f0e,0x510045410e0d,0x4c0042410e0c,0x47003e400e0b,0x41003a400e0a,0x3c0036400e09,0x3900333f0e09,0x33002f3f0e08,0x2d002a3f0e07,0x20001d3f0d05,0x1800173f0d04,0x10000f3f0d03,0x3f0d02,0x3f0d01,0x3f0c00,0x400c00,0x90009400b01,0x110010400b02,0x170016400b03,0x1e001c400b04,0x230021400b05,0x290026410b06,0x2f002a410b07,0x33002d410a08,0x33002d420a08,0x380030420a09,0x3d0034420a0a,0x3d0034430a0a,0x420037430a0b,0x47003a440a0c,0x4b003d440a0d,0x4b003d450a0d,0x4e003c45090e,0x4e003c46090e,0x53003e46090f,0x57003f470910,0x57003f480910,0x5c0041480911,0x600042490912,0x5d003e4a0812,0x62003e4a0813,0x62003e4b0813,0x66003f4b0814,0x66003f4c0814,0x6a00404c0815,0x6a00404d0815,0x66003a4e0715,0x6a003a4e0716,0x6a003a4f0716,0x6a003a500716,0x6e003a500717,0x690033510617,0x690033520617,0x64002c530517,0x61002c530516,0x61002c520516,0x580024520415,0x550024510414,0x520024510413,0x520024500413]
  | 13 => #[0x4c001c500313,0x49001c500312,0x49001c4f0312,0x46001b4f0311,0x46001b4e0311,0x43001b4e0310,0x43001b4d0310,0x40001b4d030f,0x40001b4c030f,0x3c001b4c030e,0x3700134b020e,0x3400134b020d,0x3400134a020d,0x3100134a020c,0x2e001349020b,0x2b001248020a,0x210009470109,0x1f0009460108,0x1c0009450107,0x190009450106,0x190009440106,0x150009440105,0x150009430105,0x120009430104,0x120009420104,0x420003,0x420002,0x410002,0x410001,0x400001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0001,0x3d0002,0x36010e,0x36010f,0x360110,0x110002370111,0x170003370112,0x2d000e370213,0x30000f380213,0x34000f380214,0x370010380215,0x390011390215,0x430019390315,0x45001a3a0315,0x49001a3a0316,0x4b001a3b0316,0x4f001b3c0317,0x5900233d0417,0x5b00243e0417,0x5c00243f0417,0x5e0024400417,0x5e0024410417,0x64002c410517,0x64002c420517,0x64002c430517,0x61002c430516,0x61002c440516,0x620033450615,0x620033460615,0x5f0033460614]
  | 14 => #[0x5b0032470613,0x5e0039470713,0x5a0038470712,0x560037470711,0x520037470710,0x4e003547070f,0x4c003847080e,0x48003647080d,0x43003447080c,0x3f003247080b,0x3f003246080b,0x3a002f46080a,0x35002d460809,0x37002f450909,0x32002b450908,0x2d0027450907,0x270023440906,0x22001f440905,0x22001f430905,0x1c001a430904,0x1c001a420904,0x160015420903,0x100010420a02,0x100010410a02,0x90009410a01,0x90009400a01,0x400a00,0x3f0a00,0x3e0a00,0x3e0a01,0x3d0a01,0x3d0a02,0x3c0a02,0x3b0b03,0x3b0b04,0x3a0b04,0x3a0b05,0x390b05,0x390b06,0x380b06,0x370b07,0x370b08,0x360b08,0x360b09,0x350b09,0xf0009350c0a,0x340c0a,0x170010340c0b,0xe0008330c0b,0x1e0016330c0c,0x170010320c0c,0x24001a320c0d,0x1f0015310c0d,0x29001e310c0e,0x25001a300c0e,0x2f0022300c0f,0x2b001f2f0c0f,0x3700292f0d10,0x3300262e0d10,0x3c002c2e0d11,0x39002a2d0d11,0x4100302d0d12,0x3e002d2c0d12,0x4600332c0d13]
  | 15 => #[0x4300302b0d13,0x4b00362b0d14,0x4b00372a0e14,0x52003c2a0e15,0x50003a290e15,0x57003e290e16,0x55003d280e16,0x5f0045280f17,0x610046290f17,0x65004b2a1017,0x67004c2b1017,0x69004e2c1017,0x62004a2c1016,0x64004b2d1016,0x66004d2e1016,0x5f00492e1015,0x61004c311114,0x63004e321114,0x5c004a321113,0x5e004b331113,0x5a0049341112,0x5c004a351112,0x550046351111,0x570048361111,0x510043361110,0x50004438120f,0x4c004239120e,0x46003d39120d,0x48003f3a120d,0x42003a3a120c,0x44003c3b120c,0x3e00373b120b,0x3a00343c120a,0x33002e3c1209,0x1e001c3e1305,0x2300213f1305,0x1b001a3f1304,0x1300123f1303,0x400043f1302,0x1500143e1404,0xa00093d1404,0x1800163d1405,0x1c001a3c1406,0x2500223c1407,0x2900263b1408,0x2e00293a1409,0x4b004134150f,0x500044331510,0x4e0042321510,0x550048321511,0x530046311511,0x5a004b311512,0x580049301512,0x5d004d2f1513,0x5b004b2e1513,0x4a003f2f1710,0x4100382f170f,0x44003a30170f,0x3b003330170e,0x3e003631170e,0x35002e31170d,0x38003132170d,0x2f002832170c,0x32002c33170c]
  | 16 => #[0x28002333170b,0x2c002734170b,0x21001c34170a,0x8a00713e1616,0x89006f3d1616,0x8e00733d1617,0x8d00723c1617,0x8c00703b1617,0x8a006f3a1617,0x49003e33150f,0x41003833150e,0x3c003434150d,0x3a1404,0x3b1404,0x3b1403,0x3c1402,0x3d1402,0x3d1401,0x3e1401,0x3e1400,0x3f1400,0x401400,0xb000b401401,0x340031461307,0x3a0036461308,0x3a0036471308,0x40003b471309,0x40003b481309,0x46004048130a,0x46004049130a,0x4b004449130b,0x4b00444a130b,0x5100494a130c,0x6600574e1210,0x6b005a4e1211,0x71005e4f1212,0x7600614f1213,0x760061501213,0x840066511116,0x8a0068511117,0x8800654f1017,0x8800654e1017,0x8800654d1017,0x8800654c1017,0x8300634c1016,0x7b005e4a0f15,0x7b005e490f15,0x7b005e480f15,0x76005c480f14,0x76005c470f14,0x710059470f13,0x710059460f13,0x6c0057460f12,0x6a0054450e12,0x650051440e11,0x60004f440e10,0x60004f430e10,0x5b004c430e0f,0x5b004c420e0f,0x560049420e0e,0x46003d400d0b,0x400039400d0a,0x3b0035400d09,0x3800323f0d09]
  | 17 => #[0x32002d3f0d08,0x2d00293f0d07,0x2600233f0d06,0x1f001d3f0c05,0x1800163f0c04,0xf000e3f0c03,0x3f0c02,0x3f0c01,0x3f0b00,0x400b00,0x100010400a02,0x170016400a03,0x1d001b400a04,0x230020400a05,0x280025410a06,0x2e0029410a07,0x32002b410908,0x32002b420908,0x37002f420909,0x3c003242090a,0x3c003243090a,0x40003543090b,0x45003744090c,0x4a003a44090d,0x48003645080d,0x4c003845080e,0x4c003846080e,0x51003a46080f,0x55003b470810,0x55003b480810,0x59003d480811,0x5a0038490712,0x5a00384a0712,0x5e00394a0713,0x5e00394b0713,0x6200394b0714,0x6200394c0714,0x66003a4c0715,0x66003a4d0715,0x6200334e0615,0x6600334e0616,0x6600334f0616,0x660033500616,0x690033500617,0x64002c510517,0x64002c520517,0x5e0024530417,0x5b0024530416,0x5b0024520416,0x53001c520316,0x51001c520315,0x4e001c510314,0x4c001c510313,0x430013500213,0x410013500212,0x4100134f0212,0x3e00134f0211,0x3e00134e0211,0x3c00134e0210,0x3c00134d0210,0x2f00094d010f,0x2f00094c010f,0x2d00094c010e,0x2d00094b010e]
  | 18 => #[0x2b00094b010d,0x2b00094a010d,0x2900094a010c,0x26000949010b,0x24000948010a,0x48000a,0x470009,0x460008,0x450007,0x450006,0x440006,0x440005,0x430005,0x430004,0x420004,0x38010a,0x37010b,0x37010c,0x37010d,0x36020e,0x10000336020f,0x190007360210,0x24000b370211,0x320014370312,0x370016370313,0x3a0017380313,0x3d0018380314,0x410018380315,0x4b0021390415,0x4d00223a0415,0x5000223a0416,0x5200233b0416,0x5700233c0417,0x5e002b3c0517,0x5f002b3d0517,0x61002c3e0517,0x63002c3f0517,0x64002c400517,0x690033410617,0x690033420617,0x690033430617,0x660033430616,0x660033440616,0x6a003a440716,0x66003a450715,0x66003a460715,0x620039460714,0x62003e470813,0x5d003e470812,0x59003d470811,0x51003a47080f,0x53003e47090f,0x4e003c47090e,0x4a003a47090d,0x45003747090c,0x40003547090b,0x40003546090b,0x3c003246090a,0x380030460a09,0x380030450a09,0x33002d450a08,0x2e0029450a07,0x280025440a06,0x230020440a05]
  | 19 => #[0x230020430a05,0x1d001b430a04,0x1d001b420a04,0x170016420a03,0x110010420b02,0x110010410b02,0x90009410b01,0x3e0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3c0b02,0x3b0c03,0x3b0c04,0x3a0c04,0x3a0c05,0x390c05,0x390c06,0x380c06,0x370c07,0x370c08,0x360c08,0x360c09,0x350c09,0x13000d350d0a,0x30000340d0a,0x1a0013340d0b,0x12000c330d0b,0x210019330d0c,0x1b0013320d0c,0x27001d320d0d,0x220019310d0d,0x2c0021310d0e,0x28001e300d0e,0x310025300d0f,0x2e00222f0d0f,0x39002c2f0e10,0x3600292e0e10,0x3e002f2e0e11,0x3b002d2d0e11,0x4300332d0e12,0x4100302c0e12,0x4800362c0e13,0x4600342b0e13,0x4d00392b0e14,0x55003f2a0f15,0x53003d290f15,0x5a0042290f16,0x580040280f16,0x620048281017,0x640049291017,0x6a004f2b1117,0x6b00512c1117,0x65004d2c1116,0x67004e2d1116,0x6800502e1116,0x62004c2e1115,0x64004d2f1115,0x65004f301115,0x5e004c321213,0x60004e331213,0x5b004b341212,0x5d004d351212,0x570048351211]
  | 20 => #[0x59004a361211,0x520045361210,0x550047371210,0x45003e3b130c,0x3f00383b130b,0x3b00353c130a,0x34002f3c1309,0x3700333d1309,0x30002d3d1308,0x2d002a3e1307,0x2600233e1306,0x500053f1402,0x3f1401,0x3e1402,0x500043e1403,0x2f002a3a1509,0x33002e39150a,0x3b003539150b,0x38003238150b,0x40003838150c,0x3d003637150c,0x41003936150d,0x49003f36150e,0x46003d35150e,0x6200512d1614,0x6800542c1615,0x6600532b1615,0x6b00562a1616,0x5e004d2a1714,0x60004f2b1714,0x5800492b1713,0x5a004b2c1713,0x5300452c1712,0x5500472d1712,0x4d00412d1711,0x4f00432e1711,0x47003c2e1710,0x7b0069421613,0x81006c411614,0x870070411615,0x870070401615,0x86006e3f1615,0x8b00723f1616,0x72005d331515,0x6b0058331514,0x650054331513,0x630052321513,0x5c004d321512,0x2c002635140b,0x22001d35140a,0x26002136140a,0x1b0017361409,0x12000f371408,0x50003381407,0x381406,0x391406,0x391405,0x3a1405,0x401300,0xb000a401301,0xb000a411301,0x130012411302,0x130012421302,0x1a0019421303]
  | 21 => #[0x210020431304,0x280026441305,0x2e002c451306,0x45003f49120a,0x4b004349120b,0x4b00434a120b,0x5000484a120c,0x56004c4b120d,0x5b00504c120e,0x6100534d120f,0x6600574d1210,0x6f005b4f1112,0x74005e4f1113,0x74005e501113,0x7a0061501114,0x7f0064501115,0x7f0064511115,0x830063511016,0x880065511017,0x880065501017,0x8600624e0f17,0x8600624d0f17,0x8600624c0f17,0x8100604c0f16,0x8100604b0f16,0x8100604a0f16,0x79005b4a0e15,0x79005b490e15,0x79005b480e15,0x740059480e14,0x740059470e14,0x6f0056470e13,0x6f0056460e13,0x6a0054460e12,0x64004f440d11,0x5f004c440d10,0x5f004c430d10,0x5a0049430d0f,0x5a0049420d0f,0x550047420d0e,0x500043410d0d,0x4b0040410d0c,0x44003b400c0b,0x3f0037400c0a,0x3a0033400c09,0x3700313f0c09,0x31002c3f0c08,0x2c00273f0c07,0x2600223f0c06,0x1e001c3f0b05,0x1700153f0b04,0xe000d3f0b03,0x3f0b02,0x3f0b01,0x10000f400902,0x160015400903,0x1c001a400904,0x22001f400905,0x270023410906,0x2c0026410807,0x310029410808,0x310029420808,0x35002d420809,0x3a002f42080a]
  | 22 => #[0x3a002f43080a,0x3f003243080b,0x43003444080c,0x41003144070c,0x46003344070d,0x46003345070d,0x4a003445070e,0x4a003446070e,0x4e003546070f,0x520037480710,0x560037480711,0x570032490612,0x5700324a0612,0x5b00324a0613,0x5b00324b0613,0x5f00334b0614,0x5f00334c0614,0x5e002c4c0515,0x5e002c4d0515,0x5e002c4e0515,0x61002c4e0516,0x61002c4f0516,0x61002c500516,0x64002c500517,0x5e0024510417,0x5e0024520417,0x56001c520317,0x56001c530317,0x53001c530316,0x490013520216,0x470013520215,0x450013510214,0x370009510114,0x350009510113,0x350009500113,0x340009500112,0x3400094f0112,0x3300094f0111,0x3300094e0111,0x3100094e0110,0x3100094d0110,0x4d0010,0x4d000f,0x4c000f,0x4c000e,0x4b000e,0x4b000d,0x4a000d,0x4a000c,0x49000b,0x3c0102,0x390208,0x380209,0x38020a,0x37020b,0x37020c,0x37030c,0x13000737030d,0x15000736030e,0x1e000b36030f,0x24000f360310,0x2e0013370311,0x39001c370412,0x3e001d370413]
  | 23 => #[0x41001e380413,0x45001f380414,0x4f0027380515,0x510028390515,0x5300293a0515,0x5700293a0516,0x58002a3b0516,0x6300323c0617,0x6500323d0617,0x6600333e0617,0x6800333f0617,0x6e003a400717,0x6e003a410717,0x6e003a420717,0x6e003a430717,0x6a003a430716,0x6e0040440816,0x6a0040450815,0x6a0040460815,0x66003f460814,0x640044470913,0x600042470912,0x5c0041470911,0x550041470a0f,0x50003f470a0e,0x4b003d470a0d,0x47003a470a0c,0x420037470a0b,0x420037460a0b,0x3d0034460a0a,0x390032460b09,0x390032450b09,0x34002e450b08,0x2f002a450b07,0x290026440b06,0x230021440b05,0x230021430b05,0x1e001c430b04,0x1e001c420b04,0x170016420b03,0x110011420c02,0x110011410c02,0xa0009410c01,0x3e0c00,0x3e0c01,0x3d0c01,0x3d0c02,0x3c0c02,0x3b0d03,0x3b0d04,0x3a0d04,0x3a0d05,0x390d05,0x390d06,0x380d06,0x370d07,0x370d08,0x360d08,0x70003360d09,0x350d09,0x160010350e0a,0xb0007340e0a,0x1d0016340e0b,0x160010330e0b]
  | 24 => #[0x23001b330e0c,0x1e0016320e0c,0x290020320e0d,0x24001c310e0d,0x2f0024310e0e,0x2b0020300e0e,0x340028300e0f,0x3000252f0e0f,0x4100322e0f11,0x3e002f2d0f11,0x4600352d0f12,0x4300332c0f12,0x4b00392c0f13,0x4800372b0f13,0x50003c2b0f14,0x4e003a2a0f14,0x5700422a1015,0x550040291015,0x5d0045291016,0x5b0043281016,0x64004b281117,0x66004c291117,0x68004e2a1117,0x6900512d1216,0x6a00532e1216,0x64004e2e1215,0x6600502f1215,0x670051301215,0x63004f311214,0x640050321214,0x58004a351311,0x5a004c361311,0x540047361310,0x560049371310,0x52004638130f,0x4d004339130e,0x47003e39130d,0x4900403a130d,0x43003b3a130c,0x3800333d1409,0x31002d3d1408,0x2e002b3e1407,0x2600243e1406,0x1e001d3e1405,0x2400223f1405,0x1c001b3f1404,0x1300123f1403,0x3e1502,0x600053e1503,0x1500143e1504,0xb000a3d1504,0x1900173d1505,0x1d001b3c1506,0x2600233c1507,0x2a00273b1508,0x4f0044321610,0x540048311611,0x5c004d311612,0x5a004b301612,0x5f004f2f1613,0x5d004d2e1613,0x6400522e1614,0x71005a281717,0x690055281716]
  | 25 => #[0x6b0057291716,0x640051291715,0x6600532a1715,0x5f005544160e,0x65005944160f,0x6a005d441610,0x6a005d431610,0x700061431611,0x760065431612,0x760065421612,0x85006a371517,0x830068361517,0x820067351517,0x7b0064351516,0x7a0062341516,0x74005e341515,0x47003d33140f,0x40003633140e,0x3b003234140d,0x32002b34140c,0x391305,0x3a1305,0x3a1304,0x3b1304,0x3b1303,0x3c1302,0x3d1302,0x3d1301,0x3e1301,0x3e1300,0x21001f431204,0x270025441205,0x2e002b451206,0x340030461207,0x3a0035461208,0x3a0035471208,0x3f003a471209,0x3f003a481209,0x45003f48120a,0x55004a4b110d,0x5a004e4c110e,0x5f00524d110f,0x6500554d1110,0x6500554e1110,0x6a00584e1111,0x73005c501013,0x78005e501014,0x7d0061501015,0x7d0061511015,0x860062500f17,0x8600624f0f17,0x83005e4e0e17,0x83005e4d0e17,0x83005e4c0e17,0x7e005c4c0e16,0x7e005c4b0e16,0x7e005c4a0e16,0x770057490d15,0x770057480d15,0x720055480d14,0x720055470d14,0x6e0053470d13,0x6e0053460d13,0x690051460d12]
  | 26 => #[0x690051450d12,0x62004c440c11,0x5d0049440c10,0x5d0049430c10,0x580047430c0f,0x580047420c0f,0x530044420c0e,0x4e0041410c0d,0x49003e410c0c,0x430039400b0b,0x3e0036400b0a,0x390032400b09,0x36002f3f0b09,0x30002b3f0b08,0x2b00263f0b07,0x2500213f0b06,0x1d001b3f0a05,0x1600153f0a04,0xe000d3f0a03,0x3f0a02,0x3f0a01,0x10000f400802,0x160015400803,0x1c001a400804,0x21001e400805,0x250021410706,0x2a0024410707,0x2f0027410708,0x2f0027420708,0x34002a420709,0x38002d42070a,0x38002d43070a,0x3d002f43070b,0x3f002d44060c,0x43002e44060d,0x43002e45060d,0x47002f45060e,0x47002f46060e,0x4b003046060f,0x4c002b480510,0x50002b480511,0x50002b490511,0x53002b490512,0x53002b4a0512,0x57002c4a0513,0x57002c4b0513,0x5a002c4c0514,0x5800244d0415,0x5800244e0415,0x5800244f0415,0x5b00244f0416,0x5b0024500416,0x53001c500316,0x56001c510317,0x4b0013530217,0x4b0013540217,0x390009540116,0x380009530115,0x370009530114,0x520014,0x520013,0x510013,0x510012,0x500012]
  | 27 => #[0x500011,0x4f0011,0x4f0010,0x4e0010,0x4e000f,0x4d000e,0x4c000d,0x4b000c,0x4a000b,0x49000a,0x480009,0x470008,0x460007,0xe0009420103,0x3c0203,0x3c0204,0x3b0204,0x3b0205,0x3a0205,0x3a0306,0x390307,0x390308,0x380309,0x38030a,0x37030b,0x12000837040c,0x1c000e37040d,0x23001237040e,0x2a001537040f,0x2c0016360410,0x2f0018370410,0x35001e370510,0x3a0020370511,0x3f0022370512,0x440024370513,0x460025380513,0x4b0026380514,0x54002e380615,0x56002f390615,0x58002f3a0615,0x5c00303a0616,0x5e00313b0616,0x6200373b0716,0x6800393c0717,0x6900393d0717,0x6b003a3e0717,0x6c003a3f0717,0x720041400817,0x720041410817,0x720041420817,0x720041430817,0x6e0040430816,0x710046430916,0x710046440916,0x6d0045450915,0x6d0045460915,0x690045460914,0x6b0049460a14,0x670048470a13,0x620047470a12,0x5e0045470a11,0x570044480b0f,0x570044470b0f,0x520042470b0e]
  | 28 => #[0x4d003f470b0d,0x48003c470b0c,0x430039470b0b,0x3e0036460b0a,0x3a0033460c09,0x35002f450c08,0x2f002b450c07,0x2a0027440c06,0x240022440c05,0x240022430c05,0x1e001c430c04,0x180017420c03,0x110011420d02,0x110011410d02,0xa000a410d01,0x3e0d00,0x3e0d01,0x3d0d01,0x3d0d02,0x3c0d02,0x3b0e03,0x3b0e04,0x3a0e04,0x3a0e05,0x390e05,0x390e06,0x380e06,0x370e07,0x370e08,0x360e08,0xc0008360e09,0x350e09,0x190013330f0b,0x25001e330f0c,0x200019320f0c,0x2b0022320f0d,0x27001e310f0d,0x310027310f0e,0x2d0023300f0e,0x36002b300f0f,0x3300272f0f0f,0x3b002e2f0f10,0x38002c2e0f10,0x4300352e1011,0x4000322d1011,0x4800382d1012,0x4600362c1012,0x4d003c2c1013,0x4b00392b1013,0x52003f2b1014,0x50003d2a1014,0x580043291115,0x5f0048291116,0x5d0046281116,0x6a00512a1217,0x6c00522b1217,0x6e00542c1217,0x690054301315,0x6b0055311315,0x640051311314,0x660053321314,0x620050331313,0x5d004d341312,0x5f004f351312]
  | 29 => #[0x53004838140f,0x4f004539140e,0x48003f39140d,0x4a00423a140d,0x44003c3a140c,0x46003f3b140c,0x4000393b140b,0x3c00363c140a,0x3500303c1409,0x1300133f1503,0x600053f1502,0x3f1501,0x1f001d3e1505,0x2200203d1506,0x2a00273d1507,0x2e002b3c1508,0x3600313c1509,0x32002e3b1509,0x3a00343b150a,0x3700323a160a,0x3f00393a160b,0x43003c39160c,0x48004038160d,0x4c004337160e,0x51004736160f,0x56004a351610,0x540048341610,0x5b004d341611,0x59004c331611,0x600051331612,0x630052311613,0x610051301613,0x680056301614,0x6600542f1614,0x6b00572e1615,0x6900562d1615,0x6f00592c1616,0x6d00582b1616,0x72005b2a1617,0x71005a291617,0x73005c291717,0x3c1703,0x140013421702,0x220021431704,0x30002e441706,0x360033441707,0x3c0038451608,0x42003e451609,0x48004345160a,0x4e004745160b,0x4e004746160b,0x54004c46160c,0x59005146160d,0x5f005546160e,0x65005946160f,0x6a005d461610,0x700061451611,0x760065451612,0x7b0069451613,0x7b0069441613,0x81006c441614,0x870070431615,0x870070421615,0x8d0073421616]
  | 30 => #[0x8d0073411616,0x8d0073401616,0x920076401617,0x9100753f1617,0x9000723f1517,0x8e00713e1517,0x8d00703d1517,0x8c006f3c1517,0x8a006e3b1517,0x89006d3a1517,0x87006c391517,0x800067381516,0x7e0066371516,0x780062371515,0x770061361515,0x75005f361415,0x6f005b361414,0x6d0059351414,0x670055351413,0x600051351412,0x5a004c351411,0x530047351410,0x4c004135140f,0x3d003535140d,0x38003136140c,0x37003036130c,0x2f002936130b,0x2a002437130a,0x1f001b371309,0x190015381308,0x11000f391307,0x391306,0x3c1303,0x3d1202,0x3d1201,0x3e1201,0x3e1200,0x401200,0xa000a401201,0xa000a411201,0x130012411202,0x130012421202,0x1a0019431203,0x21001f441204,0x270025451205,0x2e002b461206,0x330030461107,0x390035471108,0x3f0039481109,0x44003e49110a,0x4a00424a110b,0x4f00464b110c,0x55004a4c110d,0x5a004e4d110e,0x5e00504e100f,0x6300534e1010,0x6300534f1010,0x6800564f1011,0x680056501011,0x6e0059501012,0x6e0059511012,0x73005c511013,0x78005e521014,0x76005c520f14]
  | 31 => #[0x7b005e520f15,0x7b005e530f15,0x810060530f16,0x860062530f17,0x83005e530e17,0x83005e520e17,0x83005e510e17,0x83005e500e17,0x81005a500d17,0x81005a4f0d17,0x7c00594e0d16,0x7c00594d0d16,0x7700574d0d15,0x7700574c0d15,0x7500534b0c15,0x7000524a0c14,0x6b0050490c13,0x6b0050480c13,0x67004e480c12,0x67004e470c12,0x62004c470c11,0x600049460b11,0x5b0047460b10,0x5b0047450b10,0x570044450b0f,0x570044440b0f,0x520042440b0e,0x4d003f430b0d,0x48003c430b0c,0x48003c420b0c,0x420037420a0b,0x3d0034410a0a,0x380030410a09,0x33002d400a08,0x2e0029400a07,0x280025400a06,0x1600143f0904,0xd000c3f0903,0x3f0902,0x3f0901,0x1c001a410804,0x21001e410805,0x250021420706,0x2a0024420707,0x2f0027430708,0x34002a430709,0x38002d44070a,0x3d002f44070b,0x3d002f45070b,0x41003145070c,0x3f002d46060c,0x43002e46060d,0x4b003048060f,0x4f0031490610,0x4c002b490510,0x50002b4a0511,0x53002b4b0512,0x53002b4c0512,0x57002c4c0513,0x57002c4d0513,0x5a002c4d0514,0x5a002c4e0514,0x580024500415,0x5b0024510416]
  | 32 => #[0x56001c540317,0x4b0013550217,0x380009540115,0x3b0306,0x3a0307,0x3a0308,0x390309,0x39030a,0x10000639030b,0x19000b39030c,0x1a000d38040c,0x21001238040d,0x28001538040e,0x2e001838040f,0x36001c390410,0x3b0022390510,0x3f0024390511,0x440025390512,0x4b00273a0513,0x4f00283a0514,0x5100293b0514,0x5a00303b0615,0x5b00313c0615,0x5d00323d0615,0x6100323d0616,0x6300333e0616,0x6700393e0716,0x720041440817,0x720041450817,0x720041460817,0x6e0040460816,0x710046460916,0x710046470916,0x6d0045470915,0x6d0045480915,0x690045480914,0x690045490914,0x6b0049490a14,0x670048490a13,0x5e0045490a11,0x590043490a10,0x570044490b0f,0x520042490b0e,0x4d003f490b0d,0x4d003f480b0d,0x48003c480b0c,0x430039480b0b,0x3e0036470b0a,0x3a0033470c09,0x35002f460c08,0x2a0027450c06,0x5a00452a1115,0x61004a2a1116,0x6f00552d1217,0x7100572e1217,0x7300582f1217,0x6c00542f1216,0x6e0055301216,0x700057311216,0x690053311215,0x6b0054321215,0x6d0057321315,0x6e0058331315,0x680054331314]
  | 33 => #[0x6a0056341314,0x650053351313,0x670055361313,0x610050361312,0x630052371312,0x5e004f381311,0x58004b381310,0x5a004d391310,0x56004a3a130f,0x57004c3a140f,0x5300493b140e,0x4d00443b140d,0x4f00463c140d,0x4900413c140c,0x45003e3d140b,0x3f00393d140a,0x41003c3e140a,0x3b00363e1409,0x3500313e1408,0x31002e3f1407,0x2b00283f1406,0x1b001a401503,0x130013401502,0x3700313a150a,0x34002f39160a,0x3c003639160b,0x39003338160b,0x41003a38160c,0x3e003737160c,0x45003d37160d,0x43003b36160d,0x4a004136160e,0x48003f35160e,0x4f004435160f,0x4d004234160f,0xd000b381707,0x3c0038441608,0x42003e441609,0x48004344160a,0x4e004744160b,0x54004c44160c,0x59005144160d,0x86006b381517,0x70005b331415,0x6a0056331414,0x630052331413,0x5d004d331412,0x560048331411,0x42003934140e,0x34002d35130c,0x2b002535130b,0x25002036130a,0x190015361309,0x10000d371308,0x381307,0x381306,0x5e00504d100f,0x78005e511014,0x76005c510f14,0x7b005e510f15,0x810060510f16,0x860062510f17,0x83005e4f0e17,0x81005a4e0d17]
  | 34 => #[0x81005a4d0d17,0x81005a4c0d17,0x7c00594c0d16,0x7c00594b0d16,0x7700574a0d15,0x750053490c15,0x700052480c14,0x700052470c14,0x6b0050470c13,0x6b0050460c13,0x67004e460c12,0x67004e450c12,0x62004c450c11,0x600049440b11,0x5b0047440b10,0x5b0047430b10,0x570044430b0f,0x570044420b0f,0x520042420b0e,0x4d003f420b0d,0x4d003f410b0d,0x48003c410b0c,0x420037400a0b,0x3d0034400a0a,0x380030400a09,0x35002d3f0a09,0x2f00293f0a08,0x2a00253f0a07,0x2400203f0a06,0x1d001a3f0905,0x3f0700,0x400700,0x90008400701,0xf000f400702,0x150014400703,0x1b0019400704,0x20001d400705,0x24001f410606,0x290022410607,0x2e0025410608,0x2e0025420608,0x320027420609,0x37002942060a,0x37002943060a,0x39002743050b,0x3d002844050c,0x41002944050d,0x41002945050d,0x44002a45050e,0x44002a46050e,0x48002a46050f,0x480023480410,0x4b0024480411,0x4b0024490411,0x4f0024490412,0x4f00244a0412,0x5200244a0413,0x5200244b0413,0x4e001c4c0314,0x51001c4d0315,0x51001c4e0315,0x51001c4f0315,0x53001c4f0316,0x490013500216]
  | 35 => #[0x4b0013510217,0x4b0013520217,0x3a0009530117,0x3a0009540117,0x540017,0x540016,0x530015,0x530014,0x2600094a010b,0x24000949010a,0x210009480109,0x1f0009470108,0x1c0009460107,0xc000a420202,0xc000a410202,0x70006410201,0x3f0300,0x3e0300,0x3e0301,0x3d0301,0x3d0302,0x3c0302,0x3c0303,0x3c0304,0x3b0304,0x3b0305,0x3a0305,0x3a0406,0x390407,0x390408,0x380409,0x38040a,0xd000537050b,0x1a000e37050c,0x22001337050d,0x29001837050e,0x2f001b37050f,0x32001c360510,0x390023370610,0x3f0026370611,0x440028370612,0x49002a370613,0x4b002b380613,0x540032380714,0x580034380715,0x5a0035390715,0x5c00363a0715,0x6000363a0716,0x66003d3b0816,0x6c003f3c0817,0x6d003f3d0817,0x6f00403e0817,0x7000403f0817,0x7400463f0917,0x750047400917,0x750047410917,0x750047420917,0x750047430917,0x74004b430a16,0x74004b440a16,0x70004a450a15,0x70004a460a15,0x6e004e460b14,0x69004c470b13]
  | 36 => #[0x65004a470b12,0x600049470b11,0x580047480c0f,0x580047470c0f,0x530044470c0e,0x4e0041470c0d,0x49003e470c0c,0x44003b470c0b,0x3f0037460c0a,0x3b0035460d09,0x360031450d08,0x30002c450d07,0x2b0027440d06,0x250022440d05,0x250022430d05,0x1f001d430d04,0x180017420d03,0x120011420e02,0x120011410e02,0xa000a410e01,0xa000a400e01,0x3e0e00,0x3e0e01,0x3d0e01,0x3d0e02,0x3c0e02,0x3a0f05,0x390f05,0x390f06,0x380f06,0x370f07,0x370f08,0x360f08,0x10000c360f09,0x350f09,0x180013350f0a,0x10000b340f0a,0x1f0019340f0b,0x1c001533100b,0x27002033100c,0x23001b32100c,0x2d002532100d,0x29002131100d,0x33002931100e,0x2f002630100e,0x38002d30100f,0x35002a2f100f,0x3e00312f1010,0x3b002e2e1010,0x4800382c1112,0x4f003e2c1113,0x4d003c2b1113,0x5500422b1114,0x5200402a1114,0x5f0049281216,0x67004e281217,0x68004f291217,0x6e00552b1317,0x7000562c1317,0x6b00542d1316,0x6c00552e1316,0x6800522f1315,0x5f004f341412,0x5c004e361411]
  | 37 => #[0x550049361410,0x57004b371410,0x3d00373c150a,0x3900343d1509,0x32002e3d1508,0x2e002b3e1507,0x2700253e1506,0x2400223f1505,0x1c001b3f1504,0x1600153e1604,0x1f001e3e1605,0x1900183d1605,0x2300213d1606,0x2b00283d1607,0x2f002b3c1608,0x3600323c1609,0x33002f3b1609,0x3b00353b160a,0x70005b2c1716,0x6f005a2b1716,0x74005d2a1717,0xb000b411601,0x130013411602,0x130013421602,0x1b001a421603,0x220021421604,0x220021431604,0x290027431605,0x2f002d441606,0x360033441607,0x85006d431515,0x85006d421515,0x8b0070421516,0x8b0070411516,0x8b0070401516,0x910073401517,0x860069391417,0x7e0065381416,0x7d0064371416,0x770060371415,0x520045351310,0x4b004035130f,0x3c003435130d,0x1e0019371209,0x170014381208,0x10000d391207,0x391206,0x3a1205,0x3b1204,0x3c1203,0x3c1202,0x401100,0xa000a401101,0xa000a411101,0x120012411102,0x120012421102,0x1a0019431103,0x20001f431104,0x20001f441104,0x270025441105,0x270025451105,0x2d002a451106,0x2d002a461106,0x3e0038481009]
  | 38 => #[0x43003d49100a,0x4900414a100b,0x4e00454b100c,0x5400494c100d,0x59004c4d100e,0x6200514f0f10,0x6700544f0f11,0x670054500f11,0x6c0057500f12,0x6c0057510f12,0x710059510f13,0x740059520e14,0x79005b520e15,0x79005b530e15,0x7e005c530e16,0x81005a520d17,0x81005a510d17,0x7e0056500c17,0x7e00564f0c17,0x7a00554e0c16,0x7a00554d0c16,0x7500534d0c15,0x7500534c0c15,0x73004f4b0b15,0x6e004e4a0b14,0x69004c490b13,0x69004c480b13,0x65004a480b12,0x5e0045460a11,0x590043460a10,0x590043450a10,0x550041450a0f,0x550041440a0f,0x50003f440a0e,0x4b003d430a0d,0x47003a430a0c,0x47003a420a0c,0x40003542090b,0x3c003241090a,0x37002f410909,0x32002b400908,0x2d0027400907,0x270023400906,0x1500133f0804,0xc000b3f0803,0x3f0802,0x3f0801,0x1b0019410704,0x20001d410705,0x24001f420606,0x290022420607,0x2e0025430608,0x320027430609,0x37002944060a,0x39002744050b,0x39002745050b,0x3d002845050c,0x3d002846050c,0x41002946050d,0x48002a48050f,0x480023490410,0x4b00244a0411,0x4f00244b0412,0x4f00244c0412]
  | 39 => #[0x5200244c0413,0x5200244d0413,0x4e001c4d0314,0x4e001c4e0314,0x51001c500315,0x53001c510316,0x3a0009550117,0x550017,0x540015,0x3b0406,0x3a0407,0x3a0408,0x390409,0xd000539040a,0x1d001239050b,0x24001639050c,0x1f001338050c,0x27001738050d,0x2d001b38050e,0x33001e38050f,0x3f0027390610,0x440029390611,0x48002b390612,0x4f002e3a0613,0x5800343a0714,0x5900353b0714,0x5e00363b0715,0x6000373c0715,0x6100383d0715,0x6500393d0716,0x6b003f3e0816,0x750047440917,0x750047450917,0x750047460917,0x74004b460a16,0x74004b470a16,0x70004a470a15,0x70004a480a15,0x6b0049480a14,0x6e004e490b14,0x600049490b11,0x5b0047490b10,0x580047490c0f,0x530044490c0e,0x4e0041490c0d,0x4e0041480c0d,0x49003e480c0c,0x44003b480c0b,0x3f0037470c0a,0x3b0035470d09,0x360031460d08,0x2b0027450d06,0x63004c2a1216,0x7100582d1317,0x7300592e1317,0x75005b2f1317,0x6e00572f1316,0x700058301316,0x720059311316,0x690057361413,0x620052361412,0x640054371412,0x600051381411,0x59004d381410]
  | 40 => #[0x5b004e391410,0x42003d3e150a,0x3c00373e1509,0x3500323e1508,0x32002f3f1507,0x2b00293f1506,0xc000b3d1604,0x1d001b3c1606,0x2700243c1607,0x2b00283b1608,0x30002b3a1609,0x6d00582a1716,0x290027421605,0x2f002d431606,0x360033431607,0x85006d401515,0x84006c3f1515,0x8a006f3f1516,0x88006e3e1516,0x87006d3d1516,0x810066361417,0x7a0061351416,0x780060341416,0x72005c341415,0x540046331311,0x46003b33130f,0x3e003533130e,0x41003734130e,0x39003134130d,0x30002934130c,0xe000b371208,0x381207,0x381206,0x391205,0x3a1204,0x3b1203,0x6200514e0f10,0x710059500f13,0x740059510e14,0x79005b510e15,0x7e005c510e16,0x7e00564e0c17,0x7e00564d0c17,0x7e00564c0c17,0x7a00554c0c16,0x7a00554b0c16,0x7500534a0c15,0x73004f490b15,0x6e004e480b14,0x6e004e470b14,0x69004c460b13,0x65004a460b12,0x65004a450b12,0x600049450b11,0x5e0045440a11,0x590043440a10,0x590043430a10,0x550041430a0f,0x550041420a0f,0x50003f420a0e,0x4b003d420a0d,0x4b003d410a0d,0x47003a410a0c,0x40003540090b]
  | 41 => #[0x3c003240090a,0x37002f400909,0x33002c3f0909,0x2e00283f0908,0x2900243f0907,0x23001f3f0906,0x1c00193f0805,0x180017410d03,0x1f001d410d04,0x250022420d05,0x2b0027420d06,0x2b0027430d06,0x30002c430d07,0x35002f430c08,0x35002f440c08,0x3a0033440c09,0x3f0037450c0a,0x44003b460c0b,0x49003e460c0c,0x520042480b0e,0x5700444a0b0f,0x5b00474a0b10,0x5b00474b0b10,0x6000494b0b11,0x6000494c0b11,0x65004a4c0b12,0x65004a4d0b12,0x6700484e0a13,0x6700484f0a13,0x6b00494f0a14,0x6b0049500a14,0x70004a500a15,0x70004a510a15,0x70004a520a15,0x74004b520a16,0x710046520916,0x710046530916,0x750047530917,0x750047540917,0x750047550917,0x720041550817,0x6e003a550717,0x6a003a550716,0x6a003a540716,0x66003a540715,0x66003a530715,0x620033530615,0x5f0033520614,0x3a002249040c,0x36002248040b,0x32002147040a,0x2e0020460409,0x3e0202,0x3d0103,0x3d0104,0x3c0105,0x3b0106,0x3b0107,0x3b0108,0x3b0109,0x3a0009,0x3a000a,0x3a000b,0x3a000c]
  | 42 => #[0x3a000d,0x3a000e,0x3a000f,0x3b0010,0x3b0011,0x3b0012,0x3c0012,0x3c0013,0x3d0013,0x3d0014,0x3e0014,0x3e0015,0x3f0015,0x400016,0x390009410116,0x3a0009420117,0x3a0009430117,0x3a0009440117,0x4b0013450217,0x4b0013460217,0x4b0013470217,0x4b0013480217,0x56001c480317,0x53001c490316,0x53001c4a0316,0x51001c4a0315,0x5800244b0415,0x5500244b0414,0x50002b4b0511,0x4c002b4b0510,0x48002a4a050f,0x44002a4a050e,0x41002949050d,0x3f002d49060c,0x3b002b49060b,0x3b002b48060b,0x37002948060a,0x320027470609,0x2e0025470608,0x2f0027460708,0x2a0024460707,0x250021450706,0x20001d450705,0x1b0019440704,0x150014430703,0x90009410801,0x4700302c0b14,0x4f00372b0c15,0x55003b2b0c16,0x6100442c0d17,0x6300452d0d17,0x6500472e0d17,0x69004b2f0e17,0x6b004d300e17,0x6d004e310e17,0x68004c320e16,0x6a004e330e16,0x66004c340e15,0x68004f340f15,0x6a0050350f15,0x66004f360f14,0x680050370f14,0x62004d370f13,0x64004e380f13]
  | 43 => #[0x60004c390f12,0x5e004d3a1011,0x5a004b3b1010,0x5600493c100f,0x5300473d100e,0x4d00433d100d,0x4a00403e100c,0x44003c3e100b,0x46003f3f100b,0x42003b3f110a,0x3c00363f1109,0x3600313f1108,0x390035401108,0x330030401107,0x2d002a401106,0x270025401105,0x20001f401104,0x1a0019401103,0x120012401102,0x130012401202,0x3d1203,0xd000b3c1205,0x1300103b1206,0x1f001d3b1307,0x2400203a1308,0x290024391309,0x2e002838130a,0x32002c37130b,0x4b003f321310,0x4a003e311410,0x4f0042301411,0x5400462f1412,0x5200442e1412,0x5700472d1413,0x5d004b2c1414,0x5e004b291415,0x64004e281416,0x23001f371609,0x1d0019381608,0x3b1605,0x3c1604,0x1b001b411703,0x220021411704,0x30002e421706,0x43003e431709,0x49004343170a,0x4f004843170b,0x54004d43170c,0x5a005243170d,0x60005642170e,0x66005b42170f,0x6c005f421710,0x6c005f411710,0x710063411711,0x770067411712,0x770067401712,0x7d006a401713,0x7b00693f1713,0x81006d3f1714,0x80006c3e1714,0x85006f3e1715,0x84006e3d1715,0x83006d3c1715,0x8900703c1716]
  | 44 => #[0x87006f3b1716,0x86006e3a1716,0x84006b341717,0x820069331717,0x7c0065331716,0x780062321616,0x70005c311615,0x690057311614,0x4d0042311610,0x48003e32160f,0x40003732160e,0x3a003233160d,0x1b001a431503,0x220021441504,0x290027451505,0x2f002d461506,0x3b0038471508,0x52004a4b140c,0x58004e4c140d,0x5d00524d140e,0x6e005e4f1411,0x88006c501316,0x8d006e4f1317,0x8c006b4c1217,0x8c006b4b1217,0x8a00684a1117,0x840066491116,0x840066481116,0x7f0064471115,0x7f0064461115,0x7a0061461114,0x7a0061451114,0x74005e451113,0x73005c441013,0x6e0059431012,0x680056421011,0x630053421010,0x630053411010,0x5e005041100f,0x5e005040100f,0x59004c40100e,0x54004940100d,0x5000453f0f0d,0x4b00413f0f0c,0x45003d3f0f0b,0x4000393f0f0a,0x3d00363e0f0a,0x3700313e0f09,0x31002c3e0f08,0x2a00273e0f07,0x22001f3e0e06,0x1b00183e0e05,0x11000f3e0e04,0x3e0e03,0x3e0e02,0x1f001d420d04,0x30002c440d07,0x3a0033450c09,0x5200424a0b0e,0x5700444b0b0f,0x5b00474c0b10,0x6000494d0b11,0x65004a4e0b12,0x65004a4f0b12]
  | 45 => #[0x670048500a13,0x6b0049510a14,0x70004a530a15,0x74004b530a16,0x710046540916,0x4c002b4c0510,0x2a001e450408,0x270019450308,0x230018440307,0x12000f410303,0x70007400301,0x3d0105,0x3c0106,0x3c0107,0x3c0108,0x3c0109,0x3c0009,0x3c000a,0x3c000b,0x3c000c,0x3c000d,0x3c000e,0x3c000f,0x3d000f,0x3d0010,0x3d0011,0x3e0011,0x3e0012,0x3f0012,0x3f0013,0x400014,0x410014,0x410015,0x420015,0x430016,0x390009430116,0x390009440116,0x3a0009450117,0x3a0009460117,0x3a0009470117,0x4b0013490217,0x4b00134a0217,0x56001c4b0317,0x53001c4b0316,0x53001c4c0316,0x51001c4c0315,0x5500244d0414,0x4f00244d0412,0x53002b4d0512,0x50002b4c0511,0x48002a4b050f,0x3f002d4a060c,0x37002949060a,0x320027480609,0x2f0027470708,0x250021460706,0x3e002b2e0b12,0x42002e2d0b13,0x4900322d0b14,0x4c00362d0c14,0x53003a2d0c15,0x59003e2d0c16,0x5b003f2e0c16,0x6600482f0d17]
  | 46 => #[0x680049300d17,0x6a004b310d17,0x6e004f320e17,0x700051330e17,0x720052340e17,0x6c004f340e16,0x6d0050350e16,0x6f0052360e16,0x69004f360e15,0x6b0050370e15,0x6d0053370f15,0x6f0054380f15,0x6b0053390f14,0x6700513a0f13,0x6900533b0f13,0x6300503b0f12,0x6500513c0f12,0x6100503c1011,0x6300523d1011,0x5e004e3d1010,0x6000503e1010,0x5a004c3e100f,0x5500493e100e,0x57004a3f100e,0x5100473f100d,0x4c00433f100c,0x4e004540100c,0x49004140100b,0x44003e40110a,0x3f0039401109,0x3f0039411109,0x390035411108,0x330030411107,0x2d002a411106,0x270025411105,0x20001f411104,0x3c1204,0x3b1205,0x400023a1206,0x1900173a1307,0x1f001b391308,0x240020381309,0x36002e33130d,0x3b003232130e,0x43003932130f,0x41003631130f,0x48003c311310,0x48003c301410,0x4d00402f1411,0x4a003e2e1411,0x5000412d1412,0x5500452c1413,0x5b00492b1414,0x5900472a1414,0x4b003f301610,0x45003b31160f,0x160013391607,0xd000c3a1606,0x3d1703,0x140013401702,0x290028411705,0x30002e411706,0x360033421707,0x3c0039421708]
  | 47 => #[0x43003e421709,0x49004342170a,0x4f004841170b,0x54004d41170c,0x5a005241170d,0x60005641170e,0x60005640170e,0x66005b40170f,0x6c005f401710,0x6a005d3f1710,0x7000613f1711,0x7400643e1712,0x7800663d1713,0x7700653c1713,0x7d00693c1714,0x7b00683b1714,0x81006c3b1715,0x80006a3a1715,0x7e0069391715,0x84006d391716,0x83006c381716,0x82006a371716,0x810068321717,0x7f0067311717,0x7e0066301717,0x770061301716,0x75005f301616,0x74005e2f1616,0x6d00592f1615,0x5800492f1612,0x5000432f1611,0x520046301611,0x6300564c140f,0x6e005e4d1411,0x7300624e1412,0x7200604e1312,0x7700634e1313,0x7d00664e1314,0x7d00664f1314,0x8200694f1315,0x8200694e1315,0x88006c4e1316,0x8d006e4d1317,0x8c006b4a1217,0x8c006b491217,0x8c006b481217,0x8a0068471117,0x840066471116,0x840066461116,0x840066451116,0x7f0064451115,0x7f0064441115,0x7a0061431114,0x7a0061421114,0x74005e421113,0x73005c421013,0x73005c411013,0x6e0059411012,0x6e0059401012,0x680056401011,0x6100523f1010,0x5c004e3f100f,0x4f00453e100d,0x4e00433e0f0d]
  | 48 => #[0x48003f3e0f0c,0x46003d3d0f0c,0x4000383d0f0b,0x3a00333d0f0a,0x34002e3d0f09,0x2d00293d0f08,0x2600223d0f07,0x1d001a3d0e06,0x1300113d0e05,0x3d0e04,0x180017410c03,0x1e001c410c04,0x240022410c05,0x240022420c05,0x2a0027420c06,0x2f002b430c07,0x34002e430b08,0x390032440b09,0x3e0036450b0a,0x430039450b0b,0x430039460b0b,0x48003c460b0c,0x50003f480a0e,0x550041490a0f,0x5900434a0a10,0x5900434b0a10,0x5e00454b0a11,0x6200474c0a12,0x6200474d0a12,0x6400444d0913,0x6400444e0913,0x6900454e0914,0x6900454f0914,0x6d00454f0915,0x6d0045500915,0x6d0045510915,0x6e0040510816,0x6e0040520816,0x6e003a540717,0x690033540617,0x5e002c510515,0x5a002c500514,0x57002c4f0513,0x53002b4e0512,0x4f00244e0412,0x4b00244d0411,0x4800234c0410,0x4400234b040f,0x4100234b040e,0x3c001b4a030e,0x39001b49030d,0x36001b49030c,0x36001b48030c,0x32001b48030b,0x32001b47030b,0x2f001a47030a,0x2f001a46030a,0x2b001a460309,0x240012450208,0x200012440207,0x1d0011430206,0x10000d410203,0x3d0003,0x3c0005]
  | 49 => #[0x3b0006,0x3b0007,0x3b0008,0x2f00093d0113,0x3100093d0114,0x3300093e0114,0x3500093e0115,0x3600093f0115,0x390009400116,0x490013400216,0x490013410216,0x4b0013430217,0x56001c440317,0x56001c450317,0x56001c460317,0x56001c470317,0x5e0024480417,0x5b0024490416,0x5800244a0415,0x5e002c4a0515,0x5a002c4a0514,0x5a002c4b0514,0x5700324b0612,0x5300324b0611,0x5300324a0611,0x4f00314a0610,0x4b00304a060f,0x47002f4a060e,0x4a00344a070e,0x46003349070d,0x41003149070c,0x3d002f48070b,0x38002d48070a,0x38002d47070a,0x34002a470709,0x310029460808,0x260022450806,0x52003a2b0d15,0x58003e2b0d16,0x6600492d0e17,0x67004a2e0e17,0x6c004f2f0f17,0x6d0050300f17,0x6f0052310f17,0x69004e310f16,0x6b0050320f16,0x6c0051330f16,0x6a0052341015,0x6c0053351015,0x680051361014,0x6a0053371014,0x64004f371013,0x660051381013,0x62004f391012,0x5b004d3b1110,0x58004b3c110f,0x5200463c110e,0x5400483d110e,0x4e00443d110d,0x4b00423e110c,0x45003d3e110b,0x3c00373f1209,0x3600323f1208,0x3a0035401208]
  | 50 => #[0x340030401207,0x2e002b401206,0x270025401205,0x21001f401204,0x1a0019401203,0x3d1303,0x3c1304,0xe000d3c1305,0x3b1305,0x1400123b1306,0x800063a1306,0x2b002637140a,0x30002a36140b,0x35002e35140c,0x37002f33140d,0x3d003432140e,0x42003831140f,0x4500392f1410,0x4e003f2c1412,0x5300432b1413,0x5d004b2b1514,0x5b00492a1514,0x60004d291515,0x1e001a381708,0x3c1704,0x800067331617,0x7f0066321617,0x7d0065311617,0x7c0063301617,0x5500472e1612,0x30002933150c,0x25001f33150b,0x2a002434150b,0x1e001934150a,0x150011351509,0x80005361508,0x371507,0x1a001a431403,0x210020441404,0x58004e4a140d,0x5c00514b130e,0x6200554c130f,0x6700594c1310,0x6d005c4d1311,0x7200604d1312,0x7b00644e1214,0x8100664e1215,0x8600694e1216,0x8600694d1216,0x8a00684b1117,0x8a0068491117,0x8a0068481117,0x830063461016,0x830063451016,0x7d0061451015,0x7d0061441015,0x7d0061431015,0x78005e431014,0x78005e421014,0x6c0057410f12,0x6c0057400f12,0x670054400f11,0x60004f3f0f10,0x5b004c3f0f0f]
  | 51 => #[0x59004a3e0f0f,0x5300473e0f0e,0x4d00413e0e0d,0x47003d3e0e0c,0x45003b3d0e0c,0x3f00373d0e0b,0x3900323d0e0a,0x33002d3d0e09,0x2c00273d0e08,0x2500213d0e07,0x1200103d0d05,0x3d0d04,0x10000f3e0d04,0x3e0d03,0x3e0d02,0x170016410b03,0x1e001c410b04,0x230021410b05,0x230021420b05,0x290026420b06,0x2f002a430b07,0x33002d430a08,0x380030440a09,0x3d0034450a0a,0x420037450a0b,0x47003a460a0c,0x4b003d480a0d,0x4e003c48090e,0x53003e49090f,0x57003f4a0910,0x57003f4b0910,0x5c00414b0911,0x6000424c0912,0x5d003e4d0812,0x62003e4d0813,0x62003e4e0813,0x66003f4e0814,0x66003f4f0814,0x6a00404f0815,0x6a0040500815,0x66003a500715,0x66003a510715,0x6a003a510716,0x64002c540517,0x580024510415,0x550024500414,0x4c001c4f0313,0x49001c4e0312,0x46001b4d0311,0x43001b4c0310,0x40001b4b030f,0x3700134a020e,0x34001349020d,0x31001349020c,0x31001348020c,0x2e001348020b,0x2e001347020b,0x2b001247020a,0x2b001246020a,0x210009460109,0x1f0009450108,0x1c0009440107,0x190009430106,0x410003]
  | 52 => #[0x1400033a010e,0x1900053a010f,0x2100073b0110,0x2500083b0111,0x2a00083c0112,0x3b00123c0213,0x3d00123d0213,0x3f00123d0214,0x4100123e0214,0x4400133e0215,0x4600133f0215,0x4f001b3f0315,0x53001c400316,0x53001c410316,0x5e0024440417,0x5e0024450417,0x5e0024460417,0x64002c470517,0x64002c480517,0x61002c490516,0x6200334a0615,0x5f00334a0614,0x5a00384b0712,0x5600374b0711,0x5600374a0711,0x5200374a0710,0x4e00354a070f,0x4c00384a080e,0x48003649080d,0x43003449080c,0x3f003248080b,0x3a002f48080a,0x3a002f47080a,0x35002d470809,0x37002f470909,0x32002b460908,0x270023450906,0x54003e2b0e15,0x5b00422b0e16,0x68004c2d0f17,0x6a004d2e0f17,0x6e00522f1017,0x700053301017,0x710055311017,0x6b0051311016,0x6d0053321016,0x6f0054331016,0x6a0054361114,0x6b0055371114,0x660052371113,0x670053381113,0x630051391112,0x5f004f3a1111,0x59004c3c120f,0x5300483c120e,0x55004a3d120e,0x4f00463d120d,0x4c00433e120c,0x46003f3e120b,0x42003c3f120a,0x280026401305,0x210020401304,0x1a0019401303,0x130012401302]
  | 53 => #[0x3c1404,0xf000e3c1405,0x3b1405,0x1500133b1406,0xa00083a1406,0x1b00183a1407,0x20001d391408,0x250021381409,0x44003a31150f,0x49003e301510,0x47003b2f1510,0x4e00422f1511,0x4c003f2e1511,0x5200432d1512,0x4f00412c1512,0x5700472c1513,0x5500452b1513,0x82006a381616,0x800068371616,0x820068341617,0x41003730150f,0x3b003331150e,0x32002b31150d,0x36002e32150d,0x2c002532150c,0x57004d4a130d,0x6600574c1210,0x6b005a4d1211,0x71005e4d1212,0x7600614e1213,0x8400664e1116,0x8400664d1116,0x8800654a1017,0x880065491017,0x880065481017,0x880065471017,0x830063471016,0x7b005e450f15,0x7b005e440f15,0x7b005e430f15,0x76005c430f14,0x76005c420f14,0x710059420f13,0x710059410f13,0x6a0054410e12,0x6a0054400e12,0x650051400e11,0x5f004d3f0e10,0x59004a3f0e0f,0x5700483e0e0f,0x5200453e0e0e,0x3e00353d0d0b,0x3800313d0d0a,0x32002c3d0d09,0x2b00263d0d08,0x2400203d0d07,0x1c00193d0d06,0x11000f3d0c05,0x3d0c04,0xf000d3e0c04,0x3e0c03,0x3e0c02,0x170016410a03,0x1d001b410a04]
  | 54 => #[0x230020410a05,0x230020420a05,0x280025420a06,0x2e0029430a07,0x32002b430908,0x37002f440909,0x3c003245090a,0x40003545090b,0x45003746090c,0x48003648080d,0x4c003848080e,0x51003a49080f,0x55003b4a0810,0x55003b4b0810,0x59003d4b0811,0x5a00384c0712,0x5a00384d0712,0x5e00394d0713,0x5e00394e0713,0x6200394e0714,0x6200394f0714,0x66003a4f0715,0x620033500615,0x620033510615,0x660033510616,0x5e0024540417,0x51001c510315,0x4e001c500314,0x4300134f0213,0x4100134e0212,0x3e00134d0211,0x3c00134c0210,0x2f00094b010f,0x2d00094a010e,0x2b000949010d,0x29000949010c,0x29000948010c,0x26000948010b,0x26000947010b,0x24000947010a,0x46000a,0x460009,0x450008,0x440007,0x430006,0x3a0109,0x3a010a,0x3a010b,0x3a010c,0xc00013a010d,0x22000c3a020e,0x27000e3a020f,0x2e00103b0210,0x3200103b0211,0x40001a3c0312,0x43001a3c0313,0x45001b3d0313,0x48001b3d0314,0x4a001b3e0314,0x4d001b3e0315,0x5600243f0415,0x5b0024400416,0x5b0024410416,0x64002c440517]
  | 55 => #[0x64002c450517,0x64002c460517,0x690033470617,0x690033480617,0x660033490616,0x6a003a490716,0x66003a4a0715,0x6200394a0714,0x5d003e4b0812,0x59003d4a0811,0x51003a4a080f,0x53003e4a090f,0x4e003c4a090e,0x4a003a49090d,0x45003749090c,0x40003548090b,0x3c003248090a,0x3c003247090a,0x380030470a09,0x33002d460a08,0x280025450a06,0x5700412b0f15,0x5e00452b0f16,0x6b004f2d1017,0x6c00512e1017,0x720056301117,0x740058311117,0x6d0054311116,0x6f0056321116,0x710057331116,0x6c0055341115,0x6e0056351115,0x670054371213,0x690056381213,0x650053391212,0x6100513a1211,0x5d004f3b1210,0x4d00443e130c,0x4700403e130b,0x43003d3f130a,0x3d00383f1309,0x3700333f1308,0x3a0036401308,0x340031401307,0x2e002c401306,0x130013401402,0x3d1403,0x260022381509,0x2c002737150a,0x31002b36150b,0x37003035150c,0x39003133150d,0x3e003532150e,0x7700653d1613,0x7500633c1613,0x7b00673c1614,0x7a00663b1614,0x80006a3b1615,0x7e00683a1615,0x7d0067391615,0x83006b391616,0x6900552e1515,0x5400462e1512,0x5600482f1512]
  | 56 => #[0x28002234140b,0x1c001734140a,0x13000f351409,0x10000361408,0x371407,0x1a0019431303,0x210020441304,0x56004c4a120d,0x5b00504b120e,0x6100534c120f,0x6f005b4d1112,0x74005e4e1113,0x7a00614e1114,0x7f00644e1115,0x8300634d1016,0x8800654b1017,0x860062490f17,0x860062480f17,0x860062470f17,0x810060470f16,0x810060460f16,0x810060450f16,0x79005b450e15,0x79005b440e15,0x79005b430e15,0x740059430e14,0x740059420e14,0x6f0056420e13,0x6f0056410e13,0x64004f400d11,0x5d004b3f0d10,0x5800483f0d0f,0x5600463e0d0f,0x5100433e0d0e,0x4b003f3e0d0d,0x46003c3e0d0c,0x4300393d0d0c,0x3c00333d0c0b,0x37002f3d0c0a,0x30002a3d0c09,0x2a00253d0c08,0x23001f3d0c07,0x1b00183d0c06,0xf000d3d0b05,0x3d0b04,0xe000c3e0b04,0x3e0b03,0x3e0b02,0x160015410903,0x1c001a410904,0x22001f410905,0x22001f420905,0x270023420906,0x2c0026430807,0x310029430808,0x35002d440809,0x3a002f45080a,0x3f003245080b,0x43003446080c,0x46003348070d,0x4a003448070e,0x4e003549070f,0x5200374b0710,0x5700324c0612]
  | 57 => #[0x5700324d0612,0x5b00324d0613,0x5b00324e0613,0x5f00334e0614,0x5f00334f0614,0x5e002c4f0515,0x5e002c500515,0x61002c510516,0x490013530216,0x470013510215,0x370009500114,0x3500094f0113,0x3400094e0112,0x3300094d0111,0x3100094c0110,0x4c0010,0x4b000f,0x4a000e,0x49000d,0x49000c,0x48000c,0x48000b,0x47000b,0x47000a,0x3b0208,0x3a0209,0x3a020a,0xe00043a020b,0x1600083a020c,0x1f000f3a030c,0x2500123a030d,0x2a00143a030e,0x2e00153a030f,0x3600183b0310,0x3a00193b0311,0x4600223c0412,0x4a00223c0413,0x4c00233d0413,0x4f00233d0414,0x5100233e0414,0x5a002b3e0515,0x5c002c3f0515,0x61002c400516,0x61002c410516,0x690033440617,0x690033450617,0x6e003a460717,0x6e003a470717,0x6e003a480717,0x6e0040490816,0x6a00404a0815,0x66003f4a0814,0x6000424b0912,0x5c00414a0911,0x5500414a0a0f,0x50003f4a0a0e,0x4b003d490a0d,0x47003a490a0c,0x420037480a0b,0x3d0034480a0a,0x3d0034470a0a,0x390032470b09,0x34002e460b08,0x290026450b06]
  | 58 => #[0x5a00442b1015,0x6000482b1016,0x6d00522d1117,0x6f00542e1117,0x7000552f1117,0x710058321216,0x73005a331216,0x6e0057341215,0x700059351215,0x6c0056361214,0x6d0058371214,0x6200533a1311,0x5e00503b1310,0x5a004e3c130f,0x5400493c130e,0x56004b3d130e,0x5000473d130d,0x3e00393f1409,0x3800343f1408,0x3b0037401408,0x350032401407,0x2f002c401406,0x280026401405,0x210020401404,0x1a001a401403,0x3d1503,0x3c1504,0x10000f3c1505,0x3b1505,0x1600143b1506,0xc000a3a1506,0x1c00193a1507,0x21001e391508,0x5f005540160e,0x65005940160f,0x6a005d401610,0x69005c3f1610,0x6f00603f1611,0x7300623e1612,0x7c0062311517,0x7a0061301517,0x74005d301516,0x72005b2f1516,0x6b00572f1515,0x3f003530140f,0x3a003131140e,0x31002931140d,0x34002c32140d,0x2a002432140c,0x2e002733140c,0x23001e33140b,0x5a004e4b110e,0x5f00524c110f,0x6500554c1110,0x6a00584d1111,0x73005c4e1013,0x78005e4e1014,0x7d00614e1015,0x8300634e1016,0x8600624b0f17,0x8600624a0f17,0x83005e490e17,0x83005e480e17,0x83005e470e17]
  | 59 => #[0x7e005c470e16,0x7e005c460e16,0x7e005c450e16,0x770057440d15,0x770057430d15,0x720055430d14,0x720055420d14,0x6e0053420d13,0x6e0053410d13,0x690051410d12,0x690051400d12,0x62004c400c11,0x5b00483f0c10,0x5600453f0c0f,0x5400443e0c0f,0x4f00413e0c0e,0x4a003d3e0c0d,0x45003a3e0c0c,0x4200373d0c0c,0x3b00313d0b0b,0x35002d3d0b0a,0x2f00293d0b09,0x2900233d0b08,0x22001e3d0b07,0x1a00173d0b06,0xe000b3d0a05,0x3d0a04,0xd000b3e0a04,0x3e0a03,0x3e0a02,0x160015410803,0x21001e420805,0x250021430706,0x2a0024430707,0x2f0027440708,0x34002a440709,0x38002d45070a,0x41003146070c,0x43002e47060d,0x43002e48060d,0x47002f48060e,0x47002f49060e,0x4b003049060f,0x4f00314b0610,0x57002c4e0513,0x5a002c4f0514,0x56001c550317,0x390009550116,0x370009520114,0x3d0203,0x3d0204,0x3c0205,0x3b0307,0x3b0308,0xe00063b0309,0x3a0309,0xf00063a030a,0x18000b3a030b,0x2400153a040c,0x2a00183a040d,0x2f001a3a040e,0x34001c3a040f,0x3c001f3b0410,0x4000253b0510]
  | 60 => #[0x4400263b0511,0x4900273b0512,0x4b00283c0512,0x4f00293c0513,0x51002a3d0513,0x55002a3d0514,0x57002b3e0514,0x5f00323e0615,0x6100333f0615,0x660033400616,0x660033410616,0x6a003a410716,0x6e003a440717,0x6e003a450717,0x720041470817,0x720041480817,0x710046490916,0x7100464a0916,0x6d00454a0915,0x6d00454b0915,0x6200474b0a12,0x4d003f4a0b0d,0x48003c490b0c,0x430039490b0b,0x3e0036480b0a,0x35002f470c08,0x2f002b460c07,0x240022450c05,0x1e001c440c04,0x180017430c03,0x5500412c1014,0x5c00472b1115,0x63004b2b1116,0x740059301217,0x76005b311217,0x70005a341315,0x72005b351315,0x6d0059361314,0x6f005a371314,0x690056371313,0x6b0058381313,0x660055391312,0x5b004f3c140f,0x57004d3d140e,0x5100483d140d,0x4e00463e140c,0x4800413e140b,0x4a00433f140b,0x44003e3f140a,0x21001e3b1507,0x2600223a1508,0x2b0027391509,0x30002b38150a,0x31002c38160a,0x36003037160b,0x3b003436160c,0x40003835160d,0x45003c34160e,0x5b004b2d1613,0x60004f2c1614,0x240020371709,0x3b1705,0x3c0038431608,0x42003e431609]
  | 61 => #[0x48004343160a,0x4e004743160b,0x54004c43160c,0x59005143160d,0x5f005542160e,0x65005942160f,0x6a005d421610,0x6a005d411610,0x700061411611,0x760065411612,0x760065401612,0x7b0069401613,0x7a00673f1613,0x80006b3f1614,0x7e006a3e1614,0x84006d3e1615,0x83006c3d1615,0x81006b3c1615,0x87006e3c1616,0x86006d3b1616,0x84006c3a1616,0x800066341517,0x7f0065331517,0x780061331516,0x770060321516,0x6f005a311515,0x6d0058311415,0x660053311414,0x5f004e311413,0x45003a32140f,0x27002134130b,0x20001b35130a,0x371307,0x6800564e1011,0x6e00594f1012,0x73005c4f1013,0x76005c500f14,0x7b005e500f15,0x810060500f16,0x81005a4b0d17,0x81005a4a0d17,0x7c00594a0d16,0x7c0059490d16,0x7c0059480d16,0x770057470d15,0x750053470c15,0x750053460c15,0x700052460c14,0x700052450c14,0x6b0050450c13,0x6b0050440c13,0x67004e430c12,0x62004c420c11,0x600049420b11,0x5b0047420b10,0x5b0047410b10,0x570044410b0f,0x570044400b0f,0x520042400b0e,0x4d003f400b0d,0x4b003d3f0b0d,0x46003a3f0b0c,0x3f00353f0a0b,0x3a00313f0a0a]
  | 62 => #[0x37002e3e0a0a,0x31002a3e0a09,0x2c00263e0a08,0x2500213e0a07,0x1f001b3e0a06,0x1700143e0a05,0x1600133e0905,0xb000a3e0904,0x3e0903,0x3e0902,0x10000f410802,0x2a0024440707,0x41003148070c,0x3f002d48060c,0x43002e49060d,0x4b00304b060f,0x4f00314c0610,0x50002b4d0511,0x580024530415,0x5b0024540416,0x53001c540316,0x380009520115,0x510014,0x500013,0x4f0012,0x4e0011,0xe0009410103,0x3d0205,0x3c0306,0x3c0307,0xf00073c0308,0x17000d3c0309,0x1e00103c030a,0x2300133c030b,0x2800153c030c,0x2d001b3c040c,0x31001d3c040d,0x36001e3c040e,0x3a001f3c040f,0x3d00213d040f,0x4100213d0410,0x4500283d0510,0x4900293d0511,0x4b002a3e0511,0x4f002a3e0512,0x51002b3f0512,0x55002b3f0513,0x5a002c400514,0x5a002c410514,0x620033410615,0x620033420615,0x720041490817,0x7200414a0817,0x7200414b0817,0x6e00404b0816,0x7100464b0916,0x7100464c0916,0x6900454d0914,0x6b00494d0a14,0x6700484d0a13,0x5e00454c0a11,0x5900434c0a10,0x5700444c0b0f,0x5200424b0b0e]
  | 63 => #[0x4d003f4b0b0d,0x48003c4a0b0c,0x3e0036490b0a,0x3a0033480c09,0x2a0027460c06,0x4b003a2e1012,0x50003e2d1013,0x5700432d1014,0x5e00472d1015,0x60004a2d1115,0x77005c321217,0x79005d331217,0x7b005e341217,0x74005b341216,0x76005c351216,0x78005d361216,0x72005a361215,0x73005b371215,0x75005e371315,0x77005f381315,0x72005d391314,0x6e005b3a1313,0x70005c3b1313,0x6a00583b1312,0x6b005a3c1312,0x6600563c1311,0x6700583d1311,0x6200543d1310,0x6400553e1310,0x5e00513e130f,0x5f00533e140f,0x59004f3e140e,0x5b00513f140e,0x56004c3f140d,0x5000483f140c,0x52004a40140c,0x4c004540140b,0x47004140140a,0x41003c401409,0x41003c411409,0x3b0037411408,0x350032411407,0x2f002c411406,0x280026411405,0x210020411404,0x2d002837160a,0x32002d36160b,0x38003135160c,0x4c0041301710,0x46003d31170f,0x41003832170e,0x3b003433170d,0x36002f34170c,0x30002a35170b,0x2a002536170a,0x170014391707,0xf000d3a1706,0x3c0038421608,0x42003e421609,0x48004342160a,0x4e004741160b,0x54004c41160c,0x59005141160d,0x5f005541160e]
  | 64 => #[0x7d0064321517,0x6900552f1415,0x6300502f1414,0x2d002633130c,0x22001c33130b,0x1a001534130a,0x11000d351309,0x361308,0x4f00464a110c,0x5e00504c100f,0x6300534d1010,0x6800564d1011,0x6e00594e1012,0x76005c4f0f14,0x7b005e4f0f15,0x7b005e4e0f15,0x8100604e0f16,0x83005e4b0e17,0x83005e4a0e17,0x81005a490d17,0x81005a480d17,0x81005a470d17,0x7c0059470d16,0x7c0059460d16,0x7c0059450d16,0x770057450d15,0x750053440c15,0x700052430c14,0x700052420c14,0x6b0050420c13,0x6b0050410c13,0x67004e410c12,0x67004e400c12,0x600049400b11,0x5900453f0b10,0x5500433f0b0f,0x5200413e0b0f,0x4d003e3e0b0e,0x48003b3e0b0d,0x4300383e0b0c,0x4000353d0b0c,0x39002f3d0a0b,0x34002b3d0a0a,0x2e00273d0a09,0x2700223d0a08,0x20001c3d0a07,0x1800153d0a06,0xc00093d0905,0x3d0904,0x150014410703,0x20001d420705,0x24001f430606,0x290022430607,0x2e0025440608,0x320027440609,0x37002945060a,0x39002746050b,0x3d002847050c,0x41002948050d,0x44002a48050e,0x44002a49050e,0x48002a49050f,0x4c002b4a0510,0x4800234b0410]
  | 65 => #[0x4b00244b0411,0x4b00244c0411,0x5200244e0413,0x5200244f0413,0x4e001c4f0314,0x550016,0x3e0302,0x3d0303,0x3d0304,0x3c0305,0x3b0407,0x900033b0408,0x15000c3b0409,0xa00043a0409,0x16000c3a040a,0x2200163a050b,0x29001a3a050c,0x2e001d3a050d,0x3400203a050e,0x3900223a050f,0x44002b3b0610,0x48002c3b0611,0x4d002d3b0612,0x4f002f3c0612,0x5300303c0613,0x5500303d0613,0x5d00373d0714,0x5f00383e0714,0x6300393e0715,0x6500393f0715,0x6a003a400716,0x6e0040410816,0x750047470917,0x750047480917,0x74004b490a16,0x74004b4a0a16,0x70004a4a0a15,0x70004a4b0a15,0x6e004e4b0b14,0x69004c4b0b13,0x65004a4b0b12,0x5800474a0c0f,0x5300444a0c0e,0x4e00414a0c0d,0x49003e490c0c,0x44003b490c0b,0x3f0037480c0a,0x360031470d08,0x30002c460d07,0x250022450d05,0x1f001d440d04,0x180017430d03,0x4a003b2d1112,0x5700432c1114,0x65004e2b1216,0x76005c301317,0x78005d311317,0x73005b321316,0x75005c331316,0x6a0058371413,0x6c005a381413,0x680057391412,0x6300553a1411,0x5f00523b1410]
  | 66 => #[0x45003f3f150a,0x3f003a3f1509,0x3800353f1508,0x3b0038401508,0x350032401507,0x2f002d401506,0x290027401505,0x220021401504,0x1100103c1605,0x1700153b1606,0x22001f3b1607,0x2700233a1608,0x2c0028391609,0xb000b401601,0x1b001a411603,0x220021411604,0x2f002d421606,0x81006a3d1515,0x8000693c1515,0x86006c3c1516,0x84006b3b1516,0x83006a3a1516,0x7d0062331417,0x77005f331416,0x75005d321416,0x500042311311,0x170013361209,0x371207,0x59004c4c100e,0x6700544e0f11,0x6c00574f0f12,0x7100594f0f13,0x740059500e14,0x79005b500e15,0x7e005c500e16,0x7e00564b0c17,0x7e00564a0c17,0x7a00554a0c16,0x7a0055490c16,0x7a0055480c16,0x750053480c15,0x73004f470b15,0x73004f460b15,0x6e004e450b14,0x69004c450b13,0x69004c440b13,0x65004a430b12,0x5e0045420a11,0x590043420a10,0x590043410a10,0x550041410a0f,0x550041400a0f,0x50003f400a0e,0x4b003d400a0d,0x49003b3f0a0d,0x4400383f0a0c,0x3e00323f090b,0x39002f3f090a,0x35002c3e090a,0x3000283e0909,0x2a00243e0908,0x24001f3e0907,0x1d001a3e0906,0x1500123e0805]
  | 67 => #[0xa00083e0804,0x3e0803,0x3e0802,0x290022440607,0x39002747050b,0x3d002848050c,0x51001c530315,0x490013540216,0x520015,0x3d0305,0x3c0406,0x900043c0407,0x14000c3c0408,0x1c00123c0409,0x2200153c040a,0x2b001d3c050b,0x3000203c050c,0x3500223c050d,0x3a00243c050e,0x3e00253c050f,0x4100273d050f,0x49002e3d0610,0x4d002f3d0611,0x4f00303e0611,0x5300313e0612,0x5500313f0612,0x5900323f0613,0x620039400714,0x620039410714,0x66003a410715,0x66003a420715,0x750047490917,0x7500474a0917,0x7500474b0917,0x74004b4b0a16,0x74004b4c0a16,0x6e004e4d0b14,0x69004c4d0b13,0x5800474c0c0f,0x5800474b0c0f,0x5300444b0c0e,0x4e00414b0c0d,0x49003e4a0c0c,0x3f0037490c0a,0x3b0035480d09,0x2b0027460d06,0x4d003d2e1112,0x5200402d1113,0x5900452d1114,0x79005f321317,0x7b0060331317,0x7d0061341317,0x76005d341316,0x78005f351316,0x790060361316,0x73005c361315,0x6f005d3a1413,0x71005e3b1413,0x6b005a3b1412,0x6d005c3c1412,0x6700583c1411,0x6900593d1411,0x6300553d1410,0x6500573e1410]
  | 68 => #[0x47004240150a,0x41003d401509,0x41003d411509,0x3b0038411508,0x350032411507,0x2f002d411506,0x290027411505,0x220021411504,0x1c001a3a1607,0x22001f391608,0x280023381609,0x130013401602,0x290027411605,0x2f002d411606,0x360033421607,0x7e00673b1515,0x7d00663a1515,0x7b0065391515,0x810069391516,0x7a0060311417,0x78005f301417,0x72005a301416,0x7000592f1416,0x4b003e2f1311,0x4e0040301311,0x46003a301310,0x3e003330130f,0x38002f31130e,0x33002b32130d,0x29002232130c,0x361208,0x4e00454a100c,0x5400494b100d,0x6200514d0f10,0x6700544d0f11,0x6c00574e0f12,0x7100594e0f13,0x76005c4e0f14,0x7400594f0e14,0x79005b4f0e15,0x79005b4e0e15,0x7e005c4e0e16,0x7e0056490c17,0x7e0056480c17,0x7e0056470c17,0x7a0055470c16,0x7a0055460c16,0x7a0055450c16,0x750053450c15,0x73004f440b15,0x6e004e430b14,0x6e004e420b14,0x69004c420b13,0x69004c410b13,0x65004a410b12,0x65004a400b12,0x5e0045400a11,0x5700423f0a10,0x5300403f0a0f,0x51003e3e0a0f,0x4c003b3e0a0e,0x4700383e0a0d,0x4200353e0a0c,0x3f00333d0a0c]
  | 69 => #[0x38002d3d090b,0x3200293d090a,0x2c00253d0909,0x2600203d0908,0x1f001a3d0907,0x1700133d0906,0x900073d0805,0x3d0804]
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
  k < 4424 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4416 : ∀ i : Fin 8, validPacked (4416+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4424) : validPacked i := by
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

def localPhase0 : Phase := ⟨0,64,600,12⟩
def refs0 : Array ℕ := #[0xa000900080007000700060006000500050004000300030002000200010000,0x150015001400140013001200110010000f000f000e000e000d000c000b000b,0x20001f001f001e001d001d001c001b001a001a001900180018001700170016,0x26002600260025002500250025002500240024002300220022002200210020,0x2b002a002a002a002900290028002800280027002700270026002600260026,0x3500340033003200310030002f002f002e002d002d002d002c002b002b002b,0x400040003f003f003e003e003d003d003c003b003a00390038003700360036,0x50004f004e004d004c004b004a004900480047004600450044004300420041,0x5d005d005c005b005b005a0059005800570056005500540053005200510050,0x660066006500650064006400630063006200620061006100600060005f005e,0x6d006d006d006c006b006b006b006a00690069006800680068006700670066,0x74007400730073007200720072007100710071007000700070006f006f006e,0x7c007b007b007b007a007a0079007800780077007600760076007500750074,0x8300820082008100800080007f007f007f007e007e007e007d007c007c007c,0x8c008b008a008a008900880087008700860086008500850084008400830083,0x9b009a00990098009700960095009400930092009100900090008f008e008d,0xaa00a900a800a700a600a500a400a300a200a100a0009f009e009d009c009b,0xba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab,0xc400c400c300c300c200c200c100c000c000bf00be00be00bd00bc00bb00ba,0xc800c800c800c700c700c700c700c700c700c700c600c600c600c500c500c4,0xcf00ce00ce00cd00cd00cc00cb00ca00ca00ca00c900c900c900c900c800c8,0xdb00da00d900d800d700d700d600d600d500d400d300d300d200d200d100d0,0xe600e500e400e400e300e300e200e100e000df00de00de00dd00dd00dc00dc,0xf100f100f000f000ef00ee00ed00ec00ec00eb00ea00e900e900e800e700e7,0xf900f900f800f700f700f600f600f500f400f300f200f200f000f000f100f1,0x105010401030103010201010100010000ff00fe00fd00fc00fb00fb00fa00fa,0x1100110010f010f010e010e010d010c010b010b010a010a0109010801070106,0x115011501150115011501150115011501150115011401130113011201120111,0x117011601160114011401140115011501150115011501150115011501150115,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0x130012f012e012d012c012b012a012901280127012601250124012301220121,0x140013f013e013d013c013b013a013901380137013601350134013301320131,0x14c014b014a0149014901480147014601460145014401440143014201410140,0x154015401530153015201520151015101500150014f014f014e014e014d014d,0x15d015c015c015b015a015a015a015901590159015801570157015601560155,0x16501640164016401630163016201620162016101600160015f015f015e015d,0x16d016c016c016b016b016a0169016801680168016701670166016601660165,0x17401730173017201720172017101710170016f016f016f016e016e016e016d,0x1300130017a012e017901790178017801770177017601760175017501740174,0x186018501840183018201810180017f017e017d017c01350134017b01320132,0x19201910190018f018f018e018e018d018d018c018b018a0189018801870186,0x19e019d019c019c019b019b019a019a01990199019801970196019501940193,0x1a601a601a501a501a401a401a401a301a301a201a101a001a0019f019f019e,0x1aa01aa01a901a901a901a901a901a901a901a801a701a701a701a701a701a6,0x1b101b001af01af01af01ae01ad01ac01ac01ac01ac01ab01ab01ab01aa01aa,0x1bb01ba01ba01b901b901b801b701b701b601b501b401b401b301b201b201b2,0x1c601c501c401c401c301c301c201c201c101c001bf01bf01be01bd01bc01bc,0x1ce01ce01cd01cd01cc01cb01cb01ca01ca01c901c901c801c701c7]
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

def localPhase1 : Phase := ⟨0,64,612,12⟩
def refs1 : Array ℕ := #[0x1d901d801d701d601d601d501d501d401d401d301d201d201d101d101d001cf,0x1e401e401e301e301e201e101e001df01de01de01dd01dd01dc01db01da01da,0x1ef01ee01ee01ed01ec01ec01eb01ea01e901e901e801e701e701e601e601e5,0x1f601f601f601f501f501f401f401f401f301f301f201f101f101f101f001ef,0x2c01f901f901f901f801f801f701f701f700280028002801f601f601f601f6,0x2020201020001ff003201fe01fd01fd01fc01fb01fb01fb01fa01fa01fa01fa,0x20d020d020c020c020b020b020a020a02090208020702060205020402030203,0x21c021b021a0219021802170216021502140213021202110210020f020e0042,0x22902290228022702270226022502240223022202210220021f021e021d021c,0x660066006500650064006400630063006200620061006100600060005f005f,0x22e022e022e022d022c022c022c022b022a0069006800680068006700670066,0x23702370236023602350234023402330233023302320232023202310230022f,0x23e023d023d023d023c023c023b023a023a0078023902390239023802380237,0x245024402440243008100810242024202420241024102410240023f023f023f,0x24f024e024d024d024c024b024a024a02490249024802470246024602450245,0x25d025c025b025a02590258025702560255025402530252025202510250008e,0x26c026b026a0269026802670266026502640263026202610260025f025e025d,0x27c027b027a0279027802770276027502740273027202710270026f026e026d,0x28602860285028502840284028302820282028102800280027f027e027d027c,0x28a028a028a0289028902890289028902890289028802880288028702870286,0x29102900290028f028f028e028d028c028c028c028b00c900c900c9028a028a,0xdb00da00d902990298029802970297029602950294029402930293029200d1,0x2a200e500e400e402a102a102a0029f029e029d029c029c029b029b029a029a,0xf100f100f000f000ef00ef02a902a802a802a702a602a502a502a402a302a3,0xf900f900f802b102b102b002b002af02ae02ad02ac02ac02ab02ab02aa00f1,0x105010502ba02ba02b902b802b702b702b602b502b402b302b200fb00fa00fa,0x2be02be02bd02bd02bc02bc02bb010c010b010b010a010a0109010801070106,0x11501150115011501150115011501150115011501140116011602c002c002bf,0x11702c302c302c202c202c202c102c102c102c102c102c102c1011501150115,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0x2c602c502c4012d012c012b012a012901280127012601250124012301220121,0x140013f013e013d013c013b013a02cf02ce02cd02cc02cb02ca02c902c802c7,0x14c014b014a0149014901480147014601460145014401440143014201410140,0x154015401530153015201520151015101500150014f014f014e014e014d014d,0x15d015c015c015b015a015a015a015901590159015801570157015601560155,0x2d001640164016401630163016201620162016101600160015f015f015e015d,0x16d016c016c016b016b016b02d402d302d302d302d202d202d102d102d102d0,0x17401730173017201720172017101710170016f016f016f016e016e016e016d,0x2d902d902d802d702d602d602d5017801770177017601760175017501740174,0x186018501840183018201810180017f017e017d017c02dd02dc02db02da02da,0x19202e602e502e402e402e302e302e202e202e102e002df02de018801870186,0x2eb02ea02e902e902e802e802e7019a01990199019801970196019501940193,0x2ef02ef02ee02ee02ed01a401a401a301a301a201a101a101a102ec02ec02eb,0x2f302f302f201a901a901a901a901a901a902f102f002f002f002f002f002ef,0x2f802f702f602f601af01ae01ad02f502f502f502f502f402f402f402f302f3,0x30002ff02ff02fe02fe01b801b701b702fd02fc02fb02fb02fa02f902f902f9,0x30a0309030803080307030703060306030501c1030403040303030203010301,0x1cf01cf0311031103100310030f030e030e030d01ca01c901c9030c030b030b]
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

def localPhase2 : Phase := ⟨0,64,624,12⟩
def refs2 : Array ℕ := #[0x31c031b031a0319031903180318031703170316031503150314031403130312,0x32703270326032603250324032303220321032103200320031f031e031d031d,0x332033103310330032f032f032e032d032c032c032b032a032a032903290328,0x338033803380337033701f501f501f503360336033503340334033403330332,0x1fa033b033b033b033a033a0339033903390339033903390338033803380338,0x345034403430342034203410340033f033e033d033d033d033c033c033c033c,0x3500350034f034f034e034e034d034d034c034b034a03490348034703460346,0x35f035e035d035c035b035a0359035803570356035503540353035203510351,0x22902290228022702270226022502240223022202210363036203610360035f,0x3660366036503650364006400630063006200620061006100600060005f005f,0x36e036d036d036c036b036b036b036a03690369036803680368036703670366,0x37503750374037403730235023503720372037203710371037103700370036f,0x23f037c037c037c037b037b037a037903790379037803780377037603760375,0x38403830383038203820382038103800380037f037f037f037e037d037d037d,0x38d038c038b038b038a03890388038803870387038602480385038503840384,0x39b039a03990398039703960395039403930392039103900390038f038e038e,0x3aa03a903a803a703a603a503a403a303a203a103a0039f039e039d039c039b,0x3ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ac03ab,0x3c403c403c303c303c203c203c103c003c003bf03be03be03bd03bc03bb03ba,0x3c803c803c803c703c703c703c702890289028903c603c603c603c503c503c4,0x3cf03ce03ce03cd03cd03cc03cb03ca03ca03ca03c9028b028b028b03c803c8,0x3d803d703d603d503d403d403d303d303d203d103d003d00293029302920292,0x2a203e103e003e003df03df03de03dd03dc03db03da03da03d9029b029a029a,0x2aa02aa02ab02ab03e603e603e503e403e403e303e202a502a502a402a302a3,0x3ec03ec03eb03ea03ea03e903e903e803e702ad02ac02ac02ab02ab02aa02aa,0x3ef03ef03ee02ba02b902b802b702b702b602b502b402b302b202b203ed03ed,0x2be02be02bd02bd02bc02bc02bb03f603f503f503f403f403f303f203f103f0,0x2c102c102c102c102c102c102c102c102c1011501140116011602c002c002bf,0x11702c302c302c202c202c202c102c102c102c102c102c102c102c102c102c1,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70121,0x140013f013e013d013c013b013a02cf02ce02cd02cc02cb02ca02c902c802c7,0x14c014b014a0149014901480147014601460145014401440143014201410140,0x154015401530153015201520151015101500150014f014f014e014e014d014d,0x15d015c015c015b015a015a015a015901590159015801570157015601560155,0x2d0040804080408040704070406040604060405040404040403015f015e015d,0x16d016c016c016b016b016b02d402d302d302d302d202d202d102d102d102d0,0x3ef03f103f1017201720172017101710170016f016f016f016e016e016e016d,0x2d902d902d802d702d602d602d502d5040b040b040a040a0409040903ef03ef,0x4140413041204110410040f040e040d040c017d017c02dd02dc02db02da02da,0x4190418041702e402e402e302e302e202e202e102e002df02de041604150414,0x42102ea02e902e902e802e802e702e704200420041f041e041d041c041b041a,0x2ef02ef02ee02ee02ed02ed02ed042504250424042304230423042204220421,0x2f302f302f202f202f202f202f202f202f204270426042604260426042602ef,0x42d02f702f602f602f6042c042b042a042a042a042a04290429042904280428,0x43704360436043504350434043304330432043104300430042f042e042e042e,0x43f043e043d043d043c043c0306030603050305043b043b043a043904380438,0x312031204470447044604460445044404440443030d04420442044104400440]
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

def localPhase3 : Phase := ⟨0,64,636,12⟩
def refs3 : Array ℕ := #[0x4510450044f044e044e044d044d044c044c044b044a044a0399039904490448,0x45c045c045b045b045a04590458045704560456045504550454045304520452,0x4670466046604650464046404630462046104610460045f045f045e045e045d,0x46d046d046d046c046c046c046c046c046b046b046a04690469046904680467,0x472047104710470046f046f046e046e046e046e046e046e046d046d046d046d,0x47a047904780477047704760475034004740473047304730472047204720472,0x486048604850484048304830482048204810480047f047e047d047c047b047b,0x35f035e035d035c035b035a0359048e048d048c048b048a0489048804870487,0x5d02290228022702270226022502240223022202210363036203610360035f,0x49504950494049404930493049204920491049104900490048f048f005e005e,0x49c036e036e049b049a049a049a049904980498049704970497049604960495,0x4a404a404a304a304a204a204a204a104a004a0049f049f049f049e049e049d,0x4ac04ab04ab04aa04a904a904a804a704a704a704a604a6037804a504a504a4,0x45c04b104b104b004b004b004af0381038104ae04ae04ae04ad04ac04ac04ac,0x4bb04ba04b904b904b804b704b604b604b504b504b404b404b304b2045c045c,0x4480449031404c604c504c404c304c204c104c004bf04be04be04bd04bc04bc,0x4d504d404d304d204d104d004cf04ce04cd04cc04cb04ca04c904c804c70448,0x4e504e404e304e204e104e004df04de04dd04dc04db04da04d904d804d704d6,0x4ee04ee04ed03c303c203c204ec04eb04eb04ea04e904e904e804e704e604e5,0x4f204f204f204f104f104f104f103c703c703c704f004f004f004ef04ef04ee,0x4f804f704f704f604f604f504f404f303ca03ca03c903c903c903c904f204f2,0x501050004ff04fe04fd04fd04fc04fc04fb03d103d003d004fa04fa04f904f9,0x50705060505050505040504050303dd03dc03db03da03da03d903d905020502,0x4140414050c050c050b03e603e503e403e403e303e2050a050a050905080508,0x3ec03ec03eb03ea03ea03e903e903e803e7050e050d050d050c050c04140414,0x3ef03ef03ee03ee0517051605150515051405130512051105100510050f03ed,0x51a051a05190519051802bc02bb03f603f503f503f403f403f303f203f103f0,0x2c102c102c102c102c102c102c102c102c102c102c202c302c3051b051b0118,0x11702c302c302c202c202c202c102c102c102c102c102c102c102c102c102c1,0x52405230522052105200520051f051e051e051d051c01190118011801170117,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x140013f013e013d013c013b013a02cf02ce02cd02cc02cb02ca02c902c802c7,0x14c014b014a0149014901480147014601460145014401440143014201410140,0x154015401530153015201520151015101500150014f014f014e014e014d014d,0x529052805280527052605260526052505250159015801570157015601560155,0x2d00408040804080407040704060406040604050404040404030403052a0529,0x16d016c016c016b016b016b02d402d302d302d302d202d202d102d102d102d0,0x3ef03f103f1052f052f052f052e052e052d052c052c052c052b052b052b016d,0x533053305320531053002d602d502d5040b040b040a040a0409040903ef03ef,0x4140413041204110410040f040e040d040c0539053805370536053505340534,0x41904180417054205420541054105400540053f053e053d053c053b053a0414,0x421054a05490549054805480547054705460546054505440543041c041b041a,0x5500550054f054f054e054e054e054d054d054c054b04230423042204220421,0x428042805530553055305530553055305530552055105510426042604260550,0x55a055905580558055805570556055505550555055505540554042904280428,0x5630562043604350435056105600560055f055e055d055d055c055b055b055b,0x56d056c056b056b056a056a0569056905680568056705670566056505640564,0x448044805750575057405740573057205720571044305700570056f056e056e]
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

def localPhase4 : Phase := ⟨0,64,648,12⟩
def refs4 : Array ℕ := #[0x57d057c057b057a057a0579057905780578057705760576025b025b039a039b,0x384038405880588058705860585058405830582058105810580057f057e057e,0x59305920592059105900590058f058e058d058d058c058b058b058a058a0589,0x599059905990598059805980598059805970597059605950595059505940593,0x59e059d059d0471059c059c059b059b059b059b059b059b059a059a059a0599,0x5a705a605a505a405a405a305a205a205a105a0059f059f059e059e059e059e,0x48604860485048505b105b105b005b005af05ae05ad05ac05ab05aa05a905a8,0x35f035e035d035c035b035a0359048e048d048c048b048a0489048804870487,0x5b305b3005c005b005b005a005900580057005605b20220021f03610360035f,0x5bc05bc05bb05bb05ba05ba05b905b905b805b705b605b605b505b505b405b4,0x5c305c305c305c205c105c105c105c005bf05bf05be05be05be05bd05bd05bc,0x5ca05ca05c905c905c805c805c805c704a104a105c605c605c605c505c505c4,0x5d105d005d004ab05cf05cf05ce05cd05cd05cd05cc05cc05cc05cb05cb05ca,0x32705d605d605d505d505d505d405d405d405d305d305d305d205d105d105d1,0x5df05de05dd05dd05dc05db05da05da05d905d905d805d805d705d703270327,0x312031301d105ea05e905e805e705e605e505e405e305e205e205e105e005e0,0x5f905f805f705f605f505f405f305f205f105f005ef05ee05ed05ec05eb0312,0x4e504e40607060606050604060306020601060005ff05fe05fd05fc05fb05fa,0x6110611061004ed060f060f060e060d060d060c060b060b060a0609060804e5,0x61506150615061404f104f104f104f104f104f1061306130613061206120611,0x619061806180617061704f504f404f304f304f3061606160616061606150615,0x620061f061e04fe04fd04fd04fc04fc04fb061d061c061c061b061b061a061a,0x627050605050505050405040503062606250624062306230622062206210621,0x4140414050c050c050b050b062e062d062d062c062b062a062a062906280628,0x636063606350634063406330633063206310630062f050d050c050c04140414,0x17403ef03ee03ee0517051605150515051405130512051105100510050f050f,0x51a051a0519051905180518063d063c063b063b063a063a0639063801730637,0x2c102c102c102c102c102c102c102c102c102c102c202c302c3051b051b0118,0x64106400640063f063f063f063e02c102c102c102c102c102c102c102c102c1,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x140013f013e013d013c013b013a02cf02ce02cd02cc02cb02ca02c902c802c7,0x14c014b014a0149014901480147014601460145014401440143014201410140,0x645064506440644064301520151015101500150014f014f014e014e014d014d,0x529052805280527052605260526052505250525064906480648064706470646,0x2d00408040804080407040704060406040604050404040404030403052a0529,0x64f064e064e064d064d064d064c064b064b064b064a02d202d102d102d102d0,0x10503f103f1052f052f052f052e052e052d052c052c052c052b052b052b064f,0x533053305320531053005300653065306520652065106510650065001050105,0x2aa065d065c065b065a06590658065706560655065405370536053505340534,0x6630662066106600660065f065f065e065e053f053e053d053c053b053a02aa,0x66b066a06690669066806680667054705460546054505440543066606650664,0x6700670066f066f066e066e066e066d054d054c054b054b054b066c066c066b,0x672067206710671067106710671067106710552055105510551055105510670,0x55a067806770677067706760675067406740674067406730673055406720672,0x6820681056206800680067f067e067e067d067c067b067b067a0679055b055b,0x68c068b068a068a068906890688068806870687068606860685068406830683,0x39b039b069406940693069306920691069106900571068f068f068e068d068d]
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

def localPhase5 : Phase := ⟨0,32,660,12⟩
def refs5 : Array ℕ := #[0x69c069b069a06990699069806980697069706960695069500990099009a025d,0x245024506a606a606a506a406a306a206a1058306a006a0069f069e069d069d,0x6b006b006af06af06ae06ae06ae06ad06ad06ac06ab06aa06aa06a906a806a7,0x59b059b059b059a059a059a059a06b506b506b506b406b306b306b206b206b1,0x6b906b806b806b806b806b806b706b706b706b706b706b706b606b606b6059b,0x6c206c106c006bf06be06be06bd06bd06bc06bb06bb06ba06b906b906b906b9,0x6ca06ca06c906c906c806c806c706c706c606c605ac06c505aa06c406c306c2,0x21c021b021a02190218021706cd03570357048b048b0489048906cc048706cb,0x6d506d506d406d306d306d206d106d006cf06ce0055005400530052021d021c,0x6de06dd06dc06dc06db06db06da06da06d905b806d806d806d706d706d606d6,0x6e606e606e606e506e406e406e406e306e206e206e106e106e106e006e006df,0x6ee06ee06ed06ed06ed06ec06ec06eb06eb06eb06ea06e906e806e806e806e7,0x6f606f506f506f506f406f306f206f106f106f106f006f006f006ef06ef06ee,0x1e506fc06fc06fb06fb06fb06fa06fa06fa06f906f806f806f706f706f606f6,0x70407040703070307020702070107010700070006ff06ff06fe06fd01e501e4,0x1cf01d00002070e070d070c070b070a070a0709070807070707070607050705,0x71d071c071b071a0719071807170716071507140713071207110710070f01cf,0x72a072907280727072607250724072307220721072005fe05fd05fc071f071e,0x61106110610061007320732073107300730072f072e072e072d072c072b072a,0x736061506150615061506150614061406140614073507350735073407340733,0x61a061806180617061706170738073807380737073707370736073607360736,0x620061f061e073f073e073e073d073d073d073c073b073b073a07390739061a,0x627074807470747074607460745074407430742074107410740062206210621,0x1860186074b074b074a074a0749062d062d062c062b062a062a062906280628,0x74f074f074e074d074d0633074c063106310630074a074a074b074b01860186,0x759075907580758075707570756075607550755075407540753075207510750,0x763076207620762076107610760075f075e075e01720172075d075c075b075a,0x63e063e07680767076707670767076607660766076507650764076407640763,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x140013f013e013d013c013b076902cf02ce02cd02cc02cb02ca02c902c802c7,0x76e014c076d076c076c01480148076b01460145076a01440143014201410140,0x7770777077607760775077507740774077307730772077107700770076f076f,0x77e077d077d077d077c077c077c077b077b077a077907790779077807780777,0x7870786078607850785078507840783078307820781078007800780077f077e,0x78d078c078c078b078b078b078a078a078a0789078907890788078807880787,0x79507940794079307930793079207920792079107910790078f078e078e078e,0x79c079c079b079b079a079a079907980797079702b902b90796079607950795,0xf107a407a307a207a1065907a00657065706550655079f079f079e079d079d,0x7af07af07ae07ad066007ac065f07ab065e07aa07a907a807a707a607a500f1,0x7b807b707b607b607b507b507b407b407b307b307b207b207b107b107b007b0,0x7c107c007c007c007bf07be07be07bd07bd07bd07bc07bb07bb07ba07b907b8,0x7c607c507c507c507c507c507c507c407c407c307c207c207c207c207c207c1,0x7cc07cb07cb07ca07ca07ca07c907c907c907c807c707c707c607c607c607c6,0x7d607d507d407d307d307d207d107d007d007cf07cf07cf07ce07ce07cd07cd,0x7e007e007df07df07de07de07dd07dc07db07db07da07da07d907d807d707d7,0x25d025d07e707e707e607e607e507e407e40579044d07e307e307e207e107e1]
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

def localPhase6 : Phase := ⟨32,32,660,12⟩
def refs6 : Array ℕ := #[0x7ec069c07eb07ea069907e907e907e8069706960695069500990099009a025d,0x7f507f507f407f40247024707f307f307f207f107f007ef07ee07ee07ed07ed,0x7fe07fe06b106b107fd07fd07fc07fb07fb07fa07f907f807f807f707f707f6,0x800080008000800059b059b059b059b059a059a0471047007ff07ff07ff07fe,0x80206b806b806b806b806b8080108010801080108010801080106b706b70800,0x6c206c106c006bf06bf06be06bd06bc06bc06bb06bb06ba06b906b906b90802,0x48606ca048506c905b106c805b006c705ae06c605ac06c505aa05aa06c306c3,0x21c021b021a02190218021706cd03570357048b048b0489048906cc048706cb,0x8050805080406d3080306d106d106cf06cf06ce0054005400520052021c021c,0x80e080e080d080d080c080c080b080b080a0809080808080807080708060806,0x81608160816081508140814081308120812081208110811081108100810080f,0x5cd05cd05cc05cc05cc05cb05cb06ee06ee06ee081a08190819081808180817,0x821082008200820081f081e081d081c081c081c081b081b081b06f206f205cd,0x8280827082701e701e701e70826082608260825082408230822082208220822,0x7040830082f082f082e082e082d082d082c082b082a082a0829082908280828,0x1cf01d0070e070e070d070c070b070a070a0708070808320832070608310831,0x71d071c071b071a0719071807170716071507140713071207110710070f01cf,0x72a072907280727072607250724072307220721072005fe05fd05fc071f071e,0x61006100610061007320732073107300730072f072e072e072d072c072b072a,0x73804f304f304f3061606160616061606160616083408340834083408340833,0x83b083a08390839083808380837083608360835083508350835073807380738,0x8460845084508440844084308420841084108400840083f083e083d083d083c,0x85108510850084f084e084e084d084d084c084b084a084a0849084808470847,0x186018701880188085608560855062d062d062c062c08540854085308520852,0x636063606350634063406330633063206310630062f062f074b074b01860186,0x174075a086208610860085f085e085d085c085b085a085908580857050f050f,0x51a0519051907630518063d063d063b063b063b063a06390639017301730174,0x63e063e063e02c102c102c102c102c10767076702c302c3051b051b0765051a,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x1400140013e013d013c013b076902cf02cf02cd02cd02cb02ca086302c802c8,0x864014c014a0149014901480147014601460145014401440143014201410140,0x645064506440644064306430869086908680868086708670866086608650865,0x529052805280527052605260526052505250525064806480648064706470645,0x78a0789078907890788078807880406040604050404040304030403052a0529,0x64f064e064e064d064d064d064b064b064b064a064a064a086a086a086a078a,0x105086f086f086e086e086e086d086d086d086c086c086c086b052b064f064f,0x79c087408730873087208720871065306520652087006510650065001050105,0xf107a407a307a207a1065906580657065606550654079f08770876079d0875,0x7af07af07ae07ad066007ac065f07ab065e07aa07a907a907a707a707a500f1,0x7b707b707b6087807b507b507b407b407b307b307b207b207b107b107b007b0,0x87b087b087b087b087a0879087907bd07bd066d07bb07bb07bb07b907b907b8,0x7c707c707c707c707c607c607c607c607c6087d087c087c087c087c087c07c0,0x88408830883088308820882088108800880087f06730673087e087e087e087e,0x88e088d088c088b088b088a0889088908880887088608860885088506790884,0x8990898089708970896089608950895089408930892089208910890088f088f,0x25d025d07e707e707e607e607e507e407e4089d0690089c089c089b089a089a]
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

def localPhase7 : Phase := ⟨0,32,672,12⟩
def refs7 : Array ℕ := #[0x8a808a708a608a508a508a408a408a308a308a208a108a108a008a0089f089e,0x83008308b208b208b108b008af08ae08ad08ad08ac08ac08ab08aa08a908a9,0x8bc08bc08bb08bb08ba08ba08ba08b908b908b808b708b608b608b508b408b3,0x8c208c206b608c108c108c108c108c008c008c008bf06b406b408be08be08bd,0x8c608c508c508c508c508c508c408c308c308c308c308c308c208c208c208c2,0x6c206c106c006bf06be06be06bd06bd06bc06bb06bb08c708c608c608c608c6,0x8ca08ca08c908c908c806c806c706c706c606c605ac06c505aa06c406c306c2,0x8d0004f004e08cf08ce08cd021602140214021203550353035308cc035108cb,0x8dd08dd08dc08db08db08da08d908d808d708d608d508d408d308d208d108d0,0x6df08e508e408e408e308e308e208e208e108e108e008e008df08df08de08de,0x8ed08ed08ed08ec08eb08eb08eb08ea08e908e908e808e808e808e708e708e6,0x8f508f408f308f308f308f208f208f108f108f108f006ea08ef08ef08ef08ee,0x8fc08fb08fb08fb08fa08fa08f908f808f808f808f708f708f708f608f608f5,0x160901090109000900090008ff08ff08ff08fe06f906f908fd08fd08fc08fc,0x909090909080908090709070906090609050905090409040903090200160015,0x109140913091209110910090f090f090e090d090c090c090b090a090a,0x920091f091e091d091c091b091a071607150714091909180917091609150000,0x930092f092e092d092c092b092a092909280927092609250924092309220921,0x73307330833083309350935093409330933093209310931072d072c072b0930,0x736093809380938093809380937093709370937093609360936073407340733,0x93d093c093c093b093b093b093a093a093a0939093907370736073607360736,0x940093f07940793093e093e086d086d086d073c073b073b073a07390739093d,0x943075009420747074607460745074407430742074107410740074009410941,0x1860186074b074b074a074a0749094809480947074c09460946094509440944,0x94e094e094d094c094c094b094a094909490630074a074a074b074b01860186,0x75907590758075807570757075607560755075507540754075309510950094f,0x763076207620762076107610760075f075e075e01720172075d075c075b075a,0x63e063e07680768076807680768095409540954095309530952095209520763,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x140013f013e013d013c013b076902cf02ce02cd02cc02cb02ca02c902c802c7,0x76e0864095d095c095c095b095b095a09590958095709560955014201410140,0x7770777077607760775077507740774077307730772077107700770076f076f,0x95f095e095e077d077c077c077c077b077b077a077907790779077807780777,0x78707860786078507850785078407840784096309620961096109610960095f,0x967096609660965096509650964096409640789078907890788078807880787,0x968061e061e079307930793079207920792079107910790078f078f078f078f,0x96b079c079b079b079a079a07990799096a096a010201020969096909680968,0xf107a407a307a207a10972097109700970096f096f096e096e096d096c096c,0x7af07af07ae097e097d097c097b097a097909780977097609750974097300f1,0x98507b707b607b60984098409830983098209820981098109800980097f097f,0x98d098c098c098c098b07bf07bf098a098a098a098909880988098709860985,0x990098f098f098f098f098f07c507c407c407c4098e098e098e098e098e098d,0x99509940994099309930993099209920992099107c807c80990099009900990,0x99d099c090109000900099b099a099909990998099809980997099709960996,0x9a709a709a609a609a509a509a409a309a209a209a109a109a0099f099e099e,0x89e009b09ae09ae09ad09ad09ac09ab09ab0698069809aa09aa09a909a809a8]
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

def localPhase8 : Phase := ⟨32,32,672,12⟩
def refs8 : Array ℕ := #[0x9b308a809b209b108a509b009b009af08a308a208a108a108a008a0089f089e,0x7f607f609bb09bb0085008509ba09ba09b909b809b709b609b509b509b409b4,0x9c409c408bd08bd09c309c309c209c109c109c009bf09be09be09bd09bd09bc,0x8c308c306b706b706b606b606b606b608c108c1059d047109c509c509c509c4,0x9c808c508c508c508c508c509c709c609c609c609c609c609c608c308c308c3,0x6c206c106c006bf06bf06be06bd06bc06bc06bb06bb08c708c608c608c609c8,0x35008ca048408c9048306c805b006c705ae06c605ac06c505aa05aa06c306c3,0x8d0004f004e08cf08ce08cd021602140214021203550353035308cc035108cb,0x9cb09cb09ca08db09c908d908d908d708d708d608d408d408d208d208d008d0,0x80f080f09d309d309d209d209d109d109d009cf09ce09ce09cd09cd09cc09cc,0x9db09db09db09da09d909d909d809d709d709d709d609d609d609d509d509d4,0x8f806f106f006f006f006ef06ef08f408f408f409de081a081a09dd09dd09dc,0x9e409e309e309e309e209e209e109e009e009e009df09df09df08f908f908f8,0x9e909e809e800180018001809990999099909e7082509e609e509e509e509e5,0x90909f109f009f009ef09ef09ee09ee09ed09ec09eb09eb09ea09ea09e909e9,0x109130913091209110910090f090f090d090d09f309f3090b09f209f2,0x920091f091e091d091c091b091a071607150714091909180917091609150000,0x930092f092e092d092c092b092a092909280927092609250924092309220921,0x83308330833083309350935093409330933093209310931072d072c072b0930,0x73807370737073707360736073607360736073609f409f409f4083408340833,0x73a09fa09f909f909f809f809f709f609f609f509f508350835073807380738,0x9ff09fe09fe09fd09fd09fc09fb0792079208400840083f083e083d083d083d,0xa020a020a01084f084e084e084d084d084c084b084a084a084908490a000a00,0x18601870188018808560856085509480948094709470a050a050a040a030a03,0xa090a090a080a070a07094b094b0a0609490630062f062f074b074b01860186,0x174075a086208610860085f085e085d085c085b085a0859085807530a0a0a0a,0x51a0519051907630518063d063d063b063b063b063a06390639017301730174,0x63e063e063e063e063e063e063e063e07680768064006400a0b0a0b0953051a,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0x2c602c502c404020401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x1400140013e013d013c013b076902cf02cf02cd02cd02cb02ca086302c802c8,0x86408640a0e0a0d0a0d095b0a0c095909590958095609560955014201410140,0x645064506440644064306430869086908680868086708670866086608650865,0xa100a0f0a0f0527052605260526052505250525064806480648064706470645,0x78a0789078907890788078807880787078707860a130a120a120a120a110a10,0xa170a160a160a150a150a150a140a140a14064a064a064a086a086a086a078a,0x1040a180a18086e086e086e086d086d086d086c086c086c086b086b0a170a17,0x96b0874087308730872087208710a1d0a1c0a1c0a1b0a1a0a190a1901040104,0xf107a407a307a207a109720a2309700a22096f0a21096e0a200a1f096c0a1e,0x7af07af07ae097e097d097c097b097a097909780977097709750975097300f1,0xa2407b707b608780984098409830983098209820981098109800980097f097f,0xa270a270a270a270a26087a087a098a098a0a25098809880988098609860985,0x7c807c807c807c80990099007c607c607c607c60a280a280a280a280a28098c,0xa2e0a2d0a2d0a2d0a2c0a2c0a2b0a2a0a2a0a29087f087f07c907c907c907c9,0xa370a360a350a340a340a330a320a3208ff0a310a300a300a2f0a2f08850a2e,0xa420a410a400a400a3f0a3f0a3e0a3e0a3d0a3c0a3b0a3b0a3a0a390a380a38,0x89e009b09ae09ae09ad09ad09ac09ab09ab0a460a460a450a450a440a430a43]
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

def localPhase9 : Phase := ⟨64,32,600,12⟩
def refs9 : Array ℕ := #[0xa4e0a4d0a4c0a4b0a4a0a490a490a480a480a47000300030002000200010000,0xa560a550a540829082a0a5309ed090509060a520a510a510a500a500a4f0a4f,0xa600a600a600a5f0a5e0a5d0a5d0a5c0a5b0a5b0a5a0a5a0a590a580a570a56,0xa680a680a680a670a660a660a660a660a660a650a640a640a640a630a620a61,0xa6c0a6b0a6b0a6b0a6a0a6a0a690a690a690a680a680a680a680a680a680a68,0x350033003301fe00300030002e002e002e0a6f0a6f0a6f0a6e0a6d0a6d0a6c,0xa7300400a72003f0a71003e0a70003d003c003b003a00390038003700360035,0x50004f004e004d004c004c004a004900480047004600450044004300420041,0xa7a0a7a0a790a780a780a770a7700570a760a7500540a740052005200500050,0xa830a830a820a820a810a810a800a800a7f0a7f0a7e0a7e0a7d0a7d0a7c0a7b,0xa8c0a8c0a8b0a8b0a8a0a890a890a880a880a870a860a860a850a840a840a83,0xa920a920a910a910a910a900a900a8f0a8f0a8f0a8e0a8e0a8e0a8d0a8d0a8c,0xa990a980a970a970a970a970a960a960a960a950a940a940a940a930a930a93,0xa9d0a9c0a9c07f809be09be08b908b908b90a9b0a9b0a9b0a9a0a990a990a99,0xaa50aa50aa40aa40aa30aa20aa10aa10aa0003c0a9f0a9f0a9e0a9e0a9d0a9d,0x9b009a0aad0098009600960aac00930aab00910aaa0aa90aa90aa80aa70aa6,0xaa00a900a800a700a600a500a400a300a200a100a0009f009e009d009c009b,0xba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab,0xaaf0aaf0aaf0aaf028302830aae00bf00bf00bf00be00bd00bd00bc00bb00ba,0xab30ab20ab20ab20ab20ab10ab10ab10ab10ab10ab00ab00ab00ab00ab00aaf,0xab90ab80ab80ab70ab70ab70ab60ab60ab50ab50ab50ab40ab40ab40ab30ab3,0xac20ac10ac10ac00ac00ac00abf0abf0abe0abd0abc0abc0abb0abb0aba0ab9,0xaca0aca0ac90ac90ac80ac70ac60ac60ac50ac50ac40ac40ac30ac30ac20ac2,0xf107a507a607a60ad30ad20ad10ad00ad00acf0acf0ace0ace0acd0acc0acb,0xad80ad80ad70ad600f70ad50ad500f500f50ad400f200f207a300f000f100f1,0x1060adc0a190a190a1b0a1b096a096a079907990adb0adb0ada0ada0ad90ad9,0x1110111011001100ae20ae20ae20ae10ae1010c0ae00adf0adf0ade0ade0add,0x11501150115011501150115011501150115011501140ae40ae4011301130ae3,0x117011601160114011401140115011501150115011501150115011501150115,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0xae50130012e012e012c012c012a012a01280127012601250124012301220121,0x1400140013e013e013c013c07690ae801390ae7013701350135017b0ae60132,0x14b014b014a0aeb0aeb0147014701460aea0ae9014401440142014201410140,0xaf30af30af20af20af10af10af00af00aef0aef0aee0aee0aed0aed0aec0aec,0xafd0afd0afd0afc0afb0afb0afa0af90af90af80af70af70af60af50af50af4,0x1680167016701670166016601660165016501640b010b010b000b000aff0afe,0xb060b050b050b050b050b040b030b030b030b020b020b020169016901690168,0xb0806380638063906390639075e075e075e0b070b070b070b060b060b060b06,0x1300130012e012e012c012c0178012a0b0b0b0b0b0a0b0a0b090b090b080b08,0x186018501840183018201810180017f017e017d017c01350134013301320132,0x1920b1001900b0f018f0b0e018e0b0d018d0b0c018b018b0189018901870186,0x19e019e019c019c0b13019b0b120b120b110b11019801980196019601940194,0x1a501a501a501a501a401a401a401a301a301a201a101a001a00b14019f019e,0x1ab01ab01ab01ab01ab01aa01aa01aa01aa0b160b150b150b150b150b1501a5,0x1b30b1b0b1b0b1a0b1a01b00b190b180b180b180b170b170b1701ac01ac01ac,0xb240b230b230b220b220b220b210b210b200b1f0b1f0b1e0b1d0b1c0b1c0b1c,0xb2f0b2f0b2e0b2d0b2c0b2c0b2b0b2b0b2a0b290b280b280b270b260b250b25,0x1ce01ce01cd0b360b350b340b340b330b330b320b320b310b300b30]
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

def localPhase10 : Phase := ⟨96,32,600,12⟩
def refs10 : Array ℕ := #[0xa4e0a4e0b380a4b0a4b0a490a490b370a480a47070d070d0002000200010000,0xb3c0a560b3b0a540b3a082a09ec09ec09ee09ee09070907090809080b390b39,0xa610a610a610a600b410b410a5e0b400a5c0a5c0b3f0b3e0b3e0b3d0b3d0b3c,0xa680a680a680a670a670a670a670a670a660a660b440b440b440a640b430b42,0xa6d0a6b0a6b0a6b0a6b0a6a0a690a690a690a680a680a680a680a680a680a68,0x3600340034003200310030002f002f002e002d0a6f0a6f002c0a6d0a6d0a6d,0xa730a730a720a720a710a710a700a70003c003c003a003a003800380b450036,0x50004f004e0b4a004c004c0b490049004900470047004500450b480b470b46,0xb4e0b4e0b4d0b4c0b4c0a770b4b0a760a760a750a740a740052005200500050,0xb580b580b570b560b550b550b540b540b530b530b520b520b510b510b500b4f,0xb610b610b600b600b5f0b5e0b5e0b5d0b5d0b5d0b5c0b5b0b5b0b5a0b590b58,0xa950a950b670b670b670b660b660b650b650b650b640b640b630b620b620b61,0xb6d0b6c0b6c0b6c0b6b0b6b0b6a0b6a0b6a0b690b690b690b680b680b680a95,0xb450b710b710b700b6f0b6f09c109c109c10b6e0b6e0b6e06af08bb0b6d0b6d,0xaa50b750aa40b740aa20aa20b730b73003c003b003a003a0b7200380b450b45,0x9b009a0aad0098009600960aac00930aab00910aaa0aa90b770aa80b760aa6,0xaa00a900a800a700a600a500a400a300a200a100a0009f009e009d009c009b,0xb900b900b700b700b600b500b400b300b200b100b000af00ae00ad00ac00ab,0xb7c0b7c0b7c0b7c0b7b0b7b0b7a0b790b790b7900bd0b780b7800bb00bb00b9,0xb800b800b800b7f0b7f0b7f0ab30ab30ab30ab30b7e0b7d0b7d0b7d0b7d0b7c,0xb880b870b870b860b860b850b840b830b830b830b820b820ab60ab60b810b80,0xb930b920b910b900b8f0b8f0b8e0b8d0b8d0b8c0b8c0b8c0b8b0b8b0b8a0b89,0xb9e0b9d0b9c0b9c0b9b0b9b0b9a0b990b980b980b970b960b950b950b940b93,0xf107a507a607a60ad30ad20ad10ba30ba30ba20ba20ba10ba10ba00b9f0b9f,0xba80ba80ba70ba60ad60ba50ad50ba400f50ad407a100f207a300f000f100f1,0xbaf0bae0bad0bac0bab0a1a0baa0a1c08710871079a079a079b079b0ba90ba9,0xae30ae3011101110bb50bb40bb40bb30bb30ae10bb20ae00ae00bb10bb00baf,0x11501150115011501150115011501150115011501140ae40ae4011301130ae3,0x117011601160114011401140115011501150115011501150115011501150115,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0xae50ae5017a017a017901790178012a0b0b01280b0a01260bb701240bb60122,0x1400140013e013e013c013c0bba0ae80ae80ae70ae70bb90bb90bb80ae60ae6,0xbbf0bbf0bbe0aeb0bbd0bbc0bbc0aea0aea0ae901440bbb0142014201410140,0xbc90bc80bc70bc70bc60bc50bc40bc40bc30bc30bc20bc20bc10bc10bc00bc0,0xbd10bd10bd00bd00bcf0bce0bce0bcd0bcc0bcc0bcb0bcb0bcb0bca0bca0bc9,0xb030b020b020b020169016901690168016801670bd50bd40bd40bd40bd30bd2,0xbdc0bdb0bdb0bda0bda0bd90bd80bd80bd70bd70bd70bd70bd60bd60bd60b03,0xbb60bdf0bde0bdd0bdd0bdd063b063b063b0761076107610bdc0bdc0bdc0bdc,0x130012f012e012d012c012b012a012901280128012601260bb701240bb60bb6,0x186018501840183018201810180017f017e017d017c01350134013301320131,0x1920b1001900b0f018f0b0e018e0b0d018d0b0c018b018b0189018901870186,0x19d019d019c0be0019b019b019a019a0b110199019801980196019601940194,0xbe80be80be80be70be60be50be50be40be40be40be30be20be2019f0be1019d,0xb180b180b170b170b1701ac01ac01ac01ac0bea0be90be90be90be90be90be8,0xbf20bf10bf00bf00bef0bef0bee0bed0bed0bec0bec0bec0beb0beb0beb0b18,0xbfc0bfb0bfb0bfa0bf90bf90bf80bf70bf60bf50bf40bf40bf30bf30bf30bf2,0xc040c040c030c030c020c020c010c000bff0bfe0b960b960b950bfd0bfc0bfc,0x1ce09160b360b360b350b340c090c080c080c070c070c060c050c05]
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

def localPhase11 : Phase := ⟨64,64,612,12⟩
def refs11 : Array ℕ := #[0xc100c100c0f0c0e0c0e0c0d0c0c0c0b0c0b0c0a01d201d201d101d101d001cf,0xc180c180c170c170c160c16082c070007010c150c140c130c120c120c110c11,0xc220c220c220c210c200c200c1f0c1e0c1e0c1d0c1c0c1b0c1b0c1a0c1a0c19,0xc260c260c2600280028002700270027002700260c250c250c250c240c240c23,0x2c01f901f801f801f801f801f701f70c270c260c260c260c260c260c260c26,0x2030c2d02010c2c0c2b00320c2a01fd01fd0c2901fb01fb0c280c2801fa01fa,0xc390c390c380c370c360c350c340c330c3202090c310c300c2f0c2f0c2e0c2e,0x21c021b021a021a021802180c3d02150215021302130c3c02110c3b0c3a0b47,0xc420c420c410c400c400c3f0c3f022302230c3e03630220021e021e021c021c,0xa830a830a820a820a810a810a800a800a7f0a7f0a7e0a7e0a7d0a7d0a7c0a7c,0xc470c470c460c460c450c440c440c430c430a870a860a860a860a840a840a83,0xc4d0c4d0c4c0c4c0c4c0c4b0c4b0077007700770c4a0c4a0c4a0c490c480c47,0xc520c510c510c510c510c510c500c500c500c4f0c4f0c4f0c4e0c4e0c4e0c4d,0xc590c580c570c5607f807f806ad06ad06ad0c550c540c540c530c530c530c53,0xc620c620c610c600c5f0c5f0c5e0c5e0c5d0c5d0c5c0c5b0c5a0c5a0c590c59,0x25d025c025b025a02590258025702550255025302530c640c6402510c630aa7,0x26c026b026a0269026802670266026502640263026202610260025f025e025d,0x27c027b027a0279027802770276027502740273027202710270026f026e026d,0x2850c650c650c6503c103c1028302820282028102800280027f027e027d027c,0xc670c670c6700cb00cb00cb00cb00ca00ca00ca0c660c660c660c660c660c65,0xaba0c6e0c6e0c6d0c6d0c6c0c6b0c6a0c6a0c6a0c690ab40ab40c680c680c68,0xac20ac10ac10c750c750c750c740c740c730c720c710c710c700c700c6f0aba,0xc7d0aca0ac90ac90c7c0c7c0c7b0c7b0c7a0c7a0c790c780c770c770c760c76,0xf107a507a607a60ad30ad30c840c830c830c820c820c810c810c800c7f0c7e,0xba80ba80ba70c8a0c890c880c870c8602af0c85065a02ac065c02ab02aa00f1,0xbaf0baf0c900c900c8f0c8f0c8e065206530c8d05300c8c0c8b079b0ba90ba9,0xc960c9602bf02bf0c950c950c940c930c930bb30c920bb20bb20bb10bb00c91,0x115011501150115011501150115011501150115011401140114011601160c96,0x11702c302c302c202c202c202c102c102c102c102c102c102c1011501150115,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0x2c602c602c4012e012c012b012a012901280127012601250124012301220121,0x1400140013e013e013c013c07690c9802cf02cd02cd02cb02cb08630c9702c8,0xbbf0bbf0bbe0aeb0bbd0bbc0bbc0aea0aea0ae901440bbb0142014201410140,0xbc90bc80bc70bc70bc60bc50bc40bc40bc30bc30bc20bc20bc10bc10bc00bc0,0xbd10bd10bd10bd00bcf0bce0bce0bcd0bcc0bcc0bcb0bcb0bcb0bca0bca0bc9,0xc990b020b020b020169016901690168016801670bd50bd40bd40bd40bd30bd2,0xbdc0bdb0bdb0bdb0bdb0bda0c9c0c9c0c9c0c9b0c9b0c9b0c9a0c9a0c9a0c99,0x1220bde0bde0bdd0bdd0c9d063c063c063c063d063d063d0762076207620bdc,0x2d90ca202d70ca10ca00c9f0c9e01290128012701260126012401240bb60122,0x186018501840183018201810180017f017e017d017c02dd02dc0ca402da0ca3,0x19202e602e502e402e402e302e30ca602e20ca502e002e002de018901870186,0xcaa0caa0ca90ca90ca80ca802e70ca701990199019701970196019501940193,0xcae0cae0cae0cae0cad0be50be50be40be40be40cac0cac0cac0cab0cab02ea,0xcb10cb10cb10b170b170b170b1701ac01ac01ac0cb00cb00cb00caf0caf0cae,0xcb60cb50cb40cb40bef0bef0bee0cb30cb30cb30cb20cb20cb20b190b190b19,0xcbe0cbd0cbd0cbc0cbb0bf90bf80bf70bf70cba0cb90cb90cb80cb70cb70cb6,0xcc70cc70cc60cc60cc50cc50cc40cc30cc20bff0cc10cc10cc00cbf0cbe0cbe,0x1cf01cf031107100cce0cce0ccd0ccc0ccb0cca0c080c070c070cc90cc80cc8]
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

def localPhase12 : Phase := ⟨64,64,624,12⟩
def refs12 : Array ℕ := #[0xcd50cd50cd40cd30cd30cd20cd10cd00cd00ccf031503150314031403130312,0xcdd0cdd0cdc0cdc0cdb0cdb0cda05d905da0cd905dc0cd80cd70cd70cd60cd6,0xce80ce70ce70ce60ce50ce50ce40ce30ce30ce20ce10ce00ce00cdf0cdf0cde,0xc270c270c2701f701f7002800280028002801f6002a002a002a0cea0cea0ce9,0x1fa033b033a033a033a033a033903390ceb0ceb0ceb0ceb0c270c270c270c27,0x3460cf003440cef0cef03420cee033f033f0ced033d033d0cec0cec033c033c,0xcfb0cfb0cfa0cf90cf80cf70cf60cf50cf4034c0cf302070cf20cf20cf10cf1,0x35f035e035d035d035b035b0cff03580358035603560cfe03540cfd0cfc0cfc,0xc420c420c410c400c400c3f0c3f022302230c3e0363036303610361035f035f,0xd020d020d010d010d000a810a800a800a7f0a7f0a7e0a7e0a7d0a7d0a7c0a7c,0xd0b0d0a0d090d090d080d070d070d060d060d050d040d040d040d030d030d02,0xd0f0d0f0d0e0d0e0d0e007900790078007800780d0d0d0d0d0d0d0c0d0c0d0b,0xc530d130d130d130d130d130d120d120d120d110d110d110d100d100d100d0f,0xd190d180d170d160d160d160462058e058e058f0d150d150d140d140d140d14,0xd220d210d200d1f0d1e0d1e0d1d0d1d0d1c0d1c0d1b0c5c0d1a0d1a0d190d19,0x39b039a0399039803970396039503930393039103910d240d24038f0d230d23,0x3aa03a903a803a703a603a503a403a303a203a103a0039f039e039d039c039b,0x3ba03b903b803b703b603b503b403b303b203b103b003af03ae03ad03ac03ab,0x3c30d250d250d2504ec04ec03c103c003c003bf03be03be03bd03bc03bb03ba,0xd270d270d27028d028d028d028d00ca00ca00ca0d260d260d260d260d260d25,0xc6f0d2e0d2e0d2d0d2d0d2c0d2b0d2a0d2a0d2a0d290c690c690d280d280d28,0xc760d340d340d330d330d330d320d320d310d300d2f0d2f0c700c700c6f0c6f,0xc7d0c7d0d3b0d3b0d3a0d3a0d390d390d380d380d370d360d350c770c760c76,0x2aa053a053b053b0d3f0d3f0d3e0d3d0d3d0d3c0d3c0c810c810c800c7f0c7e,0xd460d460d450d440d430d420d410d4003e80c85065a02ac065c02ab02aa02aa,0xd490d490d480c900c8f0c8f0c8e065206530c8d05300c8c0c8b0c8b0d470d47,0xc960c9602bf02bf0c950c950c940d500d500d4f0d4e0d4d0d4d0d4c0d4b0d4a,0x2c102c102c102c102c102c102c102c102c10115011401140114011601160c96,0x11702c302c302c202c202c202c102c102c102c102c102c102c102c102c102c1,0x1210120011f011e011d011d011c011b011b011a011901190118011801170117,0x2c602c602c402c40401040003ff03fe03fd03fc03fb03fa03f903f803f70121,0x1400140013e013e013c013c07690c9802cf02cd02cd02cb02cb08630c9702c8,0xbbf0bbf0bbe0aeb0bbd0bbc0bbc0aea0aea0ae901440bbb0142014201410140,0xbc90bc80bc70bc70bc60bc50bc40bc40bc30bc30bc20bc20bc10bc10bc00bc0,0xbd10bd10bd10bd00bcf0bce0bce0bcd0bcc0bcc0bcb0bcb0bcb0bca0bca0bc9,0xc990d530d530d5302d402d402d402d302d302d20d520d510d510bd40bd30bd2,0xbdc0bdb0bdb0bdb0bdb0bda0c9c0c9c0c9c0c9b0c9b0c9b0c9a0c9a0c9a0c99,0xd4a0d4b0d4b0bdd0bdd0c9d063c063c063c063d063d063d0762076207620bdc,0x2d90ca202d70ca10ca00c9f0c9e0d580d570d560d550d550d540d540d490d4a,0x4140413041204110410040f040e040d040c017d017c02dd02dc0ca402da0ca3,0x4190418041702e402e402e302e30ca602e20ca502e002e002de02de04150414,0xd5a0caa0ca90ca90ca80ca802e70d5904200420041e041e041d041c041b041a,0xcae0cae0cae0cae0cad0cad0cad0d5d0d5d0d5d0d5c0d5c0d5c0d5b0d5b054a,0xcb10cb10cb101ad01ad01ad01ad02f502f502f50d5f0d5f0d5f0d5e0d5e0cae,0xd650cb50cb40cb40d640d640d630d620d620d620d610d610d610d600d600d60,0xd6f0d6e0d6e0d6d0d6c0cbb0d6b0d6a0d6a0d690d680d680d670d660d660d65,0xd750d750d740d740d730d730cc40cc30cc20cc20d720d720d710d700d6f0d6f,0x3120312044705ec0d7d0d7d0d7c0d7b0d7a0d790cca0d780d780d770d760d76]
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

def localPhase13 : Phase := ⟨64,64,636,12⟩
def refs13 : Array ℕ := #[0xd840d840d830d820d820d810d800d7f0d7f0d7e044a044a0399039904490448,0xd8c0d8c0d8b0d8b0d8a0d8a0d8904b504b60d8804b80d870d860d860d850d85,0xd960ce80ce80d950d940d940d930d920d920d910d900d8f0d8f0d8e0d8e0d8d,0xceb0ceb0ceb0339033903390339033901f7033801f901f901f90d980d980d97,0x4720471059c046f046f046f046e046e0d990d990d990d990ceb0ceb0ceb0ceb,0x47b0d9e04790d9d0d9d04770d9c034003400d9b047304730d9a0d9a04720472,0xda90da90da80da70da60da50da40da30da204810da1047f0da00da00d9f0d9f,0x35f035e035d035d035b035b0cff048e048e048c048c0dac048a0dab0daa0daa,0xa7a0c420c410c400c400c3f0c3f022302230c3e0363036303610361035f035f,0xdb40db40db30db30db20db20db10db10db00db00daf0daf0dae0dae0dad0dad,0xdbc0d0b0dbb0dbb0dba0db90db90db80db80db70db60db60db60db50db50db4,0xdc00dc00dbf0dbf0dbf037a037a0379023a023a0dbe0dbe0dbe0dbd0dbd0dbc,0xdc60dc50dc50dc40dc40dc40dc30dc30dc30dc20dc20dc20dc10dc10dc10dc0,0xd8c0dc90d8e0dc80dc80dc8032d0462046204630dc70dc70dc60dc60dc60dc6,0xdd20dd20dd10dd00dcf0dcf0dce0dce0dcd0dcd0dcc0dcc0dcb0dca0d8c0d8c,0x4480449031404c604c504c404c304c104c104bf04bf0dd40dd404bd0dd30dd3,0x4d504d404d304d204d104d004cf04ce04cd04cc04cb04ca04c904c804c70448,0x4e504e404e304e204e104e004df04de04dd04dc04db04da04d904d804d704d6,0x4ed0dd50dd50d2504ec04ec04ec04eb04eb04ea04e904e904e804e704e604e5,0xdd70dd70dd703cb03cb03cb03cb028c028c028c0dd60dd60dd60dd60dd60dd5,0xdde0ddd0ddd0ddc0ddc0ddb0dda0dd90d2a0d2a0d290d290d290dd80dd80dd8,0xde40de30de30de20de20de20de10de10de00d300d2f0d2f0ddf0ddf0dde0dde,0xde80de80de70de70de60de60de50d390d380d380d370d360d350d350de40de4,0x4140415041604160ded0d3f0d3e0d3d0d3d0d3c0d3c0dec0dec0deb0dea0de9,0xd460d460d450d440d430d420d410d4003e80dee0410050d0412050c04140414,0xd490d490d480d480df40df40df3040b02d50df202d60df10df00df00def0d47,0x11701170118011801190c950c940d500d500d4f0d4e0d4d0d4d0d4c0d4b0d4a,0x2c102c102c102c102c102c102c102c102c102c102c202c202c202c302c30117,0x11702c302c302c202c202c202c102c102c102c102c102c102c102c102c102c1,0x52405230522052105200520051f051e051e051d051c01190118011801170117,0x2c602c602c402c40401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x1400140013e013e013c013c07690c9802cf02cd02cd02cb02cb08630c9702c8,0xbbf0bbf0bbe0aeb0bbd0bbc0bbc0aea0aea0ae901440bbb0142014201410140,0xbc90bc80bc70bc70bc60bc50bc40bc40bc30bc30bc20bc20bc10bc10bc00bc0,0xdfa0dfa0dfa0df90df80df70df70df60df50bcc0bcb0bcb0bcb0bca0bca0bc9,0xc990d530d530d5302d402d402d402d302d302d20d520d510d510d510dfc0dfb,0xbdc0bdb0bdb0bdb0bdb0bda0c9c0c9c0c9c0c9b0c9b0c9b0c9a0c9a0c9a0c99,0xd4a0d4b0d4b0dff0dff0dfe03f603f603f602bb02bb02bb0dfd0dfd0dfd0bdc,0x5330e0205310e010e000c9f0c9e0d580d570d560d550d550d540d540d490d4a,0x4140413041204110410040f040e040d040c05390538053705360e0405340e03,0x4190418041705420542054105410e0605400e05053e053e053c053c053a0414,0xd5a0d5a0e090e090e080e0805470e0705460546054405440543041c041b041a,0xe0d0e0d0e0d0e0d0e0c0e0c0e0c0e0b0e0b0e0b0e0a0d5c0d5c0d5b0d5b054a,0xe0f0e0f0e0f042b042b042b042b042a042a042a0e0e0e0e0d5f0d5e0d5e0e0d,0xe160e150e140e140e130e130e120e110e110e110e100e100e100d600d600d60,0xe1e0e1d0d6e0d6d0d6c0d6c0e1c0e1b0e1b0e1a0e190e190e180e170e170e16,0xe270e270e260e260e250e250e240e230e220e220e210e210e200e1f0e1e0e1e,0x4480448057504c80e2f0e2f0e2e0e2d0e2c0e2b0d790e2a0e2a0e290e280e28]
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

def localPhase14 : Phase := ⟨64,64,648,12⟩
def refs14 : Array ℕ := #[0xe360e360e350e340e340e330e320e310e310e3005760576025b025b039a039b,0xd190d190e3d0e3d0e3c0e3c0e3b0249024a0e3a038a0e390e380e380e370e37,0xe460e460e460e450e440e440e430e420e420e410e400e3f0e3f0d170d170e3e,0xd990d990d99046e046e046e046e046e0339046d033b033b033b0e470e470c28,0x59e059d0e48059c059c059c059b059b08000800080008000800080008000d99,0x5a80e4d05a60e4c0e4c05a40e4b05a205a20e4a059f059f0e490e49059e059e,0xda90da90da80e570e560e550e540e530e5205af0e5105ad0e500e500e4f0e4e,0x35f035e035d035d035b035b0cff048e048e048c048c0dac048a0dab0daa0daa,0xe580e580a790a780a780a770a77005700570a7502200220021e0361035f035f,0xe610e610e600e600e5f0e5f0e5e0e5e0e5d0e5c0e5b0e5b0e5a0e5a0e590e59,0xe690e690e680e680e670e660e660e650e650e640e630e630e630e620e620e61,0xe6d0e6d0e6c0e6c0e6c04a804a804a7037903790e6b0e6b0e6b0e6a0e6a0e69,0xe720e710e710dc50dc50dc50e700e700e700e6f0e6f0e6f0e6e0e6e0e6e0e6d,0xcdd0e750cdf0e740e740e7401ea01ea01ea032e0e730e730e720e720e720e72,0xe7d0e7d0e7c0e7b0e7a0e7a0e790e790e780e780e770e770e760e760cdd0cdd,0x312031301d105ea05e905e805e705e505e505e305e30e7f0e7f05e10e7e0e7e,0x5f905f805f705f605f505f405f305f205f105f005ef05ee05ed05ec05eb0312,0x4e504e40607060606050604060306020601060005ff05fe05fd05fc05fb05fa,0x6100e800e800dd5060e060e060e060d060d060c060b060b060a0609060804e5,0xe820e820e8204f403cb03cb03cb03ca03ca03ca0e810e810e810e810e810e80,0xe870e860e860e850e850ddb0dda0dd90dd90dd90e840e840e840e830e830e83,0xe8c0e8b0e8b0de20de20de20de10de10de00e8a0e890e890e880e880e870e87,0xe910de80de70de70de60de60de50de50e900e900e8f0e8e0e8d0e8d0e8c0e8c,0x4140415041604160ded0ded0e980e970e970e960e960e950e950e940e930e92,0xea00ea00e9f0e9e0e9d0e9c0e9b0e9a06320e990182050d0412050c04140414,0xbb60d490d480d480df40df40df3040b02d50df202d60df10df00df00def0def,0x11701170118011801190119011a011b011b011c011d011e011e01200bde0122,0x2c102c102c102c102c102c102c102c102c102c102c202c202c202c302c30117,0x64106400640063f063f063f063e02c102c102c102c102c102c102c102c102c1,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0x2c602c602c402c40401040003ff03fe03fd03fc03fb03fa03f903f803f70524,0x1400140013e013e013c013c07690c9802cf02cd02cd02cb02cb08630c9702c8,0xbbf0bbf0bbe0aeb0bbd0bbc0bbc0aea0aea0ae901440bbb0142014201410140,0xea40ea30ea20ea20ea10bc50bc40bc40bc30bc30bc20bc20bc10bc10bc00bc0,0xdfa0dfa0dfa0df90df80df70df70df60df50df50ea60ea60ea60ea50ea50ea4,0xc990d530d530d5302d402d402d402d302d302d20d520d510d510d510dfc0dfb,0xeab0eaa0eaa0eaa0eaa0ea90ea80ea80ea80ea70ea70c9b0c9a0c9a0c9a0c99,0xc910d4b0d4b0dff0dff0dfe03f603f603f602bb02bb02bb0dfd0dfd0dfd0eab,0x5330e0205310e010e000eb20eb10eb00eaf0eae0ead0ead0eac0eac0baf0c91,0x2aa065d065c065b065a065906580657065606550654053705360e0405340e03,0x6630662066106600660065f065f07ab065e0e05053e053e053c053c053a02aa,0xeb50eb50eb40eb40eb30eb306670e0705460546054405440543066606650664,0xeb90eb90eb90eb90eb80eb80eb80eb70e0b0e0b0e0a0e0a0e0a0eb60eb6066a,0xebb0ebb0ebb055605560556055605550555042a0e0e0e0e0e0e0eba0eba0eb9,0xe160ec20ec10ec10ec00ec00ebf0ebe0ebe0ebe0ebd0ebd0ebd0ebc0ebc0ebc,0xecc0ecb0e1d0eca0ec90ec90ec80ec70ec70ec60ec50ec50ec40ec30e170e16,0xed50ed50ed40ed40ed30ed30ed20ed10ed00ed00ecf0ecf0ece0ecd0ecc0ecc,0x39b039b0694039d0edd0edd0edc0edb0eda0ed90e2b0ed80ed80ed70ed60ed6]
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

def localPhase15 : Phase := ⟨64,32,660,12⟩
def refs15 : Array ℕ := #[0xee207ec0ee10ee007ea0edf0edf07e807e80ede0695069500990099009a025d,0xeeb0c590c5a0eea0ee90ee80ee70ee600870ee5024c024c0ee40ee40ee30ee3,0xcec0cec0cec07fe0c290eed0eed0c2a0eec0eec0b700b7007f90b710a9c0a9d,0xeee0eee0eee0eee08000800080008000800059b059c046f046f04700470033c,0x80206b806b806b80eef0eef0801080108010801080108010801080108010eee,0x6c306c106c106bf06bf06bf06bd06bd06bd06bb06bb0ef006b906b906b90802,0xda904860e5704850e5505b10e5305b005af05ae05ad05ac05ab05aa05a906c3,0x21c021b021a02190218021806cd03580357048c048b048a0489048804870487,0xef50ef50ef4080308030ef30ef306cf0ef20ef100540a7400520052021c021c,0xefe0efe0efd0efd0efc0efc0efb0efb0efa0e5d0ef90ef90ef80ef80ef70ef6,0xf080f080f070f070f060f050f050f040f040f030f020f020f010f000f000eff,0xf0d0f0d0f0c0f0c0f0c05ce05ce05cd05cd05cd0f0b0f0a0f0a0f090f090f08,0xf120f110f100f100f100e710f0f0f0f0f0f0f0f0f0e0f0e0f0e081d081d0e6e,0xc190c1a0c1a0f140f140f14001b001b001b001c01eb01eb0f130f120f120f12,0x83008300f180f18082e0f170f160f16082b0f150b3a0b3a0a540a540c190c19,0x1cf01d0070e070e070c070c0f1d070a0f1c07080f1b083208320f1a08310f19,0x71d071c071b071a0719071807170716071507140713071207110710070f01cf,0x72a072907280727072607250724072307220721072005fe05fd05fc071f071e,0xe800e800e800e80073107310f1e072f072f072f072e072d072d072c072b072a,0x8360e820e820e820e8204f404f404f404f404f40f200f200f200f200f200f1f,0xe870e860e860e850e850e850f220f220f210f210f2108370837083708360836,0xe8c0e8b0e8b0f290f290f290f280f280f270f260f250f250f240f240f230e87,0xe910e910f300f300f2f0f2e0f2d0f2d0f2c0f2c0f2b0f2b0f2a0e8d0e8c0e8c,0x1860187018801880856085608550e970e970e960e960e950e950e940e930e92,0xf320f320f310e9d06340e9b0e9b063206320e99062f062f0184074b01860186,0x6370637017501750f390f390f380f380f370f370f360f360f350f340f330f33,0x1180118051a051a0f3b0f3b0f3b0f3a0f3a063c0c9d0bdd0bdd0bdf0bdf0b08,0x63e063e063e02c102c102c102c102c102c102c102c202c202c202c302c30117,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0xf3c02c602c402c40401040103ff03ff03fd03fc03fb03fa03f903f803f70524,0x1400140013e013e013c013c07690c9802cf0f3d02cd02cb02cb08630c9702c8,0xf3e014b014a0aeb0aeb0147014701460aea0ae9014401440142014201410140,0xf460f460f450f450f440f440f430f430f420f420f410f410f400f400f3f0f3f,0xf500f500f500f4f0f4e0f4e0f4d0f4c0f4c0f4b0f4a0f4a0f490f480f480f47,0x64b064a064a064a086a086a086a02d002d004080f540f540f530f530f520f51,0xf590f580f580f580f580f570f560f560f560f550f550f55064c064c064c064b,0xadd010801080109010901090f5c0f5c0f5c0f5b0f5b0f5b0f5a0f590f590f59,0x87408740f5f0f5f0f5e0f5e0a1d0eb10c8e0c8e0c8f0c8f0f5d0f5d0add0add,0xf107a407a307a207a1065906580657065606550654079f08770f6008750875,0x7af07af07ae07ad066007ac065f07ab065e07aa07a907a907a707a707a500f1,0x7b707b70878087807b5066807b407b407b307b307b207b207b107b107b007b0,0xf650f650f650f650f64066e066e066d066d0f630f620f620f6207b90f6107b7,0x6730673067306730673087e087e087e087e06720f660f660f660f660f660f65,0x67a0f6b0f6b0f6a0f6a0f690f680f670f670f67067506750675067406740674,0xf760f750f740f730f730f730f720f720f710f700f700f6f0f6e0f6d0f6c0f6c,0xf810f810f800f7f0f7e0f7e0f7d0f7d0f7c0f7b0f7a0f7a0f790f780f770f77,0x25d025d07e707e707e60f890f880f870f870f860f850f840f840f830f820f82]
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

def localPhase16 : Phase := ⟨96,32,660,12⟩
def refs16 : Array ℕ := #[0xee20ee20f8b0ee00ee00edf0edf025607e80ede0f8a0f8a00990099009a025d,0xf900eeb0f8f0c5a0c5b0ee90f8e0f8e0f8d0f8c024b024b024d024d024f024f,0x33c033c033c0cec01fb01fb0c2901fd0c2a0c2a00320c2b0c2b0f910f910b45,0xeee0eee0eee0eee0eee0eee0eee0eee080008000f940f930f93046f046f0f92,0x6b906b806b806b806b80eef0801080108010801080108010801080108010eee,0x5a90f990f990f980f9806bf0f970f9706bd0f9606bb0ef00f9506b906b906b9,0xda90da90e570e570e550e550e530e5305af05af05ad05ad05ab05ab0e4f05a9,0x21c021b021a021a021802180f9a03580358048c048c048a048a0dab0daa0daa,0xf9e0f9e0f9d0f9c0f9c0ef30f9b0ef20ef20ef10a740a7400520052021c021c,0xfa80fa80fa70fa60fa50fa50fa40fa40fa30fa20fa10fa10fa00fa00f9f0f9f,0xfb20fb20fb10fb10fb00faf0faf0fae0fae0fae0fad0fac0fac0fab0faa0fa9,0xe700e700e6f0e6f0e6f0e6e0e6e0f0d0f0d0f0d04ab04aa04a904a904a90fb2,0x1ed0fb80fb80fb80fb70fb60fb50fb50fb50fb40fb40fb40fb30fb30fb30e70,0xfbd0fbc0fbc0c1c0c1c0c1c0fbb0fbb0fbb0fba0fb90fb901ee01ee01ed01ed,0x8300fc30f180fc20f170f170fc10fc10f150fc00fbf0fbf0b3b0fbe0fbd0fbd,0x1cf01d0070e070e070c070c0f1d070a0f1c07080f1b08320fc40f1a0f190f19,0x71d071c071b071a0719071807170716071507140713071207110710070f01cf,0x729072907270727072607250724072307220721072005fe05fd05fc071f071e,0xfc80fc80fc80fc80fc70fc70fc70fc60fc60fc6072d0fc50fc5072b072b0729,0xf210dd90dd90e840e840e840e830e830e830e8304f704f604f604f604f60fc9,0xfd00fcf0fcf0fce0fce0fcd0fcc0fcb0fcb0fcb0fca0fca0f220f220f220f21,0xfdb0fda0fd90fd80fd70fd70fd60fd50fd50fd40fd40fd40fd30fd30fd20fd1,0xfe70fe60fe50fe50fe40fe40fe30fe20fe10fe10fe00fdf0fde0fdd0fdc0fdb,0x1860187018801880856085608550fec0fec0feb0feb0fea0fea0fe90fe80fe8,0xea00ea00e9f0e9e0e9d0e9c0e9b0e9a06320e990182062f0184074b01860186,0xbb60b080bb70b090b0a01760b0b01770fef0fef0fee0fee0fed0df00def0def,0x1170117011801180119011a011a011c011c0f3a011e0c9d0c9d01200bde0bb6,0x63e063e063e02c102c102c102c102c102c102c102c202c202c202c302c30117,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0xf3c0f3c0ff60ff60ff50ff50ff403ff0ff303fd0ff203fb0ff103f90ff003f7,0x1400140013e013e013c013c0bba0c980c980f3d0f3d0ff80ff80ff70c970c97,0xff90bbf0bbe0aeb0bbd0bbc0bbc0aea0aea0ae901440bbb0142014201410140,0xea40ea30ea20ea20ea10fff0ffe0ffe0ffd0ffd0ffc0ffc0ffb0ffb0ffa0ffa,0xdfa0dfa0df90df90df80df70df70df60df50df50ea60ea60ea60ea50ea50ea4,0xf560f550f550f55064c064c064c02d302d302d20d520d510d510d510dfc0dfb,0xeab0eaa0eaa0ea90ea90ea90ea80ea80ea70ea70ea70ea71000100010000f56,0xbaf0ade0bb00adf0adf0adf010b010b010b10021002100210010eab0eab0eab,0x87410060f5f10050f5e100410030eb00eaf0eaf0ead0ead0c900eac0baf0baf,0xf107a407a307a207a1065906580657065606550654079f08770f6008751007,0x7af07af07ae07ad066007ac065f07ab065e07aa07a907a907a707a707a500f1,0x100a100a08781009066806680667066707b3100807b207b207b107b107b007b0,0x100f100f100f100e100d0eb80eb80eb70eb70eb7100c100c100c0f61100b100a,0x101110110675067506750674067406740674055510101010101010101010100f,0x10191018101710171016101610151014101410130ebd0ebd1012101210121011,0x102210210ecb1020101f101f101e101d101d101c101b101b101a101a0ec31019,0x102b102b102a102a102910291028102710261026102510251024102310221022,0x25d025d07e7025f0f890f890f880f871030102f0ed9102e102e102d102c102c]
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

def localPhase17 : Phase := ⟨64,32,672,12⟩
def refs17 : Array ℕ := #[0x103509b31034103309b11032103209af09af103108a108a108a008a0089f089e,0xa9d103e0a9e103d103c103b103a0086103909b9103810381037103710361036,0xd9a0d9a0d9a09c40d9b104410441043104210420b6f0b6f09bf10411040103f,0x9c609c60801080106b706b706b706b706b706b60e48059c059c047104710472,0x9c808c508c508c51045104509c709c609c609c609c609c609c609c609c609c6,0x6c306c106c106bf06bf06bf06bd06bd06bd06bb06bb06bb08c608c608c609c8,0xcfb03500da704840da505b10e5305b005af05ae05ad05ac05ab05aa05a906c3,0x8d0004f004e08cf08ce08ce0216021502140213035503540353035203510351,0x104b104b104a09c909c91049104908d71048104708d4104608d208d208d008d0,0xeff0eff10531053105210521051105110501050104f104f104e104e104d104c,0x105d105d105c105c105b105a105a105910591058105710571056105510551054,0x9e0081c081b081b081b06f206f206f106f106f1105f0f0b0f0b105e105e105d,0x106410631062106210621062106110611061106110601060106009e109e109e1,0xa560a570a571068106810681067106710671066001c001c1065106410641064,0x9f109f1106e106e09ef106d106c106c09ec106b106a106a106910690a560a56,0x109130913091109111073090f1072090d107109f309f3107009f2106f,0x920091f091e091d091c091b091a071607150714091909180917091609150000,0x930092f092e092d092c092b092a092909280927092609250924092309220921,0xf1f0f1f0f1f0f1f09340934107509320932093209311074072d072c072b0930,0x8360835083508350835073807380738073807381076107610760f200f200f1f,0xf23107a107a1079107910791078107810771077107708370837083708360836,0x107f107e107e107d107d107d107c107c107b0f260f250f250f240f240f230f23,0x1081108110800f300f2f0f2e0f2d0f2d0f2c0f2c0f2b0f2b0f2a0f2a107f107f,0x186018701880188085608560855108710871086108610851085108410831082,0x108b108b108a10890a07108810880a060a060e99062f062f0184074b01860186,0x6370637017501750f390f390f380f380f370f370f360f360f350f35108c108c,0x1180118051a051a0f3b0f3b0f3b0f3a0f3a063c0c9d0bdd0bdd0bdf0bdf0b08,0x63e063e063e063e063e063e063e063e063e063e063f063f063f064006400117,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0xf3c02c602c402c40401040103ff03ff03fd03fc03fb03fa03f903f803f70524,0x1400140013e013e013c013c07690c9802cf0f3d02cd02cb02cb08630c9702c8,0xf3e0f3e0a0e109010900a0c0a0c0959108f108e09560956108d014201410140,0xf460f460f450f450f440f440f430f430f420f420f410f410f400f400f3f0f3f,0x1091109110910f4f0f4e0f4e0f4d0f4c0f4c0f4b0f4a0f4a0f490f480f480f47,0x64b064a064a064a086a086a086a078a078a0789109510951094109410931092,0xf5a109810981098109810971096109610960f550f550f55064c064c064c064b,0xbae109910990109010901090f5c0f5c0f5c0f5b0f5b0f5b0f5a0f5a0f5a0f5a,0x109a08740f5f0f5f0f5e0f5e0a1d10030baa0baa0bab0bab0bac0bac0bae0bae,0xf107a407a307a207a109720a2309700a22096f0a21096e0a20109b0a1e0a1e,0x7af07af07ae097e097d097c097b097a097909780977097709750975097300f1,0xa2407b7087808780984109c09830983098209820981098109800980097f097f,0x10a110a110a110a110a00f640f640a250a25109f109e109e109e0986109d0a24,0x87f087f087f087f087f07c9087e087e087e087e10a210a210a210a210a210a1,0x10a810a710a710a610a610a510a410a310a310a3088108810881088008800880,0x10b010af0f7510ae10ae10ae10ad10ad10ac10ab10ab08fe10aa10a90f6d0f6d,0x10bb10bb10ba10b910b810b810b710b710b610b510b410b410b310b210b110b1,0x89e009b09ae09ae09ad10c210c110c010c010bf10bf10be10be10bd10bc10bc]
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

def localPhase18 : Phase := ⟨96,32,672,12⟩
def refs18 : Array ℕ := #[0x1035103510c31033103310321032009409af10310097009708a008a0089f089e,0xb450a9d0b720a9e0a9f103c0aa00aa010c510c510c410c4008a008a008c008c,0x472047204720d9a047304730d9b033f1043104301ff0c2c0c2c0c2d0c2d0c2e,0x9c609c608010801080108010801080106b706b710c70f940f94059c059c10c6,0x8c608c508c508c508c5104509c709c609c609c609c609c609c609c609c609c6,0x5a90f990f990f980f9806bf0f970f9706bd0f9606bb06bb10c808c608c608c6,0xcfb0cfb0da70da70da50e550e530e5305af05af05ad05ad05ab05ab0e4f05a9,0x8d0004f004e004e08ce08ce0c3d0215021502130356035403540cfd0cfc0cfc,0x10cc10cc10cb10ca10ca104910c91048104810471046104608d208d208d008d0,0xfa90fa910d410d310d210d210d110d110d010d010cf10cf10ce10ce10cd10cd,0x10de10de10dd10dd10dc10db10db10da10da10da10d910d810d810d710d610d5,0x10610f0f0f0e0f0e0f0e081d081d081c081c081c05d004ab05cf05cf05cf10de,0x1e10e310e310e310e210e210e110e110e110e010e010e010df10df10df1061,0xb3c0a580a580a5a0a5a0a5a10e510e510e510e40fba0fba001f001f001e001e,0x9f110ec106e10eb106d106d10ea10ea106b10e910e810e810e710e60b3c0b3c,0x109130913091109111073090f1072090d107109f310ed1070106f106f,0x920091f091e091d091c091b091a071607150714091909180917091609150000,0x92f092f092d092d092c092b092a092909280927092609250924092309220921,0xfc90fc90fc90fc910f010f010f010ef10ef10ef107410ee0fc5072b072b092f,0xf210f210f21083708370837083608360836083606180617061704f604f60fc9,0x10f710f610f610f510f510f410f310f210f210f210f10fca0f220f220f220f21,0x10fe10fd10fc10fb10fa10fa10f910f810f80fd40fd40fd40fd30fd30fd20fd2,0x1102110111000fe50fe40fe40fe30fe20fe10fe10fe00fdf0fde0fde10ff10fe,0x186018701880188085608560855110711071106110611051105110411031103,0x1109110911080bb910890ae710880ae80a060e990182062f0184074b01860186,0xbb60b080bb70b090b0a01760b0b01770fef0fef0fee0fee0fed0fed110a110a,0x1170117011801180119011a011a011c011c0f3a011e0c9d0c9d01200bde0bb6,0x63e063e063e063e063e063e063e063e063e063e063f063f063f064006400117,0x64106400640063f063f063f063e063e063e063e063e063e063e063e063e063e,0x52405230522052105200520051f051e051e051d051c051c0642064206410641,0xf3c0f3c0ff60ff60ff50ff50ff403ff0ff303fd0ff203fb0ff103f90ff003f7,0x1400140013e013e013c013c0bba0c980c980f3d0f3d0ff80ff80ff70c970c97,0xff90ff9110e1090110d110c110c108f108f108e0956110b108d014201410140,0xea40ea30ea20ea20ea10fff0ffe0ffe0ffd0ffd0ffc0ffc0ffb0ffb0ffa0ffa,0x11101110110f0df90df80df70df70df60df50df50ea60ea60ea60ea50ea50ea4,0xf560f550f550f55064c064c064c064b064b064a078c078b078b078b11121111,0x1001111611161115111511151114111411130ea70ea70ea71000100010000f56,0x1119111811170adf0adf0adf010b010b010b1002100210021001100110011001,0x109a10060f5f10050f5e10041003111d111c111c111b111b0bad111a11191119,0xf107a407a307a207a109720a2309700a22096f0a21096e0a20109b0a1e111e,0x7af07af07ae097e097d097c097b097a097909780977097709750975097300f1,0x1121100a08781009109c109c112011200982111f0981098109800980097f097f,0x1128112811281127112611251125112411241124112311231123109d11221121,0xf670f6708810881088108800674067406740674112911291129112911291128,0x1130112f112e112e112d112d112c112b112b112a101310130f680f680f680f67,0x11391138102111371136113611351134113411331132113211311131101a1130,0x114211421141114111401140113f113e113d113d113c113c113b113a11391139,0x89e009b09ae009d10c210c210c110c011471146114611451145114411431143]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((64:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((648:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((624:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((612:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((636:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((636:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((636:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((660:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((660:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
            91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((660:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((32:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut4⟩
            have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
              91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hL0.2⟩
            have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
              91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
            91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((648:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((612:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
            91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((624:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((636:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((636:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR0 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
              91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((636:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR0 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
              91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((660:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((660:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((660:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((96:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut4⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
              91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR0.2⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
            91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
            91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
