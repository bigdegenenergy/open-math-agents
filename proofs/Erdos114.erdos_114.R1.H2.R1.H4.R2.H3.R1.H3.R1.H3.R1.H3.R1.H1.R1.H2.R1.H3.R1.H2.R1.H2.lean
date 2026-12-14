import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
  | 0 => #[0x3f1400,0x401400,0xb000b401401,0x130013411402,0x1a001a411403,0x210020421404,0x280026431405,0x2f002c441406,0x350032441407,0x3b0037451408,0x41003c461409,0x41003d461509,0x47004247150a,0x4d004648150b,0x53004b49150c,0x59004f4a150d,0x5e00544b150e,0x6400584c150f,0x69005c4c1510,0x69005c4d1510,0x6f00604e1511,0x7500634f1512,0x750063501512,0x7a0067501513,0x7a0067511513,0x80006a511514,0x80006a521514,0x81006c521614,0x870070521615,0x870070531615,0x8d0073541616,0x8d0073551616,0x920076551617,0x920076541617,0x8d0073531616,0x870070511615,0x81006c511614,0x82006e511714,0x82006e501714,0x7d006a501713,0x7d006a4f1713,0x7700674f1712,0x7700674e1712,0x7100634d1711,0x6c005f4c1710,0x6c005f4b1710,0x66005b4b170f,0x66005b4a170f,0x6000564a170e,0x60005649170e,0x5a005249170d,0x54004d48170c,0x4f004847170b,0x49004346170a,0x43003e451709,0x3c0039441708,0x360033441707,0x30002e431706,0x290028421705,0x220021421704,0x220021411704,0x1b001b411703,0x140013411702,0xb000b401701]
  | 1 => #[0x401700,0x3f1700,0x3f1701,0x3e1701,0x3e1702,0x800073e1703,0x1600153e1704,0xd000c3d1704,0x1a00183d1705,0x2300213d1706,0x2c00293d1707,0x3300303d1708,0x3a00363d1709,0x41003c3d170a,0x4800413d170b,0x4e00473d170c,0x5000493e170c,0x56004e3e170d,0x5c00533e170e,0x6200573e170f,0x6400593f170f,0x6a005d3f1710,0x710063401711,0x770067401712,0x770067411712,0x7d006a411713,0x7b0069421613,0x81006c421614,0x81006c431614,0x870070441615,0x870070451615,0x8d0073451616,0x8d0073461616,0x8d0073471616,0x920076471617,0x920076481617,0x920076491617,0x9200764a1617,0x9200764b1617,0x9200764c1617,0x9200764d1617,0x8d00734e1616,0x8700704e1615,0x85006d4e1515,0x85006d4f1515,0x80006a4f1514,0x80006a4e1514,0x7a00674e1513,0x7500634e1512,0x6f00604d1511,0x6400584d150f,0x5e00544c150e,0x59004f4b150d,0x53004b4b150c,0x53004b4a150c,0x4d00464a150b,0x4c00454a140b,0x47004149140a,0x41003c481409,0x3b0037471408,0x350032461407,0x2f002c461406,0x2f002c451406,0x280026451405]
  | 2 => #[0x280026441405,0x210020441404,0x210020431404,0x1a001a431403,0x130013421402,0xb000b411401,0x3e1300,0x3e1301,0x3d1301,0x3d1302,0x3c1302,0x3b1303,0x3b1304,0x3a1304,0x3a1305,0x391305,0x391306,0x381306,0x371307,0x10000d371308,0x361308,0x190015361309,0x11000d351309,0x20001b35130a,0x18001334120a,0x25001f34120b,0x20001a33120b,0x2b002433120c,0x27002032120c,0x31002932120d,0x37002d31120e,0x3f003431120f,0x3c003130120f,0x440038301210,0x4c003e301211,0x49003c2f1211,0x5100412f1212,0x4f003f2f1112,0x5600442f1113,0x5d00492f1114,0x64004d2f1115,0x6a00512f1116,0x6c0053301116,0x6a0050301016,0x700053301017,0x710055311017,0x730056321017,0x750057331017,0x760058341017,0x740055340f17,0x760056350f17,0x770058360f17,0x790059370f17,0x730056370f16,0x750057380f16,0x760058390f16,0x6e0053390e15,0x7000543a0e15,0x7200553b0e15,0x6c00533b0e14,0x6e00543c0e14,0x6900513c0e13,0x6a00533d0e13,0x6700513e0e12]
  | 3 => #[0x6400503f0e11,0x62004d3f0d11,0x5d004b3f0d10,0x5f004c400d10,0x5a0049400d0f,0x550047400d0e,0x550047410d0e,0x500043410d0d,0x4b0040410d0c,0x44003b410c0b,0x3f0037420c0a,0x3a0033420c09,0x35002f420c08,0x2f002b420c07,0x2a0027420c06,0x2a0027410c06,0x240022410c05,0x230021410b05,0x1e001c410b04,0x170016410b03,0x110010410b02,0x110010400b02,0x90009400b01,0x400b00,0x3f0b00,0x3e0a01,0x3d0a02,0x3d0a03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x380908,0x370909,0xb000636090a,0x13000c35090b,0x19001034090c,0x11000933090c,0x1f001433090d,0x13000a32080d,0x20001332080e,0x1a000e31080e,0x25001731080f,0x20001230080f,0x290019300810,0x2500162f0810,0x2000122e0810,0x2a00192e0811,0x2600152d0811,0x2900162d0712,0x2500132c0712,0x2e00192c0713,0x2a00162b0713,0x32001b2b0714,0x2f00192a0714,0x37001d2a0715,0x34001b290715,0x2d0015290615,0x350019290616,0x310017280616,0x39001b280617,0x300014280517,0x26000c280417,0x1c0008280416]
  | 4 => #[0xe0001290316,0x290315,0x2a0315,0x2a0314,0x2b0314,0x2c0313,0x2d0213,0x2d0212,0x2e0212,0x2e0211,0x2f0211,0x300210,0x310210,0x31010f,0x32010f,0x32010e,0x33010e,0x33010d,0x34010d,0x35010c,0x36010b,0x37010a,0x37000a,0x380009,0x390008,0x3a0007,0x3a0006,0x3b0006,0x3b0005,0x3c0005,0x3c0004,0x3d0004,0x3d0003,0x3d0002,0x3e0002,0x3e0001,0x3f0001,0x3f0000,0x400000,0x400001,0x400002,0x400003,0x410004,0x410005,0x410006,0x410007,0x410008,0x1f0009410108,0x210009410109,0x210009400109,0x24000940010a,0x26000940010b,0x29000940010c,0x2500093f010c,0x2800093f010d,0x3400123f020e,0x3100123e020e,0x3400123e020f,0x3700123e0210,0x3400123d0210,0x3700123d0211,0x3400113c0211,0x40001a3c0312,0x3d00193b0312]
  | 5 => #[0x41001a3b0313,0x3f00193a0313,0x400019390314,0x410018380315,0x3f0018370315,0x47001f370415,0x44001e360415,0x48001f360416,0x46001e350416,0x44001d340416,0x48001e340417,0x46001d330417,0x4d0024330517,0x4b0023320517,0x490022310517,0x470021300517,0x4400202f0517,0x4b00262f0617,0x4800252e0617,0x4300222e0616,0x4000212d0616,0x4600272d0716,0x4000242d0715,0x3900202d0714,0x32001c2d0713,0x3700212d0813,0x2f001c2d0812,0x32001f2e0812,0x24001730090f,0x19000e30090e,0x1f001331090e,0x10000831090d,0x19000f32090d,0x32090c,0x33090b,0x5000134090b,0x34090a,0x35090a,0x350a09,0x360a09,0x360a08,0x370a08,0x370a07,0x380a06,0x390a06,0x390a05,0x3a0a05,0x3a0a04,0x3b0a04,0x3b0a03,0x3c0b02,0x3d0b02,0x3d0b01,0x3e0b01,0x3e0b00,0x90009410b01,0x110010420b02,0x180017430c03,0x1e001c430c04,0x1e001c440c04,0x240022440c05,0x240022450c05,0x2a0027450c06,0x2a0027460c06]
  | 6 => #[0x2f002b460c07,0x35002f470c08,0x3a0033470c09,0x3a0033480c09,0x400039480d0a,0x400039490d0a,0x46003d490d0b,0x4b00404a0d0c,0x5000434a0d0d,0x5000434b0d0d,0x5500474b0d0e,0x5a00494b0d0f,0x5a00494c0d0f,0x60004f4c0e10,0x6500514c0e11,0x6a00544d0e12,0x6f00564d0e13,0x7400594d0e14,0x79005b4d0e15,0x7b005e4d0f15,0x7b005e4c0f15,0x8100604c0f16,0x8100604b0f16,0x8600624b0f17,0x8800654a1017,0x880065491017,0x880065481017,0x880065471017,0x880065461017,0x880065451017,0x8a0068451117,0x840066441116,0x840066431116,0x7f0064421115,0x7f0064411115,0x7a0061411114,0x7a0061401114,0x74005f3f1213,0x6f005c3f1212,0x6d005b3e1212,0x6800573e1211,0x6600563d1211,0x6000523d1210,0x5b004e3d120f,0x59004c3c120f,0x5300483c120e,0x4d00433c120d,0x47003f3c120c,0x4800403c130c,0x42003b3c130b,0x3b00353c130a,0x34002f3c1309,0x2d00293c1308,0x2500223c1307,0x1b00193c1306,0xe000d3c1305,0x1700163d1305,0x900073d1304,0x3d1303,0x3e1302,0x3e1402,0x3e1401,0x1a001a421403,0x350032451407]
  | 7 => #[0x3b0037461408,0x41003d471509,0x47004248150a,0x4d004649150b,0x69005c4e1510,0x6f00604f1511,0x870070541615,0x920076531617,0x8d0073521616,0x870070501615,0x81006c501614,0x82006e4f1714,0x7d006a4e1713,0x7700674d1712,0x7700674c1712,0x7100634c1711,0x7100634b1711,0x6c005f4a1710,0x66005b49170f,0x60005648170e,0x5a005248170d,0x5a005247170d,0x54004d47170c,0x54004d46170c,0x4f004846170b,0x49004345170a,0x43003e441709,0x3c0039431708,0x360033431707,0x30002e421706,0x140013401702,0x700063f1702,0x20001e3e1705,0x2800263e1706,0x2f002d3e1707,0x3600333e1708,0x3d00393e1709,0x44003e3e170a,0x4600413f170a,0x4c00463f170b,0x52004b3f170c,0x5800503f170d,0x5a005240170d,0x60005640170e,0x66005b40170f,0x66005b41170f,0x6c005f411710,0x6c005f421710,0x710063421711,0x770067431712,0x7d006a441713,0x7b0069441613,0x7b0069451613,0x81006c451614,0x81006c461614,0x870070461615,0x870070471615,0x870070481615,0x8d0073481616,0x8d0073491616,0x8d00734a1616,0x9200764e1617,0x9200764f1617,0x8d0073501616]
  | 8 => #[0x85006d501515,0x80006a501514,0x7a00674f1513,0x5e00544d150e,0x59004f4c150d,0x1e001935120a,0x2f002834120c,0x34002c33120d,0x3a003032120e,0x42003732120f,0x47003a311210,0x4e0040311211,0x550045311212,0x530043311112,0x5a0048311113,0x61004c311114,0x670050311115,0x6f0056321116,0x6d0053321016,0x6f0054331016,0x78005a351017,0x79005b361017,0x7b005c371017,0x7a005a380f17,0x7c005b390f17,0x7d005c3a0f17,0x78005a3a0f16,0x79005b3b0f16,0x7b005c3c0f16,0x7300563c0e15,0x7500573d0e15,0x7600583e0e15,0x7100563e0e14,0x7300573f0e14,0x6e00553f0e13,0x6f0056400e13,0x6a0054400e12,0x6a0054410e12,0x650051410e11,0x64004f410d11,0x5f004c410d10,0x5f004c420d10,0x5a0049420d0f,0x550047420d0e,0x500043430d0d,0x4b0040430d0c,0x44003b430c0b,0x3f0037430c0a,0x3a0033430c09,0x35002f430c08,0x2f002b430c07,0x240022420c05,0x230021420b05,0x1e001c420b04,0x3c0a03,0x380a07,0x370908,0x360909,0x5000131080d,0x12000830080e,0x1a000d2f080f,0x1100032b0315,0x900012c0314,0x2d0313]
  | 9 => #[0x2e0213,0x2f0212,0x300211,0x320210,0x33010f,0x34010e,0x35010d,0x36010c,0x37010b,0x38010a,0x38000a,0x390009,0x3a0008,0x3b0007,0x3c0006,0x400004,0x400005,0x400006,0x400007,0x400008,0x1900083f0108,0x1c00093f0109,0x2000093f010a,0x2200093f010b,0x1e00083e010b,0x2100083e010c,0x2000083d010d,0x2e00113d020e,0x2e00103c020f,0x2e00103b0210,0x2f000f3a0211,0x380017390312,0x3a0017380313,0x370016370313,0x3b0017370314,0x380016360314,0x3a0016350315,0x370014340315,0x3f001c340415,0x42001c330416,0x3f001b320416,0x41001b310417,0x42001e2e0517,0x3f001d2d0517,0x4600232d0617,0x4300222c0617,0x3b001d2b0616,0x4100232b0716,0x3a001f2b0715,0x36001e2c0714,0x33001e2c0813,0x2b00192c0812,0x35002f460c08,0x46003d480d0b,0x4b0040490d0c,0x500043490d0d,0x5500474a0d0e,0x5a00494a0d0f,0x60004f4b0e10,0x6500514b0e11,0x6a00544b0e12,0x6f00564b0e13,0x7400594b0e14,0x79005b4b0e15]
  | 10 => #[0x7b005e4a0f15,0x8100604a0f16,0x810060490f16,0x860062480f17,0x880065441017,0x880065431017,0x880065421017,0x8a0068421117,0x840066411116,0x840066401116,0x7e00633f1115,0x7c00613e1115,0x77005f3e1114,0x75005d3d1114,0x71005d3d1213,0x70005b3c1213,0x6a00583c1212,0x6800563b1212,0x6300533b1211,0x5d004f3b1210,0x5500483a120f,0x4f00443a120e,0x48003f3a120d,0x42003a3a120c,0x43003b3a130c,0x3c00353a130b,0x35002f3a130a,0x2d00283a1309,0x31002c3b1309,0x2900253b1308,0x1f001d3b1307,0x1400123b1306,0x3c1304,0x401500,0xb000b401501,0x130013411502,0x1b001a411503,0x220021421504,0x290027431505,0x2f002d431506,0x2f002d441506,0x350032441507,0x3b0038451508,0x47004246150a,0x4d004647150b,0x53004b48150c,0x59004f49150d,0x5e00544a150e,0x6500594b160f,0x6a005d4c1610,0x6a005d4d1610,0x7000614d1611,0x7000614e1611,0x7600654e1612,0x7600654f1612,0x7b00694f1613,0x7b0069501613,0x940078541717,0x940078531717,0x940078521717,0x8e0075521716,0x8e0075511716,0x880072511715,0x880072501715]
  | 11 => #[0x8800724f1715,0x82006e4e1714,0x7d006a4d1713,0x4f004845170b,0x290028411705,0x7d006a421713,0x82006e421714,0x82006e431714,0x880072431715,0x8d00734d1616,0x8b00704e1516,0x7500634d1512,0x52004a4a140c,0x4c004549140b,0x47004148140a,0x41003c471409,0x401300,0x3f1300,0x170013361209,0xe000a351209,0x2d002531120d,0x4000332f1110,0x4800392f1111,0x4d003d2e1112,0x5400422e1113,0x5b00472e1114,0x62004c2e1115,0x5f00492e1015,0x61004a2f1015,0x68004e2f1016,0x710053320f17,0x720054330f17,0x720054380e16,0x740055390e16,0x6900503d0d13,0x65004e3e0d12,0x530044400c0e,0x530044410c0e,0x4e0041410c0d,0x49003e410c0c,0x34002e420b08,0x2f002a420b07,0x290026420b06,0x290026410b06,0x90009400a01,0x400a00,0x3f0a00,0x3b0904,0x3a0905,0x390906,0x380907,0x35080a,0x34080b,0x33080b,0x9000333080c,0x32080c,0x1200072f070f,0x1f00102f0710,0x19000c2e0710,0x2500142e0711,0x2000102d0711,0x2c00152b0614,0x2800122a0614,0x3000172a0615]
  | 12 => #[0x290010280516,0x140003280317,0x280316,0x2a0215,0x2a0214,0x2b0214,0x2b0213,0x2c0213,0x2c0212,0x2d0112,0x2e0111,0x2f0111,0x2f0110,0x300110,0x34000d,0x34000c,0x35000c,0x35000b,0x36000b,0x60005400101,0xa0007400102,0xe0009400103,0x120009400104,0x150009400105,0x190009400106,0x1c0009400107,0x240012400208,0x1f00103f0208,0x2300113f0209,0x2700123f020a,0x2600113e020b,0x2a00113e020c,0x2f00193e030c,0x3000183d030d,0x3400193d030e,0x3100173c030e,0x3500183c030f,0x3600183b0310,0x3700173a0311,0x3f001e390412,0x41001e380413,0x3e001d370413,0x42001e370414,0x40001d360414,0x480024350515,0x460023340515,0x480023330516,0x460022320516,0x440021310516,0x4f0029310617,0x4d0027300617,0x4c00292d0717,0x4900282c0717,0x4700262b0717,0x4600292b0816,0x3f00252b0815,0x3c00232a0815,0x3800212b0814,0x3500202b0913,0x3800232c0913,0x30001e2c0912,0x3300202d0912,0x2b001a2d0911,0x2e001e2e0911]
  | 13 => #[0x2500172e0910,0x2a001a2f0910,0x2400172f0a0f,0x28001b300a0f,0x1d0013300a0e,0x230017310a0e,0x16000d310a0d,0x1d0013320a0d,0xd0006320a0c,0x16000e330a0c,0x330a0b,0xe0008340a0b,0x340a0a,0x350a0a,0x350b09,0x360b09,0x360b08,0x370b08,0x370b07,0x380b06,0x390b06,0x390b05,0x3a0b05,0x3a0b04,0x3b0b04,0x3b0b03,0x3c0c02,0x3d0c02,0x3d0c01,0x3e0c01,0x3e0c00,0x3f0c00,0x400c00,0xa0009400c01,0xa0009410c01,0x110011410c02,0x110011420c02,0x180017420d03,0x1f001d430d04,0x250022440d05,0x2b0027450d06,0x30002c450d07,0x360031460d08,0x3b0035470d09,0x41003a470e0a,0x41003a480e0a,0x47003e480e0b,0x4c0042490e0c,0x510045490e0d,0x5600494a0e0e,0x5b004c4a0e0f,0x60004f4a0e10,0x6200514a0f10,0x6700544a0f11,0x6700544b0f11,0x6c00574b0f12,0x7100594b0f13,0x76005c4b0f14,0x76005c4a0f14,0x7d00614a1015,0x830063491016,0x8a0068461117,0x8a0068441117,0x8a0068431117]
  | 14 => #[0x860069411216,0x860069401216,0x7f00653f1215,0x7e00643e1215,0x7800613e1214,0x7700603d1214,0x6b005a3c1312,0x6400543b1311,0x5e00503b1310,0x56004a3a130f,0x5000453a130e,0x4900403a130d,0x3600303a140a,0x2e00293a1409,0x2900263b1408,0x20001e3b1407,0x1500133b1406,0xf000e3c1405,0x3c1404,0x3d1403,0x3d1402,0x3f1500,0x54004c48160c,0x54004c49160c,0x59005149160d,0x5900514a160d,0x5f00554a160e,0x5f00554b160e,0x870070431615,0x9100734d1517,0x8b00704d1516,0x6300564c140f,0x5d00524b140e,0x58004e4b140d,0x58004e4a140d,0x210020431304,0x1a0019431303,0x130012421302,0xb000a411301,0x391205,0x391206,0x381206,0x371207,0xe000b371208,0x361208,0x2b002331110d,0x35002b31110e,0x3a002f30110f,0x420036301110,0x5200402e1013,0x5900442e1014,0x6d0050300f17,0x6f0052310f17,0x730053350e17,0x750054360e17,0x760055370e17,0x710053370e16,0x6e00513a0d15,0x6f00523b0d15,0x6a004f3b0d14,0x6c00513c0d14,0x67004e3c0d13,0x60004a3f0c11,0x5b00483f0c10]
  | 15 => #[0x5d0049400c10,0x580047400c0f,0x430039410b0b,0x3e0036420b0a,0x390032420b09,0x230020410a05,0x1d001b410a04,0x170016410a03,0x100010410a02,0x100010400a02,0x3e0901,0x3d0902,0x3c0903,0x3c0904,0x380807,0x380808,0x370808,0x360809,0x32070c,0xa000332070d,0x31070d,0x13000931070e,0x5000130070e,0x1a000d30070f,0x2300102d0612,0x1d000d2c0612,0x2800132c0613,0x2300102b0613,0x24000e290515,0x2c0012290516,0x290216,0x290215,0x2b0114,0x2b0113,0x2c0113,0x2c0112,0x300010,0x31000f,0x32000e,0x33000d,0x3f0101,0x3f0100,0x400100,0x15000f400204,0x190010400205,0x1d0011400206,0x200012400207,0x2700183f0309,0x2b00193f030a,0x2b00183e030b,0x3a001f3c040f,0x3c001f3b0410,0x3d001f3a0411,0x460025380513,0x440024370513,0x480025370514,0x460024360514,0x4b0029340615,0x4e0029330616,0x4c0028320616,0x4a0027310616,0x50002c2f0717,0x4e002b2e0717,0x4c002c2b0817]
  | 16 => #[0x44002a2b0915,0x3d00262b0914,0x3700252d0a12,0x2f001f2d0a11,0x3200222e0a11,0x29001b2e0a10,0x2d001f2f0a10,0x13000b320b0c,0x1a0012330b0c,0x60002330b0b,0x13000c340b0b,0x340b0a,0x90004350b0a,0x390c06,0x390c05,0x3a0c05,0x3a0c04,0x3b0c04,0x3b0c03,0x3f0d00,0x400d00,0xa000a400d01,0xa000a410d01,0x110011410d02,0x110011420d02,0x2b0028450e06,0x31002d450e07,0x370032460e08,0x3c0036470e09,0x520047490f0d,0x58004b4a0f0e,0x5d004e4a0f0f,0x73005c4b1013,0x78005e4b1014,0x78005e4a1014,0x8a0068481117,0x8a0068471117,0x8c006b431217,0x8c006b421217,0x7a00633e1314,0x7800623d1314,0x73005f3d1313,0x71005e3c1313,0x4a00423a140d,0x44003c3a140c,0x3d00373a140b,0x3d1502,0x3e1501,0x48004347160a,0x4e004748160b,0x6500594c160f,0x760065501612,0x7b0069511613,0x940078551717,0x8e0075541716,0x8e0075531716,0x880072531715,0x880072521715,0x32002f3d1608,0x3a00353d1609,0x40003b3d160a,0x4700403d160b,0x4d00463d160c,0x4f00483e160c]
  | 17 => #[0x55004d3e160d,0x5b00513e160e,0x6100563e160f,0x6300583f160f,0x69005c3f1610,0x700061401611,0x760065401612,0x760065411612,0x7b0069411613,0x910073491517,0x9100734a1517,0x9100734b1517,0x9100734c1517,0x84006b4f1415,0x7e00684f1414,0x7e00684e1414,0x7900654e1413,0x7300624e1412,0x6e005e4e1411,0x6e005e4d1411,0x68005a4d1410,0x6300564d140f,0x5d00524c140e,0x52004a4b140c,0x5100494a130c,0x4b00444a130b,0x46004049130a,0x40003b481309,0x3a0036471308,0x340031461307,0x2e002c461306,0x2e002c451306,0x280026451305,0x280026441305,0x210020441304,0x130012421202,0xa000a411201,0x401200,0x3f1200,0x3e1200,0x3e1201,0x3d1201,0x3d1202,0x3c1202,0x3b1203,0x3b1204,0x3a1204,0x3a1205,0x371107,0xb0008371108,0x361108,0x150011361109,0xa0006351109,0x1d001735110a,0x16001134110a,0x23001d34110b,0x1e001833110b,0x29002233110c,0x25001e32110c,0x2f002732110d,0x3b003031100f,0x38002d30100f,0x400034301010,0x480039301011]
  | 18 => #[0x4600372f1011,0x4d003d2f1012,0x5400422f1013,0x5b00462f1014,0x5900432f0f14,0x5f00482f0f15,0x65004b2f0f16,0x67004d300f16,0x6b004d300e17,0x6d004e310e17,0x6e004f320e17,0x700051330e17,0x720052340e17,0x71004f350d17,0x720051360d17,0x740052370d17,0x6e004f370d16,0x700050380d16,0x720052390d16,0x6c004f390d15,0x6d004e3b0c15,0x68004c3b0c14,0x6a004d3c0c14,0x65004b3c0c13,0x66004c3d0c13,0x63004b3e0c12,0x5e00473f0b11,0x5900453f0b10,0x5b0047400b10,0x570044400b0f,0x520042400b0e,0x520042410b0e,0x4d003f410b0d,0x48003c410b0c,0x420037410a0b,0x3d0034420a0a,0x380030420a09,0x33002d420a08,0x2e0029420a07,0x280025420a06,0x280025410a06,0x22001f410905,0x1c001a410904,0x160015410903,0x10000f410902,0x10000f400902,0x90009400901,0x400900,0x3f0900,0x3f0800,0x3e0801,0x3d0802,0x3d0803,0x3c0804,0x3b0805,0x3a0706,0x390707,0x380708,0x370709,0x36070a,0x35070b,0xe000634070c,0x33060c,0xc000433060d]
  | 19 => #[0x32060d,0x13000832060e,0x6000131060e,0x19000c31060f,0x11000630060f,0x1e000f300610,0x18000a2f0610,0x2e0510,0x1400062e0511,0x800012d0511,0x1a00092d0512,0x1200052c0512,0x1f000c2c0513,0x1900082b0513,0x24000e2b0514,0x1f000b2a0514,0x1d00082a0415,0x170005290415,0x21000a290416,0x280217,0x280116,0x290116,0x290115,0x2a0115,0x2a0114,0x2b0014,0x2c0013,0x2d0013,0x2d0012,0x2e0012,0x2e0011,0x2f0011,0x310010,0x32000f,0x33000e,0x3c0104,0x3d0104,0x3d0103,0x3d0102,0x3e0102,0x3e0101,0x70006400201,0xc000a400202,0x10000d400203,0x15000f410204,0x190010410205,0x1f0017410306,0x230018410307,0x270019410308,0x2b001a410309,0x2b001a400309,0x2f001a40030a,0x32001b40030b,0x36001b40030c,0x3700213f040c,0x3b00223f040d,0x3e00223f040e,0x3c00213e040e,0x3f00223e040f,0x4300223e0410,0x4100213d0410,0x4500283d0510,0x4900293d0511,0x4700283c0511]
  | 20 => #[0x4b00283c0512,0x4900273b0512,0x4d00283b0513,0x4b00273a0513,0x4d0027390514,0x54002e380615,0x52002d370615,0x50002c360615,0x54002d360616,0x52002c350616,0x550031340716,0x5a0032340717,0x580031330717,0x560030320717,0x54002f310717,0x52002d300717,0x570033300817,0x5500322f0817,0x5300302e0817,0x4d002e2e0816,0x4f00312d0916,0x49002e2d0915,0x42002a2d0914,0x46002e2d0a14,0x3f002a2d0a13,0x3a00272e0a12,0x2c001f300b0f,0x220017300b0e,0x26001b310b0e,0x1b0012310b0d,0x210017320b0d,0x350c09,0x360c09,0x360c08,0x370c08,0x370c07,0x380c06,0x3c0d02,0x3d0d02,0x3d0d01,0x3e0d01,0x3e0d00,0x190018430e03,0x1f001e430e04,0x1f001e440e04,0x250023440e05,0x250023450e05,0x2b0028460e06,0x31002d460e07,0x370032470e08,0x3c0036480e09,0x41003a490e0a,0x47003e490e0b,0x480040490f0b,0x4d00434a0f0c,0x5200474a0f0d,0x5200474b0f0d,0x58004b4b0f0e,0x5d004e4b0f0f,0x5d004e4c0f0f,0x6200514c0f10,0x6800564c1011,0x6e00594d1012,0x73005c4d1013]
  | 21 => #[0x78005e4d1014,0x7d00614d1015,0x7d00614c1015,0x7f00644c1115,0x8400664c1116,0x8400664b1116,0x8a00684b1117,0x8a00684a1117,0x8a0068491117,0x8c006b481217,0x8c006b471217,0x8c006b461217,0x8c006b451217,0x860069441216,0x860069431216,0x810066421215,0x820069421315,0x820069411315,0x7d0066411314,0x7d0066401314,0x7600623f1313,0x70005e3f1312,0x6f005d3e1312,0x6900593e1311,0x6700583d1311,0x6200543d1310,0x5c00503d130f,0x5b004f3c140f,0x55004b3c140e,0x4f00463c140d,0x4900413c140c,0x42003c3c140b,0x3c00363c140a,0x3500303c1409,0x2d002a3c1408,0x2500223c1407,0x1c001a3c1406,0x1800163d1405,0xa00093d1404,0x3d1503,0x3e1502,0x220021421604,0x290027431605,0x2f002d441606,0x360033441607,0x3c0038451608,0x42003e461609,0x8e0075551716,0x3e1601,0x3e1602,0x700063e1603,0x1600153e1604,0xc000b3d1604,0x1900183d1605,0x2300213d1606,0x2b00283d1607,0x85006d441515,0x85006d451515,0x8b0070451516,0x8b0070461516,0x8b0070471516,0x910073471517,0x910073481517,0x8f00714d1417]
  | 22 => #[0x8a006e4e1416,0x84006b4e1415,0x6d005c4e1311,0x6d005c4d1311,0x6700594d1310,0x6200554d130f,0x6200554c130f,0x5c00514c130e,0x57004d4b130d,0x5100494b130c,0x3f003a481209,0x3a0035471208,0x340030461207,0x2e002b461206,0x2e002b451206,0x270025451205,0x270025441205,0x21001f441204,0x21001f431204,0x1a0019431203,0x3e1100,0x3e1101,0x3d1101,0x3d1102,0x3c1102,0x3b1103,0x3b1104,0x3a1104,0x3a1105,0x391105,0x391106,0x381106,0x13000e361009,0x40001351009,0x1b001535100a,0x13000e34100a,0x21001b34100b,0x1c001533100b,0x27002033100c,0x23001b32100c,0x2d002532100d,0x33002931100e,0x3e0031300f10,0x460037300f11,0x4300342f0f11,0x4b003a2f0f12,0x52003f2f0f13,0x5600402f0e14,0x5d00442f0e15,0x6300482f0e16,0x65004a300e16,0x6a004b310d17,0x6c004c320d17,0x6d004d330d17,0x6f004e340d17,0x6e004b350c17,0x6f004d360c17,0x71004e370c17,0x6c004c370c16,0x6d004d380c16,0x6f004e390c16,0x6a004c390c15,0x6b004d3a0c15,0x6b004a3b0b15]
  | 23 => #[0x6600483b0b14,0x6700493c0b14,0x6200473c0b13,0x6400493d0b13,0x6100483e0b12,0x5c00443f0a11,0x5700423f0a10,0x590043400a10,0x550041400a0f,0x50003f400a0e,0x50003f410a0e,0x4b003d410a0d,0x47003a410a0c,0x40003541090b,0x3c003242090a,0x37002f420909,0x32002b420908,0x2d0027420907,0x270023420906,0x270023410906,0x21001e410805,0x1c001a410804,0x160015410803,0x10000f410802,0x10000f400802,0x90009400801,0x400800,0x3f0700,0x3e0701,0x3d0702,0x3d0703,0x3c0704,0x3b0705,0x3a0606,0x390607,0x380608,0x370609,0x36060a,0x35050b,0x34050c,0x33050c,0x33050d,0x32050d,0x4000032050e,0x31050e,0xf000431050f,0x30050f,0x150008300510,0xb00022f0510,0x2e0410,0x2e0411,0x2d0411,0x800012d0412,0x2c0412,0x1100042c0413,0x2b0413,0x280216,0x280117,0x280017,0x280016,0x290016,0x290015,0x2a0015,0x2a0014]
  | 24 => #[0x380109,0x390108,0x3a0107,0x3a0106,0x3b0106,0x3b0105,0x3c0205,0x3c0204,0x3d0204,0x3d0203,0x3d0202,0x3e0202,0x3e0201,0x3f0201,0x3f0200,0x3f0300,0x400300,0x70007400301,0xd000c400302,0x12000f400303,0x170012410304,0x1b0015410305,0x21001a410406,0x26001c410407,0x2a001e410408,0x2e0020410409,0x2e0020400409,0x32002140040a,0x39002740050b,0x3d002840050c,0x3a00263f050c,0x3e00283f050d,0x4200293f050e,0x3f00273e050e,0x4300283e050f,0x4700293e0510,0x49002e3d0610,0x4d002f3d0611,0x4b002e3c0611,0x4f002f3c0612,0x4d002d3b0612,0x51002f3b0613,0x4f002e3a0613,0x560033390714,0x580034380715,0x560032370715,0x540031360715,0x590033360716,0x570032350716,0x590036340816,0x5e0038340817,0x5d0037330817,0x5b0035320817,0x590034310817,0x5b0038300917,0x5900372f0917,0x5700352e0917,0x5500372e0a16,0x5300362d0a16,0x4c00322d0a15,0x4900322d0b14,0x42002e2d0b13,0x3b00292d0b12,0x3e002b2e0b12]
  | 25 => #[0x3600262e0b11,0x3100222f0b10,0x2f0022300c0f,0x25001a300c0e,0x29001e310c0e,0x1f0015310c0d,0x24001a320c0d,0x170010320c0c,0x1e0016330c0c,0xe0008330c0b,0x170010340c0b,0x340c0a,0xf0009350c0a,0x350d09,0x70003360d09,0x360d08,0x370d08,0x370d07,0x380d06,0x390d06,0x390d05,0x3a0d05,0x3a0d04,0x3b0d04,0x3b0d03,0x3c0e02,0x3d0e02,0x3d0e01,0x3e0e01,0x3e0e00,0x3f0e00,0x400e00,0xa000a410e01,0x120011420e02,0x260024440f05,0x260024450f05,0x2c0029450f06,0x2c0029460f06,0x32002e460f07,0x370033470f08,0x3d0037470f09,0x3d0037480f09,0x42003b480f0a,0x42003b490f0a,0x49004149100b,0x4e00454a100c,0x5400494a100d,0x5400494b100d,0x59004c4b100e,0x5e00504b100f,0x5e00504c100f,0x6300534c1010,0x6f005b4d1112,0x74005e4d1113,0x7a00614d1114,0x7f00644d1115,0x8600694c1216,0x8600694b1216,0x8c006b4b1217,0x8c006b4a1217,0x8c006b491217,0x8d006e461317,0x8d006e451317,0x88006c441316]
  | 26 => #[0x88006c431316,0x7700643f1413,0x7200603f1412,0x70005f3e1412,0x6a005b3e1411,0x6900593d1411,0x6300553d1410,0x5d00513d140f,0x3d00373c150a,0x3600313c1509,0x2e002b3c1508,0x2600233c1507,0x1d001b3c1506,0x10000f3c1505,0x1900173d1505,0xb000a3d1504,0x3f1600,0x401600,0xb000b401601,0x130013411602,0x1b001a411603,0x770067501712,0x7d006a511713,0x82006e521714,0x220021411604,0x3f1601,0x6f0060401511,0x750063401512,0x750063411512,0x7a0067411513,0x7a0067421513,0x80006a421514,0x80006a431514,0x8f0071491417,0x8f00714a1417,0x8f00714b1417,0x8f00714c1417,0x8200694e1315,0x8200694f1315,0x7d00664f1314,0x7d00664e1314,0x7700634e1313,0x7200604e1312,0x6100534c120f,0x5b00504c120e,0x56004c4b120d,0x5000484b120c,0x5000484a120c,0x4b00434a120b,0x45003f49120a,0x270025451105,0x270025441105,0x20001f441104,0x20001f431104,0x1a0019431103,0x120012421102,0xa000a411101,0x401100,0x3f1100,0x3d1002,0x3c1002,0x3b1003,0x3b1004,0x3a1004]
  | 27 => #[0x3a1005,0x391005,0x391006,0x381006,0x371007,0x70004371008,0x361008,0x10000b340f0a,0x1f0019340f0b,0x190013330f0b,0x25001e330f0c,0x200019320f0c,0x2b0022320f0d,0x310027310f0e,0x39002e310f0f,0x36002b300f0f,0x3c002f300e10,0x440034300e11,0x4100322f0e11,0x4800372f0e12,0x4f003c2f0e13,0x5a00412f0d15,0x6000452f0d16,0x620046300d16,0x680049300d17,0x670047310c17,0x690048320c17,0x6a0049330c17,0x6c004a340c17,0x6b0047350b17,0x6c0048360b17,0x6e0049370b17,0x690048370b16,0x6b0049380b16,0x6c004a390b16,0x670048390b15,0x6900493a0b15,0x6800463b0a15,0x6300443b0a14,0x6500453c0a14,0x6000443c0a13,0x6200453d0a13,0x5f00443e0a12,0x5a00403f0911,0x55003e3f0910,0x57003f400910,0x53003e40090f,0x4e003c40090e,0x4e003c41090e,0x4a003a41090d,0x45003741090c,0x43003441080c,0x3f003241080b,0x3a002f42080a,0x35002d420809,0x310029420808,0x2c0026420807,0x250021420706,0x250021410706,0x20001d410705,0x1b0019410704,0x150014410703,0xf000f410702,0xf000f400702]
  | 28 => #[0x90008400701,0x400700,0x3f0600,0x3e0601,0x3d0602,0x3d0603,0x3c0604,0x3c0504,0x3b0505,0x3a0506,0x390507,0x380508,0x370509,0x36050a,0x35040b,0x34040c,0x33040c,0x33040d,0x32040d,0x32040e,0x31040e,0x31040f,0x30030f,0x300310,0x2f0310,0x2e0310,0x2e0311,0x2d0311,0x2d0312,0x2c0312,0x2b0313,0x310110,0x36020b,0x37020a,0x380209,0x390208,0x3a0207,0x3a0306,0x3b0306,0x3b0305,0x3c0305,0x3c0304,0x3d0304,0x3d0303,0x3d0302,0x3e0302,0x3e0301,0x3f0301,0x3f0400,0x400400,0x80007400401,0xe000d400402,0x130011400403,0x180015410404,0x190016410504,0x1e001a410505,0x23001d410506,0x270020410507,0x2c0022410508,0x300024410509,0x300024400509,0x34002640050a,0x3b002b40060b,0x3f002d40060c]
  | 29 => #[0x3c002b3f060c,0x41002d3f060d,0x45002e3f060e,0x42002c3e060e,0x47002e3e060f,0x4a00333e070f,0x4e00343e0710,0x4c00333d0710,0x5000343d0711,0x4e00333c0711,0x5300343c0712,0x5100333b0712,0x5500343b0713,0x5300333a0713,0x590039390814,0x5c0039380815,0x5a0038370815,0x580037360815,0x5d0038360816,0x5f003c350916,0x5d003b340916,0x62003d340917,0x60003c330917,0x5f003b320917,0x5d0039310917,0x60003e310a17,0x5f003d300a17,0x5d003c2f0a17,0x5b003a2e0a17,0x58003b2e0b16,0x56003a2d0b16,0x5000362d0b15,0x4c00362d0c14,0x4500312d0c13,0x3e002c2d0c12,0x41002f2e0c12,0x3900292e0c11,0x3400262f0c10,0x310025300d0f,0x28001e300d0e,0x2c0021310d0e,0x220019310d0d,0x27001d320d0d,0x1b0013320d0c,0x210019330d0c,0x12000c330d0b,0x1a0013340d0b,0x30000340d0a,0x13000d350d0a,0x350e09,0xc0008360e09,0x360e08,0x370e08,0x370e07,0x380e06,0x390e06,0x390e05,0x3a0e05,0x3a0e04,0x3b0e04,0x3b0e03,0x3e0f01,0x3e0f00,0x3f0f00]
  | 30 => #[0x400f00,0xa000a410f01,0x120011420f02,0x190018430f03,0x20001e430f04,0x20001e440f04,0x260024441005,0x260024451005,0x2c002a451006,0x2c002a461006,0x32002f461007,0x380034471008,0x3e0038471009,0x3e0038481009,0x43003d48100a,0x43003d49100a,0x55004a4a110d,0x55004a4b110d,0x5a004e4b110e,0x5f00524b110f,0x5f00524c110f,0x6500554c1110,0x6a00584c1111,0x7600614d1213,0x7b00644d1214,0x8100664d1215,0x8100664c1215,0x8d006e4a1317,0x8d006e491317,0x8d006e481317,0x8d006e471317,0x8a006e441416,0x8a006e431416,0x84006b421415,0x84006b411415,0x7e0068411414,0x7e0068401414,0x6400573d1510,0x5e00533d150f,0x5c00513c150f,0x56004c3c150e,0x5000473c150d,0x4a00423c150c,0x43003d3c150b,0xb000b411501,0x1b001a421503,0x220021431504,0x290027441505,0x2f002d451506,0x350032451507,0x3b0038461508,0x48004348160a,0x4e004749160b,0x54004c4a160c,0x5900514b160d,0x5f00554c160e,0x6500594d160f,0x6a005d4e1610,0x7000614f1611,0x3600323e1608,0x3c00383e1609,0x43003e3e160a,0x4500403f160a,0x4c00453f160b]
  | 31 => #[0x51004a3f160c,0x57004f3f160d,0x59005140160d,0x5f005540160e,0x65005940160f,0x65005941160f,0x6a005d411610,0x6a005d421610,0x700061421611,0x760065431612,0x9100734e1517,0x9100734f1517,0x8b0070501516,0x84006b501415,0x7e0068501414,0x790065501413,0x7900654f1413,0x7300624f1412,0x6e005e4f1411,0x68005a4e1410,0x5d00524d140e,0x58004e4c140d,0x2d002634110c,0x33002a33110d,0x38002e32110e,0x3e003332100f,0x430036311010,0x4a003c311011,0x510041311012,0x580045311013,0x5f004a311014,0x5d0047310f14,0x63004b310f15,0x6b0050320f16,0x6c0051330f16,0x780056380e17,0x750053380d17,0x770054390d17,0x7800553a0d17,0x7300533a0d16,0x7500543b0d16,0x7600553c0d16,0x7100533c0d15,0x7300543d0d15,0x7000503d0c15,0x7200513e0c15,0x6d004f3e0c14,0x6f00513f0c14,0x6a004f3f0c13,0x6b0050400c13,0x67004e400c12,0x67004e410c12,0x62004c410c11,0x600049410b11,0x5b0047410b10,0x5b0047420b10,0x570044420b0f,0x520042420b0e,0x4d003f430b0d,0x48003c430b0c,0x420037430a0b,0x3d0034430a0a,0x380030430a09,0x33002d430a08]
  | 32 => #[0x2e0029430a07,0x230020420a05,0x22001f420905,0x1c001a420904,0x3c0803,0x3b0804,0x3a0805,0x390706,0x380707,0x370708,0x360709,0x35070a,0x34070b,0x33070c,0x31060d,0x30060e,0x2f060f,0xf00052e0610,0x2b0115,0x2c0114,0x2c0014,0x2e0013,0x2f0012,0x300011,0x320010,0x33000f,0x34000e,0x35000d,0x36000c,0x37000b,0x1f0017400306,0x230018400307,0x270019400308,0x2300163f0308,0x2f001a3f030b,0x33001f3e040c,0x35001f3d040d,0x3900203d040e,0x4000253b0510,0x4200253a0511,0x440025390512,0x4e002a350615,0x51002e320716,0x51002f2d0817,0x4e002d2c0817,0x4a002e2b0916,0x43002c2c0a14,0x3c00272c0a13,0x3400222c0a12,0x28001b2f0b0f,0x4d0043490f0c,0x6200514b0f10,0x6800564b1011,0x6e00594b1012,0x7d00614b1015,0x7f00644a1115,0x8400664a1116,0x840066491116,0x8c006b441217,0x8100683f1315,0x8000673e1315,0x6a00583b1312,0x57004c3a140f,0x5100473a140e]
  | 33 => #[0x31002d3b1409,0x220021431604,0x290027441605,0x2f002d451606,0x360033451607,0x3c0038461608,0x42003e471609,0x600063f1602,0x1f001e3e1605,0x2700253e1606,0x2f002c3e1607,0x85006d471515,0x85006d481515,0x8b0070481516,0x8b0070491516,0x8b00704a1516,0x8f00714f1417,0x8a006e501416,0x6d005c4f1311,0x6700594e1310,0x5c00514d130e,0x57004d4c130d,0x2c002434100c,0x31002833100d,0x36002c32100e,0x410034310f10,0x480039310f11,0x4f003e310f12,0x560043310f13,0x5a0044310e14,0x600048310e15,0x68004c320e16,0x6a004e330e16,0x73004f380c17,0x740050390c17,0x7600513a0c17,0x71004f3a0c16,0x7200503b0c16,0x7400513c0c16,0x6f004f3c0c15,0x6e004c3d0b15,0x6f004d3e0b15,0x6b004c3e0b14,0x6c004d3f0b14,0x68004b3f0b13,0x69004c400b13,0x65004a400b12,0x65004a410b12,0x5e0045410a11,0x590043410a10,0x590043420a10,0x550041420a0f,0x50003f420a0e,0x4b003d430a0d,0x47003a430a0c,0x40003543090b,0x3c003243090a,0x37002f430909,0x32002b430908,0x2d0027430907,0x21001e420805,0x1c001a420804,0x3c0703,0x3b0704]
  | 34 => #[0x3a0705,0x390606,0x380607,0x370608,0x360609,0x35060a,0x34050b,0x31050d,0x30050e,0x2f050f,0x2b0015,0x390109,0x3a0108,0x3b0107,0x3c0106,0x3c0105,0x170012400304,0x1b0015400305,0x21001a400406,0x26001c400407,0x2a001e400408,0x26001b3f0408,0x2a001d3f0409,0x2e001f3f040a,0x3500253f050b,0x3200233e050b,0x3700243e050c,0x3800243d050d,0x3d00263d050e,0x3e00253c050f,0x44002b3b0610,0x46002b3a0611,0x48002b390612,0x4b002b380613,0x49002a370613,0x520031370714,0x4f0030360714,0x520030350715,0x50002f340715,0x53002f330716,0x550033320816,0x5500342d0917,0x5300332c0917,0x4e00322b0a16,0x48002e2b0a15,0x41002a2b0a14,0x4700302c0b14,0x3f002b2c0b13,0x3800262c0b12,0x3200232d0b11,0x2d001f2e0b10,0x2b001f2f0c0f,0x370033460f08,0x480040480f0b,0x4e004549100c,0x54004949100d,0x59004c4a100e,0x5e00504a100f,0x6300534b1010,0x6f005b4b1112,0x74005e4b1113,0x7a00614b1114,0x7f00644b1115,0x860069491216]
  | 35 => #[0x8d006e431317,0x8d006e421317,0x88006c411316,0x88006c401316,0x7400613d1413,0x7300603c1413,0x6d005c3c1412,0x6b005a3b1412,0x6500563b1411,0x5f00523b1410,0x3700313a150a,0x2f002a3a1509,0x32002e3b1509,0x2a00273b1508,0x21001e3b1507,0x1600143b1506,0x3c1504,0xb000b411601,0x1b001a421603,0x880072541715,0x130013401602,0x6f0060421511,0x750063431512,0x7a0067441513,0x7a0067451513,0x80006a451514,0x80006a461514,0x85006d461515,0x8f00714e1417,0x820069501315,0x7d0066501314,0x770063501313,0x7700634f1313,0x7200604f1312,0x6100534d120f,0x5b00504d120e,0x56004c4c120d,0x180013350f0a,0x2a0022340f0c,0x2f0026330f0d,0x34002a320f0e,0x3c0030320f0f,0x3f0031310e10,0x460037310e11,0x4d003b310e12,0x540040310e13,0x5e0044310d15,0x660049320d16,0x68004a330d16,0x70004a380b17,0x71004b390b17,0x73004c3a0b17,0x6e004b3a0b16,0x6f004c3b0b16,0x71004d3c0b16,0x6c004b3c0b15,0x6b00483d0a15,0x6d00493e0a15,0x6800473e0a14,0x6a00483f0a14,0x6500473f0a13,0x670048400a13,0x620047400a12,0x620047410a12]
  | 36 => #[0x5c0041410911,0x57003f410910,0x57003f420910,0x53003e42090f,0x4e003c42090e,0x4a003a43090d,0x45003743090c,0x43003443080c,0x3f003243080b,0x3a002f43080a,0x35002d430809,0x310029430808,0x2c0026430807,0x20001d420705,0x1b0019420704,0x3c0603,0x3b0504,0x3a0505,0x390506,0x380507,0x370508,0x360509,0x35050a,0x34040b,0x31040d,0x30040e,0x30040f,0x2f030f,0x320110,0x37020b,0x38020a,0x390209,0x3a0208,0x3b0207,0x3c0306,0x180015400404,0x190016400504,0x1e001a400505,0x23001d400506,0x270020400507,0x2c0022400508,0x28001f3f0508,0x2d00213f0509,0x3100233f050a,0x3800293f060b,0x3500273e060b,0x3900293e060c,0x3b00293d060d,0x40002b3d060e,0x42002b3c060f,0x45002f3c070f,0x4700303b0710,0x4a00303a0711,0x4c0030390712,0x4f0031380713,0x4d002f370713,0x550036370814,0x530035360814,0x560035350815,0x540034340815,0x570035330816,0x590038320916,0x5900392d0a17,0x5700372c0a17]
  | 37 => #[0x5200372b0b16,0x4b00332b0b15,0x44002e2b0b14,0x4a00342c0c14,0x43002f2c0c13,0x3b002a2c0c12,0x3600262d0c11,0x3000232e0c10,0x2e00222f0d0f,0x380034461008,0x49004148100b,0x55004a49110d,0x5a004e4a110e,0x5f00524a110f,0x6500554b1110,0x6a00584b1111,0x7600614b1213,0x7b00644b1214,0x8100664b1215,0x8100664a1215,0x8600694a1216,0x8d006e441317,0x8a006e411416,0x8a006e401416,0x83006a3f1415,0x8100693e1415,0x7b00663e1414,0x7a00643d1414,0x6000543b1510,0x58004d3a150f,0x5200483a150e,0x4c00433a150d,0x45003e3a150c,0x3e00383a150b,0x2f002d431606,0x48004346160a,0x4e004747160b,0x5a00524a170d,0x6000564b170e,0x6c005f4d1710,0x7100634e1711,0x4e004745160b,0x48004345160a,0x42003e441609,0x3c0038431608,0x360033431607,0x2f002d421606,0x290027421605,0x290027411605,0x46003f3d150b,0x4c00453d150c,0x4e00473e150c,0x54004c3e150d,0x5a00503e150e,0x6000543e150f,0x6200563f150f,0x68005a3f1510,0x85006d431515,0x84006b451415,0x8a006e451416,0x8a006e461416,0x8a006e471416,0x8f0071471417,0x8f0071481417]
  | 38 => #[0x8d006e4c1317,0x8d006e4d1317,0x88006c4d1316,0x88006c4e1316,0x7600614e1213,0x71005e4d1212,0x6b005a4d1211,0x6600574d1210,0x6600574c1210,0x5b00504b120e,0x56004c4a120d,0x4f00464a110c,0x4a004249110b,0x44003e49110a,0x44003e48110a,0x3f0039481109,0x3f0039471109,0x390035471108,0x390035461108,0x330030461107,0x2d002a451106,0x20001f431004,0x190018431003,0x120012421002,0xa000a411001,0x401000,0x3f1000,0x3e1000,0x3e1001,0x3d1001,0x3b0f04,0x3a0f04,0x3a0f05,0x390f05,0x390f06,0x380f06,0x370f07,0x370f08,0x360f08,0x10000c360f09,0x350f09,0xb0007340e0a,0x1d0016340e0b,0x160010330e0b,0x23001b330e0c,0x1e0016320e0c,0x290020320e0d,0x24001c310e0d,0x2f0024310e0e,0x340028300e0f,0x39002c2f0e10,0x3f002f2f0d11,0x4600342f0d12,0x4300322e0d12,0x4b00372e0d13,0x51003b2e0d14,0x58003f2e0d15,0x55003c2e0c15,0x57003e2f0c15,0x5d00412f0c16,0x5f0042300c16,0x650045300c17,0x640043310b17,0x660044320b17]
  | 39 => #[0x670045330b17,0x690046340b17,0x680043350a17,0x690044360a17,0x6b0045370a17,0x660043370a16,0x680044380a16,0x690045390a16,0x640044390a15,0x6600453a0a15,0x6300403a0915,0x6500413b0915,0x6000403b0914,0x6200413c0914,0x5d003f3c0913,0x5f00403d0913,0x5c00403e0912,0x57003b3f0811,0x53003a3f0810,0x55003b400810,0x51003a40080f,0x4c003840080e,0x4c003841080e,0x48003641080d,0x46003341070d,0x41003141070c,0x3d002f41070b,0x38002d42070a,0x34002a420709,0x2f0027420708,0x2a0024420707,0x24001f420606,0x24001f410606,0x1f001b410605,0x1a0017410604,0x150013410603,0xf000e410602,0xf000e400602,0x80008400501,0x400500,0x3f0500,0x3e0501,0x3d0502,0x3c0503,0x3b0404,0x3a0405,0x390406,0x380407,0x380408,0x370408,0x360409,0x360309,0x35030a,0x34030b,0x33030b,0x33030c,0x32030c,0x32030d,0x31030d,0x31030e,0x30030e,0x2f020f,0x2f0210,0x2e0210]
  | 40 => #[0x2d0211,0x31020f,0x32020e,0x33020d,0x34030d,0x34030c,0x35030c,0x35030b,0x36030b,0x37030a,0x380309,0x390308,0x3a0307,0x3a0406,0x3b0406,0x3b0405,0x3c0405,0x3c0404,0x3d0404,0x3d0403,0x3d0402,0x3e0402,0x3f0501,0xe000d400502,0x140012400503,0x1a0017400604,0x1f001b400605,0x24001f400606,0x290022400607,0x2e0025400608,0x2a00213f0608,0x2f00243f0609,0x3000273f0709,0x35002a3f070a,0x37002a3e070b,0x3c002d3e070c,0x3e002d3d070d,0x43002f3d070e,0x40002d3c070e,0x4800333c080f,0x4a00343b0810,0x4d00343a0811,0x500035390812,0x520036380813,0x55003a380913,0x530039370913,0x59003b370914,0x570039360914,0x5a003a350915,0x580039340915,0x5b003a330916,0x5f003e330a16,0x5d003d320a16,0x5b003c310a16,0x5e003f2e0b17,0x5c003d2d0b17,0x5a003c2c0b17,0x58003a2b0b17,0x55003b2b0c16,0x4f00372b0c15,0x4c00352a0c15,0x4800322b0c14,0x4b00362b0d14,0x4300302b0d13]
  | 41 => #[0x4600332c0d13,0x3e002d2c0d12,0x4100302d0d12,0x39002a2d0d11,0x3c002c2e0d11,0x3300262e0d10,0x3700292f0d10,0x3000252f0e0f,0x2b0020300e0e,0x160010350e0a,0x3b0f03,0x3c0f02,0x3d0f02,0x3d0f01,0xa000a401001,0x120012411002,0x190018421003,0x330030451107,0x44003e47110a,0x4a004248110b,0x4f004649110c,0x5b00504a120e,0x6100534a120f,0x6600574a1210,0x6b005a4a1211,0x6b005a4b1211,0x71005e4b1212,0x7b00644a1214,0x8200694a1315,0x88006c491316,0x8f0071451417,0x8f0071441417,0x8f0071431417,0x8f0071421417,0x7b00663d1514,0x7600633d1513,0x7400613c1513,0x6e005e3c1512,0x6700583b1511,0x30002b3a1609,0x2b00283b1608,0x22001f3b1607,0x1700153b1606,0x1100103c1605,0x3c1604,0x3d1603,0x3d1602,0x3c0039451708,0x43003e461709,0x49004347170a,0x4f004848170b,0x54004d49170c,0x6a005d4b1610,0x6a005d4a1610,0x65005949160f,0x5f005548160e,0x59005148160d,0x59005147160d,0x54004c47160c,0x54004c46160c,0x4e004746160b,0x2200203d1506,0x2a00273d1507,0x32002e3d1508]
  | 42 => #[0x3900343d1509,0x3f003a3d150a,0x730062401412,0x730062411412,0x790065411413,0x790065421413,0x7e0068421414,0x7e0068431414,0x84006b431415,0x84006b441415,0x8d006e4b1317,0x8600694d1216,0x8600694e1216,0x8100664e1215,0x7b00644e1214,0x6a00584d1111,0x6500554d1110,0x20001f441004,0x3a002c300d10,0x3c002c2f0c11,0x4300312f0c12,0x4800342e0c13,0x4f00382e0c14,0x5200382e0b15,0x54003a2f0b15,0x5a003d2f0b16,0x5c003e300b16,0x620041300b17,0x62003f320a17,0x640041330a17,0x660042340a17,0x64003e350917,0x66003f360917,0x670040370917,0x63003e370916,0x640040380916,0x660041390916,0x61003f390915,0x60003b3a0815,0x61003c3b0815,0x5d003b3b0814,0x5f003c3c0814,0x5a003b3c0813,0x5c003c3d0813,0x5a003b3e0812,0x5700363e0712,0x5400363f0711,0x5000353f0710,0x520037400710,0x4e003540070f,0x4a003440070e,0x4a003441070e,0x43002e41060d,0x3f002d41060c,0x3b002b41060b,0x37002942060a,0x320027420609,0x2c0022420508,0x270020420507,0x23001d420506,0x140012410503,0xe000d410502,0x3e0401,0x3c0303]
  | 43 => #[0x3b0304,0x3a0305,0x390306,0x380307,0x380308,0x370308,0x360209,0x35020a,0x34020b,0x33020b,0x33020c,0x32020c,0x32020d,0x31020d,0x31010e,0x30010e,0x30010f,0x2f010f,0x2e0110,0x2d0111,0x2c0012,0x2b0013,0x2f0311,0x31030f,0x32030e,0x33030d,0x34040d,0x35040c,0x36040b,0x37040a,0x380409,0x390508,0x3a0507,0x3b0506,0x3c0505,0x3d0504,0x3d0503,0x3e0502,0x3f0601,0x400600,0x80008400601,0x150014400703,0x1b0019400704,0x20001d400705,0x250021400706,0x2a0024400707,0x2f0027400708,0x2b00243f0708,0x32002a3f0809,0x37002d3f080a,0x39002d3e080b,0x3e00303e080c,0x4000303d080d,0x4500333d080e,0x4500343c090e,0x4a00373c090f,0x4d00383b0910,0x5000393a0911,0x520039390912,0x58003e380a13,0x56003d370a13,0x5c003f370a14,0x5a003e360a14,0x5d003f350a15]
  | 44 => #[0x5b003d340a15,0x620043330b16,0x600041320b16,0x5e0040310b16,0x6000402f0b17,0x6200432e0c17,0x6000412d0c17,0x5e00402c0c17,0x5c003e2b0c17,0x58003e2b0d16,0x52003a2b0d15,0x4f00382a0d15,0x4d00392b0e14,0x4600342b0e13,0x4800362c0e13,0x4100302c0e12,0x4300332d0e12,0x3b002d2d0e11,0x3e002f2e0e11,0x3600292e0e10,0x27001e310f0d,0xa000a401101,0x120012411102,0x1a0019421103,0x3a0035461208,0x3f003a471209,0x45003f47120a,0x45003f48120a,0x4b004348120b,0x50004849120c,0x56004c49120d,0x6d005c4a1311,0x6d005c4b1311,0x7200604b1312,0x7700634b1313,0x7d00664b1314,0x7d00664a1314,0x8a006e491416,0x8f0071461417,0x910073421517,0x8b0070411516,0x8b0070401516,0x84006c3f1515,0x83006b3e1515,0x7d00683e1514,0x59004f3a160f,0x53004a3a160e,0x4d00443a160d,0x46003f3a160c,0x3f00393a160b,0x3700323a160a,0x290028431705,0x30002e441706,0x66005b4c170f,0x6500594a160f,0x5f005549160e,0x42003e451609,0x3c0038441608,0x3f1501,0x600053e1503,0x1500143e1504,0x4e00463e140c,0x53004a3e140d,0x59004f3e140e]
  | 45 => #[0x5f00533e140f,0x6100553f140f,0x6700593f1410,0x6e005e401411,0x820069441315,0x820069451315,0x88006c451316,0x88006c461316,0x88006c471316,0x8c006b4c1217,0x8c006b4d1217,0x7f00644e1115,0x7f00644f1115,0x7a00614f1114,0x7a00614e1114,0x74005e4e1113,0x6f005b4e1112,0x6a00584e1111,0x6300534d1010,0x5e00504d100f,0x59004c4c100e,0x4e00454b100c,0x4900414a100b,0x320025310c0f,0x370029300c10,0x3f002e300c11,0x3900282f0b11,0x40002e2f0b12,0x4700322f0b13,0x4e00362f0b14,0x5100362f0a15,0x5700392f0a16,0x59003a300a16,0x600039350817,0x62003a360817,0x64003b370817,0x5f0039370816,0x61003a380816,0x62003b390816,0x5a0035390715,0x5c00363a0715,0x5e00363b0715,0x5900353b0714,0x5b00363c0714,0x5700353c0713,0x5900363d0713,0x5300313e0612,0x5100313f0611,0x4d00303f0610,0x4f0031400610,0x4b003040060f,0x44002a40050e,0x44002a41050e,0x41002941050d,0x3d002841050c,0x39002741050b,0x34002642050a,0x300024420509,0x2a001e420408,0x26001c420407,0x21001a420406,0x1d0018410405,0x12000f410303,0xd000c410302]
  | 46 => #[0x3b0205,0x3a0206,0x390207,0x380108,0x370109,0x36010a,0x35010b,0x34010c,0x33010c,0x32000d,0x31000e,0x30000f,0x2f0010,0x2e0010,0x2d0011,0x1400052e0412,0xd00022f0411,0x300410,0x110005310410,0xb000232040f,0x13000733050e,0xc000434050d,0x35050c,0x36050b,0x37050a,0x380509,0x390608,0x3a0607,0x3b0606,0x3b0605,0x3c0605,0x3d0604,0x3e0702,0x3f0701,0x160015400803,0x260022410806,0x2c0026410807,0x310029410808,0x32002b410908,0x37002f410909,0x37002f400909,0x3c003240090a,0x40003540090b,0x45003740090c,0x4200353f090c,0x4700383f090d,0x4e003d3f0a0e,0x4c003b3e0a0e,0x51003e3e0a0f,0x5500403e0a10,0x53003f3d0a10,0x5800413d0a11,0x56003f3c0a11,0x5b00423c0a12,0x5900403b0a12,0x6100463b0b13,0x5f00453a0b13,0x620046390b14,0x650047380b15,0x640045370b15,0x620044360b15,0x670046360b16,0x6a004a360c16,0x680049350c16]
  | 47 => #[0x670048340c16,0x6600482f0d17,0x6500472e0d17,0x6100472e0e16,0x5f00452d0e16,0x5900412d0e15,0x52003d2d0e14,0x4b00382d0e13,0x4d003b2d0f13,0x4600352d0f12,0x4800382e0f12,0x4100322e0f11,0x3b002e2f0f10,0x2d0023300f0e,0x29002131100d,0x4b004349120b,0x4b004449130b,0x57004d4a130d,0x5c00514b130e,0x6200554b130f,0x6700594c1310,0x6d005c4c1311,0x7200604d1312,0x7700634d1313,0x7900654d1413,0x7e00684d1414,0x84006b4d1415,0x84006b4c1415,0x8a006e4c1416,0x8a006e4b1416,0x910073461517,0x910073451517,0x8b0070441516,0x8b0070431516,0x85006d421515,0x85006d411515,0x80006a411514,0x80006a401514,0x7a00673f1613,0x7400643f1612,0x7300623e1612,0x6d005e3e1611,0x6b005d3d1611,0x6500583d1610,0x5f00543d160f,0x5d00523c160f,0x57004e3c160e,0x5100493c160d,0x4b00433c160c,0x44003e3c160b,0x3d00383c160a,0x3600323c1609,0x2f002b3c1608,0x2700243c1607,0x1d001b3c1606,0xb000b411701,0x1b001b421703,0x220021431704,0x290028441705,0x30002e451706,0x360033451707,0x3c0039461708,0x43003e471709,0x49004348170a]
  | 48 => #[0x4f004849170b,0x54004d4a170c,0x5a00524b170d,0x6000564c170e,0x66005b4d170f,0x6c005f4e1710,0x7100634f1711,0x81006c4f1614,0x7b00694e1613,0x7600654d1612,0x7600654c1612,0x7000614c1611,0x7000614b1611,0x600053f1502,0x1f001d3e1505,0x2700253e1506,0x2e002b3e1507,0x3500323e1508,0x3c00373e1509,0x42003d3e150a,0x45003f3f150a,0x4b00443f150b,0x5100493f150c,0x5000483f140c,0x56004c3f140d,0x58004e40140d,0x5d005240140e,0x63005640140f,0x63005641140f,0x68005a411410,0x68005a421410,0x6e005e421411,0x730062431412,0x790065441413,0x790065451413,0x7e0068451414,0x7e0068461414,0x84006b461415,0x820069471315,0x820069481315,0x88006c481316,0x88006c4a1316,0x8c006b4e1217,0x8c006b4f1217,0x860069501216,0x810066501215,0x7f0064501115,0x7a0061501114,0x74005e501113,0x74005e4f1113,0x6f005b4f1112,0x6a00584f1111,0x6500554e1110,0x6300534e1010,0x59004c4d100e,0x5400494c100d,0x23001b340c0c,0x28001e330c0d,0x2d0022320c0e,0x360029320c0f,0x3a002b310c10,0x420031310c11,0x3f002d310b11,0x460032310b12]
  | 49 => #[0x4c0036310b13,0x52003a310b14,0x58003d310b15,0x550039310a15,0x690041380917,0x65003c380817,0x67003c390817,0x69003d3a0817,0x64003c3a0816,0x66003d3b0816,0x68003e3c0816,0x6000373c0715,0x6100383d0715,0x6300393e0715,0x5f00383e0714,0x6100393f0714,0x5d00383f0713,0x5e0039400713,0x5a0038400712,0x570032400612,0x570032410612,0x530032410611,0x4f0031410610,0x4f0031420610,0x4b003042060f,0x44002a42050e,0x41002943050d,0x3d002843050c,0x39002743050b,0x34002643050a,0x300024430509,0x2a001e430408,0x26001c430407,0x1d0018420405,0x180015420404,0x3c0203,0x3b0204,0x3a0205,0x390206,0x380207,0x370108,0x360109,0x35010a,0x34010b,0x32010d,0x31000d,0x30000e,0x2f000f,0xe00022e0313,0x2e0312,0x1b00092f0412,0x160007300411,0x190009320410,0x15000733040f,0x1a000c34050e,0x16000a35050d,0x12000836050c,0xd000537050b,0x8000238050a,0x390509,0x700033a0608,0x3b0607,0x3c0606,0x1c001a400804]
  | 50 => #[0x21001e400805,0x260022400806,0x2c0026400807,0x310029400808,0x2e00283f0908,0x33002c3f0909,0x39002f3f090a,0x3e00323f090b,0x3b00303e090b,0x4000333e090c,0x4200343d090d,0x4900393d0a0e,0x4c003a3c0a0f,0x4f003b3b0a10,0x52003c3a0a11,0x55003d390a12,0x5b0042380b13,0x590040370b13,0x5e0043370b14,0x5d0042360b14,0x600043350b15,0x5e0041340b15,0x650047330c16,0x630045320c16,0x6300442f0c17,0x6300452d0d17,0x6100442c0d17,0x5b00422b0e16,0x54003e2b0e15,0x50003b2c0e14,0x4b00392c0f13,0x4300332c0f12,0x3e002f2d0f11,0x38002c2e0f10,0x3300272f0f0f,0x51004949130c,0x57004d49130d,0x5c00514a130e,0x6200554a130f,0x6700594b1310,0x7900654b1413,0x7e00684b1414,0x84006b4b1415,0x84006b4a1415,0x8a006e4a1416,0x910073441517,0x910073431517,0x7700653d1613,0x7500633c1613,0x6f005f3c1612,0x6e005e3b1612,0x68005a3b1611,0x6200553b1610,0x33002f3b1609,0x920076521617,0x8d0073511616,0x8700704f1615,0x81006c4e1614,0x7b00694d1613,0x3b0038431508,0x350032431507,0x2f002d421506,0x290027421505,0x290027411505]
  | 51 => #[0x220021411504,0x130013401502,0x22001f3d1406,0x2a00273d1407,0x31002d3d1408,0x3800333d1409,0x3f00393d140a,0x45003e3d140b,0x4b00433d140c,0x6d005c401311,0x720060401312,0x720060411312,0x770063411313,0x770063421313,0x7d0066421314,0x7d0066431314,0x820069431315,0x860069461216,0x860069471216,0x8a00684c1117,0x8a00684d1117,0x8400664d1116,0x8400664e1116,0x78005e4e1014,0x73005c4e1013,0x6800564d1011,0x340025300b10,0x3600252f0a11,0x3d002a2f0a12,0x42002c2e0a13,0x4800302e0a14,0x4f00342e0a15,0x4b00302e0915,0x4d00312f0915,0x5300342f0916,0x550036300916,0x5c0033350717,0x5e0034360717,0x5f0035370717,0x5b0034370716,0x5d0035380716,0x5e0036390716,0x56002f390615,0x58002f3a0615,0x5a00303b0615,0x55002f3b0614,0x5700303c0614,0x5300303c0613,0x51002a3d0513,0x4f002a3e0512,0x4d002a3f0511,0x4a002a3f0510,0x4c002b400510,0x48002a40050f,0x41002340040e,0x41002341040e,0x3d002341040d,0x3a002241040c,0x36002241040b,0x32002142040a,0x2f001a42030a,0x2b001a420309,0x270019420308,0x230018420307]
  | 52 => #[0x1f0017420306,0x10000d410203,0xc000a410202,0x400200,0x3c0103,0x3b0104,0x3a0105,0x390106,0x380007,0x380008,0x370008,0x360009,0x35000a,0x34000b,0x33000b,0x33000c,0x32000c,0xf00032a0414,0x1800062b0414,0x1b000b2f0511,0x16000b34060d,0x34060c,0x10000735060c,0x35060b,0x9000336060b,0x37060a,0xb000537070a,0x380709,0x390708,0x3a0707,0x3b0706,0x3c0705,0x3d0704,0x3e0802,0x3f0801,0x160015400903,0x1c001a400904,0x22001f400905,0x270023400906,0x2d0027400907,0x33002d400a08,0x2f00293f0a08,0x35002d3f0a09,0x3a00313f0a0a,0x3c00323e0a0b,0x4200353e0a0c,0x4400363d0a0d,0x4b003c3d0b0e,0x49003a3c0b0e,0x4e003d3c0b0f,0x51003e3b0b10,0x5400403a0b11,0x580041390b12,0x5d0045380c13,0x5b0044370c13,0x610047370c14,0x5f0045360c14,0x630047350c15,0x610045340c15,0x640048310d16,0x67004a2e0e17,0x6600492d0e17,0x6400472c0e17,0x6200462b0e17]
  | 53 => #[0x5e00452b0f16,0x5700412b0f15,0x55003f2a0f15,0x50003c2b0f14,0x4800372b0f13,0x4d003c2c1013,0x4600362c1012,0x4800382d1012,0x4000322d1011,0x4300352e1011,0x3b002e2e1010,0x3e00312f1010,0x35002a2f100f,0x2f002630100e,0xa000a401201,0x130012411202,0x1a0019421203,0x340031451307,0x3a0036461308,0x40003b471309,0x46004047130a,0x46004048130a,0x4b004448130b,0x5d00524a140e,0x6300564a140f,0x68005a4a1410,0x6e005e4a1411,0x6e005e4b1411,0x7300624b1412,0x7e00684a1414,0x8d0073411616,0x8d0073401616,0x86006e3f1615,0x84006d3e1615,0x7e006a3e1614,0x7d00683d1614,0x1200113c1705,0x3c1704,0x3d1703,0x3d1702,0x5e005448150e,0x59004f48150d,0x59004f47150d,0x53004b47150c,0x53004b46150c,0x4d004646150b,0x4d004645150b,0x47004245150a,0x41003d441509,0x3f1401,0x500043e1403,0x1500143e1404,0x44003d3d130b,0x4a00423d130c,0x4d00443e130c,0x5200493e130d,0x58004d3e130e,0x5e00513e130f,0x6000533f130f,0x6500573f1310,0x760061421213,0x7b0064421214,0x7b0064431214,0x810066431215]
  | 54 => #[0x810066441215,0x810066451215,0x860069451216,0x8800654d1017,0x8300634d1016,0x8300634e1016,0x7d00614e1015,0x7100594e0f13,0x6c00574d0f12,0x6700544d0f11,0x6200514d0f10,0x5b004c4c0e0f,0x5600494b0e0e,0x5100454b0e0d,0x5100454a0e0d,0x4c00424a0e0c,0x30002c460d07,0x1f001d440d04,0x180017430d03,0x310022300a10,0x3200212f0911,0x3a00262f0912,0x3700232e0912,0x3e00282e0913,0x45002c2e0914,0x47002b2e0815,0x49002c2f0815,0x4f002f2f0816,0x510031300816,0x55002c340617,0x57002d350617,0x59002e360617,0x5b002f370617,0x56002e370616,0x58002f380616,0x530028380516,0x550029390516,0x510028390515,0x5300293a0515,0x55002a3b0515,0x5100293b0514,0x53002a3c0514,0x4f00293c0513,0x4c00233d0413,0x4a00233e0412,0x4900233f0411,0x4600233f0410,0x43001b400310,0x40001b40030f,0x3c001b40030e,0x3c001b41030e,0x39001b41030d,0x36001b41030c,0x32001b41030b,0x2b001242020a,0x270012420209,0x240012420208,0x200012420207,0x1d0011420206,0x1d0011410206,0x150009410105,0x120009410104,0xe0009410103,0xa0007410102]
  | 55 => #[0x3c0003,0x3b0004,0x3a0005,0x390006,0x2800102a0515,0x1e000d2e0611,0x2300112f0611,0x240014300710,0x20001231070f,0x1a000e32070e,0x15000b33070d,0x1c001034070d,0x17000d35070c,0x12000a36070b,0x11000a37080a,0xb0006380809,0x390808,0x3a0807,0x3a0806,0x3b0806,0x3c0805,0x3d0904,0x3d0903,0x3e0902,0x3f0901,0x170016400a03,0x1d001b400a04,0x230020400a05,0x280025400a06,0x2e0029400a07,0x34002e400b08,0x30002b3f0b08,0x36002f3f0b09,0x3b00333f0b0a,0x3e00343e0b0b,0x4300383e0b0c,0x4600393d0b0d,0x4d003f3d0c0e,0x4b003d3c0c0e,0x5000403c0c0f,0x5300413b0c10,0x5600433a0c11,0x5a0044390c12,0x600049380d13,0x5e0047370d13,0x63004a370d14,0x620049360d14,0x65004a350d15,0x640049340d15,0x67004b310e16,0x69004b2f0e17,0x68004c2d0f17,0x66004b2c0f17,0x6500492b0f17,0x6000482b1016,0x5a00442b1015,0x5700422a1015,0x52003f2b1014,0x4b00392b1013,0x4a003b2d1112,0x4200352d1111,0x4500372e1111,0x3d00312e1110,0x37002c2f110f]
  | 56 => #[0x31002830110e,0xb000a401301,0x130012411302,0x1a0019421303,0x47004147140a,0x4c004548140b,0x52004a49140c,0x58004e49140d,0x7500634b1512,0x7a00674b1513,0x80006a4b1514,0x80006a4a1514,0x85006d4a1515,0x920076451617,0x920076441617,0x920076431617,0x920076421617,0x4700403a170c,0x40003a3a170b,0x3800333a170a,0x30002c3a1709,0x2c00283b1708,0x2300203b1707,0x1800163b1706,0x7a00674d1513,0x7500634c1512,0x6f00604b1511,0x69005c4b1510,0x69005c4a1510,0x64005849150f,0x2f002c421406,0x280026421405,0x280026411405,0x210020411404,0x130013401402,0x21001f3d1306,0x2900263d1307,0x30002d3d1308,0x3700333d1309,0x3e00383d130a,0x57004c3e120e,0x5d00503e120f,0x5f00523f120f,0x6400553f1210,0x6b005a401211,0x71005e401212,0x71005e411212,0x760061411213,0x7f0064441115,0x7f0064451115,0x840066451116,0x840066461116,0x840066471116,0x8800654b1017,0x8800654c1017,0x8100604d0f16,0x8100604e0f16,0x7b005e4e0f15,0x76005c4e0f14,0x6f00564e0e13,0x6500514d0e11,0x60004f4d0e10,0x3b0035480d09,0x360031470d08]
  | 57 => #[0x2e001e300910,0x2e001c2f0811,0x3600212f0812,0x3a00232e0813,0x4100272e0814,0x3c00222e0714,0x4200252e0715,0x4500272f0715,0x4a002a2f0716,0x4d002b300716,0x51002a320617,0x53002b330617,0x4f0025340517,0x510026350517,0x530027360517,0x550028370517,0x510027370516,0x4d0021380416,0x4e0021390416,0x4b0021390415,0x4d00223a0415,0x4f00223b0415,0x4b00223b0414,0x46001a3c0314,0x43001a3c0313,0x45001b3d0313,0x44001b3e0312,0x44001b3f0311,0x40001b3f0310,0x3c0013400210,0x39001340020f,0x37001340020e,0x37001341020e,0x34001341020d,0x31001341020c,0x26000941010b,0x24000942010a,0x210009420109,0x1f0009420108,0x1c0009420107,0x190009420106,0x190009410106,0x410003,0x410002,0x32010c,0x31010d,0x2900172f0711,0x1a001033080d,0x20001534080d,0x14000c34080c,0x1c001235080c,0xd000635080b,0x1b001236090b,0x15000f37090a,0x10000a380909,0x90005390908,0x3a0907,0x3a0906,0x3b0906,0x3b0905,0x3c0a05,0x3d0a04,0x3e0a02,0x3f0a01]
  | 58 => #[0x170016400b03,0x1e001c400b04,0x230021400b05,0x290026400b06,0x2f002a400b07,0x35002f400c08,0x31002c3f0c08,0x3700313f0c09,0x3d00353f0c0a,0x3f00363e0c0b,0x45003a3e0c0c,0x47003b3d0c0d,0x4e00413d0d0e,0x4c003f3c0d0e,0x5200423c0d0f,0x5500443b0d10,0x5800453a0d11,0x5c0047390d12,0x62004b380e13,0x60004a370e13,0x66004d370e14,0x64004c360e14,0x68004d350e15,0x66004c340e15,0x69004e310f16,0x6c004f2f0f17,0x6a004d2e0f17,0x6b004f2d1017,0x69004e2c1017,0x67004c2b1017,0x5a00452a1115,0x5c00472b1115,0x5500422b1114,0x4d003c2b1113,0x4f003e2c1113,0x4800382c1112,0x3f00332e1210,0x4200352f1210,0x39002f2f120f,0x33002a30120e,0x6400584a150f,0x6f00604a1511,0x920076461617,0x69005b3b1711,0x6300573b1710,0x5b00503a170f,0x54004b3a170e,0x4e00453a170d,0x8b0070531516,0x85006d531515,0x85006d521515,0x85006d511515,0x6400584b150f,0x5e005449150e,0x52004a48140c,0x4c004547140b,0x47004146140a,0x41003c451409,0x3b0037441408,0x2f002c431406,0x3f1301,0x300033e1303,0x1400133e1304,0x30002c3d1208]
  | 59 => #[0x3600323d1209,0x3d00373d120a,0x43003c3d120b,0x4900413d120c,0x4c00433e120c,0x5100483e120d,0x6a0058401111,0x6f005b401112,0x6f005b411112,0x74005e411113,0x74005e421113,0x7a0061421114,0x7a0061431114,0x7d0061451015,0x830063451016,0x830063461016,0x830063471016,0x8600624c0f17,0x8600624d0f17,0x7e005c4e0e16,0x79005b4e0e15,0x79005b4f0e15,0x7400594f0e14,0x7400594e0e14,0x6900514e0d12,0x64004f4e0d11,0x64004f4d0d11,0x5f004c4d0d10,0x5a00494d0d0f,0x5500474c0d0e,0x4e00414b0c0d,0x49003e4b0c0c,0x49003e4a0c0c,0x44003b4a0c0b,0x3f0037490c0a,0x2f002a460b07,0x290026460b06,0x290026450b06,0x230021450b05,0x230021440b05,0x1e001c440b04,0x1e001c430b04,0x170016430b03,0x3e0a00,0x3d0a01,0x3c0a02,0x390905,0x380906,0x370907,0x360908,0x350909,0x2d001a300711,0x31001c2f0712,0x3800212f0713,0x3f00242f0714,0x39001e2f0614,0x3f00212f0615,0x4500242f0616,0x480025300616,0x41001f300516,0x4a001f350417,0x4c0020360417,0x460019370317,0x420018370316]
  | 60 => #[0x450019380316,0x47001a390316,0x430019390315,0x45001a3a0315,0x48001a3b0315,0x44001a3b0314,0x3d00123c0214,0x3b00123c0213,0x3d00123d0213,0x3c00123e0212,0x3c00133f0211,0x3000093f0111,0x2e00093f0110,0x310009400110,0x2f000940010f,0x2d000940010e,0x2d000941010e,0x2b000941010d,0x29000941010c,0x41000c,0x41000b,0x42000a,0x420009,0x420008,0x420007,0x420006,0x390107,0x34020c,0x31020e,0x30020f,0x3f0021280717,0x38001d280716,0x3b001f290716,0x310021310910,0x29001b31090f,0x2d001e32090f,0x24001832090e,0x28001c33090e,0x24001934090d,0x1f001635090c,0x1e0016360a0b,0x190012370a0a,0x14000e380a09,0xe0009390a08,0x600033a0a07,0x3b0a06,0x3c0b05,0x3c0b04,0x3d0b04,0x3d0b03,0x3e0b02,0x3f0b01,0x110011400c02,0x180017400c03,0x1e001c410c04,0x2f002b410c07,0x360031410d08,0x3b0035410d09,0x3b0035400d09,0x400039400d0a,0x46003d400d0b,0x4b0040400d0c,0x48003e3f0d0c,0x4e00413f0d0d]
  | 61 => #[0x5400473f0e0e,0x5200453e0e0e,0x5700483e0e0f,0x5d004b3e0e10,0x5b004a3d0e10,0x60004d3d0e11,0x5e004b3c0e11,0x63004e3c0e12,0x62004d3b0e12,0x6700503b0e13,0x65004e3a0e13,0x6b0053390f14,0x6f0054380f15,0x6d0053370f15,0x6c0052360f15,0x710055360f16,0x700054350f16,0x700055341016,0x6e00522f1017,0x7000552f1117,0x6f00542e1117,0x6800502e1116,0x67004e2d1116,0x60004a2d1115,0x62004d2d1215,0x5b00482d1214,0x5400432d1213,0x4c003d2d1212,0x4f003f2e1212,0x4700392e1211,0x38002f31130e,0x2f002731130d,0x33002b32130d,0x29002232130c,0x2d002633130c,0x22001c33130b,0x27002134130b,0x1a001534130a,0x3a1404,0x3b1404,0x3b1403,0x3c1402,0x3d1401,0x3e1400,0x350032461507,0x3b0038471508,0x41003d481509,0x47004249150a,0x6f00604c1511,0x81006c4d1614,0x8700704d1615,0x8700704c1615,0x8d00734c1616,0x8d00734b1616,0x8d0073441616,0x8d0073431616,0x870070421615,0x880072421715,0x880072411715,0x82006e411714,0x82006e401714,0x7b00693f1713,0x7500653f1712,0x7400643e1712]
  | 62 => #[0x6e00603e1711,0x6c005e3d1711,0x66005a3d1710,0x6000553d170f,0x5e00543c170f,0x58004f3c170e,0x52004a3c170d,0x4c00453c170c,0x45003f3c170b,0x3e00393c170a,0x3700333c1709,0x30002c3c1708,0x2700253c1707,0x1e001c3c1706,0x8b0070521516,0x58004e47140d,0x52004a47140c,0x52004a46140c,0x4c004546140b,0x47004145140a,0x41003c441409,0x3b0037431408,0x350032431407,0x400043f1302,0x1e001c3e1305,0x2600233e1306,0x2d002a3e1307,0x3400303e1308,0x33002f3e1208,0x3a00353e1209,0x40003a3e120a,0x42003c3f120a,0x4800413f120b,0x4e00453f120c,0x54004a3f120d,0x56004c40120d,0x5b005040120e,0x61005340120f,0x61005341120f,0x660057411210,0x660057421210,0x6a0058421111,0x6f005b431112,0x74005e441113,0x74005e451113,0x7a0061451114,0x7a0061461114,0x7f0064461115,0x7f0064471115,0x7d0061481015,0x830063481016,0x8300634a1016,0x8600624e0f17,0x8600624f0f17,0x810060500f16,0x7e005c500e16,0x79005b500e15,0x740059500e14,0x6f0056500e13,0x6f00564f0e13,0x6900514f0d12,0x64004f4f0d11,0x5f004c4e0d10,0x5500474d0d0e]
  | 63 => #[0x4e00414c0c0d,0x29001a32080f,0x2d001d310810,0x290018310710,0x31001d310711,0x380021310712,0x3e0025310713,0x440028310714,0x3f0022310614,0x450025310615,0x4e0021370417,0x500021380417,0x520022390417,0x4c001a3a0317,0x49001a3a0316,0x4b001a3b0316,0x4c001b3c0316,0x4a001b3c0315,0x4b001b3d0315,0x4d001b3e0315,0x4a001b3e0314,0x4100123e0214,0x4300133f0214,0x4100133f0213,0x430013400213,0x410013400212,0x410013410212,0x3e0013410211,0x330009410111,0x310009410110,0x310009420110,0x2f000942010f,0x2d000942010e,0x2b000943010d,0x29000943010c,0x43000c,0x43000b,0x43000a,0x430009,0x430008,0x430007,0x420005,0x420004,0x380107,0x30020e,0x3b00232c0814,0x31001f300811,0x350024320910,0x31002233090f,0x2c001f34090e,0x28001d35090d,0x24001a36090c,0x23001b370a0b,0x1f0018380a0a,0x1b0015390a09,0x1700123a0a08,0x13000f3b0a07,0x10000d3c0a06,0x1e001c400c04,0x240022400c05,0x2a0027400c06,0x2f002b400c07,0x360031400d08,0x32002d3f0d08]
  | 64 => #[0x3800323f0d09,0x3e00363f0d0a,0x43003a3f0d0b,0x4000383e0d0b,0x46003c3e0d0c,0x49003d3d0d0d,0x5000433d0e0e,0x5300453c0e0f,0x5700463b0e10,0x5a00483a0e11,0x5e004a390e12,0x680050370f14,0x66004f360f14,0x6a0050350f15,0x68004f340f15,0x6c00512e1017,0x6d00522d1117,0x6b00512c1117,0x63004b2b1116,0x5e00492b1215,0x5700442b1214,0x5900462c1214,0x5200412c1213,0x4a003b2c1212,0x4400372d1211,0x7b00694b1613,0x81006c4b1614,0x8700704b1615,0x8700704a1615,0x8700703f1715,0x85006f3e1715,0x80006c3e1714,0x7e006a3d1714,0x7800663d1713,0x7700653c1713,0x7100613c1712,0x6f005f3b1712,0x3400303b1709]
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
  k < 4134 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4128 : ∀ i : Fin 6, validPacked (4128+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4134) : validPacked i := by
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
  have hh := validCert_4128 ⟨i-4128,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,32,252,12⟩
def refs0 : Array ℕ := #[0x9000900080007000700060006000500050004000300030002000200010000,0x1300120011001100100010000f000f000e000e000d000d000c000c000b000a,0x1d001d001d001c001b001a0019001800170017001600150015001400140013,0x20002000200020002000200020002000200020001f001e001e001e001e001d,0x1d00220022001e001e001e0021002100200020002000200020002000200020,0x2c002b002b002a002a00290028002800270026002500240023001c001c001c,0x3600360035003500340034003300330032003200310030002f002e002d002c,0x410040003f003f003e003e003d003c003b003a003a00390039003800370037,0x4b004b004a0049004900480048004700460045004400440043004200410041,0x5500550054005300520052005100510050004f004e004e004d004d004c004c,0x5e005d005d005d005c005c005b005a005a0059005800580057005600560055,0x660065006500650064006400640063006300620061006100600060005f005e,0x6a006900690069006900690068006800680068006800670067006700660066,0x1300710014007000700070006f006f006f006e006e006d006c006b006b006a,0x7a007a00790079007800770076007500740074007300730011007200130013,0x100850085008400840083008200810080007f007e007d007c007b007b,0x940093009200910090008f008e008d008c008b008a00890088008700860000,0xa100a100a0009f009e009e009d009d009c009b009a00990098009700960095,0xa800a800a800a800a700a700a700a600a600a600a500a400a400a300a200a1,0xaf00ae00ae00ae00ad00ad00ad00ad00ac00ac00ab00ab00aa00a900a900a8,0xb800b700b600b600b600b500b400b300b300b200b200b200b100b000b000af,0xc200c100c000bf00bf00bf00be00be00bd00bc00bc00bb00ba00ba00b900b9,0xcb00cb00ca00ca00c900c900c800c800c700c700c600c500c400c400c300c2,0xd800d700d600d600d500d400d300d200d200d100d000cf00ce00cd00cc00cc,0xe000e000df00de00de00dd00dd00dc00dc00db00da00da00d900d900d800d8,0xed00ec00eb00ea00e900e800e700e600e500e400e300e300e200e200e100e1,0xf900f800f700f700f600f600f500f400f400f300f200f200f100f000ef00ee,0xfd00fd00fd00fd00fd00fd00fd00fd00fc00fc00fb00fb00fb00fa00fa00f9,0x1010100010000ff00ff00ff00fe00fe00fe00fe00fe00fe00fd00fd00fd00fd,0x10b010a01090108010801070106010501050104010401030102010201010101,0x1170117011601150114011401130113011201110110010f010e010d010c010b,0x125012501240123012201210120011f011e011d011c011b011a011901180118,0x12f012e012d012c012c012b012b012a012a0129012801280127012701260125,0x13b013a01390139013801370136013601350134013301330132013201310130,0x145014401430143014201420142014101410140013f013f013e013d013c013b,0x14f014e014e014e014d014d014c014c014b014a014901480148014701470146,0x156015501550154015401530152015201520152015101510150014f014f014f,0xed00ef00ef015b015b015a0159015801580157015701570156015601560156,0x1670166016501640163016200e501610160015f015e015d015c00eb00ed00ed,0xd80176017501740173017201710170016f016e016d016c016b016a01690168,0x18101810180017f017e017d017c017b017a0179017801780177017700d700d8,0x18d018d018c018b018a018a0189018801870187018601860185018401830182,0x194019401930192019101910191019001900190018f018f018f018e018e018d,0x19a019901990199019801980198019701970197019601960195019501950194,0x1a101a001a001a0019f019f019e019e019d019c019c019b019b019b019a019a,0x1aa01a901a801a701a701a601a501a501a501a401a401a301a201a201a101a1,0x1b301b301b201b201b101b101b001af01ae01ae01ad01ad01ac01ab01aa01aa,0x1bd01bd01bc01bb01ba01b901b901b801b701b601b601b501b401b4]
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

def localPhase1 : Phase := ⟨160,32,252,12⟩
def refs1 : Array ℕ := #[0x1c001c001bf007e0007008000060082000501be000300030085000200010000,0x1c4001300720011007300100074000f0076000e01c3000d01c2000c01c1000a,0x1c6001d001d001d001b001a001a00180018001800160016001601c501c501c4,0x20002000200020002000200020002000200020001f001f001e001e001e01c6,0x1c01c801c800220022002201c7002100210021002100210020002000200020,0x2d01d001cf01ce01cd01cd01cc01cc002801cb01cb01ca01c9002300230023,0x1da01da01d901d901d801d801d701d601d501d401d3003101d2002f01d1002d,0x410040003f003f01de01de003d003c003c003a003a01dd003901dc01db0037,0x1e301e301e201e101e101e001e0004600460045004401df0042004200410041,0x1ee01ee01ed01ec01eb01eb01ea01e901e801e801e701e701e601e501e401e4,0x1f801f801f801f701f601f501f501f401f301f201f101f101f101f001f001ef,0x6800680068006700670067006600660066006501fc01fb01fb01fa01fa01f9,0x1c901ff01ff01ff01ff01ff01fe01fe01fe01fe01fe01fd01fd01fd01fd01fd,0x1c4001401c500150015001502020017001702010201020102000200020001c9,0x7a007a00790079007800770075007502040204007302030072007201c401c4,0x100850085008400840083008200810080007f007e007d007c007b007b,0x930093009200910090008f008e008d008c008b008a00890088008700860000,0x20a020a020902090208020802070207009b0206009900990205009700950095,0x210021002100210020f020f020f020e020e020e020d020c020c020b020b020a,0x21502140214021400b000b000b000af00af00af021302120211021102110210,0x21d021c021b021b021a021a02190218021802170217021700b4021602160215,0x22802270226022502240224022302220222022102200220021f021e021e021e,0x2300230022f022f022e022e022d022d022c022c022b022b022a022a02290229,0xd800d700d600d600d400d400d300d202350234023300ce00ce023202310231,0x23800e00237016c016c016e00dd017000dc023600da00da00d900d900d800d8,0xee00ed023c00eb023b00e9023a016000e500e50163016301650165023900e1,0xf900f800f700f700f600f600f500f400f400f300f200f200f100f000ef00ee,0xfd00fd00fd00fd00fd00fd00fd00fd00fc00fc00fb00fb00fb00fa00fa00f9,0x1010100010000ff00ff00ff00fe00fe00fe00fe00fe00fe00fd00fd00fd00fd,0x10c024202420241024101080240023f023f023e023e023e023d023d01020102,0x24b024b024a0249024802480247024702460246024502450244024402430243,0x125012501240123012201220120011f011f011d011d024e011b024d024c024c,0x254025302520251025102500250024f024f0129012801280127012701260125,0x25d025d025c025c025b025b025a025a02590259025802570256025602550255,0x266026502640264026302630262026102600260025f025f025f025e025e025d,0x26a026a015001500150014f014f014f02690269026802680268026702670266,0x270026f026f026e026e026e026d026d026d026d026d026c026b026b026b026a,0xee00ef00f0015a015a0273027200f300f3027100f500f50270027002700270,0x1670166016501640163016200e501610160015f015e015d015c023c00ed00ee,0xd80176017501740173017201710170016f016e016d016c016b016a01690168,0x18102740180017e017e017d017c017b017a0179017801780177017700d700d8,0x27a027a02790279027802780188027702760276018602750184018401820182,0x28002800280027f027e027e027e027d027d027d027c027c027c027b027b027a,0x19c019c019c019b019b019b019a028302830283028202820282028202810280,0x28a0289028902880288028802870287028602850285028402840284019d019d,0x29302920292029102900290028f028e028e028d028d028c028b028b028a028a,0x29c029b029a029a029902990298029702960296029502950294029402930293,0x1bd01bd01bc008901ba01b902a001b701b7029f029f029e029d029d]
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

def localPhase2 : Phase := ⟨128,64,264,6⟩
def refs2 : Array ℕ := #[0x2aa02aa02a902a802a702a602a602a502a502a402a302a302a202a202a10000,0x2b102b102b002b0001002af000f02ae000e02ad000d02ac000c02ab000b000b,0x1c001c002300230024002401ca02b802b802b702b602b502b502b402b302b2,0x2b902b902b90021002100210021002101c701c7002200220022002201c8001c,0x2be02bd02bd02bc02bc02bc02bb02ba02ba02ba02ba02ba02ba02b902b902b9,0x2d01d001d001ce01ce01cd02c201cc01cc02c101cb01cb02c002bf02bf02bf,0x1da01da01d901d902c301d801d701d601d501d401d301d301d201d201d101d1,0x410040003f003f01de01de003d003c003c02c4003a01dd01dd01dc01db01db,0x4b004b004a0049004900480048004700460045004400440043004200410041,0x5500550054005300520052005100510050004f004e004e004d004d004c004c,0x5e005d005d02c802c702c702c602c502c50059005800580057005600560055,0x650065006500640064006400630063006300620061006100600060005f005e,0x6b02ca006902c902c902c90068006800680067006700670067006600660066,0x130071007102cb02cb02cb006f006f006f006e006e006e006b006b006b006b,0x2cf007a02ce007902cd02cd02cc0076000f0074001000100011001100120012,0x2d102d0008500850084008400830082008100800080007e007e007c01c0007b,0x940093009200910090008f008e008d008c008b008a008900880087008602d1,0x2d500a100a000a0009e009e02d4009d009c009b009a00990098020502d302d2,0x2dc02db02da02da02d902d902d902d802d802d802d700a500a502d602d602d5,0x2df02de02de00ae00ad00ad00ad00ac00ac00ac00ab02dd02dd02dd02dd02dc,0xb802e102e002e002e000b500b400b300b300b200b200b200b100b100b102df,0xc200c100c102e302e302e302e202e200bd00bc00bc00bb00ba00b900b900b9,0xcb00cb00ca00ca00c900c902e702e702e602e602e502e400c400c400c300c2,0x2ee02ed02ec02ec00d500d400d300d200d200d100d102eb02ea02e902e802e8,0x23800e002f202f102f102f002f002ef00dc023600da00da00d900d902ee02ee,0x2fa02f902f800eb023b00e9023a00e702f702f602f502f402f3016502390239,0xf900f902ff02ff02fe02fe02fd00f400f400f300f200f200f102fc02fb02fa,0xfe00fe00fd00fd00fd00fd00fd00fd00fd00fd0300030000fb00fa00fa00f9,0x1010100010003020302030203010301030100fe00fe00fe00fe00fe00fe00fe,0x30c030b030a0309010703080307030603060305030403040303010201010101,0x117011701160116031203110310030f030e0111010f010f010d010d030d030d,0x125012501240123012201210120011f011e011d011c011b011a011901180118,0x31b031a03190318031803170317031603160315031403140313012701260125,0x32503250324032403230322032103210320031f031e031e031d031d031c031c,0x32d032d032c032c032b032b032a032903280328032703270327032603260325,0x1520152015201510151015103320332033203310330032f032f032e032e032d,0x33703360336026f026f026f033503350335033403340334033403330333026c,0x340033f033e033d033c033c033b033a033a0339033903390337033703370338,0x34f034e034d034c034b034a0349034803470346034503440343034203410340,0x35f035e035d035c035b035a0359035803570356035503540353035203510350,0x36a036a0369036803680367036703660366036503640363036203610360035f,0x3740373037203720371037103700370036f036f036e036e036d036c036b036b,0x37b037b037b0280037a037a0379037803780378037703770377037603750374,0x19e037d037d037d019b019b019b019a019a019a037c037c037c037c037c037b,0x38203810381038003800288028702870287037f037f037e037e037e019e019e,0x38803870387038603860386028f028e028e0385038503840383038303820382,0x38d038d038c038c0299029902980298038b038b038a038a0389038903880388,0x1bd01bd039403940393039203920391039103900390038f038e038e]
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

def localPhase3 : Phase := ⟨128,64,270,6⟩
def refs3 : Array ℕ := #[0x2aa02aa02a902a802a702a602a602a502a502a402a302a302a202a202a10395,0x2b102b102b002b0039b039a0399039803970396000d02ac000c02ab000b000b,0x1c001c002300230024002401ca02b802b802b702b602b502b502b402b302b2,0x2b902b902b902b902b902b902b902b902ba01c7002200220022002201c8001c,0x2be02bd02bd02bc02bc02bc02bb02ba02ba02ba02ba02ba02ba02b902b902b9,0x2d01d001d001ce01ce01cd02c201cc01cc02c101cb01cb02c002bf02bf02bf,0x1da01da01d901d902c301d801d701d601d501d401d301d301d201d201d101d1,0x410040003f003f01de01de003d003c003c02c4003a01dd01dd01dc01db01db,0x4b004b004a0049004900480048004700460045004400440043004200410041,0x5500550054005300520052005100510050004f004e004e004d004d004c004c,0x5e005d005d039c005c005c005b005a005a0059005800580057005600560055,0x650065006500640064006400630063006300620061006100600060005f005e,0x6b02ca02ca039e039e039e039d039d00680067006700670067006600660066,0x130071007102cb02cb02cb006f006f006f006e006e006e006b006b006b006b,0x2cf007a02ce007902cd02cd02cc02cc03a203a103a003a0039f001100120012,0x2d102d003a603a603a503a503a403a3008100800080007e007e007c01c0007b,0x3ac03ab03aa03a903a803a7008e008d008c008b008a008900880087008602d1,0x2d503b003af03af03ae03ae03ad009d009c009b009a00990098020502d302d2,0x2dc02db02db02db03b203b203b203b102d802d802d700a500a502d602d602d5,0x2df02de02de02de03b403b403b403b303b300ac00ab02dd02dd02dd02dd02dc,0xb802e102e002e002e003b803b703b603b603b503b500b200b100b100b102df,0x3bf03be00c102e302e302e302e202e203bd03bc03bc03bb03ba03b900b900b9,0x3c403c403c303c303c203c202e702e702e602e602e502e403c103c103c003bf,0x2ee02ed02ec02ec03c903c803c703c603c603c500d102eb02ea02e902e802e8,0x3d003cf03ce02f102f102f002f002ef03cd03cc03cb03cb03ca03ca02ee02ee,0x2fa02f902f803d703d603d503d403d303d202f602f502f402f302f303d103d1,0x3dc03dc02ff02ff02fe02fe02fd03db03db03da03d903d903d802fc02fb02fa,0xfe00fe00fe00fe00fe00fe00fe00fe00fd00fd03000300030003dd03dd03dc,0x3df03de03de03020302030203010301030103010301030103010301030100fe,0x30c030b030a0309030903e303e203e103e103e0030403040303030303df03df,0x117011701160116031203110310030f030e03e703e603e603e503e503e4030d,0x3e903e903e80123012201210120011f011e011d011c011b011a011901180118,0x31b031a03ee03ed03ed03ec03ec03eb03160315031403140313031303ea03e9,0x3f303f303f2032403230322032103210320032003f103f103f003f003ef031c,0x32d032d032c032c03f803f803f703f603f503f503270327032703f403f403f3,0x3fe03fe03fe03fd03fd0151033203320332033103fc03fb03fb03fa03fa03f9,0x3370336033603360336033603ff03ff03ff0334033403340334033303330333,0x405040404030402033c033c033b033a033a0401040104010400040004000338,0x34f034e040c040b040a04090408040703470346034503440343034204060405,0x35f035e035d035c035b035a041204110410040f040e040d0353035203510350,0x41b041b041a0419036803670367036603660365041804170416041504140413,0x3740374041f041f041e041e041d0370036f036f036e036e036d036c041c041c,0x37b037b037b037b042204220421042004200378037703770377037603750374,0x19e037d037d037d042404240424042304230423037c037c037c037c037c037b,0x3820381038103800380038004260426042604250425037e037e037e019e019e,0x38803870387038603860386042a042904290428042804270383038303820382,0x38d038d038c038c042d042d042c042c042b042b038a038a0389038903880388,0x3950395042f042f042e03940393039203920391039103900390038f038e038e]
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

def localPhase4 : Phase := ⟨128,32,276,12⟩
def refs4 : Array ℕ := #[0x2aa02aa02a902a802a802a602a602a502a502a402a302a302a202a202a10395,0x2b202b104320432039b039b0399039903970397043104310430000c000b000b,0x1d001d001d001c001b001b0024043402b802b8043302b602b602b402b402b2,0x435043504350020002000200020002000200020001f001e001e001e001e001d,0x4380437043704360436043602b902b904350435043504350435043504350435,0x2c002b002b002a002a002900280028002700260025002502be043904390439,0x3600360035003500340034003300330032003200310030002f002e002d002c,0x410040003f003f003e003e003d003c003b003a003a00390039003800370037,0x43a004b004a0049004900480048004700460045004400440043004200410041,0x4440444044304420441044104400440043f043e043d043d043c043c043b043b,0x5e005d005d005d005c005c005b005a005a0448044704470446044504450444,0x44b044a044a044a0449044904490063006300620061006100600060005f005e,0x6b02ca02ca02ca02ca02ca039d039d039d039d039d044c044c044c044b044b,0x45404530452045104510451045004500450044f044f044e044d006b006b006b,0x45b045b045a045a045904590458045703a103a104560456039f045504540454,0x466046504640464046303a503a403a3046204610460045f045e045d045c045c,0x4720471047003a903a803a7046f046e046d046c046b046a0469046804670466,0x47e047e047d047c03ae03ae047b047b047a0479047804770476047504740473,0x4850485048504850484048304830482048204820481048104810480047f047e,0x48b048a048a048a0489048904890489048803b3048704870487048604860485,0x49304920491049104910490048f048e048e048d03b503b5048c048c048c048b,0x49b049a03be0499049904990498049804970496049604950494049403b903b9,0x4a404a404a304a304a204a204a104a104a004a0049f049e049d049d049c049b,0x4b004af04ae04ae04ad04ac04ab04aa04aa04a903c504a804a704a604a504a5,0x4b904b904b804b704b704b604b604b504b504b404b304b304b204b204b104b0,0x4c604c504c404c304c204c104c004bf04be04bd04bc04bc04bb04bb04ba04ba,0x4d104d104d004d004cf04cf04ce04cd04cd04cc04cb04cb04ca04c904c804c7,0x301030103010301030103010301030103010301030200ff00ff04d204d204d1,0x4d604d504d504d404d404d404d304d304d304d304d304d304d304d304d30301,0x3e404df04de04dd04dd04dc04db04da04da04d904d904d804d704d704d604d6,0x1170117011601160312031203100310030e03e704e203e604e103e504e003e4,0x3e903e903e804e804e704e604e504e404e3011d011c011b011a011901180118,0x4f004f004ef04ee04ee04ed04ed04ec04ec04eb04ea04ea04e904e903ea03e9,0x4fc04fb04fa04fa04f904f804f704f704f604f504f404f404f304f304f204f1,0x50605060505050505040504050405030503050205010501050004ff04fe04fd,0x50f050e050e050e050d050d050c050c050c050b050a05090509050805080507,0x51505140514051405140513051205120512051205110511051105100510050f,0x406040404040519051904020518051805180517051605160515051505150515,0x520051f040c040b040a040904080407051e051d051c051b051a051a04060406,0x41305290528052705260525041204110410040f040e040d0524052305220521,0x53105310530052f0419052e052d052c052b052a041804180416041604140413,0x53c053c053b053a053905390538053705360536053505340533036d0532041c,0x542054205410541054005400540053f053f053f053e053e053e053d053d053c,0x549054805480548054705470547054605460546054505450544054405440543,0x54f054e054e054e054d054d054c054c054c054b054b054a054a054a05490549,0x55905580557055605560555055405540554055305530552055105510550054f,0x561056105600560055f055f055e055e055d055d055c055c055b055a05590559,0x3950395042f042f056805680567056605660565039105640564056305620562]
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

def localPhase5 : Phase := ⟨128,32,288,12⟩
def refs5 : Array ℕ := #[0x56d056d056c056b056b056a056a0569056902a402a302a302a202a202a10395,0x2b202b104320432039b039b03990399039703970431043104300430056e056e,0x1d001d001d001c001b001b0024043402b802b8043302b602b602b402b402b2,0x435043504350435043504350435043504350435056f0436043604360436001d,0x4380437043704360436043602b902b904350435043504350435043504350435,0x2c002b002b002a002a002900280028002700260025002502be043904390439,0x3600360035003500340034003300330032003200310030002f002e002d002c,0x410040003f003f003e003e003d003c003b003a003a00390039003800370037,0x43a043a05770576057605750575057405730572057105710570004200410041,0x4440444044304420441044104400440043f043e043d043d043c043c043b043b,0x57905780578005d005c005c005b005a005a0448044704470446044504450444,0x44b044a044a044a044904490449057e057e057d057c057c057b057b057a0579,0x58105800580058005800580057f057f057f039d039d044c044c044c044b044b,0x58405830582045104510451045004500450044f044f044e044d058105810581,0x58a045b045a045a045904590458058905880588058705870586058505840584,0x466046504640464046304630593059205910590058f058e058d058c058b058b,0x47204710470059f059e059d059c059b059a0599059805970596059505940466,0x5aa047e047d047c05a905a905a805a805a705a605a505a405a305a205a105a0,0x5b005b005b005b005af0484048405ae05ae05ae05ad05ad05ad05ac05ab05aa,0x5b505b405b405b405b305b3048904890488048805b205b205b205b105b105b0,0x5bd05bc05bb05bb05bb05ba05b905b805b805b7048d048d05b605b605b605b5,0x5c605c5049a05c405c405c405c305c305c205c105c105c005bf05bf05be05be,0x5cf05cf05ce05ce05cd05cd05cc05cc05cb05cb05ca05c905c805c805c705c6,0x5db05da05d905d905d805d705d605d505d505d405d405d305d205d105d005d0,0x5e305e305e205e105e105e005e005df05df05de05dd05dd05dc05dc05db05db,0x5f005ef05ee05ed05ec05eb05ea05e905e805e705e605e605e505e505e405e4,0x10101010102010201030103010405f705f705f605f505f505f405f305f205f1,0x5f905f904d304d304d304d304d304d304d304d305f803020302010001000101,0x5fd05fc05fc05fb05fb05fb05fa05f905f905f905f905f905f905f905f905f9,0x3e404df04de04dd04dd04dc04db04da04da04d904d905ff05fe05fe05fd05fd,0x6000600011501150114031203100310030e03e704e203e604e103e504e003e4,0x60f060e060d060c060b060a0609060806070606060506040603060206010601,0x61806180617061606160615061506140614061306120612061106110610060f,0x4fd06230622062206210620061f061f061e061d061c061c061b061b061a0619,0x62d062d062c062c062b062b062b062a062a0629062806280627062606250624,0x636063506350635063406340633063306330632063106300630062f062f062e,0x63b063a063a063a063a06390638063806380638063706370637063606360636,0x64106400640063f063f063e063d063d063d063c05170517063b063b063b063b,0x64e064d064c064b064a06490648064706460645064406430642064206410641,0x65e065d065c065b065a0659065806570656065506540653065206510650064f,0x667066706660665066406630662052c052b052a0661066106600660065f065e,0x67306730672067106700670066f066e066d066d066c0535066b066a06690668,0x54305430677067706760676067606750675067506740674053e053d053d0673,0x549067c067c067c067b067b067b067a067a067a067906790678054405440543,0x550068006800680067f067f067e067e067e067d067d054a054a054a05490549,0x686068506840683068306820681068106810553055305520551055105500550,0x689068906880560055f055f055e055e055d055d055c055c055b068706860686,0x3950395042f042f056805680567068f068f068e068d068c068c068b068a068a]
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

def localPhase6 : Phase := ⟨128,32,300,12⟩
def refs6 : Array ℕ := #[0x56d056d056c056b056b056a056a056905690694069306930692069206910690,0x2b202b104320432039b039b03990399039703970431043104300430056e056e,0x438043804380439069706970025069600270027069502b602b602b402b402b2,0x435043504350435043504350435043504350435056f04360436043604360438,0x4380437043704360436043602b902b904350435043504350435043504350435,0x2c002b002b002a002a002900280028002700260025002502be043904390439,0x3600360035003500340034003300330032003200310030002f002e002d002c,0x69006910692069206930693069406980569003a003a00390039003800370037,0x43a043a05770576057605750575057405730572057105710570069906900690,0x4440444044304420441044104400440043f043e043d043d043c043c043b043b,0x57905780578057806a006a0069f069e069e069d069c069c069b069a069a0444,0x6a306a206a206a206a104490449057e057e057d057c057c057b057b057a0579,0x58105800580058005800580057f057f057f057f057f06a406a406a406a306a3,0x5840583058206aa06aa06aa06a906a906a906a806a806a706a606a506a50581,0x58a058a06b106b106b006b006af06ae06ad06ad06ac06ac06ab058505840584,0x6ba06b906b806b806b706b706b606b506b406b306b2058e058d058c058b058b,0x6c606c506c406c306c206c106c006bf06be06bd06bc06bb05960595059406ba,0x6d005aa06cf06ce06cd06cd06cc06cc06cb06ca06c906c806c705a205a105a0,0x6d506d505b005b005af05af05af06d406d406d406d306d306d306d206d106d0,0x6db06da06da06da06d906d905b305b306d806d806d706d706d706d606d606d5,0x6e306e206e106e106e106e006df06de06de06dd05b705b706dc06dc06dc06db,0x6ec06eb05c506ea06ea06ea06e906e906e806e706e706e606e506e506e406e4,0x6f606f606f506f506f406f406f306f206f106f106f006ef06ee06ee06ed06ec,0x70207010700070006ff06fe06fd06fc06fc06fb06fb06fa06f906f806f706f7,0x70b070b070a0709070907080708070707060705070407040703070307020702,0x71807170716071507140713071207110710070f070e070e070d070d070c070c,0x3df03df03030303030403040305071e071e0105071d071d071c071b071a0719,0x5fa05fa05fa05f905f905f905f905f905f905f904d404d404d404d503de03df,0x5fd05fc05fc05fb05fb05fb05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa,0x30d04df04de04dd04dd04dc04db04da04da04d904d905ff05fe05fe05fd05fd,0x7220722072107210720072001130113011201110110010f010e010d071f030d,0x730060f072f072e072d072c072b072a07290728072707260725072407230723,0x73a073a07390738073807370737073607350734073307330732073207310730,0x74707460745074407430742074107410740073f073e073e073d073d073c073b,0x7500750074f074f074e074e074e074d074d074c074b074b074a074907480747,0x75a075907580758075707570756075607560755075407530753075207520751,0x75f075e075e075e075e075d075c075c075c075c075b075b075b075a075a075a,0x765076407640763076307620761076107610760063c063c075f075f075f075f,0x77207710770076f076e076d076c076b076a0769076807670766076607650765,0x77f077e077d065b065a0659077c077b077a0779077807770776077507740773,0x78b078b078a078907880787078607850784078307820782078107810780077f,0x7950795079407930792079207910790066d066d066c066c078f078e078d078c,0x79a079a07990799079807980798079707970675067406740674079607960795,0x79d079c079c079c079b079b079b067a067a067a06790679067806780678079a,0x7a107a007a007a0079f067f067e067e067e067d067d079e079e079e079d079d,0x6860685068406830683068206810681068107a407a407a307a207a207a107a1,0x68906890688068807ab07ab07aa07aa07a907a907a807a807a707a607a50686,0x690069005700570057105680567068f068f068e068d068c068c068b068a068a]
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

def localPhase7 : Phase := ⟨160,32,276,12⟩
def refs7 : Array ℕ := #[0x7b207b207b107b002a807af02a607ae02a507ad02a302a307ac02a202a10395,0x7b902b207b8043207b7039b07b6039907b5039707b4043107b3000c01c1000b,0x1c6001d001d001d001b001b001b04340434043404330433043307ba07ba07b9,0x435043504350020002000200020002000200020001f001f001e001e001e01c6,0x43902bc02bc04370437043702ba02b902b902b902b902b90435043504350435,0x2d01d001cf01ce01cd01cd01cc01cc002801cb01cb002602bf02be02be02be,0x1da01da01d901d901d801d801d701d601d501d401d3003101d2002f01d1002d,0x410040003f003f01de01de003d003c003c003a003a01dd003901dc01db0037,0x7bb01e301e201e101e101e001e0004600460045004401df0042004200410041,0x7c607c607c507c407c307c307c207c107c007c007bf07bf07be07bd07bc07bc,0x1f801f801f801f701f601f501f501f401f301f307c907c907c907c807c807c7,0x39d039d039d044c044c044c044b00660066006501fc01fb01fb01fa01fa01f9,0x20007cc07cc07cc07cc07cc07cb07cb07cb07cb07cb07ca07ca07ca07ca07ca,0x7d3045207d207d107d107d107d007cf07cf07ce07ce07ce07cd020002000200,0x45b045b045a045a045904590589045707d507d5045607d40455045507d307d3,0x466046504640464046303a503a403a3046204610460045f045e045d045c045c,0x4710471047003a903a803a7046f046e046d046c046b046a0469046804670466,0x7da07da07d907d907d807d807d707d7047907d6047704770475047504730473,0x7e007e007e007e007df07de07de07dd07dd07dd07dc07dc07dc07db07db07da,0x3b603b503b503b5048c048c048c048b048b02df07e207e107e107e107e107e0,0x7ea07e907e807e807e707e707e607e507e507e407e307e303b703b703b703b6,0x7f607f507f407f307f207f207f107f007f007ef07ee07ee07ed07ec07eb07eb,0x7fe07fe07fd07fd07fc07fc07fb07fb07fa07fa07f907f907f807f807f707f7,0x4b004af04ae04ae04ac04ac04ab04aa08030802080104a704a7080007ff07ff,0x80904b9080808070807080604b6080504b5080404b304b304b204b204b104b0,0x81104c6081004c4080f04c2080e04c004be080d080c080c080b080b080a04ba,0x4d104d104d004d004cf04cf04ce04cd04cd04cc04cb04cb04ca04c904c804c7,0x301030103010301030103010301030103010301030200ff00ff04d204d204d1,0x4d604d504d504d404d404d404d304d304d304d304d304d304d304d304d30301,0x4e0081708170816081604dd081504db04db0814081408130812081204d704d7,0x24b024b024a024a081d081d081c081c081b081b081a081a0819081908180818,0x3e903e903e804e804e704e704e504e404e4011d011d024e011b024d024c024c,0x8210820081f081e081e03ec03ec03eb03eb04eb04ea04ea04e904e903ea03e9,0x3f303f303f203f208250825082408240823032003f1082203f003f003ef03ef,0x3f903f90829082903f803f803f703f603f503f5082808280828082708270826,0x3fe03fe03fd03fd03fd050f050f050f050e050e082a03fb03fb03fa03fa03f9,0x400082d082d082d082d0336082c082c082c082c082c082b082b082b082b03fe,0x40504040403040204020830082f082f082f082e040104010400040004000400,0x520051f040c040b040a040904080407051e051d051c051b051a083104060405,0x41305290528052705260525041204110410040f040e040d0524052305220521,0x531041b053004190419052e052d052c052b052a041804180416041604140413,0x8330833041f041f041e041e0537041d083208320535036e036d036d041c041c,0x37b037b037b0836042104210421042004200420083508350835083408340833,0x54b037d037d0424042404240423042304230423083908390839083908380837,0x3820381038103800380038004260426042604250425083a083a083a054c054c,0x38803870387083d03860386042a04290429042804280427083c083c083b0382,0x840038d038c038c042d042d042c042c042b042b083f083f083e038903880388,0x3950395042f042f0568042e0567056603920391039103900390038f038e038e]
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

def localPhase8 : Phase := ⟨160,32,288,12⟩
def refs8 : Array ℕ := #[0x845084508440843056b0842056a0841056907ad02a302a307ac02a202a10395,0x7b902b207b8043207b7039b07b6039907b5039707b4043107b304300846056e,0x1c6001d001d001d001b001b001b04340434043404330433043307ba07ba07b9,0x435043504350435043504350435043504350435056f056f04360436043601c6,0x43902bc02bc04370437043702ba02b902b902b902b902b90435043504350435,0x2d01d001cf01ce01cd01cd01cc01cc002801cb01cb002602bf02be02be02be,0x1da01da01d901d901d801d801d701d601d501d401d3003101d2002f01d1002d,0x410040003f003f01de01de003d003c003c003a003a01dd003901dc01db0037,0x7bb07bb084a0849084908480848057305730572057108470699004200410041,0x7c607c607c507c407c307c307c207c107c007c007bf07bf07be07bd07bc07bc,0x84b084b084b01f701f601f501f501f401f301f307c907c907c907c807c807c7,0x39d039d039d044c044c044c044b044b044b044a084f084e084e084d084d084c,0x7cd0851085108510851085108500850085007cb07cb07ca07ca07ca07ca07ca,0x8530582085207d107d107d107d007cf07cf07ce07ce07ce07cd07cd07cd07cd,0x58a045b045a045a045904590589058908550855058708540585058508530853,0x466046504640464046304630593059205910590058f058e058d058c058b058b,0x47104710470059f059e059d059c059b059a0599059805970596059505940466,0x85907da07d907d9085808580857085705a6085605a405a405a205a205a005a0,0x85e085e085e085e085d07df07df085c085c085c085b085b085b085a085a0859,0x48e048d048d048d05b605b6048c048b048b048b0860085f085f085f085f085e,0x86708660865086508640864086308620862086107e407e4048f048f048f048e,0x871087007f5086f086e086e086d086c086c086b086a086a0869086807ec07ec,0x879087908780878087708770876087608750875087408740873087308720872,0x5db05da05d905d905d705d705d605d5087d087c087c05d205d2087b087a087a,0x88305e3088208810881088005e0087f05df087e05dd05dd05dc05dc05db05db,0x4c705f0088905ee088805ec088705ea05e805e80886088608850885088405e4,0x10101010102010201030103010405f705f705f605f505f505f405f305f205f1,0x5f905f904d304d304d304d304d304d304d304d305f803020302010001000101,0x5fd05fc05fc05fb05fb05fb05fa05f905f905f905f905f905f905f905f905f9,0x4e0081708170816081604dd081504db04db081408140814088a088a05fe05fe,0x88b088b024902490248081d081c081c081b081b081a081a0819081908180818,0x60f060e060d060c060b060b0609060806080606088f088e0604088d088c088c,0x89508940893089208920891089108900890061306120612061106110610060f,0x8260826089d089d089c089c089b089b089a089a089908980897089708960896,0x8a608a608a508a508a408a408a308a208a108a108a008a008a0089f089f089e,0x63805120511051105110510051005100635063508a8082a082a08a708a708a6,0x8ac08ab08ab08ab08ab08ab08aa08aa08aa08aa08aa08a908a908a908a90638,0x8b2064008b1063e063e08b008af08af08af08ae08ad08ad08ac08ac08ac08ac,0x64e064d064c064b064a0649064806470646064506440643064208b3064108b2,0x65e065d065c065b065a0659065806570656065506540653065206510650064f,0x66708b406660664066406630662052c052b052a0661066106600660065f065e,0x8ba08ba08b908b908b808b8066e08b708b608b6066c08b5066a066a06680668,0x8370837083708be08bd08bd08bd08bc08bc08bc08bb08bb08350834083408ba,0x54b054b054b054a054a054a054905490549054908bf08bf08bf083908380837,0x83b08c308c308c208c208c208c108c108c108c008c0083a083a083a054c054c,0x8c908c808c808c708c608c608c508c408c4042804280427083c083c083b083b,0x8cc08cb08ca038c042d042d042c042c042b042b083f083f083e083e08c908c9,0x3950395042f042f0568042e0567068f08d0068d068d08cf08cf08ce08cd08cd]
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

def localPhase9 : Phase := ⟨160,32,300,12⟩
def refs9 : Array ℕ := #[0x845084508440843056b0842056a0841056908d20693069308d1069206910690,0x7b902b207b8043207b7039b07b6039907b5039707b4043107b304300846056e,0x8d304380438043806970697069706960696069606950433043307ba07ba07b9,0x435043504350435043504350435043504350435056f056f04360436043608d3,0x43902bc02bc04370437043702ba02b902b902b902b902b90435043504350435,0x2d01d001cf01ce01cd01cd01cc01cc002801cb01cb002602bf02be02be02be,0x1da01da01d901d901d801d801d701d601d501d401d3003101d2002f01d1002d,0x69006910692069208d408d4069406980698003a003a01dd003901dc01db0037,0x7bb07bb084a0849084908480848057305730572057108470699069906900690,0x7c607c607c507c407c307c307c207c107c007c007bf07bf07be07bd07bc07bc,0x84b084b084b08db08da08d908d908d808d708d708d608d608d608d508d507c7,0x57f057f057f06a406a4044c044b044b044b044a084f084e084e084d084d084c,0x7cd085108510851085108510850085008500850085008dc08dc08dc08dc08dc,0x8530582085208e108e108e108e008df08df08de08de08de08dd08dd08dd07cd,0x58a058a06b106b106b006b006ae06ae08e408e406ac08e308e2058508530853,0x6ba06b906b806b806b706b706b606b506b406b306b2058e058d058c058b058b,0x6c506c506c406c306c206c106c006bf06be06bd06bc06bb05960595059406ba,0x8ea085908e908e908e808e808e708e706ca08e606c806c808e505a205a005a0,0x8ee08ee085e085e085d085d085d08ed08ed08ed08ec08ec08ec08eb08eb08ea,0x5b805b705b705b706dc06dc05b605b505b505b508f008ef08ef08ef08ef08ee,0x8f708f608f508f508f408f408f308f208f208f10861086105b905b905b905b8,0x9010900087008ff08fe08fe08fd08fc08fc08fb08fa08fa08f908f808680868,0x90a090a09090909090809080907090609050905090409040903090309020902,0x70207010700070006fe06fe06fd06fc090e090d090d06f906f9090c090b090b,0x914070b0913091209120911070809100706090f070407040703070307020702,0x7190718091b091a09190714091807120710071009170917091609160915070c,0x3df03df03030303030403040305071e071e0105071d071d071c071b071a0719,0x5fa05fa05fa05f905f905f905f905f905f905f904d404d404d404d503de03df,0x5fd05fc05fc05fb05fb05fb05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa,0x71f081708170816081604dd081504db04db081408140814088a088a05fe05fe,0x91f091f091e091e091d091d02470247024602460245024502440244091c091c,0x730060f072f072e072d072d072b072a072a0728072809220726092109200920,0x929092809270926092609250925092409230734073307330732073207310730,0x93309330932093109300930092f092f092e092e092d092c092b092b092a092a,0x93b093b093a093a093909390938093709360936093509350935093409340933,0x75c075c06370637063706360636063607580758093d093d093d093c093c093b,0x94109400940094009400940093f093f093f093f093f093e093e093e093e075c,0x947076409460762076209450944094409440943094209420941094109410941,0x77207710770076f076e076d076c076b076a0769076807670766094807650947,0x77f077e077d065b065a0659077c077b077a0779077807770776077507740773,0x78b0949078a078807880787078607850784078307820782078107810780077f,0x94e094e094d094d094c094c0790094b08b608b6066c094a078e078e078c078c,0x9530953095309520951095109510950095008bc08bb08bb08bb094f094f094e,0x67d067d067d079e079e079e079d05490549054908bf08bf08bf08bf09540953,0x958095709570956095608c208c108c108c108c008c0095509550955067e067e,0x8c908c808c808c708c608c608c508c408c4095b095b095a0959095909580958,0x8cc08cb08ca08ca0961096109600960095f095f095e095e095d095d095c08c9,0x6900690057005700571042e0567068f08d0068d068d08cf08cf08ce08cd08cd]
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

def localPhase10 : Phase := ⟨128,64,312,12⟩
def refs10 : Array ℕ := #[0x56d056d056c056b0962056a056a056905690694069306930692069206910690,0x2c002c002e002e0966003009650398039703960431096404300963056e056e,0x439043902be02be0025002500260027002700280029002a002a0968002b0967,0x2b902b902b902b902b902b902b902b902ba02ba043704370437043702bc0439,0x2be02bd02bd02bc02bc02bc02bb02ba02ba02ba02ba02ba02ba02b902b902b9,0x2d01d001d001ce01ce01cd02c201cc01cc02c101cb01cb02c002bf02bf02bf,0x96b096b096a096a096901d801d701d601d501d401d301d301d201d201d101d1,0x69006910692069208d408d40694069806980970096f096e096e096d096c096c,0x43a043a05770576057605750575057405730572057105710570069906900690,0x9780978097709760975097509740974097309720971043d043c043c043b043b,0x97a05780578097906a006a0069f069e069e069d069c069c069b069a069a0978,0x6a206a206a206a106a106a1097f097f097f097e097d097d097c097c097b097a,0x6a5098309830982098209820981098109810980098006a406a406a306a306a3,0x9870986098609850985098509840984098406a806a806a806a506a506a506a5,0x990098f098e098d098c098c098b06af098a06ad0989098906ab06ab09880988,0x99a099909980998099709970996099506b406b306b309940994099309920991,0x9a609a509a409a309a209a109a0099f099e06bd06bc06bb099d099c099b099a,0x9b206d009b109b109b009b009af09ae09ad09ac09ab09aa09a908e509a809a7,0x9ba09b909b809b809b709b709b709b609b609b609b509b409b409b306d209b2,0x9c009bf09bf09bf09be09be06d909bd09bd09bd09bc09bb09bb09bb09bb09ba,0x9c809c709c609c609c609c509c409c309c309c206dd06dd09c109c109c109c0,0x9d209d109d109d009d009d009cf09cf09ce09cd09cd09cc09cb09ca09c909c9,0x9dc09dc09db09db09da09da09d909d909d809d709d609d509d409d409d309d2,0x9e809e709e609e609e509e409e309e209e209e109e109e009df09de09dd09dd,0x9f109f009ef09ee09ee09ed09ed09ec070709eb09ea09ea09e909e909e809e8,0x9ff09fe09fd071609fc09fb09fa09f909f809f709f609f509f409f409f309f2,0x4d604d604d704d704d804d803e003e103e103e20308030801070a00010909ff,0x5fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fb05fb05fb05fc05fc04d6,0x5fd05fc05fc05fb05fb05fb05fa05fa05fa05fa05fa05fa05fa05fa05fa05fa,0x9fe010a030a0309030903e303e203e103e103e004d804d804d705fe05fd05fd,0xa0a0a0a0a090a090a080a070a060a050a040a030a020a020a010a01010b010b,0x9e809e80a1609e90a150a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0b,0xa1e0a1d0a1c0a1b0a1b0a1a0a1a0a1909240a180a170a1709e609e609e709e8,0xa280a280a2709320a260a250a240a240a230a230a220a220a210a210a200a1f,0xa310a310a300a300a2f0a2f0a2e0a2d0a2c0a2b0a2a0a2a0a2a0a290a290a28,0xa360a36075c075b075b075b075a075a075a07590a350a340a340a330a320a31,0xa3b0a3a0a3a0a3a0a3a0a3a0a390a390a390a380a380a380a380a370a370a37,0xa450a440a430a420a410a410a400a3f0a3f0a3e0a3d0a3d0a3b0a3b0a3b0a3c,0x77207710a4909a909aa09ab09ac09ad09ae09af09b00a4809b10a470a460a45,0x99a099b099c0a4d0a4c0a4b0a4a099e099f09a009a109a209a309a409a50773,0x99209920a510994078807860786099509950a5009970a4f09980a4e0999099a,0xa570a570a560a560a55094c094b094b0a540a540a530a53098e0a5209900990,0xa5c0a5c0a5c09530a5b0a5b09510950095009500a5a0a5a0a5a0a590a580a57,0xa5e067d067d067d079e079e079e079d079d079d0a5d0a5d0a5d0a5d0a5d0a5c,0x958095709570956095609560a610a610a610a600a600a5f0a5f0a5f0a5e0a5e,0x95c0a660a660a650a650a650a640a630a630a620a62095a0959095909580958,0xa6708cb08ca08ca0961096109600960095f095f095e095e095d095d095c095c,0x6900690057005700a6e0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a6a0a690a680a68]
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

def localPhase11 : Phase := ⟨128,64,324,12⟩
def refs11 : Array ℕ := #[0xa6f0a6f0038056b0962056a056a056905690694069306930692069206910690,0x2c002c002e002e09660030096500320a7300330a7200340a7100350a700a70,0x439043902be02be0025002500260027002700280029002a002a0968002b0967,0x2b902b902b902b902b902b902b902b902ba02ba043704370437043702bc0439,0x2be02bd02bd02bc02bc02bc02bb02ba02ba02ba02ba02ba02ba02b902b902b9,0xa7401d001d001ce01ce01cd02c201cc01cc02c101cb01cb02c002bf02bf02bf,0x96b096b096a096a09690a7c0a7b0a7a0a790a780a770a770a760a760a750a75,0x69006910692069208d408d40694069806980970096f096e096e096d096c096c,0xa7f0a7f0a7e0a7d0a7d068e068e057405730572057105710570069906900690,0x978097809770976097509750974097409730972097109710a810a810a800a80,0x97a0a890a890a880a870a870a860a850a850a840a830a830a82069a069a0978,0x79b079b079b079c079c079c079d097f097f097e097d097d097c097c097b097a,0xa8d0a8c0a8c0a8b0a8b098209810981098109800980098009800a8a0a8a0a8a,0xa900a8f0a8f0985098509850984098409840a8e0a8e0a8e0a8d0a8d0a8d0a8d,0x78c078d078e078f098c098c098b098b07900791079207920794079407950795,0x77f07800781078107820997099609950a910786078607880788078a0949078b,0x773077407750776077707780779077a077b0a4a0a4b0a4c0a4d077d077e077f,0xa460a9207660766076807680769076a076b076c09ab09aa09a90a4907710772,0xa980a9709b909b90a960a960a960a950a950a9507630a940a940a9309b30a46,0xa9d0a9c0a9c0a9c0759075909be0a9b0a9b0a9b0a9a0a990a990a990a990a98,0xaa50aa40aa30aa30aa30aa20aa10aa00aa00a9f09c209c20a9e0a9e0a9e0a9d,0xaaf0aae0aae0aad0aad0aac0aab0aab0aaa0aa90aa90aa80aa70aa60aa609ca,0xab80ab80ab70ab70ab60ab60ab50ab50ab409d80ab30ab20ab10ab10ab00aaf,0x7300731073207320a170abd0abc073607360737073707380abb0aba0ab90ab9,0xac50ac40ac30ac20ac20ac10ac10ac007290abf072c0a140abe0abe07300730,0xad2030c0ad10ad00acf0ace0acd0acc0acb0aca0ac90ac80ac70ac70ac609f3,0x5fd05fd05fe05fe05ff05ff04d90ad50ad504da0ad403e303090ad3030a0ad2,0x5fa05fa05fa05fa05fa05fa05fa05fa05fa05fa05fb05fb05fb05fc05fc05fd,0x4d604d504d504d404d404d405f905f905f905fa05fa05fa05fa05fa05fa05fa,0x7180ad6071a071c071c03080307030603060305030403040303030304d604d6,0xade0ade0add0add0adc070e0adb070f0ada0ad90ad80ad80ad70ad707170717,0x70207020ae607030ae509ea0ae40ae307070ae207080ae107090ae00adf0adf,0xaef0aee0aed0aec0aec0aeb0aeb0aea0aea0ae906ff09e50ae80ae80ae70702,0xaf80af80af70af70af60af50af40af40af30af30af20af20af10af10af00a20,0xb000b000aff0aff0afe0afe0afd0afc0afb0afb0afa0afa0afa0af90af90af8,0xb050b050a360b040b040b040a9b0a9b0a9b09be0b030b020b020b010a330b00,0xb0a0b090b090b090b090b090b080b080b080b070b070b070b070b060b060b06,0xb130b120b110b100b0f0b0f0b0e0b0d0b0d0b0c0a3e0a3e0b0a0b0a0b0a0b0b,0x9a709a808e506c706c806c906ca06cb06cc0b1406cd0a4809b10a4709b20b13,0x99a099b099c099d06bb06bc06bd06be06bf06c006c106c206c306c406c509a6,0xb1809920a510994099406b306b306b506b50b1706b70b1606b80b1506b906ba,0xa570a570a560a560a550a550b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1a0b190b19,0xa5c0a5c0a5c0a5c0b240b240b230b220b220b220b210b210b210b200b1f0a57,0xa5e0b260b260b26097e097e097e097f097f097f0b250b250b250a5d0a5d0a5c,0xb2a0b290b290b280b280b280b270a610a610a600a600a5f0a5f0a5f0a5e0a5e,0x95c0a660a660a650a650a650a640a630a630a620a620b2c0b2b0b2b0b2a0b2a,0xa670a670b320b320b310b310b300b300b2f0b2f0b2e0b2e0b2d095d095c095c,0x6900690057005700a6e0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a6a0a690a680a68]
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

def localPhase12 : Phase := ⟨128,32,336,12⟩
def refs12 : Array ℕ := #[0xa6f0a6f00380b340b340b330b33003b003b003d003e003e003f003f00400690,0x967002c0b350b3509660966096509650a730a730a720a720a710a710a700a70,0x438043804380439069706970025069600270027069500290029096809680967,0x435043504350435043504350435043504350435056f04360436043604360438,0x4380437043704360436043602b902b904350435043504350435043504350435,0x2b102b302b302b502b502b602b702b702b801ca002400240023043904390439,0xb380b38096309630964096403960396039803980b37039a0b3602b00a7402b1,0x39502a102a2069206930693069406980569096f096f09620962056c0b390b39,0xa7f0a7f0a7e0a7d0a7d068e068e068f0b3c0b3b05680568042f0b3a03950395,0xb420b420b410b400b3f0b3f0b3e0b3e0b3d0972097109710a810a810a800a80,0xb450b440b440a890a870a870a860a850a850a840a830a830a820b430b430b42,0x67a079b079b079b079c079c079c079d079d079e0b480b480b470b470b460b45,0xa8d0a8c0a8c0a8c0a8c0a8c0b4a0b4a0b4a0b4a0b4a0b490b490b49067a067a,0xa900a8f0b510b500b500b500b4f0b4f0b4f0b4e0b4e0b4d0b4c0b4b0b4b0a8d,0x669078d078f078f0b560b56066d0b55066f066f0b540b5406720b530b520b52,0x65e065f06600660066107820783078407850662066306640665066606670667,0x64f065006510652065306540779077a077b077c0659065a065b065c065d065e,0xb580b5806420b57064406440646064606470648076d076e076f0770064d064e,0xb5e0b5e0a980a980b5d0b5d0b5d0b5c0b5c0b5c0b5b0b5b0b5b0b5a0b590b58,0x7560757075707570758075807590759075a075a0b600b600b600b5f0b5f0b5e,0xb670b660b650b650b650b640b630b620b620b610b610a9f0755075507550756,0xb700b6f0b6f0b6e0b6e0aad0b6d0b6d0b6c0b6b0b6b0b6a0b690b690b680b68,0xb790b790b780b780b770b770b760b760b750b750b740b730b720b720b710b70,0x60f06100611061106120b7f0b7e073507350b7d0b7d06160b7c0b7b0b7a0b7a,0xb830b830b820b810b810b800b80060706070609060a072c072e072e060f060f,0xb8c03e40b8b03e50b8a03e60b8901110b880b870b860b860b850b850b840b84,0x5fd05fd05fe05fe05ff05ff04d90ad50ad504da0ad40ad404dc0b8e04de0b8d,0x5f905f905f905f905f905fa05fa05fa05fa05fa05fb05fb05fb05fc05fc05fd,0x10103de03de05f805f805f804d304d304d304d305f905f905f905f905f905f9,0xb910b9005f20b8f0b8f071c023f010501050104010401030102010201010101,0xb990b990b980b980b970b970b960b960b9505e90b9405eb0b9307150b920b91,0x5db05db0ba105dc0ba005dd05de0b9f07060b9e0b9d0b9c05e10b9b0b9a0b9a,0xba60ba50ba40ba30ba305d405d405d505d50ba205d806ff07000700070105db,0xbb20bb10bb00bb00baf0bae0bad0bad0bac0bab0baa0baa0ba90ba90ba80ba7,0xbbb0bbb0bba0bba0bb90bb90bb90bb80bb80bb70bb60bb60bb50bb40bb30bb2,0x6d805b306d906d906da06da06db06db06db06dc0bc00bbf0bbf0bbe0bbd0bbc,0xbc50bc40bc40bc40bc40bc30bc20bc20bc20bc20bc10bc10bc106d806d806d8,0xbcc0bcb0bcb0bca0bca0bc90bc80bc70bc70bc60bc60bc60bc50bc50bc50bc5,0x5a005a105a205a305a405a505a605a705a80bce05a90bcd06cf06cf0bcc0bcc,0x6ba059405950596059705980599059a059b059c059d059e06c306c406c506c6,0x58b058b058c058d058e058f059005910592059304630463046406b806b906ba,0xbd40bd405860bd30bd20bd205880bd1045804580bd00bcf06b10b1b058a0b19,0xbdb0bdb0bda0bda0bd90bd90bd90bd80bd80bd70bd60bd60bd60bd50bd50bd4,0x57e0449044906a106a206a206a206a306a306a30bdd0bdd0bdc0bdc0bdc0bdb,0xbe20be10be10be10be00be00bdf0bdf0bdf0bde0bde057d057d057d057e057e,0xbeb0bea0be90be80be80be70be60be60be60be50be50be40be30be30be20be2,0xbf30bf30bf20bf20bf10bf10bf00bf00bef0bef0bee0bee0bed0bec0beb0beb,0x690069005700570057105710a6d0574057405750a6b0bf60bf60bf50bf40bf4]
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

def localPhase13 : Phase := ⟨160,32,336,12⟩
def refs13 : Array ℕ := #[0xbfd0bfd0bfc0bfb0b340bfa0b330bf9003b0bf8003e003e0bf7003f00400690,0xc0509670c040b350c0309660c0209650c010a730c000a720bff0a710bfe0a70,0x8d30438043804380697069706970696069606960695069506950c060c060c05,0x435043504350435043504350435043504350435056f056f04360436043608d3,0x43902bc02bc04370437043702ba02b902b902b902b902b90435043504350435,0xa740c0c0c0b0c0a0c090c090c080c0802b70c070c0701ca01c902be02be02be,0x96b096b096a096a0a7c0a7c0a7b0a7a0a790a780a770b370a760b360a750a74,0x39502a102a2069208d408d4069406980698096f096f096e0962096d096c0b39,0xc110c110c100c0f0c0f0c0e0c0e0b3c0b3c0b3b05680c0d0b3a0b3a03950395,0xc1d0c1d0c1c0c1b0c1a0c1a0c190c180c170c160c150c150c140c130c120c12,0xc260c260c260c250c240c230c230c220c210c210c200c200c200c1f0c1f0c1e,0xb4a098109810980098009800a8a0a8a0a8a079b0c290a5d0a5d0c280c280c27,0xc2d0c2c0c2c0c2c0c2c0c2c0c2b0c2b0c2b0c2b0c2b0c2a0c2a0c2a0c2a0c2a,0xc340b510c330c320c320c320c310c300c300c2f0c2f0c2f0c2e0c2e0c2e0c2d,0x669078d078f078f0b560b560b550b550c370c370b540c360b530b530c350c35,0x65e065f06600660066107820783078407850662066306640665066606670667,0x650065006510652065306540779077a077b077c0659065a065b065c065d065e,0xc3c0c3c0c3b0c3b0c3a0c3a0c390c3906480c38076e076e07700770064e064e,0xc430c430c420c420c410c410c410c400c400c400c3f0c3f0c3f0c3e0c3d0c3c,0xaa00a9f0a9f0a9f075507550a9e0a9d0a9d0a9d0a330a340a340a340a340c43,0xc4b0c4a0c490c490c480c480c470c460c460c450c450c440aa10aa10aa10aa0,0xc560c550c550c540c530c520c510c500c500c4f0c4e0c4e0c4d0c4c0c4c0c4c,0xc5e0c5e0c5d0c5d0c5c0c5c0c5b0c5b0c5a0c5a0c590c590c580c580c570c57,0x60f0610061106110b7f0b7f0b7e07350c620c610c610b7c0b7c0c600c5f0c5f,0xc680b830c670c660c660c650b800c6406070c63060a072c072e072e060f060f,0xb8d0b8c0c6f0b8b0c6e0b8a0c6d0c6c0b880b880c6b0c6b0c6a0c6a0c690b84,0x5fd05fd05fe05fe05ff05ff04d90ad50ad504da0ad40ad404dc0b8e04de0b8d,0x5f905f905f905f905f905fa05fa05fa05fa05fa05fb05fb05fb05fc05fc05fd,0x10103de03de05f805f805f804d304d304d304d305f905f905f905f905f905f9,0xb920c730c730c720c720c710c70023f023f023e023e023e023d023d01020102,0xc7b0c7b0c7a0c7a0c790c790c780c780c770c770c760c760c750c750c740c74,0x5db05db0ba105dc0ba00ba005de0b9f0b9f0b9e0b9e0c7e0b9c0c7d0c7c0c7c,0xc840c830c820c810c810c800c800c7f0c7f0ba205d806ff07000700070105db,0xc8d0c8d0c8c0c8c0c8b0c8b0c8a0c8a0c890c890c880c870c860c860c850c85,0xc950c950c940c940c930c930c920c910c900c900c8f0c8f0c8f0c8e0c8e0c8d,0xbc20bc20c980c980c9809bd09bd09bd06d906d90c970c970c970c960b010c95,0xc9c0c9b0c9b0c9b0c9b0c9b0c9a0c9a0c9a0c9a0c9a0c990c990c990c990bc2,0xca10bcb0ca00bc90bc90c9f0c9e0b0e0b0e0c9d0b0c0b0c0c9c0c9c0c9c0c9c,0x5a005a105a205a305a405a505a605a705a80bce05a90bcd06cf0ca20bcc0ca1,0x6ba059405950596059705980599059a059b059c059d059e06c306c406c506c6,0x58b0b18058c058e058e058f059005910592059304630463046406b806b906ba,0xca70ca70ca60ca60ca50ca50bd10ca40ca30ca30bd00b1c0b1b0b1b0b190b19,0xcab0cab0cab0caa0ca90ca90ca90ca80ca80b220b210b210b210b200b200ca7,0xbde0bde0bde097e097e097e097f097f097f097f0b250b250b250b250cac0cab,0xb2a0b290b290b280b280b280b270b270b270cae0cae0cad0cad0cad0bdf0bdf,0xcb40cb30cb30cb20cb10cb10cb00caf0caf0a620a620b2c0b2b0b2b0b2a0b2a,0xcb50a670b320b320b310b310b300b300b2f0b2f0b2e0b2e0b2d0b2d0cb40cb4,0x69006900570057005710a6e0a6d05740a6c0a6b0a6b0a6a0a6a0a690a680a68]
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

def localPhase14 : Phase := ⟨128,64,348,12⟩
def refs14 : Array ℕ := #[0xa6f0a6f00380b3400390b330b33003b003b003d003e003e003f003f00400041,0x2c002c002e002e09660030096500320a7300330a7200340a7100350a700a70,0x439043902be02be0025002500260027002700280029002a002a0968002b0967,0x2b902b902b902b902b902b902b902b902ba02ba043704370437043702bc0439,0x230cb70cb701c801c801c80cb601c701c702ba02ba02ba02ba02b902b902b9,0xa740c0c0c0c0c0a0c0a0c090cba0c080c080cb90c070c070cb801c901c901c9,0x96b096b096a096a09690a7c0a7b0a7a0a790a780a770a770a760a760a750a75,0x39502a102a202a20cc10cc102a40cc00cc00cbf0cbe0cbd0cbd0cbc0cbb096c,0xcc40cc40cc30cc20cc2068e068e068f0b3c0b3b05680568042f0b3a03950395,0xb420b420b410b400b3f0b3f0b3e0b3e0b3d0cc80cc70cc70cc60cc60cc50cc5,0xb450b440b440cd00ccf0ccf0cce0ccd0ccd0ccc0ccb0ccb0cca0cc90cc90b42,0x67b067b067b067c067c067c054905490549054a0cd20cd20cd10b470b460b45,0xb4b0cd60cd60cd50cd50cd50cd40cd40cd40cd30cd30b490b49067a067a067a,0xb520cd90cd9053e053e053e0cd80cd80cd80cd70cd70cd70b4b0b4b0b4b0b4b,0x41c0669066a066b05350535053605360537053805390539053b067206730673,0x41304140660066006610661052a052b052c052d052d041904190530041b0531,0x521052205230524040d040e0655065606570658052505260527052805290413,0x6410cda051a051a051c051c051d051e040704080649064a064b064c051f0520,0xce10ce00cdf0cdf0cde0cde0cde0cdd0cdd0cdd05190cdc0cdc0cdb0b5a0641,0x6330634063406340635063506350636063606360ce30ce20ce20ce20ce20ce1,0xcea0ce90ce80ce80ce80ce70ce60ce50ce50ce40ce40ce4050b063206320633,0xcf30cf20cf20cf10cf10cf10cf00cf00cef0cee0cee0ced0cec0ceb0ceb0ceb,0xcfd0cfd0cfc0cfb0cfa0cfa0cf90cf90cf80cf80cf70cf60cf50cf50cf40cf3,0x60e0d0304e904e904ea0d020d01061406140615061504ee0d000cff0cfe0cfe,0xd0a0d090d080d070d070d060d060d0504e30d0404e604e604e804e8060e060e,0xb8d0b8c0c6f0b8b0c6e0b8a0c6d0b890d100d0f0d0e0d0d0d0c0d0c0d0b0d0b,0x4d605fd05fe05fe05ff05ff04d90ad50ad504da0ad40ad404dc0b8e04de0b8d,0x4d304d304d304d304d304d305f905f905f905f904d404d404d404d504d504d6,0x4d101000100030203020302030103010301030103010301030104d304d304d3,0x5f00d1304c804ca04ca04cb04cc04cd05f70d120d110d1104d004d004d104d1,0xd1b0d1b0d1a0d190d180d170d160d150d1404bf04c104c105ed05ed05ef05ef,0x4b104b10d2204b20d2104b304b40d2005df0d1f05e00d1e04b70d1d0d1c0d1c,0xd290d280d270d260d260d250d250d240d240d2304ad04ad04ae05d905da04b1,0xd320d320d310d310d300d2f0d2e0d2e0d2d0d2d0d2c0d2c0d2b0d2b0d2a0d2a,0xd3a0d3a0d390d390d380d380d370d360d350d350d340d340d340d330d330d32,0xd3c0d3c0bc20bc10bc10bc106d806d806d805b30d3b08ef08ef08f00c960d3a,0xd410d400d400c9b0c9b0c9b0d3f0d3f0d3f0d3e0d3e0d3e0d3e0d3d0d3d0d3d,0xd4a0d490d480d470d460d460d450d440d440d430d430d430d410d410d410d42,0x473047404750476047704780479047a05a80bce05a90d4d047d0d4c0d4b0d4a,0x466046704680469046a046b046c046d046e059c059d059e059f047004710472,0xd520d520d51045f045f04610461059205920d5004630d4f04640d4e04650466,0xd590d590d580d580d570ca50ca40ca40ca30ca30d560d560d550d540d530d53,0xcab0cab0cab0cab0d5d0d5d0ca90ca80ca80ca80d5c0d5c0d5c0d5b0d5a0d59,0xbdf0bde0bde0bde057d057d057d057e057e057e084e084e084e084e084e0cab,0xd600d5f0d5f0d5e0d5e0b280b270b270b270cae0cae0cad0cad0cad0bdf0bdf,0xcb40cb30cb30cb10cb10cb10cb00caf0caf0d630d630d620d610d610d600d60,0xa670a670b320b320b310b310b300b300b2f0b2f0b2e0b2e0b2d0b2d0cb40cb4,0x410041004300430d670d670d660d650d650d640d640a6a0a6a0a690a680a68]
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

def localPhase15 : Phase := ⟨128,64,360,12⟩
def refs15 : Array ℕ := #[0xa6f0a6f00380b3400390b330b33003b003b003d003e003e003f003f00400041,0x2c002c002e002e09660030096500320a7300330a7200340a7100350a700a70,0x439043902be02be0025002500260027002700280029002a002a0968002b0967,0x21002100210021002102b902b902b902ba02ba043704370437043702bc0439,0x230cb70cb701c801c801c80cb601c701c701c701c701c701c7002100210021,0xa740c0c0c0c0c0a0c0a0c090cba0c080c080cb90c070c070cb801c901c901c9,0xd700d700d6f0d6f0d6e0d6d0d6c0d6b0d6a0d690d680a770a760a760a750a75,0x2a102a202a20cc10cc102a40cc00cc00cbf0cbe0cbd0cbd0cbc0cbb0cbb,0xcc40cc40cc30cc20cc20565056505660d730d7201bc01bc01bd0d7100000000,0xd7b0d7b0d7a0d790d780d780d770d770d760d750d740cc70cc60cc60cc50cc5,0xd810d800d800d7f0d7e0d7e0d7d0d7c0d7c0ccc0ccb0ccb0cca0cc90cc90d7b,0x54705470547054805480548042305490549054a0cd20cd20cd10cd10d820d81,0xd860d850d850d840d840d840d830d830cd40cd30cd30cd30cd3054605460546,0xd8a0d890d890d880d880d880d870d870d870cd70cd70cd70d860d860d860d86,0x41c0532036d0533053405340d8f0d8f0d8e0d8d0d8c0d8c0d8b053b053c053c,0x35f036004160416041804180d9203660d9103670367036803680d90041b0531,0x35003510352035303540355040f041004110412035a035b035c035d035e035f,0x4060d93034303430345034503460347034803490409040a040b040c034e034f,0xd9a0d990d990ce00d980d980d980d970d970d970d960d950d950d940cdb0406,0x50c050d050d050d050e050e050e050f050f05100d9c0d9b0d9b0d9b0d9b0d9a,0xda50da40da30da30da20da10da00d9f0d9f0d9e0d9e0d9e0d9d050b050b050c,0xdae0dad0dad0dac0dac0dac0dab0dab0daa0da90da90da80da70da60da60da6,0xdb70db70db60cfc0db50db50db40db40db30db30db20db10db00db00daf0dae,0x3e903ea0313031303140dbf0dbe0dbd0dbd0dbc04ed0dbb0dba0db90db80db8,0xd0a0d090d080dc30dc30dc20dc20dc1011e0dc00121012101230123012503e9,0xb8d0b8c0c6f0b8b0c6e0b8a0c6d0b890d100d0f0d0e0d0d0d0c0d0c0d0b0d0b,0x3df03df04d704d704d804d803e003e103e103e203e303e303090b8e04de0b8d,0x3010301030103010301030103010301030104d305f805f805f803de03de03df,0x3dc03dd03dd030000ff00ff00fe00fe00fe00fe00fe00fe00fe030103010301,0x4c60dc60dc503d803d803d903da03db04cd04ce04cf04cf0dc40dc403dc03dc,0xdcf0dcf0dce0d1a0dcd04bc0dcc04bd0dcb0dca0dc90dc90dc80dc80dc704c5,0x4b004b00dd803ca0dd703cb0dd60dd503cd0dd404b60dd30dd20dd10dd00dd0,0xddf0dde0ddd0ddc0ddc0ddb0ddb0dda0dda0dd903c903c902ec02ec04af04b0,0xde80de80de70de70de60de50de40de40de30de30de20de20de10de10de00de0,0xdf00df00def0def0dee0dee0ded0dec0deb0deb0dea0dea0dea0de90de90de8,0xd3c0d3c0d3c0df20df20df204880488048804890df1085f085f086008f00df0,0xdf70df60df60d400d400d400df50df50df50df40df40df40df40df30df30d3d,0xdfe0dfd0dfc0dfb0d460d460d450dfa0dfa0df90df90df90df70df70df70df8,0x2d202d302050098009904780479047a047b03ad03ae0e0003af0dff02d50dfe,0x2d1008600870469046a046b046c046d046e046f03a703a803a903aa03ab03ac,0x1c00d520d51045f045f0461046103a303a30e0303a50e0203a60e0102d002d1,0xd590d590d580d580d570d570e070e070e060e060e050e0502ce0e0402cf02cf,0xe0c0e0c0e0c0e0c0e0b0e0b0e0a0e090e090e090e080d5c0d5c0d5b0d5a0d59,0xe0d0bde0bde0bde057d057d057d057e057e057e084e084e084e084e084e0e0c,0xd600d5f0d5f0d5e0d5e0d5e0e100e100e100e0f0e0f0e0e0e0e0e0e0e0d0e0d,0xcb40cb30cb30cb10cb10cb10cb00caf0caf0d630d630d620d610d610d600d60,0xe140e140e130e130e120e120e110b300b2f0b2f0b2e0b2e0b2d0b2d0cb40cb4,0x410041004300430d670d670d660d650d650d640d640e170e170e160e150e15]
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

def localPhase16 : Phase := ⟨128,64,372,12⟩
def refs16 : Array ℕ := #[0xa6f0a6f00380b3400390b330b33003b003b003d003e003e003f003f00400041,0x2c002c002e002e09660030096500320a7300330a7200340a7100350a700a70,0x1c043902be02be0025002500260027002700280029002a002a0968002b0967,0x21002100210021002100210021002101c701c7002200220022002201c8001c,0x230cb70cb701c801c801c80cb601c701c701c701c701c701c7002100210021,0xe1b0e1a0e1a0e190e1902cb0e180c080c080cb90c070c070cb801c901c901c9,0xd700d700d6f0d6f0d6e0d6d0d6c0d6b0d6a0d690d680d680e1d0e1d0e1c0e1c,0x1000200020e220e2200040e210e210e200e1f0e1e0e1e0cbc0cbb0cbb,0xe250e250e240e230e2301b801b805660d730d7201bc01bc01bd0d7100000000,0xe2b0e2b0e2a0e290e280d780d770d770d760d750d740d740e270e270e260e26,0xe310e300e300d7f0d7e0d7e0d7d0d7c0d7c0e2f0e2e0e2e0e2d0e2c0e2c0e2b,0x1980198019801990548054804230423042304240e340e340e330e330e320e31,0xe390e380e380e370e370d840d830d830d830e360e360e360e360e350e350e35,0xe3d0e3c0e3c018f018f018f0e3b0e3b0e3b0e3a0e3a0e3a0e390e390e390e39,0x36b0e3e018401850186018601870187018801890d8c0d8c0d8b0d8b018d018d,0xd800d703620362036403640179017a017b017c017c017e017e0180036a0e3f,0x1680169016a016b016c016d03560357035803590172017301740175017600d8,0x3410e40015c015c015e015e015f0160016100e5034a034b034c034d01660167,0xe470e460e460e460e450e440e440e430e430e43015b0e420e420e410e410341,0xe4b0e4a0e4a0e4a03310331033103320332050f0e490e480e480e480e480e47,0xe530e520e510e510da30e500e4f0e4e0e4e0e4d0e4d0e4d0e4c0e4c0e4c014c,0xe5c0e5b0e5b0e5a0e5a0e5a0e590e590e580e570e570e560e550e540e540e54,0xe650e650e640e640e630e630e620e620e610e610e600e5f0e5e0e5e0e5d0e5c,0x12501260127012701280e6b0e6a012a012a012b012b0e690e680e670e660e66,0xd0a0d090d080dc30dc30dc20dc20dc1011e0dc0012101210123012301250125,0xad2030c0ad10ad00acf0ace0e6d0c6c0e6c0d0f0d0e0d0d0d0c0d0c0d0b0d0b,0x1010101010201020103030403050306030603070308030801070a00030a0ad2,0xfe00fe00fe00fe00fe00fe00fe00fe00fe0301030203020302010001000101,0xf900fa00fa00fb0300030000fd00fd00fd00fd00fd00fd00fd00fd00fd00fd,0x2f90e6e02fb00f100f100f200f300f400f400f500f602fe02ff02ff00f900f9,0xe760e760e750e750e740e730e720e710e700e6f00e800e800ea00ea00ec0dc7,0x2ee02ee0e7f00d90e7e00da00db0e7d00dc0e7c0e7b0e7a0e790e780e770e77,0xe860e850e840e830e830e820e820e810e810e8000d500d500d600d602ed02ee,0xe8f0e8f0e8e0e8e0e8d0e8c0e8b0e8b0e8a0e8a0e890e890e880e880e870e87,0xe970e970e960e960e950e950e940e930e920e920e910e910e910e900e900e8f,0xe9a0e9a0e9a0e990e990e9903b303b303b303b40e98085f085f086008600e97,0xdf70df60df60df60df60df60e9d0e9d0e9d0e9c0e9c0e9c0e9c0e9b0e9b0df3,0xea40dfd0dfc0dfb0ea30ea30ea20ea10ea10ea00ea00ea00e9f0e9f0e9f0e9e,0x2d202d3020500980099009a009b009c009d02d4009e0ea700a00ea60ea50ea4,0x2d10086008700880089008a008b008c008d008e008f009000910092009303ac,0x1c001c001bf007e007e008000800082008201be0084000300850e0102d002d1,0xe1c0e1c0ea80ea802af02af02ae0e070e060e060e050e0502ce0e0402cf02cf,0xe0c0e0c0e0c0e0c0e0b0e0b0e0a0e090e090e090e080e080e080e1a0ea90e1c,0xe0d0eaa0eaa0eaa00620062006200630063006301fb01fb01fb084e084e0e0c,0xd600d5f0d5f0d5e0d5e0d5e0e100e100e100e0f0e0f0e0e0e0e0e0e0e0d0e0d,0xeac0eab0eab0cb10cb10cb10cb00caf0caf0d630d630d620d610d610d600d60,0xe140e140e130e130e120e120e110e110eaf0eaf0eae0eae0ead0ead0eac0eac,0x410041004300430d670d670d660d650d650d640d640e170e170e160e150e15]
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

def localPhase17 : Phase := ⟨128,32,384,12⟩
def refs17 : Array ℕ := #[0xa6f0a6f00380b340b340b330b33003b003b003d003e003e003f003f00400041,0x967002c0b350b3509660966096509650a730a730a720a720a710a710a700a70,0x1d001d001d001c001b001b0024043402b802b8043302b602b6096809680967,0x20002000200020002000200020002000200020001f001e001e001e001e001d,0xeb10eb00eb0001e001e001e0021002100200020002000200020002000200020,0x12007100710070007000150202020200170201001900190eb30eb20eb20eb2,0xeb90eb90eb80eb80eb70eb70eb60eb60e0702ae0eb502af0ea80eb40e1b0012,0x2d102d00e0100020003000300040e2100050e1f0e1f0ebb0ebb00080eba0eba,0xebf0e250e240e230e2301b801b801b90ebe0ebd01bb01bb00870ebc02d102d1,0xe2b0e2b0e2a0e290e280e280ec50ec50ec40ec30ec20ec20ec10ec10ec00ec0,0xe310e300e300e300ecc0ecc0ecb0eca0eca0ec90ec80ec80ec70ec60ec60e2b,0x197019801980198019901990199019a019a019b0ed00ed00ecf0ecf0ece0ecd,0xed40ed30ed30ed30ed30e380ed20ed20ed20ed20ed20ed10ed10ed101970197,0xedb0eda0ed90ed80ed80ed80e3b0e3b0e3b0ed70ed70ed60ed50ed40ed40ed4,0x18301830ee20ee20ee10ee10ee00edf0ede0ede0edd0edd018c0edc0edb0edb,0x2ee02ed01770177017801780eea0ee90ee80ee70ee60ee50ee40ee301810181,0xef102380ef00eef02f10eee016e016f017001710eed00da0eec00d90eeb02ee,0xdc700ec00eb00ea00e900e900e700e702f702f602f50163016401650ef20239,0xef80ef80ef80ef80ef70ef60ef60ef50ef50ef50ef40ef40ef40e6e0ef30dc7,0x14c014d014d014d014e014e014e014e014f014f0efb0efb0efa0ef90ef90ef8,0xf020f010f000f000f000eff0efe0efd0efd0efc0efc0efc014a014a014a014b,0xf0c0f0b0f0a0f090f090f090f080f080f070f060f060f050f040f040f030f03,0xf160f160f150f150f140f140f130f120f110f110f100f0f0f0e0f0e0f0d0f0c,0x12501260127012701280e6b0e6a012a012a012b012b012c0f190f180f170f17,0xb830b830f1a06030603011c011c011e011e0120012101210123012301250125,0x718010b0f1d0a010f1c0a020acc0a030aca0f1b0b860b860b850b850b840b84,0x4d104d104d004d00d1101030104071e071e0105071d071d071c071b071a0719,0xfd00fd00fd00fd00fd00fd00fd00fd00fd00fd0300030000ff04d204d204d1,0xf80f200f200f1f0f1f0f1f0f1e00fc00fc00fc00fc00fc00fc00fc00fc00fc,0xe400e4100ef015b015b015a0159027202720339033900f600f700f700f800f8,0xf2a0f2a0f290f290f280f280f270f270f2600e60f250f240f230f220f210e40,0xd800d80f3301750f3201730f310f300f2f0f2e00dd0f2d00de0f2c0f2b0f2b,0xf380f380f3700cf00cf00d000d00f360f360f350f340f340361036100d700d8,0xf440f430f420f420f410f400f3f0f3f0f3e0f3d0f3c0f3c0f3b0f3b0f3a0f39,0xf4d0f4d0f4c0f4c0f4b0f4b0f4b0f4a0f4a0f490f480f480f470f460f450f44,0xac00ad00ad00ad00ae00ae00af00af00af00b00f510f500f500f4f0f4f0f4e,0xf570f560f560f560f560f550f540f540f540f540f530f530f5200ac00ac00ac,0xea50f5d0f5d0f5c0f5c0f5b0f5a0f5a0f5a0f590f590f590f580f570f570f57,0x95009600970f650f640f630f620f610f600f5f0f5e0ea700a000a00ea50ea5,0xf6b01bd0f6a03940f690f680f670f66008e008f00900091009200930094,0xf6d0f6d0f6c007d007e007f0080008100820083008400840085008500010000,0x12001200110eb4001000100074000f0076007601c301c30f6f01c20f6e01c1,0xf730f730f720f720f710f710f710cba0cba0e1802cb02cb02cb0f700f700012,0x630064006400640065006500650066006600660f750f750f740f740f740f73,0xf780f770f770f770f760f760e0d0e0d0e0d0eaa0eaa00620062006200630063,0xf820f810f800f7f0f7f0f7e0f7d0f7d0f7d0f7c0f7c0f7b0f7a0f7a0f790f78,0xf8a0f8a0f890f890f880f880f870f870f860f860f850f850f840f830f820f82,0x41004100430043004400440d660047004700480d640f8d0f8d0f8c0f8b0f8b]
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

def localPhase18 : Phase := ⟨160,32,384,12⟩
def refs18 : Array ℕ := #[0xbfd0bfd0bfc0bfb0b340bfa0b330bf9003b0bf8003e003e0bf7003f00400041,0xc0509670c040b350c0309660c0209650c010a730c000a720bff0a710bfe0a70,0x1c6001d001d001d001b001b001b0434043404340433043304330c060c060c05,0x20002000200020002000200020002000200020001f001f001e001e001e01c6,0xeb20f8e0f8e00220022002201c7002100210021002100210020002000200020,0xe1b0e1a0f700e1902cb02cb006f006f0202006d006d020102000eb30eb30eb3,0xf940f940f930f930f920f920f910f900f8f0d690d680eb50e1d0ea80e1c0e1b,0x2d102d00e0100020e220e2200040e210e210e1f0e1f0e1e0ebb0f960f950eba,0xf9c0f9b0f9a0f990f990f980f980ebe0ebe0ebd01bb0f970ebc0ebc02d102d1,0xfa70fa70fa60fa50fa40fa40fa30fa20fa10fa10fa00fa00f9f0f9e0f9d0f9d,0xfb00fb00fb00faf0fae0fad0fad0fac0fab0fab0faa0faa0faa0fa90fa90fa8,0xed20d830d830e360e360e360e350e350e3501980fb3037c037c0fb20fb20fb1,0xfb80fb70fb70fb70fb70fb60fb50fb50fb50fb50fb50fb40fb40fb40fb40fb4,0xfbe0ed90fbd0fbc0fbc0fbc0fbb0fba0fba0fb90fb90fb90fb80fb80fb80fb8,0x18301830ee20ee20ee10ee10edf0edf0fc00fc00edd0fbf0edc0edc0fbe0fbe,0x2ee02ed01770177017801780eea0ee90ee80ee70ee60ee50ee40ee301810181,0x23802380ef00eef02f10eee016e016f017001710eed00da0eec00d90eeb02ee,0xfc30fc20fc10fc100e800e80e6f0e6f02f60e7102f401630165016502390239,0xfc90fc90fc90fc90fc80fc70fc70fc60fc60fc60fc50fc50fc50fc40fc40fc3,0xe4e0e4d0e4d0e4d0e4c0e4c0e4c014c014c014c032e032f03fb03fb03fb0fc9,0xfd10fd00fcf0fcf0fce0fce0fcd0fcc0fcc0fcb0fcb0fcb0fca0fca0fca0efd,0xfdd0fdc0fdb0fda0fd90fd90fd80fd70fd70fd60fd50fd40fd30fd20fd20fd2,0xfe60fe60fe50fe50fe40fe40fe30fe20fe10fe10fe00fe00fdf0fdf0fde0fde,0x1250126012701270e6b0e6b0e6a012a0fea0fe90fe90f190f190fe80fe70fe7,0xc680b830feb0d070d070dc2011c0dc1011e0dc0012101210123012301250125,0x71909fe09fd0f1d0fec0f1c0acd0acc0aca0aca0c6b0c6b0c6a0c6a0c690b84,0x4d104d104d004d00d1101030104071e071e0105071d071d071c071b071a0719,0xfd00fd00fd00fd00fd00fd00fd00fd00fd00fd0300030000ff04d204d204d1,0xf80f200f200f1f0f1f0f1f0f1e00fc00fc00fc00fc00fc00fc00fc00fc00fc,0xf210fee0fee0e420e42015b0e43015901590fed0fed02710270027000f700f7,0xff60ff60ff50ff50ff40ff40ff30ff30ff20ff20ff10ff10ff00ff00fef0fef,0xd800d80f3301750f320f320f310f300f300f2e0e7c0ff90f2d0ff80ff70ff7,0xfff0ffe0ffd0ffc0ffc0ffb0ffb0ffa0ffa0f350f340f340361036100d700d8,0x1008100810071007100610061005100510041004100310021001100110001000,0x100e100e100d100d100c100c100b0e930e920e92100a100a100a100910091008,0x100f100f0f520f520f5200ac00ac00ac00ad00ad021207e107e107e207e2100e,0xe9f101210121012101210121011101110111011101110100e9b0e9b0e9b100f,0xea40f5d10180f5b0f5b101710161016101610151014101410130e9f0e9f0e9f,0x95009600970f650f640f630f620f610f600f5f0f5e0ea700a00ea60ea50ea4,0xf6b01bd0f6a03940f690f680f670f66008e008f00900091009200930094,0xf6d07b20f6c007e007e007f0080008100820083008400840085008500010000,0xe1b0e1b0ea80ea802af02af000f02ae000e000e01c3000d01c201c201c101c1,0x101c101c101c101b101a101a101a101910190e090e080e080e080e1a0e1a0e1b,0xeaa0eaa0eaa006200620062006300630063006301fb01fb01fb01fb01fc101c,0xd600d5f0d5f0d5e0d5e0d5e0e100e100e100e0f0e0f0e0e0e0e0e0e0e0d0e0d,0xeac0eab0eab10241023102310221021102110201020101f101e101e101d0d60,0x10250e140e130e130e120e120e110e110eaf0eaf0eae0eae0ead0ead0eac0eac,0x4100410043004300440d670d6600470d650d640d640e170e170e160e150e15]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((312:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((276:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((264:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((252:ℝ)*(Real.pi/768)) ((264:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((160:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((270:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((264:ℝ)*(Real.pi/768)) ((270:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((270:ℝ)*(Real.pi/768)) ((276:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((160:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((288:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
            91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((300:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
              91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
              91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((288:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((300:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
              91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
              91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((348:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((336:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((324:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((324:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((324:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((160:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((372:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((360:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
            91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((372:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((384:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((372:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase16,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
            91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((160:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
              91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
