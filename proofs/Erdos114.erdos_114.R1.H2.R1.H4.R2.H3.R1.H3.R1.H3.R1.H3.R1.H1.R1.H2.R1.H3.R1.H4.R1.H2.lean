import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
  | 0 => #[0x3f1500,0x401500,0xb000b401501,0xb000b411501,0x130013411502,0x130013421502,0x1b001a421503,0x220021421504,0x220021431504,0x290027431505,0x290027441505,0x2f002d441506,0x2f002d451506,0x350032451507,0x3b0038461508,0x42003e471609,0x48004348160a,0x4e004749160b,0x54004c4a160c,0x5900514a160d,0x5900514b160d,0x5f00554b160e,0x5f00554c160e,0x6500594c160f,0x6500594d160f,0x6a005d4d1610,0x6a005d4e1610,0x7000614e1611,0x7000614f1611,0x7600654f1612,0x760065501612,0x7b0069501613,0x7b0069511613,0x81006c511614,0x870070521615,0x8e0075521716,0x8e0075531716,0x940078531717,0x940078521717,0x940078511717,0x940078501717,0x8e0075501716,0x8e00754f1716,0x8e00754e1716,0x8800724e1715,0x8800724d1715,0x8800724c1715,0x82006e4c1714,0x82006e4b1714,0x7d006a4b1713,0x7d006a4a1713,0x7700674a1712,0x770067491712,0x710063481711,0x6c005f481710,0x6c005f471710,0x66005b46170f,0x60005646170e,0x60005645170e,0x5a005245170d,0x5a005244170d,0x54004d44170c,0x4f004843170b,0x49004343170a]
  | 1 => #[0x49004342170a,0x43003e421709,0x3c0039421708,0x3c0039411708,0x360033411707,0x30002e411706,0x290028401705,0x220021401704,0x1b001b401703,0x140013401702,0xb000b401701,0x401700,0x3f1700,0x3f1701,0x700063f1702,0x1400133f1703,0x1d001c3f1704,0x2500233f1705,0x2c002a3f1706,0x3300303f1707,0x3a00363f1708,0x40003c3f1709,0x43003e401709,0x49004340170a,0x4f004840170b,0x54004d41170c,0x5a005241170d,0x60005642170e,0x66005b42170f,0x66005b43170f,0x6c005f431710,0x6c005f441710,0x700061441611,0x760065451612,0x760065461612,0x7b0069461613,0x7b0069471613,0x81006c471614,0x81006c481614,0x870070481615,0x870070491615,0x8700704a1615,0x8d00734a1616,0x8d00734b1616,0x8d00734c1616,0x9200764c1617,0x9200764d1617,0x9200764e1617,0x9200764f1617,0x910073501517,0x910073511517,0x8b0070511516,0x85006d511515,0x85006d501515,0x80006a501514,0x7a0067501513,0x7a00674f1513,0x7500634f1512,0x6e005e4e1411,0x68005a4e1410,0x68005a4d1410,0x6300564d140f,0x5d00524c140e,0x58004e4b140d]
  | 2 => #[0x52004a4a140c,0x4c00454a140b,0x4c004549140b,0x47004149140a,0x47004148140a,0x41003c481409,0x41003c471409,0x3b0037471408,0x3b0037461408,0x340031461307,0x2e002c451306,0x280026441305,0x210020431304,0x1a0019421303,0x130012421302,0x130012411302,0xb000a411301,0xb000a401301,0x401300,0x3f1300,0x3e1300,0x3e1301,0x3d1301,0x3d1202,0x3c1202,0x3b1203,0x3b1204,0x3a1204,0x3a1205,0x391205,0x391206,0x381206,0x381207,0xe000b371208,0x170013361209,0x24001e36120a,0x1d001735110a,0x28002135110b,0x2d002634110c,0x36002d34110d,0x3b003133110e,0x43003733110f,0x4a003d331110,0x4f0040321111,0x4d003e321011,0x540043321012,0x5a0047321013,0x5c0049331013,0x62004d331014,0x690051331015,0x6a0052341015,0x6e0052340f16,0x700054350f16,0x760056350f17,0x770058360f17,0x790059370f17,0x7a005a380f17,0x790057390e17,0x7b00583a0e17,0x7c00593b0e17,0x7e005a3c0e17,0x7f005b3d0e17,0x7a00593d0e16,0x7900573e0d16]
  | 3 => #[0x7b00583f0d16,0x7600563f0d15,0x770057400d15,0x770057410d15,0x720055410d14,0x6e0053420d13,0x6b0050420c13,0x67004e420c12,0x67004e430c12,0x62004c430c11,0x5d0049430c10,0x5d0049440c10,0x580047440c0f,0x520042440b0e,0x4d003f440b0d,0x48003c440b0c,0x430039440b0b,0x3e0036440b0a,0x390032440b09,0x33002d440a08,0x33002d430a08,0x2e0029430a07,0x280025430a06,0x230020430a05,0x230020420a05,0x1d001b420a04,0x170016420a03,0x100010410a02,0x90009410901,0x90009400901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0901,0x3d0902,0x3c0902,0x3b0903,0x3b0804,0x3a0804,0x3a0805,0x390805,0x390806,0x380806,0x370807,0x370808,0x360808,0x360809,0x350709,0x35070a,0x34070a,0x34070b,0x33070b,0x33070c,0x32070c,0xa000332070d,0x31070d,0x13000931070e,0x5000130070e,0x1a000d30070f,0x2f060f,0x18000a2f0610,0xf00052e0610,0x1e000d2e0611]
  | 4 => #[0x1700092d0611,0x2300102d0612,0x1d000d2c0612,0x2800132c0613,0x2300102b0613,0x1900082b0513,0x24000e2b0514,0x1f000b2a0514,0x2800102a0515,0x24000e290515,0x2c0012290516,0x21000a290416,0x1c0008280416,0x26000c280417,0x140003280317,0x280217,0x280216,0x290216,0x2a0216,0x2a0215,0x2b0115,0x2c0115,0x2d0114,0x2e0114,0x2e0113,0x2f0113,0x300112,0x300012,0x310012,0x310011,0x320011,0x320010,0x330010,0x34000f,0x35000e,0x36000e,0x36000d,0x37000c,0x38000c,0x38000b,0x39000b,0x39000a,0x3a0009,0x3b0008,0x3c0007,0x3c0006,0x3d0005,0x3d0104,0x3e0104,0x3e0103,0x3e0102,0x3f0101,0x3f0100,0x3f0201,0x3f0202,0x3f0203,0xa00063f0204,0x11000b3f0205,0x3e0205,0x12000b3e0306,0x1800103e0307,0x17000e3d0308,0x1d00113d0309,0x17000d3c0309]
  | 5 => #[0x1e00103c030a,0x1e000f3b030b,0x2400123b030c,0x2400153a040c,0x2a00183a040d,0x26001539040d,0x2c001839040e,0x2e001838040f,0x2f0018370410,0x32001c360510,0x37001e360511,0x34001c350511,0x3a001f350512,0x37001d340512,0x39001d330513,0x36001b320513,0x3c001e320514,0x3f0022310614,0x420023300615,0x3f00212f0615,0x3d00202e0615,0x4300222e0616,0x4000212d0616,0x4300252c0716,0x4900282c0717,0x4700262b0717,0x4400252a0717,0x420023290717,0x470028290817,0x450027280817,0x3e0023280816,0x430028280916,0x45002a290916,0x3e0026290915,0x4100282a0915,0x3a00232a0914,0x41002a2b0a14,0x3900252b0a13,0x3c00272c0a13,0x3400222c0a12,0x3700252d0a12,0x2f001f2d0a11,0x3200222e0a11,0x29001b2e0a10,0x2d001f2f0a10,0x28001b2f0b0f,0x2c001f300b0f,0x220017300b0e,0x26001b310b0e,0x1b0012310b0d,0x210017320b0d,0x13000b320b0c,0x1a0012330b0c,0x60002330b0b,0x13000c340b0b,0x340b0a,0x90004350b0a,0x350c09,0x360c09,0x360c08,0x370c08,0x370c07,0x380c06,0x390c06]
  | 6 => #[0x390c05,0x3a0c05,0x3a0c04,0x3b0c04,0x3b0c03,0x3c0d02,0x3d0d02,0x3d0d01,0x3e0d01,0x3e0d00,0x3f0d00,0x400d00,0xa000a400d01,0xa000a410d01,0x110011410d02,0x110011420d02,0x190018420e03,0x1f001e420e04,0x1f001e430e04,0x250023430e05,0x250023440e05,0x2b0028440e06,0x31002d450e07,0x370032450e08,0x3c0036450e09,0x3c0036460e09,0x41003a460e0a,0x42003b460f0a,0x480040460f0b,0x480040470f0b,0x4d0043470f0c,0x520047470f0d,0x58004b470f0e,0x5d004e470f0f,0x620051470f10,0x680056471011,0x6e0059471012,0x73005c471013,0x78005e461014,0x7d0061461015,0x7d0061451015,0x7f0064451115,0x840066441116,0x840066431116,0x8a0068431117,0x8a0068421117,0x8a0068411117,0x8a0068401117,0x8a006a3f1217,0x8900693e1217,0x8800683d1217,0x8600673c1217,0x7f00643b1216,0x7e00623a1216,0x7f00653a1316,0x7a00623a1315,0x780060391315,0x77005f381315,0x71005c381314,0x6b0058381313,0x690056371313,0x630052371312,0x5c004e371311,0x540047361310]
  | 7 => #[0x550049361410,0x4f004436140f,0x48003e36140e,0x43003b37140d,0x3c003437140c,0x34002d37140b,0x2f002938140a,0x250021381409,0x20001d391408,0x130010391407,0xa00083a1406,0x3a1505,0x3b1505,0x3b1504,0x3c1504,0x3c1503,0x3c1502,0x3d1502,0x3d1501,0x3e1501,0x3e1500,0x290027441605,0x2f002d451606,0x360033461607,0x3c0038461608,0x3c0038471608,0x42003e481609,0x48004349160a,0x4e00474a160b,0x54004c4b160c,0x5900514c160d,0x5f00554d160e,0x6a005d4f1610,0x700061501611,0x760065511612,0x7b0069521613,0x81006c521614,0x82006e531714,0x880072531715,0x880072541715,0x8e0075541716,0x940078551717,0x940078541717,0x8e0075511716,0x880072501715,0x8800724f1715,0x82006e4e1714,0x82006e4d1714,0x7d006a4d1713,0x7d006a4c1713,0x7700674c1712,0x7700674b1712,0x7100634a1711,0x6c005f491710,0x66005b48170f,0x60005647170e,0x5a005246170d,0x54004d46170c,0x54004d45170c,0x4f004845170b,0x4f004844170b,0x49004344170a,0x43003e431709,0x3c0039431708]
  | 8 => #[0x360033421707,0x30002e421706,0x290028411705,0x220021411704,0x5a005242170d,0x5f005542160e,0x65005942160f,0x65005943160f,0x6a005d431610,0x6a005d441610,0x700061451611,0x9100734f1517,0x85006d521515,0x80006a511514,0x790065511413,0x790065501413,0x730062501412,0x6e005e4f1411,0x68005a4f1410,0x6300564e140f,0x5d00524d140e,0x58004e4c140d,0x52004a4b140c,0x46004049130a,0x40003b481309,0x3a0036471308,0x2e002c461306,0x280026451305,0x210020441304,0x1a0019431303,0x401200,0x3f1200,0x3e1200,0x3e1201,0x3d1201,0x381107,0x150012381108,0xb0008371108,0x1c0018371109,0x150011361109,0x22001d36110a,0x31002935110c,0x3e003434110e,0x41003533100f,0x48003b331010,0x4f0040331011,0x560044331012,0x60004a330f14,0x66004e330f15,0x68004f340f15,0x760055370e17,0x780056380e17,0x7a00563b0d17,0x7b00573c0d17,0x7d00583d0d17,0x7800563d0d16,0x750053400c15,0x750053410c15,0x700052410c14,0x600049430b11,0x5b0047440b10,0x570044440b0f,0x420037440a0b,0x3d0034440a0a]
  | 9 => #[0x380030440a09,0x22001f420905,0x1c001a420904,0x160015420903,0x10000f410902,0x3f0800,0x3e0801,0x3d0801,0x3d0802,0x3c0802,0x3c0803,0x390706,0x380706,0x380707,0x370708,0x360709,0x32060c,0x32060d,0x31060d,0x6000131060e,0x30060e,0x11000630060f,0x800012d0511,0x1a00092d0512,0x1200052c0512,0x1f000c2c0513,0x1d00082a0415,0x170005290415,0x280316,0x290217,0x290116,0x2a0116,0x2b0116,0x2d0115,0x2e0014,0x2f0013,0x340010,0x35000f,0x37000d,0x3a000a,0x3b0108,0x3c0107,0x3c0106,0x3d0105,0x3f0200,0x400200,0x70006400201,0xc000a400202,0xd000c400302,0x12000f400303,0xd000a3f0304,0x14000f3f0305,0x1900123f0306,0x1e00143f0307,0x1e00133e0308,0x2300153e0309,0x26001a3e0409,0x2b001c3e040a,0x2700193d040a,0x2c001b3d040b,0x2d001b3c040c,0x31001d3c040d,0x2e001a3b040d,0x3700223b050e]
  | 10 => #[0x3900223a050f,0x3b0022390510,0x380020380510,0x3d0022380511,0x3f0022370512,0x440028370612,0x410026360612,0x460028360613,0x440027350613,0x460027340614,0x440026330614,0x490028330615,0x470026320615,0x4c002c320715,0x4a002a310715,0x4f002d310716,0x4d002b300716,0x4a002a2f0716,0x50002c2f0717,0x4e002b2e0717,0x4c00292d0717,0x51002f2d0817,0x4e002d2c0817,0x4c002c2b0817,0x4a002a2a0817,0x4e002f2a0917,0x48002c2a0916,0x45002c2a0a15,0x3e00282a0a14,0x3b00292d0b12,0x3200232d0b11,0x3600262e0b11,0x2d001f2e0b10,0x3100222f0b10,0x170010320c0c,0x1e0016330c0c,0xe0008330c0b,0x170010340c0b,0x340c0a,0xf0009350c0a,0x390d06,0x390d05,0x3a0d05,0x3a0d04,0x3b0d04,0x3b0d03,0x3f0e00,0x400e00,0xa000a410e01,0x120011410e02,0x120011420e02,0x2b0028450e06,0x32002e450f07,0x370033460f08,0x3d0037460f09,0x3d0037470f09,0x42003b470f0a,0x480040480f0b,0x4d0043480f0c,0x520047480f0d,0x520047490f0d,0x58004b490f0e,0x59004c49100e,0x5e005049100f]
  | 11 => #[0x630053491010,0x680056491011,0x6e0059491012,0x73005c491013,0x78005e491014,0x7a0061491114,0x7a0061481114,0x7f0064481115,0x7f0064471115,0x840066471116,0x840066461116,0x8a0068461117,0x8a0068451117,0x8c006b451217,0x8c006b441217,0x8c006b431217,0x8c006b421217,0x8c006b411217,0x8c006b401217,0x8c006d3f1317,0x8500693e1316,0x8400683d1316,0x7e00653d1315,0x7d00643c1315,0x7b00633b1315,0x7500603b1314,0x74005e3a1314,0x6e005b3a1313,0x680057391412,0x620053391411,0x5b004e391410,0x53004838140f,0x4c004338140e,0x46003d38140d,0x3e003738140c,0x41003a39140c,0x3a003439140b,0x32002d39140a,0x2a0025391409,0x2b0027391509,0x2600223a1508,0x1c00193a1507,0xc000a3a1506,0x1600143b1506,0x6500594e160f,0x710063491711,0x30002e401706,0x360033401707,0x3c0039401708,0x43003e411709,0x49004341170a,0x4f004842170b,0x54004d42170c,0x54004d43170c,0x5a005243170d,0x60005644170e,0x5f005544160e,0x65005944160f,0x65005945160f,0x6a005d451610,0x6a005d461610,0x700061461611,0x700061471611,0x760065471612]
  | 12 => #[0x760065481612,0x7b0069481613,0x7b0069491613,0x81006c4a1614,0x8700704b1615,0x8700704c1615,0x8700704d1615,0x8d00734d1616,0x8d00734e1616,0x920076501617,0x910073521517,0x910073531517,0x8b0070531516,0x85006d531515,0x80006a521514,0x730062511412,0x6e005e501411,0x3c1203,0xe000b391107,0x27002137110a,0x2c002536110b,0x35002d36110c,0x39003035110d,0x41003635110e,0x46003a35100f,0x4d003f351010,0x540044351011,0x5a0048351012,0x60004c351013,0x660050351014,0x66004f360f14,0x6c0052360f15,0x6d0053370f15,0x730056370f16,0x750057380f16,0x7c005b390f17,0x81005c3e0e17,0x8000593f0d17,0x81005a400d17,0x7c0059400d16,0x7c0059410d16,0x7c0059420d16,0x770057420d15,0x770057430d15,0x750053430c15,0x700052440c14,0x6b0050440c13,0x6b0050450c13,0x67004e450c12,0x62004c450c11,0x600049450b11,0x5b0047460b10,0x570044460b0f,0x520042460b0e,0x4d003f460b0d,0x48003c460b0c,0x420037460a0b,0x420037450a0b,0x3d0034450a0a,0x380030450a09,0x33002d450a08,0x2e0029440a07,0x280025440a06,0x22001f430905]
  | 13 => #[0x1c001a430904,0x10000f420902,0x3e0800,0x370707,0x360708,0x2a0217,0x2c0116,0x2e0115,0x2f0114,0x2f0014,0x300014,0x300013,0x310013,0x320012,0x330012,0x330011,0x340011,0x350010,0x36000f,0x37000e,0x38000d,0x39000c,0x3a000b,0x3b000a,0x3b0009,0x3c0009,0x3c0008,0x3c0108,0x3d0107,0x3d0106,0x3e0105,0x3f0102,0x3f0302,0x3f0303,0x800043e0305,0x1c00123c0409,0x2200153c040a,0x2300153b040b,0x2900183b040c,0x30001d39050e,0x33001e38050f,0x35001e370510,0x3c0023340612,0x3f0023330613,0x420024320614,0x450025310615,0x4500272f0715,0x4800282e0716,0x4600272d0716,0x4c002e290917,0x4a002c280917,0x43002a290a15,0xa000a400e01,0x370033450f08,0x59004c47100e,0x5e005047100f,0x5e005048100f,0x630053481010,0x630053471010,0x7a0061461114,0x7f0064461115,0x88006a3c1317,0x8100663b1316,0x640054371412]
  | 14 => #[0x5e004f371411,0x57004b371410,0x51004637140f,0x4a004037140e,0x260022381509,0x21001e391508,0x140012391507,0x130013411602,0x130013421602,0x1b001a421603,0x220021431604,0x770067511712,0x7d006a511713,0x7d006a521713,0x82006e521714,0x4e004740160b,0x54004c41160c,0x59005141160d,0x59005142160d,0x9100734c1517,0x9100734d1517,0x9100734e1517,0x84006b511415,0x7e0068511414,0x57004d4c130d,0x5100494b130c,0x4b00444a130b,0x21001f431204,0x1a0019431203,0x130012421202,0xa000a411201,0x3b1104,0x3a1104,0x3a1105,0x391105,0x391106,0x381106,0x2f002835100c,0x2c002434100c,0x34002b34100d,0x3c003234100e,0x39002f33100e,0x540042330f12,0x5a0046330f13,0x6d0050350e16,0x750054360e17,0x770054390d17,0x7800553a0d17,0x7700533e0c16,0x7800543f0c16,0x7300523f0c15,0x69004c420b13,0x65004a430b12,0x50003f440a0e,0x4b003d440a0d,0x47003a440a0c,0x32002b440908,0x2d0027430907,0x270023430906,0x10000f410802,0x90009410801,0x90009400801,0x400800,0x3c0702]
  | 15 => #[0x3c0703,0x3b0704,0x3a0705,0x350609,0x35060a,0x34060a,0x34060b,0x33060b,0x33060c,0x30050f,0x2f050f,0xb00022f0510,0x2e0510,0x1400062e0511,0x1100042c0413,0x2b0413,0x1800062b0414,0xf00032a0414,0x290315,0xe0001290316,0x280117,0x290117,0x2b0015,0x2c0015,0x2d0015,0x2d0014,0x39010b,0x39010a,0x3a010a,0x3a0109,0x3d0205,0x3d0204,0x3e0204,0x3e0203,0x3e0202,0x3f0300,0x400300,0x70007400301,0x1c00153f0406,0x2100183f0407,0x2100173e0408,0x2f00203d050b,0x3000203c050c,0x3500223c050d,0x3200203b050d,0x3f0027390610,0x3c0025380610,0x410028380611,0x4b002d340714,0x49002b330714,0x4e002d330715,0x4f002f2f0816,0x5500322f0817,0x5300302e0817,0x5300332c0917,0x5100312b0917,0x4c00312a0a16,0x44002e2b0b14,0x3d00292b0b13,0x3f002b2c0b13,0x3800262c0b12,0x2b001f2f0c0f,0x2f0022300c0f,0x25001a300c0e]
  | 16 => #[0x29001e310c0e,0x1f0015310c0d,0x24001a320c0d,0x350d09,0x70003360d09,0x360d08,0x370d08,0x370d07,0x380d06,0x3c0e02,0x3d0e02,0x3d0e01,0x3e0e01,0x3e0e00,0x20001e430f04,0x260024440f05,0x2c0029450f06,0x49004148100b,0x4e004548100c,0x54004948100d,0x54004949100d,0x6f005b491112,0x74005e491113,0x860069471216,0x860069461216,0x8c006b461217,0x8d006e411317,0x8d006e401317,0x7700623b1414,0x7500603a1414,0x6f005d3a1413,0x42003b39150c,0x3b003539150b,0x33002e39150a,0x4e004742160b,0x54004c42160c,0x54004c43160c,0x59005143160d,0x84006b521415,0x7e0068521414,0x130012411202,0xa000a401201,0x33002b36100c,0x38002f35100d,0x3f003535100e,0x580046350f12,0x5e004a350f13,0x64004d350f14,0x720054380e16,0x7e00583e0d17,0x7a0055410c16,0x7a0055420c16,0x750053420c15,0x69004c440b13,0x69004c450b13,0x65004a450b12,0x50003f460a0e,0x4b003d460a0d,0x47003a460a0c,0x32002b450908,0x2d0027440907,0x270023440906,0x3a0704,0x390705]
  | 17 => #[0x2a0117,0x2e0015,0x3a010b,0x3b010a,0x3b0109,0x3c0109,0x3f0301,0x15000f3e0406,0x1b00143e0407,0x1b00123d0408,0x2100163d0409,0x27001a3b050b,0x2d001d3b050c,0x29001a3a050c,0x2e001d3a050d,0x2b001a39050d,0x390023370610,0x360021360610,0x3c0024360611,0x390022350611,0x3e0024350612,0x46002a320714,0x440028310714,0x470029300715,0x4b002c2d0816,0x47002d280a16,0x4a002f290a16,0x260024430f05,0x2c0029440f06,0x49004147100b,0x4e004547100c,0x54004947100d,0x6f005b471112,0x74005e471113,0x860069441216,0x860069431216,0x8b006c3e1317,0x89006b3d1317,0x72005e381414,0x6c005a381413,0x6a0058371413,0x3d003637150c,0x35002f37150b,0x30002b38150a,0x3f1600,0x401600,0xb000b401601,0xb000b411601,0x6c005f4e1710,0x6c005f4f1710,0x7100634f1711,0x710063501711,0x770067501712,0x3900353f1608,0x3f003b3f1609,0x42003e401609,0x48004340160a,0x85006d4a1515,0x8b00704b1516,0x8b00704c1516,0x8a006e511416,0x6700594e1310,0x6200554e130f,0x6200554d130f]
  | 18 => #[0x5c00514d130e,0x340030461207,0x2e002b461206,0x2e002b451206,0x270025451205,0x270025441205,0x21001f441204,0x3e1100,0x3e1101,0x3d1101,0x3d1102,0x3c1102,0x3b1103,0x1a0016371009,0x13000e361009,0x20001b36100a,0x26002035100b,0x460038330f10,0x4d003d330f11,0x64004b330e15,0x66004c340e15,0x6c004f340e16,0x740052370d17,0x750053380d17,0x7700523b0c17,0x7900533c0c17,0x7a00533d0c17,0x7500523d0c16,0x73004f400b15,0x73004f410b15,0x6e004e410b14,0x5e0045430a11,0x590043440a10,0x550041440a0f,0x40003544090b,0x3c003244090a,0x37002f440909,0x21001e430805,0x21001e420805,0x1c001a420804,0x160015420803,0x3f0700,0x3e0701,0x3d0701,0x3d0702,0x390606,0x380606,0x380607,0x370608,0x360609,0x33050c,0x32050c,0x32050d,0x31050d,0x31050e,0x30050e,0x2e0410,0x2e0411,0x2d0411,0x800012d0412,0x2c0412,0x2b0314,0x2a0314,0x2a0315]
  | 19 => #[0x290017,0x290016,0x2a0016,0x2b0016,0x36010e,0x36010d,0x37010d,0x37010c,0x38010c,0x38010b,0x3b0208,0x3c0207,0x3c0206,0x3e0303,0x3e0302,0xe000d400402,0x130011400403,0xf000c3f0404,0x1600123f0405,0x23001b3e0508,0x29001e3e0509,0x2e00203e050a,0x2a001d3d050a,0x3800273c060d,0x3500243b060d,0x3a00273b060e,0x3d00273a060f,0x48002d370712,0x45002b360712,0x4a002e360713,0x48002c350713,0x500031320815,0x4e0030310815,0x530032310816,0x510031300816,0x5500342d0917,0x5300342a0a17,0x4900312a0b15,0x42002c2a0b14,0x3e002c2d0c12,0x3600262d0c11,0x3900292e0c11,0x3000232e0c10,0x3400262f0c10,0x1b0013320d0c,0x210019330d0c,0x12000c330d0b,0x1a0013340d0b,0x30000340d0a,0x13000d350d0a,0x390e06,0x390e05,0x3a0e05,0x3a0e04,0x3b0e04,0x3b0e03,0x400f00,0xa000a410f01,0x120011410f02,0x120011420f02,0x190018420f03,0x380034461008,0x3e0038461009,0x3e0038471009]
  | 20 => #[0x43003d47100a,0x650055491110,0x6a0058491111,0x810066481215,0x810066471215,0x8d006e441317,0x8d006e431317,0x8d006e421317,0x85006b3d1416,0x8000683d1415,0x7e00673c1415,0x7d00653b1415,0x54004938150f,0x4e004438150e,0x47003e38150d,0x40003838150c,0x220021411604,0x220021401604,0x1b001a401603,0x130013401602,0x3f1601,0x600063f1602,0x1400133f1603,0x1d001c3f1604,0x2400233f1605,0x2c00293f1606,0x3200303f1607,0x6f0060441511,0x6f0060451511,0x750063451512,0x750063461512,0x7a0067461513,0x7a0067471513,0x80006a471514,0x80006a481514,0x85006d491515,0x8f00714e1417,0x8f00714f1417,0x8f0071501417,0x8f0071511417,0x820069511315,0x7d0066511314,0x770063511313,0x770063501313,0x720060501312,0x6d005c4f1311,0x6700594f1310,0x6100534d120f,0x5b00504d120e,0x56004c4c120d,0x5000484b120c,0x4b00434a120b,0x45003f49120a,0x3f003a481209,0x3a0035471208,0x270025451105,0x270025441105,0x20001f441104,0x20001f431104,0x1a0019431103,0x120012421102,0xa000a411101,0x401100,0x3f1100]
  | 21 => #[0x3d1002,0x3c1002,0x3b1003,0x3b1004,0x3a1004,0x3a1005,0x391005,0x391006,0x381006,0x381007,0x140010381008,0x70004371008,0x1f0019360f0a,0x24001e350f0b,0x2e0026350f0c,0x2a0022340f0c,0x330029340f0d,0x3b0030340f0e,0x38002d330f0e,0x3f0033330f0f,0x440036330e10,0x4b003b330e11,0x52003f330e12,0x580043330e13,0x5e0047330e14,0x640049340d15,0x69004c340d16,0x6b004d350d16,0x720051360d17,0x71004e370c17,0x73004f380c17,0x740050390c17,0x7600513a0c17,0x74004d3b0b17,0x76004e3c0b17,0x77004f3d0b17,0x73004e3d0b16,0x74004f3e0b16,0x76004f3f0b16,0x71004e3f0b15,0x70004a400a15,0x70004a410a15,0x6b0049410a14,0x670048420a13,0x620047430a12,0x5c0041430911,0x57003f440910,0x53003e44090f,0x4e003c44090e,0x4a003a44090d,0x45003744090c,0x43003444080c,0x3f003244080b,0x3a002f44080a,0x35002d440809,0x310029440808,0x2c0026430807,0x250021430706,0x20001d430705,0x20001d420705,0x1b0019420704,0x150014420703,0xf000f410702,0x90008410701]
  | 22 => #[0x90008400701,0x400700,0x3f0600,0x3e0601,0x3d0601,0x3d0602,0x3c0602,0x3c0603,0x3b0604,0x3b0504,0x3a0505,0x390506,0x380506,0x380507,0x370508,0x360509,0x350509,0x35050a,0x34050a,0x34040b,0x33040b,0x33040c,0x32040c,0x32040d,0x31040d,0x31040e,0x30040e,0x30040f,0x2f030f,0x2f0310,0x2e0310,0x2e0311,0x2d0311,0x2d0312,0x2c0312,0x2c0313,0x2b0313,0x2b0214,0x2a0214,0x290215,0x280116,0x280017,0x330110,0x340110,0x34010f,0x35010f,0x35010e,0x38020b,0x39020b,0x39020a,0x3a020a,0x3a0209,0x3c0306,0x3d0305,0x3d0304,0x3e0304,0x3f0400,0x400400,0x80007400401,0x11000e3f0504,0x1800143f0505,0x1e00183f0506,0x23001c3f0507,0x3200243d060b]
  | 23 => #[0x3300243c060c,0x40002c3a070f,0x42002c390710,0x40002a380710,0x45002d380711,0x4f0032340814,0x4d0030330814,0x520033330815,0x550036300916,0x5300342f0916,0x5900372f0917,0x5700352e0917,0x5700372c0a17,0x5500362b0a17,0x5000352a0b16,0x4800322b0c14,0x40002d2b0c13,0x43002f2c0c13,0x3b002a2c0c12,0x2e00222f0d0f,0x310025300d0f,0x28001e300d0e,0x2c0021310d0e,0x220019310d0d,0x27001d320d0d,0x350e09,0xc0008360e09,0x360e08,0x370e08,0x370e07,0x380e06,0x3e0f01,0x3e0f00,0x3f0f00,0x260024441005,0x2c002a451006,0x32002f451007,0x55004a48110d,0x55004a49110d,0x5a004e49110e,0x5f005249110f,0x760061491213,0x7b0064491214,0x7b0064481214,0x8d006e451317,0x87006c3e1416,0x5d0050391510,0x3d1602,0x3e1601,0x3c0038401608,0x42003e411609,0x48004341160a,0x85006d4d1515,0x8b00704d1516,0x8b00704e1516,0x8a006e531416,0x84006b531415,0x3c1103,0x25002037100a,0x2a002436100b,0x4b003d350f10,0x520041350f11,0x69004f360e15,0x6b0050370e15]
  | 24 => #[0x710053370e16,0x7d00553f0c17,0x7e0056400c17,0x7a0055400c16,0x73004f430b15,0x6e004e440b14,0x5e0045450a11,0x590043460a10,0x550041460a0f,0x40003546090b,0x40003545090b,0x3c003245090a,0x37002f450909,0x1c001a430804,0x10000f420802,0x3e0700,0x370607,0x360608,0x2a0017,0x2c0016,0x37010e,0x38010d,0x39010c,0x3c0208,0x800023d0207,0x3d0206,0x3f0402,0x500043f0403,0xc00093e0405,0x1e00163d0508,0x24001a3d0509,0x1f00163c0509,0x25001a3c050a,0x3200223a060d,0x2e001f39060d,0x34002239060e,0x37002338060f,0x43002a350712,0x400028340712,0x430029330713,0x49002c2f0815,0x4d002e2e0816,0x500032290a17,0x4e0031280a17,0x46002f290b15,0xa000a400f01,0x380034451008,0x43003d46100a,0x650055481110,0x650055471110,0x6a0058471111,0x810066461215,0x810066451215,0x8100673a1416,0x7b00643a1415,0x7a0063391415,0x780061381415,0x52004737150f,0x4b004237150e,0x44003c37150d,0x3e1600,0x290027401605,0x2f002d401606,0x360033401607]
  | 25 => #[0x6f0060461511,0x6f0060471511,0x750063471512,0x750063481512,0x7a0067481513,0x7a0067491513,0x80006a4a1514,0x85006d4b1515,0x85006d4c1515,0x8f0071521417,0x8f0071531417,0x820069521315,0x7d0066521314,0x720060511312,0x6d005c501311,0x6100534e120f,0x120012411102,0xa000a401101,0x3c1003,0xb0008391007,0x24001e370f0a,0x290022360f0b,0x310029360f0c,0x36002d350f0d,0x3e0033350f0e,0x450038350f0f,0x49003b350e10,0x50003f350e11,0x560043350e12,0x5c0047350e13,0x62004a350e14,0x64004c360e14,0x67004b360d15,0x69004d370d15,0x6e004f370d16,0x700050380d16,0x7c00543e0c17,0x7a00503f0b17,0x7c0051400b17,0x770050400b16,0x770050410b16,0x770050420b16,0x73004f420b15,0x70004a430a15,0x6b0049440a14,0x670048440a13,0x670048450a13,0x620047450a12,0x5c0041450911,0x57003f460910,0x53003e46090f,0x4e003c46090e,0x4a003a46090d,0x45003746090c,0x43003446080c,0x3f003246080b,0x3f003245080b,0x3a002f45080a,0x35002d450809,0x310029450808,0x2c0026440807,0x250021440706,0x1b0019430704,0xf000f420702]
  | 26 => #[0x3e0600,0x3a0504,0x390505,0x370507,0x360508,0x350110,0x36010f,0xe00043a020b,0xf00053b020a,0x3b0209,0x1000063c0209,0x3d0306,0x3f0401,0xf000c3e0505,0x1700123e0506,0x1e00173e0507,0x2a001e3b060b,0x3000213b060c,0x2c001e3a060c,0x3a002738070f,0x3d0028370710,0x3a0026360710,0x400029360711,0x3d0027350711,0x4a002f320814,0x48002d310814,0x4c002e300815,0x4f00312d0916,0x4b0031280b16,0x4e0033290b16,0x260024431005,0x2c002a441006,0x55004a47110d,0x5a004e47110e,0x5f005247110f,0x5f005248110f,0x760061471213,0x7b0064461214,0x8300693b1416,0x57004a361510,0x3d1601,0x5a00524c170d,0x6000564c170e,0x6000564d170e,0x66005b4d170f,0x4e004744160b,0x48004344160a,0x42003e431609,0x3c0038431608,0x3c0038421608,0x360033421607,0x2f002d421606,0x2f002d411606,0x290027411605,0x4d004640150b,0x53004b41150c,0x59004f41150d,0x59004f42150d,0x5e005442150e,0x64005842150f,0x64005843150f,0x69005c431510,0x69005c441510,0x84006b4a1415]
  | 27 => #[0x8a006e4b1416,0x8a006e4c1416,0x8f00714c1417,0x8f00714d1417,0x8d006e511317,0x88006c511316,0x760061511213,0x760061501213,0x71005e501212,0x6b005a4f1211,0x6600574f1210,0x6600574e1210,0x4f00464b110c,0x4a00424a110b,0x44003e49110a,0x3f0039481109,0x390035471108,0x330030461107,0x2d002a461106,0x2d002a451106,0x20001f431004,0x190018431003,0x120012421002,0xa000a411001,0x401000,0x3f1000,0x3e1000,0x3e1001,0x3d1001,0x3b0f04,0x3a0f04,0x3a0f05,0x390f05,0x390f06,0x380f06,0x380f07,0x11000e380f08,0x370f08,0x180014370f09,0x10000c360f09,0x1d0017360e0a,0x22001b350e0b,0x2c0024350e0c,0x280020340e0c,0x310027340e0d,0x39002e340e0e,0x36002b330e0e,0x3d0031330e0f,0x490038330d11,0x50003c330d12,0x560040330d13,0x5c0044330d14,0x620047330d15,0x610045340c15,0x670048340c16,0x680049350c16,0x6f004d360c17,0x6e0049370b17,0x70004a380b17,0x71004b390b17,0x73004c3a0b17,0x7100493b0a17,0x7300493c0a17,0x74004a3d0a17]
  | 28 => #[0x7000493d0a16,0x71004a3e0a16,0x73004b3f0a16,0x6e004a3f0a15,0x6d0045400915,0x6d0045410915,0x690045410914,0x640044420913,0x600042430912,0x59003d430811,0x55003b440810,0x51003a44080f,0x4c003844080e,0x48003644080d,0x46003344070d,0x41003144070c,0x3d002f44070b,0x38002d44070a,0x34002a440709,0x2f0027440708,0x2a0024430707,0x24001f430606,0x1f001b430605,0x1f001b420605,0x1a0017420604,0x150013420603,0xf000e410602,0x80008410501,0x80008400501,0x400500,0x3f0500,0x3e0501,0x3d0501,0x3d0502,0x3c0502,0x3c0503,0x3b0404,0x3a0405,0x390406,0x380406,0x380407,0x370408,0x360409,0x350309,0x35030a,0x34030a,0x34030b,0x33030b,0x33030c,0x32030c,0x32030d,0x31030d,0x31030e,0x30030e,0x30030f,0x2f020f,0x2f0210,0x2e0210,0x2e0211,0x2d0211,0x2d0212,0x2c0212,0x2c0113,0x2b0113]
  | 29 => #[0x2b0114,0x2a0114,0x2a0115,0x290115,0x280016,0x310112,0x320111,0x320211,0x330210,0x40000340210,0x34020f,0x35020f,0x35020e,0x36020e,0x36020d,0x13000737030d,0x37030c,0x11000638030c,0x38030b,0x10000639030b,0x39030a,0xf00063a030a,0x3a0309,0x3b0308,0x3c0307,0x3c0406,0x3d0405,0x3d0404,0x3e0404,0x3e0403,0x3e0402,0x3f0501,0xe000d400502,0x140012400503,0x1200103f0604,0x1900163f0605,0x1f001a3f0606,0x25001e3f0607,0x25001e3e0608,0x2b00213e0609,0x2d00243e0709,0x3200273e070a,0x2e00243d070a,0x3400273d070b,0x3600283c070c,0x3b002b3c070d,0x3800283b070d,0x3d002b3b070e,0x4300303a080f,0x450030390810,0x43002e380810,0x480031380811,0x4b0032370812,0x490030360812,0x4e0033360813,0x4f0035350913,0x520036340914,0x500035330914,0x560037330915,0x540036320915,0x520034310915,0x570037310916,0x59003a300a16,0x5700392f0a16]
  | 30 => #[0x5d003c2f0a17,0x5b003a2e0a17,0x5900392d0a17,0x5a003c2c0b17,0x58003a2b0b17,0x5600392a0b17,0x5300392a0c16,0x4c00352a0c15,0x4500302a0c14,0x4b00362b0d14,0x4300302b0d13,0x4600332c0d13,0x3e002d2c0d12,0x4100302d0d12,0x39002a2d0d11,0x3c002c2e0d11,0x3300262e0d10,0x3700292f0d10,0x3000252f0e0f,0x340028300e0f,0x2b0020300e0e,0x2f0024310e0e,0x24001c310e0d,0x290020320e0d,0x1e0016320e0c,0x23001b330e0c,0x160010330e0b,0x1d0016340e0b,0xb0007340e0a,0x160010350e0a,0x370f07,0x3b0f03,0x3c0f02,0x3d0f02,0x3d0f01,0x120012411002,0x190018421003,0x330030451107,0x390035461108,0x3f0039461109,0x3f0039471109,0x44003e47110a,0x4a004248110b,0x4f004648110c,0x5b005049120e,0x61005349120f,0x660057491210,0x6b005a491211,0x71005e491212,0x820069481315,0x820069471315,0x88006c471316,0x88006c461316,0x8d006e461317,0x8f0071421417,0x8f0071411417,0x8f0071401417,0x8e00703f1417,0x7800643b1514,0x7700633a1514,0x71005f3a1513,0x690059391512,0x630055391511,0x2c0028391609]
  | 31 => #[0x2700233a1608,0x1c001a3a1607,0xd000c3a1606,0x1700153b1606,0x3b1605,0x3c1604,0x3c1603,0x360033461707,0x3c0039461708,0x3c0039471708,0x43003e471709,0x43003e481709,0x49004348170a,0x49004349170a,0x4f004849170b,0x4f00484a170b,0x54004d4a170c,0x54004d4b170c,0x5a00524b170d,0x6a005d491610,0x65005948160f,0x5f005547160e,0x59005146160d,0x54004c46160c,0x54004c45160c,0x4e004745160b,0x2400223f1505,0x2b00293f1506,0x32002f3f1507,0x3800353f1508,0x3f003a3f1509,0x41003d401509,0x47004240150a,0x730062451412,0x730062461412,0x790065461413,0x790065471413,0x7e0068471414,0x7e0068481414,0x84006b491415,0x8d006e4e1317,0x8d006e4f1317,0x8d006e501317,0x860069511216,0x810066521215,0x810066511215,0x7b0064511214,0x6a00584f1111,0x6500554f1110,0x6500554e1110,0x5f00524e110f,0x5f00524d110f,0x5a004e4d110e,0x55004a4c110d,0x43003d49100a,0x3e0038481009,0x380034471008,0x32002f461007,0x2c002a461006,0x260024451005,0x20001f441004,0x380e07,0xf000b380e08,0x160011370e09]
  | 32 => #[0x2a0021350d0c,0x26001d340d0c,0x2f0025340d0d,0x37002b340d0e,0x330028330d0e,0x3b002e330d0f,0x420033330d10,0x470035330c11,0x4d0039330c12,0x53003d330c13,0x590041330c14,0x5f0044330c15,0x5e0041340b15,0x640044340b16,0x650045350b16,0x6c0048360b17,0x6b0045370a17,0x6d0046380a17,0x6e0047390a17,0x7000483a0a17,0x6e00433b0917,0x6f00443c0917,0x7100453d0917,0x6d00443d0916,0x6e00453e0916,0x7000453f0916,0x6b00453f0915,0x6a0040400815,0x6a0040410815,0x66003f410814,0x62003e420813,0x5d003e430812,0x5a0038430712,0x560037430711,0x520037440710,0x4e003544070f,0x4a003444070e,0x43002e44060d,0x3f002d44060c,0x3b002b44060b,0x37002944060a,0x320027440609,0x2c0022440508,0x270020430507,0x23001d430506,0x1e001a430505,0x1e001a420505,0x190016420504,0x140012420503,0xe000d410502,0x80007410401,0x3e0401,0x3d0401,0x3d0402,0x3c0302,0x3c0303,0x3b0304,0x3a0305,0x390306,0x380306,0x380307,0x370308,0x360309,0x350209]
  | 33 => #[0x35020a,0x34020a,0x34020b,0x33020b,0x33020c,0x32020c,0x32020d,0x31020d,0x31010e,0x30010e,0x30010f,0x2f010f,0x2f0110,0x2e0110,0x2e0111,0x2d0111,0x2d0112,0x2c0112,0x2c0012,0x2c0013,0x2b0013,0x2b0014,0x2a0014,0x2a0015,0x290015,0x2c0215,0x2d0215,0x2d0214,0x2e0214,0x2f0213,0x300212,0x1a0007310312,0x170006320311,0x130005330310,0x1a0009340310,0x10000434030f,0x18000835030f,0xc000235030e,0x15000736030e,0x7000136030d,0x1c000e37040d,0x12000837040c,0x1a000d38040c,0xf000638040b,0x18000c39040b,0xd000539040a,0x16000c3a040a,0xa00043a0409,0x1000093b0508,0xe00093c0507,0x3c0506,0x3d0505,0x3d0504,0x3e0504,0x3e0503,0x3e0502,0x3f0601,0x400600,0x80008400601,0xf000e400602,0xf000f400702,0x150014400703,0x1400113f0704,0x1a00173f0705]
  | 34 => #[0x21001c3f0706,0x2600203f0707,0x2700203e0708,0x2e00263e0809,0x34002a3e080a,0x3000273d080a,0x36002a3d080b,0x38002b3c080c,0x3d002e3c080d,0x3b002c3b080d,0x40002f3b080e,0x4200323b090e,0x4500333a090f,0x480034390910,0x460032380910,0x4b0035380911,0x4e0036370912,0x4c0034360912,0x54003b360a13,0x520039350a13,0x56003b340a14,0x540039330a14,0x59003c330a15,0x57003a320a15,0x550039310a15,0x5b003c310a16,0x5c003e300b16,0x5a003d2f0b16,0x6000402f0b17,0x5e003f2e0b17,0x5c003d2d0b17,0x5e00402c0c17,0x5c003e2b0c17,0x5a003d2a0c17,0x56003d2a0d16,0x4f00382a0d15,0x4800332a0d14,0x4d00392b0e14,0x4600342b0e13,0x4800362c0e13,0x4100302c0e12,0x4300332d0e12,0x3b002d2d0e11,0x3e002f2e0e11,0x3600292e0e10,0x39002c2f0e10,0x310027310f0e,0x27001e310f0d,0x2b0022320f0d,0x200019320f0c,0x25001e330f0c,0x190013330f0b,0x1f0019340f0b,0x10000b340f0a,0x180013350f0a,0x350f09,0x360f08,0x371007,0x1a0019421103,0x3a0035461208,0x3f003a461209,0x3f003a471209,0x45003f47120a,0x4b004348120b]
  | 35 => #[0x50004848120c,0x56004c48120d,0x56004c49120d,0x6d005c491311,0x720060491312,0x770063491313,0x7d0066491314,0x7d0066481314,0x8a006e471416,0x8a006e461416,0x8f0071461417,0x8f0071451417,0x8f0071441417,0x8f0071431417,0x9000723f1517,0x88006e3e1516,0x87006d3d1516,0x81006a3d1515,0x8000693c1515,0x7e00673b1515,0x55004b38160f,0x4f004538160e,0x48004038160d,0x41003a38160c,0x43003c39160c,0x3c003639160b,0x34002f39160a,0x66005b4e170f,0x4e004743160b,0x48004343160a,0x48004342160a,0x42003e421609,0x3c0038411608,0x360033411607,0x4d004642150b,0x53004b42150c,0x53004b43150c,0x59004f43150d,0x5e005444150e,0x64005844150f,0x64005845150f,0x69005c451510,0x69005c461510,0x84006b4c1415,0x84006b4d1415,0x8a006e4d1416,0x8a006e4e1416,0x8d006e521317,0x8d006e531317,0x88006c531316,0x820069531315,0x71005e511212,0x6b005a501211,0xa000a401001,0x80005390f07,0x22001c370e0a,0x270020360e0b,0x300027360e0c,0x34002a350e0d,0x3c0030350e0e,0x430036350e0f,0x4e003c350d11,0x540040350d12,0x5a0044350d13]
  | 36 => #[0x600047350d14,0x620049360d14,0x650048360c15,0x660049370c15,0x6c004c370c16,0x6d004d380c16,0x7900503e0b17,0x77004c3f0a17,0x79004c400a17,0x74004b400a16,0x74004b410a16,0x74004b420a16,0x70004a420a15,0x6d0045430915,0x690045440914,0x640044440913,0x640044450913,0x600042450912,0x59003d450811,0x55003b460810,0x51003a46080f,0x4c003846080e,0x48003646080d,0x46003346070d,0x41003146070c,0x3d002f46070b,0x3d002f45070b,0x38002d45070a,0x34002a450709,0x2f0027450708,0x2a0024440707,0x24001f440606,0x1a0017430604,0xf000e420602,0x3e0500,0x3a0404,0x390405,0x370407,0x360408,0x300114,0x300113,0x310113,0x320112,0x330112,0x330111,0x140004340211,0x120003350210,0x10000336020f,0xf000337020e,0xe000338020d,0x1a000b38030d,0x19000b39030c,0x18000b3a030b,0x17000c3b030a,0xe00063b0309,0xf00073c0308,0x1000093d0307,0xa00063d0406,0x3f0502,0x800063f0503,0x11000e3e0605,0x1900153e0606,0x20001a3e0607,0x2100193d0608]
  | 37 => #[0x27001d3d0609,0x24001c3c0709,0x2b00213c070a,0x2d00213b070b,0x3300253b070c,0x2f00223a070c,0x3500263a070d,0x32002339070d,0x37002639070e,0x3d002b38080f,0x40002c370810,0x3d002a360810,0x43002d360811,0x41002b350811,0x46002e350812,0x44002c340812,0x47002e330813,0x4b0032330913,0x4e0033320914,0x4c0032310914,0x500033300915,0x4d00312f0915,0x5100332e0916,0x5500372e0a16,0x5300362d0a16,0x540037290b17,0x520035280b17,0x4f0035280c16,0x510037290c16,0x4a0033290c15,0x2d002a441106,0x390035451108,0x44003e46110a,0x4a004247110b,0x4f004647110c,0x5b005047120e,0x61005347120f,0x61005348120f,0x660057481210,0x660057471210,0x6b005a471211,0x71005e471212,0x820069461315,0x820069451315,0x88006c441316,0x88006c431316,0x8d006f3e1417,0x8b006e3d1417,0x8a006d3c1417,0x740060381514,0x6e005c381513,0x6c005a371513,0x660056371512,0x5f0051371511,0x59004c371510,0x280023381609,0x22001f391608,0x160013391607,0x3a1605,0x3b1604,0x3c1602,0x6a005d481610,0x6a005d471610,0x65005946160f]
  | 38 => #[0x5f005546160e,0x5f005545160e,0x59005145160d,0x59005144160d,0x54004c44160c,0x290027401505,0x2f002d401506,0x350032401507,0x3b0038401508,0x41003d411509,0x47004241150a,0x730062471412,0x730062481412,0x790065481413,0x790065491413,0x7e00684a1414,0x84006b4b1415,0x860069531216,0x810066531215,0x7b0064521214,0x6a0058501111,0x3c0f03,0x10000390e07,0x2e0025360d0c,0x320028350d0d,0x3a002e350d0e,0x410033350d0f,0x470038350d10,0x4c0039350c11,0x52003d350c12,0x570041350c13,0x5d0044350c14,0x5f0045360c14,0x620044360b15,0x640045370b15,0x690048370b16,0x6b0049380b16,0x76004b3e0a17,0x7400463f0917,0x750047400917,0x710046400916,0x710046410916,0x710046420916,0x6d0045420915,0x6a0040430815,0x66003f440814,0x62003e440813,0x62003e450813,0x5d003e450812,0x5a0038450712,0x560037450711,0x520037460710,0x4e003546070f,0x4a003446070e,0x43002e46060d,0x3f002d46060c,0x3b002b46060b,0x3b002b45060b,0x37002945060a,0x320027450609,0x2c0022450508,0x270020440507,0x23001d440506,0x190016430504]
  | 39 => #[0xe000d420502,0x3e0400,0x3a0304,0x390305,0x370307,0x360308,0xd00012e0215,0x800002f0214,0x130003300214,0x300213,0x100002310213,0xd0001320212,0x1f000a320312,0x24000d330312,0x1d000a330311,0x22000c340311,0x20000c350310,0x1e000b36030f,0x1c000b37030e,0x21001238040d,0x20001139040c,0x1e00113a040b,0x1d00113b040a,0x15000c3b0409,0x1800113c0508,0x1700113d0507,0xe000a3d0506,0x3f0602,0x3f0702,0xb000a3f0703,0x1300103e0705,0x1b00173e0706,0x21001c3e0707,0x23001c3d0708,0x2900203d0709,0x26001f3c0809,0x2d00233c080a,0x2f00243b080b,0x3500283b080c,0x3200253a080c,0x3800293a080d,0x34002739080d,0x3a002a39080e,0x3d002e39090e,0x40002f38090f,0x430030370910,0x40002e360910,0x460031360911,0x44002f350911,0x4a0033350912,0x470031340912,0x4e0036330a13,0x510037320a14,0x4f0036310a14,0x530037300a15,0x5100362f0a15,0x58003b2e0b16,0x56003a2d0b16,0x58003b290c17,0x560039280c17,0x520039280d16,0x54003b290d16,0x4d0036290d15,0x270025431105]
  | 40 => #[0x3a0035451208,0x45003f46120a,0x4b004347120b,0x50004847120c,0x56004c47120d,0x6d005c471311,0x720060471312,0x770063471313,0x7d0066461314,0x8a006e441416,0x8a006e431416,0x8c006f3c1517,0x84006b3b1516,0x83006a3a1516,0x7d00663a1515,0x7b0065391515,0x7a0064381515,0x53004937160f,0x4c004337160e,0x45003d37160d,0x3e003737160c,0x36003037160b,0x31002c38160a,0xb000b411701,0x140013411702,0x140013421702,0x1b001b421703,0x220021421704,0x220021431704,0x290028431705,0x290028441705,0x30002e441706,0x30002e451706,0x360033451707,0x5a00524a170d,0x6000564b170e,0x66005b4c170f,0x6c005f4d1710,0x7100634e1711,0x7700674f1712,0x7d006a501713,0x82006e511714,0x880072521715,0x81006c4c1614,0x81006c4b1614,0x7b00694b1613,0x7b00694a1613,0x7600654a1612,0x760065491612,0x700061481611,0x3f1501,0x600053f1502,0x1300133f1503,0x1c001b3f1504,0x52004a41140c,0x58004e41140d,0x5d005242140e,0x63005642140f,0x63005643140f,0x68005a431410,0x68005a441410,0x6e005e441411,0x84006b481415,0x820069491315]
  | 41 => #[0x8200694a1315,0x88006c4a1316,0x88006c4b1316,0x88006c4c1316,0x8d006e4c1317,0x8d006e4d1317,0x8c006b4f1217,0x8c006b501217,0x8c006b511217,0x7f0064511115,0x7f0064501115,0x7a0061501114,0x74005e501113,0x74005e4f1113,0x6f005b4f1112,0x6a00584e1111,0x6300534e1010,0x6300534d1010,0x5e00504d100f,0x59004c4c100e,0x5400494b100d,0x4e00454a100c,0x4900414a100b,0x49004149100b,0x43003d48100a,0x370033470f08,0x32002e460f07,0x380d07,0x1a0014360d0a,0x200019350d0b,0x23001b340c0c,0x2c0022340c0d,0x310025330c0e,0x39002b330c0f,0x400031330c10,0x440033320c11,0x420030320b11,0x480034320b12,0x4e0038320b13,0x51003a330b13,0x57003d330b14,0x5c0040330b15,0x5b003d340a15,0x610040340a16,0x620041350a16,0x680043350a17,0x690044360a17,0x670040370917,0x690041380917,0x6b0042390917,0x6c00433a0917,0x6a003e3b0817,0x6c003f3c0817,0x6d003f3d0817,0x69003f3d0816,0x6b003f3e0816,0x6c00403f0816,0x6500393f0715,0x66003a400715,0x66003a410715,0x620039410714,0x5e0039420713,0x5a0038420712,0x570032430612]
  | 42 => #[0x530032430611,0x4f0031430610,0x4f0031440610,0x4b003044060f,0x44002a44050e,0x41002944050d,0x3d002844050c,0x39002744050b,0x34002644050a,0x300024440509,0x2a001e440408,0x2a001e430408,0x26001c430407,0x21001a430406,0x1d0018430405,0x1d0018420405,0x180015420404,0x12000f420303,0xd000c410302,0x70007410301,0x3e0300,0x3e0301,0x3d0301,0x3d0302,0x3c0202,0x3b0203,0x3b0204,0x3a0204,0x3a0205,0x390205,0x390206,0x380206,0x370207,0x370108,0x360108,0x360109,0x350109,0x35010a,0x34010a,0x34010b,0x33010b,0x33010c,0x32010c,0x32010d,0x31000d,0x31000e,0x30000e,0x30000f,0x2f000f,0x2f0010,0x2e0010,0x2e0011,0x2d0011,0x2d0012,0x1100032b0315,0x1800052c0315,0x1400042d0314,0x1b00072e0314,0xe00022e0313,0x1700052f0313,0x130004300312,0x20000c300412,0x25000f310412,0x1d000b310411]
  | 43 => #[0x22000e320411,0x190009320410,0x1f000d330410,0x1c000c34040f,0x20001135050e,0x25001436050e,0x1d000f36050d,0x1a000e37050c,0x1f001338050c,0x17000c38050b,0x1d001239050b,0x14000b39050a,0x11000a3a0509,0x14000d3b0608,0x12000d3c0607,0x3c0606,0x3d0605,0x3d0604,0x300023e0604,0x3e0703,0x3e0702,0x3f0701,0x3f0802,0xc000b3f0803,0x1500133f0804,0x1c00193f0805,0x1500123e0805,0x1c00183e0806,0x23001e3e0807,0x24001e3d0808,0x2600203d0908,0x2c00253d0909,0x2800213c0909,0x2f00263c090a,0x3100273b090b,0x37002b3b090c,0x3400283a090c,0x3a002c3a090d,0x37002a39090d,0x3f0031390a0e,0x420032380a0f,0x460034370a10,0x430031360a10,0x490035360a11,0x470033350a11,0x4d0036350a12,0x4a0035340a12,0x55003b320b14,0x52003a310b14,0x56003b300b15,0x54003a2f0b15,0x5200382e0b15,0x5b003f2e0c16,0x59003e2d0c16,0x57003c2c0c16,0x5b003f290d17,0x59003d280d17,0x55003d280e16,0x57003e290e16,0x50003a290e15,0x52003c2a0e15,0x4b00372a0e14,0x4b00392c0f13,0x4300332c0f12]
  | 44 => #[0x4600352d0f12,0x3e002f2d0f11,0x4100322e0f11,0x38002c2e0f10,0x3b002e2f0f10,0x3300272f0f0f,0x36002b300f0f,0x2d0023300f0e,0x33002931100e,0x29002131100d,0x2d002532100d,0x23001b32100c,0x27002033100c,0x1c001533100b,0x21001b34100b,0x13000e34100a,0x1b001535100a,0x40001351009,0x361008,0x1a0019421203,0x21001f421204,0x270025431205,0x2e002b441206,0x340030451207,0x3f003a451209,0x4b004346120b,0x4b004447130b,0x51004947130c,0x57004d47130d,0x5c005147130e,0x62005547130f,0x670059471310,0x7e0068461414,0x84006b461415,0x84006b451415,0x910073401517,0x8e00713e1517,0x8d00703d1517,0x6f005e381613,0x6d005c371613,0x670058371612,0x600053371611,0x58004c361610,0x51004736160f,0x4a004136160e,0x920076511617,0x8d0073501616,0x8d00734f1616,0x8700704e1615,0x3b0038411508,0x350032411507,0x2f002d411506,0x220021401504,0x1b001a401503,0x130013401502,0x2b00283f1406,0x31002e3f1407,0x3800343f1408,0x3e00393f1409,0x41003c401409,0x47004140140a,0x4c004540140b,0x6d005c441311,0x720060451312]
  | 45 => #[0x720060461312,0x770063461313,0x7d0066471314,0x8600694b1216,0x8600694c1216,0x8c006b4c1217,0x8c006b4d1217,0x8c006b4e1217,0x8a0068501117,0x8a0068511117,0x840066511116,0x78005e501014,0x73005c501013,0x73005c4f1013,0x6e00594f1012,0x6800564e1011,0x5d004e4d0f0f,0x58004b4c0f0e,0x5200474b0f0d,0x4d00434a0f0c,0x4800404a0f0b,0x480040490f0b,0x42003b490f0a,0x42003b480f0a,0x3d0037480f09,0x3c0036470e09,0x370032470e08,0x370032460e08,0x31002d460e07,0x380c07,0x180011360c0a,0x1e0016350c0b,0x200018340b0c,0x2a001f340b0d,0x2f0023330b0e,0x360028330b0f,0x3e002e330b10,0x3f002c320a11,0x450031320a12,0x4c0034320a13,0x580039340915,0x5d003b340916,0x5f003c350916,0x64003e350917,0x66003f360917,0x62003a360817,0x64003b370817,0x65003c380817,0x67003c390817,0x69003d3a0817,0x6400373a0717,0x6600383b0717,0x6800393c0717,0x6900393d0717,0x6500393d0716,0x6700393e0716,0x69003a3f0716,0x6100333f0615,0x620033400615,0x620033410615,0x5f0033410614,0x5b0032420613,0x57002c420513,0x53002b420512]
  | 46 => #[0x53002b430512,0x50002b430511,0x4c002b430510,0x4c002b440510,0x48002a44050f,0x41002344040e,0x3d002344040d,0x3a002244040c,0x36002244040b,0x32002144040a,0x2f001a44030a,0x2b001a440309,0x270019440308,0x270019430308,0x230018430307,0x1f0017430306,0x1b0015430305,0x1b0015420305,0x170012420304,0x10000d420203,0xc000a410202,0x70006410201,0x3e0200,0x3e0101,0x3d0101,0x3d0102,0x3c0102,0x3b0103,0x3b0104,0x3a0104,0x3a0105,0x390105,0x390106,0x380106,0x370007,0x370008,0x360008,0x360009,0x350009,0x35000a,0x34000a,0x34000b,0x33000b,0x33000c,0x32000c,0x32000d,0x1600042a0316,0x22000b2b0415,0x26000e2c0415,0x23000c2d0414,0x27000f2e0414,0x1f000b2e0413,0x2c00152f0513,0x290013300512,0x2d0016310512,0x250012310511,0x290015320511,0x220010320510,0x260013330510,0x23001234050f,0x25001635060e,0x29001a36060e,0x22001536060d,0x1f001337060c]
  | 47 => #[0x24001738060c,0x1c001138060b,0x21001639060b,0x19001039060a,0x1c001439070a,0x1900123a0709,0x1700113b0708,0x1500103c0707,0x700043c0706,0x500033d0705,0x3d0704,0x700053e0704,0x3e0803,0x3e0802,0x3f0801,0x3f0901,0x3f0902,0xd000c3f0903,0x1600143f0904,0x1d001a3f0905,0x1600133e0905,0x1d001a3e0906,0x24001f3e0907,0x2700223d0a08,0x2e00273d0a09,0x2a00233c0a09,0x3000283c0a0a,0x3300293b0a0b,0x39002e3b0a0c,0x36002b3a0a0c,0x3c002f3a0a0d,0x39002d390a0d,0x410033390b0e,0x450035380b0f,0x480037370b10,0x460035360b10,0x4c0038360b11,0x490036350b11,0x4f003a350b12,0x4d0038340b12,0x51003b320c13,0x57003f320c14,0x55003d310c14,0x59003f300c15,0x57003e2f0c15,0x55003c2e0c15,0x5e00432e0d16,0x5c00422d0d16,0x5a00402c0d16,0x6100442c0d17,0x5f00422b0d17,0x5d00412a0d17,0x5e0043290e17,0x5c0041280e17,0x5a0042290f16,0x53003d290f15,0x55003f2a0f15,0x4e003a2a0f14,0x50003c2b0f14,0x4800372b0f13,0x4d003c2c1013,0x4600362c1012,0x4800382d1012,0x4000322d1011]
  | 48 => #[0x4300352e1011,0x3b002e2e1010,0x3e00312f1010,0x35002a2f100f,0x38002d30100f,0x2f002630100e,0x25001e32110c,0x29002233110c,0x1e001833110b,0x23001d34110b,0x16001134110a,0xa0006351109,0x361108,0x371107,0x280026431305,0x2e002c441306,0x340031451307,0x3a0036451308,0x40003b451309,0x40003b461309,0x46004046130a,0x4b004446130b,0x5d005247140e,0x63005647140f,0x68005a471410,0x6e005e471411,0x8b0070441516,0x8b0070431516,0x910073431517,0x910073421517,0x910073411517,0x86006d3b1616,0x84006c3a1616,0x7e00683a1615,0x7d0067391615,0x7b0066381615,0x750062381614,0x3a1705,0x3b1705,0x3b1704,0x3c1704,0x3c1703,0x3c1702,0x3d1702,0x3d1701,0x3e1701,0x3e1700,0x920076531617,0x920076521617,0x5e005445150e,0x59004f45150d,0x59004f44150d,0x53004b44150c,0x4d004643150b,0x47004243150a,0x47004242150a,0x41003d421509,0x3b0038421508,0x3f1400,0x3f1401,0x500053f1402,0x1300123f1403,0x1c001b3f1404,0x2400223f1405]
  | 49 => #[0x4b004440130b,0x51004941130c,0x57004d41130d,0x5c005142130e,0x62005542130f,0x62005543130f,0x670059431310,0x670059441310,0x760061461213,0x7b0064471214,0x810066491215,0x8100664a1215,0x8600694a1216,0x8a00684d1117,0x8a00684e1117,0x8a00684f1117,0x880065501017,0x880065511017,0x830063511016,0x7d0061511015,0x7d0061501015,0x710059500f13,0x7100594f0f13,0x6c00574f0f12,0x6700544e0f11,0x6200514e0f10,0x6200514d0f10,0x5b004c4d0e0f,0x5600494c0e0e,0x5100454b0e0d,0x4c00424a0e0c,0x47003e4a0e0b,0x47003e490e0b,0x41003a490e0a,0x41003a480e0a,0x3c0036480e09,0x30002c460d07,0x2b0027450d06,0x250022440d05,0x1f001d430d04,0x180017420d03,0x400c00,0x3f0c00,0x3e0c00,0x3e0c01,0x3d0c01,0x3d0c02,0x3c0c02,0x390b05,0x390b06,0x380b06,0x380b07,0x370b08,0x360b09,0x14000e360b0a,0x1b0013350b0b,0x1d0014340a0c,0x27001c340a0d,0x2c001f330a0e,0x340025330a0f,0x3b002a330a10,0x3c0029320911,0x42002d320912,0x480030320913]
  | 50 => #[0x540034340815,0x590036340816,0x5b0037350816,0x600039350817,0x5e0034360717,0x5f0035370717,0x610036380717,0x630037390717,0x6000313a0617,0x6100313b0617,0x6300323c0617,0x6500323d0617,0x6100323d0616,0x5e002b3e0516,0x5f002c3f0516,0x5c002c3f0515,0x5e002c400515,0x5e002c410515,0x5a002c410514,0x520024420413,0x4f0024420412,0x4f0024430412,0x4b0024430411,0x480023430410,0x480023440410,0x43001b440310,0x40001b44030f,0x3c001b44030e,0x39001b44030d,0x36001b44030c,0x32001b44030b,0x2b001244020a,0x270012440209,0x240012440208,0x240012430208,0x200012430207,0x1d0011430206,0x190010430205,0x150009420105,0x120009420104,0xe0009420103,0xa0007410102,0x60005410101,0x60005400101,0x400100,0x3e0000,0x3e0001,0x3d0001,0x3d0002,0x3c0002,0x3b0003,0x3b0004,0x3a0004,0x3a0005,0x390005,0x390006,0x380006,0x3000142a0516,0x2c00132b0515,0x3000152c0515,0x2c00142d0514,0x3000162e0514,0x2800122e0513,0x33001b2f0613]
  | 51 => #[0x2f0019300612,0x33001c310612,0x2b0018310611,0x2f001b320611,0x280016320610,0x2c0019330610,0x30001e330710,0x2d001d34070f,0x29001b35070e,0x2d001e36070e,0x26001936070d,0x23001737070c,0x27001b38070c,0x1f001538070b,0x24001a39070b,0x1f001739080a,0x1c00153a0809,0x1900143b0808,0x1700123c0807,0xb00083c0806,0x900073d0805,0x3d0904,0xb000a3e0904,0x3e0903,0x3e0902,0x3f0a01,0x3f0a02,0xe000d3f0a03,0x1600153f0a04,0x1d001b3f0a05,0x1700143e0a05,0x1f001b3e0a06,0x2500213e0a07,0x2900233d0b08,0x2f00293d0b09,0x2b00253c0b09,0x32002a3c0b0a,0x35002c3b0b0b,0x3b00303b0b0c,0x38002d3a0b0c,0x3e00323a0b0d,0x3b002f390b0d,0x430036390c0e,0x470038380c0f,0x4a003a370c10,0x480037360c10,0x4e003b360c11,0x4f003b340c12,0x54003f320d13,0x5a0042320d14,0x580041310d14,0x5c0043300d15,0x5a00412f0d15,0x58003f2e0d15,0x6100472e0e16,0x5f00452d0e16,0x5d00432c0e16,0x6400472c0e17,0x6200462b0e17,0x6000442a0e17,0x610046290f17,0x5f0045280f17,0x580040280f16,0x5d0045291016]
  | 52 => #[0x550040291015,0x5700422a1015,0x50003d2a1014,0x52003f2b1014,0x4b00392b1013,0x4a003b2d1112,0x4200352d1111,0x4500372e1111,0x3d00312e1110,0x4000332f1110,0x37002c2f110f,0x3a002f30110f,0x31002830110e,0x35002b31110e,0x2b002331110d,0x2f002732110d,0x25001f34120b,0x18001334120a,0x1e001935120a,0xe000a351209,0x361208,0x371207,0x210020421304,0x3b0037451408,0x41003c451409,0x41003c461409,0x47004146140a,0x4c004546140b,0x4c004547140b,0x52004a47140c,0x58004e47140d,0x80006a461514,0x85006d461515,0x85006d451515,0x9100753f1617,0x9000743e1617,0x8e00733d1617,0x8d00723c1617,0x3f003837170c,0x37003137170b,0x32002d38170a,0x290025381709,0x230020391708,0x170014391707,0xf000d3a1706,0x8d0073521616,0x8d0073531616,0x7a00674a1513,0x7500634a1512,0x750063491512,0x6f0060481511,0x69005c481510,0x69005c471510,0x64005846150f,0x5e005446150e,0x2f002c411406,0x280026401405,0x210020401404,0x1a001a401403,0x130013401402,0xb000b401401,0x401400,0x2300213f1305,0x2a00283f1306]
  | 53 => #[0x31002e3f1307,0x3700333f1308,0x3d00383f1309,0x40003b401309,0x46004040130a,0x5b005042120e,0x61005342120f,0x61005343120f,0x660057431210,0x660057441210,0x6b005a441211,0x71005e451212,0x71005e461212,0x7f0064491115,0x7f00644a1115,0x8400664a1116,0x8400664b1116,0x8400664c1116,0x8a00684c1117,0x8800654e1017,0x8800654f1017,0x810060510f16,0x7b005e510f15,0x7b005e500f15,0x76005c500f14,0x6f0056500e13,0x6f00564f0e13,0x6a00544f0e12,0x6500514e0e11,0x60004f4e0e10,0x60004f4d0e10,0x5000434b0d0d,0x4b00404a0d0c,0x46003d4a0d0b,0x46003d490d0b,0x400039490d0a,0x400039480d0a,0x3b0035480d09,0x3b0035470d09,0x360031470d08,0x360031460d08,0x2f002b460c07,0x2a0027450c06,0x240022440c05,0x1e001c430c04,0x180017420c03,0x110011420c02,0x110011410c02,0xa0009410c01,0xa0009400c01,0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3c0b02,0x3b0b03,0x3b0b04,0x3a0b04,0x3a0b05,0x390a05,0x390a06,0x380a06]
  | 54 => #[0x380a07,0x370a08,0x360a09,0x11000a360a0a,0x350a0a,0x170010350a0b,0x19001034090c,0x24001934090d,0x28001c33090e,0x31002233090f,0x380027330910,0x380024320811,0x3f0028320812,0x45002c320813,0x50002f340715,0x550031340716,0x570032350716,0x5c0033350717,0x59002e360617,0x5b002f370617,0x5c002f380617,0x5e0030390617,0x590029390517,0x5a002a3a0517,0x5c002a3b0517,0x5e002b3c0517,0x5f002b3d0517,0x5c002b3d0516,0x5800243e0416,0x5900243f0416,0x5600243f0415,0x580024400415,0x580024410415,0x550024410414,0x4e001c410314,0x4c001c420313,0x49001c420312,0x49001c430312,0x46001b430311,0x43001b430310,0x3c0013440210,0x39001344020f,0x37001344020e,0x34001344020d,0x31001344020c,0x26000944010b,0x24000944010a,0x210009440109,0x1f0009440108,0x1f0009430108,0x1c0009430107,0x190009430106,0x430005,0x420005,0x420004,0x420003,0x410002,0x410001,0x400001,0x400000,0x3f0000,0x31010d,0x2c0213,0x2b0213]
  | 55 => #[0x300014280517,0x290010280516,0x350019290616,0x38001b2a0616,0x3000172a0615,0x3400192b0615,0x37001c2c0615,0x33001a2d0614,0x3900202d0714,0x3c00222e0714,0x35001e2e0713,0x3800212f0713,0x34001f300712,0x380021310712,0x31001d310711,0x340020320711,0x2d001b320710,0x340023330810,0x31002134080f,0x2d001f35080e,0x31002236080e,0x29001d36080d,0x26001b37080c,0x2a001f38080c,0x23001938080b,0x2a002039090b,0x22001a39090a,0x1f00183a0909,0x1c00163b0908,0x1900153c0907,0xe000b3c0906,0xc00093d0905,0xe000b3d0a05,0x3d0a04,0xd000b3e0a04,0x3e0a03,0x3e0a02,0x3f0a00,0x3f0b01,0x3f0b02,0xe000d3f0b03,0x1700153f0b04,0x1e001c3f0b05,0x1800163e0b05,0x20001c3e0b06,0x2600223e0b07,0x2a00253d0c08,0x30002a3d0c09,0x2d00273c0c09,0x33002c3c0c0a,0x36002e3b0c0b,0x3d00323b0c0c,0x3a00303a0c0c,0x4000343a0c0d,0x3d0032390c0d,0x450038390d0e,0x49003a380d0f,0x4c003c370d10,0x4a003a360d10,0x50003e360d11,0x52003e340d12,0x560042320e13,0x5c0046320e14,0x5a0044310e14]
  | 56 => #[0x5f0046300e15,0x5d00442f0e15,0x5b00432e0e15,0x6000472c0f16,0x66004b2c0f17,0x6500492b0f17,0x6300482a0f17,0x640049291017,0x620048281017,0x5b0043281016,0x580043291115,0x5a00452a1115,0x5200402a1114,0x5500422b1114,0x4d003c2b1113,0x4f003e2c1113,0x4800382c1112,0x3f00332e1210,0x4200352f1210,0x39002f2f120f,0x3c003130120f,0x33002a30120e,0x37002d31120e,0x2d002531120d,0x31002932120d,0x27002032120c,0x2b002433120c,0x20001a33120b,0x10000d371308,0x371307,0x381306,0x391306,0x391305,0x3a1305,0x3a1304,0x3b1304,0x3b1303,0x3c1302,0x3d1302,0xb000b411401,0x130013411402,0x130013421402,0x1a001a421403,0x210020421404,0x210020431404,0x280026431405,0x280026441405,0x2f002c441406,0x350032451407,0x59004f47150d,0x5e005447150e,0x64005847150f,0x8d0073441616,0x8d0073431616,0x920076431617,0x920076421617,0x920076411617,0x920076401617,0x620054371711,0x59004e361710,0x52004836170f,0x4b004236170e,0x46003f37170d,0x8b00704f1516]
  | 57 => #[0x85006d4e1515,0x80006a4c1514,0x80006a4b1514,0x7a00674b1513,0x58004e44140d,0x52004a44140c,0x4c004543140b,0x47004143140a,0x47004142140a,0x41003c421409,0x3b0037421408,0x3b0037411408,0x350032411407,0x3f1301,0x400043f1302,0x1300123f1303,0x1b001a3f1304,0x3600323f1208,0x3c00373f1209,0x3f003a401209,0x45003f40120a,0x4b004340120b,0x50004841120c,0x56004c41120d,0x6a0058441111,0x6f005b451112,0x6f005b461112,0x74005e461113,0x7a0061471114,0x7d00614a1015,0x8300634a1016,0x8300634b1016,0x8300634c1016,0x8800654c1017,0x8800654d1017,0x8600624f0f17,0x860062500f17,0x860062510f17,0x7e005c510e16,0x79005b510e15,0x79005b500e15,0x740059500e14,0x6900514f0d12,0x64004f4e0d11,0x5f004c4e0d10,0x5f004c4d0d10,0x5a00494d0d0f,0x5500474c0d0e,0x4e00414b0c0d,0x49003e4a0c0c,0x44003b4a0c0b,0x44003b490c0b,0x3f0037490c0a,0x3f0037480c0a,0x3a0033480c09,0x3a0033470c09,0x35002f470c08,0x35002f460c08,0x2f002a460b07,0x290026450b06,0x230021440b05,0x1e001c430b04,0x170016420b03,0x110010420b02]
  | 58 => #[0x110010410b02,0x90009410b01,0x90009400b01,0x400a00,0x3e0a00,0x3e0a01,0x3d0a01,0x3d0a02,0x3c0a02,0x3b0a03,0x3b0a04,0x3a0a04,0x3a0a05,0x390905,0x390906,0x380906,0x380907,0x370908,0x360909,0xb000636090a,0x35090a,0x13000c35090b,0xd000635080b,0x14000c34080c,0x20001534080d,0x25001833080e,0x2d001e33080f,0x3a0024320712,0x410027320713,0x4b0029340615,0x50002b340616,0x52002c350616,0x4d0025350516,0x510026350517,0x530027360517,0x550028370517,0x570029380517,0x520022390417,0x5400223a0417,0x5600233b0417,0x5700233c0417,0x51001b3d0317,0x4e001b3d0316,0x50001b3e0316,0x52001b3f0316,0x4f001b3f0315,0x51001c400315,0x51001c410315,0x450013410214,0x430013420213,0x410013420212,0x410013430212,0x3e0013430211,0x330009430111,0x310009430110,0x310009440110,0x2f000944010f,0x2d000944010e,0x2b000944010d,0x29000944010c,0x44000c,0x44000b,0x44000a,0x440009]
  | 59 => #[0x440008,0x430008,0x430007,0x430006,0x370107,0x31020e,0x30020e,0x30020f,0x39001b280617,0x3f0021280717,0x38001d280716,0x3b001f290716,0x3e00212a0716,0x37001d2a0715,0x3a001f2b0715,0x3d00222c0715,0x3e00252d0814,0x4100272e0814,0x3a00232e0813,0x3d00262f0813,0x390024300812,0x3c0026310812,0x350022310811,0x350024320910,0x34002534090f,0x30002335090e,0x34002636090e,0x2c002036090d,0x29001e37090c,0x2d002238090c,0x28001f380a0b,0x2c0023390a0b,0x24001d390a0a,0x21001a3a0a09,0x1d00183b0a08,0x1b00163c0a07,0x10000d3c0a06,0xf000d3d0b05,0x3d0b04,0xe000c3e0b04,0x3e0b03,0x3e0b02,0x3f0c01,0x3f0c02,0xf000e3f0c03,0x1800163f0c04,0x1f001d3f0c05,0x1900173e0c05,0x21001e3e0c06,0x2700233e0c07,0x2b00263d0d08,0x32002c3d0d09,0x2e00283c0d09,0x35002d3c0d0a,0x38002f3b0d0b,0x3e00343b0d0c,0x3b00323a0d0c,0x4100363a0d0d,0x3f0034390d0d,0x47003a390e0e,0x4a003d380e0f,0x4e003f370e10,0x4c003d360e10,0x520041360e11]
  | 60 => #[0x540041340e12,0x5e0048320f14,0x5d0047310f14,0x610049300f15,0x5f00482f0f15,0x5d00462e0f15,0x64004a2e0f16,0x6200482d0f16,0x62004a2c1016,0x69004e2c1017,0x67004c2b1017,0x65004b2a1017,0x64004b281117,0x5d0046281116,0x5f0048291116,0x5c00472a1215,0x5500422a1214,0x5700442b1214,0x4f003f2b1213,0x5200412c1213,0x4a003b2c1212,0x4c003d2d1212,0x4400372d1211,0x4700392e1211,0x38002f31130e,0x2f002731130d,0x33002b32130d,0x29002232130c,0x2d002633130c,0x22001c33130b,0x27002134130b,0x1a001534130a,0x20001b35130a,0x11000d351309,0x190015361309,0x361308,0x3a1404,0x3b1404,0x3b1403,0x3c1402,0x3d1402,0x3d1401,0x3e1401,0x3e1400,0x3b0038451508,0x41003d451509,0x41003d461509,0x47004246150a,0x4d004646150b,0x4d004647150b,0x53004b47150c,0x81006c461614,0x870070461615,0x870070451615,0x7e0069391715,0x7d0068381715,0x770064381714,0x70005f381713,0x6f005e371713,0x680059371712]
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
  k < 3900 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3872 : ∀ i : Fin 28, validPacked (3872+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3900) : validPacked i := by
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
  have hh := validCert_3872 ⟨i-3872,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨192,64,276,6⟩
def refs0 : Array ℕ := #[0xe000e000d000c000b000a0009000800070006000500040003000200010000,0x190019001800170016001500140013001200120011001100100010000f000f,0x220022002200220021002100210020001f001f001e001d001d001c001b001a,0x26002600260026002500250025002500250025002400240023002300230022,0x2c002b002a002a002a00290028002800270027002700270027002600260026,0x36003500350034003400330032003200310030002f002f002e002d002d002c,0x4100410040003f003e003e003d003d003c003b003a00390038003800370037,0x4c004b004a004a004900490048004700470046004600450045004400430042,0x5400540053005200520051005100500050004f004e004e004d004d004c004c,0x5e005e005d005c005b005b005a005a00590059005800580057005700560055,0x6800680068006700660066006500640063006300620061006100600060005f,0x700070006f006f006f006e006e006e006e006d006c006b006b006b006a0069,0x74007300730073007300730072007100710071007100710071007100700070,0x7b007a007a0079007900790078007700770076007600760075007500740074,0x860085008400830082008100800080007f007f007e007e007d007d007c007b,0x93009200910090008f008e008d008c008c008b008b008a008a008900880087,0xa100a100a0009f009e009d009c009b009a0099009800970096009500940093,0xaa00aa00a900a900a800a800a700a700a600a600a500a500a400a300a200a2,0xb200b100b100b100b000b000b000af00ae00ae00ad00ad00ad00ac00ab00aa,0xb900b800b800b800b700b700b600b600b600b500b400b400b400b300b300b2,0xc100c000bf00bf00be00be00bd00bc00bc00bc00bb00bb00ba00ba00ba00b9,0xca00c900c900c800c800c700c600c600c500c400c400c400c300c200c200c1,0xd200d200d100d100d000d000cf00cf00ce00ce00cd00cd00cc00cc00cb00cb,0xdf00de00dd00dc00db00db00da00d900d900d800d700d600d600d500d400d3,0xee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df,0xfe00fd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef,0x109010901080108010701070106010501040103010201020101010000ff00fe,0x10e010e010e010e010e010d010d010d010d010d010c010c010c010b010a0109,0x11301120112011101110110010f010f010f010e010e010e010e010e010e010e,0x11f011e011d011c011b011a0119011901180117011601160115011501140114,0x12a012a01290129012801270126012501240124012301220121012101200120,0x1340134013301330132013201310130012f012e012e012d012d012c012b012b,0x13d013d013c013b013b013a0139013801380137013601360135013501340134,0x1480148014701470146014601450144014301420141014101400140013f013e,0x153015301520152015101510150014f014e014e014d014d014c014b014a0149,0x15b015b015a015a015a015a0159015901590158015701560156015501550154,0x16101600160015f015f015e015d015d015d015d015d015d015d015c015c015b,0x16b016a01690168016701670166016501650164016301630162016201610161,0x17a0179017801770176017501740173017201710170016f016e016d016c016b,0x18a0189018801870186018501840183018201810180017f017e017d017c017b,0x197019701960195019501940193019201910190018f018e018d018c018b018a,0x1a201a201a101a101a001a0019f019f019e019e019d019c019b019a01990198,0x1a801a801a801a701a601a601a601a501a501a501a401a401a401a301a301a2,0x1b001af01af01ae01ae01ae01ad01ad01ad01ac01ab01ab01aa01aa01aa01a9,0x1b701b601b501b401b401b401b301b301b301b201b201b201b101b101b001b0,0x1bf01be01be01bd01bd01bd01bc01bc01bb01ba01ba01ba01b901b801b801b8,0x1c701c701c601c601c501c501c401c401c301c301c201c201c101c101c001c0,0x1d401d301d201d101d001cf01ce01cd01cc01cb01ca01ca01c901c801c8]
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

def localPhase1 : Phase := ⟨192,32,282,6⟩
def refs1 : Array ℕ := #[0x1d901d801d701d601d601d5000a000800080006000500040003000200010000,0x1a001a0018001801df001601de001401dd001201dc001101db001001da000f,0x1e701e601e601e601e501e401e401e301e3002001e2001e001e01e1001c01e0,0x1ea01ea01ea01e901e901e901e901e901e901e901e801e801e801e801e801e7,0x1ec01eb01eb01eb0023002300260026002500250025002501ea01ea01ea01ea,0x1f501f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec01ec,0x1fe01fe01fd01fd01fc01fb01fa01f901f801f801f701f701f601f601f501f5,0x4c004b004a004a0049004900480047020302020202004502010200004201ff,0x5400540053005200520051005100500050004f004e004e004d004d004c004c,0x2080208020702060205005b0204005a00590059005800580057005700560055,0x69006800680068006600660065006400630063006200610061020a00600209,0x20b020b020b020b006f006f006f006e006e006d006c006c006b006b006b0069,0x20c007300730073007300730072007200720072007200720071007100710071,0x21202110211021002100210020f020e020e020d020d020d0074007400740074,0x21802180217021700810081021602160215021502140214007d0213007b007b,0x21f021e00900090008e008e021d008c021c008b021b008a021a008902190219,0x22502240223009f009e009d009c009b009a009900980097022202210220021f,0x22c022c022b022b00a8022a00a700a700a6022900a500a50228022802270226,0x231023102300230022f00b000b000af00af00af022e022e022e022d022d022c,0xb902330233023302320232023200b600b600b600b400b400b400b300b30231,0xc100c000bf00bf00bf0237023602350235023400bb00bb00ba00ba00ba00b9,0x23c023b00c900c800c800c800c600c600c6023a023a023a0239023800c200c1,0x2400240023f023f023e023e00cf00cf00ce00ce00cd00cd023d023d023c023c,0xdf00de00dd00dc02440244024302420242024100d700d600d600d500d300d3,0x24e024e024d024c024b00e800e800e600e6024a0249024802470246024500df,0xfe00fd00fc02550254025302520251025000f500f400f300f200f100f0024f,0x25b025b025a025a010701070106010501050259025802580257025600ff00fe,0x10e010e010e010e010e010e010e010e010e010e025c010c010c010b010b025b,0x1140260025f025f025e025e025d025d010f010f010f010f010f010f010f010e,0x120011e011e011c011c011b0263026302630262026201160261011501150114,0x12a012a02670129012801270126012502660124012301220265012102640120,0x26c026c013501350132013201310130012f026b026b026a026a02690268012b,0x2760276027502740274027302730272027202710270026f026e026e026d026c,0x281028102800280027f027f027e027d027c027c027b027b027a027902780277,0x28d028c028c028b028a02890289028802880287028602850284028302830282,0x2960296029602950295029402940293029302920291029102900290028f028e,0x162029a029a029a029a029a0299029902990299029902980297029702970296,0x2a0029f029e029d016701670166016501650164029c029c029b029b029b029b,0x17a017902a702a602a502a402a302a2017201710170016f016e016d02a102a0,0x18a0189018801870186018502ad02ac02ab02aa02a902a8017e017d017c017b,0x2b502b502b402b302b30194019401920192019002b202b102b002b002af02ae,0x2c002c002bf02bf02be02bd02bc02bb02ba02ba02b902b902b802b802b702b6,0x2c702c702c702c702c602c502c402c302c302c302c202c202c202c102c102c0,0x2d002cf02cf02ce02ce02ce02cd02cc02cc02cb02ca02ca02c902c902c902c8,0x2d602d502d502d402d402d402d302d301b002d202d202d102d102d102d002d0,0x2de02dd02dd02dc02dc02dc02db02db02db02da02d902d902d802d702d702d7,0x2e702e602e502e502e402e402e302e202e102e102e002e002df02df02de02de,0x1d301d301d101d101cf01ce01ce01cc01cc02eb02ea02e902e802e8]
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

def localPhase2 : Phase := ⟨224,32,282,6⟩
def refs2 : Array ℕ := #[0x1d901d801d701d601d601d5000a000800080006000500040003000200010000,0x1e0001a02ec001801df001601de01de01dd01dd01dc01dc01db01db01da01da,0x1e601e601e601e601e501e401e401e30020002001e201e2001e01e1001c01e0,0x2500250025002501ea01ea01ea01ea01ea01ea01e801e801e801e801e801e6,0x1ed002a002a0029002900290027002700270026002600260026002500250025,0x36003502ed003400340033003200310031002f002f002f002d002d002c002c,0x4100410040003f003e003e003d003d003c003b003a00390038003800370037,0x4c004b004a004a004900490048004700470046004600450045004400430042,0x2f002f002ef02ee02ee0046004600500050004f004e004e004d004d004c004c,0x2fb02fb02fa02f902f802f702f602f602f502f402f302f302f202f202f102f1,0x305030503040304030303030303030203020301030002ff02ff02fe02fd02fc,0x72007200720072030903090309007000700070030803080308030703070306,0x30d030c030c030c030c030c030b030b030b030a030a030a030a030a030a0072,0x2120211031002100210030f020e020e020e030e030e030e020c020c020c030d,0x2180218021702170081008102160216021502150214021402130213007b0212,0x21f021e00910090008f008e021d008c021c008b021b008a021a008902190219,0x22402240312009e009e009c009c009a009a031100980097022202210220021f,0x319031903180318031703170316031603150315031403140313031302260226,0x31f031f031f031f031e031d031d031c031c031c031b031b031b031a031a0319,0xbc00bb00bb00bb00ba00ba00ba032303230323032203220322032103210320,0x32a03290328032803280327032603250325032503240324032400bd00bd00bc,0x33303320331033003300330032f032e032e032d032d032d032c032c032b032a,0x33b033b033a033a033903380337033703360336033503350334033403330333,0xdf00de00dd00dc02440341024302420340033f00d7033e033e033d00d3033c,0x344024e0343024c024b00e900e800e700e6024a0249024802470246034200df,0xfe00fd00fc02550254025302520251025000f500f400f300f200f100f0024f,0x25b025b025a025a010701070106010501050259025802580257025600ff00fe,0x10e010e010e010e010e010e010e010e010e010e025c010c010c010b010b025b,0x26103460346034602600260034503450345025d025d025d025d025d010f010e,0x2640350034f034e034d034d034c034c034b034a034903480347034703470261,0x359035803570267035603560355035503540354035303530352035203510351,0x26c026c01350135035f035f013101300130035e026b035d035d035c035b035a,0x13d013d013c013b013b036202730272027203610360013601350135026c026c,0x36903690368036803670367014501440143036603650365036403640363013e,0x36e01520152036d01510151036c036b036b036b036a036a014c014b014a0149,0x298029802980298029701590159015801580158037003700370036f036f036e,0x16101600160015f015f015f03720372037203720371015c015c015c015c0298,0x2a0029f029e029d016701670166016501650164029c029c029b029b03730373,0x17a017902a702a602a502a402a302a2017201710170016f016e016d02a102a0,0x18a0189018801870186018502ad02ac02ab02aa02a902a8017e017d017c017b,0x375037502b4019501950194019301920192019002b202b102b0037402af02ae,0x37a037903780377037601a0019f019f019e019e019d019d019b019b02b602b6,0x1a901a9037c037c037b037b01a601a501a501a501a401a401a401a301a30379,0x1b002d202d202d102d102d102d001ad01ad01ac01ab01ab01aa01aa01aa01a9,0x1b701b601b601b6037e037e037d037d01b301b201b201b101b101b101b001b0,0x38103800380037f037f037f01bc01bc01bb01ba01ba01ba01b901b801b801b8,0x38401c701c601c601c501c501c401c401c301c3038303830382038201c00381,0x1d401d301d201d101d001cf01ce01cd01cc01cb02ea02ea038603850385]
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

def localPhase3 : Phase := ⟨192,32,288,6⟩
def refs3 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a0389038803870003000200010000,0x1a001a0018001801df001601de001401dd001201dc001101db001001da000f,0x1e701e601e601e601e5038e038e038d038d038c038b001e001e01e1001c01e0,0x1ea01ea01ea01e901e901e901e901e901e901e901e801e801e801e801e801e7,0x1ec01eb01eb01eb0023002300260026002500250025002501ea01ea01ea01ea,0x1f501f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec01ec,0x1fe01fe01fd01fd01fc01fb01fa01f901f801f801f701f701f601f601f501f5,0x4c004b004a004a0049004900480047020302020202004502010200004201ff,0x5400540053005200520051005100500050004f004e004e004d004d004c004c,0x208020802070206020502050392039103900390038f00580057005700560055,0x69006800680068006600660065006400630063006200610061020a00600209,0x20b020b020b020b039503950395039403940393006c006c006b006b006b0069,0x20c007300730073007300730072007200720072007200720071007100710071,0x21202110211021002100210020f020e020e0397039703970396039603960074,0x218021802170217039a039a039903990398039802140214007d0213007b007b,0x21f021e039e039e039d039d039c039b021c008b021b008a021a008902190219,0x2250224022303a403a303a203a103a0039f009900980097022202210220021f,0x22c022c022b022b03a903a803a703a703a603a500a500a50228022802270226,0x231023102300230022f022f022f03ab03ab03ab03aa022e022e022d022d022c,0xb902330233023302320232023203ad03ad03ad03ac03ac03ac00b300b30231,0x3b203b103b003b000bf023702360235023502340234023403af03af03af03ae,0x23c023b023b03b403b403b403b303b300c6023a023a023a02390238023803b2,0x2400240023f023f023e023e03b703b703b603b603b503b5023d023d023c023c,0x24503be03bd03bc03bb02440243024202420241033f03ba03ba03b903b803b8,0x24e024e024d024c024b03c203c203c103c103c003bf02480247024602450245,0x3cc03cb03ca03c90254025302520251025003c803c703c603c503c403c3024f,0x3d2025b025a025a03d103d103d003cf03cf03ce025802580257025603cd03cc,0x10f010f010f010f010f010e010e010e010e010e025c025c025c03d303d303d2,0x3d60260025f025f025e025e03d503d503d403d403d403d4010f010f010f010f,0x120011e011e011c011c011b0263026302630262026203d903d803d703d703d6,0x3dd03dd03dc03db03da01270126012502660124012301220265012102640120,0x3e3026c0135013503e203e203e103e003df03de026b026a026a026902680268,0x3e803e803e703e603e6027302730272027202710270027003e503e503e403e3,0x3ed03ed02800280027f027f03ec03eb03ea03ea03e903e9027a027902780278,0x28d028d028d03f203f103f003f002880288028702860285028503ef03ef03ee,0x3f602960296029502950295029503f503f503f403f3029102900290028f028e,0x29b03f803f803f803f803f802990299029902990299029903f703f703f703f6,0x2a0029f029e029d03fc03fc03fb03fa03fa03f9029c029c029b029b029b029b,0x404040302a702a602a502a402a302a204020401040003ff03fe03fd02a102a0,0x2ae040d040c040b040a040902ad02ac02ab02aa02a902a80408040704060405,0x2b502b502b404100410040f040f040e040e019002b202b102b002b002af02ae,0x2c002c002bf02bf02be02be0414041304120412041102b902b802b802b702b6,0x2c702c702c702c702c602c502c50416041604160415041502c202c102c102c0,0x2d002cf02cf02ce02ce02ce02cd02cd02cd041904180418041702c902c902c8,0x2d602d502d502d402d402d402d302d302d3041b041b041a041a041a02d002d0,0x2de02dd02dd02dc02dc02dc041e041e041e041d041c041c02d802d702d702d7,0x2e702e70421042104200420041f02e202e102e102e002e002df02df02de02de,0x1d301d301d101d101cf01ce01ce01cc01cc02eb02ea02e902e802e8]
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

def localPhase4 : Phase := ⟨224,32,288,6⟩
def refs4 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a0389038803870003000200010000,0x1e0001a02ec001801df001601de01de01dd01dd01dc01dc01db01db01da01da,0x1e601e601e601e601e5038e038e038d038c038c038b01e2001e01e1001c01e0,0x2500250025002501ea01ea01ea01ea01ea01ea01e801e801e801e801e801e6,0x1ed002a002a0029002900290027002700270026002600260026002500250025,0x36003502ed003400340033003200310031002f002f002f002d002d002c002c,0x4100410040003f003e003e003d003d003c003b003a00390038003800370037,0x4c004b004a004a004900490048004700470046004600450045004400430042,0x2f002f002ef02ee02ee0046004600500050004f004e004e004d004d004c004c,0x2fb02fb02fa02f902f802f80425042504240423042202f302f202f202f102f1,0x305030503040304030303030303030203020301030002ff02ff02fe02fd02fc,0x72007200720072007100710071020b020b020b030803080308030703070306,0x30d030c030c030c030c030c030b030b030b030a030a030a030a030a030a0072,0x2120211031002100210030f020e020e020e042704270427042604260426030d,0x218021802170217039a039a03990399039803980214021402130213007b0212,0x21f021e0429039e0428039d039c039b021c008b021b008a021a008902190219,0x2240224031203a303a303a103a1039f039f031100980097022202210220021f,0x319031903180318042c042c042b042b042a042a031403140313031302260226,0x31f031f031f031f031e042f042f042e042e042e042d031b031b031a031a0319,0xbc00bb00bb00bb00ba00ba00ba00b900b900b9043004300430032103210320,0x434043304320432032803270326032503250325043104310431023602360235,0x3330332033204370437043704360435032e032d032d032d032c032c032c0434,0x33b033b033a033a03390338043a043a04390439043804380334033403330333,0x24503be03bd03bc03bb0341024302420340033f033f043d043d043c03b8043b,0x344024e0343024c024b043f03c2043e03c103c003bf02480247024603420245,0x3cc03cb03ca03c90254025302520251025003c803c703c603c503c403c3024f,0x3d2025b025a025a03d103d103d003cf03cf03ce025802580257025603cd03cc,0x10f010f010f010f010f010e010e010e010e010e025c025c025c03d303d303d2,0x3d80346034603460260026004400440044003d503d503d5025d025d010f010f,0x2640350034f034e034d034d034c034c034b034a0349034904410441044103d8,0x4450444044303dc044203560355035503540354035303530352035203510351,0x3e3026c013501350136013603e103e003e0013a026b035d035d035c035b035b,0x449044904480447044703620273027202720361036003600446044603e303e3,0x45004500368036803670367044f044e044d044c044b044b036403640363044a,0x36e04570457028e045604560455036b036b036b036a036a0454045304520451,0x299029802980298029702970297029602960296045803700370036f036f036e,0x373045a045a0459045904590372037203720372037103710371037103710299,0x2a0029f029e029d03fc03fc03fb03fa03fa03f9029c029c029b029b03730373,0x404040302a702a602a502a402a302a204020401040003ff03fe03fd02a102a0,0x2ae040d040c040b040a040902ad02ac02ab02aa02a902a80408040704060405,0x375037502b4045c045c040f045b040e040e019002b202b102b0037402af02ae,0x37a03790378037703760376045f045f045e045e045d019d019b019b02b602b6,0x1a901a9037c037c037b037b037b0461046104610460046001a401a301a30379,0x1b002d202d202d102d102d102d002d002d002cf04630463046201aa01aa01a9,0x1b701b601b601b6037e037e037d037d037d0465046504640464046401b001b0,0x38103800380037f037f037f04680468046704660466046601b901b801b801b8,0x3840384046b046b046a046a046901c401c301c3038303830382038201c00381,0x1d401d301d201d101d001cf01ce01cd01cc01cb02ea02ea038603850385]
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

def localPhase5 : Phase := ⟨192,32,294,6⟩
def refs5 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a038903880387046f046e046d046c,0x470001a0018001801df001601de001401dd001201dc001101db001001da000f,0x1e701e601e601e601e5038e038e038d038d038c038b04740474047304720471,0x1ea01ea01ea01e901e901e901e901e901e901e901e801e801e801e801e801e7,0x1ec01eb01eb01eb0023002300260026002500250025002501ea01ea01ea01ea,0x1f501f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec01ec,0x1fe01fe01fd01fd01fc01fb01fa01f901f801f801f701f701f601f601f501f5,0x4c004b004a004a0049004900480047020302020202004502010200004201ff,0x47500540053005200520051005100500050004f004e004e004d004d004c004c,0x208020802070206020502050392039103900390038f038f0478047804770476,0x69006800680068006600660065006400630063006200610061020a00600209,0x20b020b020b020b039503950395039403940393047b047b047a047a047a0479,0x426047c047c047c047c00730072007200720072007200720071007100710071,0x21202110211021002100210020f020e020e0397039703970396039603960396,0x218021802170217039a039a039903990398039804800480047f047e047d047d,0x21f021e039e039e039d039d039c039b04860485048404830482048102190219,0x2250224022303a403a303a203a103a0039f048c048b048a048904880487021f,0x491022c022b022b03a903a803a703a703a603a504900490048f048f048e048d,0x494049404930230022f022f022f03ab03ab03ab03aa03aa03aa049204920491,0x3ae04970497049704960496023203ad03ad03ad03ac03ac03ac049504950494,0x3b203b103b003b003b0049b049a0499049904980234023403af03af03af03ae,0x4a0049f023b03b403b403b403b303b303b3049e049e049e049d049c023803b2,0x4a404a404a304a304a204a203b703b703b603b603b503b504a104a104a004a0,0x4a903be03bd03bc03bb03bb04a804a704a704a604a503ba03ba03b903b803b8,0x4b004b004af04ae04ad03c203c203c103c103c003bf04ac04ab04aa04a904a9,0x3cc03cb03ca03c904b704b604b504b404b304b203c703c603c503c403c304b1,0x3d203d204bf04bf04be04be04bd03cf03cf03ce04bc04bc04bb04ba04b904b8,0x3d403d4010f010f010f010f010f010f010f010f0110025c025c03d303d303d2,0x3d604c304c204c204c104c104c003d503d403d403d403d403d403d403d403d4,0x120011e011e011c011c011b0263026302630262026203d903d803d703d703d6,0x3dd03dd03dc03db03da04c904c804c704c604c504c401220265012102640120,0x3e303e30446044604ce04ce04cd03e003df03de03de04cc04cc04cb04ca04ca,0x4d304d303e703e603e604d204d204d104d104d004cf027003e503e503e403e3,0x3ed03ed04da04da04d904d904d804d703ea03ea03e903e904d604d504d404d4,0x4df028d028d03f203f103f003f004de04de04dd04dc04db04db03ef03ef03ee,0x3f603f603f604e304e304e304e303f503f503f403f303f304e204e204e104e0,0x29b03f803f803f803f803f804e404e404e404e404e404e403f703f703f703f6,0x4ea04e904e804e703fc03fc03fb03fa03fa03f904e604e604e504e504e504e5,0x404040304f104f004ef04ee04ed04ec04020401040003ff03fe03fd04eb04ea,0x2ae040d040c040b040a040904f704f604f504f404f304f20408040704060405,0x4fd02b502b404100410040f040f040e040e04fc04fb04fa04f904f904f802ae,0x501050102bf02bf02be02be0414041304120412041104110500050004ff04fe,0x5030503050302c702c602c502c5041604160416041504150415050205020501,0x50705060506050502ce02ce02cd02cd02cd0419041804180417041704170504,0x509050802d502d402d402d402d302d302d3041b041b041a041a041a05070507,0x2de02dd02dd02dc02dc02dc041e041e041e041d041c041c050b050a050a050a,0x2e702e70421042104200420041f050f050e050e050d050d050c02df02de02de,0x46c046c01d301d301d101d101cf01ce01ce01cc01cc02eb02ea02e902e802e8]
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

def localPhase6 : Phase := ⟨192,32,300,12⟩
def refs6 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a038903880387046f046e046d046c,0x1a001a0018001801df001601de001401dd001201dc001101db001001da000f,0x1e701e601e601e601e5038e038e038d038d038c038b001e001e01e1001c01e0,0x1ea01ea01ea01e901e901e901e901e901e901e901e801e801e801e801e801e7,0x1ec01eb01eb01eb0023002300260026002500250025002501ea01ea01ea01ea,0x1f501f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec01ec,0x1fe01fe01fd01fd01fc01fb01fa01f901f801f801f701f701f601f601f501f5,0x46c046d046e046e0513051305120511051002020202004502010200004201ff,0x4750475051a05190519051805180517051705160515051505140514046c046c,0x208020802070206020502050392039103900390038f038f0478047804770476,0x4790523052305230522052205210520051f051f051e051d051d051c051b0209,0x525052505250525052403950395039403940393047b047b047a047a047a0479,0x426047c047c047c047c047c0527052705270527052705270526052605260526,0x52e052d052d052c052c052c052b052a052a0529052905290528052805280396,0x53505350534053405330533053205320531053105300530052f047e047d047d,0x53f053e053d053d053c053c053b053a05390538053704830482048105360536,0x54b054a0549054805470546054505440543054205410540048904880487053f,0x5540491055305530552055105500550054f054e054d054d054c048f048e048d,0x559055904930493055805580558055705570557055605560556055505550554,0x55f055e055e055e055d055d0496055c055c055c055b055b055b055a055a0559,0x56705660565056505650564056305620562056104980498056005600560055f,0x56e056d049f056c056c056c056b056b056b056a056a056a05690568049c0567,0x57605760575057505740574057305720571057105700570056f056f056e056e,0x58205810580057f057e057e057d057c057c057b057a05790579057805770577,0x58e058e058d058c058b058a058a058905880587058605850584058305820582,0x59e059d059c059b059a0599059805970596059505940593059205910590058f,0x5a705a70113011305a605a605a505a405a405a305a205a205a105a0059f059e,0x5a905a905a903d403d403d403d403d403d403d405a805a805a8025e011105a7,0x3d604c304c204c204c104c104c004c005a905a905a905a905a905a905a905a9,0x5aa011e011e011c011c011b0263026302630262026203d903d803d703d703d6,0x5b305b305b205b105b005af04c804c704c604c504c405ae05ad05ac05ab05aa,0x5b803e30446044604ce04ce04cd05b705b605b505b505b405b404cb04ca04ca,0x4d304d305be05bd05bd05bc05bc05bb04d104d004cf04cf05ba05ba05b905b8,0x5c205c205c104da04d904d904d804d705c005c005bf05bf04d604d504d404d4,0x4df04df04df05c705c605c505c504de04de04dd04dc04db04db05c405c405c3,0x5cc05cc03f604e304e304e304e305cb05cb05ca05c905c905c804e204e104e0,0x4e505ce05ce05ce05ce05ce04e404e404e404e404e404e405cd05cd05cd05cc,0x4ea04e904e804e705d205d205d105d005d005cf04e604e604e504e504e504e5,0x5da05d904f104f004ef04ee04ed04ec05d805d705d605d505d405d304eb04ea,0x5e105e005df040b040a040904f704f604f504f404f304f205de05dd05dc05db,0x4fd04fd05e405e305e305e205e2040e040e04fc04fb04fa04f904f904f805e1,0x501050105e805e805e705e705e605e504120412041104110500050004ff04fe,0x50305030503050305eb05ea05ea05e905e90416041504150415050205020501,0x5070506050605050505050505ec02cd02cd0419041804180417041704170504,0x5090508050805ed05ed02d402d302d302d3041b041b041a041a041a05070507,0x2de02dd02dd02dc02dc02dc041e041e041e041d041c041c050b050a050a050a,0x2e702e70421042104200420041f050f050e050e050d050d050c050c05ee02de,0x46c046c05f005f005ef01d101cf01ce01ce01cc01cc02eb02ea02e902e802e8]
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

def localPhase7 : Phase := ⟨224,32,294,6⟩
def refs7 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a038903880387046f046e046d046c,0x471001a02ec001801df001601de01de01dd01dd01dc01dc01db01db01da01da,0x1e601e601e601e601e5038e038e038d038c038c038b038b0474047304720471,0x2500250025002501ea01ea01ea01ea01ea01ea01e801e801e801e801e801e6,0x1ed002a002a0029002900290027002700270026002600260026002500250025,0x36003502ed003400340033003200310031002f002f002f002d002d002c002c,0x4100410040003f003e003e003d003d003c003b003a00390038003800370037,0x4c004b004a004a004900490048004700470046004600450045004400430042,0x5f102f002ef02ee02ee0046004600500050004f004e004e004d004d004c004c,0x2fb02fb02fa02f902f802f804250425042404230422042205f305f305f205f2,0x305030503040304030303030303030203020301030002ff02ff02fe02fd02fc,0x72007200720072007100710071020b020b020b05f605f605f605f505f505f4,0x5f805f705f705f705f7030c030b030b030b030a030a030a030a030a030a0072,0x2120211031002100210030f020e020e020e04270427042704260426042605f8,0x218021802170217039a039a039903990398039804800480047e047e047d052e,0x21f021e0429039e0428039d039c039b04860485048404830482048102190219,0x2240224031203a303a303a103a1039f039f05f9048b048a048904880487021f,0x5fc031903180318042c042c042b042b042a042a05fb05fb05fa05fa048d048d,0x5fe05fe05fe031f031e042f042f042e042e042e042d042d042d05fd05fd05fc,0x23502340234023403af03af00ba00b900b900b90430043004300600060005ff,0x434043304320432043206030602060106010601043104310431023602360235,0x6070606033204370437043704360435043506050605060506040604032c0434,0x60c060c060b060b060a0609043a043a04390439043804380608060806070607,0x4a903be03bd03bc03bb060e04a804a7060d04a504a5043d043d043c03b8043b,0x61104b0061004ae04ad043f03c2043e03c103c003bf04ac04ab04aa060f04a9,0x3cc03cb03ca03c904b704b604b504b404b304b203c703c603c503c403c304b1,0x3d203d204bf04bf04be04be04bd03cf03cf03ce04bc04bc04bb04ba04b904b8,0x3d403d4010f010f010f010f010f010f010f010f0110025c025c03d303d303d2,0x3d806130613061304c304c306120440044003d503d503d503d503d503d403d4,0x2640350034f034e034d034d034c034c034b034a0349034904410441044103d8,0x4450444044303dc044204420616061606150615061403530352035203510351,0x3e303e3044604460360036004cd03e003e0013a03de06190619061806170617,0x61d061d044804470447061c04d204d104d1061b061a03600446044603e303e3,0x4500450062406240623062306220621044d044c044b044b06200620061f061e,0x62804570457028e045604560455062706270627062606260625045304520451,0x29902990299029903f703f703f7029602960296045804580458062906290628,0x373045a045a045904590459062b062b062b062b062a062a0371037103710299,0x4ea04e904e804e703fc03fc03fb03fa03fa03f904e604e604e504e5062c062c,0x404040304f104f004ef04ee04ed04ec04020401040003ff03fe03fd04eb04ea,0x2ae040d040c040b040a040904f704f604f504f404f304f20408040704060405,0x62e037502b4045c045c040f045b040e040e04fc04fb04fa04f9062d04f802ae,0x63106300378037703760376045f045f045e045e045d045d062f062f04fe04fe,0x63406340633037c037b037b037b046104610461046004600460063206320630,0x2d3041b041b041a02d102d102d002d002d002cf046304630462046204620634,0x636063501b601b6037e037e037d037d037d0465046504640464046402d302d3,0x38103800380037f037f037f0468046804670466046604660638063706370637,0x3840384046b046b046a046a04690469063b063b063a063a0639038201c00381,0x46c063c01d301d201d101d001cf01ce01cd01cc01cb02ea02ea038603850385]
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

def localPhase8 : Phase := ⟨224,32,300,12⟩
def refs8 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a038903880387046f046e046d046c,0x1e0001a02ec001801df001601de01de01dd01dd01dc01dc01db01db01da01da,0x1e601e601e601e601e5038e038e038d038c038c038b01e2001e01e1001c01e0,0x2500250025002501ea01ea01ea01ea01ea01ea01e801e801e801e801e801e6,0x1ed002a002a0029002900290027002700270026002600260026002500250025,0x36003502ed003400340033003200310031002f002f002f002d002d002c002c,0x4100410040003f003e003e003d003d003c003b003a00390038003800370037,0x46c046d046e046e051305130512051105110046004600450045004400430042,0x5f105f1063f063e063e063d063d0517051705160515051505140514046c046c,0x2fb02fb02fa02f902f802f804250425042404230422042205f305f305f205f2,0x6480648064706470646064606460645064506440643064206420641064002fc,0x527052705270527052600710071020b020b020b05f605f605f605f505f505f4,0x5f805f705f705f705f705f7064a064a064a0649064906490649064906490527,0x52e052d064e052c052c064d052a052a052a064c064c064c064b064b064b05f8,0x53505350534053405330533053205320531053105300530064f047e047d052e,0x53f053e0651053d0650053c053b053a05390538053704830482048105360536,0x54a054a0653054705470545054505430543065205410540048904880487053f,0x65a05fc0659065906580658065706570656065606550655065405fa048d048d,0x660066005fe05fe065f065e065e065d065d065d065c065c065c065b065b065a,0x4990498049804980560056003af03ae03ae03ae066306630663066206620661,0x66a066906680668066806670666066506650665066406640664049a049a0499,0x67106700606066f066f066f066e066d066d066c066c066c066b066b0604066a,0x67a067a06790679067806770676067506740674067306730672067206710671,0x58205810580057f057e067f057d057c067e057a057a067d067d067c0577067b,0x684058e0683058c058b0682058a068105880587058605850584058306800582,0x59e059d059c059b059a0599059805970596059505940593059205910590058f,0x5a705a70113011305a605a605a505a405a405a305a205a205a105a0059f059e,0x5a905a905a903d403d403d403d403d403d403d405a805a805a8025e011105a7,0x3d806130613061304c304c306120612061204c004c004c004c004c005a905a9,0x5ab0350034f034e034d034d034c034c034b034a0349034904410441044103d8,0x68a0689068805b2068706870616061606150615061406140686068606850685,0x5b803e3044604460360036004cd05b705b7036205b5068b068b061806170617,0x61d061d068f068e068e068d05bc05bb04d1061b061a061a068c068c05b805b8,0x6940694069306240623062306220621069206910690069006200620061f061e,0x628069a069a04e0069906990698062706270627062606260625069706960695,0x4e404e40299029903f703f703f703f603f603f6069b069b069b062906290628,0x62c069d069d069c069c069c062b062b062b062b062a062a062a062a062a04e4,0x4ea04e904e804e705d205d205d105d005d005cf04e604e604e504e5062c062c,0x5da05d904f104f004ef04ee04ed04ec05d805d705d605d505d405d304eb04ea,0x5e105e005df040b040a040904f704f604f504f404f304f205de05dd05dc05db,0x62e062e05e4069f069f05e2069e040e040e04fc04fb04fa04f9062d04f805e1,0x631063006a306a206a106a106a006a0045e045e045d045d062f062f04fe04fe,0x63406340633063306a506a506a506a406a40461046004600460063206320630,0x2d3041b041b041a041a041a050702d002d002cf046304630462046204620634,0x63606350635063506a6037e037d037d037d0465046504640464046402d302d3,0x38103800380037f037f037f0468046804670466046604660638063706370637,0x3840384046b046b046a046a04690469063b063b063a063a0639063906a70381,0x46c063c05f006a805ef01d001cf01ce01cd01cc01cb02ea02ea038603850385]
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

def localPhase9 : Phase := ⟨192,32,312,12⟩
def refs9 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a038903880387046f046e046d046c,0x470047006ac06ac06ab06aa06a9001401dd001201dc001101db001001da000f,0x1e701e601e601e601e5038e038e038d038d038c038b04740474047304720471,0x1ea01ea01ea01e901e901e901e901e901e901e901e801e801e801e801e801e7,0x1ec01eb01eb01eb0023002300260026002500250025002501ea01ea01ea01ea,0x1f501f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec01ec,0x6af06af06ae06ae06ad01fb01fa01f901f801f801f701f701f601f601f501f5,0x46c046d046e046e0513051305120511051006b506b506b406b306b206b106b0,0x4750475051a05190519051805180517051705160515051505140514046c046c,0x6bd06bd06bc06bb06ba06ba06b906b806b706b706b6038f0478047804770476,0x6bf0523052305230522052205210520051f051f051e051d051d051c051b06be,0x52505250525052505240524052406c306c306c206c106c106c006c006c006bf,0x64b06c506c506c506c506c506c406c406c406c406c405270526052605260526,0x6ca06c906c906c806c806c806c706c606c60529052905290528052805280528,0x6cf06cf06ce06ce06cd06cd06cc05320531053105300530052f064f06cb06cb,0x6d906d806d706d706d606d606d506d405390538053706d306d206d106d006d0,0x6e506e406e306e206e106e006df06de06dd05420541054006dc06db06da06d9,0x554055406ef06ef06ee06ed06ec06ec06eb06ea06e906e906e8054c06e706e6,0x6f506f506f406f406f306f306f306f206f206f206f106f106f106f005550554,0x6fb06fa06fa06fa06f906f9055d06f806f806f806f706f706f706f606f606f5,0x7030702070107010701070006ff06fe06fe06fd0561056106fc06fc06fc06fb,0x70a070907090708070807080707070707070706070607060705070405680703,0x71207120711071107100710070f070f070e070d070c070c070b070b070a070a,0x71e071d071c071b071a071a0719071807180717071607150715071407130713,0x729072907280727072607250725072405890723072207210720071f071e071e,0x739073807370736073507340733073207310730072f072e072d072c072b072a,0x743074307420742074107410740073f073f073e073d073d073c073b073a0739,0x5a905a905a905a905a905a905a905a905a905a907440744074404c104c10743,0x3d604c304c204c204c104c104c004c005a905a905a905a905a905a905a905a9,0x7480747074607450745011a011901190119011701170116026103d703d703d6,0x7560756075507540753075207510750074f074e074d074c074b074a07490748,0x71e071e075f075f075e075e075d075c075b075a075a07590759075807570757,0x766076607650764076407630763076205bb076107600760071c071c071d071e,0x7710771077005c1076f076f076e076d076c076c076b076b076a076907680767,0x77b077b077b077a077907780778077707770776077507740774077307730772,0x783078305cc0782078207820782078107810780077f077f077e077e077d077c,0x787078607860786078607860785078507850785078507850784078407840783,0x790078f078e078d078c078c078b078a078a0789078807880787078707870787,0x5da05d9079d079c079b079a0799079807970796079507940793079207910790,0x6d906da06db07a207a107a0079f06dd06de06df06e006e106e2079e06e505db,0x7a607a607a506d305e305e205e206d406d407a406d607a306d706d706d806d9,0x7ae07ae07ad07ad07ac05e705e605e507ab07ab07aa07aa07a907a907a807a7,0x7b107b107b1050305eb05ea05ea05e905e905e907b007b007b007af07af07ae,0x7b60506050605050505050505ec05ec05ec07b507b407b407b307b307b307b2,0x5090508050805ed05ed05ed07b907b907b907b807b807b707b707b707b607b6,0x5ee07be07be07bd07bd07bd07bc07bc07bc07bb07ba041c050b050a050a050a,0x7bf02e70421042104200420041f050f050e050e050d050d050c050c05ee05ee,0x46c046c05f005f005ef05ef07c607c507c507c407c407c307c207c107c007c0]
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

def localPhase10 : Phase := ⟨192,32,324,12⟩
def refs10 : Array ℕ := #[0x7c907c807c701d601d601d501d5038a038a038903880387046f046e046d046c,0x470047006ac06ac06ab06aa06a907d207d107d007cf07ce07cd07cc07cb07ca,0x1e701e601e601e601e5038e038e038d038d038c038b04740474047304720471,0x1ea01ea01ea01e901e901e901e901e901e901e901e801e801e801e801e801e7,0x1ec01eb01eb01eb0023002300260026002500250025002501ea01ea01ea01ea,0x7d301f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ec01ec,0x6af06af06ae06ae06ad07d907d807d707d607d607d507d507d407d407d307d3,0x46c046d046e046e0513051305120511051006b506b506b406b306b206b106b0,0x7dd07dd07dc07db07db07da07da0517051705160515051505140514046c046c,0x6bd06bd06bc06bb06ba06ba06b906b806b706b706b606b607e007e007df07de,0x6bf07e707e707e707e607e607e507e407e307e307e207e107e1051c051b06be,0x7e907e907e907e907e807e807e806c306c306c206c106c106c006c006c006bf,0x7ec07eb07eb07eb07eb06c506c406c406c406c406c406c407ea07ea07ea07ea,0x7f007ef07ef06c806c806c806c706c606c607ee07ee07ee07ed07ed07ed07ed,0x7f707f707f607f606cd06cd06cc06cc07f507f507f407f407f307f207f107f1,0x5e104f804f904f904fb06d606d506d407fc05e207fb05e307fa07f907f807f8,0x5dc07fe07fd05de04f204f304f404f504f6079f07a007a107a205df05e005e1,0x80608060805080508040803080208020801080006e906e906e806e805da07ff,0x80c080c080b080b080a080a080a080908090809080808080808080706f00806,0x8120811081108110810081006f9080f080f080f080e080e080e080d080d080c,0x81a08190818081808180817081608150815081406fd06fd0813081308130812,0x8220821082108200820081f081e081e081e081d081d081d081c081b081b081a,0x82908290828082808270827082608260825070e082408240823082308220822,0x5b805b905ba0832083108310830082f082f082e082d082c082c082b082a082a,0x83d083d083c083b083a08390839083808380837083608350834083305b805b8,0x84d084c084b084a0849084808470846084508440843084208410840083f083e,0x858085808570857085608560855085408540853085208510850084f084e084d,0x5a905a905a905a905a905a905a905a905a905a907440744074404c104c10858,0x1140260025f025f025e025e03d503d503d405a905a905a905a905a905a905a9,0x86108600860085f085f085e085d085d085d085c085c085b085a085901150114,0x86f086f086e086d086c086b086a086908680867086608650864086308620861,0x582058208780878087708770876087508740873087308720872087108700870,0x8820882088108800880087f087f087e087e087d087c087b087a087a08790582,0x88d088d088c088c088b088a0889088808870887088608860885088408830768,0x897089708970896089508940894089308930892089108900890088f088f088e,0x89f089f0783089e089e089e089e089d089d089c089b089b089a089a08990898,0x8a308a208a208a208a208a208a108a108a108a108a108a108a008a008a0089f,0x8ac08ab08aa08a908a808a808a708a608a608a508a408a408a308a308a308a3,0x6e708b708b608b508b408b308b208b108b008af08ae07940793079208ad08ac,0x6d906da06db06dc05400541054205430544054505460547054808b9054b08b8,0x8bb07a607a506d306d305380538053a053a08ba053c0650053d053d053e053f,0x7ae07ae07ad07ad07ac07ac08c208c108c008c008bf08bf08be08be08bd08bc,0x7b107b107b107b108c708c608c608c508c508c508c408c408c408c308c307ae,0x7b608cd08cd08cc08cc08cc08cb08cb08cb08ca08c908c908c807b307b307b2,0x8d108d008d008cf08cf08cf08ce07b907b907b807b807b707b707b707b607b6,0x5ee07be07be07bd07bd07bd07bc07bc07bc07bb07ba07ba08d308d208d208d2,0x7bf07bf08da08da08d908d908d808d708d608d608d508d508d4050c05ee05ee,0x46c046c05f005f005ef05ef07c607c507c507c407c407c307c207c107c007c0]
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

def localPhase11 : Phase := ⟨224,32,312,12⟩
def refs11 : Array ℕ := #[0x1d901d801d701d601d601d501d5038a038a038903880387046f046e046d046c,0x471047008db06ac06ab06aa06a901de01dd01dd01dc01dc01db01db01da01da,0x1e601e601e601e601e5038e038e038d038c038c038b038b0474047304720471,0x2500250025002501ea01ea01ea01ea01ea01ea01e801e801e801e801e801e6,0x1ed002a002a0029002900290027002700270026002600260026002500250025,0x36003502ed003400340033003200310031002f002f002f002d002d002c002c,0x8df08df08de08dd08dc003e003d003d003c003b003a00390038003800370037,0x46c046d046e046e05130513051205110511063d063d06b406b408e108e006b1,0x5f105f1063f063e063e063d063d0517051705160515051505140514046c046c,0x8e908e908e808e708e608e608e508e508e408e308e2042205f305f305f205f2,0x8eb0648064706470646064606460645064506440643064206420641064008ea,0x52705270527052705260526052605250525052508ee08ee08ee08ed08ed08ec,0x8f208f108f108f108f108f108f008f008f008ef08ef06490649064906490527,0x6ca06c908f406c806c808f306c606c606c6064c064c064c064b064b064b08f2,0x6cf06cf06ce06ce06cd06cd06cc05320531053105300530064f064f06cb06ca,0x6d906d808f506d707a306d606d506d405390538053706d306d206d106d006d0,0x6e406e408f606e106e106df06df06dd06dd06520541054006dc06db06da06d9,0x65a065a08fc08fc08fb08fb08fa08fa08f908f908f808f808f7065406e606e6,0x90209020660066009010900090008ff08ff08ff08fe08fe08fe08fd065b065a,0x56205610561056106fc06fc0560055f055f055f090509050905090409040903,0x90c090b090a090a090a09090908090709070907090609060906056305630562,0x913091209120911091109110910090f090f090e090e090e090d090d066b090c,0x91c091c091b091b091a09190918091809170916091509150914091409130913,0x71e071d071c071b071a092107190718092007160716091f091f091e0713091d,0x926072909250727072609240725092305890723072207210720071f0922071e,0x739073807370736073507340733073207310730072f072e072d072c072b072a,0x743074307420742074107410740073f073f073e073d073d073c073b073a0739,0x5a905a905a905a905a905a905a905a905a905a907440744074404c104c10743,0x3d806130613061304c304c306120612061204c004c004c004c004c005a905a9,0x749092d092c092b092a092a09290929092809270348034803470441044103d8,0x13f09360935075509340934093309330932093109300930092f092f092e092e,0x71e071e075f075f061a061a075d075c075c061c075a09390939093809370937,0x93f093f093e093d093d093c0763076205bb093b093a093a075f075f071e071e,0x94a094a09490693094809480947094609450944094309430942094209410940,0x95509540954077c095309530952095109510950094f094f094e094d094c094b,0x785078504e404e405cd05cd05cd05cc05cc05cc095809580958095709560955,0x95d095c095c095b095b095b095a095a095a095a095909590959095909590785,0x790078f078e078d078c078c078b078a078a07890788078807870787095d095d,0x5da05d9079d079c079b079a0799079807970796079507940793079207910790,0x6d906da06db07a207a107a0079f06dd06de06df06e006e106e2079e06e505db,0x95f095f07a5095e069f05e2069e06d406d407a406d607a306d708f506d806d9,0x967096609650964096306a106a006a009620962096109610960096007a707a7,0x96b096b096a063306a506a506a506a406a406a4096909690969096809680966,0x7b9041b041b041a041a041a0507050705070506096d096d096c096c096c096b,0x63606350635063506a606a6097009700970096f096f096e096e096e07b907b9,0x976097509750974097409740973097309720971097104660638063706370637,0x9770384046b046b046a046a04690469063b063b063a063a0639063906a70976,0x46c063c05f006a805ef097c07c607c5097b07c4097a07c207c2097909780978]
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

def localPhase12 : Phase := ⟨224,32,324,12⟩
def refs12 : Array ℕ := #[0x7c907c807c701d601d601d501d5038a038a038903880387046f046e046d046c,0x471047008db06ac06ab06aa06a906a907d107d107cf07cf07cd07cd07cb07cb,0x1e601e601e601e601e5038e038e038d038c038c038b038b0474047304720471,0x2500250025002501ea01ea01ea01ea01ea01ea01e801e801e801e801e801e6,0x1ed002a002a0029002900290027002700270026002600260026002500250025,0x97d003502ed003400340033003200310031002f002f002f002d002d002c002c,0x8df08df08de08dd08dc08dc098409840983098209810980097f097f097e097e,0x46c046d046e046e05130513051205110511063d063d06b406b408e108e006b1,0x9880988098709860986098509850517051705160515051505140514046c046c,0x8e908e908e808e708e608e608e508e508e408e308e208e2098a098a09890989,0x8eb08eb09900990098f098f098f098e098e098d098c098b098b0641064008ea,0x6c406c406c406c407ea07ea07ea05250525052508ee08ee08ee08ed08ed08ec,0x992099109910991099108f108f008f008f008ef08ef08ef08ef08ef08ef06c4,0x7f007ef099406c806c808f306c606c606c609930993099307ec07ec07ec0992,0x7f707f707f607f606cd06cd06cc06cc07f507f507f407f407f207f207f107f0,0x5e104f8062d04f904fa06d606d506d407fc05e207fb05e307fa07f907f807f8,0x7fe07fe099604f204f204f404f404f604f6099507a007a107a205df05e005e1,0x99b099b099a099a09990999099809980997099708f808f808f708f707ff07ff,0x9a109a10902090209a0099f099f099e099e099e099d099d099d099c08fd099b,0x6fe06fd06fd06fd0813081306fc06fb06fb06fb09a409a409a409a309a309a2,0x9ab09aa09a909a909a909a809a709a609a609a609a509a509a506ff06ff06fe,0x9b309b209b209b109b109b009af09ae09ae09ad09ad09ad09ac09ac09ac09ab,0x9bb09bb09ba09ba09b909b809b709b709b6091709b509b509b409b409b309b3,0x5b805b905ba0832083109c00830082f09bf082d082d09be09be09bd082a09bc,0x9c5083d09c4083b083a09c3083909c208380837083608350834083309c105b8,0x84d084c084b084a0849084808470846084508440843084208410840083f083e,0x858085808570857085608560855085408540853085208510850084f084e084d,0x5a905a905a905a905a905a905a905a905a905a907440744074404c104c10858,0x2610346034603460260026004400440044004c004c004c004c004c005a905a9,0x86209cf09ce09cd09cc09cb09ca09ca09c909c809c709c709c609c603470261,0x36309d709d6086e09d509d509d409d409d3093209d209d209d109d109d009d0,0x582058208780878093a093a087608750875068d087309da09da09d909d809d8,0x9e109e109e009df09df09de087f087e087e09dd09dc09db0878087805820582,0x9ed09ed09ec09ec09eb09ea09e909e809e709e609e509e509e409e409e309e2,0x9f709f609f6089809f509f509f409f309f309f309f209f209f109f009ef09ee,0x8a108a10785078507840784078407830783078309f909f909f909f8095709f7,0x9fe09fd09fd09fc09fc09fc09fb09fb09fb09fb09fa09fa09fa09fa09fa08a1,0x8ac08ab08aa08a908a808a808a708a608a608a508a408a408a308a309fe09fe,0x6e708b708b608b508b408b308b208b108b008af08ae07940793079208ad08ac,0x6d906da06db06dc05400541054205430544054505460547054808b9054b08b8,0xa00095f07a5095e095e053809ff053a053a08ba053c0650053d0651053e053f,0x967096609650964096309630a040a040a030a030a020a020a010a0108bc08bc,0x96b096b096a096a0a080a080a080a070a070a070a060a060a060a050a050966,0x7b907b807b807b707b707b707b607b607b608cd0a0a0a0a0a09096c096c096b,0xa0e0a0d0a0d0a0d0a0c0a0c0a0b09700970096f096f096e096e096e07b907b9,0x976097509750974097409740973097309720971097109710a100a0f0a0f0a0f,0x97709770a160a160a150a150a140a140a130a130a120a120a11063906a70976,0x46c063c05f006a805ef097c07c607c5097b07c4097a07c207c2097909780978]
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

def localPhase13 : Phase := ⟨192,64,336,12⟩
def refs13 : Array ℕ := #[0x7c807c80a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a17004a004b046c,0xa250a2506ac0a2406aa0a2307d20a2207d007d007ce07ce07cc07cc07ca07ca,0xa2a0a2a0a2a0a2a0a290a290a29038c0a280a2804740a270a2704720a260470,0x26002600260026002500250025002500250025002400240023002300230a2a,0x2c002b002a002a002a00290028002800270027002700270027002600260026,0x97d0a310a310a300a300a2f0a2e0a2e0a2d0a2c0a2b0a2b0305002d002d002c,0x8df08df08de08dd08dc08dc098409840983098209810980097f097f097e097e,0x10002046e05130513051205110511063d063d06b406b408e108e006b1,0x7dd07dd07dc07db07db07da07da0a350a350a340a330a330a320a3200000000,0xa3b0a3b0a3a0a390a380a380a370a370a3606b706b606b607e007e007df07de,0xa3f0a3f0a3f0a3e07e607e607e507e407e307e307e207e107e10a3d0a3d0a3c,0xa4607e907e807e807e80a450a450a450a450a440a430a420a420a420a410a40,0x7ed07eb07eb07eb07eb07eb0a480a470a470a470a470a470a470a470a460a46,0x7f10a4f0a4f0a4e0a4e0a4e0a4d0a4c0a4c0a4b0a4b0a4b0a4a0a4a0a4907ed,0x2b707f70a5807f60a570a560a550a550a540a540a530a530a520a520a510a50,0x2ae02af037402b002b104fb04fc040e040e040f040f041004100a5a02b50a59,0x40604060a5b040802a802a904f404f504f604f70409040a040b040c040d02ae,0xa620a620a610a610a600a600a5f0a5f0a5e0a5e0a5d0a5d04f10a5c04040404,0xa6a08960a690a690a680a680a680a670a660a660a650a650a650a640a630a62,0xa710a700a700a700a6f0a6f0a6e0a6e0a6e0a6d0a6c0a6c0a6c0a6b0a6b0a6a,0xa790a780a770a770a760a760a750a740a740a740a7308140a720a720a720a71,0xa810a800a800a7f0a7f0a7e0a7d0a7d0a7d0a7c0a7c0a7c0a7b0a7a0a7a0a79,0xa890a890a880a880a870a870a860a860a850a850a840a840a830a830a820a82,0x3e303e403e50a930a920a920a910a900a900a8f0a8e0a8d0a8d0a8c0a8b0a8a,0xaa20aa10aa00a9f0a9e0a9d0a9c0a9b0a9a0a990a980a970a960a950a9403e3,0xab20ab10ab00aaf0aae0aad0aac0aab0aaa0aa90aa80aa70aa60aa50aa40aa3,0x858085808570857085608560855085408540853085208520ab50ab40ab30ab2,0x3d403d403d403d403d405a905a905a905a905a907440744074404c104c10858,0x4bf01120112011101110110010f010f010f010f03d403d403d403d403d403d4,0xac10ac00abf0abe0abd0abc0abb0abb0aba0ab90ab80ab80ab70ab70ab60ab6,0xacc0acc0acb0acb0aca0ac90ac80ac70ac60ac60ac50ac40ac30ac30ac20ac2,0x4a904a90ad50ad50ad40ad40ad30ad20ad10ad00ad00acf0acf0ace0acd0acd,0xade0add0adc0adb0adb0ada0ad90ad80ad80ad70ad609dc0ad50ad504a904a9,0xae90ae90ae80ae80ae70ae70ae60ae50ae40ae30ae20ae20ae10ae10ae00adf,0xaf20af20af10af10af00af00aef0a660a670a670aee0aee0aed0aec0aeb0aea,0xaf70af708a108a108a108a108a008a008a0089f0af60af50af50af409f80af3,0xafb0afa0afa0af90af90af90af80af80af80af80af80af80af80af70af70af7,0xb030b020b010b000aff0aff0afe08a608a608a50afd0afd0afc0afc0afb0afb,0x48e0b110b100b0f0b0e0b0d0b0c0b0b0b0a0b090b080b070b060b050b040b03,0x53f048704880489048a048b048c039f03a003a103a203a3054808b9054b0b12,0xa000a000b170b160b1604850b15039b0b140b13039d0428039e0651053e053f,0xb1f0b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b190a010a0108bc0b18,0xb220b220b220b210b200b200b2007e407e40a070a060a060a060a050a050b1f,0x8ce0b230b2307b707b707b707b607b607b608cd0a0a0a0a0a090a090a090b22,0xa0e0a0d0a0d0a0c0a0c0a0c0a0b0a0b0a0b0b250b250b250b240b2408ce08ce,0xb2a0b290b290b280b280b280b270b270b260971097109710a100a0f0a0f0a0f,0x97709770a160a160a150a150a140a140a130a130b2c0b2c0b2b0b2b0b2a0b2a,0x46c063c05f006a805ef097c07c607c5097b07c4097a07c207c2097909780978]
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

def localPhase14 : Phase := ⟨192,64,348,12⟩
def refs14 : Array ℕ := #[0x7c807c80a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a17004a004b004c,0xa250a2506ac0a2406aa0a2307d20a2207d007d007ce07ce07cc07cc07ca07ca,0xa2a0a2a0a2a0a2a0a290a290a29038c0a280a2804740a270a2704720a260470,0x26002600260026002500250025002500250025002400240023002300230a2a,0xb3003080b2f0b2f0b2f0b2e030903090b2d0027002700270027002600260026,0x97d0a310a310a300a300a2f0a2e0a2e0a2d0a2c0a2b0a2b0305030603060b30,0x8df08df08de08dd08dc08dc098409840983098209810980097f097f097e097e,0x1000200020b360b360b350b340b34098509850b330b330b320b3106b1,0xb390b390b380b370b3707da07da0a350a350a340a330a330a320a3200000000,0xa3b0a3b0a3a0a390a380a380a370a370a360a360b3d0b3d0b3c0b3c0b3b0b3a,0xa3f0a3f0a3f07b108c708c70b420a070b410b410b400b3f0b3f0b3e0b3e0a3c,0xa460a460b470b470b470b460b460b460b460b450b440b430b430a420a410a40,0xa490b4a0b4a0b4a0b4a0b4a0b490b480b480b480b480a470a470a470a460a46,0xa500b4f0b4f0b4e0b4e0b4e0b4d0b4c0b4c0b4b0b4b0b4b0a4a0a4a0a490a49,0xb590b580b570b560b550b540b530b530b520b520b510b510b500a520a510a50,0x18a018b037402b002b102b20190019201920194019402b302b30b5c0b5b0b5a,0x17c017c0b5d017e017f018002aa02ab02ac02ad01850186018701880189018a,0xb640b640b630b630b620b620b610b610b600b600b5f0b5f02a70b5e017a017a,0xb68077a0896089608950895089509f30b670b670b660b660b660b650a640b64,0xb700b6f0b6f0b6f0b6e0b6e0b6d0b6c0b6c0b6b0b6a0b6a0b6a0b690b690b68,0xb790b780b770b770b760b760b750b740b740b740b730b730b720b710b710b70,0xb820b810b810b800b800b7f0b7e0b7e0b7d0b7c0b7c0b7c0b7b0b7a0b7a0b79,0xb8b0b8b0b8a0b890b880b880b870b870b860b860b850b850b840b840b830b83,0x26c026d026e0b950b940b940b930b920b920b910b900b8f0b8f0b8e0b8d0b8c,0xba40ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9b0b9a0b990b980b970b96026c,0xab20ab10ab00aaf0aae0aad0aac0bad0bac0bab0baa0ba90ba80ba70ba60ba5,0x743085808570857085608560855085408540853085208520ab50ab40ab30ab2,0x10f010f010f010f010f010f03d403d403d403d405a805a805a8025e025e0743,0x25a0bae0bae03d303d3025c010e010e010e010e010e010e010e010f010f010f,0xbb90bb80bb70bb60bb50bb50bb40bb40bb30bb20bb10bb10bb00bb00baf0baf,0xbc50bc50bc40bc30bc20bc10bc00bbf0bbe0bbe0bbd0bbc0bbb0bbb0bba0bba,0x24502450bce0bce0bcd0bcd0bcc0bcb0bca0bc90bc90bc80bc80bc70bc60bc6,0xbd70bd70bd60bd50bd50bd40bd30bd20bd20bd10bd00bd00bcf0bce02450245,0xbe20be20be10be10be00be00bdf0bde0bdd0bdc0bdb0bdb0bda0bda0bd90bd8,0xbec0bec0beb0beb0bea0bea0be90be8080908090be70be70be60be50be40be3,0xbf40bf40bf30bf30bf30bf30bf20bf20bf20bf10bf00bef0bef0bee0af40bed,0xbf70bf60bf60af90af90af90bf50bf50bf50bf50bf50bf50bf50bf40bf40bf4,0xc010c000bff0bfe0bfd0bfd0bfc0bfb0bfb0bfa0bf90bf90bf80bf80bf70bf7,0x2270c0b00a40c0a0c090c080c070c060b0a0b090b080c050c040c030c020c01,0x21f022002210222009700980099009a009b03a103a203a303a40c0d02250c0c,0xc110c110c100c0f0c0f008b0c0e039b0b140b13039d0428039e0429021e021f,0xc180c180c170c170c160b1d0b1c0b1c0b1b0b1b0b1a0c150c140c140c130c12,0xb220b220b220b210b200b200b2007e407e407e4098b098b098b0c190c190c18,0x8ce0b230b230c1e0c1e0c1e0c1d0c1d0c1d0c1c0c1b0c1b0c1a0c1a0c1a0b22,0xc210c200c200c1f0c1f0a0c0a0b0a0b0a0b0b250b250b250b240b2408ce08ce,0xb2a0b290b290b280b280b280b270b270b260c240c240c240c230c220c220c22,0x97709770a160a160a150a150a140a140a130a130b2c0b2c0b2b0b2b0b2a0b2a,0x4c0c2e0c2d0c2c0c2b0c2a0c290c280c270c260c2507c207c2097909780978]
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

def localPhase15 : Phase := ⟨192,64,360,12⟩
def refs15 : Array ℕ := #[0x7c807c80a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a17004a004b004c,0xa250a2506ac0a2406aa0a2307d20a2207d007d007ce07ce07cc07cc07ca07ca,0xa2a0a2a0a2a0a2a0a290a290a29038c0a280a2804740a270a2704720a260470,0xc300c300c300c300c2f00250025002500250025002400240023002300230a2a,0xb3003080b2f0b2f0b2f0b2e030903090b2d0b2d0b2d0b2d0b2d0c300c300c30,0x97d0a310a310a300a300a2f0a2e0a2e0a2d0a2c0a2b0a2b0305030603060b30,0xc380c380c370c360c350c350c340c340c330c320c310980097f097f097e097e,0xc3a0001000200020b360b360b350b340b34098509850b330b330b320b310c39,0xb390b390b380b370b370c3f0c3f0c3e0c3e0c3d0c3c0c3c0c3b0c3b0c3a0c3a,0xc460c460c450c440c430c430c420c420c410c410c400b3d0b3c0b3c0b3b0b3a,0xc4a0c4a0c4a050305eb05eb0c4906a40c480b410b400b3f0b3f0b3e0b3e0c47,0xc4f0c4f0c4e0c4e0c4e0c4d0c4d0b460b460b450b440b430b430b430c4c0c4b,0xc530c520c520c520c520c520c510c500b480b480b480b480b480b480c4f0c4f,0xc590c580c580c570c570c570c560c550c550b4b0b4b0b4b0c540c540c530c53,0xb590c630c620c610c600c5f0c5e0c5e0c5d0c5d0c5c0c5c0c5b0b500c5a0c59,0xc6a0c69018c018d018e018f0c680c670c670c660c660c650c650c640b5b0b5a,0xc740c740c730c720c710c7001810182018301840c6f0c6e0c6d0c6c0c6b0c6a,0xc7c0c7c0c7b0c7b0c7a0c7a0c790c790c780c780c770c7701780c760c750c75,0xc8005c705c7077a07790779077909510c7f0c7f0c7e0c7e0c7e0c7d0b650c7c,0xc870c860c860c860c850c850c840c840c840c830c820c820c820c810c810c80,0xc8f0c8e0c8d0c8d0c8c0c8c0c8b0c8a0c8a0c8a0c890c890c880b720b720c87,0xc970c960c960c950c950c940c930c930b7e0c920c920c920c910c900c900c8f,0xca00ca00c9f0b8a0c9e0c9e0c9d0c9d0c9c0c9c0c9b0c9b0c9a0c9a0c990c98,0x1340cac0cab0caa0ca90ca90ca80ca70ca70ca60ca50ca40ca40ca30ca20ca1,0xba40ba30ba20cb80cb70cb60cb50cb40cb30cb20cb10cb00caf0cae0cad0134,0xab20ab10ab00aaf0aae0aad0aac0bad0bac0bab0baa0ba90ba80ba70ba60ba5,0x5a705a707420742074107410740073f073f073e0851085108500ab40ab30ab2,0x10e010e010e010e010e010e010e010e010e010f0110011001100111011105a7,0x1080cb90cb9010a010b010c010d010d010d010d010d010d010d010e010e010e,0xcc40cc30cc20cc10cc00cc00cbf0cbf0cbe0cbd0cbc0cbc0cbb0cbb0cba0cba,0xcd00cd00ccf0bc40cce0ccd0ccc0ccb0cca0cca0cc90cc80cc70cc70cc60cc5,0xdf00df0bcf0bcf0cd80cd80cd70cd60cd50cd40cd40cd30cd30cd20cd10cd1,0xce10ce10ce00cdf0cdf0cde0cdd0cdc0cdc0cdb0cda0cda0cd90cd900df00df,0xcec0cec0ceb0ceb0cea0cea0ce90ce80ce70ce60ce50ce50ce40ce40ce30ce2,0xcf40cf40cf30cf30cf20cf20cf10cf006f206f20cef0cef099d099c0cee0ced,0xbf40bf40cfb0cfb0cfb0cfb0cfa0cfa0cfa0cf90cf80cf70cf70cf60bee0cf5,0xd000cff0cff0cfe0cfe0cfe0cfd0cfd0cfd0cfd0cfd0cfd0cfd0cfc0cfc0bf4,0xd080d070d060d050bfd0bfd0bfc0d040d040d030d020d020d010d010d000d00,0xa20d130d120d110d100c080c070c060d0f0d0e0d0d0d0c0d0b0d0a0d090d08,0x93009400950222009700980099009a009b009c009d009e009f0d1500a10d14,0xd170c110c100c0f0c0f008b0c0e008c0d16008d008e008f0090009100920093,0xc180c180c170c170c160c160d1e0d1e0d1d0d1d0d1c0d1b0d1a0d1a0d190d18,0xd210d210d210d200d1f0d1f0d1f0520052005200642098b098b0c190c190c18,0xd220b230b230c1e0c1e0c1e0c1d0c1d0c1d0c1c0c1b0c1b0c1a0c1a0c1a0d21,0xc210c200c200c1f0c1f0c1f0d250d250d250d240d240d240d230d230d220d22,0xb2a0b290b290b280b280b280b270b270b260c240c240c240c230c220c220c22,0xd290d290d280d280d270d270d260a140a130a130b2c0b2c0b2b0b2b0b2a0b2a,0x4c0c2e0c2d0c2c0c2b0c2a0c290c280c270c260c250d2c0d2c0d2b0d2a0d2a]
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

def localPhase16 : Phase := ⟨192,64,372,12⟩
def refs16 : Array ℕ := #[0x7c807c80a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a17004a004b004c,0xa250a2506ac0a2406aa0a2307d20a2207d007d007ce07ce07cc07cc07ca07ca,0x220a2a0a2a0a2a0a290a290a29038c0a280a2804740a270a2704720a260470,0xc300c300c300c300c2f0c2f0c2f0c2f0c2f0c2f0d2e0d2e0d2d0d2d0d2d0022,0xb3003080b2f0b2f0b2f0b2e030903090b2d0b2d0b2d0b2d0b2d0c300c300c30,0xd330d320d320d310d310d300d2f0a2e0a2d0a2c0a2b0a2b0305030603060b30,0xc380c380c370c360c350c350c340c340c330c320c310d360d350d350d340d34,0xc3a0d3d0d3c0d3c0d3b0d3b0d3a0d390d390d380d380d370d370b320b310c39,0xd410d410d400d3f0d3f0d3e0d3e0c3e0c3e0c3d0c3c0c3c0c3b0c3b0c3a0c3a,0xd480d480d470d460d450c430c420c420c410c410c400c400d440d440d430d42,0xd4d0d4d0d4d050305eb05eb0c4906a40c480c480d4c0d4b0d4b0d4a0d4a0d49,0xd540d540d530d530c4e0c4d0c4d0c4d0c4d0d520d510d500d500d500d4f0d4e,0xd560d550d550d550d550c520c510c500c500c500c500c500c500c500d540d54,0xd5d0d5c0d5c0d5b0d5b0d5b0d5a0d590d590d580d580d580d570d570d560d56,0xd660d650d640d630d620d610d600d600d5f0d5f0c5c0c5c0c5b0c5b0d5e0d5d,0xd730d720d710d700d6f0d6e0d6d0d6c0d6c0d6b0d6b0d6a0d6a0d690d680d67,0xd810d810d800d7f0d7e0d7d0d7c0d7b0d7a0d790d780d770d760d750d740d73,0xd8a0d8a0d890d890d880d880d870d870d860d860d850d850d840d830d820d82,0xd8e03f203f203f203f105c605c609500d8d0d8d0d8c0d8c0d8c0d8b0d8b0d8a,0xd950d940d940d940d930d930d920d920d920d910d900d900d900d8f0d8f0d8e,0xd9e0d9d0d9c0d9c0d9b0d9b0d9a0d990d990d990d980d980d970d970d970d96,0xda70da60da60da50da50da40da30da30da30da20da20da10da00d9f0d9f0d9e,0xdaf0daf0dae0dae0dad0dad0dac0dac0dab0dab0daa0daa0da90da90da80c99,0xdbc0dbb0dba0db90db80db80db70db60db60db50db40db30db30db20db10db0,0xba40ba30ba20cb80cb70cb60cb50cb40cb30cb20cb10cb00caf0cae0cad0dbc,0x84d084c084b084a084908480dbd0aab0aaa0bab0baa0ba90ba80ba70ba60ba5,0x3d203d204bf04bf04be05a605a50dbf0dbf0dbe073d073d073c073b084e084d,0x10d010d010d010d010d010d010d010d010d010e025c025c025c03d303d303d2,0xdc40dc30dc30dc2010a0dc10dc00dc00dc00dc00dc00dc00dc00dc00dc00dc0,0xdd00dcf0dce0dcd0dcc0dcc0dcb0dcb0dca0dc90dc80dc70dc60dc60dc50dc5,0xddb0ddb0dda0dda0dd90dd80dd70dd60dd50dd50dd40dd30dd20dd20dd10cc6,0xde50de50cd90cd90de40de40de30de20de10de00ddf0dde0dde0ddd0ddc0ddc,0xdee0dee0ded0dec0dec0deb0dea0de90de90de80de70de70de60de60de50de5,0xdf90df90df80df80df70df70df60df50df40df30df20df20df10df10df00def,0xe010e010e000e000dff0dff0dfe0dfd055705570dfc0dfc08fe08fd0dfb0dfa,0xcfc0cfc0e060e060e060e060e050e050e050e040e030cf70cf70cf60cf60e02,0xd000cff0cff0e090e090e090e080e080e080e080e080e080e080e070e070cfc,0xe110d070d060d050e100e100e0f0e0e0e0e0e0d0e0c0e0c0e0b0e0b0e0a0e0a,0xa20d130d120d110d100e1b0e1a0e190e180e170e160e150e140e130e120e11,0x930094009500960e260e250e240e230e220e210e200e1f0e1e0e1d0e1c0d14,0xd170d170e300e2f0e2f0e2e0e2d0e2c0e2b0e2a0e290e280e27009100920093,0xd340d340e330e330e320e320e310d1e0d1d0d1d0d1c0d1b0d1a0d1a0d190d18,0xd210d210d210d200d1f0d1f0d1f052005200520064206420642064106410d34,0xd220e390e390e380e380e380e370e370e370e360e350e350e340c1a0c1a0d21,0xc210c200c200c1f0c1f0c1f0d250d250d250d240d240d240d230d230d220d22,0xe3b0e3a0e3a0b280b280b280b270b270b260c240c240c240c230c220c220c22,0xd290d290d280d280d270d270d260d260e3e0e3e0e3d0e3d0e3c0e3c0e3b0e3b,0x4c0c2e0c2d0c2c0c2b0c2a0c290c280c270c260c250d2c0d2c0d2b0d2a0d2a]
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

def localPhase17 : Phase := ⟨192,64,384,12⟩
def refs17 : Array ℕ := #[0x7c807c80a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a17004a004b004c,0xa250a2506ac0a2406aa0a2307d20a2207d007d007ce07ce07cc07cc07ca07ca,0x220022002200220021002100210020001f001f001e001d001d04720a260470,0xc300c300c300c300c2f0c2f0c2f0c2f0c2f0c2f0d2e0d2e0d2d0d2d0d2d0022,0xe4005f60e3f0b2f0b2f0b2e030903090b2d0b2d0b2d0b2d0b2d0c300c300c30,0xd330d320d320d310d310d300d2f0d2f0e430e420e410e41064805f405f40e40,0xe490e490e480e470e460e460e450e450e440c320c310d360d350d350d340d34,0x93009200910d3c0d3b0d3b0d3a0d390d390d380d380d370d370e4c0e4b0e4a,0xe510d410d400d3f0d3f0d3e0d3e0e500e500e4f0e4e0e4e0e4d0e4d00930093,0xd480d480d470d460d450d450e570e570e560e560e550e550e540e540e530e52,0xd4d0d4d0d4d02c702c602c60e5c04610e5b0e5b0e5a0e590e590e580e580d49,0xe630d540d530d530d530e620e620e620e620e610e600e5f0e5f0e5f0e5e0e5d,0xe670e660e660e660e660d550e650e640e640e640e640e640e640e640e630e63,0xe6c0e6b0e6b0e6a0e6a0e6a0d5a0d590d590e690e690e690e680e680e670e67,0xe770e760e750e740e730e720e710e710e700e700e6f0e6f0e6e0e6e0e6d0e6c,0xde50e830e820e810e800e7f0e7e0e7d0e7d0e7c0e7c0e7b0e7b0e7a0e790e78,0xe910e910e900e8f0e8e0e8d0e8c0e8b0e8a0e890e880e870e860e850e840de5,0xcc60dd10e9a0e9a0e990e990e980e980e970e970e960e950e940e930e920e92,0xe9d028b028b028b028a03f103f106270e9c0e9c0e9b0e9b0e9b0dcf0dcf0cc6,0xd960ea40ea40ea40ea30ea30ea20ea20ea20ea10ea00ea00e9f0e9e0e9e0e9d,0xead0eac0eab0eab0eaa0eaa0ea90ea80ea80ea80ea70ea70ea60ea60ea60ea5,0xeb60eb50eb40eb30eb30eb20eb10eb10eb10eb00eb00da20eaf0eae0eae0ead,0xebf0ebf0ebe0ebe0ebd0ebd0ebc0ebb0eba0eba0eb90eb90eb80eb80eb70eb7,0xdbc0dbb0dba0db90db80db80db70db60db60db50db40ec30ec30ec20ec10ec0,0xaa20aa10ec40ba10ba00cb60cb50cb40cb30cb20cb10cb00caf0cae0cad0dbc,0x59e073807370ec70ec60ec508470846084508440aa80aa70aa60aa50aa40aa3,0x25b025b025a025a03d104be04bd05a405a405a305a205a205a105a0059f059e,0xdc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc10dc1010c010b010b025b,0xecd0ecc0ecc0ecb0ecb0eca0ec90ec80ec80ec80ec80ec80ec80ec80ec80ec8,0xed70d8b0ed60ed50ed40ed40ed30ed30ed20ed10ed00dc80ecf0ecf0ece0ece,0xee10ee10ee00ee00edf0ede0edd0edc0edb0edb0eda0ed90ed80ed80d8a0d8a,0xd730d730de60de60ee90ee90ee80ee70ee60ee50de00ee40ee40ee30ee20ee2,0xef20ef20ef10ef00ef00eef0eee0eed0eed0eec0eeb0eeb0eea0eea0d730d73,0xefd0efd0efc0efc0efb0efb0efa0ef90ef80ef70ef60ef60ef50ef50ef40ef3,0xf040f040f030f030f020f020f010dfd055705570f000f00065c065b0eff0efe,0xe070e070f0b0f0b0f0b0f0b0f0a0f0a0f0a0f090f080f070f070f060f060f05,0xe0a0f0e0f0e0f0d0f0d0f0d0f0c0f0c0f0c0f0c0f0c0f0c0e080e070e070e07,0xe110f170f160f150f140f140f130f120f120f110f100f100f0f0e0b0e0a0e0a,0xf220f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f180e150e140e130e120e11,0xc3a0f2b0f2a0f290f280f270f260f250f240e210e200e1f0e1e0e1d0e1c0f23,0xf2c0f2c000d0e2f0e2f0e2e0e2d0e2c0e2b0e2a0e290e280e270d3c0d3d0c3a,0xd340d340e330e330e320e320e310e310f320f320f310f300f2f0f2f0f2e0f2d,0xf350f350f350f340f330f330f33006400640520064206420642064106410d34,0xd220e390e390e380e380e380e370e370e370e360e350e350e340e340e340f35,0xc210c200c200c1f0c1f0c1f0d250d250d250d240d240d240d230d230d220d22,0xe3b0e3a0e3a0f3b0f3b0f3b0f3a0f3a0f390f380f380f380f370f360f360c22,0xd290d290d280d280d270d270d260d260e3e0e3e0e3d0e3d0e3c0e3c0e3b0e3b,0x4c0c2e0c2d0c2c0c2b0c2a0c290c280c270c260c250d2c0d2c0d2b0d2a0d2a]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  · have hL0 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((294:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((294:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((288:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((282:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((276:ℝ)*(Real.pi/768)) ((282:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((282:ℝ)*(Real.pi/768)) ((288:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((224:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
              91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
              91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((294:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((224:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
            91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((294:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((300:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((294:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((300:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((294:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
            91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((336:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((324:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((324:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
            91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((324:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((324:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((324:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((324:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((360:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((348:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((372:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
            91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((372:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((384:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((372:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hφ hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hφ hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
