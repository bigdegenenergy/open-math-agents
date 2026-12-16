import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def localGrid : Grid := ⟨768,32,32,32,1024⟩
def localCaps : ℕ → ℚ
| 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | 6 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f0000,0x400000,0x240024410001,0x240024410002,0x330033420003,0x3e003e430003,0x3e003e430004,0x480048440005,0x500050450106,0x580058460107,0x5f005f470108,0x5f005f470109,0x66006648010a,0x6c006c49010a,0x6c006c49010b,0x7800724a020c,0x7b00784b020c,0x80007d4c020d,0x82007d4c020e,0x8600824d020f,0x8800874e020f,0x8a00874e0210,0x8c008c4f0211,0x900090500211,0x9e0090500312,0xa00095510312,0xa20095510313,0xa50099520314,0xa7009d530314,0xa9009d530315,0xb600a1540415,0xb800a1540416,0xbc00a5550417,0xbf00a9560418,0xc200ad570419,0xd200b158051a,0xd500b559051b,0xd700b559051c,0xd800b85a051c,0xe600b85a061d,0xe800b85a061e,0xe900bc5b061e,0xf300bc5b071e,0xf400b85a071f,0xfc00b559081f,0xfa00b158081f,0x10000ad57091f,0xfc00ad57091e,0xfa00a956091e,0xf800a555091e,0xf300a154091d,0xf800a1540a1d,0xf6009d530a1d,0xf00099520a1c,0xee0095510a1c,0xea0095510a1b,0xe80090500a1b,0xe30090500a1a,0xe1008c4f0a1a,0xe0008c4f0b19,0xde00874e0b19,0xdc00824d0b19,0xd700824d0b18,0xd4007d4c0b18]
  | 1 => #[0xcf007d4c0b17,0xcd00784b0b17,0xc500724a0b16,0xc000724a0b15,0xc00078490c15,0xbb0077490c14,0xb80077480c14,0xb30077480c13,0xaa0075470c12,0xa10073460c11,0xa30078460d11,0x9a0075450d10,0x940073450d0f,0x910070440d0f,0x8a006e440d0e,0x800068430d0d,0x7a0065430d0c,0x6f005d420d0b,0x69005b420e0a,0x5d0052410e09,0x56004c410e08,0x4e0047410e07,0x470041410e06,0x3f003a400e06,0x360032400e05,0x2d002b400e04,0x250023400f03,0x1a0019400f02,0xf000f400f01,0x400f00,0x3f0f00,0x3f0f01,0x3f1002,0x900083f1003,0x1e001b3f1004,0x2b00273f1005,0x3600313f1006,0x41003c401006,0x490043401007,0x520049401008,0x5b0051401109,0x63005740110a,0x68005c41110a,0x70006241110b,0x77006741110c,0x82006f42110d,0x8a007442110e,0x91007842110f,0x94007b43110f,0x9b007e431110,0xa70087441211,0xae008b441212,0xb1008d451212,0xb70090451213,0xc10095461214,0xca0099471215,0xd500a1481316,0xdc00a2481317,0xde00a4491317,0xe700a74a1318,0xf000a94b1319,0xf200aa4c1319,0xf800ab4c131a,0xfa00ac4d131a]
  | 2 => #[0x10600b34e141b,0x10e00b44f141c,0x11000b550141c,0x11600b550141d,0x11800b651141d,0x11a00b652141d,0x12100b652141e,0x12200b753141e,0x12500bd53151e,0x12700be54151e,0x12f00be55151f,0x13100be56151f,0x13300be57151f,0x13600c557161f,0x13700c558161f,0x13900c559161f,0x13300c559161e,0x13500cc59171e,0x12f00cc59171d,0x12800cb59171c,0x12700cb58171c,0x12000ca58171b,0x11a00ca58171a,0x11800c957171a,0x11100c8571719,0x11300cd571819,0x11100cd561819,0x10b00cb561818,0x10200c9551817,0xfa00c6541816,0xf400c4541815,0xf100c3531815,0xeb00c1531814,0xe900bf521814,0xe200bd521813,0xdb00bb511912,0xd900b9501912,0xd200b6501911,0xd000b34f1911,0xc900b04f1910,0xc000aa4e190f,0xbd00a84d190f,0xb700a44d190e,0xae009d4c190d,0xa400964b190c,0x9a008e4a190b,0x91008649190a,0x8d008348190a,0x86007e481909,0x7c0076471a08,0x71006c461a07,0x6b0067461a06,0x660062451a06,0x590056441a05,0x530051441a04,0x450044431a03,0x3d003c421a03,0x2c002b411a02,0x240024411a01,0x401a00,0x3f1a00,0x3e1a00,0x3d1a01,0x3d1b02]
  | 3 => #[0x3c1b03,0x3b1b03,0x3a1b04,0x3a1b05,0x391b06,0x381b07,0x371b08,0x371b09,0x361b0a,0x351b0b,0x27001e351b0c,0xf0008341b0c,0x310026341b0d,0x440038341b0e,0x4c003e331b0f,0x4e0040331c0f,0x5d004d331c10,0x640052321c11,0x71005d321c12,0x780062311c13,0x84006b311c14,0x8f0074311c15,0x9a007c311c16,0xa50084311c17,0xaf008b311c18,0xb90092311c19,0xc6009b321c1a,0xd000a1321c1b,0xd900a7321c1c,0xdf00ad331d1c,0xe800b2331d1d,0xeb00b4341d1d,0xf700bb351d1e,0xfa00be361d1e,0xfd00c0371d1e,0x10600c4371d1f,0x10800c6381d1f,0x10b00c8391d1f,0x10e00ca3a1d1f,0x11000cc3b1d1f,0x11300cd3c1d1f,0x11500cf3d1d1f,0x11800d13e1d1f,0x11a00d33f1d1f,0x11200cf3f1d1e,0x11500d1401d1e,0x11700d2411d1e,0x11100d1421d1d,0x11300d2431d1d,0x10f00d4441e1c,0x10900d2451e1b,0x10100ce451e1a,0x10300d0461e1a,0xfb00cc461e19,0xfd00cd471e19,0xf500ca471e18,0xee00c6471e17,0xe800c3481e16,0xe100bf481e15,0xd900bb481e14,0xd200b6481e13,0xca00b1481e12,0xc300ac481e11,0xbb00a7481e10]
  | 4 => #[0xb400a2481e0f,0xb100a0471e0f,0xaa009a471e0e,0xa20095471e0d,0x9b008f471e0c,0x900086461e0b,0x890080461e0a,0x7d0076451e09,0x760070451e08,0x6e006a451e07,0x62005e441e06,0x550052431e05,0x4d004b431e04,0x3e003d421e03,0x2c002c411e02,0x240024411e01,0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e03,0x3a1e04,0x391e05,0x391e06,0x381e06,0x371e07,0x361e08,0x351e09,0x351e0a,0x341e0a,0x331e0b,0x321e0c,0x311e0d,0x120009301e0e,0x350029301e0f,0x27001b2f1e0f,0x3500272e1e10,0x4800372e1d11,0x3e002e2d1d11,0x4900372c1d12,0x53003f2b1d13,0x63004d2b1d14,0x5c00472a1d14,0x66004e291d15,0x6f0055281d16,0x7d0060281d17,0x77005b271d17,0x850066271d18,0x800061261d18,0x8d006c261d19,0x880067251d19,0x91006d241d1a,0x990072231d1b,0xa6007b231d1c,0xa10078221d1c,0xae0080221d1d,0xa9007d211d1d,0xb60085211d1e,0xb20082201d1e,0xbe008a201d1f,0xba0086201c1f,0xbe0089211c1f]
  | 5 => #[0xc2008c221c1f,0xba0088231c1e,0xbe008b241c1e,0xc2008e251c1e,0xb60087251c1d,0xba008a261c1d,0xbe008d271c1d,0xb70089281c1c,0xb80089291b1c,0xad0082291b1b,0xb100852a1b1b,0xaa00822b1b1a,0xa3007e2c1b19,0xa700812d1b19,0xa0007d2e1b18,0xa500812f1b18,0x9a00792f1b17,0x9e007d301b17,0x98007a311b16,0x8d0071311b15,0x920076321b15,0x8c0072331b14,0x86006e341b13,0x7e0068351a12,0x780065361a11,0x730061371a10,0x6e005e381a0f,0x69005a391a0e,0x5d0051391a0d,0x58004e3a1a0c,0x54004b3b1a0b,0x4800403b1a0a,0x5000483c1a0a,0x44003d3c1a09,0x35002f3c1908,0x33002e3d1907,0x22001e3d1906,0x31002e3e1906,0x22001f3e1905,0x600053e1904,0x3e1903,0x1300123f1903,0x3f1902,0x3f1901,0x3f1900,0x3f1802,0x1200113f1803,0x2400223f1804,0x31002e3f1805,0x30002d3e1806,0x3d00383e1807,0x4900433e1808,0x4b00443d1809,0x56004d3d180a,0x58004d3c170b,0x6200563c170c,0x5b00503b170c,0x6600583b170d,0x7000603b170e,0x7400633a170f,0x790065391710,0x83006c391711,0x7d0068381711,0x82006a371712]
  | 6 => #[0x87006d361713,0x910074361714,0x8a006d351614,0x900070341615,0x950073331616,0x9f0079331617,0x9a0075321617,0xa00078311618,0xa6007b301619,0xa200772f1619,0xa8007a2e161a,0xa400762e151a,0xaa00792d151b,0xa600762c151b,0xb0007c2c151c,0xac00782b151c,0xa800752a151c,0xb3007b2a151d,0xaf007829151d,0xab007528151d,0xad007327141e,0xa9007026141e,0xa5006d25141e,0xb0007325141f,0xac007024141f,0xa8006d23141f,0xa3006723131f,0x9f006422131f,0x9b006121131f,0x8a005421121e,0x85005020121e,0x7d004c21121d,0x82005022121d,0x70004222111c,0x76004723111c,0x68003d23111b,0x60003824111a,0x570033251119,0x5f0039261119,0x4f002e261118,0x51002e271018,0x3e0021271017,0x480029281017,0x34001a281016,0x270011291015,0x1600062a1014,0x2a00142b1014,0x2b1013,0x2c0f12,0x2d0f11,0x2e0f11,0x2e0f10,0x2f0f0f,0x300f0f,0x300f0e,0x310f0d,0x320e0c,0x330e0b,0x340e0a,0x350e0a,0x350e09,0x360e08,0x370e07,0x380e06]
  | 7 => #[0x380d06,0x390d05,0x3a0d04,0x3b0d03,0x3c0d03,0x3c0d02,0x3d0d01,0x3e0d00,0x3f0d00,0x3f0c00,0x400c00,0x240024410c01,0x290028410c02,0x390037420c03,0x420040430c03,0x470044430c04,0x53004d440b05,0x580050440b06,0x5e0056450b06,0x630059450b07,0x6d0060460b08,0x720062460b09,0x7c0067470b0a,0x810068470b0b,0x890066480a0c,0x8e0066480a0d,0x96006c490a0e,0x9b006c490a0f,0xa0006c490a10,0xa900724a0a11,0xab00724a0912,0xaf00724a0913,0xb400724a0914,0xb900724a0915,0xbe00724a0916,0xbe00724a0817,0xc300724a0818,0xc700724a0819,0xc5006c490819,0xc3006c49071a,0xc7006c49071b,0xc5006648071b,0xc9006648071c,0xc7005f47071c,0xcb005f47071d,0xc1005846061d,0xc3005045061e,0xc0004844061e,0xbe004143061e,0xc2004143061f,0xb8003e43051f,0xb6003642051f,0xb3003641051f,0xb1003640051f,0xae00363f051f,0xa2002c3f041f,0x9f002c3e041f,0x9c002c3d041f,0x99002b3c041f,0x96002b3b041f,0x92002b3b041e,0x8000203a031e,0x7c001f39031e,0x74001e38031d]
  | 8 => #[0x60001338021d,0x5b001237021d,0x57001137021c,0x51001036021c,0x4c000f36021b,0x45000d35021b,0x3e000b35021a,0x350119,0x340119,0x340118,0x340117,0x340116,0x340015,0x330015,0x340014,0x340013,0x340012,0x340011,0x340010,0x34000f,0x35000f,0x35000e,0x35000d,0x36000c,0x36000b,0x37000a,0x380009,0x380008,0x390007,0x390006,0x3a0006,0x3a0005,0x3b0004,0x3b0003,0x3c0003,0x3d0002,0x3d0001,0x3e0000,0x3f0200,0x400300,0x240024410301,0x250024410302,0x340033420303,0x3e003e430303,0x41003e430304,0x4d0048440405,0x560050450406,0x600058460407,0x68005f470408,0x6b005f470409,0x73006648040a,0x78006c49040a,0x7b006c49040b,0x8500724a050c,0x8900784b050c,0x90007d4c050d,0x93007d4c050e,0x9a00824d050f,0x9d00874e050f,0xa000874e0510,0xab008c4f0611,0xad0090500611,0xb10090500612,0xb30095510612]
  | 9 => #[0xb70095510613,0xbd0099520614,0xbf009d530614,0xc2009d530615,0xca00a1540715,0xcd00a1540716,0xd300a5550717,0xd800a9560718,0xde00ad570719,0xe900b158081a,0xee00b559081b,0xf200b559081c,0xf400b85a081c,0xfd00b85a091d,0x10100b85a091e,0x10300bc5b091e,0x10900bc5b0a1e,0x10b00b85a0a1f,0x10f00b5590b1f,0x10e00b1580b1f,0x10c00ad570b1f,0x10700ad570b1e,0x10b00a9560c1e,0x10900a5550c1e,0x10200a1540c1d,0x105009d530d1d,0xfd0099520d1c,0xfc0095510d1c,0xf60095510d1b,0xf40090500d1b,0xef0090500d1a,0xed008c4f0d1a,0xe8008c4f0d19,0xe900894e0e19,0xe600894d0e19,0xe100894d0e18,0xde00894c0e18,0xd900894c0e17,0xd600884b0e17,0xce00874a0e16,0xc800874a0e15,0xc60086490e15,0xc2008b490f14,0xc0008a480f14,0xba0089480f13,0xb10086470f12,0xa80082460f11,0x9e007d450f10,0x98007a450f0f,0x96007b44100f,0x8f007744100e,0x85007043100d,0x7e006c43100c,0x73006442100b,0x6c005f42100a,0x5f0055411009,0x590051411108,0x51004b411107,0x490044411106,0x42003d401106,0x390035401105,0x2f002d401104,0x250024401103,0x1b001a401102]
  | 10 => #[0xf000f401101,0x401100,0x3f1200,0x3f1201,0x3f1202,0xc000b3f1203,0x20001d3f1204,0x2d00293f1205,0x3900343f1306,0x43003f401306,0x4c0046401307,0x55004d401308,0x5d0054401309,0x65005a40130a,0x6a005f41130a,0x72006541130b,0x7a006b41130c,0x86007542140d,0x8e007a42140e,0x95007f42140f,0x99008243140f,0xa00086431410,0xaa008d441411,0xb10091441412,0xb40093451412,0xbb0097451413,0xc5009c461414,0xc6009f461514,0xd000a4471515,0xd900a9481516,0xe000ab481517,0xe200ad491517,0xeb00b04a1518,0xf400b34b1519,0xf900b94c1619,0x10000ba4c161a,0x10200bc4d161a,0x10a00be4e161b,0x11300c04f161c,0x11500c150161c,0x11c00c150161d,0x11e00c251161d,0x12000c352161d,0x12900c952171e,0x12b00c953171e,0x12d00ca54171e,0x13500cb55171f,0x13700cb56171f,0x13900cb57171f,0x13d00d258181f,0x13f00d259181f,0x13800d259181e,0x13300d759191d,0x12d00d659191c,0x12b00d658191c,0x12400d558191b,0x11e00d458191a,0x11c00d357191a,0x11500d2571919,0x11300d1561919,0x10d00d0561918,0x10e00d4561a18,0x10600d1551a17,0xfd00cd541a16]
  | 11 => #[0xf700cb541a15,0xf400c9531a15,0xee00c7531a14,0xec00c5521a14,0xe500c2521a13,0xdc00bd511a12,0xda00bb501a12,0xd300b8501a11,0xd100b64f1a11,0xca00b24f1a10,0xc100ac4e1a0f,0xbf00ab4d1b0f,0xb900a74d1b0e,0xaf00a04c1b0d,0xa600984b1b0c,0x9c00914a1b0b,0x920088491b0a,0x8e0085481b0a,0x870080481b09,0x7d0076471b08,0x72006d461b07,0x6b0067461b06,0x660062451b06,0x5a0057441b05,0x530051441b04,0x450044431b03,0x3d003c421b03,0x2c002b411b02,0x240024411c01,0x401c00,0x3f1c00,0x3e1c00,0x3d1c01,0x3d1c02,0x3c1c03,0x3b1c03,0x3a1c04,0x3a1c05,0x391c06,0x381c07,0x371c08,0x371c09,0x361c0a,0x351c0b,0x2a0021351c0c,0x15000d341c0c,0x340029341c0d,0x47003a341c0e,0x500042331d0f,0x5f004f331d10,0x660055321d11,0x73005f321d12,0x7a0064311d13,0x86006e311d14,0x910077311d15,0x9c007f311d16,0xa70087311d17,0xb1008e311d18,0xbb0095311d19,0xc9009e321d1a,0xd200a4321d1b,0xdc00aa321d1c,0x10b00c9381e1f,0x10e00cb391e1f]
  | 12 => #[0x11000cd3a1e1f,0x11300cf3b1e1f,0x11500d13c1e1f,0x11800d33d1e1f,0x11a00d53e1e1f,0x11d00d63f1e1f,0x11400d33f1e1e,0x11700d5401e1e,0x11900d6411e1e,0x11300d4421e1d,0x11500d6431e1d,0x3f1d00,0x3e1d00,0x3d1d01,0x3d1d02,0x3c1d03,0x3b1d03,0x3a1d04,0x391d05,0x391d06,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a,0x341d0a,0x331d0b,0x321d0c,0x311d0d,0x70001301d0e,0x320025301d0f,0x2200172f1d0f,0x3100242e1d10,0x820063271c18,0x7d005e261c18,0x8a0068261c19,0x850064251c19,0x8e0069241c1a,0x96006f231c1b,0xa20078231c1c,0x9e0074221c1c,0xaa007d221c1d,0xa60079211c1d,0xb20082211c1e,0xae007e201c1e,0xb70082201b1f,0xbb0085211b1f,0xbf0088221b1f,0xb70084231b1e,0xbb0088241b1e,0xbe008b251b1e,0xb00080251a1d,0xb40083261a1d,0xb80086271a1d,0xb10082281a1c,0xb50086291a1c,0xaa007f291a1b,0xae00822a1a1b,0xa7007e2b1a1a,0xa0007a2c1a19,0xa4007e2d1a19,0x9e007a2e1a18,0xa0007b2f1918,0x9500732f1917]
  | 13 => #[0x990077301917,0x930074311916,0x88006c311915,0x8d0070321915,0x87006d331914,0x820069341913,0x7c0066351912,0x760062361911,0x71005f371910,0x6c005c38190f,0x6a005a38180f,0x65005739180e,0x5a004d39180d,0x55004a3a180c,0x5100483b180b,0x45003d3b180a,0x4e00453c180a,0x42003b3c1809,0x34002e3c1808,0x31002d3d1807,0x21001d3d1806,0x30002c3e1706,0x20001d3e1705,0x3e1704,0x3e1703,0x1100103f1703,0x3f1702,0x3f1701,0x3f1700,0x11000f3f1603,0x2200203f1604,0x30002d3f1605,0x2f002b3e1606,0x3b00363e1607,0x4700403e1608,0x4900413d1609,0x54004a3d160a,0x56004c3c160b,0x6100543c160c,0x58004c3b150c,0x6300543b150d,0x6d005c3b150e,0x71005e3a150f,0x750060391510,0x7f0068391511,0x790063381511,0x7e0065371512,0x800065361413,0x8a006b361414,0x850067351414,0x8a0069341415,0x90006c331416,0x990072331417,0x95006e321417,0x9a0071311418,0xa00073301419,0x98006b2f1319,0x9e006e2e131a,0xa300702d131b,0x9f006d2c131b,0xa900732c131c,0xa5006f2b131c,0xa1006c2a131c,0xab00722a131d]
  | 14 => #[0xa3006a29121d,0x9e006628121d,0xa5006927121e,0xa0006626121e,0x9c006225121e,0xa7006825121f,0x9e006024111f,0x99005c23111f,0x95005922111f,0x8a005021101f,0x7e004821101e,0x79004420101e,0x6b003a210f1d,0x71003e220f1d,0x630035220f1c,0x69003a230f1c,0x5b0031230f1b,0x4b0025240e1a,0x42001f250e19,0x4b0027260e19,0x380019260e18,0x430021270e18,0x2c0012270e17,0x39001c280e17,0x280d16,0x290d15,0x2a0d14,0x2b0d14,0x2b0d13,0x2c0d12,0x2d0d11,0x2e0c11,0x2e0c10,0x2f0c0f,0x300c0f,0x300c0e,0x310c0d,0x320c0c,0x320b0c,0x330b0b,0x340b0a,0x350b0a,0x350b09,0x360b08,0x370b07,0x380b06,0x390a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3c0a02,0x3d0a01,0x3e0a00,0x3f0a00,0x400900,0x240024410901,0x280027410902,0x380036420903,0x41003e430903,0x450041430904,0x51004a440905,0x56004d440906,0x5b0050450806,0x600050450807]
  | 15 => #[0x6a0058460808,0x6e0058460809,0x78005f47080a,0x7c005f47080b,0x83006648070c,0x87006648070d,0x8f006c49070e,0x94006c49070f,0x98006c490710,0xa000724a0711,0xa000724a0612,0xa400724a0613,0xa800724a0614,0xac00724a0615,0xb000724a0616,0xad00724a0517,0xb000724a0518,0xb300724a0519,0xb1006c490519,0xaa006c49041a,0xad006c49041b,0xab006648041b,0xae006648041c,0xab005f47041c,0xae005f47041d,0x9d005846031d,0x9d005045031e,0x9b004844031e,0x85003e43021e,0x86003e43021f,0x84003342021f,0x83002441021f,0x81001640021f,0x7e00163f021f,0x5f000b3f011f,0x5d000b3e011f,0x5a000b3d011f,0x57000b3c011f,0x54000a3b011f,0x3b001e,0x3a001e,0x39001e,0x38001d,0x37001d,0x37001c,0x36001c,0x36001b,0x35001b,0x35001a,0x350019,0x340019,0x340018,0x340017,0x340016,0x36010b,0x37010a,0x380109,0x380108,0x390107,0x390106,0x3a0106,0x3a0205,0x3b0204,0x3b0203]
  | 16 => #[0x3c0203,0x3d0202,0x3d0201,0x3e0200,0x3f0600,0x400600,0x240024410601,0x270025410602,0x370033420603,0x3f003e430603,0x43003e430604,0x500048440705,0x5a0050450706,0x640058460707,0x6d005f470708,0x71005f470709,0x7a006648070a,0x7e006c49070a,0x82006c49070b,0x8c00724a080c,0x9000784b080c,0x98007d4c080d,0x9c007d4c080e,0xa300824d080f,0xa600874e080f,0xaa00874e0810,0xb4008c4f0911,0xb70090500911,0xbb0090500912,0xbe0095510912,0xc20095510913,0xc90099520914,0xcc009d530914,0xd0009d530915,0xd500a1540a15,0xda00a1540a16,0xe000a5550a17,0xe700a9560a18,0xed00ad570a19,0xf800b1580b1a,0xfe00b5590b1b,0x10200b5590b1c,0x10400b85a0b1c,0x10d00b85a0c1d,0x11200b85a0c1e,0x11300bc5b0c1e,0x11800bc5b0d1e,0x11b00b85a0d1f,0x11e00b5590e1f,0x11c00b1580e1f,0x11a00ad570e1f,0x11500ad570e1e,0x11700a9560f1e,0x11600a5550f1e,0x10e00a1540f1d,0x10c009d530f1d,0x1050099520f1c,0x108009952101c,0x106009951101c,0x100009951101b,0xfe009950101b,0xf9009950101a,0xf700994f101a,0xf100994f1019]
  | 17 => #[0xee00984e1019,0xec00984d1019,0xe9009e4d1118,0xe7009e4c1118,0xe1009d4c1117,0xde009c4b1117,0xd6009a4a1116,0xd000984a1115,0xcd0097491115,0xc70096491114,0xc40094481114,0xc00096481213,0xb60092471212,0xad008c461211,0xa30087451210,0x9d008345120f,0x99008044120f,0x92007c44120e,0x88007543120d,0x82007243130c,0x76006942130b,0x6f006442130a,0x620059411309,0x5a0053411308,0x52004d411307,0x4a0046411306,0x3a0037401305,0x31002f401404,0x270025401403,0x1c001b401402,0x100010401401,0x401400,0x3f1400,0x3f1501,0x3f1502,0x10000e3f1503,0x2200203f1504,0x2f002c3f1505,0x3a00363f1506,0x440040401506,0x4e0048401507,0x56004f401508,0x5f0057401509,0x67005d40150a,0x6d006341160a,0x75006a41160b,0x7d007041160c,0x89007942160d,0x90007e42160e,0x98008342160f,0x9b008643160f,0xa3008b431610,0xad0092441611,0xaf0095441711,0xb60099441712,0xb9009b451712,0xc0009f451713,0xca00a5461714,0xd400ab471715,0xdd00b0481716,0xe400b3481717,0xe600b4491717,0xf200bc4a1818,0xfb00c04b1819]
  | 18 => #[0xfd00c14c1819,0x10400c34c181a,0x10600c54d181a,0x10f00c74e181b,0x11800ca4f181c,0x11a00cb50181c,0x12100cc50181d,0x12500d251191d,0x12700d352191d,0x12e00d452191e,0x13000d453191e,0x13100d554191e,0x13a00d655191f,0x13c00d756191f,0x13e00d757191f,0x14000dd571a1f,0x14200dd581a1f,0x14400de591a1f,0x13d00dd591a1e,0x13800e1591b1d,0x13100e0591b1c,0x12f00e0581b1c,0x12800de581b1b,0x12100dd581b1a,0x11f00dc571b1a,0x11900da571b19,0x11700d9561b19,0x11000d7561b18,0x10900d7551c17,0x10000d3541c16,0xf900d1541c15,0xf700cf531c15,0xf000cc531c14,0xee00ca521c14,0xe800c7521c13,0xdf00c1511c12,0xdc00bf501c12,0xd500bc501c11,0xd300b94f1c11,0xcc00b64f1c10,0xc300af4e1c0f,0xc000ad4d1c0f,0xba00a84d1c0e,0xb000a14c1c0d,0xa6009a4b1c0c,0x9d00924a1c0b,0x93008a491d0a,0x8f0087481d0a,0x890081481d09,0x7e0078471d08,0x73006e461d07,0x6c0068461d06,0x670063451d06,0x5a0058441d05,0x530051441d04,0x460045431d03,0x3e003d421d03,0x2c002b411d02,0x240024411d01,0x401d00,0x3a1d05,0x381e07,0x371e08,0x371e09]
  | 19 => #[0x361e0a,0x80003351e0b,0x2f0026351e0c,0x1e0016341e0c,0x38002e341e0d,0x4b003f341e0e,0x520045331e0f,0x610051331e10,0x680057321e11,0x750062321e12,0x7c0067311e13,0x880070311e14,0x930079311e15,0x9e0081311e16,0xa90089311e17,0xb30091311e18,0xbd0098311e19,0xcb00a1321e1a,0xd500a7321e1b,0xde00ad321e1c,0xe100b0331e1c,0xeb00b5331e1d,0xee00b8341e1d,0xfc00c2351f1e,0xfa00bf351e1e,0xfc00c1361e1e,0xff00c4361f1e,0xff00c3371e1e,0x10800c7371e1f,0x10d00cd381f1f,0x11000cf391f1f,0x11200d13a1f1f,0x11500d33b1f1f,0x11800d43c1f1f,0x11a00d63d1f1f,0x11d00d83e1f1f,0x11f00da3f1f1f,0x11700d63f1f1e,0x11900d8401f1e,0x11b00d9411f1e,0x11500d7421f1d,0x11700d9431f1d,0x11100d7441f1c,0x10b00d5451f1b,0x10300d1451f1a,0x10500d2461f1a,0xfd00ce461f19,0xff00d0471f19,0xef00c8471f17,0xe200c1481f15,0xab007a201b1e,0xbb0084221a1f,0xb40080231a1e,0xb70084241a1e,0xbb0087251a1e,0xa4007b2b191a,0x9d00772c1919,0xa2007b2d1919,0x9b00772e1918,0x7f0067341813,0x7a0063351812,0x740060361811,0x6f005d371810,0x44003b3b170a]
  | 20 => #[0x4d00443c170a,0x4000393c1709,0x32002d3c1708,0x30002c3d1707,0x1f001c3d1706,0x3f1602,0x3f1601,0x3f1600,0x2e002a3e1506,0x3a00353e1507,0x46003f3e1508,0x4700403d1509,0x5200493d150a,0x55004a3c150b,0x5f00533c150c,0x6100523b140d,0x6b005a3b140e,0x6f005c3a140f,0x73005e391410,0x7d0065391411,0x770060381411,0x7c0062371412,0x7e0061361313,0x880068361314,0x830064351314,0x880066341315,0x8d0068331316,0x96006e331317,0x92006a321317,0x97006d311318,0x9c006f301319,0x9500672f1219,0x9a00692e121a,0xa0006c2d121b,0x9b00682c121b,0xa5006e2c121c,0xa1006b2b121c,0x9d00672a121c,0xa7006d2a121d,0x9e006529111d,0x9a006128111d,0xa0006427111e,0x9c006026111e,0x97005d25111e,0xa2006325111f,0x98005a24101f,0x94005723101f,0x8f005322101f,0x89004d220f1f,0x840049210f1f,0x780042210f1e,0x6b0037200e1e,0x71003b210e1e,0x630033210e1d,0x6a0038220e1d,0x5c002f220e1c,0x630034230e1c,0x4b0023230d1b,0x42001e240d1a,0x380018250d19,0x43001f260d19,0x2d0011260d18,0x3a001a270d18,0x270c17]
  | 21 => #[0x23000b280c17,0x280c16,0x290c15,0x2a0c14,0x2b0c14,0x2b0c13,0x2c0b12,0x2d0b11,0x2e0b11,0x2e0b10,0x2f0b0f,0x300b0f,0x300a0e,0x310a0d,0x320a0c,0x330a0b,0x340a0a,0x350a0a,0x350a09,0x360a08,0x370907,0x380906,0x390905,0x3a0904,0x3b0903,0x3c0903,0x3c0902,0x3d0801,0x3e0800,0x3f0800,0x400800,0x240024410801,0x280026410802,0x370034420703,0x40003e430703,0x44003e430704,0x540048440706,0x5f0050450707,0x680058460708,0x6d0058460709,0x74005f47060a,0x78005f47060b,0x80006648060c,0x84006648060d,0x8c006c49060e,0x90006c49060f,0x8d006c49050f,0x90006c490510,0x9700724a0511,0x9b00724a0512,0x9f00724a0513,0x9b00724a0414,0x9e00724a0415,0xa100724a0416,0xa400724a0417,0xa700724a0418,0x9d00724a0319,0x9b006c490319,0x9d006c49031a,0x9f006c49031b,0x89006648021b,0x8a006648021c,0x89005f47021c,0x8a005f47021d]
  | 22 => #[0x88005846021d,0x88005045021e,0x65005045011e,0x65004844011e,0x64003e43011e,0x64003e43011f,0x63003342011f,0x24002441001f,0x40001f,0x3f001f,0x3e001f,0x3d001f,0x3c001f,0x3b001f,0x340215,0x330215,0x340214,0x340213,0x340212,0x340211,0x340310,0x34030f,0x35030f,0x35030e,0x35030d,0x36030c,0x36040c,0x36040b,0x37040a,0x380409,0x380408,0x390407,0x390406,0x3a0406,0x3a0505,0x3b0504,0x3b0503,0x3c0503,0x3d0502,0x3d0501,0x3e0500,0x3f0700,0x400700,0x240024410701,0x270026410702,0x380035420803,0x40003e430803,0x450040430804,0x510049440805,0x650058460807,0x70005f470908,0x74005f470909,0x7d006648090a,0x81006c49090a,0x86006c49090b,0x8e00724a090c,0x9200784b090c,0x9a007d4c090d,0xa0007d4c0a0e,0xa800824d0a0f,0xab00874e0a0f,0xb000874e0a10,0xb7008c4f0a11,0xba0090500a11]
  | 23 => #[0xbe0090500a12,0xc10095510a12,0xc50095510a13,0xcf0099520b14,0xd2009d530b14,0xd6009d530b15,0xd900a1540b15,0xdd00a1540b16,0xe400a5550b17,0xee00a9560c18,0xf500ad570c19,0xfc00b1580c1a,0x10200b5590c1b,0x10600b5590d1b,0x10b00b5590d1c,0x10d00b85a0d1c,0x11100b85a0d1d,0x11600b85a0d1e,0x11c00bc5b0e1e,0x11b00b85a0e1e,0x12000b85a0e1f,0x12400b85a0f1f,0x12200b5590f1f,0x12000b1580f1f,0x12400b158101f,0x12200ad57101f,0x11d00ad57101e,0x11b00a956101e,0x11900a555101e,0x11200a154101d,0x11500a154111d,0x11300a153111d,0x10b00a152111c,0x10900a151111c,0x10300a151111b,0x10100a150111b,0xfb00a050111a,0xf900a04f111a,0xf600a64f1219,0xf400a64e1219,0xf200a54d1219,0xeb00a44d1218,0xe900a34c1218,0xe300a24c1217,0xe100a14b1217,0xd8009f4a1216,0xd2009d4a1215,0xcf009c491215,0xcb009e491314,0xc8009c481314,0xc2009a481313,0xb80095471312,0xaf0090461311,0xa5008a451310,0x9e008645130f,0x9b008344130f,0x94007f44130e,0x8a007943140d,0x83007443140c,0x78006b42140b,0x70006542140a,0x63005b411409,0x5b0054411408,0x53004e411407]
  | 24 => #[0x4c0047411506,0x3b0038401505,0x31002f401504,0x270026401503,0x1c001b401502,0x100010401501,0x401500,0x3f1500,0x3b00373f1606,0x450041401606,0x4e0049401607,0x570051401608,0x610059401709,0x69006040170a,0x6e006541170a,0x76006b41170b,0x7e007141170c,0x8a007b42170d,0x92008042170e,0x99008542170f,0x9d008843170f,0xa4008d431710,0xb00097441811,0xb7009b441812,0xba009e451812,0xc200a2451813,0xcc00a8461814,0xd500ae471815,0xdf00b3481816,0xe600b6481817,0xe800b8491817,0xf300c04a1918,0xfd00c44b1919,0xff00c54c1919,0x10600c74c191a,0x10800c94d191a,0x11100cc4e191b,0x11a00cf4f191c,0x11c00d050191c,0x12300d150191d,0x12900d7521a1d,0x13000d9521a1e,0x13200d9531a1e,0x13400da541a1e,0x13d00dc551a1f,0x13e00dc561a1f,0x14400e3581b1f,0x14600e3591b1f,0x13f00e2591b1e,0x13300e5591c1c,0x13100e4581c1c,0x12a00e3581c1b,0x12300e1581c1a,0x12100e0571c1a,0x11a00de571c19,0x11800dd561c19,0x11200db561c18,0xe000c3511d12,0xdd00c1501d12,0xd700be501d11,0xd400bb4f1d11,0xcd00b74f1d10,0xc400b14e1d0f,0xc100ae4d1d0f]
  | 25 => #[0xbb00aa4d1d0e,0xb100a24c1d0d,0xa7009b4b1d0c,0x9d00934a1d0b,0x3a1e05,0xc0009a311f19,0xd700aa321f1b,0xe300b3331f1c,0xed00b8331f1d,0xf000bb341f1d,0x10200c6371f1e,0x10b00cb371f1f,0x4500342e1c11,0x3a002b2d1c11,0x4500342c1c12,0x50003c2b1c13,0x61004a2b1c14,0x5900442a1c14,0x63004b291c15,0x6c0051281c16,0x7a005d281c17,0x740058271c17,0x93006b231b1b,0x9f0074231b1c,0x9b0070221b1c,0xa70079221b1d,0xa30075211b1d,0xaf007e211b1e,0xb3007e201a1f,0xb70081211a1f,0xb4008024191e,0xb8008325191e,0xad007c25191d,0xb1007f26191d,0xb5008227191d,0xae007f28191c,0xb2008229191c,0xa7007b29191b,0xab007e2a191b,0x9b00742c1819,0x9f00772d1819,0x9900742e1818,0x9d00782f1818,0x9200702f1817,0x970074301817,0x910071311816,0x860069311815,0x8b006d321815,0x85006a331814,0x780061351712,0x72005d361711,0x6d005a371710,0x68005738170f,0x64005539170e,0x58004b39170d,0x5400483a170c,0x4f00443b160b,0x4200393b160a,0x4b00423c160a,0x3f00383c1609,0x31002b3c1608,0x2f002a3d1607,0x1e001a3d1606,0x1f001c3e1605]
  | 26 => #[0x3e1604,0x3e1503,0x21001f3f1404,0x2e002b3f1405,0x2d00293e1406,0x3900343e1407,0x45003e3e1408,0x46003e3d1409,0x5100473d140a,0x5200473c130b,0x5c004f3c130c,0x5500483b130c,0x6000503b130d,0x6900583b130e,0x6d00593a130f,0x71005b391310,0x7b0062391311,0x75005d381311,0x79005f371312,0x77005c371212,0x7b005e361213,0x850064361214,0x800060351214,0x850062341215,0x8a0064331216,0x93006a331217,0x8f0066321217,0x940068311218,0x900064311118,0x950066301119,0x9100622f1119,0x9600652e111a,0x9c00672d111b,0x9700632c111b,0xa100692c111c,0x9800602b101c,0x94005d2a101c,0x9e00622a101d,0x9a005f29101d,0x95005c28101d,0x9b005e27101e,0x97005b26101e,0x910055260f1e,0x8d0051250f1e,0x970057250f1f,0x930054240f1f,0x8e0051230f1f,0x88004a230e1f,0x830047220e1f,0x7e0043210e1f,0x690034210d1e,0x630030200d1e,0x5b002c210d1d,0x620031220d1d,0x4a0020220c1c,0x520025230c1c,0x41001b230c1b,0x370015240c1a,0x2c000f250c19,0x1a0005250b19,0x2c000f260b19,0x260b18,0x1f0008270b18,0x270b17]
  | 27 => #[0xa0001280b17,0x280b16,0x290a15,0x2a0a14,0x2b0a14,0x2b0a13,0x2c0a12,0x2d0a11,0x2e0a11,0x2e0910,0x2f090f,0x30090f,0x30090e,0x31090d,0x32090c,0x33090b,0x34080a,0x35080a,0x350809,0x360808,0x370807,0x380806,0x390705,0x3a0704,0x3b0703,0x3c0703,0x3c0702,0x3d0701,0x3e0700,0x4f0048440605,0x530048440606,0x580050450506,0x5c0050450507,0x650058460508,0x690058460509,0x72005f47050a,0x75005f47050b,0x7a006648040c,0x7e006648040d,0x85006c49040e,0x88006c49040f,0x8b006c490410,0x9200724a0411,0x8e00724a0312,0x9000724a0313,0x9200724a0314,0x9500724a0315,0x8600724a0215,0x8800724a0216,0x8900724a0217,0x8a00724a0218,0x8b00724a0219,0x89006c490219,0x6c006c49011a,0x6c006c49011b,0x66006648011b,0x66006648011c,0x66005f47011c,0x66005f47011d,0x5f005f47001d,0x58005846001d,0x50005045001e,0x48004844001e,0x3e003e43001e]
  | 28 => #[0x3e003e43001f,0x33003342001f,0x4a000939011e,0x42000838011d,0x3c000737011d,0x37000637011c,0x2f000536011c,0x37000a350219,0x2d0007340219,0x210004340218,0x33000b340317,0x270007340316,0x150002340315,0x330315,0x340314,0x200007340414,0x340413,0x340412,0x340411,0x340410,0x34040f,0x35040f,0x35050e,0x35050d,0x36050c,0x36050b,0x37050a,0x380609,0x380608,0x390607,0x390606,0x3a0606,0x3a0605,0x3b0604,0x3b0603,0x3d0702,0x3f0900,0x52004c440a05,0x5d0054450a06,0x67005b460a07,0x710060470a08,0x760062470a09,0x7f0066480a0a,0x83006c490a0a,0x88006c490a0b,0x9200724a0b0c,0x9500784b0b0c,0x9d007d4c0b0d,0xa2007d4c0b0e,0xaa00824d0b0f,0xad00874e0b0f,0xb200874e0b10,0xbc008c4f0c11,0xbe0090500c11,0xc30090500c12,0xc60095510c12,0xcb0095510c13,0xd20099520c14,0xd4009d530c14,0xd9009d530c15,0xde00a1540d15,0xe300a1540d16,0xea00a5550d17,0xf100a9560d18]
  | 29 => #[0xf800ad570d19,0x10300b1580e1a,0x10a00b5590e1b,0x10f00b5590e1c,0x11000b85a0e1c,0x11600b85a0e1d,0x11900b85a0f1d,0x11e00b85a0f1e,0x12000bc5b0f1e,0x12800b85a101f,0x12600b559101f,0x12a00b559111f,0x12800b158111f,0x12600ad57111f,0x12000ad57111e,0x11f00a956111e,0x11d00a555111e,0x12000a955121e,0x11800a954121d,0x11600a953121d,0x10e00a852121c,0x10c00a851121c,0x10600a851121b,0x10400a850121b,0x10100ae50131a,0xff00ad4f131a,0xf800ad4f1319,0xf600ac4e1319,0xf400ab4d1319,0xee00aa4d1318,0xec00a94c1318,0xe500a84c1317,0xe300a64b1317,0xda00a44a1316,0xd400a24a1315,0xd300a4491415,0xcd00a2491414,0xca00a0481414,0xc3009d481413,0xba0098471412,0xb00092461411,0xa6008c451410,0xa1008a45150f,0x9d008744150f,0x96008344150e,0x8c007b43150d,0x84007643150c,0x79006c42150b,0x71006742150a,0x64005c411509,0x5c0055411508,0x54004e411507,0x4c0048411606,0x3c0039401605,0x320030401604,0x270026401603,0x1c001c401602,0x100010401601,0x401600,0x2300213f1704,0x30002d3f1705,0x3c00383f1706,0x460042401706,0x4f004a401707]
  | 30 => #[0x590052401808,0x62005a401809,0x6a006140180a,0x6f006641180a,0x77006c41180b,0x7f007241180c,0x8b007c42180d,0x93008242180e,0x9b008742180f,0x9e008a43180f,0xa6008f431810,0xb10099441911,0xb9009e441912,0xbc00a0451912,0xc300a4451913,0xcd00ab461914,0xd700b1471915,0xe100b6481916,0xe800b9481917,0xea00bb491917,0xff00c74b1a19,0x10100c94c1a19,0x10800cb4c1a1a,0x10a00cd4d1a1a,0x11300d04e1a1b,0x11c00d34f1a1c,0x11e00d4501a1c,0x12500d6501a1d,0x12700d6511a1d,0x13400de531b1e,0x13600df541b1e,0x13f00e1551b1f,0x14100e1561b1f,0x14200e2571b1f,0x14800e8591c1f,0x14100e7591c1e,0x13a00e6591c1d,0x11c00e2571d19,0x11a00e1561d19,0x11300de561d18,0x10a00da551d17,0x10100d6541d16,0xfb00d3541d15,0xf800d1531d15,0xf200ce531d14,0xef00cc521d14,0xe900c9521d13,0x94008b491e0a,0x900087481e0a,0x890082481e09,0x7e0078471e08,0x73006e461e07,0x6c0068461e06,0x670064451e06,0x5b0058441e05,0x540052441e04,0x460045431e03,0x7e0069311f13,0x95007b311f15,0xab008c311f17,0xb50093311f18,0xcd00a4321f1a,0xe000b0321f1c,0x7d0075451d09]
  | 31 => #[0x75006f451d08,0x6e0069451d07,0x62005e441d06,0x540052431d05,0x4d004b431d04,0x361c08,0x351c09,0x351c0a,0x341c0a,0x331c0b,0x321c0c,0x311c0d,0x301c0e,0x2e0022301c0f,0x1d00122f1c0f,0x2d00202e1c10,0x600047291b15,0x69004e281b16,0x77005a281b17,0x710054271b17,0x7f0060271b18,0x7a005b261b18,0x870065261b19,0x820060251b19,0x8b0066241b1a,0xa40075221a1d,0xa00071211a1d,0xac007a211a1e,0xa80076201a1e,0xb0007a20191f,0xb4007d21191f,0xb8008022191f,0xb0007c23191e,0xb5007f25181e,0xa9007825181d,0xad007b26181d,0xb1007e27181d,0xab007b28181c,0xaf007e29181c,0xa4007729181b,0xa8007b2a181b,0xa100772b181a,0x9c00742d1719,0x9600702e1718,0x9a00742f1718,0x90006d2f1717,0x940071301717,0x8e006e311716,0x830066311715,0x88006a321715,0x830067331714,0x7b0061341613,0x75005e351612,0x70005b361611,0x6b0058371610,0x66005538160f,0x62005239160e,0x57004939160d,0x5100443a150c,0x4d00423b150b,0x4100383b150a,0x4a00413c150a,0x3e00363c1509,0x2f00293c1508]
  | 32 => #[0x2e00293d1507,0x1c00193d1506,0x1e001b3e1505,0x3e1504,0x3e1403,0xf000d3f1403,0x3f1402,0x3f1401,0x3f1302,0xe000c3f1303,0x20001e3f1304,0x2d002a3f1305,0x2c00273e1306,0x3800333e1307,0x43003d3e1308,0x45003d3d1309,0x5000463d130a,0x4e00443d120a,0x5000453c120b,0x5b004d3c120c,0x5300463b120c,0x5e004e3b120d,0x6800553b120e,0x6b00573a120f,0x6f0058391210,0x78005f391211,0x700057381111,0x740059371112,0x79005a361113,0x820061361114,0x7d005c351114,0x82005e341115,0x860060331116,0x8c0062331017,0x88005e321017,0x8d0060311018,0x920061301019,0x8d005e2f1019,0x9200602e101a,0x93005c2d0f1b,0x8e00592c0f1b,0x98005e2c0f1c,0x94005b2b0f1c,0x8f00572a0f1c,0x99005d2a0f1d,0x950059290f1d,0x900056280f1d,0x900052270e1e,0x8b004f260e1e,0x87004b250e1e,0x910051250e1f,0x8d004e240e1f,0x810043230d1f,0x7c0040220d1f,0x76003c210d1f,0x6e0034210c1f,0x61002d210c1e,0x5a0028200c1e,0x47001c210b1d,0x500021220b1d,0x3e0017220b1c,0x48001d230b1c,0x230008230a1b,0x100002240a1a]
  | 33 => #[0x250a19,0x190005260a19,0x260a18,0x270a18,0x270917,0x280917,0x280916,0x290915,0x2a0914,0x2b0914,0x2b0913,0x2c0812,0x2d0811,0x2e0811,0x2e0810,0x2f080f,0x30080f,0x30070e,0x31070d,0x32070c,0x33070b,0x34070a,0x35070a,0x350709,0x360708,0x370607,0x380606,0x390605,0x3a0604,0x3c0603,0x3c0602,0x3f0500,0x400500,0x240024410501,0x260024410502,0x350033420403,0x3e003e430403,0x42003e430404,0x500048440406,0x5a0050450407,0x630058460408,0x670058460409,0x6c005f47030a,0x6f005f47030b,0x76006648030c,0x79006648030d,0x78006c49020e,0x7a006c49020f,0x7c006c490210,0x8100724a0211,0x8200724a0212,0x8400724a0213,0x7200724a0114,0x7200724a0115,0x7200724a0116,0x7200724a0117,0x7200724a0118,0x7200724a0018,0x7200724a0019,0x6c006c490019,0x6c006c49001a,0x6c006c49001b,0x66006648001b,0x66006648001c]
  | 34 => #[0x5f005f47001c,0x7000153b021e,0x6c00153a021e,0x68001439021e,0x6a001c37031c,0x65001a36031c,0x60001936031b,0x5a001835031b,0x54001635031a,0x63002035041a,0x5c001e350419,0x56001b340419,0x4e0019340418,0x450016340417,0x3b0012340416,0x3e0016340515,0x330010330515,0x320011340514,0x220009340513,0x340512,0x340611,0x340610,0x34060f,0x35060f,0x35060e,0x35060d,0x36060c,0x36070c,0x36070b,0x37070a,0x380709,0x380708,0x390707,0x390706,0x3a0706,0x3a0805,0x3b0804,0x3b0803,0x3c0803,0x3d0802,0x400a00,0x240024410a01,0x280027410a02,0x390037420b03,0x41003f430b03,0x470043430b04,0x68005d460b07,0x730066470c08,0x780068470c09,0x81006d480c0a,0x850070490c0a,0x8a0072490c0b,0x9300754a0c0c,0x9700784b0c0c,0x9f007d4c0c0d,0xa6007f4c0d0e,0xae00824d0d0f,0xb100874e0d0f,0xb600874e0d10,0xbe008c4f0d11,0xc00090500d11,0xc50090500d12,0xc80095510d12,0xcd0095510d13]
  | 35 => #[0xd70099520e14,0xd9009d530e14,0xde009d530e15,0xe100a1540e15,0xe600a1540e16,0xed00a5550e17,0xf400a9560e18,0xff00ad570f19,0x10600b1580f1a,0x10d00b5590f1b,0x11200b5590f1c,0x11700b85a101c,0x11d00b85a101d,0x12200b85a101e,0x12400bc5b101e,0x12700bc5b111e,0x12b00b85a111f,0x12d00b559121f,0x12b00b158121f,0x12a00ad57121f,0x12400ad57121e,0x12200a956121e,0x12500b056131e,0x12300b055131e,0x11b00b054131d,0x11900b053131d,0x11100af52131c,0x10f00af51131c,0x10900af51131b,0x10a00b450141b,0x10300b450141a,0x10100b34f141a,0xfb00b24f1419,0xf900b14e1419,0xf600b04d1419,0xf000af4d1418,0xee00ae4c1418,0xe700ad4c1417,0xe700b04b1517,0xde00ac4a1516,0xd700aa4a1515,0xd500a8491515,0xce00a5491514,0xcc00a3481514,0xc500a0481513,0xbb009b471512,0xb20095461511,0xa8008f451510,0xa2008c45160f,0x9f008944160f,0x98008544160e,0x8d007c43160d,0x85007743160c,0x7a006e42160b,0x72006842160a,0x65005d411609,0x5e0057411708,0x550050411707,0x4d0049411706,0x3c0039401705,0x320030401704,0x280027401703,0x1d001c401702,0x100010401701]
  | 36 => #[0x401700,0x3f1800,0x3f1801,0x3c00393f1806,0x460043401806,0x50004b401807,0x62005b401909,0x6b006240190a,0x70006741190a,0x78006d41190b,0x80007441190c,0x8c007e42190d,0x94008342190e,0x9c008942190f,0x9f008c43190f,0xa70091431910,0xbd00a2451a12,0xc500a7451a13,0xcf00ad461a14,0xd800b3471a15,0xe200b9481a16,0xe900bc481a17,0xec00be491a17,0xf500c34a1a18,0x10c00d04d1b1a,0x11500d44e1b1b,0x11e00d74f1b1c,0x12000d8501b1c,0x12800da501b1d,0x12900db511b1d,0x12b00dc521b1d,0x13200dd521b1e,0x14100e6551c1f,0x14300e6561c1f,0x14500e7571c1f,0x14600e8581c1f,0x13c00eb591d1d,0x13500e9591d1c,0x13300e8581d1c,0x12c00e7581d1b,0x12500e5581d1a,0x12300e4571d1a,0xe100c5511e12,0xde00c3501e12,0xd800bf501e11,0xd500bd4f1e11,0xce00b94f1e10,0xc500b24e1e0f,0xc200b04d1e0f,0xbb00ab4d1e0e,0xb200a34c1e0d,0xa8009c4b1e0c,0x9e00944a1e0b,0x100009351f0b,0x3b0030341f0d,0x540047331f0f,0x630054331f10,0x6a0059321f11,0x770064321f12,0x8a0072311f14,0xa00084311f16,0xc200ab481d11,0xba00a6481d10,0xb300a1481d0f]
  | 37 => #[0xb0009e471d0f,0xa90099471d0e,0xa10094471d0d,0x9a008e471d0c,0x8f0085461d0b,0x88007f461d0a,0x391c05,0x381c06,0x371c07,0x301b0e,0x2b001e301b0f,0x17000c2f1b0f,0x29001c2e1b10,0x4100312e1b11,0x3600272d1b11,0x4200302c1b12,0x4c00392b1b13,0x5e00472b1b14,0x5600402a1b14,0x7c005c271a18,0x770057261a18,0x840061261a19,0x7f005d251a19,0x870062241a1a,0x8f0067231a1b,0x9c0070231a1c,0x97006d221a1c,0x9c006d21191d,0xa8007621191e,0xa4007220191e,0xb0007921181f,0xb4007c22181f,0xad007823181e,0xb1007c24181e,0xa6007425171d,0xaa007726171d,0xae007a27171d,0xa7007728171c,0xab007a29171c,0xa0007329171b,0xa500772a171b,0x9e00732b171a,0x95006c2c1619,0x9900702d1619,0x93006d2e1618,0x9700712f1618,0x8d00692f1617,0x91006e301617,0x8c006a311616,0x810063311615,0x860067321615,0x7e0061331514,0x78005e341513,0x73005b351512,0x6e0058361511,0x690055371510,0x65005338150f,0x60005039150e,0x55004739150d,0x4f00423a140c,0x4b00413b140b,0x3f00363b140a,0x49003f3c140a,0x3c00343c1409]
  | 38 => #[0x2e00283c1408,0x2d00283d1407,0x1b00173d1406,0x1c00193e1305,0x3e1304,0x3e1303,0x3f1301,0x3f1300,0x2b00263e1206,0x3700323e1207,0x42003b3e1208,0x4200393d1109,0x4d00423d110a,0x4f00433c110b,0x59004b3c110c,0x5100433b110c,0x5c004c3b110d,0x6600533b110e,0x6900543a110f,0x6700513a100f,0x6a0052391010,0x730059391011,0x6e0054381011,0x720055371012,0x760057361013,0x7f005d361014,0x7a0058351014,0x7b0056340f15,0x7f0057330f16,0x89005d330f17,0x840059320f17,0x89005b310f18,0x8d005c300f19,0x8900592f0f19,0x8400532f0e19,0x8900552e0e1a,0x8e00572d0e1b,0x8900532c0e1b,0x9300582c0e1c,0x8f00552b0e1c,0x8a00512a0e1c,0x9400572a0e1d,0x89004d290d1d,0x85004a280d1d,0x8a004c270d1e,0x850048260d1e,0x800045250d1e,0x8b004a250d1f,0x7f0040240c1f,0x7a003c230c1f,0x740039220c1f,0x6b0031220b1f,0x65002d210b1f,0x4c001c210a1e,0x430017200a1e,0x3a0013210a1d,0x440019220a1d,0x18000322091c,0x2b000b23091c,0x23091b,0x24091a,0x250919,0x250819,0x260819]
  | 39 => #[0x260818,0x270818,0x270817,0x280817,0x280816,0x290715,0x2a0714,0x2b0714,0x2b0713,0x2c0712,0x2d0711,0x2e0711,0x2e0610,0x2f060f,0x30060f,0x30060e,0x31060d,0x32060c,0x33060b,0x34050a,0x35050a,0x350509,0x360508,0x370507,0x380506,0x390405,0x3a0404,0x3b0403,0x3c0403,0x3c0402,0x3d0401,0x3e0400,0x3f0400,0x490048440205,0x4c0048440206,0x520050450206,0x550050450207,0x5d0058460208,0x600058460209,0x67005f47020a,0x69005f47020b,0x66006648010c,0x66006648010d,0x6c006c49010e,0x6c006c49010f,0x6c006c490110,0x7200724a0111,0x7200724a0011,0x7200724a0012,0x7200724a0013,0x7200724a0014,0x7200724a0015,0x7200724a0016,0x7200724a0017,0x7c00163e021f,0x7900163d021f,0x8a00213c031f,0x8700203b031f,0x8300203b031e,0x8b002939041e,0x82002838041d,0x7e002737041d,0x79002637041c,0x74002536041c]
  | 40 => #[0x7a002d36051b,0x75002b35051b,0x6f002a35051a,0x680028350519,0x620025340519,0x64002b340618,0x5c0028340617,0x530024340616,0x49001f340615,0x40001a330615,0x3e0019340614,0x470022340714,0x3b001b340713,0x2c0012340712,0x160005340711,0x340710,0x34070f,0x35070f,0x35080e,0x35080d,0x36080c,0x36080b,0x37080a,0x380909,0x380908,0x390907,0x390906,0x3a0906,0x3a0905,0x3b0904,0x3d0a02,0x3f0b00,0x53004e440c05,0x5f0058450d06,0x6a0061460d07,0x740068470d08,0x79006b470d09,0x820070480d0a,0x860074490d0a,0x8c0076490d0b,0x95007a4a0d0c,0x9900804b0e0c,0xa200834c0e0d,0xa700844c0e0e,0xaf00874d0e0f,0xb200884e0e0f,0xb800884e0e10,0xc0008c4f0e11,0xc20090500e11,0xc70090500e12,0xcc0095510f12,0xd10095510f13,0xd90099520f14,0xdb009d530f14,0xe1009d530f15,0xe300a1540f15,0xe800a1540f16,0xf000a5550f17,0xfa00a9561018,0x10100ad571019,0x10900b158101a,0x11000b559101b,0x11900b559111c,0x11a00b85a111c]
  | 41 => #[0x12000b85a111d,0x12600b85a111e,0x12b00bc5b121e,0x12f00b85a121f,0x13000b559131f,0x12f00b158131f,0x12d00b057131f,0x12700b057131e,0x12800b756141e,0x12600b755141e,0x11e00b754141d,0x11c00b753141d,0x11400b652141c,0x11200b551141c,0x10c00b551141b,0x10c00ba50151b,0x10600b950151a,0x10400b84f151a,0xfd00b74f1519,0xfb00b64e1519,0xf900b54d1519,0xf200b44d1518,0xf000b34c1518,0xe900b14c1517,0xe000b04a1616,0xd900ad4a1615,0xd700ab491615,0xd000a9491614,0xcd00a7481614,0xc700a3481613,0xbd009e471612,0xb30098461611,0xa90091451610,0xa0008b44170f,0x99008744170e,0x8e007e43170d,0x86007943170c,0x7b006f42170b,0x73006942170a,0x66005e411709,0x330031401804,0x280027401803,0x1d001c401802,0x100010401801,0x401800,0x2400223f1904,0x32002f3f1905,0x3d00393f1906,0x470043401906,0x50004b401907,0x590053401908,0x9d008b421a0f,0xa0008e431a0f,0xa80093431a10,0xb3009b441a11,0xba00a0441a12,0xf700c64a1b18,0x10000cb4b1b19,0x10300cc4c1b19,0x10a00cf4c1b1a,0x13600e3531c1e,0x13800e4541c1e,0x10d00d0441d1c,0x10700ce451d1b]
  | 42 => #[0xff00cb451d1a,0x10100cd461d1a,0xf900c9461d19,0xfb00cb471d19,0xf200c4471c18,0xeb00c0471c17,0xe500be481c16,0xde00ba481c15,0xd700b6481c14,0xcf00b2481c13,0xc800ae481c12,0xc100a9481c11,0xb900a4481c10,0xb2009f481c0f,0xaf009d471c0f,0xa80098471c0e,0xa10092471c0d,0x99008d471c0c,0x8f0084461c0b,0x87007e461c0a,0x7b0074451b09,0x74006e451b08,0x6d0068451b07,0x61005d441b06,0x540051431b05,0x4c004a431b04,0x240024411b01,0x401b00,0x3f1b00,0x3e1b00,0x3d1b01,0x3b1a03,0x3a1a04,0x391a05,0x391a06,0x381a06,0x371a07,0x361a08,0x351a09,0x351a0a,0x341a0a,0x331a0b,0x321a0c,0x311a0d,0x301a0e,0x22001530190f,0x2f190f,0x1e00122e1910,0x3b002a2e1911,0x2e001e2d1911,0x3a00292c1912,0x4500312b1913,0x5700402b1914,0x4f00392a1914,0x590040291915,0x620047281916,0x710053281917,0x6b004d271917,0x760055271818,0x70004f261818,0x7d005a261819,0x780055251819,0x80005a24181a,0x88006023181b]
  | 43 => #[0x95006823181c,0x90006422181c,0x99006922171d,0x94006521171d,0xa0006d21171e,0x9c006920171e,0xa8007120171f,0xa4006c20161f,0xa8007021161f,0xac007322161f,0xa5006f23161e,0xa1006b23151e,0xa5006e24151e,0xa9007125151e,0x9e006b25151d,0xa2006e26151d,0xa7007227151d,0xa0006e28151c,0xa1006d29141c,0x96006729141b,0x9a006a2a141b,0x9400672b141a,0x8e00642c1419,0x9200682d1419,0x8d00652e1418,0x9100692f1418,0x8700622f1417,0x880062301317,0x830060311316,0x780058311315,0x7d005d321315,0x78005a331314,0x730058341313,0x6e0055351312,0x690052361311,0x67004f361211,0x62004d371210,0x5e004b38120f,0x5a004939120e,0x4f004039120d,0x4b003e3a120c,0x48003c3b120b,0x39002f3b110a,0x4400393c110a,0x37002f3c1109,0x2900223c1108,0x2800233d1107,0x1500113d1106,0x2900253e1106,0x1900163e1105,0x3e1104,0x3e1103,0xb000a3f1103,0x3f1001,0x3f1000,0x700063f0f03,0x1d001a3f0f04,0x2a00263f0f05,0x2700223e0f06,0x33002d3e0f07,0x3e00363e0f08,0x3f00353d0f09,0x49003e3d0f0a,0x48003c3d0e0a]
  | 44 => #[0x49003b3c0e0b,0x5300433c0e0c,0x4b003c3b0e0c,0x5500433b0e0d,0x5f004a3b0e0e,0x62004b3a0e0f,0x65004b390e10,0x6b004e390d11,0x650048380d11,0x680049370d12,0x6c004a360d13,0x750050360d14,0x6f004b350d14,0x73004c340d15,0x730048330c16,0x7c004d330c17,0x770049320c17,0x7b004a310c18,0x7f004c300c19,0x7a00482f0c19,0x7400412f0b19,0x7900432e0b1a,0x7d00442d0b1b,0x7800402c0b1b,0x8200452c0b1c,0x7d00422b0b1c,0x77003e2a0b1c,0x8100432a0b1d,0x750038290a1d,0x6f0035280a1d,0x740036270a1e,0x6e0033260a1e,0x68002f250a1e,0x740034250a1f,0x64002924091f,0x5d002523091f,0x56002022091f,0x48001722081f,0x3f001221081f,0x21071e,0x20071e,0x21071d,0x22071d,0x22061c,0x23061c,0x23061b,0x24061a,0x250619,0x250519,0x260519,0x260518,0x270518,0x270517,0x280517,0x280516,0x290415,0x2a0414,0x2b0414,0x2b0413,0x2c0412,0x2d0411,0x2e0411,0x2e0310,0x2f030f]
  | 45 => #[0x30030f,0x30030e,0x31030d,0x32030c,0x32020c,0x33020b,0x34020a,0x35020a,0x350209,0x360208,0x370207,0x380206,0x390105,0x3a0104,0x3b0103,0x3c0103,0x3c0102,0x3d0101,0x3e0100,0x3f0100,0x480048440006,0x500050450006,0x500050450007,0x580058460008,0x580058460009,0x5f005f47000a,0x5f005f47000b,0x66006648000c,0x66006648000d,0x6c006c49000e,0x6c006c49000f,0x6c006c490010,0x86004844021e,0x9c003e43031f,0x9a003342031f,0x98002441031f,0x96002140031f,0x9e00353b051e,0x9a00343a051e,0x97003339051e,0x8e003238051d,0x98003b38061d,0x94003a37061d,0x8e003937061c,0x8a003836061c,0x84003636061b,0x7f003435061b,0x78003335061a,0x81003b35071a,0x7a0039350719,0x740036340719,0x6d0033340718,0x640030340717,0x5b002c340716,0x59002f340815,0x520029330815,0x4f0029340814,0x430022340813,0x36001a340812,0x2e0017340911,0x170008340910,0x34090f,0x10000435090f,0x35090e]
  | 46 => #[0x35090d,0x36090c,0x360a0c,0x360a0b,0x370a0a,0x380a09,0x380a08,0x390a07,0x390a06,0x3a0a06,0x3a0b05,0x3b0b04,0x3b0b03,0x3c0b03,0x3d0b02,0x3d0b01,0x3e0b00,0x3f0e00,0x400e00,0x240024410f01,0x2a0029410f02,0x3a0039420f03,0x430041430f03,0x480045430f04,0x550051440f05,0x60005a450f06,0x6b0063460f07,0x76006c471008,0x7c0070471009,0x86007748100a,0x89007b49100a,0x8f007d49100b,0x9800834a100c,0x9c00864b100c,0xa4008b4c100d,0xaa008d4c100e,0xb400944d110f,0xb700964e110f,0xbc00984e1110,0xc5009b4f1111,0xc7009c501111,0xcd009d501112,0xd0009e511112,0xd5009f511113,0xdd00a0521114,0xdf00a0531114,0xe500a1531115,0xe900a8541215,0xef00a8541216,0xf700a8551217,0xff00a9561218,0x10600ad571219,0x11100b158131a,0x11800b559131b,0x11e00b559131c,0x12000b85a131c,0x12600b85a131d,0x12900b85a141d,0x12f00b85a141e,0x13100bc5b141e,0x13500b85a141f,0x13800bf5a151f,0x13600bf59151f,0x13500bf58151f]
  | 47 => #[0x12f00c557161e,0x12d00c556161e,0x12c00c455161e,0x12300c454161d,0x12100c353161d,0x11900c252161c,0x11900c751171c,0x11300c651171b,0x11100c550171b,0x10a00c350171a,0x10800c24f171a,0x10100c14f1719,0xff00c04e1719,0xfd00be4d1719,0xf600bd4d1718,0xf400bb4c1718,0xed00b94c1717,0xeb00b74b1717,0xe200b34a1716,0xdb00b14a1715,0xda00b2491815,0xd300ae491814,0xd100ac481814,0xca00a9481813,0xc000a3471812,0xb6009c461811,0xac0095451810,0xa5009045180f,0xa1008d44180f,0x9a008844180e,0x90008143190d,0x88007b43190c,0x7c007242190b,0x74006b42190a,0x680060411909,0x5f0059411908,0x570052411907,0x4e004a411906,0x3d003a401905,0x330031401904,0x290027401903,0x1d001d401a02,0x110010401a01,0x3f1a01,0x3f1a02,0x1400123f1a03,0x2500233f1a04,0x32002f3f1a05,0x3e003a3f1a06,0x480044401a06,0x51004c401a07,0x5b0055401b08,0x64005d401b09,0x6d0064401b0a,0x720069411b0a,0x7a0070411b0b,0x820076411b0c,0x8e0080421b0d,0x960086421b0e,0x9e008c421b0f,0xa1008f431b0f,0xa90095431b10,0xb4009d441b11,0xbc00a2441b12]
  | 48 => #[0xbe00a4451b12,0xc600a9451b13,0xd000b0461b14,0xd200b2461c14,0xdc00b8471c15,0xed00c2481c17,0xef00c4491c17,0xf900c94a1c18,0x10200ce4b1c19,0x10400d04c1c19,0x10c00d24c1c1a,0x10e00d44d1c1a,0x11700d84e1c1b,0x12000db4f1c1c,0x12200dc501c1c,0x12a00de501c1d,0x12c00df511c1d,0x12d00e0521c1d,0x13500e2521c1e,0x13900e7531d1e,0x13a00e8541d1e,0x14400ea551d1f,0x14500eb561d1f,0x14700ec571d1f,0x14900ec581d1f,0x14a00ed591d1f,0x14300ec591d1e,0x11e00e5571e19,0x11c00e4561e19,0x11500e1561e18,0x10c00dd551e17,0x10300d9541e16,0xfc00d6541e15,0xfa00d4531e15,0xf300d1531e14,0xf100cf521e14,0xea00cb521e13,0x11300cb3d1c1f,0x11600cd3e1c1f,0x11800cf3f1c1f,0x11000cc3f1c1e,0x11200cd401c1e,0x11400cf411c1e,0x10e00cd421c1d,0x11000ce431c1d,0x10b00cd441c1c,0x10500cb451c1b,0xfd00c8451c1a,0xff00c9461c1a,0xf800c6461c19,0xfa00c8471c19,0xf000c1471b18,0xe900be471b17,0xe400bc481b16,0xdc00b8481b15,0xd500b4481b14,0xce00b0481b13,0xc700ac481b12,0xbf00a7481b11,0xb800a3481b10,0xb1009e481b0f,0xae009b471b0f,0xa70096471b0e,0x9f0090471a0d]
  | 49 => #[0x98008b471a0c,0x8d0082461a0b,0x86007d461a0a,0x7b0073451a09,0x74006d451a08,0x6c0067451a07,0x60005c441a06,0x530050431a05,0x4c004a431a04,0x2b002b411902,0x240024411901,0x401900,0x3e1900,0x3d1901,0x3d1902,0x3c1903,0x3b1903,0x3a1904,0x391905,0x391906,0x381906,0x371907,0x361808,0x351809,0x35180a,0x34180a,0x33180b,0x32180c,0x31180d,0x30180e,0x1c001030180f,0x2f180f,0x17000b2e1810,0x3200222e1711,0x2300142d1711,0x3100202c1712,0x3d00292b1713,0x5000392b1714,0x4700312a1714,0x510038291715,0x5a003f281716,0x6a004b281717,0x630045271717,0x720051271718,0x6c004b261718,0x760052261619,0x70004d251619,0x78005224161a,0x80005723161b,0x8d006023161c,0x88005c22161c,0x95006422161d,0x90006021161d,0x8c005b21151d,0x98006421151e,0x93006020151e,0x9f006720151f,0x9b006220141f,0x9f006621141f,0xa4006922141f,0x98006123131e,0x9c006424131e,0xa1006825131e,0x96006125131d]
  | 50 => #[0x9a006526131d,0x9a006327121d,0x94006028121c,0x98006429121c,0x8e005d29121b,0x9200612a121b,0x8c005e2b121a,0x86005b2c1219,0x87005b2d1119,0x8200582e1118,0x87005c2f1118,0x7c00562f1117,0x81005a301117,0x7c0058311116,0x710050311115,0x770055321115,0x720053331114,0x6a004d341013,0x65004a351012,0x610048361011,0x5d0046371010,0x59004538100f,0x55004339100e,0x470037390f0d,0x4400363a0f0c,0x4200353b0f0b,0x35002b3b0f0a,0x4000353c0f0a,0x34002b3c0f09,0x24001d3c0f08,0x25001f3d0f07,0xa00063d0e06,0x2500203e0e06,0x1400103e0e05,0x3e0e04,0x3e0e03,0x500033f0e03,0x3f0e02,0x3f0e01,0x3f0d01,0x3f0d02,0x3f0d03,0x1b00183f0d04,0x2800243f0d05,0x22001d3e0c06,0x2f00283e0c07,0x3a00313e0c08,0x39002f3d0c09,0x4400373d0c0a,0x4200333c0b0b,0x4c003a3c0b0c,0x4300323b0b0c,0x4d00393b0b0d,0x57003f3b0b0e,0x59003f3a0b0f,0x5b003f390b10,0x640045390b11,0x5a003a380a11,0x5c003a370a12,0x5f003b360a13,0x680040360a14,0x62003b350a14,0x65003c340a15,0x69003c330a16]
  | 51 => #[0x6c003b330917,0x660036320917,0x6a0037310918,0x6d0038300919,0x6700342f0919,0x6b00352e091a,0x63002d2e081a,0x67002e2d081b,0x60002a2c081b,0x6a002f2c081c,0x64002b2b081c,0x5e00272a081c,0x69002c2a081d,0x57002029071d,0x50001b28071d,0x54001d27071e,0x4d001926071e,0x44001425071e,0x52001a25071f,0x36000c24061f,0x2a000723061f,0x18000222061f,0x22051f,0x21051f,0x21041e,0x20041e,0x21041d,0x22041d,0x22031c,0x23031c,0x23031b,0x24031a,0x24021a,0x250219,0x260219,0x260218,0x270218,0x270217,0x280217,0x280216,0x290115,0x2a0114,0x2b0114,0x2b0113,0x2c0112,0x2d0111,0x2e0011,0x2e0010,0x2f000f,0x30000f,0x30000e,0x31000d,0x32000c,0x33000b,0x34000a,0x35000a,0x350009,0x360008,0x370007,0x380006,0x390005,0x3a0004,0x3c0002,0x8500724a0214]
  | 52 => #[0x9900724a0317,0x9b00724a0318,0xa8006c490419,0xba005f47051d,0xb8005846051d,0xb9005045051e,0xb7004844051e,0xc0004042061f,0xbe004041061f,0xbb004040061f,0xc1004a3f071f,0xbe004a3e071f,0xbb00493d071f,0xb800493c071f,0xb500483b071f,0xb800513b081e,0xb400503a081e,0xb1004f39081e,0xa8004d38081d,0xae005538091d,0xab005437091d,0xa4005237091c,0xa1005136091c,0x9a004f36091b,0x96004d35091b,0x8e004b35091a,0x940052350a1a,0x8d004f350a19,0x88004c340a19,0x800049340a18,0x780045340a17,0x6f0041340a16,0x6a0042340b15,0x64003d330b15,0x60003c340b14,0x560035340b13,0x4a002d340b12,0x3c0024340b11,0x32001d340c10,0x1b000c340c0f,0x2d001a350c0f,0x120007350c0e,0x350c0d,0x360c0c,0x360d0b,0x370d0a,0x380d09,0x380d08,0x390d07,0x390d06,0x3a0d06,0x3a0d05,0x3b0e04,0x3b0e03,0x3c0e03,0x3d0e02,0x3d0e01,0x3e0e00,0x3f1100,0x240024411101,0x2a0029411102,0x3b0039421103,0x430042431103,0x490046431104]
  | 53 => #[0x560053441205,0x62005d451206,0x6d0066461207,0x77006f471208,0x7d0073471209,0x87007a48120a,0x8b007e49120a,0x91008149120b,0x9c008a4a130c,0x9f008d4b130c,0xa800934c130d,0xae00954c130e,0xb7009a4d130f,0xb9009d4e130f,0xbf009f4e1310,0xc800a34f1311,0xca00a5501311,0xd000a6501312,0xd400ac511412,0xda00ad511413,0xe300b0521414,0xe500b1531414,0xeb00b2531415,0xed00b3541415,0xf300b4541416,0xfb00b5551417,0x10300b6561418,0x10d00bd571519,0x11500be58151a,0x11d00be59151b,0x12400be59151c,0x12500bf5a151c,0x12e00c55a161d,0x13500c65a161e,0x13600c65b161e,0x13b00c65a161f,0x13e00cc5a171f,0x13c00cc59171f,0x13a00cc58171f,0x13200cb57171e,0x13300d156181e,0x13100d055181e,0x12800cf54181d,0x12600ce53181d,0x11e00cd52181c,0x11c00cc51181c,0x11500ca51181b,0x11500ce50191b,0x10e00cc50191a,0x10c00cb4f191a,0x10500c94f1919,0x10300c84e1919,0x10100c74d1919,0xfa00c44d1918,0xf800c34c1918,0xf100c04c1917,0xef00be4b1917,0xe500ba4a1916,0xde00b74a1915,0xdc00b5491915,0xd500b1491914,0xd200af481914,0xcd00ae481a13,0xc300a7471a12]
  | 54 => #[0xb900a0461a11,0xae0099451a10,0xa70094451a0f,0xa40091441a0f,0x9c008b441a0e,0x910083431a0d,0x89007d431a0c,0x7d0073421a0b,0x75006c421a0a,0x690062411b09,0x60005b411b08,0x580053411b07,0x4f004b411b06,0x480044401b06,0x3e003c401b05,0x340032401b04,0x290028401b03,0x1e001d401b02,0x110011401b01,0x3f1b01,0x3f1b02,0x1400133f1b03,0x1500143f1c03,0x2600243f1c04,0x3300313f1c05,0x3f003c3f1c06,0x490045401c06,0x52004e401c07,0x5c0056401c08,0x65005e401c09,0x6e0065401c0a,0x72006a411c0a,0x7b0071411c0b,0x830078411c0c,0x8f0082421c0d,0x970088421c0e,0x9f008e421c0f,0xa30091431c0f,0xaa0096431c10,0xb5009f441c11,0xbd00a4441c12,0xc000a6451c12,0xc700ab451c13,0xd300b4461d14,0xdd00bb471d15,0xe700c1481d16,0xee00c5481d17,0xf100c7491d17,0xfa00cc4a1d18,0x10400d14b1d19,0x10600d34c1d19,0x10e00d64c1d1a,0x11000d74d1d1a,0x11900db4e1d1b,0x12200df4f1d1c,0x12400e0501d1c,0x12c00e2501d1d,0x12e00e3511d1d,0x12f00e4521d1d,0x13700e6521d1e,0x14b00f1581e1f,0x14d00f2591e1f,0x14500f0591e1e,0x13e00ef591e1d]
  | 55 => #[0x13700ed591e1c,0x13500ec581e1c,0x12e00eb581e1b,0x12700e9581e1a,0x12500e7571e1a,0x381d07,0x371d08,0x371d09,0x361d0a,0x351d0b,0x2c0023351d0c,0x1a0012341d0c,0x36002c341d0d,0x49003c341d0e,0xdd00a9331c1c,0xe600af331c1d,0xe900b1341c1d,0xf500b8351c1e,0xf800ba361c1e,0xfa00bc371c1e,0x10300c0371c1f,0x10600c2381c1f,0x10900c4391c1f,0x10b00c63a1c1f,0x10e00c83b1c1f,0x11000ca3c1c1f,0x11100c73d1b1f,0x11300c93e1b1f,0x11600cb3f1b1f,0x10d00c83f1b1e,0x11000ca401b1e,0x11200cb411b1e,0x10c00c9421b1d,0x10e00cb431b1d,0x10800c9441b1c,0x10300c8451b1b,0x10100c4451a1b,0xf900c1451a1a,0xfb00c3461a1a,0xf400c0461a19,0xf600c1471a19,0xef00be471a18,0xe700bb471a17,0xdb00b5481a15,0xd400b2481a14,0xcb00ab481913,0xc400a7481912,0xbd00a3481911,0xb6009f481910,0xaf009b48190f,0xac009847190f,0xa5009347190e,0x9e008e47190d,0x97008947190c,0x8c008146190b,0x85007c46190a,0x790071451809,0x72006c451808,0x6b0066451807,0x5f005b441806,0x530050431805,0x4b0049431804,0x3d003b421803,0x2b002b411802]
  | 56 => #[0x240024411801,0x3e1700,0x3d1701,0x3d1702,0x3c1703,0x3b1703,0x3a1704,0x391705,0x391706,0x381706,0x371707,0x361708,0x351709,0x35160a,0x34160a,0x33160b,0x32160c,0x31160d,0x30160e,0x7000130160f,0x2f160f,0x2e1610,0x2d001d2e1611,0x1c000e2d1611,0x2500152c1512,0x33001f2b1513,0x4800302b1514,0x3e00282a1514,0x48002f291515,0x520036281516,0x620043281517,0x5b003d271517,0x660044271418,0x5f003e261418,0x6e0049261419,0x670043251419,0x70004824141a,0x78004d23141b,0x85005623141c,0x7f005222141c,0x7b004d22131c,0x87005522131d,0x82005121131d,0x8f005921131e,0x8a005520131e,0x91005820121f,0x95005b21121f,0x90005621111f,0x8e005623111e,0x93005a24111e,0x92005725101e,0x87005125101d,0x8c005526101d,0x91005827101d,0x8b005628101c,0x8f005929101c,0x85005329101b,0x8500512a0f1b,0x7f004f2b0f1a,0x79004c2c0f19,0x7f00512d0f19,0x79004e2e0f18,0x7f00532f0f18,0x74004c2f0f17]
  | 57 => #[0x75004c300e17,0x70004a310e16,0x660043310e15,0x6c0048320e15,0x670046330e14,0x630044340e13,0x5f0042350e12,0x57003c360d11,0x53003b370d10,0x50003a380d0f,0x4d0039390d0e,0x410030390d0d,0x3f00303a0d0c,0x3a002c3b0c0b,0x2d00213b0c0a,0x39002d3c0c0a,0x2d00233c0c09,0x1c00143c0c08,0x1e00183d0c07,0x3d0c06,0x20001a3e0b06,0xb00073e0b05,0x3e0b04,0x3e0b03,0x3f0b03,0x3f0b02,0x3f0b01,0x3f0a01,0x3f0a02,0x3f0a03,0x1700143f0a04,0x24001f3f0a05,0x1e00183e0a06,0x1b00153e0906,0x2900213e0907,0x3400293e0908,0x3200263d0909,0x3c002d3d090a,0x3c002b3c090b,0x4600323c090c,0x3800253b080c,0x43002c3b080d,0x4c00323b080e,0x4d00303a080f,0x4e0030390810,0x580035390811,0x4a0028380711,0x4c0028370712,0x4d0027360713,0x57002c360714,0x4f0027350714,0x520027340715,0x540027330716,0x550024330617,0x4d001f320617,0x50001f310618,0x530020300619,0x4b001b2f0619,0x4e001c2e061a,0x3f00122e051a,0x4200132d051b,0x39000e2c051b,0x4500142c051c,0x3c000f2b051c]
  | 58 => #[0x31000b2a051c,0x4000102a051d,0x12000129041d,0x28041d,0x27041e,0x26041e,0x25041e,0x25041f,0x24031f,0x23031f,0x23021f,0x22021f,0x21021f,0x21011e,0x20011e,0x21011d,0x22001d,0x22001c,0x23001c,0x23001b,0x24001a,0x250019,0x260019,0x260018,0x270018,0x270017,0x280017,0x280016,0x290015,0x2a0014,0x2b0014,0x2b0013,0x2c0012,0x2d0011,0x400200,0x240024410201,0x240024410202,0x330033420203,0x3e003e430203,0x3f003e430204,0x550050450306,0x580050450307,0x610058460308,0x640058460309,0x72005f47040b,0xa200724a0514,0xa600724a0515,0xb300724a0617,0xb700724a0618,0xbb00724a0619,0xb9006c490619,0xbf006c490719,0xd2005f47081d,0xd0005846081d,0xd2005445081e,0xd0005444081e,0xd5005d43091e,0xda005d43091f,0xd7005d42091f,0xd5005d41091f,0xd3005d40091f,0xd600653f0a1f,0xd400643e0a1f,0xd100643d0a1f]
  | 59 => #[0xce00633c0a1f,0xcb00623b0a1f,0xca006a3b0b1e,0xc700683a0b1e,0xc40067390b1e,0xba0065380b1d,0xb70063370b1d,0xb50068370c1c,0xb10066360c1c,0xaa0064360c1b,0xa60062350c1b,0x9e005f350c1a,0x9b0062350d19,0x97005f340d19,0x8e005b340d18,0x860057340d17,0x7d0052340d16,0x72004d330e15,0x6d004b340e14,0x57003c340e12,0x4b0033340e11,0x3c0028340e10,0x2f001e340f0f,0x3c0029350f0f,0x29001a350f0e,0x350f0d,0x360f0c,0x360f0b,0x370f0a,0x381009,0x381008,0x391007,0x391006,0x3a1006,0x3a1005,0x3b1004,0x3b1003,0x3c1003,0x3d1102,0x3d1101,0x3e1100,0x240024411401,0x2b002a411402,0x3c003a421403,0x440042431403,0x4a0048431404,0x570054441405,0x63005e451406,0x6f0069461507,0x790072471508,0x800076471509,0x8a007f48150a,0x8e008249150a,0x94008649150b,0x9d008d4a150c,0xa100904b150c,0xaa00974c150d,0xb0009a4c150e,0xb900a04d150f,0xbc00a24e150f,0xc300a74e1610,0xcc00ac4f1611,0xce00ae501611,0xd500b1501612]
  | 60 => #[0xd700b2511612,0xdd00b5511613,0xe600b8521614,0xe800ba531614,0xee00bb531615,0xf000bd541615,0xf800c2541716,0x10100c5551717,0x10900c7561718,0x12200cb59171b,0x12400d059181b,0x12b00d159181c,0x12c00d15a181c,0x13300d25a181d,0x13a00d25a181e,0x13b00d25b181e,0x14300d85a191f,0x14100d859191f,0x13f00d858191f,0x13900dc571a1e,0x13700db561a1e,0x13600db551a1e,0x12d00d9541a1d,0x12b00d8531a1d,0x12200d6521a1c,0x12000d5511a1c,0x11900d3511a1b,0x11900d6501b1b,0x11200d4501b1a,0x11000d34f1b1a,0x10900d14f1b19,0x10700cf4e1b19,0x10500ce4d1b19,0xfe00cb4d1b18,0xfb00c94c1b18,0xf400c64c1b17,0xf200c54b1b17,0xe800c04a1b16,0xe100bc4a1b15,0xdf00ba491b15,0xd800b6491b14,0xc500ab471c12,0xbb00a4461c11,0xb1009c451c10,0xa90097451c0f,0xa60094441c0f,0x9e008e441c0e,0x930085431c0d,0x8b007f431c0c,0x7f0075421c0b,0x77006e421c0a,0x6a0063411c09,0x61005b411c08,0x580054411c07,0x4f004c411c06,0x3f003c401c05,0x350033401d04,0x2a0029401d03,0x1e001d401d02,0x110011401d01,0x3f1d01,0x3f1d02,0x1500143f1d03,0x2600253f1d04]
  | 61 => #[0x3400313f1d05,0x40003c3f1d06,0x490046401d06,0x53004e401d07,0x5c0057401d08,0x65005f401d09,0x6e0066401d0a,0x73006b411d0a,0x7c0072411d0b,0x840079411d0c,0x85007a411e0c,0x910084421e0d,0x99008b421e0e,0xa10091421e0f,0xa50094431e0f,0xad009a431e10,0xb800a2441e11,0xbf00a7441e12,0xc200aa451e12,0xca00af451e13,0xd400b6461e14,0xde00bd471e15,0xf000c7481e17,0xf200c9491e17,0xfc00cf4a1e18,0x10600d44b1e19,0x10800d64c1e19,0x10f00d94c1e1a,0x11100da4d1e1a,0x11b00df4e1e1b,0x12400e34f1e1c,0x12600e4501e1c,0x12e00e6501e1d,0x13000e7511e1d,0x13100e8521e1d,0x13900ea521e1e,0x13b00eb531e1e,0x13c00ec541e1e,0x14600ef551e1f,0x14a00f4561f1f,0x14700ef561e1f,0x14900f0571e1f,0x14b00f4571f1f,0x14d00f5581f1f,0x14f00f6591f1f,0x14700f5591f1e,0x14000f3591f1d,0x13800f1591f1c,0x13700f0581f1c,0x12f00ee581f1b,0x12800ec581f1a,0x12600eb571f1a,0x11f00e8571f19,0x11d00e7561f19,0x11600e4561f18,0x10d00e0551f17,0x10400db541f16,0xfd00d8541f15,0xfb00d6531f15,0xf400d3531f14,0xe200c7511f12,0xd600bf4f1f11,0x10b00c43b1b1f,0x10e00c63c1b1f]
  | 62 => #[0x10c00c7431a1d,0x10600c5441a1c,0xe500b8471917,0xd900b3481915,0xa4009147180e,0x9d008d47180d,0x96008847180c,0x8b008046180b,0x84007b46180a,0x4b0049431704,0x3d003b421703,0x2b002a411702,0x240024411701,0x3c1603,0x3b1603,0x3a1604,0x391605,0x391606,0x381606,0x371607,0x361608,0x351609,0x34150a,0x33150b,0x32150c,0x31150d,0x30150e,0x30150f,0x2f150f,0x2e1510,0x2800182e1511,0x1100062d1511,0x1d000e2c1412,0x2d00192b1413,0x43002c2b1414,0x3900222a1414,0x43002a291415,0x4d0031281416,0x5e003e281417,0x560038271417,0x61003f271318,0x5a0039261318,0x690044261319,0x62003e251319,0x6b004324131a,0x73004823131b,0x80005123131c,0x75004722121c,0x8b005220111f,0x89005023101e,0x88004e240f1e,0x81004b250f1d,0x86004f260f1d,0x8b0053270f1d,0x850050280f1c,0x85004e290e1c,0x7a0048290e1b,0x7f004c2a0e1b,0x7a00492b0e1a,0x7400472c0e19,0x7a004b2d0e19,0x7500492e0e18,0x7500482f0d18,0x6b00422f0d17]
  | 63 => #[0x710046300d17,0x6c0044310d16,0x61003d310d15,0x670043320d15,0x630041330d14,0x5f003f340d13,0x570039350c12,0x530038360c11,0x500037370c10,0x4d0036380c0f,0x4a0035390c0e,0x3a0028390b0d,0x3800283a0b0c,0x3700293b0b0b,0x29001e3b0b0a,0x37002a3c0b0a,0x2a001f3c0b09,0x13000b3c0a08,0x1800113d0a07,0x3d0a06,0x400023e0a05,0x3e0a04,0x3e0a03,0x3f0901,0x3f0902,0x3f0903,0x3f0803,0x1300103f0804,0x21001b3f0805,0x1800123e0806,0x26001e3e0807,0x3100263e0808,0x2b001e3d0709,0x3600253d070a,0x3400223c070b,0x3e00293c070c,0x3300203b070c,0x3e00273b070d,0x48002c3b070e,0x48002b3a070f,0x4200243a060f,0x430023390610,0x4c0027390611,0x430021380611,0x440020370612,0x460020360613,0x4f0025360614,0x3d0017350514,0x400016330516,0x4a001b330517,0x410016320517,0x430016310518,0x33000c310418,0x34000c300419,0x2800072f0419,0x2a00082e041a,0x2d00082d041b,0x1e00042c041b,0x3000092c041c,0x2b031c,0x2a031c,0x2a031d,0x29031d,0x28031d]
  | 64 => #[0x27021e,0x26021e,0x25021e,0x25021f,0x24021f,0x23011f,0x22011f,0x21001f,0x21001e,0x20001e,0x21001d,0x2e0211,0x2e0210,0x2f020f,0x30020f,0x30020e,0x31020d,0x34030a,0x35030a,0x350309,0x360308,0x370307,0x380306,0x380406,0x360033420503,0x3f003e430503,0x43003e430504,0x590050450606,0x5d0050450607,0x670058460608,0x6b0058460609,0x7a005f47070b,0xa300724a0811,0xa700724a0812,0xac00724a0813,0xb100724a0814,0xb500724a0815,0xc300724a0917,0xc700724a0918,0xcc00724a0919,0xca006c490919,0xce006c490a19,0xd3006c490a1a,0xd8006c490a1b,0xd60067480a1b,0xdb0067480a1c,0xd90067470a1c,0xde0067470a1d,0xe3006f470b1d,0xe1006f460b1d,0xe4006f450b1e,0xe2006f440b1e,0xe50077430c1e,0xeb0077430c1f,0xe90077420c1f,0xe60077410c1f,0xe40076400c1f,0xe6007d3f0d1f,0xe4007c3e0d1f,0xe1007b3d0d1f,0xde007a3c0d1f,0xdb00793b0d1f,0xd9007f3b0e1e,0xd6007e3a0e1e]
  | 65 => #[0xd3007c390e1e,0xc90079380e1d,0xc50077370e1d,0xc2007b370f1c,0xbf0079360f1c,0xb70076360f1b,0xb30074350f1b,0xab0070350f1a,0xa3006d350f19,0x9f006a340f19,0xa3006f341019,0x9a006a341018,0x910065341017,0x880060341016,0x7e005a341015,0x790056331015,0x740054341014,0x780058341114,0x6d0050341113,0x620048341112,0x56003f341111,0x480035341110,0x38002734110f,0x43003135110f,0x36002735120e,0x1f001435120d,0x15000c36120c,0x36120b,0x37120a,0x381209,0x381208,0x391207,0x391306,0x3a1306,0x3a1305,0x3b1304,0x3b1303,0x3c1303,0x3d1302,0x3d1301,0x3e1300,0x240024411501,0x2b002a411502,0x3c003b421503,0x440043431503,0x4b0048431504,0x570054441505,0x63005f451506,0x6f0069461607,0x7a0073471608,0x800077471609,0x8b008048160a,0x8e008349160a,0x95008849160b,0x9e008f4a160c,0xa200924b160c,0xab00984c160d,0xb1009c4c160e,0xbb00a44d170f,0xbe00a64e170f,0xc400aa4e1710,0xcd00af4f1711,0xd000b1501711,0xd600b4501712]
  | 66 => #[0xd800b5511712,0xdf00b8511713,0xe700bc521714,0xea00bd531714,0xf000bf531715,0x11c00cf58181a,0x12f00d75a191c,0x13500d85a191d,0x13c00d85a191e,0x13e00d85b191e,0x14500de5a1a1f,0x13a00e0561b1e,0x13800e0551b1e,0x12f00de541b1d,0x12d00dd531b1d,0x12400da521b1c,0x12200d9511b1c,0x11b00d7511b1b,0x10900d24e1c19,0x10600d14d1c19,0xff00ce4d1c18,0xfd00cc4c1c18,0xf600c94c1c17,0xf400c84b1c17,0xea00c24a1c16,0xe300be4a1c15,0xe000bc491c15,0xd900b8491c14,0x940086431d0d,0x8c0080431d0c,0x800076421d0b,0x78006f421d0a,0x6a0064411d09,0x62005c411d08,0x590054411d07,0x50004c411d06,0x3f003d401d05,0x1600153f1e03,0x2700253f1e04,0x3400323f1e05,0x40003d3f1e06,0x4a0046401e06,0x53004f401e07,0x5d0057401e08,0x660060401e09,0x6f0067401e0a,0x74006c411e0a,0x7c0073411e0b,0x13000ea501f1d,0x13300ec521f1d,0x13d00ef531f1e,0x13e00f0541f1e,0x14800f3551f1f,0xf200b4351b1e,0xf500b6361b1e,0xf800b9371b1e,0x10100bc371b1f,0x10300be381b1f,0x10600c0391b1f,0x10900c23a1b1f,0x10e00c33d1a1f,0x11100c53e1a1f,0x11300c73f1a1f,0x10b00c43f1a1e]
  | 67 => #[0x10e00c6401a1e,0x11000c7411a1e,0x10a00c5421a1d,0x10400c244191c,0xff00c045191b,0xf700bd45191a,0xf900bf46191a,0xf200bc461919,0xf400be471919,0xed00bb471918,0xd800b0481815,0xc300a5481812,0xbc00a1481811,0xb5009d481810,0xae009948180f,0xab009647180f,0x9c008b47170d,0x95008747170c,0x8b007e46170b,0x84007946170a,0x790070451709,0x72006b451708,0x6b0065451707,0x5f005b441706,0x52004f431605,0x4b0049431604,0x3c003b421603,0x2b002a411602,0x240024411601,0x3e1600,0x3d1501,0x3d1502,0x3c1503,0x3b1503,0x3a1504,0x391505,0x391506,0x381506,0x371507,0x361508,0x351509,0x35150a,0x34140a,0x33140b,0x32140c,0x31140d,0x30140e,0x30140f,0x2f140f,0x2e1410,0x19000b2e1311,0x2d1311,0x1200052c1312,0x2500132b1313,0x3e00272b1314,0x33001d2a1314,0x3e0025291315,0x48002c281316,0x590039281317,0x4c002d271217,0x5c003a271218,0x550033261218,0x64003f261219,0x5d0039251219]
  | 68 => #[0x65003e24121a,0x6d004323121b,0x7d004a22111d,0x77004621111d,0x84004e21111e,0x7f004a20111e,0x85004c20101f,0x7f0045200f1f,0x7c0044230e1e,0x820048240e1e,0x7b0045250e1d,0x810049260e1d,0x7f0046270d1d,0x7a0044280d1c,0x7f0048290d1c,0x740041290d1b,0x7a00462a0d1b,0x7400432b0d1a,0x6f00412c0d19,0x6f003f2d0c19,0x6a003e2e0c18,0x7000422f0c18,0x65003c2f0c17,0x6c0041300c17,0x67003f310c16,0x5c0038310c15,0x5e0038320b15,0x5a0036330b14,0x520034350b12,0x4f0033360b11,0x4a002e360a11,0x47002d370a10,0x45002d380a0f,0x43002d390a0e,0x360024390a0d,0x3500243a0a0c,0x3400253b0a0b,0x2100153b090a,0x3100233c090a,0x2300183c0909,0xb00053c0908,0x14000d3d0907,0x3d0906,0x3e0905,0x3e0804,0x3e0803,0x3f0802,0x3f0801,0x3f0701,0x3f0702,0x3f0703,0x11000d3f0704,0x1f00193f0705,0x15000e3e0706,0x1000093e0606,0x2000163e0607,0x2b001f3e0608,0x2700193d0609,0x3200203d060a,0x30001d3c060b,0x3a00233c060c,0x2700133b050c,0x32001a3b050d,0x3c001f3b050e]
  | 69 => #[0x3b001d3a050f,0x3b001b390510,0x440020390511,0x300011380411,0x2f000f370412,0x2f000e360413,0x3a0013360414,0x2f000d350414,0x2f000d340415,0x30000c330416,0x270007330317,0x130001320317,0x130001310318,0x140001300319,0x2f0319,0x2f0219,0x2e021a,0x2d021b,0x2c021b,0x2c021c,0x2b021c,0x2a021c,0x2a021d,0x29011d,0x28011d,0x27011e,0x26011e,0x25011e,0x25001f,0x24001f,0x23001f,0x22001f,0x23011b,0x24011a,0x250119,0x260119,0x260118,0x290215,0x2a0214,0x2b0214,0x2b0213,0x2c0312,0x2d0311,0x2e0311,0x30040f,0x30040e,0x31040d,0x32040c,0x33040b,0x34040a,0x35040a,0x350409,0x390505,0x3a0504,0x3d0601,0x3e0600,0x85006648080c,0x8a006648080d,0x94006c49090e,0x99006c49090f,0x9e006c490910,0xa600724a0911,0xb300724a0a13,0xb800724a0a14]
  | 70 => #[0xbd00724a0a15,0xc200724a0a16,0xc700724a0a17,0xcc00724a0a18,0xd000724a0b18,0xd500724a0b19,0xd30070490b19,0xd80070490b1a,0xdd0070490b1b,0xdf0078480c1b,0xe50078480c1c,0xe20078470c1c,0xe80078470c1d,0xe60078460c1d,0xee0080450d1e,0xec007f440d1e,0xea007f430d1e,0xf0007f430d1f,0xed007f420d1f,0xf00086410e1f,0xee0085400e1f,0xeb00843f0e1f,0xe800843e0e1f,0xe500833d0e1f,0xe700883c0f1f,0xe400873b0f1f,0xdd00863b0f1e,0xda00843a0f1e,0xd70083390f1e,0xcd007f380f1d,0xd1008538101d,0xce008337101d,0xc6008037101c,0xc3007e36101c,0xbb007b36101b,0xb7007935101b,0xaf007535101a,0xb2007a35111a,0xaa0076351119,0xa60073341119,0x9d006f341118,0x94006a341117,0x8b0064341116,0x80005e331215,0x7b005b341214,0x700054341213,0x65004c341212,0x590043341211,0x4c0038341210,0x40002f34130f,0x49003835130f,0x39002b35130e,0x24001835130d,0x1b001136130c,0x36130b,0x37130a,0x381309,0x381308,0x391407,0x391406,0x3a1406,0x3a1405,0x3b1404,0x3b1403]
  | 71 => #[0x3c1403,0x3d1402,0x3d1401,0x3e1500]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (575/1000) (600/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 4548 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4544 : ∀ i : Fin 4, validPacked (4544+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4548) : validPacked i := by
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
  have hh := validCert_4544 ⟨i-4544,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨224,32,0,24⟩
def refs0 : Array ℕ := #[0xe000d000c000b000a00090008000800070006000500040003000200010000,0x1e001d001c001b001a0019001800170016001500140013001200110010000f,0x2700260025002500240024002300230022002200220021002100200020001f,0x2b002b002b002b002b002b002b002b002a0029002800290028002700270027,0x33003200320031003100300030002f002e002d002d002d002c002c002c002c,0x4200410040003f003e003d003c003b003a0039003800370036003500350034,0x500050004f004e004d004c004b004a00490048004800470046004500440043,0x5e005d005c005b005a005a0059005800570056005500540053005200520051,0x6b006a00690068006700660065006400630062006100610060005f005e005e,0x770077007600760075007400730072007200710070006f006e006d006c006c,0x8300820081008100800080007f007e007d007c007c007b007b007a00790078,0x8d008c008c008b008b008a008a008a00890089008800870086008500840084,0x920092009200910091009000900090008f008f008f008f008e008e008e008d,0x9d009c009c009b009b009a0099009800970096009500950094009300930092,0xac00ac00ab00aa00a900a800a700a600a500a400a300a200a100a0009f009e,0xbc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad,0xc900c800c800c700c600c500c400c400c300c200c100c000bf00be00bd00bc,0xd500d500d400d400d300d200d200d100d100d000cf00ce00cd00cc00cb00ca,0xde00dd00dd00dc00db00db00da00da00d900d900d900d800d800d700d700d6,0xe700e600e600e500e500e400e400e300e200e100e100e000e000df00df00df,0xf000ef00ef00ee00ee00ed00ed00ec00eb00ea00ea00e900e900e800e800e7,0xf900f800f800f700f700f600f500f500f400f300f200f200f100f100f100f0,0x1040104010301020101010000ff00fe00fe00fd00fd00fc00fb00fb00fa00fa,0x1110110010f010e010d010d010c010b010a010a010901080107010601060105,0x120011f011e011d011c011b011a011901180117011601150114011301120111,0x12d012d012c012b012a01290129012801270126012501240123012201210121,0x1390138013801370136013601350135013401340133013201310130012f012e,0x13e013e013e013e013e013d013d013d013c013c013c013c013b013a013a013a,0x14501450144014301420142014101410140014001400140013f013f013f013f,0x15201510150014f014e014d014d014c014b014b014a01490148014701470146,0x15d015d015c015b015a015a0159015801580157015701560155015501540153,0x16c016c016b016a0169016801670166016501640163016201610160015f015e,0x17601750175017401730172017101710170016f016e016e016d016b016c016c,0x1830183018201810180017f017f017e017d017c017b017b017a017901780177,0x1910190018f018e018d018c018b018a01890189018801870187018601850184,0x19a019a01990199019801980198019701960195019501940194019301920192,0x19f019f019f019d019e019d019d019d019c019c019c019c019b019b019b019b,0x1ab01aa01a901a801a701a601a501a501a401a401a301a301a201a101a101a0,0x1b801b801b701b601b501b401b301b201b101b001b001af01ae01ad01ac01ac,0x1c801c701c601c501c401c301c201c101c001bf01be01bd01bc01bb01ba01b9,0x1d701d601d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca01c9,0x1e101e101e001e001df01de01de01dd01dd01dc01db01db01da01d901d801d8,0x1ec01eb01ea01ea01e901e801e701e701e601e601e501e401e401e301e301e2,0x1f601f501f501f401f301f301f201f101f001ef01ef01ee01ee01ed01ed01ec,0x20001ff01ff01fe01fe01fd01fd01fc01fb01fa01fa01f901f901f801f801f7,0x20b020a020a0209020902080208020702060206020502040203020302020201,0x2170217021602150214021302120211021102100210020f020e020e020d020c,0x22502240223022202210220021f021e021d021c021b021a021902190218]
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

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨224,32,24,24⟩
def refs1 : Array ℕ := #[0x2340233023202310230022f022e022e022d022c022b022a0229022802270226,0x2440243024202410240023f023e023d023c023b023a02390238023702360235,0x24d024c024b024b024a024a0249024902480248024802470247024602460245,0x25102510251025102510251025102510250024f024e024f024e024d024d024d,0x258025802580257025702560256025502540253025302530252025202520252,0x2670266026502640263026202610260025f025e025d025c025b025a025a0259,0x27402740273027202710270026f026e026e026d026d026c026b026a02690268,0x28202810280027f027e027e027d027c027b027a027902780277027602760275,0x28f028e028d028c028b028a0289028802870286028502850284028302820282,0x29c029c029b029a029902980297029602960295029402930292029102900290,0x2a802a702a602a602a502a502a402a302a202a102a102a002a0029f029e029d,0x2b002b002b002af02af02ae02ae02ae02ad02ad02ac02ac02ab02aa02a902a9,0x2b402b402b402b302b302b302b302b302b202b202b202b202b102b102b102b0,0x2bf02be02be02bd02bc02bb02ba02ba02b902b802b702b702b602b502b502b4,0x2ce02ce02cd02cc02cb02ca02c902c802c702c602c502c402c302c202c102c0,0x2de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002cf,0x2eb02ea02ea02e902e802e702e602e602e502e402e302e202e102e002df02de,0x2f602f602f502f502f402f302f302f202f202f102f000cf02ef02ee02ed02ec,0xde00dd00dd02fd02fc02fc02fb02fb02fa02fa02fa02f902f902f802f802f7,0x3010300030002ff02ff02fe02fe00e300e200e100e100e000e000df00df00df,0x30a030903090308030803070307030603050304030403030303030203020301,0xf900f800f800f700f700f600f500f500f400f300f200f200f100f100f1030a,0x1040104010301020101010000ff00fe00fe00fd00fd00fc00fb00fb00fa00fa,0x30b0110010f010e010d010d010c010b010a010a010901080107010601060105,0x31a0319031803170316031503140313031203110310030f030e030d030c030b,0x12d012d012c012b012a01290129012801270320031f031e031d031c031b031b,0x3290328032803270326032603250325032403240323032203210130012f012e,0x32d032d032d032d032d013e013e013e032c032c032c032c032b032a032a032a,0x3340334033303320331033103300330032f032f032f032f032e032e032e032e,0x3410340033f033e033d033c033c033b033a033a033903380337033603360335,0x34d034d034c034b034a03490348034703470346034603450344034403430342,0x35c035c035b035a0359035803570356035503540353035203510350034f034e,0x3650364036403630362036103600360035f035e035d0359035a035b035c035c,0x372037203710370036f036e036e036d036c036b036a036a0369036803670366,0x37f037e037d037c037b037a0379037903780378037703760376037503740373,0x387038703870387038603860386038503840383038303820382038103800380,0x38c038c038c038a038b038a038a038a03890389038903890388038803880388,0x39803970396039503940393039203920391039103900390038f038e038e038d,0x3a603a503a403a303a203a103a0039f039e039d039d039c039b039a03990399,0x3b503b403b303b203b103b003af03ae03ad03ad03ac03ab03aa03a903a803a7,0x3c303c203c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b5,0x3cd03cd03cc03cc03cb03ca03ca03c903c903c803c703c703c603c503c403c4,0x3d803d703d603d603d503d403d303d303d203d203d103d003d003cf03cf03ce,0x3e103e003e003df03de03de03dd03dd03dc03db03db03da03da03d903d903d8,0x3ea03ea03ea03e903e903e803e803e703e603e503e503e403e403e303e303e2,0x3f503f403f403f303f303f203f203f103f003f003ef03ee03ed03ed03ec03eb,0x2170217021602150214021302120211021102100210020f020e020e020d020c,0x226040304020401040003ff03fe03fd03fc03fb03fa03f903f803f703f703f6]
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

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨224,32,48,12⟩
def refs2 : Array ℕ := #[0x41204110410040f040e040d040c040c040b040a040904080407040604050404,0x42204210420041f041e041d041c041b041a0419041804170416041504140413,0x42b042a04290429042804280427042704260426042604250425042404240423,0x42f042f042f042f042f042f042f042f042e042d042c042d042c042b042b042b,0x436043604360435043504340434043304320431043104310430043004300430,0x446044504440443044204410440043f043e043d043c043b043a043904380437,0x4530453045204510450044f044e044d044d044c044c044b044a044904480447,0x460045f045e045d045c045c045b045a02890459045804570456045504550454,0x46d046c046b046a046904680467046604650464046304630462046104600460,0x47a047a04790479047804770476047504740473047204710470046f046e046e,0x48604850484048404830483048204810480047f047f047e047e047d047c047b,0x48f048f048e048d048d048c048c048c048b048b048a048a0489048804870487,0x49304930493049204920492049204920491049104910491049004900490048f,0x49d049c049c049b049b049a0499049904980497049604960495049404940493,0x4ac04ac04ab04aa04a904a804a704a604a504a404a304a204a104a0049f049e,0x30b04bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad,0x4c104c004c004bf04be04bd0119031304bc03110310030f030e030d030c030b,0x4cc04cc04cb04cb04ca04c904c904c804c804c704c604c604c504c404c304c2,0x4d504d404d404d304d204d204d104d104d004d004d004cf04cf04ce04ce04cd,0x4e004df04df04de04de04dd04dd04dc04db04da04d904d804d704d604d604d6,0x4e904e804e804e704e704e604e604e504e404e304e304e204e204e104e104e0,0xf900f804f000f700f704ef04ee04ee04ed04ec04eb04eb04ea04ea04ea04e9,0x1040104010301020101010000ff00fe00fe00fd00fd00fc00fb00fb00fa04f1,0x1110110010f010e010d010d010c010b010a010a010901080107010601060105,0x31a0319031803170316011b011a011901180117011601150114011301120111,0x12d012d012c012b012a01290129012801270320031f031e031d031c031b031b,0x3290328032803270326032603250325032403240323032203210130012f012e,0x32d032d032d032d032d032d032d032d04f2032c032c032c032b032a032a032a,0x3340334033304f604f504f504f404f404f3032f032f032f032e032e032e032e,0x3410340033f033e04fa04f904f904f804f704f7033903380337033603360335,0x34d034d034c034b034a034a04fe04fd04fd04fc04fc04fb0344034403430342,0x507050705060505035903580357035603550504050305020501050004ff034e,0x50d050c050c050b050a05090508050804650464035d035d0505050605070507,0x519051905180517051605150515051405130512051105110510050f0367050e,0x5260525052405230522052105200520051f051f051e051d051d051c051b051a,0x52e052e052e052e052d052d052d052c052b052a052a05290529052805270527,0x5350535053505340533053205320532053105310531053105300530052f052f,0x5410540053f053e053d053c053b053b053a053a053905390538053705370536,0x54e054e054d054c054b054a0549054805470546054605450544054305420542,0x55d055c055b055a05590558055705560555055505540553055205510550054f,0x56905680568056705660565040c0564040b0563056205610560055f055e055d,0x57405740573057305720571057105700570056f056e056d056c056b056a056a,0x57f057e057d057d057c057b057a057a05790579057805770577057605760575,0x58905880588058705860586058505850584058305830582058105800580057f,0x3ea03ea03ea03e903e903e803e803e7058d058c058c058b058b058a058a0589,0x20b020a020a0209020902080208020703f003f003ef03ee03ed03ed03ec03eb,0x59a0599059805970596059505940593059305920592059105900590058f058e,0x40405a805a705a605a505a405a305a205a105a0059f059e059d059c059c059b]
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

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨224,32,60,12⟩
def refs3 : Array ℕ := #[0x5b605b505b405b305b205b103be03be05b005af05ae05ad05ac05ab05aa05a9,0x5c605c505c405c305c205c105c005bf05be05bd05bc05bb05ba05b905b805b7,0x5d005cf05ce05ce05cd05cc05cb05cb05ca05ca05ca05c905c905c805c805c7,0x5d505d505d505d405d405d405d405d405d205d205d305d205d105d005d005d0,0x5de05dd05dd05dc05dc05db05db05da05d905d805d705d705d605d605d605d6,0x5ed05ec05eb05ea05e905e805e705e605e505e405e305e205e105e005e005df,0x5fa05fa05f905f805f705f605f505f405f405f305f305f205f105f005ef05ee,0x60706060605060406030603060206010467060005ff05fe05fd05fc05fc05fb,0x60f060e060d060c060b060a06090608035f035e035d035d0505050606070607,0x61b061b061a061a061906180617061606160615061406130612061106100610,0x6270626062506250624062406230622062106200620061f047e061e061d061c,0x48f048f048f062d062d062c062c062c062b062b062a062a0629062804870487,0x4930493049306300630063006300630062f062f062f062f062e062e062e048f,0x49d049c049c0638063806370636063606350634063306330632063106310493,0x642064206410640063f063e063d063c063b063a063904a204a104a0049f049e,0x1110110010f04b904b804b704b604b504b404b304b204b104b004af04ae0643,0x4c104c004c004bf04be04bd0119011906440117011601150114011301120111,0x4cc04cc04cb04cb04ca04c904c904c804c804c704c604c604c504c404c304c2,0x6480647064704d304d2064604d104d1064504d004d004cf04cf04ce04ce04cd,0x4e004df04df04de04de04dd04dd064b064a04da04da04d704d7064906490649,0x30a04e804e804e704e704e604e604e504e404e304e304e204e204e104e104e0,0xf900f800f800f700f700f600f500f500f400f300f204eb00f100f104ea030a,0x1040104010301020101010000ff00fe00fe00fd00fd00fc00fb00fb00fa00fa,0x30b0110010f010e010d010d010c010b010a010a010901080107010601060105,0x31a0319031803170316031503140313031203110310030f030e030d030c030b,0x652065206510650064f064e064e064d064c0320031f031e031d031c031b031b,0x659065806580657065603260325032503240324032303220321065506540653,0x65c065c065c065c065c032d032d032d04f204f204f204f2065b065a065a065a,0x66106610660065f065e065e04f404f404f304f304f304f3065d065d065d065d,0x66d066c066b066a066906680668066704f704f7066606650664066306630662,0x677067706760675067406740673067206720671067104fb06700670066f066e,0x607060704610462046306810680067f0360067e067d067c067b067a06790678,0x689068806880687068606850684068406830682046304630462046106070607,0x69706970696069506940693069206910690068f068e068e068d068c068b068a,0x6a506a406a306a206a106a0069f069f069e069e069d069c069b069a06990698,0x6af06ae06ae06ae06ad06ad06ad06ac06ab06aa06a906a806a806a706a606a6,0x6b406b406b406b206b306b206b206b206b106b106b106b106b006b006b006b0,0x6c106c006bf06be06bd06bc06bb06ba06b906b906b806b806b706b606b606b5,0x6ce06ce06cd06cc06cb06ca06c906c806c706c606c606c506c406c306c206c2,0x5a906dc06db06da06d906d806d706d606d506d506d406d306d206d106d006cf,0x6e406e306e306e206e106e006df06de06dd040a0409040804070406040505a9,0x6ef06ee06ed06ed06ec06eb06eb06ea06ea06e906e806e806e706e606e506e5,0x6fa06f906f806f806f706f606f506f506f406f406f306f206f206f106f106f0,0x589058805880587070107010700070006ff06fe06fe06fd06fd06fc06fc06fb,0x70307030703070203e903e803e803e7058d058c058c058b058b058a058a0589,0x70b070a070a0709070907080708070702060206020502040706070607050704,0x71807180717071607150714071307120712071107110710070f070e070d070c,0x5a906dc06db072306d9072207210720071f071e071d071c071b071a071a0719]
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

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨224,32,72,12⟩
def refs4 : Array ℕ := #[0x72c072b072a07290728072707260726072503bb03ba03b903b803b703b60724,0x73c073b073a0739073807370736073507340733073207310730072f072e072d,0x7450744074307430742074207410741074007400740073f073f073e073e073d,0x7490749074907490749074905d505d507480748074707480747074607460745,0x7520752075207510750074f074f074e074d074c074c074c074b074a074a074a,0x7610760075f075e075d075c075b075a07590758075707560755075407540753,0x76e076e076d076c076b076a0769076807680767076707660765076407630762,0x507077a0779077807770777077607750609077407730772077107700770076f,0x7840783078207810780077f077e077d077c077b03590359035a035b035c035c,0x7900790078f078f078e078d078c078b0616078a078907880787078607850785,0x79b079a079907990798079807970796079507940620061f061f079307920791,0x7a107a107a107a007a0079f079f079f079e079e079d062a06290628079c079c,0x7a407a407a407a307a307a307a307a307a207a207a2062f062e062e062e07a1,0x7a907a807a807a707a707a607a50636063506340633063306320631063107a4,0x642064206410640063f063e063d063c063b063a063907ae07ad07ac07ab07aa,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0643,0x4c104c004c004bf04be04bd0119011906440117011601150114011301120111,0x4cc07ba04cb04cb07b904c904c904c804c804c704c604c604c504c404c304c2,0x6480647064707be0646064607bd07bd06450645064507bc07bc07bb07bb04cd,0x4e004df04df04de04de04dd04dd064b064a04da04da04d704d7064906490649,0x30a03090309030803080307030704e50305030404e30303030304e104e104e0,0xf900f800f800f700f700f600f500f500f400f300f200f200f100f100f1030a,0x1040104010301020101010000ff00fe00fe00fd00fd00fc00fb00fb00fa00fa,0x30b04bb04ba04b904b804b807c407c307c207c207c107c007bf010601060105,0x7c907c807c707c607c5031503140313031203110310030f030e030d030c030b,0x7d0065206510650064f064e064e064d064c07cf07ce07cd07cc07cb07ca07ca,0x7d90658065806570656065607d807d807d707d707d607d507d407d307d207d1,0x7dd07dd065c065c065c065c065c065c07dc07dc07dc07dc07db07da07da07da,0x7e307e307e207e1065e065e07e007e007df07df07df07df07de07de07de07de,0x7ef07ee07ed07ec07eb07ea07ea066707e907e907e807e707e607e507e507e4,0x7fa07fa07f907f807f707f707f607f507f507f407f407f307f207f207f107f0,0x460046008070806080508040803080205080801080007ff07fe07fd07fc07fb,0x81208110810080f080e080d080c080c080b080a080908090808080704600460,0x81f081f081e081d081c081b081b081a08190818081708170816081508140813,0x82c082b082a0829082808270826082608250825082408230823082208210820,0x8340834083408340833083308330832083108300830082f082f082e082d082d,0x83a083a083a0838083908380838083808370837083708360835083508350835,0x8460845084408430842084108400840083f083f083e083e083d083c083c083b,0x8530853085208510850084f084e084d084c084b084b084a0849084808470847,0x85f05a805a7085e085d0722085c085b085a085a085908580857085608550854,0x86b086a086a086908680867022e0866022d086508640863086208610860085f,0x875087508740874087308720872087108710870086f086f086e086d086c086c,0x6fb0880087f087f087e087d087c087c087b087b087a08790878087708770876,0x589058805880587070107010700070006ff06fe06fe06fd06fd06fc06fc06fb,0x200020002000883088308820882088103e603e503e503e403e403e303e303e2,0x88e088d088d088c088c088b088b088a08890888088708860885088508840201,0x89b089a0899089808970896089508940894089308930892089108910890088f,0x724055c055b08a708a608a508a408a308a208a108a0089f089e089d089d089c]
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

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨224,32,84,12⟩
def refs5 : Array ℕ := #[0x8b308b208b108b008af08ae01d201d201d008ad08ac08ab08aa08a908a803b5,0x8c308c208c108c008bf08be08bd08bc08bb08ba08b908b808b708b608b508b4,0x8cc08cb08ca08ca08c908c908c808c808c708c708c708c608c608c508c508c4,0x8d008d008d008d008d008d008d008d008cf08ce08cd08ce08cd08cc08cc08cc,0x8d808d808d808d708d708d608d508d408d308d208d208d208d108d108d108d1,0x8e708e608e508e408e308e208e108e008df08de08dd08dc08db08da08da08d9,0x8f408f408f308f208f108f008ef08ee08ee08ed08ed08ec08eb08ea08e908e8,0x901090008ff08fe08fd08fd08fc08fb077e08fa08f908f808f708f608f608f5,0x90909080907090607800905090409030170016f016e016e016d090209010901,0x91309130912091209110910078c078b078b090f090e090d090c090b090a090a,0x91c091b091a091a091909190918079607950794079409170917091609150914,0x922092209220921092109200920079f079e079e079d079d091f091e091d091d,0x9240924092407a307a307a307a307a307a207a207a207a20923092309230922,0x7a907a807a807a707a707a607a507a509290928092709270926092509250924,0x9330933093209310930092f092e092d092c092b092a07ae07ad07ac07ab07aa,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0934,0x93504c004c004bf04be04bd0119011906440117011601150114011301120111,0x7ba07ba093b093b07b9093a093a093909390938093704c604c5093604c304c2,0x6480647064707be0646064607bd07bd06450645064507bc07bc07bb07bb093c,0x3010300030004de02ff02fe04dd04dc04db04da04da04d704d7064906490649,0x30a030903090308030803070307030603050304030403030303030203020301,0xf900f800f800f700f700f600f500f500f400f300f200f200f100f100f1030a,0x9430943094209410940093f093e093d093d00fd00fd00fc00fb00fb00fa00fa,0x2de04bb04ba04b904b804b807c407c307c207c207c107c007bf094509450944,0x7c907c807c707c607c50948094702e6094602e402e302e202e102e002df02de,0x7d007d0095209510950094f094f094e094d094c094b094a094907cb07ca07ca,0x7d9095a095a095909580958095709570956095609550954095307d307d207d1,0x7dd07dd07dd07dd07dd07dd07dd07dd095d095d095d095d095c095b07da07da,0x9630963096207e10961096109600960095f095f095f095f095e095e095e095e,0x970096f096e096d096c096b096b096a09690969096809670966096509650964,0x97b097b097a0979097809780977097609760975097509740973097309720971,0x9870987098608080809098509840983080c098209810980097f097e097d097c,0x98d098c098c098b098a09890988098802870286028502850284028309870987,0x99b099b099a09990998099709970996099509940993099209910990098f098e,0x9a909a809a709a609a509a409a309a309a209a109a0099f099f099e099d099c,0x9b109b109b109b109b009b009b009af09ae09ad09ad09ac09ac09ab09aa09aa,0x9b709b709b709b509b609b509b509b509b409b409b409b409b309b309b309b2,0x9c409c309c209c109c009bf09be09bd09bc09bc09bb09bb09ba09b909b909b8,0x9d109d109d009cf09ce09cd09cc09cb09ca09c909c909c809c709c609c509c5,0x9e009df09de09dd09dc09db09da09d909d809d809d709d609d509d409d309d2,0x9e809e709e709e609e509e409e309e209e1022c022b022a02290228022709e0,0x9f309f309f209f209f109f009f009ef09ee09ed09ec09ec09eb09ea09e909e9,0x6fb0880087f087f087e087d087c087c087b087b087a0879087909f509f509f4,0x3e103e003e003df0586058605850585058405830583058206fd06fc06fc06fb,0x9fc09fc09fc09fb09fb01fd01fd09fa09f909f809f809f709f709f609f603e1,0xa070a060a060a050a050a040a040a030a020a020a010a0009ff09ff09fe09fd,0xa140a140a130a120a110a100a0f0a0e0a0e0a0d0a0d0a0c0a0b0a0a0a090a08,0x3b503b403b30a1e03b105580a1d0a1c0a1b0a1a0a190a180a170a160a160a15]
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

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨224,32,96,24⟩
def refs6 : Array ℕ := #[0xa270a260a250a240a230a220a210a210a2001cf01ce01cd01cc01cb01ca0a1f,0xa370a360a350a340a330a320a310a300a2f0a2e0a2d0a2c0a2b0a2a0a290a28,0xa400a3f0a3e0a3e0a3d0a3d0a3c0a3c0a3b0a3b0a3b0a3a0a3a0a390a390a38,0xa430a430a430a430a430a430a430a430a4208cf0a4108cf0a410a400a400a40,0xa4a0a4a0a4a0a490a490a4808d60a470a460a450a450a450a440a440a440a44,0xa5808e60a570a560a550a540a530a520a510a500a4f0a4e0a4d0a4c0a4c0a4b,0xa640a640a630a620a6108f00a600a5f0a5f0a5e0a5e0a5d0a5c0a5b0a5a0a59,0x9010a6c0a6b0a6a0a690a690a6808fb077e08fa08f908f80a670a660a660a65,0x9090908090709060a720a710a700a6f0a6e0a6d0169016e016d090209010901,0x913091309120912091109100a770a760a760a750a740a73090c090b090a090a,0x91c091b091a091a0919091909180a7b0a7a0a790a790a780a78091609150914,0x92209220922092109210920092009200a7d0a7d0a7c079d091f091e091d091d,0x9240924092407a307a307a307a307a307a207a207a207a20923092309230922,0x7a907a807a807a707a707a607a507a509290928092709270926092509250924,0x642064206410640063f063e063d063c063b063a063907ae07ad07ac07ab07aa,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0643,0x4c104c004c004bf04be04bd0119011906440117011601150114011301120111,0x4cc04cc04cb04cb04ca04c904c904c804c804c704c604c604c504c404c304c2,0x4d504d404d404d304d204d204d104d104d004d004d004cf04cf04ce04ce04cd,0xe700e600e600e500e500e400e400e300e204d904d904d804d804d604d604d6,0xf000ef00ef00ee00ee00ed00ed00ec00eb00ea00ea00e900e900e800e800e7,0xa860a850a850a840a840a830a820a820a810a800a7f0a7f0a7e0a7e0a7e00f0,0xa910a910a900a8f0a8e0a8d0a8c0a8b0a8b0a8a0a8a0a890a880a880a870a87,0xa9c0a9b0a9a02db02da02da0a990a980a970a970a960a950a940a930a930a92,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10aa00a9f00c000bf0a9e0a9d0a9c,0xab60ab60ab50ab40ab30ab20ab20ab10ab00aaf0aae0aad0aac0aab0aaa0aaa,0xac20ac10ac10ac00abf0abf0abe0abe0abd0abd0abc0abb0aba0ab90ab80ab7,0xac70ac70ac70ac60ac60ac60ac60ac60ac50ac50ac50ac50ac40ac30ac30ac3,0xacf0acf0ace0acd0acc0acc0acb0aca0ac90ac90ac90ac90ac80ac80ac80ac8,0xadc0adb0ada0ad90ad80ad70ad70ad60ad50ad50ad40ad30ad20ad10ad10ad0,0xae80ae80ae70ae60ae50ae50ae40ae30ae20ae10ae10ae00adf0adf0ade0add,0xaf60af60af500600af40af30af20af10af00aef0aee0aed0aec0aeb0aea0ae9,0xb000aff0afe0afd0afc0afb0afa0afa0af90af80af7006100600af50af60af6,0xb0d0b0d0b0c0b0b0b0a0b090b090b080b070b060b050b050b040b030b020b01,0xb1b0b1a0b190b180b170b160b150b150b140b130b120b110b110b100b0f0b0e,0xb230b230b230b230b220b220b220b210b200b1f0b1f0b1e0b1e0b1d0b1c0b1c,0xb290b290b290b270b280b270b270b270b260b260b260b260b250b250b250b24,0xb360b350b340b330b320b310b300b2f0b2e0b2e0b2d0b2d0b2c0b2b0b2b0b2a,0xb440b430b420b410b400b3f0b3e0b3d0b3c0b3b0b3b0b3a0b390b380b370b37,0xb530b520b510b500b4f0b4e0b4d0b4c0b4b0b4b0b4a0b490b480b470b460b45,0xb5a0b590b590b580b570b560b550b5400070006000500040003000200010000,0x9f309f309f209f209f109f009f009ef09ef0b5f0b5e0b5e0b5d0b5c0b5b0b5b,0x6fa06f906f806f806f706f606f506f5087b087b087a0879087909f509f509f4,0x1f70b640b640b630b620b620b6103dd03dc0b600b600581058105800580057f,0xb690b680b680b670b670b660b660b6501fb01fa01fa01f901f901f801f801f7,0xb750b740b740b730b730b720b720b710b700b6f0b6e0b6d0b6c0b6c0b6b0b6a,0xb820b810b800b7f0b7e0b7d0b7c0b7b0b7b0b7a0b7a0b790b780b780b770b76,0xa1f0b900b8f0b8e0b8d0b8c0b8b0b8a0b890b880b870b860b850b840b840b83]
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

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨224,32,120,24⟩
def refs7 : Array ℕ := #[0xb9f0b9e0b9d0b9c0b9b0b9a0b990b990b980b970b960b950b940b930b920b91,0xbaf0bae0bad0bac0bab0baa0ba90ba80ba70ba60ba50ba40ba30ba20ba10ba0,0xbb80bb70bb60bb60bb50bb50bb40bb40bb30bb30bb30bb20bb20bb10bb10bb0,0xbbd0bbd0bbd0bbc0bbc0bbc0bbc0bbc0bbb0bbb0bba0bbb0bba0bb90bb80bb8,0xbc30bc30bc30bc20bc20bc10bc10bc0008d0bbf0bbf0bbf0bbe0bbe0bbe0bbe,0xbd20bd10bd00bcf0bce0bcd0bcc0bcb0bca0bc90bc80bc70bc60bc50bc50bc4,0xbdf0bdf0bde0bdd0bdc0bdb0bda0bd90bd90bd80bd80bd70bd60bd50bd40bd3,0xbc00bb0bea0be90be80be80be70be60a700be50be40be30be20be10be10be0,0xbf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed0bed0bec0beb00bc00bc,0xc040c040c030c020c010c000bff0bfe0bfe0bfd0bfc0bfb0bfa0bf90bf80bf8,0xc0f0c0e0c0d0c0d0c0c0c0c0c0b0c0a0c090c080c080c070c070c060c050a86,0xc170c170c170c160c160c150c150c150c140c140c130a7c0c120c110c100c10,0x924092409240c1a0c1a0c1a0c1a0c1a0c190c190c190c190c180c180c180c17,0xc1f0c1e0c1e0c1d0c1d0c1c0c1b07a509290928092709270926092509250924,0x9330933093209310930092f092e092d092c092b092a0c240c230c220c210c20,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0934,0x4c104c004c004bf04be04bd0119011906440117011601150114011301120111,0x2f604cc04cb04cb04ca04c904c904c804c804c704c604c604c504c404c304c2,0xde00dd00dd02fd02fc02fc02fb02fb02fa02fa02fa02f902f902f802f802f7,0xe700e600e600e500e500e400e400e300e200e100e100e000e000df00df00df,0xc2c0c2b0c2b0c2a0c2a0c290c290c280c270c260c260c250c2500e800e800e7,0xc350c340c340c330c330c320c310c310c300c2f0c2e0c2e0c2d0c2d0c2d0c2c,0xc400c400c3f0c3e0c3d0c3c0c3b0c3a0c3a0c390c390c380c370c370c360c36,0x16c0c4b0c4a0c4900b800b80c480c470c460c460c450c440c430c420c420c41,0xc5a0c590c580c570c560c550c540c530c520c510c500c4f0c4e0c4d0c4c016c,0xc670c670c660c650c640c630c630c620c610c600c5f0c5e0c5d0c5c0c5b0c5b,0xc730c720c720c710c700c700c6f0c6f0c6e0c6e0c6d0c6c0c6b0c6a0c690c68,0xc790c790c790c790c790c780c780c780c770c770c770c770c760c750c750c74,0xc800c800c7f0c7e0c7d0c7d0c7c0c7c019b019b0c7b0c7b0c7a0c7a0c7a0c7a,0xc8d0c8c0c8b0c8a0c890c880c880c870c860c860c850c840c830c820c820c81,0xc980c980c970c960c950c950c940c930c930c920c920c910c900c900c8f0c8e,0x1c80b910ca60ca50ca40ca30ca20ca10ca00c9f0c9e0c9d0c9c0c9b0c9a0c99,0xcb10cb00cb00caf0cae0cad0cac0cac0cab0caa0ca90ca90ca80ca701c801c8,0xcbe0cbe0cbd0cbc0cbb0cba0cba0cb90cb80cb70cb60cb60cb50cb40cb30cb2,0xccc0ccb0cca0cc90cc80cc70cc60cc50cc40cc40cc30cc20cc20cc10cc00cbf,0xcd40cd40cd40cd40cd30cd30cd30cd20cd10cd00cd00ccf0ccf0cce0ccd0ccd,0xcda0cda0cda0cd80cd90cd80cd80cd80cd70cd70cd70cd70cd60cd60cd60cd5,0xce70ce60ce50ce40ce30ce20ce10ce10ce00cdf0cde0cde0cdd0cdc0cdc0cdb,0xcf40cf40cf30cf20cf10cf00cef0cee0ced0cec0cec0ceb0cea0ce90ce80ce8,0x22502240cfe022202210cfd0cfc0cfb0cfb0cfa0cf90cf80cf70cf60cf5,0xb5a0b590b590b580b570b560b550b5400070006000500040003000200010000,0x6ef06ef0cff0cff087308720872087109ee09ed09ec09ec09eb09ea09e909e9,0x3d803d703d603d603d503d403d303d30d02057905780d010d010d000d0006f0,0xd0a0d090d090d080d070d0701f101f101f00d060d060d050d050d040d040d03,0xd130d120d120d110d110d100d100d0f0d0e0d0d0d0d0d0c0d0c0d0b0d0b0d0a,0xd1f0d1e0d1e0d1d0d1d0d1c0d1c0d1b0d1a0d190d180d170d160d160d150d14,0xd2b0d2b0d2a0d290d280d270d260d250d250d240d240d230d220d220d210d20,0xb910d390d380d370d360d350d340d330d320d310d300d2f0d2e0d2d0d2d0d2c]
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

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨224,32,144,24⟩
def refs8 : Array ℕ := #[0xd470d460d450d440d430d420d410d410d400d3f0d3e0d3d0d3c0d3b02810d3a,0xd570d560d550d540d530d520d510d500d4f0d4e0d4d0d4c0d4b0d4a0d490d48,0xd600d5f0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b0d5b0d5a0d5a0d590d590d58,0xd640d640d640d640d640d630d630d630d620d620d610d620d610d600d600d60,0xd6a0d6a0d6a0d690d690d680d680d6702b00d660d660d660d650d650d650d65,0xd790d780d770d760d750d740d730d720d710d700d6f0d6e0d6d0d6c0d6c0d6b,0xd860d860d850d840d830d820d810d800d800d7f0d7f0d7e0d7d0d7c0d7b0d7a,0xa9c0a9b0d920d910d900d900d8f0d8e0d8d0d8c0d8b0d8a0d890d880d880d87,0xda00d9f0d9e0d9d0d9c0d9b0d9a0d990d980d970d960d950d940d930a9c0a9c,0xdac0dac0dab0c030daa0da90da80da70da70da60da50da40da30da20da10da1,0xdb80db70db60db60db50db50db40db30db20db10db10db00db00daf0dae0dad,0xc170c170c170c160c160c150c150c150c140c140c130c130dbb0dba0db90db9,0xdbf0dbf0dbf0dbe0dbe0dbe0dbe0dbe0dbd0dbd0dbd0dbd0dbc0dbc0dbc0c17,0xc1f0c1e0c1e0c1d0c1d0c1c0c1b0c1b0dc40dc30dc20dc20dc10dc00dc00dbf,0x9330933093209310930092f092e092d092c092b092a0c240c230c220c210c20,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0934,0xdc90dc80dc80dc70dc60dc50313031304bc0117011601150114011301120111,0x2f602f602f502f502f402f302f302f202f202f102f002f00dcd0dcc0dcb0dca,0xdcf0dce0dce00dc00db02fc02fb02fb02fa02fa02fa02f902f902f802f802f7,0xdd80dd70dd70dd60dd60dd50dd50dd40dd30dd20dd20dd10dd10dd00dd00dd0,0xde10de00de00ddf0ddf0dde0dde0ddd0ddc0ddb0ddb0dda0dda0dd90dd90dd8,0x9140dea0dea0de90de90de80de70de70de60de50de40de30de20de20de20de1,0xdf50df50df40df30df20df10df00def0def0dee0dee0ded0dec0dec0deb0deb,0x35c0a6c0e000dff0dfe0dfe0dfd0dfc0dfb0dfb0dfa0df90df80df70df70df6,0xe0f0e0e0e0d0e0c0e0b0e0a0e090e080e070e060e050e040e030e020e01035c,0xe1c0e1c0e1b0e1a0e190e180e180e170e160e150e140e130e120e110e100e10,0xe290e280e270e260e250e250e240e240e230e230e220e210e200e1f0e1e0e1d,0xe2d0e2d0e2d0e2d0e2d0e2d0e2d0e2d0e2c0e2c0e2c0e2c0e2b0e2a0e2a0e2a,0xe340e340e330e320e310e310e300e3003880388038803880e2f0e2f0e2f0e2e,0xe410e400e3f0e3e0e3d0e3c0e3c0e3b0e3a0e3a0e390e380e370e360e360e35,0xe4c0e4c0e4b0e4a0e490e490e480e470e470e460e460e450e440e440e430e42,0xa1f0a1f0e5a0e590e580e570e560e550e540e530e520e510e500e4f0e4e0e4d,0xe660e650e650e640e630e620e610e600e5f0e5e0e5d0e5d0e5c0e5b03b503b5,0xe730e730e720e710e700e6f0e6f0e6e0e6d0e6c0e6b0e6b0e6a0e690e680e67,0xe810e800e7f0e7e0e7d0e7c0e7b0e7a0e790e790e780e770e770e760e750e74,0xe8a0e890e890e890e880e880e880e870e860e850e850e840e840e830e820e82,0xe8f0e8f0e8f0e8d0e8e0e8d0e8d0e8d0e8c0e8c0e8c0e8c0e8b0e8b0e8b0e8b,0xe9b0e9a0e990e980e970e960e950e950e940e940e930e930e920e910e910e90,0xcf40cf40cf30cf20cf10cf00cef0cee0ea10ea00ea00e9f0e9e0e9d0e9c0e9c,0xb530b520b510b500b4f0b4e0b4d0b4c0cfb0cfb0cfa0cf90cf80cf70cf60cf5,0xeac086a086a0eab0eaa0ea90ea809e209e10ea70ea60ea50ea40ea30ea20226,0x3cd0eae0ead0ead057205710571057006ea06e906e806e806e706e606e506e5,0x1ec01eb01ea01ea01e901e801e701e70eb30eb20eb10eb00eb00eaf0eaf03ce,0xebd0ebc0ebc0ebb0eba0eba0eb90eb90eb80eb70eb70eb60eb60eb50eb50eb4,0xec50ec50ec50ec40ec40ec30ec30ec20ec10ec00ec00ebf0ebf0ebe0ebe0ebd,0xed00ecf0ecf0ece0ece0ecd0ecd0ecc0ecb0ecb0eca0ec90ec80ec80ec70ec6,0xeda0eda0ed90ed80ed70ed60ed50ed40ed40ed30ed30e450ed20ed20ed10b0d,0xd3a0ee80ee70ee60ee50ee40ee30ee20ee10ee00edf0ede0edd0edc0edc0edb]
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

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨224,32,168,12⟩
def refs9 : Array ℕ := #[0xef50ef40ef30ef20ef10ef00eef0eef0eee0eed0eec0eeb0eea0ee9045f0987,0xf050f040f030f020f010f000eff0efe0efd0efc0efb0efa0ef90ef80ef70ef6,0xf0d0f0c0f0b0f0b0f0a0f09009600960098009800980f080f080f070f070f06,0xf100f100f100f100f100f100f100f100f0f0f0f0f0e0f0f0f0e0f0d0f0d0f0d,0xf160f160f160f150f150f140f140f13048f04900f120f120f110f110f110f11,0xf250f240f230f220f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f180f180f17,0xf300f300f2f0f2e0f2d0f2c0f2b0f2a0f2a0f290f290c380c370f280f270f26,0x30b04bb0f3b0f3a0f390f390f380f370d9a0f360f350f340f330f320f320f31,0xf480f470f460f450f440f430f420f410f400f3f0f3e0f3e0f3d0f3c030b030b,0xf550f550f540f540f530f520f510f500f500f4f0f4e0f4d0f4c0f4b0f4a0f49,0xf600f5f0f5e0f5e0f5d0f5d0f5c0f5b0f5a0f590f590f580f580f570f5600f9,0xf690f6a0f690f680f670f660f660f660f650f650f640f640f630f620f610f61,0xf6e0f6e0f6e0f6d0f6d0f6d0f6d0f6d0f6c0f6c0f6c0f6c0f6b0f6b0f6b0f69,0xf780f770f770f760f760f750f740f740f730f720f710f710f700f6f0f6f0f6e,0x9330933093209310930092f092e0f7d092c092b0f7c0c240c230f7b0f7a0f79,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0934,0x4c104c004c004bf04be04bd0119011906440117011601150114011301120111,0x2f602f602f502f502f402f302f302f202f202f102f002f00dcd04c404c304c2,0xdcf0dce0dce00dc00db02fc02fb02fb02fa02fa02fa02f902f902f802f802f7,0xf7e0dd70dd70dd60dd60dd50dd50dd40dd30dd20dd20dd10dd10dd00dd00dd0,0xf800de00de00ddf0ddf0dde0dde0ddd0ddc0ddb0ddb0dda0dda0f7f0f7f0f7e,0x7910f820dea0de90de90de80de70de70de60de50de40de40f810f810f810f80,0xf860f860f850f840df20df10df00def0def0dee0dee0ded0d7d0d7d0f830f83,0x35c09000f8c0f8b0f8a0f8a0f890dfc0dfb0dfb0dfa0df90df80f880f880f87,0xf970f960e0d0f950f940f930f920f910f900f8f0f8e0f8d0e030e020e01035c,0xfa40fa40fa30fa20fa10fa00e180f9f0f9e0f9d0f9c0f9b0f9a0f990f980f98,0x1a00faf0e280fae0fad0fad0fac0fac0fab0fab0faa0fa90fa80fa70fa60fa5,0xfb00fb00fb00fb00fb00fb00fb00fb0019e019e019e019e019d019f019f019f,0xfb40fb40fb306ab0fb20fb20fb10fb1052f052f052f052f0389038903890e2f,0xfc10fc00fbf0fbe0fbd0fbc0fbc0fbb0fba0fba0fb90fb80fb70fb60fb60fb5,0xfcc0fcc0fcb0fca0fc90fc90fc80fc70fc70fc60fc60fc50fc40fc40fc30fc2,0x72407240fd70e5c0e5d0fd60fd50fd40e600fd30fd20fd10fd00fcf0fce0fcd,0xfe20fe10fe10fe00fdf0fde0fdd0fdd0fdc0fdb0fda0fd90fd80fd707240724,0x88f088f0fef0fee0fed0fec0fec0feb0fea0fe90fe80fe70fe60fe50fe40fe3,0xffd0ffc0ffb0ffa0ff90ff80ff70ff70ff60ff60ff50ff40ff30ff20ff10ff0,0x10051005100510051004100410041003100210011001100010000fff0ffe0ffe,0x100a100a100a1008100910081008100810071007100710071006100610061006,0xe9b0e9a0e990e980e970e960e950e950e940e940e930e930e920e910e910e90,0xb440b441010100f100e100d100c100b0ced0cec0cec0ceb0cea0ce90ce80ce8,0x9e009df09de09dd09dc09db09da09d910171016101510141013101210110b45,0x101f05680568101e101d101c101b06de06dd101a10191018086208610860085f,0x1e1102410231023102210211021102003c903c803c703c703c603c503c403c4,0x102f102e102d102d102c102b102a102a102910281027102610261025102501e2,0x1039103810381037103610361035103510341033103310321032103110311030,0x10411041104110401040103f103f103e103d103c103c103b103b103a103a1039,0x104d104c104c104b104b104a1049104810471047104610451044104410431042,0x105a105a105910581057105610551054105410531053105210511050104f104e,0x987106810671066106510641063106210611060105f105e105d105c105c105b]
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

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨224,32,180,12⟩
def refs10 : Array ℕ := #[0x107510741073107210711070106f106f106e106d106c106b106a106906060607,0x9e10841083108210811080107f107e107d107c107b107a1079107810771076,0x1087108602b502b50f0a0f0a10851085009900990099009b009b009c009c009d,0x108a108a108a108a108a108a0f100f1010891089108810891088108710871087,0x108d108d108d108c108c108b108b0f13048f0490049004900491049104910491,0x10981097109610951094109310920f1e0f1d0f1c0f1b10911090108f108f108e,0x109d109d109c0f2e0f2d0f2c0f2b0f2a0f2a0f290f290a890a88109b109a1099,0x30b04bb0f3b0f3a0f390f390f3810a40f4210a310a210a110a0109f109f109e,0x10af10ae10ad10ac10ab10aa10a910a810a710a610a50f3e0f3d0f3c030b030b,0xf550f550f540f540f530f520f510f500f500f4f0f4e0f4d0f4c0f4b0f4a0f4a,0x10b00f5f0f5e0f5e0f5d0f5d0f5c0f5b0f5a0f590f590f580f580f570f5600f9,0xf6a0f6a0f6a0f670f6710b410b410b410b310b310b20f640f6310b10f610f61,0xf6e0f6e0f6e0f6d0f6d0f6d0f6d0f6d0f6c0f6c0f6c0f6c0f6b0f6b0f6b0f6a,0xc1f0c1e0c1e0f760c1d0c1c0f740c1b0dc40f720f710f710f700f6f0f6f0f6e,0x9330933093209310930092f092e092d092c092b092a0c240c230c220c210c20,0x1110110010f010e010d07b807b707b607b507b407b307b207b107b007af0934,0xdc90dc80dc80dc70dc60dc50313031304bc0117011601150114011301120111,0xd502f602f502f502f402f302f302f202f202f102f002f00dcd0dcc0dcb0dca,0xdcf0dce0dce00dc00db00db00da00da00d900d900d900d800d800d700d700d6,0xf7e10bb10bb10ba10ba10b910b910b810b710b610b610b510b50dd00dd00dd0,0xf8010c210c210c110c110c010c010bf10be10bd10bd10bc10bc0f7f0f7f0f7e,0x7910f820f8210c910c910c810c710c710c610c510c410c410c310c30f810f80,0x10d110d110d00f8410cf10ce10cd10cc10cc10cb10cb0bd70bd60bd610ca10ca,0x507077a10dc10db10da10da10d910d810d710d710d610d510d410d310d310d2,0x10eb10ea10e910e810e710e610e510e410e310e210e110e010df10de10dd0507,0x10f810f810f710f610f510f410f410f310f210f110f010ef10ee10ed10ec10ec,0x110201a101a101a2110111011100110010ff10ff10fe10fd10fc10fb10fa10f9,0x11071107110611061106110611061106038b038b038b11051104110311031103,0x110b110b110a0831110911091108110806b00530053005300531053105310531,0x11181117111611151114111311131112111111111110110f110e110d110d110c,0x112311231122112111201120111f111e111d111c111c0d23111b111b111a1119,0x55d055d112f112e0fda112d112c112b0e61112a112911281127112611251124,0x113b113a113a1139113811371136113511341133113211321131113005a905a9,0x114811481147114611451144114411431142114111401140113f113e113d113c,0x11561155115411531152115111501150114f114e114d114c114c114b114a1149,0x115e115e115e115e115d115d115d115c115b115a115a11591159115811571157,0x100a100a100a100810091008100810081007100710071007115f115f115f115f,0xce70ce60ce50ce4116411631162116211611161116011600e920e910e910e90,0x116f116f116e116d116c0b3f0b3e116b116a1169116911681167116611651165,0x40411771176085e085d05a41175117409d809d809d709d61173117211711170,0x3c303c203c203c105660565040c0564040b05630562056105ac040604050404,0x11801180117f117f117e01de01de117d117d117c117b117b117a117911781178,0x118c118b118a118a118911881187118711861186118511841183118211821181,0x119511941194119311921192119111911190118f118f118e118e118d118d118c,0x119e119e119d119c119c119b119b119a11991198119811971197119611961195,0x11aa11a911a911a811a811a711a711a611a511a411a311a211a111a111a0119f,0x11b511b511b411b311b211b111b011af11af11ae11ae11ad11ac11ac11ab0697,0x60711c311c211c111c011bf11be11bd11bc11bb11ba11b911b811b711b711b6]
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

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 6 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c3]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((575/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c4]
  have hsmall : ((600/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> linarith only [c2]
  by_cases hcut0 : γ ≤ ((84:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((48:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((24:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((60:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((72:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((144:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((120:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((168:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
          182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((180:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
