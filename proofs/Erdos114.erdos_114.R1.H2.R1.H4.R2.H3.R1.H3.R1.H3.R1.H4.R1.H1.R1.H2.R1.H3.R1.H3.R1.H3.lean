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
  | 0 => #[0x3f1600,0x401600,0x240024411601,0x2b002a411602,0x3c003b421603,0x4b0049431604,0x580055441605,0x5f005b441706,0x640060451706,0x70006a461707,0x76006f461708,0x810078471709,0x8b008148170a,0x95008949170b,0x9f00904a170c,0xa300934b170c,0xa900974b170d,0xb300a04c180e,0xbc00a64d180f,0xc500ac4e1810,0xce00b14f1811,0xd700b6501812,0xda00b8511812,0xe000bb511813,0xe900bf521814,0xeb00c1531814,0xf100c3531815,0xf400c4541815,0xfe00cb551916,0x10400cd551917,0x10600ce561917,0x10d00d0561918,0x10f00d1571918,0x11500d2571919,0x11700d3581919,0x12000d559191a,0x12800d65a191b,0x12f00d75a191c,0x13000d85b191c,0x13200dd5b1a1c,0x13900de5b1a1d,0x13b00de5c1a1d,0x14200de5c1a1e,0x14300df5d1a1e,0x14a00df5d1a1f,0x14d00e55d1b1f,0x14b00e45c1b1f,0x14900e45b1b1f,0x14100e35a1b1e,0x13f00e2591b1e,0x13800e5581c1d,0x13600e5571c1d,0x12d00e2561c1c,0x12c00e1551c1c,0x12500e0551c1b,0x12300df541c1b,0x11c00dd541c1a,0x11a00dc531c1a,0x11100d8521c19,0x10f00d7511c19,0x10800d4511c18,0x10500d3501c18,0xfc00ce4f1c17,0xf300c94e1c16]
  | 1 => #[0xea00c44d1c15,0xeb00c74d1d15,0xe200c14c1d14,0xd800bb4b1d13,0xce00b44a1d12,0xc400ad491d11,0xba00a6481d10,0xb0009e471d0f,0xa60096461d0e,0x9e0090461d0d,0x930087451d0c,0x88007e441d0b,0x800078441d0a,0x7c0073431d0a,0x74006d431d09,0x6c0066431d08,0x5f005a421d07,0x560053421d06,0x50004c411d06,0x470044411d05,0x3e003c411e04,0x350034411e03,0x2a0029401e03,0x1e001e401e02,0x110011401e01,0x401e00,0x3f1e00,0x3f1e01,0x3f1e02,0x1600153f1e03,0x2700253f1e04,0x3400323f1e05,0x40003d3f1e06,0x4b00473f1e07,0x5600503f1e08,0x6000593f1e09,0x6900613f1e0a,0x7300693f1e0b,0x7c00713f1e0c,0x810076401e0c,0x8a007d401e0d,0x920084401e0e,0x9b008a401e0f,0x9e008e411e0f,0xa60094411e10,0xaf009a411e11,0xb2009d421e11,0xba00a2421e12,0xbd00a5431e12,0xc500aa431e13,0xcd00af431e14,0xcf00b2441e14,0xd700b7441e15,0xd900b9451e15,0xe100bd451e16,0xeb00c4461e17,0xf700cc471f18,0xf500ca471e18,0xff00cf481e19,0x10100d2481f19,0x10100d1491e19,0x10b00d64a1e1a,0x10d00d94a1f1a,0x11700de4b1f1b]
  | 2 => #[0x12000e24c1f1c,0x12200e34d1f1c,0x12a00e64d1f1d,0x12c00e74e1f1d,0x12e00e94f1f1d,0x13700ec501f1e,0x13900ed511f1e,0x13b00ee521f1e,0x14300f0521f1f,0x14400f1531f1f,0x14600f2541f1f,0x14800f3551f1f,0x14a00f4561f1f,0x14b00f4571f1f,0x14500f4581f1e,0x14300f0581e1e,0x13e00f2581f1d,0x13c00ee581e1d,0x13500ec581e1c,0x12e00eb581e1b,0x12c00e9571e1b,0x12500e7571e1a,0x11e00e5571e19,0x11c00e4561e19,0x11500e1561e18,0x10c00dd551e17,0x10300d9541e16,0xfc00d6541e15,0xf300d1531e14,0xea00cb521e13,0xe100c5511e12,0xd800bf501e11,0xce00b94f1e10,0xc800b54f1e0f,0xc500b24e1e0f,0xbb00ab4d1e0e,0xb500a64d1e0d,0xab009f4c1e0c,0xa8009c4b1e0c,0x9e00944a1e0b,0x97008e4a1e0a,0x94008b491e0a,0x890082481e09,0x82007c481e08,0x770073471e07,0x6c0068461e06,0x670064451e06,0x60005e451e05,0x540052441e04,0x460045431e03,0x3e003d421d03,0x370036421d02,0x240024411d01,0x401d00,0x3f1d00,0x3e1d00,0x3d1d01,0x3c1d02,0x3c1d03,0x3b1d03,0x3a1d04,0x3a1d05,0x391d06,0x381d06]
  | 3 => #[0x381d07,0x371d08,0x361d09,0x361d0a,0x351d0a,0x341d0b,0x1a0012341d0c,0x331d0c,0x28001e331d0d,0x3d0031331c0e,0x450038321c0f,0x4e003e311c10,0x5d004c311c11,0x560045301c11,0x650051301c12,0x72005c301c13,0x7900612f1c14,0x85006b2f1c15,0x9100742f1c16,0x9c007c2f1c17,0xa700842f1c18,0xa300802e1c18,0xb1008b2f1c19,0xaf00882f1b19,0xb9008f2f1b1a,0xc300952f1b1b,0xcd009b2f1b1c,0xd0009e301b1c,0xda00a4301b1d,0xdd00a6311b1d,0xe600ab311b1e,0xe900ae321b1e,0xea00ac331a1e,0xf300b0331a1f,0xf600b2341a1f,0xf800b5351a1f,0xfb00b7361a1f,0xfe00b9371a1f,0x10100ba381a1f,0x10300bc391a1f,0x10600be3a1a1f,0x10300ba3a191f,0x10600bc3b191f,0xfe00b93b191e,0x10100bb3c191e,0x10300bc3d191e,0xfe00bb3e191d,0x10100bd3f191d,0xfb00bc40191c,0xfe00bd41191c,0xf400b641181b,0xf600b842181b,0xee00b542181a,0xe900b4431819,0xe400b2441818,0xdc00af441817,0xdf00b1451817,0xd700ad451816,0xd000aa451815,0xce00a7451715,0xc700a3451714,0xca00a5461714,0xc300a2461713,0xbc009e461712]
  | 4 => #[0xb5009a461711,0xae0096461710,0xa6009146170f,0x9e008b46160e,0x97008746160d,0x91008246160c,0x8d007e45160c,0x86007945160b,0x7f007445160a,0x74006b441609,0x6c0065441608,0x650060441607,0x5e005a441506,0x580054431506,0x51004e431505,0x430041421504,0x3c003b421503,0x330031411503,0x2b002a411502,0x240024411501,0x401500,0x3f1500,0x3e1500,0x3e1401,0x3d1402,0x3c1403,0x3b1404,0x3a1405,0x391406,0x381407,0x371308,0x361309,0x36130a,0x35130a,0x34130b,0x33130c,0x32130d,0x31130e,0x30130f,0x2f1210,0xa00022e1211,0x2d1211,0x2000102d1212,0x2c1212,0x1c000b2b1213,0x3900212b1214,0x2b00162a1214,0x38001f291215,0x3b0021281116,0x4e002f281117,0x450027271117,0x570034271118,0x4f002e261118,0x5f0039261119,0x570033251119,0x60003824111a,0x5a003224101a,0x62003723101b,0x70004123101c,0x6a003c22101c,0x77004522101d,0x71004021101d,0x6b003a210f1d,0x780042210f1e]
  | 5 => #[0x72003e200f1e,0x7f0045200f1f,0x78003f200e1f,0x700038200d1f,0x76003c210d1f,0x690034210d1e,0x700039220d1e,0x75003d230d1e,0x670033240c1d,0x6d0037250c1d,0x670035260c1c,0x6d0039270c1c,0x610032270c1b,0x60002f280b1b,0x5a002d290b1a,0x54002a2a0b19,0x5c002f2b0b19,0x56002d2c0b18,0x4e00262c0a18,0x4900232d0a17,0x5100292e0a17,0x4400212e0a16,0x3e001e2f0a15,0x480025300a15,0x430023310a14,0x3f0021320a13,0x320018330912,0x2e0017340911,0x2a0015350910,0x27001336090f,0x24001237090e,0x19000b38080d,0x38080c,0x19000b39080c,0x39080b,0x3a080a,0x3b0809,0x3b0708,0x3c0707,0x3c0706,0x3d0706,0x3d0705,0x3d0704,0x3e0703,0x3e0702,0x3f0601,0x3f0600,0x400600,0xc000c400601,0x160014400602,0x1e001b400603,0x1d001a400503,0x25001f400504,0x2c0024400505,0x330028400506,0x3a002b400507,0x3500253f0508,0x3900233f0409,0x4000253f040a,0x4600273f040b,0x4300243e040c,0x4a00253e040d,0x4800233d040e,0x4f00253d040f]
  | 6 => #[0x47001c3d030f,0x45001a3c0310,0x4b001b3c0311,0x4a00193b0312,0x39000e3a0213,0x40000f3a0214,0x37000c390214,0x3e000e390215,0x34000b380215,0x3c000d380216,0x3a000b370217,0x300008360217,0x38000a360218,0x350118,0x350119,0x340119,0x33011a,0x32011a,0x32011b,0x31011b,0x31001c,0x30001c,0x2f001c,0x2f001d,0x2e001d,0x2d001d,0x2c001e,0x2b001e,0x2a001e,0x2a001f,0x29001f,0x28001f,0x27001f,0x26001f,0x25001f,0x24001f,0x24011e,0x24011d,0x24021d,0x24021c,0x24021b,0x25021a,0x250219,0x260319,0x260318,0x270318,0x270317,0x280317,0x280416,0x290415,0x2a0414,0x2b0414,0x2b0413,0x2c0412,0x2d0411,0x2e0511,0x2e0510,0x2f050f,0x30050f,0x30050e,0x31050d,0x32050c,0x32060c,0x33060b]
  | 7 => #[0x34060a,0x35060a,0x350609,0x360608,0x370607,0x380606,0x380706,0x390705,0x3a0704,0x3b0703,0x3c0703,0x3c0702,0x3d0701,0x3e0700,0x3f0700,0x3f0800,0x400800,0x240024410801,0x330033420802,0x380035420803,0x40003e430803,0x4c0048440804,0x51004a440905,0x5c0052450906,0x620058460906,0x660058460907,0x70005f470908,0x74005f470909,0x7d006648090a,0x88006c490a0b,0x8c006c490a0c,0x9000724a0a0c,0x9500724a0a0d,0x9d00784b0a0e,0xa200784b0a0f,0xaa007d4c0a10,0xae007d4c0a11,0xb1007d4c0b11,0xb900824d0b12,0xbe00824d0b13,0xc300824d0b14,0xca00874e0b15,0xcd00874e0c15,0xd200874e0c16,0xd700874e0c17,0xdd00874e0c18,0xe200874e0c19,0xe500874e0d19,0xeb00874e0d1a,0xe900824d0d1a,0xee00824d0d1b,0xf300824d0d1c,0xf100814c0d1c,0xf700814c0d1d,0xfb00894c0e1d,0xf900894b0e1d,0xff00894b0e1e,0xfd00894a0e1e,0xfa0089490e1e,0x1000089490e1f,0x1030090480f1f,0x1010090470f1f,0xfe0090460f1f,0xfc008f450f1f]
  | 8 => #[0xfa008f440f1f,0xfe009644101f,0xfc009543101f,0xfa009542101f,0xf8009441101f,0xf2009341101e,0xef009240101e,0xf000973f111e,0xe600953e111d,0xe400933d111d,0xdc00913d111c,0xd900903c111c,0xd200913b121b,0xc7008c3a121a,0xc000883a1219,0xbc0086391219,0xb40082391218,0xa8007b381217,0xab007f381317,0xa3007a381316,0x9a0075381315,0x8c006c371314,0x830066371313,0x79005f371312,0x6f0058371311,0x670053371410,0x5c004a37140f,0x57004738140e,0x4a003d38140d,0x3c003038140c,0x2a002138140b,0x25001d39140a,0x28001f39150a,0x391509,0x3a1508,0x3a1507,0x3a1506,0x3b1506,0x3b1505,0x3c1504,0x3c1503,0x3d1503,0x3d1502,0x3e1501,0x3e1600,0x3f1700,0x401700,0x240024411701,0x2b002a411702,0x3d003b421703,0x4b0049431704,0x590056441805,0x5f005b441806,0x650061451806,0x70006b461807,0x770070461808,0x820079471809,0x8c008248180a,0x96008a49180b,0xa000924a180c,0xa300954b180c,0xaa00994b180d,0xb400a14c190e,0xbd00a84d190f]
  | 9 => #[0xc700ae4e1910,0xd000b34f1911,0xd900b9501912,0xdb00bb511912,0xe100be511913,0xea00c2521914,0xec00c4531914,0xf300c6531915,0xf700cb541a15,0xff00cf551a16,0x10600d1551a17,0x10800d2561a17,0x10e00d4561a18,0x11000d5571a18,0x11700d6571a19,0x11900d7581a19,0x12100da591a1a,0x12a00db5a1a1b,0x13100dc5a1a1c,0x13400e25b1b1c,0x13b00e35b1b1d,0x13d00e35c1b1d,0x14400e45c1b1e,0x14600e45d1b1e,0x14f00ea5d1c1f,0x14d00ea5c1c1f,0x14c00e95b1c1f,0x14300e85a1c1e,0x14100e7591c1e,0x13800e9571d1d,0x12f00e6561d1c,0x12e00e5551d1c,0x12600e4551d1b,0x12400e2541d1b,0x11d00e0541d1a,0x11b00df531d1a,0x11200db521d19,0x11000da511d19,0x10900d7511d18,0x10700d6501d18,0xfe00d14f1d17,0xf500cc4e1d16,0xc600af491e11,0xbb00a7481e10,0xb100a0471e0f,0xa70097461e0e,0x9f0092461e0d,0x940088451e0c,0x89007f441e0b,0x810078441e0a,0x7d0074431e0a,0x74006e431e09,0x6c0067431e08,0x5f005b421e07,0x570053421e06,0x50004d411e06,0x470045411e05,0x1600153f1f03,0x2700263f1f04,0x3500323f1f05,0x41003e3f1f06,0x4c00483f1f07,0x5600513f1f08,0x60005a3f1f09]
  | 10 => #[0x6a00623f1f0a,0x73006a3f1f0b,0x7d00723f1f0c,0x820077401f0c,0x8b007e401f0d,0x930085401f0e,0x9c008c401f0f,0x9f008f411f0f,0xa80095411f10,0xb0009b411f11,0xb3009e421f11,0xbb00a4421f12,0xbe00a7431f12,0xc600ac431f13,0xce00b1431f14,0xd000b4441f14,0xd800b9441f15,0xdb00bb451f15,0xe300c0451f16,0xed00c6461f17,0x10300d4491f19,0x13700f0581f1c,0x12f00ee581f1b,0x12e00ed571f1b,0x12600eb571f1a,0x11f00e8571f19,0x11d00e7561f19,0x11600e4561f18,0xe700aa321a1e,0x10100b839191f,0xfe00b93f181d,0xf900b840181c,0xfb00b941181c,0xe200af441718,0xda00ac441717,0xdd00ad451717,0xd600aa451716,0xb30098461611,0xac0094461610,0xa5008f46160f,0x73006a441509,0x6c0064441508,0x65005f441507,0x2b002a411402,0x240024411401,0x401400,0x3f1400,0x3e1400,0x3a1305,0x391306,0x381307,0x33120c,0x32120d,0x31120e,0x30120f,0x2c1112,0xc00022b1113,0x32001b2b1114,0x22000f2a1114,0x300019291115,0x51002e271018,0x480027261018,0x590033261019,0x51002d251019]
  | 11 => #[0x69003a230f1c,0x630035220f1c,0x71003e220f1d,0x6b0037200e1e,0x6e0034210c1f,0x61002d210c1e,0x670031220c1e,0x6e0036230c1e,0x5f002b240b1d,0x650030250b1d,0x5f002d260b1c,0x660032270b1c,0x59002a270b1b,0x520025290a1a,0x4c00222a0a19,0x5400282b0a19,0x3a00192e0916,0x3500162f0915,0x40001e300915,0x3b001c310914,0x37001a320913,0x25000f340811,0x21000d350810,0x1d000c36080f,0x1b000b37080e,0x39070b,0x3a070a,0x3b0709,0x3d0606,0x3d0605,0x3d0604,0x3e0603,0x3e0602,0x3f0500,0x400500,0xc000b400501,0x150013400502,0x23001d400404,0x2a0020400405,0x310023400406,0x370026400407,0x3200203f0408,0x41001e3f030b,0x3d001b3e030c,0x43001d3e030d,0x41001a3d030e,0x3f00113c0211,0x3c000f3b0212,0x1f0003390115,0x380115,0x180001380116,0xe0000370117,0x360117,0x360118,0x340019,0x33001a,0x32001a,0x32001b,0x31001b,0x28011f,0x27011f,0x26011f,0x25021f,0x24021f]
  | 12 => #[0x24021e,0x24031e,0x24031d,0x24031c,0x24041c,0x24041b,0x25041a,0x250419,0x260419,0x260418,0x270518,0x270517,0x280517,0x280516,0x290515,0x2a0514,0x2b0614,0x2b0613,0x2c0612,0x2d0611,0x2e0611,0x2e0610,0x2f060f,0x30070f,0x30070e,0x31070d,0x32070c,0x33070b,0x34070a,0x35080a,0x350809,0x360808,0x370807,0x380806,0x390805,0x3a0804,0x3b0903,0x3c0903,0x3c0902,0x3d0901,0x3e0900,0x3f0900,0x400900,0x240024410901,0x330033420a02,0x390036420a03,0x41003f430a03,0x4d0049440a04,0x52004c440a05,0x5d0054450a06,0x620059460a06,0x67005b460a07,0x710060470a08,0x770065470b09,0x80006a480b0a,0x89006d490b0b,0x8e006e490b0c,0x9200724a0b0c,0x9700724a0b0d,0xa100784b0c0e,0xa600784b0c0f,0xae007d4c0c10,0xb3007d4c0c11,0xbb00824d0c12]
  | 13 => #[0xc300824d0d13,0xc800824d0d14,0xd000874e0d15,0xd500874e0d16,0xdb00874e0d17,0xe000874e0d18,0xe300894e0e18,0xe900894e0e19,0xee00894e0e1a,0xec00894d0e1a,0xf200894d0e1b,0xf700894d0e1c,0xfb00914d0f1c,0xf900914c0f1c,0xff00914c0f1d,0xfd00914b0f1d,0x10200914b0f1e,0x10000914a0f1e,0x10400984a101e,0x102009849101e,0x108009849101f,0x106009848101f,0x104009747101f,0x102009746101f,0x106009e46111f,0x104009d45111f,0x102009d44111f,0x100009c43111f,0xfe009b42111f,0xfc009a41111f,0xf9009f41121e,0xf7009f40121e,0xf4009d3f121e,0xea009a3e121d,0xe700993d121d,0xe3009c3d131c,0xe0009a3c131c,0xd500953b131b,0xca00903a131a,0xc2008d3a1319,0xbf008a391319,0xba008a391418,0xae0083381417,0xa5007e381416,0x9c0079381415,0x8f006f371414,0x860069371413,0x7c0062371412,0x7e0065371512,0x74005e371511,0x690055371510,0x5e004c37150f,0x59004938150e,0x4d003f38150d,0x3e003338150c,0x41003538160c,0x30002638160b,0x2a002239160a,0xa0005391609,0x3a1608,0x3a1607,0x3a1606,0x3b1606,0x3b1605]
  | 14 => #[0x3c1604,0x3c1603,0x3d1703,0x3d1702,0x3e1701,0x3e1700,0x401800,0x240024411801,0x2b002b411802,0x3d003b421803,0x4b0049431804,0x8d008348190a,0x97008b49190b,0xa100934a190c,0xa400964b190c,0xab009a4b190d,0xda00bb501a12,0xdc00bd511a12,0xe300c0511a13,0xec00c5521a14,0xee00c7531a14,0xf400c9531a15,0x12300de591b1a,0x12c00e05a1b1b,0x13300e15a1b1c,0x14800ea5d1c1e,0x14500ed5a1d1e,0x14300ec591d1e,0x13a00ea581d1d,0xec00c94d1e15,0xe300c34c1e14,0xd900bd4b1e13,0xcf00b64a1e12,0x3f1f00,0x3f1f01,0x3f1f02,0x770072471d07,0x6c0068461d06,0x670063451d06,0x60005d451d05,0x530051441d04,0x460045431d03,0x361c0a,0x351c0a,0x341c0b,0x15000d341c0c,0x331c0c,0x25001b331c0d,0x8300682f1b15,0x8f00712f1b16,0x9a00792f1b17,0xa500812f1b18,0xa0007d2e1b18,0xce009b301a1c,0xd700a0301a1d,0xda00a3311a1d,0xe400a7311a1e,0xf800b236191f,0xfb00b437191f,0xfe00b638191f,0xfe00b63c181e,0x10100b83d181e,0xfb00b73e181d,0xf300b442171b]
  | 15 => #[0xec00b142171a,0xe700b0431719,0xcd00a4451615,0xc600a0451614,0xc800a2461614,0xc1009f461613,0xba009b461612,0x96008546150d,0x90008046150c,0x8c007d45150c,0x85007845150b,0x7e007345150a,0x5e0059441406,0x580053431406,0x51004d431405,0x430041421404,0x3c003a421403,0x320031411403,0x3e1300,0x3e1301,0x3d1302,0x3c1303,0x3b1304,0x371208,0x361209,0x36120a,0x35120a,0x34120b,0x30110f,0x2f1110,0x2e1111,0x2d1111,0x1500082d1112,0x1600062a1014,0x270011291015,0x34001a281016,0x480029281017,0x3e0021271017,0x4a0027250f19,0x53002c240f1a,0x5b0031230f1b,0x6a0038220e1d,0x630033210e1d,0x71003b210e1e,0x680030200c1f,0x5e002a220b1e,0x65002e230b1e,0x5c0028250a1d,0x560025260a1c,0x5d002a270a1c,0x500023270a1b,0x570028280a1b,0x42001a2a0919,0x4b00202b0919,0x45001e2c0918,0x40001c2d0917,0x4900222e0917,0x310014310814,0x2d0012320813,0x290010330812,0xd000236070f,0xa000137070e,0x9000138070d,0x38070c]
  | 16 => #[0xb000239070c,0x3a060a,0x3b0609,0x3b0608,0x3c0607,0x3c0606,0x3d0504,0x3e0503,0x3e0502,0x3f0501,0x3f0400,0x400400,0xb000b400401,0x140012400402,0x1c0018400403,0x2e001e400306,0x34001f400307,0x2d00193f0308,0x34001c3f0309,0x3b001d3f030a,0x3400123e020c,0x3a00133e020d,0x3600103d020e,0x3c00123d020f,0x3900103c0210,0x2a00063c0111,0x2300043b0112,0x1c00033a0113,0x2500043a0114,0x130001390114,0x380016,0x370017,0x360017,0x360018,0x350018,0x350019,0x2b011e,0x2a011e,0x2a011f,0x29011f,0x27021f,0x26021f,0x25031f,0x24031f,0x24041d,0x25051a,0x250519,0x260519,0x260518,0x270617,0x280617,0x280616,0x290615,0x2a0614,0x2c0712,0x2d0711,0x2e0711,0x2e0710,0x2f070f,0x30080e,0x31080d,0x32080c,0x33080b,0x34080a]
  | 17 => #[0x360908,0x370907,0x380906,0x390905,0x3a0904,0x3d0a01,0x3e0a00,0x3f0a00,0x400a00,0x240024410a01,0x4e004a440b04,0x53004d440b05,0x5e0056450b06,0x63005b460b06,0x68005d460b07,0x720063470b08,0x81006d480c0a,0x8a0072490c0b,0x900073490c0c,0x9300754a0c0c,0x9800764a0c0d,0xa8007e4b0d0f,0xb000804c0d10,0xb500804c0d11,0xbd00824d0d12,0xd200894e0e15,0xd800894e0e16,0xdd00894e0e17,0xec00914e0f19,0xf100914e0f1a,0xef00914d0f1a,0xf500914d0f1b,0x10200994c101d,0x10000984b101d,0x10600984b101e,0x10a009f48111f,0x108009e47111f,0x10600a344121f,0x10400a243121f,0x10200a142121f,0x10000a141121f,0xf700a33f131e,0xed00a03e131d,0xea009e3d131d,0xd8009a3b141b,0xcd00943a141a,0xc500913a1419,0xc2008e391419,0x9f007c381515,0x910072371514,0x88006c371513,0x6b0058371610,0x60004f37160f,0x5b004c38160e,0x4f004138160d,0x3a1707,0x3a1706,0x3b1706,0x3b1705,0x3c1704,0x3c1703,0x3f1800,0x590056441905,0x60005c441906]
  | 18 => #[0x650061451906,0x71006b461907,0x770071461908,0x82007a471909,0xb500a34c1a0e,0xbe00a94d1a0f,0xc800b04e1a10,0xd100b64f1a11,0xd300b8501a11,0xe500c2521a13,0x10900d5561b17,0x11200d9571b18,0x11b00dc581b19,0x11d00dd591b19,0x12500df5a1b1a,0x13f00e85c1c1d,0x14100e95d1c1d,0x14f00ef5c1d1f,0x14e00ee5b1d1f,0x14600ed5b1d1e,0x13c00eb591d1d,0x13100e7571d1c,0x11400dd531d19,0x10b00da511e18,0x10100d5501e17,0xff00d44f1e17,0xf800d04f1e16,0xef00cb4e1e15,0xe500c54d1e14,0xdc00bf4c1e13,0xd200b84b1e12,0xc800b14a1e11,0xbe00aa491e10,0xb400a2481e0f,0xaa009a471e0e,0x97008c461e0c,0x8c0082451e0b,0x3e003d411f04,0x350034411f03,0x2a0029401f03,0x1e001e401f02,0x110011401f01,0x401f00,0x14d00f5581f1f,0x12700e9581e1a,0x10500da551e16,0xe300c7521e12,0xda00c1511e11,0xa7009b4b1d0c,0xa100964b1d0b,0x97008e4a1d0a,0x93008a491d0a,0x8c0085491d09,0x82007c481d08,0x3a1c05,0x391c06,0x381c06,0x381c07,0x371c08,0x361c09,0x351c0b,0x62004f301b12,0x70005a301b13,0x77005f2f1b14]
  | 19 => #[0xb7008c2f1a1a,0xc100922f1a1b,0xca00982f1a1c,0xe700a833191e,0xf000ac33191f,0xf300ae34191f,0xf600b035191f,0xfe00b439181f,0x10100b63a181f,0x10300b73b181f,0xfb00b53b181e,0xfb00b43f171d,0xf700b440171c,0xf900b541171c,0xf100b241171b,0xee00b343171a,0xe900b2441719,0xe000ab441618,0xd800a8441617,0xdb00aa451617,0xd400a7451616,0xb20095461511,0xab0091461510,0xa4008d46150f,0x9d008946150e,0x84007745140b,0x7d007245140a,0x720069441409,0x6b0064441408,0x64005e441407,0x3c003a421303,0x2a002a411302,0x240024411301,0x401300,0x3f1300,0x3c1203,0x3b1204,0x3a1205,0x3a1206,0x391206,0x381207,0x371209,0x35110a,0x35110b,0x34110c,0x33110c,0x32110d,0x31110e,0x31110f,0x2e1011,0x2d1012,0x2c1012,0x1c000b2c1013,0x2a00142b1014,0x35001c2a1015,0x2a0012280f16,0x410023280f17,0x36001a270f17,0x4a0028270f18,0x410021260f18,0x52002d260f19,0x4b0025240e1a,0x53002a230e1b,0x630034230e1c]
  | 20 => #[0x5c002f220e1c,0x5b002c210d1d,0x630030200d1e,0x5e0028200b1f,0x65002d210b1f,0x540021220a1e,0x5b0026230a1e,0x550023240a1d,0x53002227091c,0x4d002028091b,0x48001d29091a,0x44001c2d0818,0x3400132d0817,0x3f001a2e0817,0x3b00182f0816,0x29000e2f0815,0x360016300815,0x1f0009320713,0x1b0007330712,0x160005340711,0x110004350710,0x36060f,0x37060e,0x38060d,0x38060c,0x39060c,0x39060b,0x3b0509,0x3b0508,0x3c0507,0x3c0506,0x3d0506,0x3d0505,0x3e0403,0x3e0402,0x3f0401,0x130010400302,0x1a0015400303,0x210019400304,0x28001c400305,0x350016400208,0x3a0016400209,0x3400143f020a,0x3900153f020b,0x3f00153f020c,0x2b00083e010d,0x3000093e010e,0x35000a3e010f,0x2a00073d010f,0x3000083d0110,0x3400093d0111,0x2f00073c0112,0x3b0012,0x3b0013,0x3a0014,0x390015,0x380017,0x370018,0x360019,0x34001a,0x33001b,0x30001d,0x2f011d,0x2e011d]
  | 21 => #[0x2d011e,0x2c011e,0x2b021f,0x2a021f,0x29021f,0x28021f,0x28031f,0x27031f,0x26031f,0x25041f,0x25041e,0x25041d,0x25051d,0x25051c,0x25051b,0x26061a,0x260619,0x270618,0x280716,0x290715,0x2a0714,0x2b0714,0x2b0713,0x2c0812,0x2d0811,0x2e0811,0x2e0810,0x2f080f,0x30080f,0x32090c,0x33090b,0x34090a,0x35090a,0x350909,0x380a06,0x390a05,0x3a0a04,0x3b0a03,0x3c0a03,0x3c0a02,0x3f0b00,0x400b00,0x240024410b01,0x340033420b02,0x390037420b03,0x41003f430b03,0x53004e440c05,0x5e0057450c06,0x64005c460c06,0x69005f460c07,0x730066470c08,0x780068470c09,0x850070490c0a,0x8c0076490d0b,0x95007a4a0d0c,0x9d007d4b0d0d,0xa2007e4b0d0e,0xab007f4c0d0f,0xb800824d0d11,0xba00884d0e11,0xc000884d0e12,0xc800894e0e13,0xcd00894e0e14,0xe000914e0f17]
  | 22 => #[0xe300914f0f17,0xe800914f0f18,0xee00914f0f19,0xfa00994e101b,0x10000994e101c,0xfe00994d101c,0x10400994d101d,0x10c00a04c111e,0x10a00a04b111e,0x108009f4a111e,0x10e00a04a111f,0x10c009f49111f,0x10e00a648121f,0x10c00a547121f,0x10a00a446121f,0x10800a445121f,0x10700a843131f,0xfe00a642131e,0xfc00a541131e,0xfa00a440131e,0xf000a13f131d,0xf300a63f141d,0xf000a53e141d,0xe600a13d141c,0xdb009c3c141b,0xd000973b141a,0xc900933b1419,0xc800953a1519,0xc000913a1518,0xbc008e391518,0xb4008a391517,0xab0085391516,0x960076381514,0x980079381614,0x8f0073381613,0x85006c381612,0x7b0065381611,0x71005e381610,0x66005538160f,0x4c004039170c,0x3e003439170b,0x2c002439170a,0x2700213a1709,0x3a1708,0x3d1803,0x3d1802,0x3e1801,0x3e1800,0x3f1900,0x401900,0x240024411901,0x2b002b411902,0x3d003c421903,0x4c004a431904,0x8e0084481a0a,0x98008c491a0b,0xa200944a1a0c,0xa500974b1a0c,0xab009c4b1a0d,0xdd00bf511b12,0xe600c5521b13,0xed00c8521b14,0xef00c9531b14,0xf800ce541b15]
  | 23 => #[0x10100d2551b16,0x10700d4551b17,0x12e00e55a1c1b,0x13600e75b1c1c,0x15100ef5d1d1f,0x13100ea561e1c,0x12800e7551e1b,0x11f00e4541e1a,0x11600e0531e19,0x11400df521e19,0xa00093461f0d,0x98008d461f0c,0x950089451f0c,0x8d0083451f0b,0x810079441f0a,0x75006e431f09,0x6d0067431f08,0x60005b421f07,0x570054421f06,0x480045411f05,0x3a1c04,0x4b003c311b10,0x5b0049311b11,0xad00852f1a19,0xe400a632191e,0xfb00b238181f,0xe500ac431619,0xe700ae441619,0xc0009c461513,0xb90099461512,0x8b007b45140c,0x420040421304,0x3e1201,0x3d1202,0x371108,0x371109,0x36110a,0x31100f,0x30100f,0x2f1010,0x2a0f14,0x2d00152a0f15,0x1b0009290f15,0x42001f250e19,0x620031220d1d,0x51002025091d,0x4b001d26091c,0x4000182b0819,0x3a00162c0818,0x29000d300715,0x24000b310714,0x340611,0x350610,0x39050b,0x3a050a,0x3d0406,0x3d0405,0x3d0404,0x3f0300,0x400300,0xb000a400301,0x2a0016400206,0x2f0016400207,0x2e000a3f010b]
  | 24 => #[0x32000a3f010c,0x3d0011,0x3c0011,0x3c0012,0x33011b,0x31011c,0x30011c,0x30011d,0x2e021d,0x2d021e,0x2c021e,0x2b021e,0x2200032a031f,0xa000029031f,0x20000327041f,0x26041f,0x25051e,0x24051d,0x25061c,0x25061b,0x25061a,0x260719,0x270718,0x270717,0x280717,0x290815,0x2a0814,0x2b0814,0x2b0813,0x2e0911,0x2e0910,0x2f090f,0x30090f,0x30090e,0x31090d,0x340a0a,0x350a0a,0x350a09,0x360a08,0x370a07,0x390b05,0x3a0b04,0x3b0b03,0x3c0b03,0x3c0b02,0x3d0b01,0x3e0b00,0x400c00,0x240024410c01,0x340033420c02,0x390037420c03,0x420040430c03,0x4e004a440c04,0x64005d460d06,0x6a0061460d07,0x740068470d08,0x79006b470d09,0x820070480d0a,0x860074490d0a,0x9f00814b0e0d,0xa400834b0e0e,0xa900844b0e0f,0xac00854c0e0f,0xb200864c0e10]
  | 25 => #[0xca00904e0f13,0xcf00904e0f14,0xd500904e0f15,0xdb00914e0f16,0xeb00994f1018,0xf100994f1019,0xee00984e1019,0xf400994e101a,0x10100a04d111c,0x10800a04d111d,0x10600a04c111d,0x10d00a74b121e,0x10b00a64a121e,0x11200a64a121f,0x11000a649121f,0x10f00ab47131f,0x10d00ab46131f,0x10b00aa45131f,0x10900a944131f,0x10100ac42141e,0xff00ab41141e,0xfd00aa40141e,0xe900a53d151c,0xde00a03c151b,0xd3009b3b151a,0xcb00973b1519,0xb6008d391617,0xae0088391616,0xa1007f381615,0x730060381710,0x68005738170f,0x5d004e38170e,0x51004438170d,0x43003838170c,0x2900233a1809,0x900053a1808,0x3a1807,0x3b1806,0x3b1805,0x3c1804,0x3c1803,0x71006c461a07,0x780072461a08,0x83007b471a09,0xd200b84f1b11,0xd400ba501b11,0xdb00bd501b12,0x12500e2591c1a,0x12700e35a1c1a,0x13300eb571e1c,0xb500a4481f0f,0xb200a1471f0f,0xab009b471f0e,0xbb00aa4d1d0e,0xb400a54d1d0d,0xaa009e4c1d0c,0x3c1c02,0x3c1c03,0x3b1c03,0x3a002e331b0e,0x430035321b0f,0xa2007e2f1a18,0xd8009f31191d,0xe100a431191e]
  | 26 => #[0xf800b037181f,0xfe00b43d171e,0xf900b33e171d,0xf100b042161b,0xea00ad42161a,0xec00af43161a,0xcb00a0451515,0xc6009f461514,0x9c008746140e,0x95008346140d,0x8f007f46140c,0x5d0058441306,0x570053431306,0x50004d431305,0x3f1200,0x3e1200,0x3a1106,0x391106,0x381107,0x33100c,0x32100d,0x31100e,0x2c0f12,0xa00012c0f13,0x20000d2b0f14,0x430021270e18,0x380019260e18,0x4b0027260e19,0x5b002d230d1c,0x530027220d1c,0x5a0028200c1e,0x5b0024210a1f,0x49001b24091d,0x3b001429081a,0x3500112a0819,0x3300112e0717,0x2e000f2f0716,0x1500042f0715,0x330612,0x38050d,0x38050c,0x39050c,0x3b0408,0x3c0407,0x3c0406,0x3f0301,0x180012400203,0x1e0014400204,0x240015400205,0x31000b400109,0x29000a3f010a,0x3e000f,0x3d000f,0x3d0010,0x34011a,0x28000530021d,0x1900022f021d,0x2d00072c031e,0x1f00032b031e,0x2f00072b031f,0x2e000728041f,0x27000625051f,0x15000225061d,0x25071a]
  | 27 => #[0x26071a,0x270817,0x280817,0x280816,0x2c0912,0x2d0911,0x320a0c,0x330a0b,0x370b07,0x380b06,0x3e0c00,0x3f0c00,0x4e004b440d04,0x54004f440d05,0x5f0058450d06,0x8d0079490e0b,0x96007d4a0e0c,0xbc008e4d0f11,0xc2008e4d0f12,0xe300984e1017,0xe500984f1017,0xfd00a04e111b,0x10300a04e111c,0x10f00a74c121e,0x11100ac48131f,0x10a00ae43141f,0xf600ab3f151d,0xf300aa3e151d,0xca00993a1619,0xc200953a1618,0xbf0092391618,0x87006f381712,0x7d0068381711,0x3f003639180b,0x2e002739180a,0x3d1902,0x3e1901,0x3e1900,0x450043431803,0x7c0075471908,0x91008649190a,0xae009d4c190d,0xc100ac4e1a0f,0x10900d9501e18,0xf600cf4e1e16,0x790070401f0b,0x970089411f0e,0xab0098421f10,0xc900ae441f13,0xd300b6451f14,0xe500c2461f16,0xef00c8471f17,0xf900ce481f18,0x10500d54a1f19,0x10f00da4b1f1a,0x11900df4c1f1b,0x12400e54e1f1c,0x13000ea501f1d,0x14700f5591f1e,0x14000f3591f1d,0x13700ed591e1c,0x10e00df561e17,0x890081481d09,0x371c09]
  | 28 => #[0x560046321c10,0x690055311b12,0x7c0064301b14,0x88006d301b15,0xba008f301a1a,0xc40095301a1b,0xd1009d311a1c,0xde00a5321a1d,0xea00aa34191e,0x10600b93c181f,0x10300ba3e181e,0xfe00b640171d,0xfb00b642171c,0xf600b543171b,0xe200ad451618,0xd600a9461616,0xcf00a6461615,0xb50098471511,0x88007a46140b,0x76006d451409,0x4a0048431404,0x34110b,0x2b1013,0x6b0031220b1f,0x62002b240a1e,0x63002c260a1d,0x55002529091b,0x5000232a091a,0x5300262c0919,0x3d001c320814,0x2c0012340712,0x2a0011350711,0x270011360710,0x1a000837060f,0x3a060b,0x3b060a,0x3c0508,0x3e0504,0x3f0402,0x2700113f0208,0x2e00133f0209,0x2300053c0110,0x3a0013,0x390014,0x380015,0x330019,0x2d011d,0x24041e,0x24051c,0x260618,0x910077490d0c,0x9a007b4a0d0d,0xb700874c0e11,0xc500884d0e13,0xcb00884d0e14,0xe600914e0f18,0xf800994d101b,0xfc00984c101c,0x106009f49111e,0x10500a742131f,0xed00a33d141d,0xe3009f3c141c,0xc40092391519,0xb00087381517]
  | 29 => #[0xa80082381516,0x940075371614,0x8a006f371613,0x800068371612,0x760060371611,0x32002938170b,0x10000a391709,0x450044431903,0x910087491a0a,0xaf009f4c1a0d,0x12600e6541e1b,0x11d00e3531e1a,0x11200dd511e19,0x51004e411f06,0x14500f0591e1e,0x13e00ef591e1d,0xcd00b74f1d10,0xc700b34f1d0f,0xc400b14e1d0f,0x3e1c00,0x3d1c01,0x530044321b10,0x9700762f1a17,0xdb00a132191d,0x10000b53e171e,0xf300b143161b,0xcd00a2461515,0xa3008b46140f,0x64005d441307,0x4a0047431304,0x2b0f13,0x620029220a1f,0x59002426091d,0x45001a2a081a,0x49001e2c0819,0x330014320714,0x1f0009340612,0x1c0008350611,0x1a0008360610,0x3a050b,0x3b050a,0x3c0408,0x3e0404,0x2300093f0109,0x2600073e010c,0x3c0010,0x2f011c,0x2d021d,0x2a021e,0x24051e,0x24061c,0x260718,0x9b007f4a0e0d,0xc7008f4d0f13,0xcd008f4d0f14,0xe900984e1018,0xff009f4c111c,0x104009f4b111d,0x10900a649121e,0xfa00a83f141e,0xdb009e3b151b,0xd000993a151a,0xb3008a381617,0xaa0085381616]
  | 30 => #[0x6d005a371710,0x62005137170f,0x3a1806,0x440043431603,0x7b0073471708,0x8f008449170a,0xac009a4c170d,0xbf00a84e180f,0xd100b3501811,0xe200bd521813,0x14900df5c1a1f,0x14800e45a1b1f,0x13d00e2581b1e,0x13500e4561c1d,0x12a00e0541c1c,0x12100de531c1b,0x11800da521c1a,0x10d00d5501c19,0x10300d14f1c18,0xfa00cd4e1c17,0xf100c84d1c16,0xe700c24c1c15,0xe900c54c1d15,0xdf00bf4b1d14,0xd600b94a1d13,0xcc00b2491d12,0xc200ab481d11,0xb800a3471d10,0xad009b461d0f,0x9b008d451d0d,0x900084441d0c,0x6f0068421d09,0x670061421d08,0x6f0067401e0a,0x78006f401e0b,0x85007a411e0c,0x8d0081411e0d,0x960087411e0e,0xa10091421e0f,0xaa0097421e10,0xb5009f431e11,0xbf00a7441e12,0xc700ad441e13,0xd200b4451e14,0xdc00bb461e15,0xe600c1471e16,0xee00c6471e17,0xf000c7481e17,0xfa00cd491e18,0x10400d24a1e19,0x10d00d74b1e1a,0x11100dc4c1f1a,0x11b00e04d1f1b,0x13100eb511f1d,0x13d00ef531f1e,0x3d1d02,0x371d09,0x351d0b,0x36002c341d0d,0x4e0040331c0f,0x640052321c11,0x6b0057311c12,0x780062311c13,0x7f0066301c14]
  | 31 => #[0x8a0070301c15,0x960078301c16,0xa00080301c17,0xab0088301c18,0xb5008f301c19,0xb3008c301b19,0xbd0092301b1a,0xca009b311b1b,0xd400a1311b1c,0xe000a9321b1d,0xe300ab331b1d,0xec00b0331b1e,0xef00b2341b1e,0xf000b1351a1e,0x10900c03b1a1f,0x10b00c23c1a1f,0x10900bd3c191f,0x10b00bf3d191f,0x10600be3e191e,0x10800c03f191e,0x10300bf40191d,0x10500c041191d,0x10000bf42191c,0x10200c043191c,0xf800b943181b,0xf300b844181a,0xee00b7451819,0xe600b4451818,0xe800b6461818,0xe100b3461817,0xda00af461816,0xd500ae471815,0xd400ab471715,0xcc00a7471714,0xc500a4471713,0xbe00a0471712,0xb7009c471711,0xb10098471710,0xaa009447170f,0xa2008e47160e,0x8a007d46160b,0x78006f451609,0x71006a451608,0x4b0048431504,0x3b1403,0x381406,0x32130c,0x2f130f,0x2e1210,0x7e0043210e1f,0x7c0040220d1f,0x7b0041240d1e,0x73003b260c1d,0x73003d280c1c,0x680036280c1b,0x670034290b1b,0x6100322a0b1a,0x6200342c0b19,0x5d00322d0b18,0x5d00312e0a18,0x59002f2f0a17,0x54002d300a16,0x50002c310a15,0x4c002a320a14]
  | 32 => #[0x480029330a13,0x3e0021340912,0x3a0020350911,0x37001f360910,0x35001e37090f,0x33001e38090e,0x19000d3a080b,0x1b000f3b080a,0x3c0708,0x3e0704,0x3f0702,0x1a00133f0505,0x24001b3f0506,0x2d00213f0507,0x35001e3e040a,0x3c00213e040b,0x39001e3d040c,0x4100213d040d,0x4700203c040f,0x3e00183c030f,0x3c00153b0310,0x4300183b0311,0x3a00133a0311,0x4200163a0312,0x380011390312,0x2f000a390213,0x2c0008380214,0x290007370215,0x260006360216,0x230005350217,0x210004340218,0x340118,0x330119,0x320119,0x31011a,0x30011b,0x2e001c,0x2c001d,0x2b001d,0x29001e,0x23001f,0x23011e,0x23011d,0x23021d,0x23021c,0x24021a,0x250319,0x450040430804,0x6b0059460908,0x79005f47090a,0x840066480a0b,0x9a00724a0a0e,0x9f00724a0a0f,0xa700784b0a10,0xac00784b0a11,0xb6007d4c0b12,0xbb007d4c0b13,0xc0007d4c0b14,0xc800824d0b15,0xcb00824d0c15,0xd000824d0c16,0xd500824d0c17,0xda00824d0c18,0xdd007d4c0c19]
  | 33 => #[0xe100814c0d19,0xe600814c0d1a,0xec00814c0d1b,0xea00814b0d1b,0xef00814b0d1c,0xf300814a0d1d,0xf700894a0e1d,0xf50089490e1d,0xf80088480e1e,0xf60088470e1e,0xfc0088470e1f,0xf8008e430f1f,0xf6009340101f,0xf300923f101f,0xed00913f101e,0xea00903e101e,0xeb00953d111e,0xe100923c111d,0xde00903b111d,0xd6008e3b111c,0xd3008c3a111c,0xcc008c39121b,0xc4008939121a,0xc1008738121a,0xb90083381219,0xad007c371218,0xa40078371217,0xa7007c371317,0x9e0077371316,0x91006e361315,0x880068361314,0x7e0061361313,0x74005a361312,0x690052361311,0x60004d361410,0x54004336140f,0x4f004037140e,0x41003437140d,0x30002537140c,0x9000438140a,0x11000a38150a,0x391508,0x3b1504,0x450043431703,0x7b0074471808,0x90008549180a,0xad009c4c180d,0xc000aa4e190f,0xd200b6501911,0xe400bf521913,0xf500c8541915,0x14a00e95a1c1f,0x13f00e7581c1e,0x12300e1531d1b,0x11900de521d1a,0x10e00d9501d19,0x10500d44f1d18,0xfc00cf4e1d17,0xf200ca4d1d16,0x9c008e451e0d,0x900085441e0c,0x700069421e09,0x670062421e08,0xb600a1431f11]
  | 34 => #[0xc100a9441f12,0xdd00bd461f15,0xe700c4471f16,0xf100ca481f17,0xfb00d0491f18,0x14700ef561e1f,0x14900f0571e1f,0x14b00f1581e1f,0x9d00934a1d0b,0x340029341c0d,0x76005f311b13,0x930075301b16,0x9e007d301b17,0xa90085301b18,0xc80098311a1b,0xe100a7331a1d,0xed00ae341a1e,0x10600bb3f181e,0x10100bb40181d,0x10300bc41181d,0xfd00bb42181c,0x10000bc43181c,0xf000b444171a,0xeb00b3451719,0xe400b0451718,0xe600b2461718,0xdf00af461717,0xd800ac461716,0xd200a8471615,0xcb00a5471614,0xc400a1471613,0xbd009e471612,0xb6009a471611,0xaf0096471610,0xa7009047150f,0xa0008c47150e,0x89007c46150b,0x77006e451509,0x710069451508,0x3b1303,0x381306,0x32120c,0x2f110f,0x2e1110,0x740039220c1f,0x6b0032240b1e,0x6c0034260b1d,0x64002f280a1c,0x5e002d290a1b,0x59002a2a0a1a,0x4e00242d0918,0x5600292e0918,0x5100282f0917,0x4d0026300916,0x41001d310815,0x39001b330813,0x36001a340812,0x330019350811,0x26001137070f,0x25001138070e,0xf00053a070b,0x3c0608,0x3f0502,0x16000f3f0405]
  | 35 => #[0x2100173f0406,0x1d00113f0306,0x2600163f0307,0x2f00173e030a,0x2e00103e020b,0x27000c3d020c,0x2f000f3d020d,0x32000e3c020f,0x2d000b3b0210,0x35000e3b0211,0x3a0111,0xf00013a0112,0x390112,0x390113,0x380114,0x370115,0x360016,0x350017,0x340018,0x320019,0x31001a,0x30001b,0x25011f,0x24011f,0x23021f,0x23021e,0x23031d,0x23031c,0x23041c,0x24041a,0x35070a,0x350709,0x3b0803,0x460042430a04,0x6c005d460a08,0x7c0067470b0a,0x85006b480b0b,0x9d00764a0c0e,0xa300774a0c0f,0xab00784b0c10,0xb000784b0c11,0xb8007d4c0c12,0xc000804c0d13,0xc500814c0d14,0xcd00824d0d15,0xd300824d0d16,0xd800824d0d17,0xde00824d0d18,0xe100894d0e18,0xe400894c0e19,0xea00894c0e1a,0xef00894c0e1b,0xed00894b0e1b,0xf300894b0e1c,0xf700914b0f1c,0xfb00914a0f1d,0xf80090490f1d,0xfe0090490f1e,0xfc0090480f1e,0x100009748101e,0xfe009747101e,0x100009645101f,0xfa009a40111f,0xf700993f111f]
  | 36 => #[0xf1009c3e121e,0xee009a3d121e,0xe400973c121d,0xe100953b121d,0xda00933b121c,0xda00963a131c,0xcf009139131b,0xc7008e39131a,0xc4008b38131a,0xbb0088381319,0xb00081371318,0xaa0080371417,0xa1007b371416,0x940071361415,0x8a006b361414,0x800065361413,0x76005d361412,0x790060361512,0x6e0058361511,0x63004f361510,0x57004536150f,0x51004237150e,0x44003637150d,0x33002837150c,0x2d002438150b,0x16000f38160a,0x391608,0x3b1604,0x11000d7561b18,0x11900da571b19,0x14600e95c1c1e,0x14c00ee5a1d1f,0x14100eb581d1e,0x13700e8561d1d,0x12c00e4541d1c,0x10700d74f1e18,0xfd00d24e1e17,0xf400cd4d1e16,0xea00c74c1e15,0xe100c14b1e14,0xd700bb4a1e13,0xcd00b4491e12,0xc300ac481e11,0xb900a5471e10,0xae009d461e0f,0x700068401f0a,0x86007b411f0c,0x8e0082411f0d,0xa20092421f0f,0xed00ad35191e,0x10900bb3d181f,0x10000b841171d,0xfd00b843171c,0xe400ae461618,0xdd00ac461617,0xae0094471510,0x700068451408,0x3b1203,0x381206,0x32110c,0x2d1011,0x5a002728091c,0x4d00212e0818,0x4900202f0817]
  | 37 => #[0x45001f300816,0x2f0013330713,0x1a000938060e,0x11000a3f0305,0x26000e3e020a,0x1c00043d010d,0x2400063d010e,0x1a00033c010f,0xd00003b0110,0x1b00033b0111,0x390012,0x390013,0x380014,0x370015,0x2c011d,0x2b011d,0x29011e,0x23031f,0x23041f,0x23041e,0x23041d,0x23051d,0x23051c,0x24051b,0x24051a,0x24061a,0x250619,0x470043430b04,0x6e0062460c08,0x7d006a470c0a,0x880073480d0b,0x9f007c4a0d0e,0xa5007d4a0d0f,0xad007f4b0d10,0xb2007f4b0d11,0xbd00874c0e12,0xc200884c0e13,0xc800884c0e14,0xd000894d0e15,0xd600894d0e16,0xde00904d0f17,0xe400914d0f18,0xe700904c0f19,0xed00914c0f1a,0xf600984c101b,0xf400984b101b,0xfa00984b101c,0xfe00984a101d,0xfc009749101d,0x104009e48111e,0x102009e47111e,0x10300a741131f,0x10100a640131f,0xfe00a43f131f,0xf400a13e131e,0xf200a03d131e,0xe7009c3c131d,0xe800a03b141d,0xe0009d3b141c,0xdd009b3a141c,0xd2009639141b,0xca009239141a,0xc7009038141a,0xbe008c381419]
  | 38 => #[0xc10090381519,0xb50088371518,0xac0083371517,0xa3007e371516,0x960075361515,0x8d006e361514,0x8f0071361614,0x85006a361613,0x7b0063361612,0x70005b361611,0x650052361610,0x59004836160f,0x54004537160e,0x46003937160d,0x36002b37160c,0x38002d37170c,0x1a001338170a,0x391708,0x3b1704,0x9b00904a1a0b,0xca00b24f1a10,0x11b00e1521e1a,0x680063421f08,0x10700d74b1f19,0x12600e64f1f1c,0x14f00f6591f1f,0x12f00ec591e1b,0x12000e6581e19,0x11700e3571e18,0xfe00d7551e15,0xf500d2541e14,0x3d1c02,0x2a0021351c0c,0x4c003e331b0f,0x620050321b11,0x820069311b14,0x9c007a301a17,0xa60082301a18,0xb00089301a19,0xd400a0321a1c,0xde00a433191d,0x10300b73f171e,0xee00b044161a,0xe900af451619,0xd000a4471515,0xc900a1471514,0xc2009e471513,0xbb009b471512,0xa6008e47140f,0x9f008a47140e,0x81007646140a,0x361109,0x3e00182f0717,0x3a0016300716,0x360015310715,0x2d0012360611,0x1000043a050c,0x17000b3f0206,0x20000f3f0207,0x1f00063e010b,0x3c000f,0x3b0011,0x3a0012,0x370016]
  | 39 => #[0x2e011c,0x2c021d,0x24041f,0x24061b,0xa100814a0e0e,0xd200904d0f15,0xd800904d0f16,0xe600984d1018,0xec00984d1019,0xf200984d101a,0x101009f4a111d,0x10700a548121e,0xf800a73e141e,0xeb00a13c141d,0xd8009c3a151b,0xcd009639151a,0xb9008b381518,0xaf0087371617,0xa60081371616,0x9d007c371615,0x56004737170e,0x48003b37170d,0x86007e481909,0xb800a54d1a0e,0xfa00cf551b15,0x12400e5531e1b,0x11000dc501e19,0x71006a421f09,0x5d0058401f08,0x670060401f09,0x9a008c421f0e,0xae009b431f10,0xcb00b1451f13,0xd600b8461f14,0xe000bf471f15,0x11d00e24e1f1b,0x13300ec521f1d,0x13e00f0541f1e,0x14900f55a1f1e,0x14700f15a1e1e,0x14000f05a1e1d,0xec00cd531e13,0x3b1c04,0x6f005b321b12,0x8d0071311b15,0x98007a311b16,0xa20081311b17,0xaa0085311a18,0xb4008c311a19,0xbe0092311a1a,0xe100a634191d,0xf000af36191e,0x10b00bc3e181f,0x10600b940171e,0x10200b942171d,0xff00b944171c,0xf800b744171b,0xf500b244161b,0xf000b245161a,0xec00b1461619,0xe000ad471617,0xd900ab471616,0xbe009d481512,0x99008647140d]
  | 40 => #[0x92008247140c,0x32100c,0x2f100f,0x68002d230a1f,0x68002f250a1e,0x60002927091d,0x61002b29091c,0x5c00292a091b,0x4e001f2b081a,0x5100232d0819,0x47001d300717,0x41001c320715,0x3e001b330714,0x3b001b340713,0x2f0012350612,0x2c0013370610,0x2c001438060f,0x8000139050d,0x3c0509,0x3d0407,0x3e0405,0x3f0403,0x800023f0205,0x1600043e010a,0x1100023d010c,0x3b0010,0x3a0011,0x2b021d,0x29021e,0x23051e,0x23061c,0x250719,0x6f0064460d08,0xaf00854b0e10,0xb400864b0e11,0xc5008e4c0f13,0xca008f4c0f14,0xea00984c1019,0xf000984c101a,0xfd009f4b111c,0x10500a447121e,0xf500a53d141e,0xd5009a39151b,0xc9009438151a,0xbd008d371519,0x990078361615,0x670054361710,0x5b004b36170f,0x3b1804,0xfc00ca541916,0x11e00d458191a,0x12600d659191b,0x12d00d659191c,0x13700dd5a1a1d,0x13e00de5a1a1e,0x14000de5b1a1e,0x14500de5a1a1f,0x14600e3591b1f,0x14400e3581b1f,0x14200e2571b1f,0x13b00e1571b1e,0x13a00e0561b1e,0x13800e0551b1e,0x13100e2541c1d]
  | 41 => #[0x12f00e1531c1d,0x12600de521c1c,0x12400dd511c1c,0x11d00db511c1b,0x11b00da501c1b,0x11400d8501c1a,0x11200d64f1c1a,0x10b00d44f1c19,0x10900d24e1c19,0x10600d14d1c19,0xff00ce4d1c18,0xfd00cc4c1c18,0xf600c94c1c17,0xf400c84b1c17,0xea00c24a1c16,0xe300be4a1c15,0xe200bf491d15,0xda00bb491d14,0xd800b9481d14,0xd000b4481d13,0xc600ad471d12,0xbc00a6461d11,0xb2009e451d10,0xaa0098451d0f,0xa70095441d0f,0x9f0090441d0e,0x940086431d0d,0x8c0080431d0c,0x800076421d0b,0x78006f421d0a,0x6a0064411d09,0x62005c411d08,0x590054411d07,0x490046401d06,0x3f003d401d05,0x350033401e04,0x4a0046401e06,0x53004f401e07,0x5d0057401e08,0x660060401e09,0x74006c411e0a,0x7c0073411e0b,0x910084421e0d,0x99008b421e0e,0xa50094431e0f,0xad009a431e10,0xb800a2441e11,0xc200aa451e12,0xca00af451e13,0xd400b6461e14,0xde00bd471e15,0xe800c3481e16,0xf200c9491e17,0xfe00d24a1f18,0xfc00cf4a1e18,0x10600d44b1e19,0x10800d64c1e19,0x10f00d94c1e1a,0x11300dd4d1f1a,0x12800e7501f1c,0xfa00d4531e15,0xf100cf521e14,0xde00c3501e12,0xd500bd4f1e11]
  | 42 => #[0xc200b04d1e0f,0xb200a34c1e0d,0x900087481e0a,0x7e0078471e08,0x73006e461e07,0x5b0058441e05,0x2c002b411d02,0x2c0023351d0c,0x47003a341c0e,0x5d004d331c10,0x71005d321c12,0x84006b311c14,0x8f0074311c15,0x9a007c311c16,0xa50084311c17,0xaf008b311c18,0xb90092311c19,0xb7008f311b19,0xc40098321b1a,0xce009e321b1b,0xd700a3321b1c,0xda00a6331b1c,0xe600ad341b1d,0xf200b4351b1e,0xf500b6361b1e,0xf500b5371a1e,0x10e00c33d1a1f,0x11100c53e1a1f,0x10e00c13e191f,0x11000c23f191f,0x10b00c140191e,0x10d00c341191e,0x10700c142191d,0x10a00c343191d,0x10400c244191c,0xfc00bc45181b,0xf500ba45181a,0xf700bb46181a,0xf000b9461819,0xf200ba471819,0xeb00b7471818,0xe400b4471817,0xdf00b3481816,0xd800b0481815,0xd600ad481715,0xcf00aa481714,0xc800a6481713,0xc100a3481712,0xba009f481711,0xb4009b481710,0xad009748170f,0x9b008a47160d,0x94008547160c,0x83007846160a,0x6a0065451607,0x3d1401,0x3a1404,0x391405,0x371407,0x361308,0x351309,0x34130a,0x33130b,0x31130d]
  | 43 => #[0x30130e,0x800045250d1e,0x79003f270c1d,0x790041290c1c,0x6e003b290c1b,0x6d00382a0b1b,0x6800362b0b1a,0x6900392d0b19,0x6400372e0b18,0x6400352f0a18,0x600034300a17,0x5c0033310a16,0x580032320a15,0x540030330a14,0x50002f340a13,0x470028350912,0x440028360911,0x420027370910,0x40002738090f,0x3e002839090e,0x2c001939080d,0x2b001a3a080c,0x2c001c3b080b,0x2d001f3c080a,0x1e00133c0809,0x3d0707,0x15000e3e0706,0x3e0705,0x3f0703,0x3f0602,0x3f0603,0x3f0503,0x900053f0504,0x700023e0506,0x1c00123e0507,0x27001a3e0508,0x1b000d3d0409,0x2700143d040a,0x22000f3c040b,0x2d00163c040c,0x1d000b3b040c,0x2a00123b040d,0x3500173b040e,0x3300153a040f,0x26000b3a030f,0x220009390310,0x2e000e390311,0x1f0007380311,0x1c0005370312,0x360213,0x360214,0x350214,0x340215,0x330216,0x330217,0x320217,0x310218,0x310118,0x300119,0x2f0119,0x2e011a,0x2d011b,0x2c011b,0x2c001c]
  | 44 => #[0x2b001c,0x2a001c,0x2a001d,0x29001d,0x28001d,0x27001e,0x26001e,0x25001e,0x22001f,0x21001f,0x21011e,0x20011e,0x21011d,0x22021d,0x22021c,0x23021b,0x280026410802,0x56004d440906,0x610054450907,0x70005a460909,0x800063470a0b,0x890066480a0c,0x8e0066480a0d,0x96006c490a0e,0x9b006c490a0f,0xa0006c490a10,0xa900724a0a11,0xab00724a0b11,0xb000724a0b12,0xb600724a0b13,0xbb00724a0b14,0xc000724a0b15,0xc300784a0c15,0xc800784a0c16,0xce00784a0c17,0xd300784a0c18,0xd900784a0c19,0xd60078490c19,0xda0080490d19,0xe00080490d1a,0xe50080490d1b,0xe30080480d1b,0xe90080480d1c,0xe70080470d1c,0xec0080470d1d,0xf00088470e1d,0xee0088460e1d,0xf20087450e1e,0xf00087440e1e,0xee0086430e1e,0xf40087430e1f,0xf6008e420f1f,0xf4008d410f1f,0xf2008c400f1f,0xef008b3f0f1f,0xed008a3e0f1f,0xf100913e101f,0xee00903d101f,0xeb008f3c101f,0xe8008d3b101f,0xe1008c3b101e,0xde008a3a101e,0xdf008f39111e,0xd4008b38111d]
  | 45 => #[0xd1008937111d,0xca008637111c,0xc6008436111c,0xc2008536121b,0xbe008335121b,0xb6007f35121a,0xad007b351219,0xa90078341219,0xa10073341218,0x98006e341217,0x9b0072341317,0x91006c341316,0x880066341315,0x830061331315,0x7e005f341314,0x730058341313,0x68004f341312,0x5c0046341311,0x52003f341410,0x43003234140f,0x4c003b35140f,0x3c002e35140e,0x28001d35140d,0x20001636140c,0x36140b,0x37140a,0x37150a,0x381509,0x381508,0x391507,0x391506,0x3a1505,0x3b1503,0x3d1501,0x86007d481809,0x9a008d4a180b,0xb600a24d180e,0xc900b04f1910,0x14800e8591c1f,0x13e00e6571c1e,0x13c00e5561c1e,0x13300e3551c1d,0x12800df531c1c,0x11f00dc521c1b,0x12100e0521d1b,0x11800dd511d1a,0x10c00d74f1d19,0x10300d34e1d18,0xfa00ce4d1d17,0xf700cc4c1d17,0xf000c84c1d16,0xe600c34b1d15,0xdd00bd4a1d14,0xd300b6491d13,0xc900af481d12,0xbf00a8471d11,0xb500a1461d10,0xa20093451d0e,0x98008b441e0d,0x8d0081431e0c,0x85007b431e0b,0x780070421e0a,0x590055411e07,0x40003d401e05]
  | 46 => #[0xb900a4441f11,0xc300ac451f12,0xea00c6481f16,0xf400cc491f17,0x10900d84c1f19,0x14000f1551f1e,0x14d00f2591e1f,0x7e0078471d08,0x5a0058441d05,0x3b1d04,0x381c08,0x7b0064321b13,0xad0088311b18,0xba0092321b19,0xcb009b321a1b,0xd800a3331a1c,0xe400aa341a1d,0xe700ac351a1d,0xf300b3361a1e,0x10800bd40181e,0x10b00be41181e,0x10500bd42181d,0x10700be43181d,0x10200bd44181c,0xfa00b845171b,0xf500b746171a,0xee00b5461719,0xf000b6471719,0xe900b4471718,0xe200b1471717,0xdd00b0481716,0xd400aa481615,0xcd00a7481614,0xc700a3481613,0xc000a0481612,0xb9009c481611,0xb20099481610,0xaa009348150f,0x9a008847150d,0x93008447150c,0x82007746150a,0x6a0064451507,0x3d1301,0x371207,0x34120a,0x31120d,0x30120e,0x7a003c230c1f,0x710036250b1e,0x710038270b1d,0x690031270a1d,0x6a0033290a1c,0x6500312a0a1b,0x60002f2b0a1a,0x6700342c0a1a,0x5b002d2c0a19,0x5a002b2d0919,0x61002f2e0919,0x5d002e2f0918,0x59002d300917,0x55002c310916,0x490025310915,0x4a0024320815,0x460023330814]
  | 47 => #[0x430022340813,0x410022350812,0x3e0021360811,0x37001a360711,0x35001a370710,0x34001b38070f,0x33001c39070e,0x24001239070d,0x2500143a070c,0x2600163b070b,0x2300143c060a,0x1000073c0609,0x3d0607,0x1000093e0606,0x3e0605,0x3f0404,0x1c000e3e0308,0x2600133e0309,0x1f000d3d030a,0x1e00093d020b,0x1300033c020c,0x2000083c020d,0x2a000b3c020e,0x2400083b020f,0x1e00063a0210,0x2900093a0211,0x390111,0x380112,0x380113,0x370114,0x360114,0x360115,0x350115,0x350016,0x340017,0x330018,0x320018,0x310019,0x300019,0x30001a,0x2f001a,0x2f001b,0x2e001b,0x2d001c,0x28001e,0x23011f,0x22021f,0x22021e,0x22031d,0x22031c,0x23041b,0x280027410a02,0x8a006c480b0c,0x93006e490b0d,0x9a0075490c0e,0xa800774a0c10,0xb600784b0c12,0xbd00804b0d13,0xc300804b0d14,0xc800804b0d15,0xcb00814c0d15,0xd000814c0d16,0xd300814b0d17,0xd900814b0d18]
  | 48 => #[0xdc00884b0e18,0xe200894b0e19,0xe800894b0e1a,0xe500884a0e1a,0xeb00894a0e1b,0xf100894a0e1c,0xf20090490f1c,0xf60090480f1d,0xfa0090470f1e,0xf8008f460f1e,0xfc009646101e,0xfa009645101e,0xf500973e111f,0xf200963d111f,0xeb00993c121e,0xe900973b121e,0xde00943a121d,0xdb009239121d,0xd3008f39121c,0xd4009238131c,0xcc008f38131b,0xc8008c37131b,0xc0008937131a,0xb40082361319,0xac007e361318,0xa20079351417,0x990073351416,0x8f006d351415,0x850067351414,0x7b0060351413,0x710058351412,0x73005b351512,0x680052351511,0x5c0049351510,0x49003a36150e,0x39002c36150d,0x24001a36150c,0x1b001337150b,0x381609,0x391607,0x520050441704,0x6a0066461806,0xdd00bd521912,0x12800db591a1b,0x14200e35b1b1e,0x14600e8581c1f,0x13a00e4551c1e,0x11f00df511d1b,0x11600db501d1a,0x11400da4f1d1a,0x10a00d64e1d19,0x10800d44d1d19,0x10100d14d1d18,0xff00cf4c1d18,0xf500ca4b1d17,0xee00c74b1d16,0xe400c14a1d15,0x950088431e0d,0x810077421e0b,0x6b0064411e09,0x62005d411e08,0x89007e421e0c,0x9d008e431e0e,0xa80097441e0f]
  | 49 => #[0xb0009d441e10,0xbc00a6451f11,0xba00a5451e11,0xc500ac461e12,0xc600ae461f12,0xcf00b4471e13,0xd700b8471e14,0xdb00bd481f14,0xe200c1481f15,0xe500c3491f15,0xec00c8491f16,0xf600ce4a1f17,0x10000d34b1f18,0x10200d54c1f18,0x10b00da4d1f19,0x11500df4e1f1a,0x11f00e34f1f1b,0x12000e5501f1b,0x12a00e8511f1c,0x13500ed531f1d,0x14200f2561f1e,0x14e00f25a1e1f,0x15000f75a1f1f,0x14900f25b1e1e,0x13800ee5a1e1c,0x12800ea591e1a,0x3a1c06,0x11000b371c0a,0x1f0017361c0b,0x37002e361c0c,0x3f0034351c0d,0x560048341c0f,0x640054341c10,0x6a0058331c11,0x770063331c12,0x800069331b13,0x8c0072331b14,0x87006d321b14,0x920076321b15,0x9c007e321b16,0xa70085321b17,0xb4008f331b18,0xbe0095331b19,0xc7009b331b1a,0xcb009e341b1a,0xd400a4341b1b,0xd200a0341a1b,0xdb00a5341a1c,0xde00a8351a1c,0xea00ae361a1d,0xed00b1371a1d,0xf800b7381a1e,0xfb00b9391a1e,0x11300c440191f,0x11500c541191f,0x10d00c042181e,0x10f00c143181e,0x10900c044181d,0x10b00c145181d,0x10400bf45181c,0x10600c046181c,0xfe00be46181b,0xfe00bb47171b,0xf700b947171a]
  | 50 => #[0xf200b8481719,0xeb00b5481718,0xed00b7491718,0xe600b4491717,0xdf00b2491716,0xd700ab491615,0xd000a9491614,0xc900a5491613,0xc200a2491612,0xbc009f491611,0xb5009b491610,0xad009549150f,0xa4008f48150e,0x9d008b48150d,0x97008748150c,0x8d007f47150b,0x86007b47150a,0x7c0072461509,0x63005e451406,0x570054441405,0x3a1304,0x361208,0x33120b,0x7f0040240c1f,0x79003e250c1e,0x77003a260b1e,0x77003c280b1d,0x750038290a1d,0x7000372a0a1c,0x6b00352b0a1b,0x7100392c0a1b,0x6d00382d0a1a,0x6200322d0a19,0x6700342f0919,0x630033300918,0x600032310917,0x5c0031320916,0x590030330915,0x520029330815,0x4f0029340814,0x57002e350814,0x4c0029350813,0x4a0029360812,0x480029370811,0x4a0028380711,0x400023380710,0x3f002339070f,0x3e00253a070e,0x33001e3a070d,0x3300203b070c,0x2700193d0609,0x19000e3d0608,0x3e0406,0x3e0306,0xd00043e0307,0xf00043d0309,0x3c020b,0x3b020c,0x3b020d,0x1800043b020e,0xd00013a020f,0x390210,0x180003390211,0x380111]
  | 51 => #[0x370112,0x360113,0x350114,0x340115,0x330016,0x330017,0x320017,0x310018,0x2f0019,0x2e001a,0x2d001b,0x2c001b,0x22011f,0x21021f,0x21021e,0x21031d,0x390806,0x3d0902,0x57004f440a06,0x620056450a07,0x720062460b09,0x810068470b0b,0x90006d480b0d,0xa00076490c0f,0xad00774a0c11,0xb300784a0c12,0xbb007f4a0d13,0xc000804a0d14,0xc600804a0d15,0xcb00804a0d16,0xd100804a0d17,0xd700804a0d18,0xda00884a0e18,0xe000884a0e19,0xdd0088490e19,0xe30088490e1a,0xe90088490e1b,0xe70088480e1b,0xed0088480e1c,0xf00090480f1c,0xee008f470f1c,0xf4008f470f1d,0xf2008f460f1d,0xf6008f450f1e,0xf4008e440f1e,0xf8009544101e,0xef00953c111f,0xec00933b111f,0xe600963a121e,0xe3009439121e,0xd8009038121d,0xd5008e37121d,0xcd008b37121c,0xd0009037131c,0xcd008e36131c,0xc5008a36131b,0xb9008335131a,0xb0007f351319,0xad007c341319,0xa40077341318,0x9d0076341417,0x940070341416,0x8a0069341415,0x800062341414]
  | 52 => #[0x76005b341413,0x6b0053341412,0x6d0056341512,0x61004c341511,0x540042341510,0x4f003e35150f,0x3f003135150e,0x2c002035150d,0x37160a,0x381608,0x391606,0x3a1605,0x3d1701,0x9a008e4a190b,0x13d00e85b1c1d,0x14a00ed591d1f,0x14000ea571d1e,0x13e00ea561d1e,0x13500e7551d1d,0x12a00e3531d1c,0x10400d54e1e18,0xfb00d04d1e17,0xf900cf4c1e17,0xf100cb4c1e16,0xe800c54b1e15,0xde00bf4a1e14,0xdc00bd491e14,0xd400b8491e13,0xca00b1481e12,0xc000aa471e11,0xb600a2461e10,0xab009a451e0f,0xa30094451e0e,0x350034401f04,0x4a0047401f06,0x540050401f07,0x75006d411f0a,0x7d0074411f0b,0x920085421f0d,0xa60095431f0f,0x14100f45a1f1d,0xc20095321a1a,0xf300b137191e,0x10e00be3f181f,0x10500ba43171d,0xe700b0471618,0xdb00ac481616,0xb8009a481511,0xb10096481510,0x690063451407,0x34110a,0x31110d,0x30110e,0x710035230b1f,0x5800282b091a,0x5f002c2c091a,0x5500272f0818,0x510026300817,0x4d0025310816,0x39001a350712,0x2c001539060e,0x1b000a39060d,0x1d000d3a060c,0x2000103b060b]
  | 53 => #[0x3d0507,0x3e0505,0x3f0302,0x3f0303,0x3f0304,0x1100053e0208,0x1d000b3e0209,0x1000033d020a,0x3c010d,0xd00013c010e,0x3b010f,0x3a0110,0x380012,0x380013,0x370014,0x360014,0x360015,0x350015,0x2a011d,0x28011e,0x27011e,0x22031f,0x22041f,0x22041e,0x22041d,0x22051d,0x22051c,0x23051b,0x280027410b02,0x8d0075480d0c,0x960079490d0d,0x9c007a490d0e,0xaa007e4a0d10,0xba00864b0e12,0xc000874b0e13,0xc500874b0e14,0xcb00884b0e15,0xce00884c0e15,0xd300884c0e16,0xd9008f4b0f17,0xdf00904b0f18,0xe500904b0f19,0xeb00904b0f1a,0xe900904a0f1a,0xf200974a101b,0xf800984a101c,0xf6009749101c,0xfa009748101d,0x100009d46111e,0xfe009d45111e,0xfe00a040121f,0xfb009f3f121f,0xfc00a33e131f,0xf900a23d131f,0xef009e3c131e,0xec009d3b131e,0xe100993a131d,0xe5009e3a141d,0xe2009c39141d,0xda009939141c,0xd7009738141c,0xcf009338141b,0xcb009137141b,0xc3008d37141a]
  | 54 => #[0xb70086361419,0xba008a361519,0xb10085361518,0xa4007d351517,0x9b0077351516,0x920071351515,0x88006a351514,0x8a006d351614,0x800066351613,0x75005e351612,0x6a0055351611,0x5e004c351610,0x4b003d36160e,0x3c002f36160d,0x28001d36160c,0x23001a37170b,0x37170a,0x381709,0x391707,0x13500e65a1c1c,0x12300e4521e1b,0x11900e0511e1a,0x10e00da4f1e19,0x5a0056411f07,0x40003e401f05,0xb100a24c1d0d,0x440038341b0e,0x5b004b331b10,0xa0007e311a17,0xb8008f321a19,0xe400a835191d,0x10800ba41171e,0xf800b445161b,0xf300b346161a,0xee00b2471619,0xd200a6481515,0xcc00a3481514,0xc500a0481513,0xa9009148140f,0x690062451307,0x3d1201,0x381106,0x371107,0x31100d,0x30100e,0x2e1010,0x5500242c081a,0x5800282e0819,0x44001d310716,0x1600083b050b,0x1c000d3c050a,0x3f0203,0x3f0204,0x800003e0109,0x3d010a,0x3d010b,0x3c010c,0x3b000f,0x3a0010,0x390011,0x2f011b,0x2e011b,0x2d011c,0x2c011c]
  | 55 => #[0x2a021d,0x28021e,0x27021e,0x22051e,0x22061c,0x23061b,0x290028410c02,0x470044430c04,0x7e006d470d0a,0x98007d490e0d,0x9e007e490e0e,0xa600824a0e0f,0xac00834a0e10,0xc2008d4b0f13,0xc8008e4b0f14,0xcd008e4b0f15,0xd0008f4c0f15,0xd600904c0f16,0xe200964b1018,0xe800974b1019,0xee00974b101a,0xec00974a101a,0xf9009e49111c,0xff009e49111d,0xfd009e48111d,0x10300a446121e,0x10100a345121e,0xf200a43c141e,0xef00a23b141e,0xd2009838151b,0xce009537151b,0xc6009137151a,0xa70080351617,0x9e007a351616,0x940074351615,0x60004e351710,0x4e003f36170e,0x3e003236170d,0x2b002136170c,0x391807,0x520050441804,0x6a0066461906,0xb700a44d190e,0xdf00bf521a12,0x12a00df591b1b,0x14400e85b1c1e,0x13c00e9551d1e,0x13300e6541d1d,0x13100e5531d1d,0x12800e2521d1c,0xe300c1491e15,0xd900bb481e14,0xd200b6481e13,0xc800af471e12,0xbd00a7461e11,0xb3009f451e10,0xa00091441e0e,0x8a007f421f0c,0x960089431f0d,0x9e008f431f0e,0xa90098441f0f,0xb1009e441f10,0xd000b6471f13,0xd800ba471f14]
  | 56 => #[0x13c00ec541e1e,0x13e00ed551e1e,0x14000ee561e1e,0xf200ce531d14,0xe900c9521d13,0xe200c5521d12,0xe000c3511d12,0xd700be501d11,0x3e003c421c03,0x360036421c02,0x240024411c01,0x401c00,0x3f1c00,0x1c0014361b0b,0x35002b361b0c,0x27001e351b0c,0x3d0032351b0d,0x540046341b0f,0x620051341b10,0x680056331b11,0x750060331b12,0x900073321a15,0x9a007b321a16,0xa40082321a17,0xb2008c331a18,0xbc0092331a19,0xc50098331a1a,0xc9009b341a1a,0xdb00a435191c,0xe700ab36191d,0xea00ad37191d,0xf600b338191e,0xf800b539191e,0x11000bf40181f,0x11200c141181f,0x10a00bb42171e,0x10c00bc43171e,0x10700bb44171d,0x10900bc45171d,0x10100ba45171c,0x10300bc46171c,0xfa00b546161b,0xfc00b647161b,0xf500b447161a,0xf000b4481619,0xe900b1481618,0xeb00b3491618,0xe400b1491617,0xe200ad491517,0xdc00aa491516,0xd500a8491515,0xce00a5491514,0xc800a2491513,0xc1009f491512,0xba009c491511,0xb40099491510,0xac009349140f,0xa2008d48140e,0x9c008948140d,0x96008548140c,0x8c007e47140b,0x85007a47140a,0x7a0070461309,0x6f0067451308]
  | 57 => #[0x62005e451306,0x570053441305,0x401200,0x3a1204,0x361108,0x33110b,0x6e0031240a1f,0x6e0033260a1e,0x66002d28091d,0x6c003129091d,0x68002f2a091c,0x63002e2b091b,0x60002a2c081b,0x5c00292d081a,0x5f002c2f0819,0x530023300718,0x500023310717,0x4d0022320716,0x4a0022330715,0x470022340714,0x4f0027350714,0x450021350713,0x3a001a360612,0x39001a370611,0x430021380611,0x38001b380610,0x38001d39060f,0x38001e3a060e,0x2400103a050d,0x2700133b050c,0x2200133d0509,0x3d0408,0x3f0202,0x3e0206,0x3e0207,0x3d0109,0x3c010b,0x3b010c,0x3b010d,0x3b010e,0x3a000f,0x390010,0x380011,0x370012,0x360013,0x350014,0x340015,0x29011d,0x28011d,0x26011e,0x21031f,0x21041f,0x21041e,0x21041d,0x390a06,0x3d0a02,0x590052440c06,0x64005a450c07,0x740064460c09,0x840070470d0b,0x930076480d0d,0xa1007b490d0f,0xb0007e4a0d11,0xb200844a0e11]
  | 58 => #[0xb700854a0e12,0xbd00864a0e13,0xc300864a0e14,0xc800874a0e15,0xce00874a0e16,0xd7008f4a0f17,0xdd008f4a0f18,0xe300904a0f19,0xe0008f490f19,0xe6008f490f1a,0xf0009749101b,0xed009648101b,0xf4009748101c,0xf2009647101c,0xf8009647101d,0xf6009646101d,0xfc009c44111e,0xf8009d3e121f,0xf5009c3d121f,0xf3009b3c121f,0xf600a03c131f,0xf4009f3b131f,0xe9009b3a131e,0xe6009939131e,0xdb009538131d,0xd8009337131d,0xd4009437141c,0xd0009236141c,0xc8008e36141b,0xbc008835141a,0xb30083351419,0xb00080341419,0xb30084341519,0xa9007f341518,0xa00079341517,0x970073341516,0x8d006d341515,0x830066341514,0x78005e341513,0x700059341612,0x64004f341611,0x570045341610,0x51004135160f,0x42003435160e,0x30002435160d,0x381708,0x391706,0x3a1705,0x3d1801]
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
  k < 3761 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3744 : ∀ i : Fin 17, validPacked (3744+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3761) : validPacked i := by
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
  have hh := validCert_3744 ⟨i-3744,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨192,16,192,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1b001a001900180017001600150014001400130012001200110010000f000e,0x2800270026002500240024002300230022002200210020001f001e001d001c,0x2e002d002d002c002c002c002c002c002b002b002b002a002a002900290029,0x330032003200310031003000300030002f002f002f002e002e002e002e002e,0x3f003e003e003d003c003b003a003a00390038003700360035003400340033,0x4a004a00490048004700470046004500450044004400430042004200410040,0x5a0059005800570056005500540053005200510050004f004e004d004c004b,0x650064006400630062006100600060005f005e005d005d005c005b005a005a,0x7500740073007200710070006f006e006d006c006b006a0069006800670066,0x82008100800080007f007f007e007d007c007b007a00790078007700770076,0x8b008b008a008a008900890089008800870086008600850085008400840083,0x9100910090008f008f008e008e008e008d008d008d008d008c008c008c008b,0x9a009900990098009800970096009600950095009400930092009200920090,0xa600a500a400a300a200a100a0009f009f009e009e009d009c009c009b009b,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0xc500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b6,0xd100d100d000d000cf00ce00ce00cd00cc00cb00ca00ca00c900c800c700c6,0xdc00db00da00da00d900d900d800d800d700d600d600d500d400d300d300d2,0xe500e400e400e300e300e200e200e100e000df00df00df00de00dd00dd00dc,0xef00ee00ee00ed00ed00ec00ec00eb00ea00e900e800e700e700e600e600e5,0xf900f800f700f600f600f500f500f500f400f400f300f200f100f000f000ef,0x1060105010401030102010201010100010000ff00ff00fe00fd00fc00fb00fa,0x11501140113011201110110010f010e010d010c010b010a0109010801080107,0x12201210120011f011e011d011c011c011b011a011901190118011701160115,0x12f012f012e012d012c012b012a012901280127012601260125012401230123,0x13c013b013b013a013901390138013701360136013501340133013201310130,0x14201420142014201420141014101410140014001400140013f013e013d013d,0x148014801480147014701460146014501440144014301430142014201420142,0x15501540153015201510150014f014f014e014e014d014c014b014a014a0149,0x1610160015f015e015d015d015c015b015b015a015a01590158015801570156,0x16e016e016d016c016b016b016a016901680167016601650164016301630162,0x17b017a017a01790178017701760176017501740173017201710170016f016e,0x1880187018601850184018301830182018201810180017f017e017d017c017c,0x1970196019501940193019201910190018f018f018e018d018c018b018a0189,0x1a001a0019f019f019f019e019e019d019c019b019b019a019a019901990198,0x1a501a501a501a401a401a401a401a401a301a201a201a201a101a101a101a0,0x1b001af01ae01ad01ac01ab01ab01aa01a901a901a801a801a701a701a701a6,0x1be01bd01bc01bb01ba01b901b801b701b601b501b501b401b301b201b101b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf,0x1dd01dc01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf,0x1ea01e901e801e801e701e601e601e501e401e301e201e201e101e001df01de,0x1f501f401f301f301f201f201f101f001ef01ee01ee01ed01ed01ec01ec01eb,0x1fe01fe01fd01fd01fd01fc01fc01fb01fa01f901f901f801f801f701f601f6,0x2080208020802070207020602050205020402030202020202010201020001ff,0x2130212021102100210020f020f020e020d020d020c020c020b020b020a0209,0x21d021d021c021b021a021a0219021802180217021702160215021502140214,0x22c022b022a0229022802270226022502240223022202210220021f021e]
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

def localPhase1 : Phase := ⟨192,16,204,6⟩
def refs1 : Array ℕ := #[0x23a023902390238023702360235023402330232023102310230022f022e022d,0x248024702460245024402430242024102410240023f023f023e023d023c023b,0x2540253002702520251025102500250024f024f024e024d024c024b024a0249,0x25902580258002d002d002d002d002d02570257025702560256025502550255,0x25d00320032025c025c025b025b025b025a025a025a02590259025902590259,0x26902680268026702660265026402640263026202610260025f025e025e025d,0x26f026f026e026d026c026c026b026a026a0044004400430042004200410041,0x5a005900580057005600550054027802770276027502740273027202710270,0x28102800280027f027e027d027c027c027b027a0279005d005c005b005a005a,0x2910290028f028e028d028c028b028a02890288028702860285028402830282,0x82008100800080007f007f007e007e0294007b007b00780078029302930292,0x8b008b008a008a008900890089008800870086008600850085008400840083,0x9000900090008e008e008e008e008e008d008d008d008d008c008c008c008b,0x9a00990099029b029b029a0299029902980298029702960295029502950090,0xa600a500a400a300a200a100a0009f009f009e009e009d009c009c009b009b,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0xc500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b6,0xd100d100d000d000cf00ce00ce00cd00cc00cb00ca00ca00c900c800c700c6,0xdc00db00da00da00d900d900d800d800d700d700d700d500d400d300d300d2,0xe500e400e400e300e300e200e200e100e0029c029c029c00de00dd00dd00dc,0x29e00ee00ee00ed00ed00ec00ec00eb00ea00e900e9029d029d00e600e600e5,0x2a402a302a202a102a100f500f500f500f400f400f300f202a0029f029f029e,0x10601050104010302a702a702a602a502a500ff00ff00fe00fd00fc00fb00fb,0x2ae02ad02ac02ab01110110010f010e010d010c02aa02a902a8010801080107,0x12201210120011f011e02b202b102b102b0011a011901190118011702af02ae,0x2bb02bb02ba02b902b802b7012a01290128012702b602b602b502b402b30123,0x2c202c102c102c0013901390138013802bf02bf02be02bd02bc013201310130,0x143014301420142014201420142014202c302c302c30140013f013e013e013e,0x2c80148014802c702c702c602c602c502c40144014301430143014301430143,0x2d0015401530152015202cf02ce02ce02cd02cd014d02cc02cb02ca02ca02c9,0x1610160015f02d802d702d702d602d5015b015a015a02d402d302d302d202d1,0x2e1016e016d02e002df02df02de02dd02dc01670166016502db02da02da02d9,0x2ea017a017a017902e902e802e702e702e602e50173017302e402e302e202e1,0x2f102f001860185018402ef02ef02ee02ee01810180018002ed02ec02eb02eb,0x19701960195019402fa02f902f802f702f602f6018e018d02f502f402f302f2,0x2fc02fc02fb02fb019f019e019e019d019c019b019b019a019a019901990198,0x302030203020301030103000300030002ff02fe02fe02fe02fd02fd02fd02fc,0x30d030c030b030a030903080308030703060306030503050304030303030302,0x31a031a03190318031703160315031403130312031203110310030f030e030e,0x3290328032703260325032403230322032103210320031f031e031d031c031b,0x33703360336033503340333033203310330032f032e032d032c032b032a0329,0x3420342034103410340033f033f033e033e033d033c033c033b033a03390338,0x34e034d034c034b034a034a0349034803470347034703460345034403440343,0x358035703560356035603550355035403530352035103500350034f034e034e,0x3610361036103600360035f035e035e035d035c035b035b035a035a035a0359,0x36b036a036a0369036903680368036703660366036503650364036403630362,0x377037603750374037303730372037103710370036f036e036d036d036c036c,0x22d038503840383038203810380037f037e037d037c037b037a037903790378]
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

def localPhase2 : Phase := ⟨192,16,210,6⟩
def refs2 : Array ℕ := #[0x38c038b038b023802370236023502340233038a03890389038803870386022d,0x248039503940393039203910390024102410240023f023f023e038f038e038d,0x2540253025303980397039703960396024f024f024e024d024c024b024a0249,0x259025802580258025802580258025803990257025702560256025502550255,0x25d039c039c039b039b039a039a025b025a025a025a02590259025902590259,0x26902680268026702660265026402640263026202610260025f025e025e025d,0x26f026f026e026d026c026c026b026a026a03a003a0039f039e039e039d0041,0x3a1005900580057005600550054027802770276027502740273027202710270,0x28102800280027f027e027d027c027c027b027a0279027903a303a203a103a1,0x2910290028f028e028d028c028b028a02890288028702860285028402830282,0x82008100800080007f007f007e007e0294007b007b00780078029302930292,0x8b008b008a008a008900890089008800870086008600850085008400840083,0x9000900090008e008e008e008e008e008d008d008d008d008c008c008c008b,0x9a009900990098009800970096009600950298029702960295029502950090,0xa600a500a400a300a200a100a0009f009f009e009e009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a603a503a400ab00aa00a900a800a7,0x3ac03ab03aa00c200c100c000bf00be00bd00bc00bb00ba00b900b800b700b6,0x3b000d100d000d000cf00ce00ce00cd00cc00cb00ca00ca00c903af03ae03ad,0x3b603b500da00da00d900d900d800d800d700d700d703b403b303b203b203b1,0x3ba03b903b900e300e300e200e200e100e0029c029c029c03b803b703b703b6,0x29e03be03be03bd03bd03bc03bc00eb00ea00e900e9029d029d03bb03bb03ba,0x2a402a302a202a102a103c103c103c103c003c003bf00f202a0029f029f029e,0x3c903c803c7010302a702a702a602a502a503c603c603c503c403c303c200fb,0x2ae02ad02ac02ab03d103d003cf03ce03cd03cc02aa02a902a803cb03cb03ca,0x3db03da03d903d803d702b202b102b102b003d603d503d503d403d303d202ae,0x3e203e203e102b902b802b703e003df03de03dd03dc03dc02b502b402b302b3,0x3e902c102c102c003e803e803e703e703e603e602be02bd02bc03e503e403e3,0x143014301430143014301430143014302c302c302c302c303eb03ea03ea03ea,0x2c802c802c803ee03ee03ed03ed02c502c402c403ec03ec03ec03ec03ec0143,0x2d003f803f703f603f603f503f402ce02cd02cd03f303f203f103f003f003ef,0x40003ff03fe03fd03fc03fc02d602d502d503fb03fb03fa03f903f902d202d1,0x2e102e10409040804070407040602dd02dc04050404040304020401040102d9,0x2ea04130413041204110410040f02e702e602e5040e040e040d040c040b040a,0x2f102f0041d041c041b041a041a041902ee04180417041704160415041402eb,0x19701960195019402fa02f902f802f702f602f60423042204210420041f041e,0x428042802fb02fb02fb04270427042604250424019b019a019a019901990198,0x42c042c042c03010301030103010301042b042a042a02fe0429042904290428,0x43304320431030a0430042f042f042e042d042d03050305030403040304042c,0x43d043d043c043b0317043a0439043804370436043603110310043504340434,0x44704460445032603250324044404430442044204410440031e031d043f043e,0x451045004500335044f044e044d044c044b044a032e032d032c044904480447,0x4590459034103410340045804580457045704560455033c033b045404530452,0x34e034d034c034c045f045f045e045d045c0347034703460346045b045b045a,0x358035804640464046404630463035403530352035204620462046104600460,0x46a046a046a04690469035f035e035e046804670466046604650465035a0359,0x36b036a036a03690369046f046f046e046d046d046c0365036403640363046b,0x377037704760475047404740473037103710370037004720471047104700470,0x22d0385038403830382047c047b047a047904780477037b037a037903790378]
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

def localPhase3 : Phase := ⟨192,8,216,6⟩
def refs3 : Array ℕ := #[0x38c038b038b0483048204810480047f047e038a03890389038803870386047d,0x248024803940393048903910390048804870486048504850484038f038e038d,0x25502530253025303970397048e0396048d048c048c048b048b048a024a0249,0x2580258025802580258025802580258039903990399039903990490048f0255,0x39c04940494039b039a039a0493049304920491049104910491025802580258,0x49a04990498049704970264026404960262026202600260025e025e0495039c,0x26f04a3026e04a2026c04a104a0026a049f03a0049e049d039e049c039d049b,0x3a104aa04a904a804a704a604a50278027602760275027402730271027104a4,0x28102800280027f027e027d027c027c027b027a0279027903a303a203a103a1,0x2910290028f028e028d028c028b028a02890288028702860285028402830282,0x82008100800080007f007f007e007e0294007b007b00780078029302930292,0x8b008b008a008a008a00890089008800870086008600850085008400840083,0x9000900090008e008e008e008e008e04ab008d008d008d008d008c008c008c,0x4ad0099009900980098009700960096009504ac009300930092009200920090,0x4b000a500a400a300a200a100a0009f04af009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a503a503a404b504b404b304b204b1,0x4bc03ab03aa04bb04ba04b904b804b704b600bc00bb00ba00b900b800b700b6,0x3b003b004bf04bf04be04bd04bd00cc00cc00cb00ca00ca00c903af03ad03ad,0x3b603b503b504c204c104c104c004c000d700d700d703b303b303b203b203b1,0x3ba03b903b904c604c604c504c504c404c3029c029c029c03b803b703b703b6,0x4cb029e03be03bd03bd03bc03bc04ca04c904c804c804c704c703bb03bb03ba,0x4d404d304d204d104d104d003c103c104cf03c003bf04ce04cd04cc04cc04cb,0x3c903c803c704d804d704d704d604d504d503c603c603c503c403c403c203c2,0x4e204e104e004df04de03d003cf03ce03cd03cc04dd04dc04db04da04da04d9,0x4eb04ea03d904e903d704e804e704e604e504e404e303d503d403d303d204e2,0x3e204f603e104f504f404f304f204f104f103dd03dc04f004ef04ee04ed04ec,0x3e90500050004ff04fe04fe04fd03e703e603e604fc04fb04fa04f904f804f7,0x3ec03ec03ec03ec03ec01430143014305020502050205020145050103ea03ea,0x3ef0507050705060506050503ed03ed0504050405040504050303ec03ec03ec,0x50e050d050c050b03f603f503f503f4050a050a05090509050803f003f003ef,0x519051805170516051503fc05140513051305120512051103f903f90510050f,0x40a040a052305220521052104060520051f051e051d051c051b04010401051a,0x52b052a052a052905280410040f040f05270526052505250524040c040b040a,0x5370537053605360535053405330419053205310530052f052e052d052c052c,0x53d01950194019402f9053c02f7053b02f60423053a04210539041f0538041e,0x546054505440544054405430543054204240541054105400540053f053f053e,0x54b054b042c054a054a054a054a054a0549042a054805480548054705470546,0x5520432043105510551055005500550054f042d054e054e054d054d054d054c,0x55d055d043c043b055c055b055a055905580557043605560555055405530553,0x4470446044505670566056505640563056204420441044005610560055f055e,0x575057404500573057205710570056f056e044a056d056c056b056a05690568,0x4590459057e057e057d057c057c057b057a0456057904550578057705760576,0x58605850585058405830583045d045d045c05820582058105810580057f045a,0x58d058d058c058c058b058b058b058a05890588058805880587046005860586,0x59505940594059305930592059105910590059005900465058f058f058e058e,0x59f059e059e059d059c059b046e059a05990599059805980597059705970596,0x5a703770476047505a605a605a505a405a405a305a305a205a105a004700470,0x47d05af05ae05ad05ac047c047b047a04790479047705ab05aa05a905a905a8]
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

def localPhase4 : Phase := ⟨192,8,222,3⟩
def refs4 : Array ℕ := #[0x5b705b605b60483048204810480047f047e05b505b405b405b305b205b105b0,0x5bf05bf05be05bd05bc05bb039004880487048604850485048405ba05b905b8,0x48f05c305c305c305c20397048e0396048d048c048c048b048b048a05c105c0,0x5c405c405c405c405c4025802580258039903990399039903990490048f048f,0x39c04940494039b039a039a049304930492049104910491049105c405c405c4,0x49a049904980497049705c905c905c805c705c705c605c605c505c50495039c,0x5cc05cb05ca04a2026c04a104a0026a049f03a0049e049d039e049c039d049b,0x3a104aa04a904a804a704a604a505d305d205d205d105d005cf05ce05ce05cd,0x28102800280027f027e027d027c027c027b027a0279027903a303a203a103a1,0x2910290028f028e028d028c028b028a02890288028702860285028402830282,0x82008100800080007f007f007e007e0294007b007b00780078029302930292,0x8b008b008a008a008a00890089008800870086008600850085008400840083,0x9000900090008e008e008e008e008e04ab008d008d008d008d008c008c008c,0x4ad0099009900980098009700960096009504ac009300930295029502950090,0x4b000a500a400a300a200a100a0009f04af009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a503a503a404b504b404b304b204b1,0x4bc03ab03aa04bb04ba04b904b804b704b605d400bb00ba00b900b800b700b6,0x3b003b004bf04bf04be04bd04bd05d605d605d500ca00ca00c903af03ad03ad,0x3b603b503b504c204c104c104c004c005d700d700d703b303b303b203b203b1,0x3ba03b903b904c604c604c504c504c404c305d805d805d803b803b703b703b6,0x4cb04cb03be03bd03bd03bc03bc04ca04c904c804c804c704c705d903bb03ba,0x4d404d304d204d104d105db05da05da04cf03c003bf04ce04cd04cc04cc04cb,0x5de03c803c704d804d704d704d604d504d505dd05dd05dc03c403c403c203c2,0x4e204e104e004df04de04de05df03ce03cd03cc04dd04dc04db04da04da04d9,0x4eb04ea05e405e305e204e804e704e604e504e404e304e305e105e003d204e2,0x5ea05e905e804f504f404f304f204f104f105e705e605e504ef04ee04ed04ec,0x5ec0500050004ff04fe04fe04fd04fd05eb05eb04fc04fb04fa04f904f804f7,0x3ec03ec03ec03ec03ec03ec03ec03ec05020502050205020145050105010501,0x3ef05070507050605060505050503ed05040504050405040503050305030503,0x50e050d050c050b05f005ef05ef03f4050a050a05090509050805ee05ee05ed,0x5190518051705160515051505f405f3051305120512051105f205f205f1050f,0x40a040a052305220521052105f905f805f7051e051d051c051b05f605f605f5,0x5ff052a052a0529052805fe05fd05fd0527052605250525052405fc05fb05fa,0x5370537053605360535053406030602060105310530052f052e052d06000600,0x6070606060506050192060402f7053b02f60423053a04210539041f0538041e,0x5460546060d060d060d060c060c0542060b060a060a060906090608053f053e,0x54c054c0611061006100610054a054a05490549060f060f060f060e060e0546,0x5520618061706160616061506150550054f061406130613061206120612054c,0x55d055d062206210620061f061e061d055805570557061c061b061a06190619,0x568062e062d062c062b062a062906280562056206270626062506240623055e,0x575063a06390638063706360635056f056e06340633063206310630062f0568,0x6420642064106410640057c057c057b057b063f063e063d063c063b05760576,0x6490648064805840583058306470647064606450645064405810580057f0643,0x64f058d058c058c064e064e064e064d064c064b058805880587064a06490649,0x595059505950655065506540653065305900590059006520651065106500650,0x65b065a065a059d059c059b059b065906580658065706570656065605970596,0x5a706610660065f065e065e065d05a405a405a305a305a205a105a1065c065c,0x5b005af05ae05ad05ac0668066706660665066506640663066205a905a905a8]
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

def localPhase5 : Phase := ⟨192,8,225,3⟩
def refs5 : Array ℕ := #[0x5b705b605b6066b066a06690480047f047e05b505b405b405b305b205b105b0,0x5bf05bf05be05bd05bc05bb066e066d066c048604850485048405ba05b905b8,0x48f05c305c305c305c205c20670066f048d048c048c048b048b048a05c105c0,0x5c405c405c405c405c405c405c405c4039903990399039903990490048f048f,0x9104940494039b039a039a049304930492049104910491049105c405c405c4,0x49a049904980497049705c905c905c805c705c705c605c605c505c506710091,0x5cc05cb05ca06740673067204a0026a049f03a0049e049d039e049c039d049b,0x3a104aa04a904a804a704a604a505d305d205d205d105d005cf05ce05ce05cd,0x28102800280027f027e027d027c027c027b027a0279027903a303a203a103a1,0x2910290028f028e028d028c028b028a02890288028702860285028402830282,0x82008100800080007f007f007e007e0294007b007b00780078029302930292,0x8b008b008a008a008a00890089008800870086008600850085008400840083,0x9000900090008e008e008e008e008e04ab008d008d008d008d008c008c008c,0x4ad0099009900980098009700960096009504ac009300930092009200920090,0x4b006770676067500a200a100a0009f04af009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a503a503a404b504b404b304b204b1,0x4bc03ab03aa04bb04ba04b904b804b704b605d4067a0679067800b800b700b6,0x3b003b004bf04bf04be04bd04bd05d605d605d5067c067c067b03af03ad03ad,0x3b603b503b504c204c104c104c004c005d705d705d7067d03b303b203b203b1,0x68003b903b904c604c604c504c504c404c305d805d805d8067f067e067e03b6,0x4cb04cb06820681068103bc03bc04ca04c904c804c804c704c705d905d90680,0x4d404d304d204d104d105db05da05da06850684068304ce04cd04cc04cc04cb,0x5de068a0689068804d704d704d604d504d505dd05dd05dc06870687068603c2,0x68e04e104e004df04de04de05df068d068c068b04dd04dc04db04da04da04d9,0x4eb04ea05e405e305e206920691069004e504e404e304e305e105e0068f068e,0x5ea05e905e806980697069604f204f104f105e705e605e506950694069304ec,0x5ec069d069d069c04fe04fe04fd04fd05eb05eb069b069a069904f904f804f7,0x5030503050303ec03ec03ec03ec03ec069e069e069e05020145050105010501,0x5ed06a006a005060506050505050505069f069f050405040503050305030503,0x6a406a3050c050b05f005ef05ef06a206a106a105090509050805ee05ee05ed,0x6a906a806a705160515051505f405f305f306a606a6051105f205f205f106a5,0x5fa05fa06ad05220521052105f905f805f706ac06ab06aa051b05f605f605f5,0x5ff06b206b206b1052805fe05fd05fd06b006af06ae0525052405fc05fb05fa,0x5370537053605360535053406030602060106b506b406b3052e052d06000600,0x6b706060605060501920604019006b6018f0423053a04210539041f0538041e,0x6bc06bc060d060d060d060c060c06bb06ba06b9060a060906090608060806b8,0x6be06be06110610061006100610061006bd0549060f060f060f060e060e06bc,0x6c306c206c10616061606150615061506c006bf0613061306120612061206be,0x6c606c6062206210620061f061e061d06c506c406c4061c061b061a06190619,0x6cb06ca062d062c062b062a0629062806c906c906c8062606250624062306c7,0x6cf063a0639063806370636063506ce06cd06cc0633063206310630062f06cb,0x642064206410641064006d206d206d1057b063f063e063d063c063b06d006d0,0x6490648064806d606d506d5064706470646064506450644064406d406d30643,0x64f064f06d806d8064e064e064e064d064c064b064b064b06d7064a06490649,0x6da059505950655065506540653065306d906d906d906520651065106500650,0x65b065a065a06de06dd06dc059b0659065806580657065706560656065606db,0x5a706610660065f065e065e065d06e006e006df05a305a205a105a1065c065c,0x5b006e506e406e305ac0668066706660665066506640663066206e206e206e1]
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

def localPhase6 : Phase := ⟨200,8,216,6⟩
def refs6 : Array ℕ := #[0x38c06e8038b048306e704810480047f047e038a06e60389038803870386047d,0x24802480394039304890391039004880487048606ea0485048406e9038e038d,0x25502530253025303970397048e0396048d048c048c048b048b048a024b0249,0x258025802580258025802580258025803990399039903990399048f048f0255,0x39c039c039c039b039b039a039a049304920492049104910491025902590258,0x6ec0499049906eb04970265026404960263026202610260025f025e025e025d,0x26f026f026e026d026c04a1026b026a026a03a003a0039f039e039e039d049b,0x3a104aa04a904a804a704a604a5027802770276027502740273027202710270,0x6ed02800280027f027e027d027c027c027b027a0279027903a303a203a103a1,0x291029106f1028f06f0028c028c028a028a06ef0287028706ee028402830283,0x8306f80081008106f7007f06f6007e06f50294029406f406f406f306f306f2,0x8c008c008b008b008a008a008900890087008700870086008506f900840084,0x6fb06fb06fb06fa06fa06fa008e008e04ab04ab04ab008d008d008d008d008c,0x4ad009906fd0098009800960096009604ac04ac009300930092009206fc06fb,0x4b000a500a400a300a200a100a0009f04af009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a603a503a404b506fe04b304b204b1,0x4bc03ab03aa06ff04ba04b904b804b704b600bc00bb00ba00b900b800b700b6,0x70307030702070204be04bd070100cc00cc070000ca00ca00c903af03ad03ad,0x3b7070603b503b5070507050704070400d700d700d703b303b303b203b203b1,0x3bb03ba03ba03b903b904c604c604c5070800e000e000e0029c0707070703b7,0x70b029e029e070a070a03bd03bd03bc070904c904c904c804c8029d029d03bb,0x70f04d304d3070e070e04d004d004d004cf04cf070d03bf070c04cd04cd070b,0x3c803c803c704d804d704d704d604d5071103c603c603c503c403c407100710,0x4e204e104e004df04de03d0071403ce03cd03cc04dd04dc071304da04da0712,0x71504ea03d904e903d704e804e704e704e504e404e303d503d403d303d204e2,0x3e203e203e104f5071604f304f204f104f103dd03dc03dc04ef04ee04ed04ec,0x3e90500050004ff04fe04fe04fd03e703e603e604fc04fb04fa04f904f804f7,0x3ec03ec03ec03ec03ec01430143014305020502050205020145050103ea03ea,0x3ef03ef050707180506050603ee03ed0717050405040504050402c403ec03ec,0x50e050d050d050b03f6071c03f503f5071b050a071a0509050803f103f00719,0x519051905170516072103fc0720071f0513071e05120511071d03f905100510,0x40a040a052307260521052107250520051f051f051d0724051b072304010722,0x52b052a052a072807270410040f040f05270526052505250524040c040b040a,0x72c0537072b0536072a0534041a04190419072905300530052e052d04140414,0x19701960195019402fa02f902f802f7072d02f6042304220421041f041f041e,0x547054505450545054405440544054304250424042405410541072e053f053f,0x42c042c042c072f072f072f072f072f0549042a042a042a0548054805480547,0x55204320431055107310550055005500614042d054e054e0730073007300611,0x55d055d043c043b055c055b055a055905580557043605560555055405530553,0x4470446044505670566056505640563056204420441044005610560055f055e,0x575045004500573057205710570056f056e044a056d056c056b056a05690568,0x4590459057e07360735057c057c073404570456057904550578073305760732,0x46007390585058507380738045d045d045c045c045c07370737057f057f045a,0x58e058e058d058d04630463058b058b073a0589058905890588046104600460,0x73c046a046a04690469059305930592073b073b0590046604660465058f058f,0x740073f073f059d059d073e046e046e046d0599046c046c073d073d0597073c,0x66103770476047505a60474047307440744074307430742074105a004700470,0x47d05af05ae05ad05ac047c047b047a04790478047705ab074605a905a90745]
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

def localPhase7 : Phase := ⟨200,8,222,6⟩
def refs7 : Array ℕ := #[0x5b7074805b6048306e704810480047f047e05b5074705b405b305b205b1047d,0x5bf05bf05be05bd04890391039004880487048606ea04850484074905b905b8,0x48f05c305c305c305c20397048e0396048d048c048c048b048b048a048a05c0,0x5c405c405c40258025802580258025803990399039903990399048f048f048f,0x39c039c039c039b039b039a039a0493049204920491049104910491049105c4,0x6ec0499049906eb0497074c05c905c8074b05c7074a0260025f025e025e025d,0x26f026f026e026d026c04a1026b026a026a03a003a0039f039e039e039d049b,0x3a104aa04a904a804a704a604a505d3074d05d205d105d005cf027202710270,0x6ed02800280027f027e027d027c027c027b027a0279027903a303a203a103a1,0x291029106f1028f06f0028c028c028a028a06ef0287028706ee028402830283,0x8306f80081008106f7007f06f6007e06f50294029406f406f406f306f306f2,0x8c008c008b008b008a008a008900890087008700870086008506f900840084,0x74f074f074f074e074e06fa008e008e04ab04ab04ab008d008d008d008d008c,0x4ad009906fd0098009800960096009604ac04ac009300930092009206fc074f,0x4b0067706760675075207510750009f04af009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a603a503a404b506fe04b304b204b1,0x4bc03ab03aa06ff04ba04b904b804b704b605d4067a067906780754075300b6,0x70307030702070204be04bd070105d605d60755067c067c067b03af03ad03ad,0x3b7070603b503b5070507050704070405d705d705d7067d067d075603b203b1,0x5d90680068003b903b904c604c604c5070804c304c304c305d80757075703b7,0x70b04cb04cb075807580681068103bc070904c904c904c804c804c704c705d9,0x70f04d304d3070e070e05db05db05db06850685075903bf070c04cd04cd070b,0x68a068a06890688075b075b04d604d5071105dd05dd05dc06870687075a0710,0x68e04e104e004df04de04de075d068d068c068b075c04dc071304da04da0712,0x71504ea05e405e305e206920691069104e504e404e304e305e105e0068f068e,0x5ea05ea05e80698075e069604f204f104f105e705e605e606950694069304ec,0x5ec069d069d069c04fe04fe04fd04fd05eb05eb069b069a069904f904f804f7,0x5030503050303ec03ec03ec03ec03ec069e069e069e05020145050105010501,0x5ed05ed06a007180506050605060505075f069f069f069f0504050405030503,0x6a406a3050d050b05f0076205ef05ef076106a1071a05090508050805ee0760,0x6a906a906a70516072105150766076505f3076406a60511076305f205f105f1,0x5fa05fa06ad072605210521076a05f805f705f706ab0769051b076805f60767,0x5ff06b206b2076b072705fe05fd05fd06b006af06ae0525052405fc05fb05fa,0x72c0537072b0536072a0534053406020602076d06b406b4052e052d076c076c,0x53e076e060606050193019202f802f7072d02f6042304220421041f041f041e,0x547054605460546060d060d060d05430770060b060b060a060a076f053f053f,0x61106110611077107710771072f072f0549054905490549060f060f060f0547,0x552061806170616077306150615055006140614061306130772077207720611,0x55d055d062206210620061f061e061d055805570557061c061b061a06190619,0x568062e062d062c062b062a056405630562056206270626062506240623055e,0x575063906390638063706360635056f056e06340633063206310630062f0568,0x6420642064107760775057c057c07340734063f063e063d063c077405760732,0x64a077806480585073807380647064706460646064607770737057f057f0643,0x650058e058d058d058c058c064e064e077a064c0589058905880779064a064a,0x73c05960596077b077b065506550592073b073b059005900590065206510651,0x77f077e077e059d059d073e059b059b077d0658077c077c073d073d0597073c,0x66106610660065f065e0781078007440744074307430742074105a1065c065c,0x47d05af05ae05ad05ac06680667066606650782066405ab074605a905a90745]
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

def localPhase8 : Phase := ⟨208,16,192,12⟩
def refs8 : Array ℕ := #[0xd0785000c000b078400090008000800060005078300040003000200010000,0x1b001b001900180789001600150788001400130787001200110786000f000e,0x2800270026002500240024002300230022002200210020001f001e001d001c,0x2e002e002e078a078a078a078a078a002a002a002a002a002a002900290028,0x78d00330033078c078c078c00310031078b078b078b002f002f002f002f002e,0x79407930793079207920791003b003b07900790078f0037078e00350035078d,0x79e004a079d0048079c0047079b079a079a0799079907980797079707960795,0x5a005900580057005600560054005300520052005007a0079f004d004d004b,0x7a207a107a100630062006100600060005f005e005d005d005c005b005a005a,0x7ac07ac07ab07ab07aa07a9007007a807a807a707a6006b07a507a407a30067,0x8406f806f8008107b406f707b307b207b106f5007c07b006f407af07ae07ad,0x8c008c008c008b008b008a008a008a07b607b600870087008607b506f906f9,0x74f074f06fb074e074e06fa06fa06fa04ab04ab04ab04ab04ab008d008d008d,0x4ad009906fd0098009800960096009604ac04ac00930093009206fc06fc06fb,0xa600a500a400a300a200a100a0009f009f009e04ae009d009c009c009b009b,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x7b900c400c307b800c100c000bf00be00bd00bc00bb00ba07b700b800b700b6,0x7c007c007bf07bf07be07bd07bd00cc07bc070000ca07bb00c907ba00c600c6,0x7c907c807c807c807c707c707c607c607c507c407c407c307c307c207c207c1,0xe700e600e600e500e500e400e400e307cd07cc07cc07cb07cb07ca07c907c9,0x7d507d407d407d307d307d207d200ed07d107d007cf07ce07ce00e800e800e7,0x7de07dd07dd07dc07db07da07da07da07d907d907d807d807d707d607d607d5,0x1050105010407e707e607e607e507e407e407e307e307e207e107e107e007df,0x1150114011301120110011007eb010e010d010c010b07ea07e90108010807e8,0x12201210121011f011e011d07ed011c011b011a07ec01190118011701160115,0x12f012f012e012d012c012b012b0129012807f007ef01260125012407ee0123,0x13c013b013b013a013901390138013701360136013501340133013201310130,0x14201420142014201420141014101410140014001400140013f013e013d013d,0x7f40149014907f307f301470147014607f207f20144014407f107f101420142,0x7fd07fc015407fb07fa07f907f9015007f807f807f707f607f5014b014b07f4,0x1610161015f08050804080408030802080208010801080007ff07ff07fe0157,0x16e016e016d080a016b016b0809016901680168016608080164080708070806,0x80f080e080e01790178080d080c080c080b01740173017201710170016f016e,0x81b081b081a081a08190818081708160815081408130812017e08110810017c,0x1990824082401960823082308220822082108200820081f081e081d081d081c,0x1a101a101a101a001a001a0019f019f08270827019c019c019b082608250825,0x82a082a082a082908290829082908290828082801a301a301a301a201a201a2,0x1b001af01ae01ad01ac01ab082e01aa082d082d01a801a8082c082c082c082b,0x1be01bd01bc01bb01ba01b901b801b701b601b501b501b401b301b201b101b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf,0x83201dc083101db083001d901d701d701d6082f01d401d301d201d101d001cf,0x83b083a0839083908380837083701e50836083501e20834083301e001de01de,0x84508440844084408430842084108410840083f083f083e083e083d083d083c,0x2000200020001ff01fe01fe01fd084a08490848084801fa01fa084708460846,0x8520851085108500850084f084f084e084d084c0204020402040203084b084b,0x85c085b085a0859085908580858085808570856085508550854085408530852,0x866086608650864021a086308620861086108600860085f085e085e085d085d,0x22c022b022a02280228086a02260224022402230869022108680867021e]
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

def localPhase9 : Phase := ⟨208,16,204,12⟩
def refs9 : Array ℕ := #[0x23a086d02390238086c02360235023502330232086b02310230022f022e022d,0x872087202460245087102430242087002410240086f023f0011086e023c023b,0x280027002702520251025102500250024f024f024e024d024c024b001d001c,0x2e002e002e002e002e002e002e002e02560256025602560256025502550028,0x78d00330033087408740874025c025c087308730873025a025a025a025a002e,0x87a08790879087808780877026502650876087608750037078e00350035078d,0x87c026f087b0048079c0047079b079a079a0799079907980797079707960796,0x5a0059005800570056005600540278027702770275087e087d027202720270,0x7a207a107a100630062006100600060005f005e005d005d005c005b005a005a,0x881088106f107ab07aa0880007007a8087f07a707a6006b07a507a407a30067,0x8406f806f8008107b406f707b306f606f506f50294088406f4088306f30882,0x885008c008c008b008b008a008a008a07b607b600870087008607b506f906f9,0x74f074f074f074e074e074e074e074e08870887088704ab08870886008d0886,0x4ad009906fd0098009800960096009604ac04ac00930093009206fc06fc074f,0x4b000a500a400a300a200a100a0009f009f009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a603a503a404b506fe04b304b20888,0x4bc03ab03aa06ff04ba04b904b804b704b600bc00bb00ba07b700b800b700b6,0x703070307020702088a07bd07bd00cc07bc070000ca07bb00c9088903ad03ad,0x707070607060706088e07c707c607c607c507c507c5088d088d088c088c088b,0x29d03bb03bb03ba03ba03b900e400e307cd0890089000e000e0088f07070707,0x8930892089208910891070a070a03bd07d107d007d000ea00ea00e900e9029d,0x89b089a089a0899089808970897089708960896070d07d80895089408940893,0x3c803c803c708a308a208a208a108a008a0089f089f089e089d089d089c089c,0x4e202ad02ac02ab03d003d0071403ce03cd03cc02aa08a608a503cb03cb08a4,0x3db03da03da03d803d704e808a802b102b003d608a703d503d403d303d204e2,0x3e203e203e102b902b802b702b703df03de08ab08aa03dc02b502b408a902b3,0x3e902c102c102c003e803e803e703e703e603e602be02bd02bc03e503e403e3,0x143014301430143014301430143014302c302c302c302c303eb03ea03ea03ea,0x8ae02c902c908ad08ad03ee03ee02c608ac08ac02c402c402c402c403ec0143,0x8b508b403f808b308b2071c071c02cf08b108b108b003f308af03f103f10719,0x400040003fe08bb08ba08ba0720071f08b908b808b808b7071d071d08b602d2,0x2e102e1040908be04070407072502dd02dc02dc040408bd04020723072308bc,0x8c408c308c30412041108c208c108c008bf02e5040e040e040d040c040b040a,0x8cf08cf08ce08ce08cd08cc08cb08ca08c908c808c708c7041608c608c50414,0x19908240824019608d508d508d408d408d3072d072d08d208d208d108d108d0,0x2fd02fd02fd02fc01a001a0019f019f08270827019c019c019b082608250825,0x8da08da08da08d908d908d908d908d908d808d802ff02ff08d708d608d608d6,0x30d030c030b030a030903080307030708dd08dd0305030508dc08db08db08da,0x31a031a03190318031703160315031403130312031203110310030f030e030e,0x329032803270326032508e003230322032103210320031f08df08de031c031b,0x8e4033608e3033508e2033303310331033008e1032e032d032c032b032a0329,0x8ec08ec08eb08eb08ea08e908e9033e08e808e7033c08e608e5033a03380338,0x8f708f608f608f508f408f308f208f208f108f108f108f008ef08ee08ee08ed,0x35a0201020108fd035703570356035608fc08fb08fa08f908f908f808f708f7,0x903090209020901090109000900036008ff08fe035d035d035d035c035b035b,0x90c090b090b090a090a09090909090909080907090609060905090509040903,0x9170917091609150373091409130912091209110910090f090e090e090d090d,0x22d03850384038303810381091b037f037d037d037c091a037a091908680918]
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

def localPhase10 : Phase := ⟨208,16,216,6⟩
def refs10 : Array ℕ := #[0x38c06e8038b048306e7048104800480047e038a06e60389038803870386047d,0x24802480394039304890391039004880487048606ea0485048406e9038e038d,0x2540253025303980397039703960396048c048c091d048b091c048a024a0249,0x2590259025902590259025902590259091e091e091e091e091e048f048f0254,0x921025d025d092009200920039b039b091f091f091f04920492025a025a0259,0x925092409240923092308770265026508760876087502610922025f025f0921,0x87c026f087b026d092c026c092b092a092a0929092909280927092709260926,0x3a104aa04a904a804a704a704a50278027702770275087e087d027202720270,0x6ed092d092d027f027e027d027c027c027b027a0279027903a303a203a103a1,0x881088106f106f106f00880028c087f087f06ef0930028706ee092f092e0283,0x8406f806f8008107b406f707b306f606f506f50294088406f4088306f30882,0x8c008c008c008b008b008a008a008a07b607b600870087008607b506f906f9,0x6fb06fb06fb06fa06fa06fa06fa06fa04ab04ab04ab04ab04ab008d008d008d,0x4ad009906fd0098009800960096009604ac04ac00930093009206fc06fc06fb,0x4b000a500a400a300a200a100a0009f009f009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a803a703a603a503a404b506fe04b304b20888,0x4bc03ab03aa06ff04ba04b904b804b704b600bc00bb00ba07b700b800b700b6,0x703070307020702088a0701070100cc07bc070000ca07bb00c9088903ad03ad,0x707070607060706088e088e0704070407c507c507c5088d088d088c088c088b,0x29d03bb03bb03ba03ba03b903b904c609310890089000e000e0088f07070707,0x9330892089208910891070a070a03bd09320709070904c904c900e900e9029d,0x70f093609360935070e08970897089708960896070d070d0934070c070c0933,0x3c803c803c708a308a208a2093707110711089f089f089e089d089d089c089c,0x4e204e104e004df04de03d0071403ce03cd03cc04dd0938071304da04da0712,0x71504ea03da03d803d704e8093a04e704e504e4093903d503d403d303d204e2,0x3e203e203e104f5071604f304f3093c04f108ab08aa03dc04ef04ee093b04ed,0x3e90500050004ff04fe04fe04fd03e703e603e604fc04fb04fa04f904f804f7,0x3ec03ec03ec03ec03ec01430143014305020502050205020145050103ea03ea,0x71903ef03ef07180718050603ee03ed0717071705040504050402c403ec03ec,0x940093f050d093e08b2071c071c03f5071b071b071a0509093d03f103f10719,0x519051905170942072108ba0720071f071f071e071e0941071d071d08b60510,0x40a040a052307260521052107250520051f051f051d0724051b072307230722,0x8c4094409440728072708c208c108c109430526052505250524040c040b040a,0x94d094d094c094c094b094a08cb08ca09490948094709470946094508c50414,0x19908240824019608d508d508d408d408d3072d072d08d208d208d108d108d0,0x548042904290428042804280545054509500950042504250424094f094e094e,0x954095409540953095309530953095309520951042b042b042b042a042a042a,0x55204320431055107310550095a095a09590958095709570956095609560955,0x55d055d043c043b055c055b055a055905580557043605560555055405530553,0x4470446044505670566056505640563056204420441044005610560055f055e,0x95e0450095d0573095c0571056f056f056e095b056d056c056b056a05690568,0x96609660965096509640963096307340962096104550960095f073307320732,0x96f096e096e096e096d096c096b096b096a096a096a09690969096809680967,0x46504650465058f0358035804640464097209710971073a073a0970096f096f,0x979097809780977097709760976046909750974097304680468046704660466,0x98309820982098109810980097f097f097e097d097c097c097b097b097a0979,0x98f098e098d098c0474098b098a098909890988098809870986098509840984,0x47d05af05ae05ad0668047c0992047a04780478047709910746099009900745]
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

def localPhase11 : Phase := ⟨208,8,222,6⟩
def refs11 : Array ℕ := #[0x993074805b6048306e7048104800480047e05b5074705b405b305b205b1047d,0x5bf05bf05be05be04890391039104880487099406ea04850484074905b905b8,0x48f05c305c305c305c20397048e0396048d048c048c048b048b048a048a05c0,0x49105c405c40258025802580258025803990399039903990399048f048f048f,0x25d025d039c0920039b039b039a039a091f0492049204920491049104910491,0x6ec0924049906eb06eb074c074c05c90995074b074a0261025f025f025e025d,0x87c026f087b026d026c026c026b092a026a092903a0039f0927039e0926039d,0x3a104aa04a904a804a704a704a505d3074d05d205d1099605cf027202710270,0x6ed092d092d027f027e027d027c027c027b027a0279027903a303a203a103a1,0x881088106f106f106f00880028c087f028a06ef0930028706ee092f092e0283,0x84099806f8008107b406f707b306f6099706f50294088406f4088306f30882,0x8d008c008c008c008b008b008a008a07b607b600870087008607b506f906f9,0x74f074f074f074e074e06fa06fa06fa0999099904ab04ab04ab04ab008d008d,0x4ad009906fd0098099c00960096099b04ac04ac0093099a06fc06fc06fc074f,0x4b0067706760675075207510750009f04af009e04ae009d009c099e009b099d,0xb600b500b400b300b203a903a803a703a603a503a404b506fe04b304b204b1,0x4bc03aa03aa06ff04ba04b904b804b704b605d4067a0679099f0754075300b6,0x7030703070209a3088a0701070105d609a20755067c09a1067b088903ad09a0,0x70709a707060706088e07050704070409a609a609a609a509a509a4088c088b,0x4c705d905d903ba03ba03b903b904c6093107080708070804c309a807570707,0x933070b070b09a909a90758075803bd09320709070904c904c904c804c804c7,0x70f093609360935070e09ab09ab09ab09aa09aa0759070d0934070c070c0933,0x68a068a068909b109b009b009370711071109af09af09ae09ad09ad09ac0710,0x68e04e104e004df04de04de075d068d068c068b075c0938071304da09b20712,0x71504ea05e409b305e206920691069104e504e404e304e305e105e0068f068e,0x5ea05ea05e80698075e069604f2093c04f105e705e605e606950694069304ed,0x5ec069d069d069c04fe04fe04fd04fd05eb05eb069b069a069904f904f804f7,0x5030503050303ec03ec03ec03ec03ec069e069e069e05020145050105010501,0x76005ed05ed07180718050605060506075f075f075f069f0504050405040504,0x9b509b4050d093e050b0762076205ef07610761071a071a093d050805080760,0x9b806a906a7094207210721076609b707650764076409410763076309b605f1,0x5fa05fa06ad072605210521076a05f805f705f706ab0769051b076807680767,0x9bb06b206b2076b072709ba09b905fd06b006af06ae0525052405fc05fb05fa,0x94d072c072b072b072a09be09be09bd09bd076d09bc06b409460945076c076c,0x53f09c0076e06060823019302f802f8072d072d02f6042204220420042009bf,0x54805470547054605460546060d054407700770060b060b060a09c1072e072e,0x61106110611077107710771072f072f09c209c20549054905490549060f0548,0x552061806170616077306150615095a0614061409c309c30772077207720611,0x55d055d062206210620061f061e061d055805570557061c061b061a06190619,0x568062e062d062c062b062a056405630562056206270626062506240623055e,0x5750639063906380637063606ce056f056e06340633063206310630062f0568,0x9c509c50776077607750963096307340734063f063d063d09c4077405760732,0x779077807780739096c073809c909c909c809c809c809c709690968096809c6,0x651058f058e058e058e058d058c058c09cb077a073a0589058909ca07790779,0x73c073c073c09cc09cc077b077b059309740973073b073b0590059005900652,0x9d209d1077e09d009d00980073e073e09cf077d09ce09ce097a097a073d09cd,0x661066109d509d4078107810780074407440743074307420741074109d309d3,0x47d05af05ae05ad05ac0668066706660665078206640991074605a909900745]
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

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 6 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨216,8,222,6⟩
def refs12 : Array ℕ := #[0x993074805b609d606e7048104800480047e05b5074705b405b305b205b1047d,0x9d805bf05be05be04890391039104880487099406ea048509d7074905b905b8,0x48f05c305c305c305c20397048e0396048d048c048c048b048b048a048a05c0,0x4910491049102580258025802580258039903990399091e091e048f048f048f,0x921025d025d09200920039b039b039a091f091f049204920492049104910491,0x925092409240923092309da074c074c0995074b09d902610922025f025f0921,0x87c026f087b026d092c026c092b092a092a0929092909280927092709260926,0x3a104aa04a904a804a704a704a505d3074d074d05d1099609db027202720270,0x6ed092d092d09dd09dc027d027c027c027b027a0279027903a303a203a103a1,0x9e2088109e106f109e008800880087f087f09df0930093009de092f092e092e,0x6f90998099806f809e307b407b307b30997099706f508840884088308830882,0x8d008d008d008c008c008b008b008b09e507b607b607b6008709e407b506f9,0x9e809e809e809e709e709e606fa06fa099909990999099904ab04ab04ab04ab,0x4ad06fd06fd0098099c0096099b099b04ac04ac099a099a06fc06fc06fc074f,0x4b0067706760675075207510750009f04af009e04ae09e9009c099e009b099d,0xb600b500b400b300b203a903a803a703a603a503a404b506fe04b304b204b1,0x4bc03aa03aa06ff04ba04b904b704b704b609ea067a0679099f0754075300b6,0x9ec09ec09a309a3088a070109eb09a209a2075509a109a1067b088903ad09a0,0x88f09a709a709a7088e088e09f109f109f009f009f009ef09ef09a409ee09ed,0x4c804c704c703bb03bb03ba03ba03b909f3093109310708070809f209a8088f,0x9f60933093309f509f509a909a9070a09f4093209320709070904c904c904c8,0x9fd09fc09fc0935093509fb09fb09ab09fa09fa09f909f809f70934093409f6,0x68a0a0009ff09b109b009b009370711071109fe09fe09ae09ad09ad09ac089c,0x68e04e104e004df04de04de075d068d068b068b075c0938071309b209b20712,0x71504ea04ea09b305e206920691069104e504e4093904e305e105e0068f068e,0x5ea05ea05e80698075e069604f3093c04f105e70a0205e6069506940a0104ed,0x5ec069d069d069c04fe04fe04fd04fd05eb05eb069b069a069904f904f804f7,0x5040504050303ec03ec03ec03ec03ec069e069e069e05020145050105010501,0x760076005ed0a0407180718071805060a03075f075f075f0717050405040504,0x9b50a0a093f093e093e0a09076207620a0807610a07071a0a06093d093d0a05,0x9b806a90a1109420a1007210a0f09b707650a0e07640a0d0a0c07630a0b09b6,0x5fa05fa06ad07260a150521076a0a1405f705f70a1307690a12076807680767,0x9bb0a170a17076b072709ba09b909b90a1606af06ae0525052405fc05fb05fa,0x94d094d094c094c094b094a09be0a1a09bd0a1909bc09bc094609450a18076c,0x72e09c009c0076e0823082308d408d408d3072d072d08d208d208d1042008d0,0x54805480548054705470546054605450a1c0a1c07700770060b0a1b094e072e,0x955095509550a1d0a1d0a1d09530953095209c209c209c2054905490549042a,0x552061806170616077306150a1f095a0614095909c309c3077207720a1e0955,0x55d055d062206210620061f061e061d055805570557061c061b061a06190619,0x568062e062d062c062b062a056405630562056206270626062506240623055e,0x95e0639063906380a20063606ce056f056e06340633063206310630062f0568,0x9c509c507760a240a230963096307340a220a21063d063d09c4077407320732,0x7790a270a27096e096c096c0a260a260a2509c809c809c709690968096809c6,0x5900465058f058f058e058e058e058d0a2809cb0971073a073a09ca09ca09ca,0x9cd09cd09cd0a290a2909cc09cc04690975097409740973073b073b05900590,0x9d209d109d1098109810a2c098009800a2b09cf0a2a0a2a097b097b097a0979,0x98f098f09d509d407810a2f0a2e09890989098809880987098609860a2d0a2d,0x47d05af05ae05ad05ac06680a30066607820782066409910746099009900745]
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

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 6 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨224,32,192,12⟩
def refs13 : Array ℕ := #[0xd0785000c000b078400090008000800060005078300040003000200010000,0x1b001a001900180017001600150788001400130787001200110786000f000e,0xa3502520a340a340a330a330a320a32002100210021001f001f001d001d0a31,0x78b078b078b0a380a380a380a380a380a370a370a360a370a360a350a350a35,0xa3f0a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3a0a3a0a3a0a390a390a390a39,0xa4e0a4d0a4c0a4b0a4a0a490a480a470a460a450a440a430a420a410a410a40,0xa5b0a5b0a5a0a590a580a570a560a550a550a540a540a530a520a510a500a4f,0x5a005900580057005600560a630a620a6100520a600a5f0a5e0a5d0a5d0a5c,0xa690a6807a10a670a660a650a640060005f005e005d005d005c005b005a005a,0xa720a720a710a710a700a6f07a90a6e0a6e0a6d0a6c07a60a6b0a6a07a307a3,0x6f90a7b0998099809e309e30a7a0a790a7809970a770a760a750a7407af0a73,0x8d008d008d008c008c008b008b008b09e509e507b607b6008709e407b507b5,0x74f074f06fb074e074e06fa06fa06fa099909990999099904ab04ab04ab008d,0x9a0099009900980098009700960096009504ac00930093009206fc06fc06fb,0xa600a60a8100a30a8000a200a00a7f009f0a7e009e009d0a7d009c0a7c009b,0xb600b500b40a8600b200b100b00a8500ae00ad0a840a8300aa0a8200a900a7,0x7b900c300c307b800c100c000be00be00bd00bc00bb00ba07b700b800b700b6,0xa8c0a8c0a8b0a8b07be0a8a0a8a07bc07bc0a8907bb07bb0a8807ba00c60a87,0x7ca0a950a950a940a930a930a920a920a910a900a900a8f0a8f0a8e0a8e0a8d,0x7ce00e800e800e700e700e600e600e50a990a980a980a970a970a960a960a96,0xaa10aa00aa00a9f0a9f0a9e0a9e07d30a9d0a9c0a9b0a9a0a9a07cf07cf07ce,0xaaa0aa90aa90aa80aa80aa70aa60aa60aa50aa40aa30aa30aa20aa20aa20aa1,0xab40ab40ab307e707e60ab20ab10ab00ab00aaf0aaf0aae0aad0aad0aac0aab,0x1150114011301120110011007eb010e010c010c0ab607ea07e90ab50ab507e8,0xabe0abd01210abc0abb0aba07ed011c0ab90ab807ec011901180ab701160115,0x12f012f012e012d012c012b012b0129012807f007ef01260ac00abf07ee07ee,0x13c013b013b013a013901390138013701360136013501340133013201310130,0x14201420142014201420141014101410140014001400140013f013e013d013d,0x7f407f401490ac107f307f30147014707f207f207f207f207f107f107f107f1,0xacb0aca07fc0ac90ac80ac70ac707f90ac60ac60ac50ac40ac307f507f50ac2,0xad50ad50ad40ad30ad20ad20ad10ad00ad00acf0acf0ace0acd0acd0acc07fe,0x16e016e016d080a0adc016b08090adb0ada01680ad908080ad80ad708070ad6,0xae60ae50ae50ae40ae30ae20ae10ae1080b0ae00adf0ade0add016d016e016e,0xaf40af40af30af20af10af00af00aef0aee0aed0aec0aeb0aea0ae90ae80ae7,0xb020b010b000aff0afe0afd0afc0afc0afb0afb0afa0af90af80af70af60af5,0x82808280828082801a301a301a301a20b070b060b060b050b050b040b030b03,0xb0c0b0c0b0c0b0a0b0b0b0a0b0a0b0a0b090b090b090b090b080b080b080b08,0x1b001af01ae01ad01ac01ab082e01aa082d082d0b0f0b0f082c0b0e0b0e0b0d,0x1be01bd01bc01bb01ba01b901b801b701b601b501b501b401b301b201b101b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf,0xb14083108310b1308300b1201d70b1101d6082f01d401d30b1001d101d001cf,0xb200b1f0b1e0b1e0b1d0b1c0b1c0b1b0b1a0b190b180b180b170b160b150b15,0xb2c0b2b0b2a0b2a0b290b280b270b270b260b250b240b230b230b220b220b21,0xb360b350b350b340b330b33084b0b320b310b300b300b2f0b2f0b2e0b2e0b2d,0xb3f0b3f0b3f0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b3a0b390b390b380b370b36,0xb4b0b4a0b490b480b480b470b470b460b450b450b440b430b420b420b410b40,0xb570b570b560b550b540b530b520b510b510b500b500b4f0b4e0b4e0b4d0b4c,0x22c0b61022a02280b60086a0b5f02240b5e0b5d0b5c0b5b0b5a0b590b58]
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

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 6 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨224,16,204,12⟩
def refs14 : Array ℕ := #[0xb63086d02390b62086c02360235023502330232086b02310230022f022e022d,0x872087202460246087102430243087002410b65086f023f0b64086e023c023b,0x280027025202520251025102500250024f024f024e024d024d024b001e001c,0x2f002f002f002e002e002e002e002e02560256025602560256025402540028,0xb69078d078d0b680b670b67087408740b660b660b66087308730873025a002f,0xb720b710b700b6f0b6f0b6e0b6e08770b6d0b6d0b6c0b6b0b6a0b6a078e0b69,0xb7b087c0b7a0b790a57079c0b780b770b770b760b760b750a510b740b730b73,0x5a005900580057005600560a630b7f027702770b7e087e087d0b7d02720b7c,0xa690a6807a10a670a660a650a640060005f005e005d005d005c005b005a005a,0x9e209e209e10a710a700b810a6f0a6e0b800a6d0a6c07a60a6b0a6a07a307a3,0x7b50a7b0998099809e309e30a7a0a7a0b84099709970a750a750b8308830b82,0x887008d008d008d008c008c008b008b0b8509e509e507b607b609e409e407b5,0x9e809e809e809e709e709e709e709e70b860b860b8609990b86088704ab0887,0x4ad009906fd0098099c00960096099b04ac04ac099a099a06fc06fc06fc09e8,0x4b000a50a8100a300a200a100a0009f009f009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a80b8803a603a503a40b8706fe04b304b20888,0x4bc03aa03aa06ff0b8a04b904b704b704b60b8900bb00ba07b700b800b700b6,0x9ec09ec09a309a30b8b0a8a0a8a07bc07bc0a8907bb07bb0a88088909a009a0,0xb900b8f0b8f0b8f0b8e0a930a920a920b8d0a910a910b8c0b8c09ee09ee09ed,0xea00e900e9029d029d03bb00e600e50a990b920b9207cd07cd0b910b900b90,0xb960b950b950b940b940b930b9308910a9d0a9c0a9c07d107d107d007d000ea,0xb9e0b9d0b9d0b9c0b9c0b9b0b9a0b9a0b990b990b980aa30b970b970b970b96,0xba70ba70ba608a30ba50ba50ba40ba30ba30ba20ba20ba10ba00ba00b9f0b9f,0x4e202ad02ac02ab03d003d0071403ce03cc03cc0ba908a608a50ba80ba808a4,0x3db0bac03da03d803d70bab08a802b102b003d608a703d503d40baa03d204e2,0x3e203e203e102b902b802b702b703df03de08ab08aa03dc0bae0bad08a902b3,0x3e902c102c102c003e803e803e703e703e603e602be02bd02bc03e503e403e3,0x144014401430143014301430143014302c302c302c302c303eb03ea03ea03ea,0xbb108ae08ae0bb00bb008ad08ad02c70baf0baf08ac08ac08ac08ac02c40144,0xbbc0bbb0bbb0bba08b30bb90bb80bb70bb60bb50bb40bb40bb30bb308af0bb2,0xbc80bc80bc70bc60bc50bc50bc40bc30bc20bc10bc10bc00bbf0bbf0bbe0bbd,0x2e102e1040908be0adf040707250bce0bcd02dc0bcc08bd0bcb0bca07230bc9,0xbd30bd208c30bd10bd008c208c108c008bf0bcf0a150a150726040c040b040a,0xbe00bdf0bde0bdd0bdc0bdb08cc0bda0bd90bd80bd70bd70bd60bd50bd408c5,0x8260aff0beb0beb0bea0be90be80be70be60be508d30be40be30be20be20be1,0x8d708d608d608d601a101a101a101a00b050bec0bec082708270b020b020826,0xbf00bf00bf00bef0bef0bef0bef0bef0bee0bee08d808d80bed0bed08d708d7,0x30d030c030b030a030903080307030708dd08dd0bf20bf208dc08db0bf10bf0,0x31a031a03190318031703160315031403130312031203110310030f030e030e,0x329032803270326032508e003230322032103210320031f08df08de031c031b,0x8e4033608e3033508e2033303310331033008e1032e032d0bf3032b032a0329,0xbfc0bfb0bfa0bfa0bf90bf80bf808e808e80bf708e608e60bf60bf503380bf4,0x8f80c060c060c050c040c040c030c020c010c010c010c000bff0bfe0bfe0bfd,0x35d02030202020202010201020108fd0c0b0c0a0c090c080c080c070c070c07,0xc100c100c100c0f0c0f0c0e0c0e09010c0d0c0c0c0c08ff08ff08fe035d035d,0xc1a0c190c190c180c180c170c170c170c160c160c150c140c130c130c120c11,0x9170c240c230c22091409140c210c200c200c1f0c1e0c1d0c1c0c1c0c1b0c1b,0x22d03850384038303810381091b037f037d037d0c27091a0c2609190b5a0c25]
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

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 6 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

def localPhase15 : Phase := ⟨240,16,204,12⟩
def refs15 : Array ℕ := #[0xb63086d086d0b62086c02360c29023502330c28086b02310230022f022e022d,0x87208720246024608710c2a0243087008700b65086f086f0b64086e023c023c,0x2802520252025202510c2b02500250024f024f024e024d024d024b001e001c,0x78b078b002f002f002f002f002f002f0c2c0c2c0c2c0c2c0c2c025402540028,0xa3f0a3f0b690c2e0b680b680b670b670c2d0c2d0c2d0b660b660b660873078b,0xc370c360b710c350c340c330c320b6e0c310c300c2f0a430a410a410b6a0a40,0xb7b0b7b0c390a590a580a570a560a550a550a540a540a530a520a510a500c38,0x5a005900580057005600560a630b7f0a6402770b7e0c3c0c3b0b7d0b7d0c3a,0xc3a0a680a680c3b0a660a650a640a640b7f0a630056005d005c005b005a005a,0xc490c480c470c460c450c440c430c420c410c400c3f0a6c0c3e0c390c3d0c3d,0x9e40c520c520a7b0c510c500c4f0c4f0c4e0c4e0b840c4d0c4c0c4b0c4b0c4a,0xb86099904ab04ab008d008d008d008c0c540c540b850b8509e50c530c530c53,0x9e809e809e809e70c5709e70c5709e70c550c550c550c560c550c5509990b86,0x4ad06fd06fd0098099c0096099b099b04ac0c59099a099a0c580c580c5809e8,0x4b000a50a8100a300a200a200a0009f009f009e04ae009d009c009c009b099d,0xb600b500b400b300b203a903a80b8803a603a503a40b8706fe04b304b30888,0xc5c03aa0c5b06ff0b8a04b904b70c5a04b60b8900bb00ba07b700b800b700b6,0xc660c660c650c640c630c620c620c610c610c600c5f0c5f0a880c5e09a00c5d,0xb910c700c700c6f0c6e0c6d0c6c0c6b0c6a0c6a0c6a0c690c690c680c680c67,0x7d107d007d000ea00ea00e900e800e70c740c730c730a990a990c720c710c71,0xc7a0c790c790c780c780c770c770b940c760c760c750a9d0a9d0a9c0a9c07d1,0xc840c830c830c820c810c800c800c800c7f0c7f0c7e0c7d0c7c0c7c0c7b0c7a,0xba70c8e0c8d0c8c0ba50c8b0c8a0c890c890c880c880c870c860c860c850c85,0x4e202ad02ac02ab03d003d007140c9303cc0c920ba908a60c910ba80c900c8f,0xc960bac03da03d80c950bab08a802b102b00c9408a703d503d40baa03d204e2,0x3e203e203e102b902b802b702b703df03de08ab08aa03dc0bae0bad08a908a9,0x3e902c102c102c003e803e803e703e703e603e602be02bd02bc03e503e403e3,0x7f207f201440144014401440143014302c302c302c302c303eb03ea03ea03ea,0xc9a0c9a0bb10c990c990c990bb00c980c970c970baf0baf0baf0baf08ac07f2,0xca40ca30ca30ca20bba0ca10bb90ca00c9f0bb60c9e0c9d0c9c0c9c0bb30c9b,0xcb10cb10cb00caf0cae0cae0cad0cac0cab0caa0caa0ca90ca80ca70ca60ca5,0x2e102e1040908be0adf0adf07250bce0bcd0bcd0bcc0cb30cb20bca0bca0bc9,0xcb80bd20bd20cb70bd00cb60cb50cb408bf0bcf0a150a1507260523040a040a,0xcc30be00cc20bde0cc10cc00cc00cbf0cbe0cbd0cbc0cbc0cbb0cba0cb90bd4,0xb020b000b000aff0ccb0cca0cc90cc90cc80be60be60cc70be40cc60cc50cc4,0xbed0bed08d708d701a301a201a201a20b060b060b050b050bec0b040b030b02,0xccf0ccf0ccf0cce0cce0cce0cce0cce0ccd0ccd0bee0bee0ccc0ccc0bed0bed,0x30d030c030b030a030903080307030708dd08dd0bf20bf208dc0bf10bf10bf0,0x31a031a03190318031703160315031403130312031203110310030f030e030e,0x329032803270cd1032508e0032303220cd003210320031f08df08de031c031b,0xcd508e308e30cd408e20cd303310cd2033008e1032e032d0bf3032b032a0329,0xcdc0cdc0cdb0cdb0cda0cd90cd90cd80cd80bf70cd70cd70bf60cd60bf40bf4,0xce90ce80ce70ce60ce50ce40ce30ce30ce20ce20ce10ce00cdf0cde0cde0cdd,0x8ff084c0204020402040203020202020ced0ced0cec0ceb0ceb0cea0cea0ce9,0xcf20cf20cf20cf10cf10cf00cf00c0f0cef0cee0cee0c0d0c0d0c0c0c0c08ff,0xcfd0cfc0cfc0cfb0cfb0cfa0cfa0cf90cf80cf80cf70cf70cf60cf50cf40cf3,0xc240c240d070d060d050d050d040d030d030d020d010d000cff0cff0cfe0cfe,0x22d03850d0c038303810381091b0d0b037d0d0a0c270d090c260d080b5a0c25]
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

theorem checked15 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase15 localHeights15 i := by
  have ok := refChecked15 i hi
  have eq : localGrid.bin 6 1 localPhase15 i = packedBin (refAt refs15 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights15
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass15 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights15 i).1+(localHeights15 i).2) := by decide +kernel

def localPhase16 : Phase := ⟨224,16,216,6⟩
def refs16 : Array ℕ := #[0xd0d06e8038b09d606e7048104800480047e038a06e60389038803870386047d,0x24802480394039404890391039104880487099406ea048509d706e9038e038d,0x2540253039803980397039703960396048c048c091d048b048b048a024b0249,0x25a025a025a02590259025902590259091e091e091e091e091e0d0e0d0e0254,0xd12092109210d110d100d10092009200d0f0d0f0d0f091f091f0873025a025a,0xd170d160d150d140d140b6e0b6e08770b6d0b6d0b6c0b6c0d130d1309220d12,0xb7b087c0b7a0d200d1f092c0d1e0d1d0d1d0d1c0d1c0d1b0d1a0d190d180d18,0x3a104aa04a904a804a704a70d210b7f027702770b7e087e087d0b7d02720b7c,0xd250d24092d09dd09dc0d230d22027c027b027a0279027903a303a203a103a1,0x9e209e209e109e109e00b810b810b800b8009df0d27093009de0d26092e092e,0x7b50a7b0998099809e309e30a7a0a7a0b84099709970a750a750b8308830b82,0x4ab008d008d008d008c008c008b008b0b8509e509e507b607b609e409e407b5,0xd280d280d2809e609e609e609e609e60999099909990999099904ab04ab04ab,0x4ad009906fd0098099c00960096099b04ac04ac099a099a06fc06fc06fc0d28,0x4b000a50a8100a300a200a100a0009f009f009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a80b8803a603a503a40b8706fe04b304b20888,0x4bc03aa03aa06ff0b8a04b904b704b704b60b8900bb00ba07b700b800b700b6,0x9ec09ec09a309a30b8b09eb09eb07bc07bc0a8907bb07bb0a88088909a009a0,0xb900b8f0b8f0b8f0b8e0b8e0d290d290b8d0a910a910b8c0b8c09ee09ee09ed,0xea00e900e9029d029d03bb03bb03ba0d2a0b920b9207cd07cd0b910b900b90,0xd2c0b950b950b940b940b930b9308910d2b09f409f40932093207d007d000ea,0xd2e09fc09fc0d2d0d2d0b9b0b9a0b9a0b990b990b980b9809f709f709f70d2c,0xba70ba70ba608a30ba50ba50d300d2f0d2f0ba20ba20ba10ba00ba00b9f0b9f,0x4e204e104e004df04de03d0071403ce03cc03cc0d310938071309b209b20712,0x7150d3203da03d803d70bab093a04e704e504e4093903d503d40baa03d204e2,0x3e203e203e104f5071604f304f3093c04f108ab08aa03dc0d340d33093b04ed,0x3e90500050004ff04fe04fe04fd03e703e603e604fc04fb04fa04f904f804f7,0x2c402c403ec03ec03ec01430143014305020502050205020145050103ea03ea,0xbb2071907190a040a04071808ad03ee0d350d3507170717071708ac02c402c4,0xd3a0d390d390d3808b30bb90bb8071c0d370d360a070a070a060bb308af0bb2,0xd3e0d3e0d3d0d3c0a100bc50bc40bc30bc30d3b0d3b0a0d0bbf0bbf0bbe08b6,0x40a040a052307260a15052107250d410ae1051f0d4007240a120bca07230d3f,0xbd30d4709440d460d4508c208c108c109430d440d430d430d42040c040b040a,0xd510d500d4f0d4e0d4d0d4c08cc0bda08ca0d4b0d4a0d4a0d490d480bd408c5,0x8260aff0beb0beb0bea0be90be80be70be60be508d30be40be30be20be20be1,0x42b02fe02fe02fe04290429042904280d540d530d53095009500d520d52094f,0xd580d580d580d570d570d570d570d570d560d550951095109510951042b042b,0x55204320431055107310550095a095a095909580d5b0d5b095609560d5a0d59,0x55d055d043c043b055c055b055a055905580557043605560555055405530553,0x4470446044505670566056505640563056204420441044005610560055f055e,0x95e0450095d0573095c0571056f056f056e095b056d056c0d5c056a05690568,0xd650d640d630d630d620d610d610a2209620d60096009600d5f0d5e07320d5d,0x9700d6e0d6e0d6d0d6c0d6c0d6b0d6a0d690d690d690d680d680d670d670d66,0x468046704660466035a035a035a03590d710d700d70097209720d6f0d6f0d6f,0xd790d780d780d770d770d760d7609770d750d740d740d730d730d7204680468,0xd840d830d830d820d820d810d800d800d7f0d7f0d7e0d7d0d7c0d7c0d7b0d7a,0x98f0d8e0d8d0d8c098b098b0d8b0d8a0d8a0d890d890d880d870d860d850d85,0x47d05af05ae05ad0668047c0992047a047804780d9209910d9109900d900d8f]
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

theorem checked16 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase16 localHeights16 i := by
  have ok := refChecked16 i hi
  have eq : localGrid.bin 6 1 localPhase16 i = packedBin (refAt refs16 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights16
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass16 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights16 i).1+(localHeights16 i).2) := by decide +kernel

def localPhase17 : Phase := ⟨224,16,222,6⟩
def refs17 : Array ℕ := #[0x993074805b609d606e7048104800480047e05b5074705b405b305b205b1047d,0x5bf05bf05be05be04890391039104880487099406ea048509d7074905b905b8,0xd0e05c30d930d9305c2039703960396048c048c091d048b048b048a048a05c0,0x4920492049202590259025902590259091e091e091e091e091e0d0e0d0e0d0e,0xd12092109210d110d100d10092009200d0f0d0f0d0f091f091f091f04920492,0xd170d160d150d140d140d960d9609da0d950d950d940b6c0d130d1309220d12,0xb7b087c0b7a0d200d1f092c0d1e0d1d0d1d0d1c0d1c0d1b0d1a0d190d180d18,0x3a104aa04a904a804a704a70d210d98074d074d0d97099609db0b7d02720b7c,0xd250d24092d09dd09dc0d230d22027c027b027a0279027903a303a203a103a1,0x9e209e209e109e109e00b810b810b800b8009df0d27093009de0d26092e092e,0x7b50a7b0998099809e309e30a7a0a7a0b84099709970a750a750b8308830b82,0x4ab008d008d008d008c008c008b008b0b8509e509e507b607b609e409e407b5,0x9e809e809e809e709e709e609e609e60999099909990999099904ab04ab04ab,0x4ad009906fd0098099c00960096099b04ac04ac099a099a06fc06fc06fc09e8,0x4b006770d990675075207510750009f009f009e04ae009d009c009c009b009b,0xb600b500b400b300b203a903a80b8803a603a503a40b8706fe04b304b20888,0x4bc03aa03aa06ff0b8a04b904b704b704b609ea067a0679099f0754075300b6,0x9ec09ec09a309a30b8b09eb09eb09a209a20d9b09a109a10d9a088909a009a0,0xb900b8f0b8f0b8f0b8e0b8e0d290d290d9d09f009f009ef09ef0d9c09ee09ed,0x4c904c804c8029d029d03bb03bb03ba0d2a09f309f3093109310d9e09f20b90,0xd2c09f609f60d9f0d9f09f509f508910d2b09f409f4093209320709070904c9,0xd2e09fc09fc0d2d0d2d0da209fb09fb0da10da10da00b9809f709f709f70d2c,0xa000a0009ff09b10da60da60d300d2f0d2f09fe09fe0da50da40da40da30b9f,0x68e04e104e004df04de04de075d068d068b068b0da70938071309b209b20712,0x7150d3204ea09b305e20daa0da9069104e504e4093904e305e10da8068f068e,0x5ea05ea05e80698075e069604f3093c04f10dad0a0205e60dac0dab0a0104ed,0x5ec069d069d069c04fe04fe04fd04fd05eb05eb069b069a069904f904f804f7,0x5040504050303ec03ec03ec03ec03ec069e069e069e05020145050105010501,0xa05076007600a040a040718071805060a030a03075f075f0717071705040504,0xdb00a0a0d390d38093e0daf0a0907620dae0a080a070a070a060a06093d0a05,0x9b809b80a110d3c0a100a100a0f09b709b70a0e0a0e0a0d0a0c0a0c0a0b09b6,0x5fa05fa06ad07260a150521076a0a140cb405f70a1307690a120db207680db1,0xdb70db60a170db50d4509ba09b909b90a160db40db30d430d4205fc05fb05fa,0xd510d500d4f0d4e0d4d0d4c094a0dbb0a1a0dba0db90db90d490d480db80a18,0x94f0dbf0dbe0dbe0dbd0dbc0be80be70be60be508d30be40be30be20be20be1,0x42b042a042a042a05480548054804280dc20dc10dc10a1c0a1c0dc00d52094f,0xd590d590d590dc30dc30dc30d570d570d560d56095209520952095209c2042b,0x552061806170616077306150a1f095a095909590dc50dc50a1e0a1e0dc40d59,0x55d055d062206210620061f061e061d055805570557061c061b061a06190619,0x568062e062d062c062b062a056405630562056206270626062506240623055e,0x95e06390dc806380a20063606ce056f056e0dc7063306320dc60630062f0568,0xdd00dcf0dce0dce0dcd0d610d610a220a220dcc0dcb0dcb0dca0dc907320d5d,0xdd70dd60dd60d6d0d6c0d6c0dd50dd40dd30dd30dd30dd20d680d670d670dd1,0x973046704660466046504650465058f0dda0dd90d70097209720dd80dd80dd8,0xd790d790d790ddc0ddc0ddb0ddb09770d750d740d7409750975097409730973,0xde10de00de00d820d820d810d810d810ddf0ddf0dde0ddd0d7c0d7c0d7b0d7a,0x98f0de60de50de40a2f0a2f0de30d8a0d8a0d890d890d880d870d870de20de2,0x47d05af05ae05ad066806680a300666078207820de709910d9109900d900d8f]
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

theorem checked17 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase17 localHeights17 i := by
  have ok := refChecked17 i hi
  have eq : localGrid.bin 6 1 localPhase17 i = packedBin (refAt refs17 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights17
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass17 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights17 i).1+(localHeights17 i).2) := by decide +kernel

def localPhase18 : Phase := ⟨240,16,216,12⟩
def refs18 : Array ℕ := #[0xd0d06e806e809d606e704810de9048002330de806e60389038803870386047d,0x24802480394039404890deb0391048804880994086f086f0dea06e9038e038e,0x25403980398039803970dec03960396048c048c091d024d024d024b024b0249,0x8730873025a025a025a025a025a025a0ded0ded0ded0c2c0c2c025402540254,0xdef0def0d120dee0d110d110d100b670c2d0c2d0c2d0b660b660b6608730873,0xc370c360b710c350c340c330c320b6e0c310c300c2f0c2f0df10df10d130df0,0xb7b0b7b0c390df80c3f0d1f0df70df60df60df50df50df40df30d1a0df20c38,0x5a005900580057005600560a630b7f0a6402770b7e0c3c0c3b0b7d0b7d0c3a,0xc3a0d240a680c3b09dc0a650a640a640b7f0a630056005d005c005b005a005a,0xc490c480c470dff0dfe0c440c440c410c410dfd0dfc0d270dfb0dfa0df90c3d,0x9e40c520c520a7b0c510c500c4f0c4f0c4e0c4e0b840c4d0c4c0c4b0c4b0c4a,0xb860b8608870887088608860886008c0e020e020b850e010e000c530c530c53,0x9e809e809e809e70c5709e70c5709e70c550c550c550c550c550c550b860b86,0x4ad06fd06fd0098099c0096099b099b04ac0c59099a099a0c580c580c5809e8,0x4b006770d9906750752075207500e070e070e060e050e040e03009c009b099d,0xe0c0e0b0e0a0e090e0803a903a80b8803a603a503a40b8706fe04b304b30888,0xe0d03aa0c5b06ff0b8a04b904b70c5a04b609ea067a0679099f075407530e0c,0xe150c660c650c640c630e140e140e130e130e120e110e110d9a0e100e0f0e0e,0xd9e0e1c0c700c6f0c6e0c6e0e1b0e1a0e190e190e190e180e180e170e170e16,0x9320709070904c900ea00e900e9029d0e200e1f0e1f0d2a0d2a0e1e0e1d0e1d,0xe260e250e250e240e240e230e230b940e220e220e210d2b0d2b09f409f40932,0xe310e300e2f0e2e0e2d0e2c0e2c0e2c0e2b0e2b0e2a0e290e280e280e270e26,0xa000e3b0e3a0e390da60e380e370e360e360e350e350e340e330e330e320e32,0x68e0e4204e004df04de04de075d0e41068b0e400da70e3f0e3e09b20e3d0e3c,0xe450d3204ea09b30e440daa0da9069104e50e43093904e305e10da8068f068e,0x5ea05ea05e80698075e069604f3093c04f10dad0a0205e60dac0dab0a01093b,0x5ec069d069d069c04fe04fe04fd04fd05eb05eb069b069a069904f904f804f7,0x7170717050402c402c402c403ec03ec069e069e069e05020145050105010501,0xe480e480a050e470e470e470a040a040e460e460a030a030d350d3507170717,0xe510e500e500e4f0d380e4e0daf0a090e4d0dae0e4c0e4b0e4a0e4a0a060e49,0xe5d0e5d0e5c0e5b0e5a0e5a0e590e580e570e560e560e550e540e530e520e52,0x5fa05fa06ad07260a150a15076a0a140cb40cb40a130e5f0e5e0db20db20db1,0xe640db60db60e630d450e620e610e610a160db40db30db30e6006ad05fa05fa,0xe6e0d510e6d0d4f0e6c0e6b0e6b0e6a0dbb0e690e680e680e670e660e650db8,0xb020b000b000aff0ccb0cca0cc90cc90cc80be60be60cc70be40cc60cc50cc4,0x8d808d802ff02ff02ff02fe02fe02fe0e710e710d540d540d530e700e6f0d52,0xe750e750e750e740e740e740e740e740e730e720d550d550d550d55095108d8,0x55204320431055107310550095a095a095909580d5b0d5b09560d5a0d5a0d59,0x55d043d043c043b055c055b055a055904370436043605560555055405530553,0x447044604450e7705660565056405630e7604420441044005610560055f055e,0xe7b095d095d0e7a095c0e79056f0e78056e095b056d056c0d5c056a05690568,0xe830e830e820e820e810e800e800e7f0e7e0d600e7d0e7d0d5f0e7c0d5d0d5d,0xe8e0e8d0e8c0e8c0e8b0e8a0e890e890e880e880e870e860e860e850e850e84,0xd730d7204680468035d035c035b035b0e900e900e900d710d710e8f0e8f0e8e,0xe980e980e980e970e970e960e960d770e950e940e930e920e920e910e910d73,0xea30ea20ea20ea10ea10ea00e9f0e9e0e9d0e9d0e9c0e9c0e9b0e9a0e9a0e99,0xd8e0d8e0eac0eab0eaa0eaa0ea90ea80ea80ea70d020ea60ea50ea50ea40ea4,0x47d05af0eb005ad0668047c09920eaf04780eae0d920ead0d910d900d900d8f]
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

theorem checked18 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase18 localHeights18 i := by
  have ok := refChecked18 i hi
  have eq : localGrid.bin 6 1 localPhase18 i = packedBin (refAt refs18 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights18
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass18 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights18 i).1+(localHeights18 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  by_cases hcut0 : φ ≤ ((208:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((216:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((204:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((210:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((210:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((210:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((200:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((200:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((222:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((222:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((225:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((225:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
              182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((225:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
              182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((200:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((222:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((222:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : φ ≤ ((224:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((216:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((204:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((222:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((222:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((216:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut4⟩
            have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
              182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hL1.2⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
              182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((216:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((204:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
            182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((204:ℝ)*(Real.pi/768)) ((216:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((240:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut4⟩
            have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
              182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR1.2⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
              182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : φ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          by_cases hcut4 : γ ≤ ((222:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((216:ℝ)*(Real.pi/768)) ((222:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL3 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
              182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((222:ℝ)*(Real.pi/768)) ((228:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR2.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL3 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
              182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase18 localHeights18
            182741 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
