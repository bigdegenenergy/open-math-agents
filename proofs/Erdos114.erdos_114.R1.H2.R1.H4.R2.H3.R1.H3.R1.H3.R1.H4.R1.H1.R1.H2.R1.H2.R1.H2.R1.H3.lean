import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  | 0 => #[0x3f1700,0x401700,0x100010401701,0x1d001c401702,0x280027401703,0x320030401704,0x3c0039401705,0x460042401706,0x4d0049411706,0x550050411707,0x5e0057411708,0x66005e411709,0x72006842160a,0x7a006e42160b,0x85007743160c,0x8d007c43160d,0x98008544160e,0x9f008944160f,0xa2008c45160f,0xa90091451610,0xb30098461611,0xbb009b471512,0xc500a0481513,0xcc00a3481514,0xce00a5491514,0xd500a8491515,0xd700aa4a1515,0xde00ac4a1516,0xe700b04b1517,0xe900b14c1517,0xee00ae4c1418,0xf000af4d1418,0xf600b04d1419,0xf900b14e1419,0xfb00b24f1419,0x10100b34f141a,0x10300b450141a,0x10a00b450141b,0x10c00b551141b,0x11200b551141c,0x11400b652141c,0x11100af52131c,0x11900b053131d,0x11b00b054131d,0x12300b055131e,0x12500b056131e,0x12700b057131e,0x12a00ad57121f,0x12b00b158121f,0x12d00b559121f,0x12f00b85a121f,0x12b00b85a111f,0x12700bc5b111e,0x12600b85a111e,0x12200b85a101e,0x11d00b85a101d,0x11700b85a101c,0x11500b559101c,0x11000b559101b,0x10d00b5590f1b,0x10600b1580f1a,0xff00ad570f19,0xf700a9560f18,0xf000a5550f17]
  | 1 => #[0xed00a5550e17,0xe600a1540e16,0xe100a1540e15,0xde009d530e15,0xd9009d530e14,0xd70099520e14,0xcf0095510e13,0xca0095510e12,0xc70090500e12,0xc00090500d11,0xbe008c4f0d11,0xb600874e0d10,0xb100874e0d0f,0xae00824d0d0f,0xa6007f4c0d0e,0xa0007e4c0d0d,0x98007c4b0d0c,0x95007a4a0d0c,0x8a0072490c0b,0x850070490c0a,0x81006d480c0a,0x780068470c09,0x730066470c08,0x69005f460c07,0x5e0057450c06,0x5e0056450b06,0x53004d440b05,0x470043430b04,0x41003f430b03,0x390037420b03,0x280027410b02,0x240024410b01,0x400b00,0x3f0b00,0x3f0a00,0x3e0a00,0x3d0a01,0x3d0a02,0x3c0a03,0x3b0a03,0x3b0a04,0x3a0a05,0x3a0a06,0x390906,0x390907,0x380908,0x380909,0x37090a,0x36090b,0x36090c,0x36080c,0x35080d,0x35080e,0x35080f,0x34080f,0x340810,0x25000f340811,0x160005340711,0x2c0012340712,0x3b001b340713,0x470022340714,0x4a0022330715,0x520027340715,0x5b002c340716]
  | 2 => #[0x5c0028340617,0x64002b340618,0x6c002e340619,0x710031350619,0x78003335061a,0x6f002a35051a,0x75002b35051b,0x7a002d36051b,0x80002e36051c,0x84003037051c,0x8a003137051d,0x82002838041d,0x8b002939041e,0x8e002a3a041e,0x92002b3b041e,0x96002b3b041f,0x8a00213c031f,0x8d00213d031f,0x9000213e031f,0x7e00163f021f,0x81001640021f,0x83002441021f,0x84003342021f,0x86003e43021f,0x64003e43011e,0x65004844011e,0x65005045011e,0x65005846011d,0x66005f47011d,0x5f005f47001d,0x5f005f47001c,0x66006648001c,0x66006648001b,0x6c006c49001b,0x6c006c49001a,0x6c006c490019,0x7200724a0019,0x7200724a0018,0x7200724a0017,0x7200724a0016,0x7200724a0015,0x7200724a0014,0x7200724a0013,0x7200724a0012,0x7200724a0011,0x6c006c490010,0x6c006c49000f,0x6c006c49000e,0x66006648000d,0x66006648000c,0x5f005f47000b,0x5f005f47000a,0x580058460009,0x580058460008,0x500050450007,0x500050450006,0x480048440006,0x480048440105,0x3e003e430104,0x3e003e430103,0x330033420103,0x240024410102,0x240024410101,0x400100]
  | 3 => #[0x3f0100,0x3f0200,0x3e0200,0x3d0201,0x3c0202,0x3c0203,0x3b0203,0x3a0204,0x390205,0x380206,0x380306,0x370307,0x360308,0x350309,0x35030a,0x34030a,0x33040b,0x32040c,0x31040d,0x30040e,0x30040f,0x2f040f,0x2e0410,0x2e0411,0x2d0511,0x2c0512,0x2b0513,0x2b0514,0x2a0514,0x290515,0x290615,0x280616,0x280617,0x270617,0x270618,0x260618,0x260619,0x250619,0x250719,0x24071a,0x23071b,0x23071c,0x22071c,0x22071d,0x21081d,0x2a000921081e,0x17000320081e,0x3e001321091e,0x4e001c21091f,0x56002022091f,0x620029220a1f,0x68002d230a1f,0x6e0031240a1f,0x740034250a1f,0x710036250b1e,0x77003a260b1e,0x7c003e270b1e,0x77003c280b1d,0x7c0040290b1d,0x8100432a0b1d,0x7e00452a0c1c,0x8300482b0c1c,0x88004c2c0c1c,0x7e00472c0c1b]
  | 4 => #[0x83004b2d0c1b,0x7f00492e0c1a,0x7f004e2f0d19,0x840051300d19,0x800050310d18,0x7c004f320d17,0x810053330d17,0x77004e330d16,0x73004c340d15,0x770051340e15,0x730050350e14,0x790054360e14,0x6f004f360e13,0x6b004d370e12,0x68004c380e11,0x6e0052390e11,0x65004b390e10,0x64004e3a0f0f,0x61004d3b0f0e,0x5800463b0f0d,0x4d003e3b0f0c,0x5500463c0f0c,0x4b003e3c0f0b,0x49003e3d0f0a,0x4000373d1009,0x4000383e1008,0x35002f3e1007,0x2800233e1006,0x2b00273f1005,0x1e001b3f1004,0x900083f1003,0x3f1102,0x3f1101,0x3f1100,0xb000a3f1103,0x3e1103,0x3e1104,0x1a00173e1205,0x2b00263e1206,0x1700133d1206,0x2a00243d1207,0x2a00243c1208,0x3900313c1209,0x45003b3c120a,0x3b00323b120a,0x48003c3b120b,0x4d00403a130c,0x51004239130d,0x5c004b39130e,0x60004e38130f,0x650050371310,0x690052361311,0x6e0055351312,0x710058351412,0x76005b341413,0x7b005e331414,0x800061321415,0x7b005c311415,0x860063311416,0x8c0066301417,0x8700622f1417,0x9100692f1418,0x8d00652e1418,0x96006c2d1519]
  | 5 => #[0x9100682c1519,0x98006b2b151a,0x9e006f2a151b,0x9a006b29151b,0xa4007229151c,0xa0006e28151c,0xaa007627161d,0xa6007326161d,0xa2006f25161d,0xad007625161e,0xa9007324161e,0xa5006f23161e,0xac007322161f,0xb0007822171f,0xac007421171f,0xa8007120171f,0x9c006920171e,0xa0006e20181e,0xa4007121181e,0x98006921181d,0x9d006d22181d,0x90006422181c,0x95006823181c,0x88006023181b,0x8c006423191b,0x84005e24191a,0x7c0059251919,0x81005e261919,0x730053261918,0x790058271918,0x6b004d271917,0x710053281917,0x620047281916,0x590040291915,0x4f00392a1914,0x5700402b1914,0x4900352b1a13,0x3e002d2c1a12,0x3200232d1a11,0x3e002e2e1a11,0x2400172e1a10,0xd00052f1a0f,0x26001a301a0f,0x301a0e,0x311a0d,0x321a0c,0x331a0b,0x341a0a,0x351a0a,0x351b09,0x361b08,0x371b07,0x381b06,0x391b06,0x391b05,0x3a1b04,0x3b1b03,0x3c1b03,0x3d1b02,0x3d1b01,0x3e1b00,0x3f1b00,0x401b00,0x240024411b01]
  | 6 => #[0x2c002b411b02,0x3d003c421b03,0x3e003c421c03,0x4d004b431c04,0x540051431c05,0x61005d441c06,0x6d0069451c07,0x75006f451c08,0x7c0075451c09,0x87007e461c0a,0x8f0084461c0b,0x99008d471c0c,0xa10092471c0d,0xa80098471c0e,0xaf009d471c0f,0xb2009f481c0f,0xb900a4481c10,0xc100a9481c11,0xc800ae481c12,0xcf00b2481c13,0xd700b6481c14,0xd800b9481d14,0xdf00bd481d15,0xe700c1481d16,0xec00c3471d17,0xf400c7471d18,0xfb00cb471d19,0xf900c9461d19,0x10100cd461d1a,0xff00cb451d1a,0x10700ce451d1b,0x10d00d0441d1c,0x11300d2431d1d,0x11100d1421d1d,0x11700d2411d1e,0x11500d1401d1e,0x11200cf3f1d1e,0x11a00d33f1d1f,0x11800d13e1d1f,0x11500cf3d1d1f,0x11300cd3c1d1f,0x11000cc3b1d1f,0x11000cd3a1e1f,0x10e00cb391e1f,0x10b00c9381e1f,0x10800c7371e1f,0xff00c3371e1e,0xfc00c1361e1e,0xfa00bf351e1e,0xee00b8341e1d,0xeb00b5331e1d,0xe100b0331e1c,0xde00ad321e1c,0xd500a7321e1b,0xcb00a1321e1a,0xbd0098311e19,0xb30091311e18,0xa90089311e17,0x9e0081311e16,0x930079311e15,0x880070311e14,0x7c0067311e13,0x750062321e12,0x680057321e11]
  | 7 => #[0x610051331e10,0x520045331e0f,0x4b003f341e0e,0x38002e341e0d,0x1e0016341e0c,0x2f0026351e0c,0x80003351e0b,0x361e0a,0x371e09,0x371e08,0x381e07,0x391e06,0x3a1e05,0x3a1e04,0x3b1e03,0x3c1e03,0x3d1e02,0x3d1e01,0x3e1e00,0x3f1e00,0x401e00,0x240024411e01,0x2c002c411e02,0x3e003d421e03,0x460045431e03,0x540052441e04,0x5a0058441d05,0x670063451d06,0x6c0068461d06,0x73006e461d07,0x7e0078471d08,0x890081481d09,0x8f0087481d0a,0x93008a491d0a,0x9d00934a1d0b,0xa7009b4b1d0c,0xb100a24c1d0d,0xbb00aa4d1d0e,0xc100ae4d1d0f,0xc400b14e1d0f,0xcd00b74f1d10,0xd400bb4f1d11,0xd700be501d11,0xdd00c1501d12,0xe000c3511d12,0xe900c9521d13,0xef00cc521d14,0xf200ce531d14,0xf800d1531d15,0xfb00d3541d15,0x10100d6541d16,0x10a00da551d17,0x11300de561d18,0x11a00e1561d19,0x11c00e2571d19,0x12300e4571d1a,0x12500e5581d1a,0x12c00e7581d1b,0x12a00e3581c1b,0x13100e4581c1c,0x13300e5591c1c,0x13a00e6591c1d,0x14100e7591c1e,0x14800e8591c1f]
  | 8 => #[0x14600e8581c1f,0x14500e7571c1f,0x14100e1561b1f,0x13f00e1551b1f,0x13600df541b1e,0x13400de531b1e,0x13200dd521b1e,0x12b00dc521b1d,0x12900db511b1d,0x12800da501b1d,0x12000d8501b1c,0x11e00d74f1b1c,0x11500d44e1b1b,0x11300d04e1a1b,0x10a00cd4d1a1a,0x10800cb4c1a1a,0x10100c94c1a19,0xff00c74b1a19,0xf500c34a1a18,0xec00be491a17,0xe900bc481a17,0xe200b9481a16,0xd800b3471a15,0xcf00ad461a14,0xc300a4451913,0xbc00a0451912,0xb9009e441912,0xb10099441911,0xa70091431910,0x9f008c43190f,0x9c008942190f,0x94008342190e,0x8c007e42190d,0x80007441190c,0x78006d41190b,0x70006741190a,0x6b006240190a,0x62005a401809,0x590052401808,0x50004b401807,0x460043401806,0x3c00393f1806,0x31002e3f1805,0x2400223f1804,0x1200113f1803,0x3f1802,0x3f1801,0x3f1800,0x270026401603,0x320030401604,0x3c0039401605,0x450041401606,0x4c0048411606,0x55004f411607,0x5d0056411608,0x65005d411609,0x71006742150a,0x79006c42150b,0x84007643150c,0x8c007b43150d,0x96008344150e,0x9d008744150f,0xa1008a45150f,0xa8008f451510]
  | 9 => #[0xb20095461511,0xba0098471412,0xc3009d481413,0xca00a0481414,0xcd00a2491414,0xd300a4491415,0xd600a64a1415,0xdc00a84a1416,0xe500ab4b1417,0xe700ad4c1417,0xec00a94c1318,0xee00aa4d1318,0xf400ab4d1319,0xf600ac4e1319,0xf800ad4f1319,0xff00ad4f131a,0x10100ae50131a,0x10700ae50131b,0x10900af51131b,0x10f00af51131c,0x10e00a852121c,0x11600a953121d,0x11800a954121d,0x12000a955121e,0x12200a956121e,0x12400ad57121e,0x12600ad57111f,0x12800b158111f,0x12a00b559111f,0x12800b85a101f,0x12400bc5b101e,0x11e00b85a0f1e,0x12000bc5b0f1e,0x11900b85a0f1d,0x11400b85a0f1c,0x11200b5590f1c,0x10f00b5590e1c,0x10a00b5590e1b,0x10300b1580e1a,0xfc00ad570e19,0xf400a9560e18,0xf100a9560d18,0xea00a5550d17,0xe300a1540d16,0xde00a1540d15,0xdc009d530d15,0xd7009d530d14,0xd40099520d14,0xcd0095510d13,0xc60095510c12,0xc30090500c12,0xbe0090500c11,0xbc008c4f0c11,0xb400874e0c10,0xaf00874e0c0f,0xac00824d0c0f,0xa4007d4c0c0e,0x9d007d4c0b0d,0x9500784b0b0c,0x9200724a0b0c,0x89006d490b0b,0x84006c490b0a,0x80006a480b0a,0x770065470b09]
  | 10 => #[0x710060470a08,0x67005b460a07,0x5d0054450a06,0x52004c440a05,0x460042430a04,0x41003f430a03,0x390036420a03,0x280027410a02,0x240024410901,0x400900,0x3f0900,0x3e0900,0x3d0901,0x3d0902,0x3c0903,0x3b0803,0x3b0804,0x3a0805,0x3a0806,0x390806,0x390807,0x380808,0x380709,0x37070a,0x36070b,0x36070c,0x35070d,0x35070e,0x35070f,0x34060f,0x340610,0x340611,0x1f0009340612,0x310012340613,0x3e0019340614,0x320011340514,0x330010330515,0x3e0016340515,0x48001b340516,0x52001f340517,0x5a0022340518,0x4e0019340418,0x56001b340419,0x5c001e350419,0x63002035041a,0x69002235041b,0x6f002436041b,0x74002536041c,0x65001a36031c,0x6a001c37031c,0x6f001d37031d,0x74001e38031d,0x68001439021e,0x6c00153a021e,0x7000153b021e,0x7200153b021f,0x7600163c021f,0x7900163d021f,0x5a000b3d011f,0x5d000b3e011f,0x5f000b3f011f,0x61000b40011f,0x62002441011f,0x33003342001f]
  | 11 => #[0x3e003e43001f,0x3e003e43001e,0x48004844001e,0x50005045001e,0x58005846001d,0x7200724a0115,0x7200724a0114,0x7200724a0113,0x7200724a0112,0x7200724a0111,0x8100724a0211,0x7c006c490210,0x7a006c49020f,0x78006c49020e,0x72006648020d,0x70006648020c,0x69005f47020b,0x6c005f47030a,0x640058460309,0x610058460308,0x580050450307,0x550050450306,0x500048440406,0x4d0048440405,0x42003e430404,0x3e003e430403,0x350033420403,0x260024410402,0x240024410401,0x400400,0x3f0400,0x3f0500,0x3e0500,0x3d0501,0x3c0502,0x3c0503,0x3b0503,0x3a0504,0x390605,0x380606,0x370607,0x360608,0x350609,0x35060a,0x34060a,0x33070b,0x32070c,0x31070d,0x30070e,0x30070f,0x2f070f,0x2e0710,0x2e0711,0x2d0811,0x2c0812,0x2b0813,0x2b0814,0x2a0814,0x290815,0x290915,0x280916,0x280917,0x270917,0x270918]
  | 12 => #[0x260918,0x260919,0x250919,0x250a19,0x100002240a1a,0x230008230a1b,0x3b0014230a1c,0x2f000e220a1c,0x440019220a1d,0x47001c210b1d,0x570025210b1e,0x4f0020200b1e,0x61002d210c1e,0x6e0034210c1f,0x740039220c1f,0x7c0040220d1f,0x810043230d1f,0x860047240d1f,0x8b004a250d1f,0x87004b250e1e,0x8b004f260e1e,0x900052270e1e,0x8b0050280e1d,0x8f0053290e1d,0x9400572a0e1d,0x8f00572a0f1c,0x94005b2b0f1c,0x98005e2c0f1c,0x8e00592c0f1b,0x93005c2d0f1b,0x8e005a2e0f1a,0x8900592f0f19,0x920061301019,0x8d0060311018,0x88005e321017,0x8c0062331017,0x83005c331016,0x7e005a341015,0x7a0058351014,0x820061361114,0x79005a361113,0x740059371112,0x700057381111,0x76005c391111,0x6c0055391110,0x6900543a110f,0x6800553b120e,0x5e004e3b120d,0x5300463b120c,0x5b004d3c120c,0x5000453c120b,0x4e00443d120a,0x43003b3d1209,0x42003b3e1208,0x3700323e1207,0x2c00273e1306,0x2d002a3f1305,0x20001e3f1304,0xe000c3f1303,0x3f1302,0x3f1301,0x3f1300,0x3f1400,0x3f1401]
  | 13 => #[0x3f1402,0xf000d3f1403,0x3e1403,0x3e1404,0x1d001a3e1405,0x2d00293e1406,0x1b00173d1406,0x2e00293d1507,0x2f00293c1508,0x3e00363c1509,0x4a00413c150a,0x4100383b150a,0x4d00423b150b,0x5100443a150c,0x55004739150d,0x60005039150e,0x65005338150f,0x6b0058371610,0x70005b361611,0x75005e351612,0x7b0061341613,0x800064331614,0x860067321615,0x810063311615,0x8e006e311716,0x940071301717,0x90006d2f1717,0x9a00742f1718,0x9600702e1718,0x9c00742d1719,0x9800702c1719,0x9e00732b171a,0xa500772a171b,0xa4007729181b,0xaf007e29181c,0xab007b28181c,0xb1007e27181d,0xad007b26181d,0xa9007825181d,0xb5007f25181e,0xb1007c24181e,0xad007823181e,0xb8008022191f,0xb4007d21191f,0xb0007a20191f,0xb3007e201a1f,0xa80076201a1e,0xac007a211a1e,0xa00071211a1d,0xa40075221a1d,0x97006d221a1c,0x9c0070231a1c,0x8f0067231a1b,0x93006b231b1b,0x8b0066241b1a,0x820060251b19,0x870065261b19,0x7a005b261b18,0x7f0060271b18,0x710054271b17,0x77005a281b17,0x69004e281b16,0x600047291b15,0x5600402a1b14]
  | 14 => #[0x5e00472b1b14,0x4c00392b1b13,0x4500342c1c12,0x3a002b2d1c11,0x4500342e1c11,0x2d00202e1c10,0x1d00122f1c0f,0x2e0022301c0f,0x301c0e,0x311c0d,0x321c0c,0x331c0b,0x341c0a,0x351c0a,0x351c09,0x361c08,0x371c07,0x381c06,0x391c06,0x391c05,0x3a1d04,0x3b1d03,0x3c1d03,0x3d1d02,0x3d1d01,0x3e1d00,0x3f1d00,0x401d00,0x240024411d01,0x2c002b411d02,0x3e003d421d03,0x4d004b431d04,0x540052431d05,0x62005e441d06,0x6e0069451d07,0x75006f451d08,0x7d0075451d09,0x88007f461d0a,0x8f0085461d0b,0x9a008e471d0c,0x9b008f471e0c,0xa20095471e0d,0xaa009a471e0e,0xb100a0471e0f,0xb400a2481e0f,0xbb00a7481e10,0xc300ac481e11,0xca00b1481e12,0xd200b6481e13,0xd900bb481e14,0xe100bf481e15,0xe800c3481e16,0xee00c6471e17,0xf500ca471e18,0xfd00cd471e19,0xfb00cc461e19,0x10300d0461e1a,0x10100ce451e1a,0x10900d2451e1b,0x10f00d4441e1c,0x11500d6431e1d,0x11300d4421e1d,0x11900d6411e1e,0x11700d5401e1e]
  | 15 => #[0x11400d33f1e1e,0x11d00d63f1e1f,0x11a00d53e1e1f,0x11a00d63d1f1f,0x11800d33d1e1f,0x11500d13c1e1f,0x11800d43c1f1f,0x11300cf3b1e1f,0x11200d13a1f1f,0x11000cf391f1f,0x10d00cd381f1f,0x10b00cb371f1f,0x10200c6371f1e,0xff00c4361f1e,0xfc00c2351f1e,0xf000bb341f1d,0xed00b8331f1d,0xe300b3331f1c,0xe000b0321f1c,0xd700aa321f1b,0xcd00a4321f1a,0xc0009a311f19,0xb50093311f18,0xab008c311f17,0xa00084311f16,0x95007b311f15,0x8a0072311f14,0x770064321f12,0x6a0059321f11,0x5b0058441e05,0x670064451e06,0x6c0068461e06,0x73006e461e07,0x7e0078471e08,0x890082481e09,0x900087481e0a,0x94008b491e0a,0x9e00944a1e0b,0xa8009c4b1e0c,0xb200a34c1e0d,0x14200e2571b1f,0x12700d6511a1d,0x12500d6501a1d,0x11e00d4501a1c,0x11c00d34f1a1c,0xe800b9481917,0xe100b6481916,0xd700b1471915,0xcd00ab461914,0x93008242180e,0x8b007c42180d,0x7f007241180c,0x77006c41180b,0x6f006641180a,0x6a006140180a,0x2300213f1704,0x1100103f1703,0x3f1702,0x3f1701,0x3f1600,0x401600,0x100010401501,0x1c001b401502,0x270026401503]
  | 16 => #[0x31002f401504,0x3b0038401505,0x440040401506,0x4c0047411506,0x54004e411507,0x5c0055411508,0x64005c411509,0x70006542140a,0x78006b42140b,0x83007443140c,0x8a007943140d,0x95008144140e,0x9c008544140f,0x9f008845140f,0xa6008c451410,0xaf0090461311,0xb80095471312,0xc2009a481313,0xc8009c481314,0xcb009e491314,0xd100a0491315,0xd400a24a1315,0xda00a44a1316,0xe300a64b1317,0xe300a24c1217,0xe900a34c1218,0xeb00a44d1218,0xf200a54d1219,0xf400a64e1219,0xf600a64f1219,0xfc00a74f121a,0xfe00a750121a,0x10400a850121b,0x10600a851121b,0x10900a151111c,0x10b00a152111c,0x11300a153111d,0x11500a154111d,0x11d00a555111e,0x11b00a956101e,0x11d00ad57101e,0x12200ad57101f,0x12400b158101f,0x12600b559101f,0x12200b5590f1f,0x12400b85a0f1f,0x12000b85a0e1f,0x11c00bc5b0e1e,0x11b00b85a0e1e,0x11600b85a0e1d,0x11100b85a0d1d,0x10d00b85a0d1c,0x10b00b5590d1c,0x10600b5590d1b,0xff00b1580d1a,0xf800ad570d19,0xf500ad570c19,0xee00a9560c18,0xe700a5550c17,0xe000a1540c16,0xdc00a1540c15,0xd6009d530b15,0xd2009d530b14,0xcf0099520b14]
  | 17 => #[0xc80095510b13,0xc30095510b12,0xc10090500b12,0xbc0090500b11,0xb7008c4f0a11,0xb000874e0a10,0xab00874e0a0f,0xa800824d0a0f,0xa0007d4c0a0e,0x9c007d4c0a0d,0x9400784b0a0c,0x9000724a0a0c,0x88006c490a0b,0x81006c49090a,0x7d006648090a,0x74005f470909,0x70005f470908,0x660058460907,0x5c0052450906,0x51004a440905,0x450040430804,0x40003e430803,0x380035420803,0x280026410802,0x240024410801,0x400800,0x3f0800,0x3f0700,0x3e0700,0x3d0701,0x3d0702,0x3c0703,0x3b0703,0x3b0704,0x3a0705,0x3a0706,0x390606,0x390607,0x380608,0x380609,0x37060a,0x36060b,0x36060c,0x36050c,0x35050d,0x35050e,0x35050f,0x34050f,0x340510,0x340511,0x340411,0x340412,0x340413,0x200007340414,0x200006330415,0x2f000d340415,0x3b0012340416,0x33000b340317,0x3d000f340318,0x460011340319,0x37000a350219,0x3e000b35021a,0x45000d35021b,0x4c000f36021b]
  | 18 => #[0x51001036021c,0x57001137021c,0x5b001237021d,0x42000838011d,0x4a000939011e,0x4e000a3a011e,0x52000a3b011e,0x3b001f,0x3c001f,0x3d001f,0x3e001f,0x3f001f,0x40001f,0x24002441001f,0x66006648011b,0x6c006c49011b,0x6c006c49011a,0x6c006c490119,0x7200724a0119,0x7200724a0118,0x8a00724a0218,0x8900724a0217,0x8800724a0216,0x8600724a0215,0x8500724a0214,0x8400724a0213,0x8e00724a0312,0x8b00724a0311,0x85006c490310,0x82006c49030f,0x88006c49040f,0x85006c49040e,0x7e006648040d,0x7a006648040c,0x72005f47040b,0x6f005f47040a,0x670058460409,0x650058460508,0x5c0050450507,0x580050450506,0x520048440506,0x4e0048440505,0x43003e430504,0x3f003e430503,0x370033420603,0x270025410602,0x240024410601,0x400600,0x3f0600,0x3e0600,0x3d0601,0x3c0702,0x3a0704,0x390705,0x380706,0x370707,0x360708,0x350809,0x35080a,0x34080a,0x33080b,0x32080c,0x31080d,0x30090e]
  | 19 => #[0x30090f,0x2f090f,0x2e0910,0x2e0911,0x2d0911,0x2c0912,0x2b0a13,0x2b0a14,0x2a0a14,0x290a15,0x280a16,0x280a17,0x270a17,0x270a18,0x260b18,0x2c000f260b19,0x1a0005250b19,0x29000c240b1a,0x340012230b1b,0x41001b230c1b,0x520025230c1c,0x4a0020220c1c,0x5a0029220c1d,0x520024210c1d,0x690034210d1e,0x630030200d1e,0x76003c210d1f,0x830047220e1f,0x88004a230e1f,0x8d004e240e1f,0x930054240f1f,0x970057250f1f,0x8d0051250f1e,0x910055260f1e,0x960058270f1e,0x900056280f1d,0x9a005f29101d,0x9e00622a101d,0x94005d2a101c,0x9800602b101c,0x9d00642c101c,0x93005e2c101b,0x9700622d101b,0x9200602e101a,0x9600652e111a,0x9100622f1119,0x950066301119,0x900064311118,0x8b0062321117,0x900066331117,0x860060331116,0x850062341215,0x800060351214,0x850064361214,0x7b005e361213,0x77005c371212,0x73005a381211,0x78005f391211,0x6f0058391210,0x6d00593a130f,0x6900583b130e,0x6000503b130d,0x5500483b130c,0x5c004f3c130c]
  | 20 => #[0x5200473c130b,0x5000463d130a,0x45003d3d1309,0x43003d3e1308,0x3900343e1407,0x2e002b3f1405,0x21001f3f1404,0x3f1500,0x3f1501,0x3f1502,0x10000e3f1503,0x3e1503,0x3e1504,0x1e001b3e1505,0x2e002a3e1506,0x1c00193d1506,0x2f002a3d1607,0x31002b3c1608,0x3f00383c1609,0x4b00423c160a,0x4200393b160a,0x4f00443b160b,0x5200463a160c,0x57004939160d,0x62005239160e,0x68005738170f,0x6d005a371710,0x72005d361711,0x780061351712,0x7d0064341713,0x830067331714,0x88006a321715,0x860069311815,0x910071311816,0x970074301817,0x9200702f1817,0x9d00782f1818,0x9900742e1818,0x9f00772d1819,0x9b00742c1819,0xa100772b181a,0xa8007b2a181b,0xb2008229191c,0xae007f28191c,0xb5008227191d,0xb1007f26191d,0xad007c25191d,0xb8008325191e,0xb4008024191e,0xb0007c23191e,0xbb0084221a1f,0xb70081211a1f,0xab007a201b1e,0xaf007e211b1e,0xa30075211b1d,0xa70079221b1d,0x9b0070221b1c,0x9f0074231b1c,0x850064251c19,0x8a0068261c19,0x7d005e261c18,0x820063271c18,0x740058271c17,0x7a005d281c17]
  | 21 => #[0x6c0051281c16,0x63004b291c15,0x5900442a1c14,0x61004a2b1c14,0x50003c2b1c13,0x311d0d,0x321d0c,0x331d0b,0x341d0a,0x351d0a,0x351d09,0x361d08,0x371d07,0x381d06,0x391d06,0x391d05,0x4d004b431e04,0x550052431e05,0x62005e441e06,0x6e006a451e07,0x760070451e08,0x7d0076451e09,0x890080461e0a,0x900086461e0b,0x11700d9431f1d,0x11500d7421f1d,0x11900d8401f1e,0x11700d63f1f1e,0x11f00da3f1f1f,0x11d00d83e1f1f,0x11500d33b1f1f,0xf900d1541c15,0x10000d3541c16,0x10900d7551c17,0x11200db561c18,0x11800dd561c19,0x11a00de571c19,0x12100e0571c1a,0x12300e1581c1a,0x13f00e2591b1e,0x14600e3591b1f,0x14400e3581b1f,0x13e00dc561a1f,0x13d00dc551a1f,0x13400da541a1e,0x13200d9531a1e,0x13000d9521a1e,0x12900d7521a1d,0x11a00cf4f191c,0x11100cc4e191b,0x10800c94d191a,0x10600c74c191a,0xff00c54c1919,0xfd00c44b1919,0xf300c04a1918,0xea00bb491917,0xd500ae471815,0xcc00a8461814,0xc200a2451813,0xba009e451812,0xb7009b441812,0xb00097441811,0xa6008f431810,0x9e008a43180f]
  | 22 => #[0x9b008742180f,0x8a007b42170d,0x7e007141170c,0x76006b41170b,0x6e006541170a,0x69006040170a,0x610059401709,0x580052401708,0x4f004a401707,0x3c00383f1706,0x30002d3f1605,0x2200203f1604,0x11000f3f1603,0x3f1602,0x3f1601,0x401300,0x10000f401301,0x1c001b401302,0x260025401303,0x30002e401304,0x3a0037401305,0x42003e401206,0x4a0045411206,0x52004c411207,0x5a0052411208,0x610058411209,0x6e006242120a,0x75006842120b,0x81007043120c,0x7f006e43110c,0x86007343110d,0x91007a44110e,0x98007e44110f,0x9b008145110f,0xa20084451110,0xab0089461111,0xb5008e471112,0xbe0092481113,0xc2008f481014,0xc50091491014,0xcb0092491015,0xcd00934a1015,0xd600954b1016,0xdc00964b1017,0xde00974c1017,0xe400974c1018,0xe600984d1018,0xe900914d0f19,0xec00914e0f19,0xee00914f0f19,0xf300914f0f1a,0xf60091500f1a,0xfd0095510f1b,0x1050099520f1c,0x103009d530e1c,0x109009d530e1d,0x10a00a1540e1d,0x10c00a5550e1d,0x11200a5550e1e,0x11300a9560e1e,0x11500ad570e1e,0x11100ad570d1e,0x11800b1580d1f,0x11900b5590d1f]
  | 23 => #[0x11b00b85a0d1f,0x11600b85a0c1f,0x11800bc5b0c1f,0x11300bc5b0b1f,0x10e00bc5b0b1e,0x10a00bc5b0b1d,0x10500bc5b0a1d,0xff00b85a0a1c,0xfb00b85a0a1b,0xf900b5590a1b,0xf500b5590a1a,0xef00b1580a19,0xeb00b1580919,0xe900ad570919,0xe500ad570918,0xdf00a9560917,0xd800a5550916,0xd200a1540915,0xce00a1540815,0xc8009d530814,0xc20099520813,0xbe0099520812,0xbb0095510812,0xb40090500811,0xb10090500711,0xaa008c4f0710,0xa400874e070f,0x9d00824d070e,0x95007d4c070d,0x8e00784b070c,0x8600724a070b,0x7c006c49060a,0x740066480609,0x6c005f470608,0x630058460607,0x5f0058460606,0x590050450606,0x4f0048440605,0x4a0048440504,0x360033420503,0x260024410502,0x240024410501,0x400500,0x3e0400,0x3d0401,0x3d0402,0x3c0403,0x3b0404,0x3a0405,0x3a0406,0x390306,0x390307,0x380308,0x380309,0x37030a,0x37020b,0x36020c,0x35020d,0x35020e,0x35020f,0x340210,0x340211,0x340111,0x340112]
  | 24 => #[0x340113,0x340114,0x340115,0x340016,0x340017,0x340018,0x340019,0x350019,0x35001a,0x36001b,0x36001c,0x37001c,0x37001d,0x38001d,0x39001e,0x3a001e,0x3b001e,0x8a005f47021d,0x89005f47021c,0x8a006648021c,0x89006648021b,0x8b006c49021b,0x8a006c49021a,0x89006c490219,0x9b006c490319,0x9d00724a0319,0x9b00724a0318,0x9900724a0317,0xa100724a0416,0x9e00724a0415,0x9b00724a0414,0x9800724a0413,0x9500724a0412,0x9200724a0411,0x9700724a0511,0x9400724a0510,0x8d006c49050f,0x89006c49050e,0x81006648050d,0x7d006648050c,0x80006648060c,0x78005f47060b,0x74005f47060a,0x6b0058460609,0x670058460608,0x5d0050450607,0x540048440706,0x500048440705,0x44003e430704,0x40003e430703,0x370034420703,0x270026410702,0x240024410701,0x400700,0x3e0800,0x3d0801,0x3d0802,0x3c0803,0x3a0804,0x390905,0x380906,0x370907,0x360908,0x350909]
  | 25 => #[0x35090a,0x34090a,0x330a0b,0x320a0c,0x310a0d,0x300a0e,0x300a0f,0x2f0a0f,0x2e0a10,0x2e0a11,0x2d0b11,0x2c0b12,0x2b0b13,0x2b0b14,0x2a0b14,0x290b15,0x280b16,0x23000b280c17,0x270c17,0x2f0012270c18,0x1e0008260c18,0x390017260c19,0x2c000f250c19,0x42001e240d1a,0x4b0023230d1b,0x5b002d230d1c,0x530027220d1c,0x620031220d1d,0x5b002c210d1d,0x630033210e1d,0x71003b210e1e,0x7e0043210e1f,0x89004d220f1f,0x8e0051230f1f,0x98005a24101f,0x9d005d25101f,0x97005b26101e,0x9b005e27101e,0xa4006728111e,0x9a006128111d,0x9e006529111d,0xa200682a111d,0x9d00662b111c,0xa100692c111c,0x9700632c111b,0x9c00672d111b,0x9a00692e121a,0x9500672f1219,0x99006b301219,0x940068311218,0x98006c321218,0x8f0066321217,0x93006a331217,0x8a0064331216,0x880066341315,0x8c006a351315,0x830064351314,0x880068361314,0x7e0061361313,0x79005f371312,0x75005d381311,0x7b0062391311,0x71005b391310,0x6f005c3a140f]
  | 26 => #[0x6b005a3b140e,0x6100523b140d,0x57004a3b140c,0x5e00513c140c,0x5400483c140b,0x5100473d140a,0x46003e3d1409,0x45003e3e1408,0x3a00353e1507,0x2f002c3f1505,0x2200203f1504,0x3e1604,0x1f001c3e1605,0x2f002b3e1606,0x3e00383d1708,0x4a00423d1709,0x4d00443c170a,0x5000463b170b,0x5b00503b170c,0x5f00523a170d,0x6a005b3a170e,0x6e005d39170f,0x730060381710,0x7d0068381711,0x780063371711,0x7f0068361812,0x84006b351813,0x8f0073351814,0x8a006f341814,0x900072331815,0x950075321816,0x9b0078311817,0xa1007b301818,0xaa00822f1919,0xa6007e2e1919,0xa2007b2d1919,0xac00822d191a,0xa8007e2c191a,0xb300852c191b,0xaf00822b191b,0xb600852a191c,0xbc008929191d,0xb9008628191d,0xbc008626191e,0xbf008a261a1e,0xbb0087251a1e,0xc3008b241a1f,0xbf0088231a1f,0xbb0085211b1f,0xb70082201b1f,0x96006f231c1b,0x8e0069241c1a,0x361d09,0x3a1d05,0x810079461d09,0x8c0083471d0a,0x930089471d0b,0x9e0092481e0c,0xa50098481e0d,0xad009d481e0e,0xb700a5491e0f,0xbe00aa491e10,0xc600af491e11,0xcd00b4491e12]
  | 27 => #[0xd400b8491e13,0xdc00bd491e14,0xe300c1491e15,0xeb00c5491e16,0xf200c9491e17,0xfa00cd491e18,0xf800cb481e18,0xff00cf481e19,0x10500d1471e1a,0x10d00d5471e1b,0x10b00d3461e1b,0x11300d6461e1c,0x11100d5451e1c,0x11900d8451e1d,0x11700d7441e1d,0x11d00d9431e1e,0x11b00d7421e1e,0x12100d9411e1f,0x11f00d8401e1f,0x10500c7391e1e,0x10200c5381e1e,0xf600bf371e1d,0xf300bc361e1d,0xf100ba351e1d,0xe700b5351e1c,0xe400b2341e1c,0xdb00ad341e1b,0xd200a7341e1a,0xcc00a1331d1a,0xc2009b331d19,0xb90095331d18,0xab008a321d17,0xa00083321d16,0x96007b321d15,0x8b0072321d14,0x900077331d14,0x84006e331d13,0x790065331d12,0x6c005b331d11,0x660056341d10,0x58004a341d0f,0x49003c341d0e,0x410036351d0d,0x2c0023351d0c,0x390030361d0c,0x22001a361d0b,0x361d0a,0x15000f371d0a,0x371d09,0x381d08,0x381d07,0x3a1d06,0x3b1d04,0x3c1c03,0x3d1c02,0x3d1c01,0x3e1c00,0x3f1c00,0x401c00,0x240024411c01,0x360036421c02,0x460044431c03,0x530051441c04,0x5a0057441c05]
  | 28 => #[0x660063451c06,0x6b0068461c06,0x770072471c07,0x7d0077471c08,0x880080481c09,0x920089491c0a,0x9d00924a1c0b,0xa6009a4b1c0c,0xaa009d4c1c0c,0xb000a14c1c0d,0xb900a74d1b0e,0xc200ae4e1b0f,0xcb00b44f1b10,0xd400ba501b11,0xdd00bf511b12,0xe000c1521b12,0xe600c5521b13,0xef00c9531b14,0xf800ce541b15,0xfa00cf551b15,0x10100d2551b16,0x10900d5561b17,0x11000d7561b18,0x11200d9571b18,0x11700d6571a19,0x11900d7581a19,0x12000d9581a1a,0x12100da591a1a,0x12800db591a1b,0x13100dc5a1a1c,0x13700dd5a1a1d,0x13e00de5a1a1e,0x13e00d85b191e,0x13c00d85a191e,0x14300d85a191f,0x14100d859191f,0x13f00d858191f,0x13d00d258181f,0x13b00d257181f,0x13900d156181f,0x13300d156181e,0x13100d055181e,0x12f00d054181e,0x12600ce53181d,0x12400c953171d,0x12200c852171d,0x11900c751171c,0x11700c650171c,0x11100c550171b,0x10f00c44f171b,0x10600c14e171a,0xfd00be4d1719,0xfb00bd4c1719,0xf400bb4c1718,0xf200ba4b1718,0xe700b24a1617,0xde00ae491616,0xd700ab491615,0xd400aa481615,0xcd00a7481614,0xcb00a5471614,0xc400a1471613,0xba009b461612,0xb00095451611]
  | 29 => #[0xa5008c441510,0x9a008443150f,0x93008043150e,0x80007242150c,0x6c006241150a,0x63005b411409,0x55004e401408,0x4d0047401407,0x44003f401406,0x3b0037401405,0x31002f401404,0x270025401403,0x5f0057421208,0x67005d421209,0x73006743120a,0x7a006c43120b,0x83007244110c,0x8a007644110d,0x94007d45110e,0x9e008346110f,0xa50086461110,0xae008b471111,0xb80090481112,0xc10094491113,0xc700924a1014,0xd000944b1015,0xd800964c1016,0xe000974d1017,0xe900984e1018,0xf00091500f19,0xf80095510f1a,0xff0099520f1b,0x107009d530f1c,0x10500a1540e1c,0x10e00a9560e1d,0x11700b1580e1e,0x11300b1580d1e,0x11d00bc5b0d1f,0x11a00bf5c0c1f,0x11400bf5c0b1f,0x11000bf5c0b1e,0x10100bc5b0a1c,0xae008c4f0711,0xa100824d070f,0x8a00724a070c,0x78006648060a,0x3e0401,0x3b0405,0x3a0306,0x390308,0x38030a,0x37020c,0x36020d,0x36020e,0x36020f,0x350210,0x350211,0x350111,0x350112,0x350113,0x350114,0x350115,0x350016,0x350017]
  | 30 => #[0x360018,0x360019,0x37001a,0x37001b,0x38001b,0x38001c,0x39001c,0x39001d,0x3a001d,0x3c001e,0x3d001e,0x48004844001f,0x50005045001f,0x66005846011e,0x66005f47011e,0x66006648011d,0x8c006c49021d,0x8c006c49021c,0x8d00724a021c,0x8c00724a021b,0x8b00724a021a,0x8d00784b021a,0x8c00784b0219,0x9f00784b0319,0x9e00784b0318,0x9c00784b0317,0xa6007d4c0416,0xa4007d4c0415,0xa100784b0415,0x9e00784b0414,0x9b00784b0413,0x9800784b0412,0x9500784b0411,0x9a00784b0511,0x9000724a050f,0x85006c49050d,0x81006c49050c,0x7c006648060b,0x70005f470609,0x5a0050450706,0x3c0802,0x6a0038220e1d,0x770040220e1e,0xa1006026101f,0xa5006327101f,0x9f006128101e,0xa3006429101e,0xa8006a29111e,0xa7006b2b111d,0xa5006c2d111c,0xa0006a2e111b,0xa4006d2f111b,0x9b00682f111a,0xa2007030121a,0x9d006e311219,0xa10071321219,0x9c0070331218,0x98006e341217,0x93006c351216,0x91006e361315,0x8c006c371314,0x88006a381313,0x7f0064381312,0x840068391312]
  | 31 => #[0x8000673a1311,0x7700603a1310,0x7500613b140f,0x7100603c140e,0x6800593c140d,0x6500573d140c,0x5b00503d140b,0x59004f3e140a,0x4f00473e1409,0x45003f3f1507,0x3a00363f1506,0x401500,0x3e1603,0x1e001a3d1606,0x32002d3c1708,0x4000393c1709,0x44003b3b170a,0x5400483a170c,0x58004b39170d,0x64005539170e,0x7a0063351812,0x7f0067341813,0x85006a331814,0x8b006d321815,0x9d00772c1919,0xa4007b2b191a,0xab007e2a191b,0xb70084241a1e,0xb40080231a1e,0x331d0c,0x341d0b,0x371d08,0xc9009e321d1a,0xbf0098321d19,0xbb0095311d19,0xb1008e311d18,0xa70087311d17,0x9c007f311d16,0x910077311d15,0x86006e311d14,0x7f0069321d13,0x73005f321d12,0x660055321d11,0x5f004f331d10,0x500042331d0f,0x36002c341d0d,0x351d0b,0x96008d4a1c0a,0xc500b04f1b0f,0x10700d4551b17,0x12f00dc591a1c,0x13e00d757191f,0x13800d155181f,0x12d00cf53181e,0x12400ce52181d,0x12000c851171d,0x11600c54f171c,0x10d00c34e171b,0x10400c04d171a,0xf900bc4b1719,0xf000b84a1718,0xe400b1491617,0xe200af481617,0xdb00ac481616]
  | 32 => #[0xd200a8471615,0xc800a2461614,0xbe009d451613,0xb70099451612,0xad0092441611,0xa10089431510,0x97008142150f,0x8f007c42150e,0x88007742150d,0x7c006e41150c,0x74006841150b,0x67005d40150a,0x5e0055401409,0x3900353f1406,0x3c003a411704,0x440041411705,0x5b0056421707,0x63005c421708,0x6b0063421709,0x76006c43160a,0x82007644160b,0x89007b44160c,0x8d007e45160c,0x94008345160d,0x9e008b46160e,0xa5008f46160f,0xaf0096471610,0xb9009c481611,0xc1009f491512,0xca00a54a1513,0xd100a74a1514,0xd300a94b1514,0xdc00ad4c1515,0xe500b14d1516,0xec00b24d1517,0xee00b44e1517,0xf400b14f1418,0xfd00b3501419,0xff00b4511419,0x10700b552141a,0x11000b653141b,0x11800b754141c,0x11700b055131c,0x11d00b055131d,0x11f00b056131d,0x12100b057131d,0x12800b158131e,0x12a00b559131e,0x13000bc5b121f,0x12d00bc5b111f,0x12f00bf5c111f,0x12900bf5c111e,0x11f00bc5b101d,0x10100b1580f19,0xbb00874e0d11,0xab007f4c0d0f,0x9d007d4b0d0d,0x6e0062460c08,0x580050440b06,0x3e0a01,0x3b0a05,0x3a0906,0x390908,0x390909]
  | 33 => #[0x38090a,0x38090b,0x37090c,0x37080c,0x37080d,0x1b000b37080e,0x2e001837080f,0x1d000c36080f,0x300018360810,0x3e0021360811,0x37001a360711,0x430022360712,0x4d0027360713,0x57002c360714,0x600030360715,0x680034360716,0x6e0032370617,0x750034370618,0x7c0035370619,0x800037380619,0x86003938061a,0x82003139051a,0x87003239051b,0x9100333a051c,0x9400343b051c,0x9900343b051d,0x91002b3c041d,0x98002b3d041e,0x9c002c3e041e,0x9f002c3f041e,0xa2002c3f041f,0x96002140031f,0x98002441031f,0x9a003342031f,0x9c003e43031f,0x88004844021f,0x89005045021f,0x8a005846021f,0x8b005f47021f,0x66006648011e,0x6c006c49011e,0x6c006c49011d,0x7200724a011d,0x7200724a001d,0x7800784b001c,0x7800784b001b,0x7d007d4c001b,0x7d007d4c001a,0x7d007d4c0019,0x7d007d4c0018,0x8200824d0018,0x8200824d0017,0x7d007d4c0017,0x8200824d0016,0x7d007d4c0015,0x7d007d4c0014,0x7d007d4c0013,0x7d007d4c0012,0x7800784b0011,0x7800784b0010,0x7800784b000f,0x7200724a000f,0x7200724a000e,0x6c006c49000d]
  | 34 => #[0x6c006c49000c,0x66006648000b,0x66006648000a,0x5f005f470009,0x580058460007,0x1e000522081d,0x37000f22081e,0x42001423081e,0x50001e23091e,0x5d002523091f,0x64002924091f,0x790038260a1f,0x7e003b270a1f,0x83003e280a1f,0x810041280b1e,0x860045290b1e,0x8b00482a0b1e,0x8f004b2b0b1e,0x8600462b0b1d,0x8b004a2c0b1d,0x90004c2d0b1d,0x9100522e0c1c,0x9600552f0c1c,0x8d00512f0c1b,0x910054300c1b,0x8d0053310c1a,0x8e0058320d19,0x92005c330d19,0x8e005b340d18,0x8b005a350d17,0x8f005e360d17,0x870059360d16,0x830059370d15,0x87005e370e15,0x83005d380e14,0x80005c390e13,0x770057390e12,0x7c005c3a0e12,0x7400563a0e11,0x79005b3b0e11,0x7100563b0e10,0x7000593c0f0f,0x6e00593d0f0e,0x6500533d0f0d,0x5c004d3d0f0c,0x6300533e0f0c,0x5b004d3e0f0b,0x5200463e0f0a,0x5200483f1009,0x4900413f1008,0x40003a3f1007,0x3600313f1006,0x2f002c401004,0x250023401003,0x1b001a401102,0xf000f401101,0x401100,0x3e1102,0x3d1104,0x3d1205,0x3c1206,0x1600113c1207,0x1700113b1208,0x2c00243b1209]
  | 35 => #[0x2f00263a120a,0x33002839120b,0x44003839130c,0x3a002e38130c,0x48003a38130d,0x4d003d37130e,0x52004036130f,0x570043351310,0x5c0046341311,0x610049331312,0x5d0047321412,0x6a0050321413,0x700054311414,0x6a004e301414,0x760057301415,0x7000522f1415,0x7600552e1416,0x82005e2e1417,0x7c00592d1417,0x83005d2c1418,0x8d00642b1519,0x8800602a1519,0x8e006429151a,0x89006028151a,0x95006728151b,0x90006327151b,0x97006726151c,0x93006325151c,0x9e006c24161d,0x99006823161d,0xa1006c22161e,0x9c006821161e,0xa4006c20161f,0x331a0c,0x341a0b,0x361b09,0x371b08,0x381b07,0x3a1b05,0x3b1b04,0x340033411b03,0x450044421c04,0x5c0058431c06,0x690064441c07,0x70006a441c08,0x780070441c09,0x83007b451c0a,0x8b0080451c0b,0x920086451c0c,0x9d008f461c0d,0xa50095461c0e,0xac009a461c0f,0xb4009f461c10,0xbb00a4461c11,0xc200a9461c12,0xca00ad461c13,0xd200b2461c14,0xd000b2451d14,0xd800b6451d15,0xe000bb451d16,0xe800bf451d17,0xe500bd441d17,0xed00c1441d18,0xf500c5441d19]
  | 36 => #[0xf300c4431d19,0xf800c6421d1a,0x10000ca421d1b,0xfe00c8411d1b,0x10600cc411d1c,0x10400ca401d1c,0x10a00cc3f1d1d,0x10700ca3e1d1d,0x10d00cc3d1d1e,0x10a00ca3c1d1e,0x10800c83b1d1e,0x10e00ca3a1d1f,0x10b00c8391d1f,0x10800c6381d1f,0x10600c4371d1f,0x10600c5361e1f,0x10300c3351e1f,0x10000c1341e1f,0xfd00bf331e1f,0xf400ba331e1e,0xf100b8321e1e,0xee00b6311e1e,0xe500b0311e1d,0xe100ae301e1d,0xd800a8301e1c,0xd400a52f1e1c,0xca009f2f1e1b,0xc000982f1e1a,0xbd00952e1e1a,0xb2008e2e1e19,0xa700862e1e18,0x9c007e2e1e17,0x9500792f1e16,0x8a00702f1e15,0x7e00672f1e14,0x71005c2f1e13,0x690056301e12,0x5a004a301e11,0x610051311e11,0x520043311e10,0x400033311e0f,0x4a003d321e0f,0x36002b321e0e,0x2b0021331e0d,0x331e0c,0x341e0b,0x351e0a,0x361e09,0x371e07,0x381e06,0x391e05,0x3c1e02,0x370036421e02,0x770072471d07,0x10800d9541d17,0x11100dd551d18,0x12100e3561d1a,0x12a00e6571d1b,0x12800e2571c1b,0x12f00e3571c1c,0x13600e5571c1d,0x13800e5581c1d,0x13e00e6571c1e,0x14300e6561c1f]
  | 37 => #[0x14100e6551c1f,0x14000e5541c1f,0x13d00e0541b1f,0x13c00df531b1f,0x13a00df521b1f,0x13100dd511b1e,0x12f00dc501b1e,0x12d00db4f1b1e,0x12600d94f1b1d,0x12400d84e1b1d,0x12200d74d1b1d,0x11b00d54d1b1c,0x11900d44c1b1c,0x10f00d04b1b1b,0x10b00cb4a1a1b,0x10400c94a1a1a,0x10200c7491a1a,0xfa00c4491a19,0xf800c3481a19,0xef00be471a18,0xe500b9461a17,0xdb00b3451a16,0xd300af451a15,0xd100ad441a15,0xc900a9441a14,0xc700a6431a14,0xbe00a0431913,0xb6009b431912,0xb30098421912,0xab0093421911,0xa80091411911,0xa0008b411910,0x98008641190f,0x95008240190f,0x8d007c40190e,0x85007640190d,0x7c007040190c,0x77006b3f190c,0x6e00643f190b,0x65005c3f190a,0x5b00533f1809,0x51004b3f1808,0x4700423f1807,0x3b0039411604,0x440041411605,0x5b0055421607,0x62005c421608,0x6a0062421609,0x76006b43150a,0x81007444150b,0x88007944150c,0x8c007d45150c,0x93008245150d,0x9d008946150e,0xa4008d46150f,0xae0094471510,0xb8009a481511,0xbf009c491412,0xc900a14a1413,0xcf00a44a1414,0xd200a54b1414,0xda00a94c1415,0xe300ac4d1416,0xea00ae4d1417]
  | 38 => #[0xec00af4e1417,0xf200ac4f1318,0xfb00ad501319,0xfd00ae511319,0x10500af52131a,0x10d00af53131b,0x11500b054131c,0x11400a955121c,0x11a00a955121d,0x11c00a956121d,0x11e00ad57121d,0x12500b158121e,0x12700b559121e,0x12900bc5b101f,0x12b00bf5c101f,0x12600bf5c101e,0x11b00bc5b0f1d,0xfe00b1580e19,0xb900874e0c11,0xa9007d4c0c0f,0x9a00784b0b0d,0x6c005d460a08,0x57004f440a06,0x3e0901,0x3b0805,0x390808,0x390709,0x38070a,0x38070b,0x37070c,0x37070d,0xa000137070e,0x26001137070f,0x36060f,0x1a0008360610,0x2d0012360611,0x3a001a360612,0x460020360613,0x4f0025360614,0x46001c360514,0x4f0020360515,0x570023360516,0x650029370517,0x6c002b370518,0x610022370418,0x680023370419,0x6d0025380419,0x73002638041a,0x77002739041a,0x7d002839041b,0x8500293a041c,0x78001f3a031c,0x7c00203b031c,0x8000203b031d,0x8300203c031d,0x7600163d021e,0x7900163e021e,0x7c00163f021e,0x63003342011f,0x64003e43011f,0x65004844011f,0x65005045011f,0x58005846001f,0x5f005f47001f]
  | 39 => #[0x5f005f47001e,0x66006648001e,0x6c006c49001e,0x6c006c49001d,0x7d007d4c0115,0x7d007d4c0114,0x7d007d4c0113,0x7d007d4c0112,0x7800784b0111,0x8300784b0211,0x8200784b0210,0x8000784b020f,0x7d00724a020f,0x7b00724a020e,0x76006c49020d,0x74006c49020c,0x6e006648020b,0x70006648030a,0x69005f470309,0x5d0058460307,0x560050450406,0x500021220b1d,0x5e002a220b1e,0x65002e230b1e,0x6e0036230c1e,0x7a003c230c1f,0x7f0040240c1f,0x90004e260d1f,0x940051270d1f,0x980054280d1f,0x950055280e1e,0x990058290e1e,0x9d005b2a0e1e,0xa1005e2b0e1e,0x98005a2b0e1d,0x9c005d2c0e1d,0xa100602d0e1d,0xa100642e0f1c,0xa500672f0f1c,0x9c00632f0f1b,0xa00066300f1b,0x9b0065310f1a,0x960063320f19,0x9f006b331019,0x9a006a341018,0x960069351017,0x9a006c361017,0x910068361016,0x8d0066371015,0x890065381014,0x8c0069381114,0x880068391113,0x7f0062391112,0x8400673a1112,0x7b00613a1111,0x8100653b1111,0x7800603b1110,0x75005f3c110f,0x7300603d120e,0x6b005a3d120d,0x6200533d120c,0x6800593e120c,0x5f00533e120b,0x56004c3e120a]
  | 40 => #[0x55004c3f1209,0x4b00443f1208,0x42003c3f1207,0x3900343f1306,0x3e1402,0x3d1404,0x3d1405,0x3c1406,0x1d00183c1507,0x1f00193b1508,0x32002b3b1509,0x36002d3a150a,0x3a003039150b,0x48003c39150c,0x3e003338150c,0x4d003f38150d,0x51004237150e,0x57004536150f,0x5e004c351610,0x64004f341611,0x6a0053331612,0x63004d321612,0x6f0057321613,0x75005a311614,0x700055301614,0x7c005e301615,0x7600592f1615,0x7f00602e1716,0x8b00692e1717,0x8600642d1717,0x8c00682c1718,0x93006c2b1719,0x8e00682a1719,0x95006c29171a,0x91006828171a,0x9c007028171b,0x9b007027181b,0xa2007426181c,0x9e007025181c,0xa5007424181d,0xa1007123181d,0xa9007522181e,0x331c0c,0x341c0b,0x361c09,0x371c08,0x381c07,0x3a1c05,0x350034411d03,0x460044421d04,0x5c0059431d06,0x690064441d07,0x71006b441d08,0x780071441d09,0x84007b451d0a,0x8c0081451d0b,0x930087451d0c,0x940088451e0c,0x9f0092461e0d,0xa70097461e0e,0xae009d461e0f,0xb600a2461e10,0xbd00a7461e11,0xc500ac461e12]
  | 41 => #[0xcd00b1461e13,0xd400b6461e14,0xd200b4451e14,0xd900b9451e15,0xe100bd451e16,0xe900c2451e17,0xe700c0441e17,0xef00c4441e18,0xf700c8441e19,0xf400c6431e19,0xfa00c9421e1a,0x10200cd421e1b,0x10000cb411e1b,0x10800cf411e1c,0x10600cd401e1c,0x10c00cf3f1e1d,0x10900cd3e1e1d,0x10f00cf3d1e1e,0x10d00cd3c1e1e,0x10a00cb3b1e1e,0x10800c9361f1f,0x10500c7351f1f,0x10200c5341f1f,0x10000c3331f1f,0xf600be331f1e,0xf300bb321f1e,0xf100b9311f1e,0xe700b3311f1d,0xe400b1301f1d,0xda00ab301f1c,0xd700a82f1f1c,0xcd00a22f1f1b,0xc3009b2f1f1a,0xbf00982e1f1a,0xb400902e1f19,0xaa00892e1f18,0x9e00802e1f17,0x98007c2f1f16,0x8c00732f1f15,0x8000692f1f14,0x6b0059301f12,0x630053311f11,0x770073471e07,0x12200d44e1a1d,0x12000d34d1a1d,0x11800d14d1a1c,0x11600d04c1a1c,0x10d00cc4b1a1b,0xe300b6461917,0xd900b0451916,0xd200ad451915,0xcf00aa441915,0xc800a6441914,0xc500a4431914,0x8c007b40180e,0x83007540180d,0x7b006e40180c,0x7600693f180c,0x6d00623f180b,0x64005b3f180a,0x3b0039411504,0x430040411505,0x5a0054421507,0x62005b421508]
  | 42 => #[0x690061421509,0x75006a43140a,0x80007344140b,0x87007844140c,0x8b007b45140c,0x92008045140d,0x9c008746140e,0xa3008b46140f,0xad0091471410,0xb50094481311,0xbe0099491312,0xc7009e4a1313,0xcd00a04a1314,0xd000a14b1314,0xd900a54c1315,0xe100a84d1316,0xe700a94d1317,0xe800a44e1217,0xf000a64f1218,0xf800a7501219,0xfa00a7511219,0x10200a852121a,0x10a00a853121b,0x10f00a154111c,0x11100a555111c,0x11700a555111d,0x11900a956111d,0x11b00ad57111d,0x12000ad57111e,0x12200b158111e,0x11f00b158101e,0x12000b559101e,0x12500bc5b0f1f,0x12700bf5c0f1f,0x12300bf5c0e1f,0x11e00bf5c0e1e,0x11700bc5b0e1d,0xfa00b1580d19,0xd9009d530c15,0xb9008c4f0b11,0xb400874e0a11,0xa5007d4c0a0f,0x9800784b0a0d,0x6b0059460908,0x56004d440906,0x3e0701,0x3b0705,0x3a0606,0x390608,0x390609,0x38060a,0x38060b,0x37060c,0x37050c,0x37050d,0x37050e,0x37050f,0x36050f,0x360510,0x200009360511,0x360411,0x200008360412,0x2f000e360413,0x3a0013360414]
  | 43 => #[0x440017360415,0x4c001a360416,0x4d0016370317,0x540018370318,0x5a0019370319,0x60001b380319,0x4e0010380219,0x53001138021a,0x59001339021a,0x5d001339021b,0x6500143a021c,0x6a00153b021c,0x6d00153b021d,0x54000a3c011d,0x59000b3d011e,0x5b000b3e011e,0x5e000b3f011e,0x7800784b011b,0x7d007d4c011b,0x7d007d4c011a,0x7d007d4c0119,0x7d007d4c0118,0x8e00824d0218,0x8d00824d0217,0x8c007d4c0217,0x8d00824d0216,0x8a007d4c0215,0x89007d4c0214,0x88007d4c0213,0x93007d4c0312,0x8e00784b0311,0x8c00784b0310,0x8900784b030f,0x8c00724a040f,0x8800724a040e,0x81006c49040d,0x7e006c49040c,0x77006648040b,0x73006648040a,0x6b005f470409,0x610058460507,0x700039220d1e,0x75003d230d1e,0x910051250e1f,0x960054260e1f,0x9a0057270e1f,0xa0005d270f1f,0xa40060280f1f,0x9a005b280f1e,0x9e005f290f1e,0xa300622a0f1e,0xa700642b0f1e,0x9d00602b0f1d,0xa600682c101d,0xaa006b2d101d,0xa5006a2e101c,0xa9006d2f101c,0xa000682f101b,0xa4006b30101b,0x9f006a31101a,0xa3006f31111a,0x9e006d321119,0xa20070331119,0x9d006f341118]
  | 44 => #[0x99006d351117,0x9d0071361117,0x94006c361116,0x93006e371215,0x8f006d381214,0x8a006b391213,0x820065391212,0x86006a3a1212,0x7e00643a1211,0x8300683b1211,0x7a00633b1210,0x7800643c130f,0x7500633d130e,0x6c005c3d130d,0x6300553d130c,0x6a005b3e130c,0x6100553e130b,0x57004d3e130a,0x56004d3f1309,0x4c00453f1308,0x44003e3f1407,0x1c001b401402,0x100010401401,0x3e1502,0x3d1504,0x3d1505,0x3c1506,0x1f001a3c1607,0x21001c3b1608,0x34002d3b1609,0x37002f3a160a,0x3c003239160b,0x4a003e39160c,0x41003538160c,0x4f004138160d,0x54004537160e,0x5b004b36170f,0x60004e351710,0x660052341711,0x6c0056331712,0x660050321712,0x72005a321713,0x78005d311714,0x720058301714,0x7e0061301715,0x7c00602f1815,0x8200642e1816,0x8e006c2e1817,0x8900682d1817,0x8f006c2c1818,0x9600702b1819,0x92006c2a1819,0x98007029181a,0x94006c28181a,0x9f007428181b,0xa6007826191c,0xa1007425191c,0xa9007824191d,0xa5007523191d,0xac007922191e,0xa8007621191e,0x460044421e04,0x5c0059431e06,0x690065441e07]
  | 45 => #[0x71006b441e08,0x790072441e09,0x85007c451e0a,0x8c0082451e0b,0x10e00d23f1f1d,0x10b00d03e1f1d,0x10f00d13c1f1e,0x10c00cf3b1f1e,0xf700cf531c15,0x10700d6541c17,0x11000da551c18,0x11f00df561c1a,0x13b00e1571b1e,0x13b00db541a1f,0x13900da531a1f,0x13700da521a1f,0x12e00d8511a1e,0x12d00d7501a1e,0x12b00d64f1a1e,0x12300d54f1a1d,0x11400cb4c191c,0x10b00c84b191b,0x10900c74a191b,0x10200c54a191a,0x10000c349191a,0xf800c1491919,0xf600bf481919,0xed00bb471918,0xd000aa451815,0xce00a8441815,0xc600a4441814,0xc400a1431814,0xbc009d431813,0xb50099431812,0xb20096421812,0xaa0091421811,0xa7008e411811,0x9f0089411810,0x97008441180f,0x94008140180f,0x82007340170d,0x7a006d40170c,0x7500683f170c,0x6c00613f170b,0x63005a3f170a,0x5a00523f1709,0x50004a3f1708,0x4600413f1707,0x3a0038411304,0x42003f411305,0x580052421207,0x7e007044120b,0x85007444120c,0x87007645110c,0x8e007945110d,0x98008046110e,0xa2008647110f,0xa80089471110,0xb1008e481111,0xba0092491112,0xc300964a1113,0xca00934b1014,0xd200954c1015,0xdb00974d1016]
  | 46 => #[0xe300984e1017,0xeb00994f1018,0xf20095510f19,0xfa0099520f1a,0x101009d530f1b,0x10300a1540f1b,0x10900a1540f1c,0x10b00a5550f1c,0x10700a5550e1c,0x11000ad570e1d,0x11900b5590e1e,0x11500b5590d1e,0x11e00bf5c0d1f,0x10c00bf5c0b1d,0xe300a9560918,0xdc00a5550917,0xc50099520814,0xb80090500812,0xa800874e0710,0x99007d4c070e,0x82006c49070b,0x3a0307,0x390309,0x38020b,0x37020d,0x37020e,0x37020f,0x360210,0x360211,0x360111,0x360112,0x360113,0x360114,0x360115,0x370016,0x370017,0x370018,0x380019,0x38001a,0x39001a,0x39001b,0x3a001c,0x3b001c,0x3b001d,0x3c001d,0x3e001e,0x3f001e,0x8d00724a021d,0x8e00784b021c,0x8d00784b021b,0x8e007d4c021b,0x8e007d4c021a,0x8d007d4c0219,0xa1007d4c0319,0xa200824d0318,0xa000824d0317,0xa900824d0416,0xa600824d0415,0xa1007d4c0414,0x9e007d4c0413,0x9b007d4c0412,0x98007d4c0411,0x9700784b0510,0x9300784b050f]
  | 47 => #[0x8c00724a050e,0x8900724a050d,0x84006c49060c,0x330033420702,0x530029240d1b,0x690035230d1d,0x70003c230e1d,0x7c0044230e1e,0x9c005a260f1f,0xa9006628101f,0xa800672a101e,0xb000702b111e,0xab006e2c111d,0xae00712d111d,0xa9006f2e111c,0xad00722f111c,0xa8007030111b,0xa7007331121a,0xa60075331219,0xa10073341218,0x9c0071351217,0x970070361216,0x960072371315,0x910070381314,0x8d006e391313,0x89006d3a1312,0x85006b3b1311,0x7c00653b1310,0x7a00663c140f,0x7700653d140e,0x6e005e3d140d,0x6b005d3e140c,0x6200563e140b,0x57004e3f1409,0x4d00473f1408,0x3d1605,0x35002e3b1709,0x47003e3a170b,0x4c004039170c,0x51004438170d,0x5d004e38170e,0x62005137170f,0x670054361710,0x6c0058351711,0x74005e341812,0x7a0062331813,0x800065321814,0x810064301815,0x8c006d301816,0x9400702d1818,0x9900732b1919,0xa000772a191a,0xa7007b29191b,0xa3007728191b,0xaa007b27191c,0xb0007d221a1e,0x200016311c0e,0x12000a321d0d,0x3e1d01,0x97008b461d0c,0x97008c461e0c,0xb900a5471e10,0xc000aa471e11,0xc800af471e12]
  | 48 => #[0xcf00b4471e13,0xd700b8471e14,0xde00bd471e15,0xe400bf461e16,0xeb00c4461e17,0xf300c8461e18,0xf100c6451e18,0xf900ca451e19,0xff00cc441e1a,0x10400ce431e1b,0x10d00d2431e1c,0x10b00d0421e1c,0x11100d3411e1d,0x10f00d1401e1d,0x11200d13e1e1e,0xf700bd341e1e,0xe800b3321e1d,0xdb00ab311e1c,0xd100a5311e1b,0xc4009b301e1a,0xc20098301d1a,0xb80092301d19,0xad008a301d18,0xa30083301d17,0x98007b301d16,0x8d0072301d15,0x810069301d14,0x7a0064311d13,0x6d005a311d12,0x5f004e311d11,0x580048321d10,0x48003a321d0f,0x3f0033331d0e,0x1a0012341d0c,0x60005d451c05,0x81007b481c08,0xb300a44d1c0d,0x12600da581a1b,0x12d00db581a1c,0x13600dc591a1d,0x13d00dd591a1e,0x13a00d859191e,0x13c00d756191f,0x13600d054181f,0x12b00ce52181e,0x12a00ce51181e,0x12300cd51181d,0x12100cc50181d,0x11e00c750171d,0x11c00c64f171d,0x11400c44e171c,0x11200c34d171c,0x10b00c24d171b,0x10900c14c171b,0x10200bf4c171a,0x10000be4b171a,0xf700bb4a1719,0xf400b9491719,0xed00b7491718,0xeb00b5481718,0xe000ad471617,0xd900ab471616,0xcf00a6461615,0xc600a0451614]
  | 49 => #[0xbc009a441613,0xb40096441612,0xb10094431612,0xaa0090431611,0x9e0086421510,0x93007e41150f,0x8b007941150e,0x84007441150d,0x78006a40150c,0x70006440150b,0x320031411303,0x50004c421206,0x65005d431208,0x6c0062431209,0x77006b44120a,0x89007845120c,0x92007d46110d,0xab008b481110,0xb40090491111,0xbd00944a1112,0xc600974b1113,0xcc00954c1014,0xd500964d1015,0xdd00984e1016,0xe500984f1017,0xed0099501018,0xef0099511018,0xf40099520f19,0xfc009d530f1a,0xfe00a1540f1a,0x10500a5550f1b,0x10d00a9560f1c,0x10900a9560e1c,0x11200b1580e1d,0x11600b85a0d1e,0x11b00c25d0c1f,0x11600c25d0b1f,0x11200c25d0b1e,0xcc009d530815,0xbf0095510813,0xb2008c4f0811,0x9200784b070d,0x530048440606,0x3d0403,0x3c0404,0x3b0406,0x3a0308,0x39030a,0x38020c,0x38020d,0x38020e,0x370210,0x370211,0x370111,0x370112,0x370113,0x370114,0x380115,0x380016,0x380017,0x390018,0x390019,0x3a0019,0x3a001a]
  | 50 => #[0x3b001b,0x3c001c,0x3d001c,0x3d001d,0x3e001d,0x40001e,0x24002441001e,0x66006648001f,0x6c006c49001f,0x7200724a011e,0x7800784b011e,0x7800784b011d,0x7d007d4c011d,0x8f007d4c021d,0x8f007d4c021c,0x8f00824d021c,0x8f00824d021b,0x8f00824d021a,0x8f00874e021a,0x8f00874e0219,0xa500874e0319,0xa400874e0318,0xa200874e0317,0xab00874e0416,0xa900874e0415,0xa300824d0414,0xa100824d0413,0x9e00824d0412,0x9d007d4c0511,0x9a007d4c0510,0x9000784b050e,0x8500724a050c,0x80006c49060b,0x4b0048440704,0x4b0024250d1a,0x620032240d1c,0x6f003a240d1d,0x760041240e1d,0x820048240e1e,0xad006929101f,0xb1006c2a101f,0xab006a2b101e,0xaf006d2c101e,0xb400722c111e,0xb200732e111d,0xb600762f111d,0xb1007530111c,0xb5007731111c,0xac007331111b,0xb0007632111b,0xa7007232111a,0xae007933121a,0xa90078341219,0xad007b351219,0xa50076351218,0xa90079361218,0xa00075361217,0xa40078371217,0xa00077381216,0x9a0075381315,0x9e0079391315,0x960074391314,0x9a00783a1314,0x9100723a1313]
  | 51 => #[0x8d00713b1312,0x8a00703c1311,0x81006a3c1310,0x7f006b3d140f,0x7400643e140d,0x68005c3f140b,0x6000563f140a,0x4e0048401507,0x3e1602,0x3d1604,0x3c1606,0x23001e3b1708,0x3900313a170a,0x3e003439170b,0x43003838170c,0x56004737170e,0x6e0059331812,0x74005d321813,0x7b0060311814,0x95006f2a1919,0x9c007329191a,0x9e007427191b,0x4e003c2d1c12,0x3a002c2f1c10,0xbe00952f1d1a,0xb4008e2f1d19,0xa500832e1d18,0xa900872f1d18,0x9e007f2f1d17,0x9300772f1d16,0x88006e2f1d15,0x7b00642f1d14,0x74005f301d13,0x670054301d12,0x580047301d11,0x500041311d10,0x28001e331d0d,0x3c1c02,0xff00d0541b16,0x11500d5561a19,0x11e00d8571a1a,0x12400d9571a1b,0x13400dc581a1d,0x13b00dd581a1e,0x13900d758191e,0x13a00d655191f,0x13800d654191f,0x13400d053181f,0x13200cf52181f,0x12800cd50181e,0x11f00cb4f181d,0x11b00c54e171d,0x11900c44d171d,0x11000c24c171c,0x10700c04b171b,0xfe00bd4a171a,0xf200b8481719,0xe900b4471718,0xdd00ac461617,0xd400a7451616,0xcd00a4451615,0xca00a2441615,0xc3009e441614,0xc0009c431614]
  | 52 => #[0xb90098431613,0xae0091421612,0xa7008d421611,0xa4008a411611,0x9b0083411510,0x90007b40150f,0x88007540150e,0x80007040150d,0x7200653f150c,0x6a005e3f150b,0x6100573f150a,0x380034401005,0x41003c401006,0x480043411006,0x500049411007,0x58004f411008,0x5f0055411009,0x6b005d420f0a,0x720062420f0b,0x7d006a430f0c,0x83006e430f0d,0x8e0074440f0e,0x940078440f0f,0x98007a450f0f,0x9c0079450e10,0xa6007d460e11,0xaf0081470e12,0xb70083480e13,0xbd0084480e14,0xc00085490e14,0xc60086490e15,0xc600804a0d15,0xcb00804a0d16,0xd300814b0d17,0xd600814c0d17,0xdb00814c0d18,0xde00824d0d18,0xe300824d0d19,0xe500874e0d19,0xe8008c4f0d19,0xe9008c4f0c1a,0xeb0090500c1a,0xf00090500c1b,0xf20095510c1b,0xf70095510c1c,0xf90099520c1c,0xfc009d530b1d,0xfd00a1540b1d,0x10400a5550b1e,0x10600a9560b1e,0x10700ad570b1e,0x10600ad570a1f,0x10800b1580a1f,0x10900b5590a1f,0x10b00b85a0a1f,0x10500b85a091f,0x10300bc5b091e,0xfc00bc5b081e,0xfa00b85a081e,0xf700b85a081d,0xef00b85a071d,0xec00b85a071c,0xeb00b559071c,0xe800b559071b]
  | 53 => #[0xe300b158071a,0xde00ad570719,0xd700ad570619,0xd200a9560618,0xcd00a5550617,0xc800a1540616,0xc500a1540615,0xbc009d530515,0xb9009d530514,0xb70099520514,0xb20095510513,0xaf0095510512,0xac0090500512,0xa90090500511,0xa1008c4f0411,0x9b00874e0410,0x9800874e040f,0x9500824d040f,0x8f007d4c040e,0x8c007d4c040d,0x8600784b040c,0x8200724a040c,0x7b006c49040b,0x74006c49030a,0x66005f470308,0x520050450206,0x490048440205,0x3f003e430204,0x3e003e430203,0x330033420203,0x240024410202,0x240024410201,0x400200,0x3e0100,0x3d0101,0x3d0102,0x3c0103,0x3b0103,0x3b0104,0x3a0105,0x3a0006,0x390006,0x390007,0x380008,0x380009,0x37000a,0x36000b,0x36000c,0x35000d,0x35000e,0x35000f,0x34000f,0x340010,0x340011,0x340012,0x340013,0x340014,0x330015,0x340015,0x35001b,0x7c00163e021f,0xab003e43041f,0xa8003e43041e,0xab004844041e]
  | 54 => #[0xad005045041e,0xac005846041d,0xae005f47041d,0xba005f47051d,0xb6005f47051c,0xb9006648051c,0xb5006648051b,0xb8006c49051b,0xb4006c49051a,0xbc006c49061a,0xb9006c490619,0xbb00724a0619,0xb700724a0618,0xb300724a0617,0xb500724a0716,0xb100724a0715,0xac00724a0714,0xa800724a0713,0xa400724a0712,0xa000724a0711,0xa300724a0811,0x9b006c490810,0x96006c49080f,0x92006c49080e,0x8a006648080d,0x85006648080c,0x87006648090c,0x7e005f47090b,0x79005f47090a,0x70005a460909,0x610054450907,0x240024410a01,0x400a00,0x3e0b00,0x3d0b01,0x3c0b02,0x3c0b03,0x3b0b03,0x3a0b04,0x390b05,0x380b06,0x380c06,0x370c07,0x360c08,0x350c09,0x350c0a,0x340c0a,0x330c0b,0x320d0c,0x310d0d,0x300d0e,0x300d0f,0x2f0d0f,0x2e0d10,0x2e0d11,0x2d0d11,0x2c0e12,0x2b0e13,0x1000032b0e14,0x2a0e14,0x290e15,0x1e000a280e16,0x39001c280e17,0x36001a270f17]
  | 55 => #[0x4a0028270f18,0x410021260f18,0x52002d260f19,0x4a0027250f19,0x53002c240f1a,0x5b0031230f1b,0x62003723101b,0x70004123101c,0x6a003c22101c,0x77004522101d,0x71004021101d,0x7e004821101e,0x7f004a20111e,0x84004e21111e,0x90005621111f,0x95005922111f,0x9a005f22121f,0x9e006223121f,0xa3006524121f,0xa7006825121f,0xa1006825131e,0xa5006b26131e,0xa9006e27131e,0xa3006b28131d,0xa7006f29131d,0xab00722a131d,0xa1006c2a131c,0xa900742b141c,0xad00772c141c,0xa300712c141b,0xa700752d141b,0xa100722e141a,0x9b00702f1419,0xa00073301419,0x9a0071311418,0x980072321517,0x9c0076331517,0x92006f331516,0x8d006d341515,0x88006a351514,0x8d006e361514,0x830068361513,0x7e0065371512,0x7b0065381611,0x81006a391611,0x770063391610,0x7300603a160f,0x6f005e3b160e,0x6500563b160d,0x5a004e3b160c,0x6100543c160c,0x56004c3c160b,0x54004a3d160a,0x4800413e1708,0x3c00373e1707,0x30002c3e1706,0x30002d3f1705,0x3e1803,0x200003e1804,0x21001e3e1805,0x30002d3e1806,0x21001d3d1806,0x31002d3d1807,0x34002e3c1808]
  | 56 => #[0x42003b3c1809,0x4f00473c190a,0x46003e3b190a,0x5300493b190b,0x57004c3a190c,0x5c004f39190d,0x67005839190e,0x6c005c38190f,0x71005f371910,0x760062361911,0x7c0066351912,0x820069341913,0x89006f331a14,0x900073321a15,0x8b006f311a15,0x960077311a16,0x9c007a301a17,0x9700762f1a17,0xa2007e2f1a18,0x9e007a2e1a18,0xa4007e2d1a19,0xa0007a2c1a19,0xa7007e2b1a1a,0xae00822a1a1b,0xad0082291b1b,0xb80089291b1c,0xb40086281b1c,0xbb008a271b1d,0xb70087261b1d,0xb30083251b1d,0xbe008b251b1e,0xbb0088241b1e,0xb70084231b1e,0xbf0088221b1f,0xbe0089211c1f,0xba0086201c1f,0xae007e201c1e,0xb20082211c1e,0xa60079211c1d,0xaa007d221c1d,0x9e0074221c1c,0xa20078231c1c,0x990072231d1b,0x91006d241d1a,0x880067251d19,0x8d006c261d19,0x800061261d18,0x850066271d18,0x77005b271d17,0x7d0060281d17,0x6f0055281d16,0x66004e291d15,0x5c00472a1d14,0x63004d2b1d14,0x53003f2b1d13,0x4900372c1d12,0x3e002e2d1d11,0x4800372e1d11,0x3100242e1d10,0x2200172f1d0f,0x320025301d0f,0x70001301d0e,0xfd00c0371d1e,0xfa00be361d1e]
  | 57 => #[0xf700bb351d1e,0xeb00b4341d1d,0xe800b2331d1d,0xdf00ad331d1c,0xdc00aa321d1c,0xd200a4321d1b,0x84006b311c14,0x780062311c13,0x71005d321c12,0x640052321c11,0x5d004d331c10,0x4e0040331c0f,0x47003a341c0e,0x340029341c0d,0x15000d341c0c,0x2a0021351c0c,0x351c0b,0x361c0a,0x371c09,0x3a1c04,0x3b1c03,0x450044431b03,0x530051441b04,0x5a0057441b05,0x660062451b06,0x6b0067461b06,0x72006d461b07,0x7d0076471b08,0x870080481b09,0x8e0084481a0a,0x910087491a0a,0x9b00904a1a0b,0xa500974b1a0c,0xaf009f4c1a0d,0xb800a54d1a0e,0xbe00a94d1a0f,0xc100ac4e1a0f,0xca00b24f1a10,0xd100b64f1a11,0xd300b8501a11,0xda00bb501a12,0xdc00bd511a12,0xe500c2521a13,0xea00c2521914,0xec00c4531914,0xf300c6531915,0xf500c8541915,0xfc00ca541916,0x10400cd551917,0x10d00d0561918,0x11300d1561919,0x11500d2571919,0x11c00d357191a,0x11e00d458191a,0x12400d558191b,0x12200d058181b,0x12900d158181c,0x12b00d159181c,0x13100d159181d,0x13800d259181e,0x13500cc59171e,0x13c00cc59171f,0x13a00cc58171f,0x13900cb57171f]
  | 58 => #[0x13700cb56171f,0x13200c555161f,0x12a00c454161e,0x12800c453161e,0x12600c352161e,0x12000c352161d,0x11e00c251161d,0x11c00c150161d,0x11300bb50151c,0x11100ba4f151c,0x10800b94e151b,0xff00b74d151a,0xfd00b64c151a,0xf700b44c1519,0xf400b34b1519,0xe900ac4a1418,0xe000a8491417,0xde00a7481417,0xd700a5481416,0xce00a1471415,0xc5009c461414,0xbb0097451413,0xb40093451412,0xaf008e441312,0xa9008a441311,0x9e0084431310,0x97008043130f,0x94007d42130f,0x8c007842130e,0x85007342130d,0x7a006b41130c,0x71006341120b,0x69005e41120a,0x64005940120a,0x5c0053401209,0x54004c401208,0x4b0045401207,0x3800333f1206,0x2d00293f1205,0x1f001c3f1104,0x3f0e00,0x400e00,0xf000e400e01,0x1a0019400e02,0x240022400e03,0x2d002b400e04,0x360031400d05,0x3e0038400d06,0x460040410d06,0x4d0046410d07,0x55004b410d08,0x5c0050410d09,0x680059420d0a,0x6f005d420d0b,0x780062430c0c,0x7e0064430c0d,0x88006a440c0e,0x8f006c440c0f,0x92006e450c0f,0x980070450c10,0x9f006c460b11,0xa7006e470b12,0xb0006f480b13,0xb5006f480b14]
  | 59 => #[0xb8006f490b14,0xbd006f490b15,0xc000724a0b15,0xc200724a0a16,0xc900784b0a17,0xcc007d4c0a17,0xd1007d4c0a18,0xd300824d0a18,0xd800824d0a19,0xda00874e0a19,0xdc008c4f0a19,0xe1008c4f0a1a,0xde009050091a,0xe3009050091b,0xe5009551091b,0xe9009551091c,0xeb009952091c,0xf1009d53091d,0xf300a154091d,0xec00a154081d,0xf200a555081e,0xf300a956081e,0xf500ad57081e,0xf000ad57071f,0xf100b158071f,0xf300b559071f,0xf400b85a071f,0xea00b85a061f,0xe900bc5b061e,0xdc00bc5b051e,0xdb00b85a051e,0xda00b85a051d,0xca00b85a041d,0xc900b85a041c,0xc800b559041c,0xc700b559041b,0xc500b158041a,0xc200ad570419,0xb000ad570319,0xaf00a9560318,0xad00a5550317,0xa100a1540216,0xa100a1540215,0x9d009d530215,0x9d009d530214,0x990099520214,0x950095510213,0x950095510212,0x900090500212,0x900090500211,0x8c008c4f0111,0x8700874e0110,0x8700874e010f,0x8200824d010f,0x7d007d4c010e,0x7d007d4c010d,0x7800784b010c,0x7200724a010c,0x6c006c49000b,0x6c006c49000a,0x5f005f470008,0x480048440005,0x3e003e430004,0x3e003e430003]
  | 60 => #[0x330033420003,0x240024410002,0x240024410001,0x400000,0x3f0000,0x3e0000,0x3d0001,0x3d0002,0x3c0003,0x3b0003,0x3b0004,0x3a0005,0x330115,0x340216,0xd0000340217,0x210004340218,0x2d0007340219,0x54001635031a,0x5a001835031b,0x60001936031b,0x7e002737041d,0xa200353b051f,0xa500353c051f,0xa800363d051f,0xab00363e051f,0xb900403f061f,0xbb004040061f,0xbe004041061f,0xc0004042061f,0xc2004143061f,0xcb004a43071f,0xc7004a43071e,0xc9004a44071e,0xcb005045071e,0xc9005846071d,0xcb005f47071d,0xd2005f47081d,0xce005f47081c,0xd0006648081c,0xcb006648081b,0xce006c49081b,0xc9006c49081a,0xcf006c49091a,0xca006c490919,0xcc00724a0919,0xc700724a0918,0xc300724a0917,0xbd00724a0a15,0xb800724a0a14,0xb300724a0a13,0xae00724a0a12,0xa900724a0a11,0xab00724a0b11,0xa3006f490b10,0x9e006f490b0f,0x98006e490b0e,0x90006d480b0d,0x8a006c480b0c,0x810068470b0b,0x7d006a470c0a,0x740064460c09,0x64005a450c07,0x590052440c06,0x54004f440d05]
  | 61 => #[0x480044430d04,0x420040430d03,0x3a0038420d03,0x290028410d02,0x240024410d01,0x400d00,0x3f0d00,0x3e0e00,0x3d0e01,0x3c0e02,0x3c0e03,0x3b0e03,0x3a0e04,0x390e05,0x380e06,0x370f07,0x360f08,0x350f09,0x350f0a,0x340f0a,0x330f0b,0x320f0c,0x310f0d,0x30100e,0x30100f,0x2f100f,0x2e1010,0x2e1011,0x2d1011,0x2c1012,0x2b1013,0x32001b2b1114,0x22000f2a1114,0x300019291115,0x3b0021281116,0x4e002f281117,0x450027271117,0x570034271118,0x4f002e261118,0x5f0039261119,0x570033251119,0x5d0039251219,0x65003e24121a,0x6d004323121b,0x7b004c23121c,0x75004722121c,0x82005022121d,0x82005121131d,0x8f005921131e,0x8a005520131e,0x9b006121131f,0x9f006621141f,0xa4006922141f,0xa8006d23141f,0xac007024141f,0xb0007524151f,0xb4007825151f,0xa9007125151e,0xad007526151e,0xb1007827151e,0xab007528151d,0xaf007829151d,0xb2007c29161d,0xb6007f2a161d]
  | 62 => #[0xac00792a161c,0xb0007d2b161c,0xb400802c161c,0xaa007a2c161b,0xae007d2d161b,0xa8007a2e161a,0xa200772f1619,0xa6007b301619,0xa3007c311718,0x9d0079321717,0xa1007c331717,0x970076331716,0x920073341715,0x8d0070351714,0x910074361714,0x87006d361713,0x82006a371712,0x83006c391711,0x7a0067391810,0x7600653a180f,0x7200623b180e,0x67005a3b180d,0x5d00513b180c,0x6400583c180c,0x59004f3c180b,0x56004d3d180a,0x4b00443d1809,0x4900433e1808,0x3e00393e1907,0x31002e3e1906,0x32002f3f1905,0x2400223f1904,0x1300123f1903,0x3f1902,0x3f1901,0x3f1900,0x1400123f1a03,0x3e1a03,0x900073e1a04,0x2300203e1a05,0x32002f3e1a06,0x2300203d1a06,0x34002f3d1a07,0x3600313c1a08,0x44003d3c1a09,0x5000483c1a0a,0x4800403b1a0a,0x54004b3b1a0b,0x58004e3a1a0c,0x5d0051391a0d,0x6a005c391b0e,0x6f0060381b0f,0x740063371b10,0x7a0067361b11,0x80006a351b12,0x86006e341b13,0x8c0072331b14,0x920076321b15,0x8d0071311b15,0x98007a311b16,0x9e007d301b17,0x9a00792f1b17,0xa500812f1b18,0xa0007d2e1b18]
  | 63 => #[0xaa00842d1c19,0xa500812c1c19,0xac00852b1c1a,0xb300892a1c1b,0xaf0085291c1b,0xba008d291c1c,0xb70089281c1c,0xbe008d271c1d,0xba008a261c1d,0xb60087251c1d,0xc2008e251c1e,0xbe008b241c1e,0xba0088231c1e,0xc2008c221c1f,0xc1008d211d1f,0xbe008a201d1f,0xb20082201d1e,0xb60085211d1e,0xa9007d211d1d,0xae0080221d1d,0xa10078221d1c,0xa6007b231d1c,0x680051291e15,0x5f004a2a1e14,0x6600502b1e14,0x5600422b1e13,0x4b003a2c1e12,0x4100312d1e11,0x4a003a2e1e11,0x3500272e1e10,0x27001b2f1e0f,0x350029301e0f,0x120009301e0e,0x311e0d,0x321e0c,0x331e0b,0x341e0a,0x351e09,0x361e08,0xf500b8351c1e,0xe900b1341c1d,0xe600af331c1d,0xdd00a9331c1c,0xd900a7321c1c,0xd000a1321c1b,0xc6009b321c1a,0xb90092311c19,0xaf008b311c18,0xa50084311c17,0x9a007c311c16,0x8f0074311c15,0x820069311b14,0x76005f311b13,0x6f005b321b12,0x620050321b11,0x5b004b331b10,0x4c003e331b0f,0x440038341b0e,0x310026341b0d,0xf0008341b0c,0x27001e351b0c,0x351b0b,0x361b0a,0x371b09]
  | 64 => #[0x381a07,0x391a06,0x3a1a05,0x3a1a04,0x3b1a03,0x3c1a03,0x3d1a02,0x3d1a01,0x3e1a00,0x3f1a00,0x401a00,0x240024411a01,0x2c002b411a02,0x3d003c421903,0x450044431903,0x520050441904,0x590056441905,0x650061451906,0x6a0066461906,0x71006b461907,0x7c0075471908,0x86007e481909,0x8d008348190a,0x91008649190a,0x9a008e4a190b,0xa400964b190c,0xae009d4c190d,0xb600a24d180e,0xbc00a64d180f,0xbf00a84e180f,0xc800ae4f1810,0xce00b14f1811,0xd100b3501811,0xd700b6501812,0xda00b8511812,0xe200bd521813,0xe900bf521814,0xeb00c1531814,0xf100c3531815,0xf200c1541715,0xf800c2541716,0x10100c5551717,0x10900c7561718,0x10f00c8561719,0x11100c8571719,0x11800c957171a,0x11a00ca58171a,0x12000ca58171b,0x12700cb58171c,0x12600c559161c,0x12c00c559161d,0x13300c559161e,0x13900c559161f,0x13600bf59151f,0x13500bf58151f,0x13300be57151f,0x12e00b756141f,0x12c00b755141f,0x12400b754141e,0x12200b753141e,0x12100b652141e,0x11a00b652141d,0x11500af51131d,0x11400af50131d]
  | 65 => #[0x10d00af50131c,0x10b00ae4f131c,0x10300ad4e131b,0xfa00ac4d131a,0xf800ab4c131a,0xef00a44c1219,0xed00a34b1219,0xe500a14a1218,0xdc009f491217,0xd9009e481217,0xd3009c481216,0xca0099471215,0xc80094471115,0xbf0090461114,0xb5008c451113,0xaf008a451112,0xac0087441112,0xa50084441111,0x9b007e431110,0x94007b43110f,0x91007842110f,0x88007142100e,0x81006d42100d,0x76006541100c,0x6e006041100b,0x67005b41100a,0x62005640100a,0x5a0050401009,0x520049401008,0x480042400f07,0x40003b400f06,0x3500303f0f06,0x2a00263f0f05,0x1d001a3f0f04,0x700063f0f03,0x3f0f02,0x3f0f01,0x390036411004,0x41003d411005,0x56004f421007,0x5d0055421008,0x65005a421009,0x6f0062430f0a,0x7a006a440f0b,0x81006e440f0c,0x850071450f0c,0x8b0074450f0d,0x95007a460f0e,0x9b007d460f0f,0xa3007d470e10,0xac0081480e11,0xb40084490e12,0xbd00864a0e13,0xc300864a0e14,0xc500874b0e14,0xce00884c0e15,0xcb00814c0d15,0xd300824d0d16,0xd800824d0d17,0xdb00874e0d17,0xe2008c4f0d18,0xea0090500d19,0xec0095510d19,0xef0099520c1a]
  | 66 => #[0xf6009d530c1b,0xfd00a1540c1c,0xff00a5550c1c,0xff00a5550b1d,0x10100a9560b1d,0x10300ad570b1d,0x10900b1580b1e,0x10b00b5590b1e,0x10d00bc5b0a1f,0x10600bc5b091f,0x10800bf5c091f,0x10400bf5c091e,0xfd00bf5c081e,0xf800bc5b081d,0xe000b1580719,0xc2009d530615,0xa6008c4f0511,0x9e00874e0411,0x92007d4c040f,0x8900784b040d,0x4c0048440206,0x3e0101,0x3b0105,0x390008,0x390009,0x38000a,0x38000b,0x37000c,0x37000d,0x37000e,0x37000f,0x36000f,0x360010,0x360011,0x360012,0x360013,0x360014,0x360015,0x360016,0x370019,0x9d004844031f,0x9f005045031f,0xa1005846031f,0xb3005f47041f,0xb1005f47041e,0xb3006648041e,0xb4006c49041e,0xb2006c49041d,0xb400724a041d,0xc000724a051d,0xbf00784b051c,0xbc00784b051b,0xbe007d4c051b,0xbb007d4c051a,0xc3007d4c061a,0xc0007d4c0619,0xbc007d4c0618,0xbe00824d0618,0xbb00824d0617,0xb8007d4c0617,0xbd00824d0716,0xb6007d4c0715,0xb2007d4c0714,0xae007d4c0713]
  | 67 => #[0xaa007d4c0712,0xa300784b0711,0xa600784b0811,0xa100784b0810,0x9d00784b080f,0x9a00724a080f,0x9500724a080e,0x8d006c49080d,0x89006c49080c,0x8b006c49090c,0x82006648090b,0x84004c22101e,0x89005222111e,0x8e005623111e,0x99005c23111f,0x9e006024111f,0xab006c26121f,0xaf006e27121f,0xb3007128121f,0xad007128131e,0xb1007429131e,0xb500772a131e,0xb8007a2b131e,0xaf00752b131d,0xb300782c131d,0xb6007b2d131d,0xb100792e131c,0xb4007d2e141c,0xb800802f141c,0xaf007b2f141b,0xb3007e30141b,0xad007c31141a,0xa8007a321419,0xac007d331419,0xa7007b341418,0xa4007d351517,0xa80080361517,0x9f007b361516,0x9a0078371515,0x960076381514,0x910074391513,0x88006e391512,0x8d00733a1512,0x86006f3a1611,0x8b00733b1611,0x81006d3b1610,0x7e006b3c160f,0x7a00693d160e,0x7100623d160d,0x67005b3d160c,0x6e00613e160c,0x6400593e160b,0x5b00523e160a,0x3e1802,0x3d1804,0x3d1805,0x3c1806,0x22001e3c1807,0x2500203b1808,0x3700303b1809,0x3c00343a190a,0x41003839190b,0x4f004439190c,0x46003c38190c]
  | 68 => #[0x54004838190d,0x59004b37190e,0x5f004f36190f,0x650053351910,0x6b0057341911,0x71005b331912,0x6b0056321912,0x77005f321913,0x7f0066311a14,0x7a0061301a14,0x86006a301a15,0x8100662f1a15,0x87006a2e1a16,0x9300722e1a17,0x8e006e2d1a17,0x9500722c1a18,0x9c00772b1a19,0x9700732a1a19,0x9f0077291a1a,0x9a0073281a1a,0xa6007b281a1b,0xa4007b271b1b,0xac007f261b1c,0xa8007c251b1c,0xaf0080241b1d,0xab007d231b1d,0xb30081221b1e,0x3b1e04,0x350034411e03,0x10300c2361d1f,0x10000c0351d1f,0xfe00be341d1f,0xfb00bc331d1f,0xf200b7331d1e,0xef00b5321d1e,0xec00b2311d1e,0xe200ad311d1d,0xdf00aa301d1d,0xd500a5301d1c,0xd200a22f1d1c,0xc8009c2f1d1b,0xba00922e1d1a,0xb0008b2e1d19,0x9a007b2e1d17,0x7900612f1c14,0x6c00572f1c13,0x650051301c12,0x560045301c11,0x5d004c311c11,0x4e003e311c10,0x3b002e311c0f,0x450038321c0f,0x310025321c0e,0x25001b331c0d,0x3c1b02,0x360036421b02,0x760071471b07,0x10200cc541917,0x10b00cf551918,0x11a00d256191a,0x12200d457191b,0x12000cf57181b,0x12700d057181c,0x12e00d157181d]
  | 69 => #[0x12f00d158181d,0x13400d157181e,0x13200cb57171e,0x13500cb55171f,0x13300ca54171f,0x13100ca53171f,0x12f00c453161f,0x12d00c452161f,0x12400c351161e,0x12300c250161e,0x12100c14f161e,0x11a00c14f161d,0x11800c04e161d,0x11600bf4d161d,0x10d00b94d151c,0x10b00b84c151c,0x10200b64b151b,0x10000b54a151b,0xf900b34a151a,0xf700b249151a,0xf000b1491519,0xee00af481519,0xe200a7471418,0xd900a4461417,0xd000a0451416,0xc9009d451415,0xc6009b441415,0xbf0098441414,0xbc0096431414,0xb50092431413,0xae008e431412,0xa90089421312,0xa20085421311,0x9f0082411311,0x98007e411310,0x90007a41130f,0x8c007640130f,0x85007140130e,0x7d006c40130d,0x75006640130c,0x7000613f130c,0x6600593f120b,0x5d00533f120a,0x380035410e04,0x3f003a410d05,0x54004c420d07,0x5a0050420d08,0x610055420d09,0x6d005e430d0a,0x780065440d0b,0x7c0065440c0c,0x800068450c0c,0x86006a450c0d,0x90006f460c0e,0x960070460c0f,0x9f0073470c10,0xa5006e480b11,0xad006f490b12,0xb600724a0b13,0xbb00724a0b14,0xbd00784b0b14,0xc5007d4c0b15,0xc900824d0a16,0xce00824d0a17]
  | 70 => #[0xd000874e0a17,0xd8008c4f0a18,0xde0090500a19,0xe10095510a19,0xe70099520a1a,0xe2009952091a,0xe9009d53091b,0xef00a154091c,0xf100a555091c,0xf400a555091d,0xf600a956091d,0xf000a956081d,0xf200ad57081d,0xf700b158081e,0xf800b559081e,0xf600bc5b071f,0xeb00bc5b061f,0xec00bf5c061f,0xeb00bf5c061e,0xde00bf5c051e,0xdb00bc5b051d,0xc400b1580419,0x8c008c4f0211,0x8700874e0111,0x7d007d4c010f,0x7800784b010d,0x3e0001,0x3b0005,0x260006360216,0x3a000b370217,0x41000d370218,0x47000e370219,0x6a001d39031a,0x6f001e39031b,0x8e002a3b041d,0xae00363f051f,0xb1003640051f,0xb3003641051f,0xb6003642051f,0xb8003e43051f,0xc4004844061f,0xc6005045061f,0xc8005846061f,0xd3005f47071f,0xcf005f47071e,0xd1006648071e,0xd3006c49071e,0xcf006c49071d,0xd200724a071d,0xd900724a081d,0xd700784b081c,0xd200784b081b,0xd4007d4c081b,0xd0007d4c081a,0xd5007d4c091a,0xd1007d4c0919,0xcc007d4c0918,0xcf00824d0918,0xca00824d0917,0xc8007d4c0917,0xc2007d4c0a15,0xbd007d4c0a14,0xb8007d4c0a13,0xb3007d4c0a12]
  | 71 => #[0xac00784b0a11,0xae00784b0b11,0xa900784b0b10,0xa400784b0b0f,0xa100724a0b0f,0x9c00724a0b0e,0x93006e490b0d,0x8e006e490b0c,0x85006b480b0b,0x87005522131d,0x93005d22131e,0x98006123131e,0xa3006723131f,0xb0007325141f,0xb4007626141f,0xb7007927141f,0xbb007e27151f,0xbf008028151f,0xb5007b28151e,0xb9007e29151e,0xbc00812a151e,0xc000832b151e,0xb6007e2b151d,0xba00812c151d,0xbd00852c161d,0xc100882d161d,0xbb00862e161c,0xbf00892f161c,0xb500832f161b,0xb9008630161b,0xb3008431161a,0xae0081321619,0xb20085331619,0xaf0086341718,0xa90083351717,0xad0087361717,0xa40081361716,0x9f007f371715,0x9a007c381714,0x95007a391713,0x8c0073391712,0x9100783a1712,0x8800713a1711,0x8c00763b1711,0x8500713b1810,0x81006f3c180f,0x7d006d3d180e,0x7300663d180d,0x6a005e3d180c,0x7000643e180c,0x67005c3e180b,0x5d00543e180a,0x4800433f1907,0x3d00393f1906,0x330031401904,0x290027401903,0x1d001d401902,0x110010401901,0x401900,0x3e1902,0x3d1a04,0x3d1a05,0x3c1a06,0x2500213c1a07]
  | 72 => #[0x2800233b1a08,0x3a00333b1a09,0x3e00363a1a0a,0x43003a391a0b,0x510046391a0c,0x48003e381a0c,0x56004a381a0d,0x5d004f371b0e,0x630053361b0f,0x690058351b10,0x6f005c341b11,0x750060331b12,0x7b0064321b13,0x7c0064301b14,0x88006d301b15,0x8300682f1b15,0x8a006d2e1b16,0x9500752e1b17,0x9100712d1b17,0x9800762c1b18,0xa1007d2b1c19,0x9d00792a1c19,0xa4007e291c1a,0xa0007a281c1a,0xab0082281c1b,0xa7007e271c1b,0xaf0083261c1c,0xab007f251c1c,0xb20084241c1d,0xae0080231c1d,0xb60085221c1e,0xe900af311c1e,0xe000aa311c1d,0xdd00a7301c1d,0xd300a1301c1c,0xd0009f2f1c1c,0xc600992f1c1b,0xbc00922f1c1a,0xb8008f2e1c1a,0xae00882e1c19,0xa300802e1c18,0x9800782e1c17,0x9100742f1c16,0x85006b2f1c15,0x77005f2f1b14,0x6a00542f1b13,0x62004f301b12,0x530042301b11,0x5b0049311b11,0x4b003c311b10,0x38002b311b0f,0x430035321b0f,0x2d0022321b0e,0x210017331b0d,0x331b0c,0x341b0b,0x351b0a,0x371a07,0x381a06,0x391a05,0x3c1a02,0x360036421a02,0x750070471907,0xf000bf531715]
  | 73 => #[0xff00c4541717,0x10700c6551718,0x11600c956171a,0x11e00ca57171b,0x12500ca57171c,0x12200c457161c,0x12900c557161d,0x12b00c558161d,0x12f00c557161e,0x13600c557161f,0x13100be56151f,0x12f00be55151f,0x12e00be54151f,0x12b00b754141f,0x12900b753141f,0x12700b752141f,0x11f00b651141e,0x11d00b650141e,0x11b00b54f141e,0x11500b54f141d,0x11000ae4e131d,0x10e00ae4d131d,0x10700ad4d131c,0x10500ac4c131c,0xfd00ab4b131b,0xfb00aa4a131b,0xf400a94a131a,0xf200a849131a,0xe900a1491219,0xe600a0481219,0xde009e471218,0xd5009b461217,0xcb0097451216,0xc50095451215,0xc0008f441115,0xb9008d441114,0xb6008b431114,0xaf0088431113,0xa90085431112,0xa60082421112,0x9f007f421111,0x9b007c411111,0x940079411110,0x8d007441110f,0x89007140110f,0x80006a40100e,0x79006540100d,0x71006040100c,0x6b005b3f100c,0x6300553f100b,0x5b004f3f100a,0x3f00383f0f07,0xe000e400b01,0x190018400b02,0x220020400b03,0x2b0028400b04,0x34002f400b05,0x3b0034400a06,0x43003c410a06,0x4a0041410a07,0x510045410a08,0x570049410a09,0x630051420a0a,0x6a0054420a0b]
  | 74 => #[0x74005a430a0c,0x72005543090c,0x78005743090d,0x82005a44090e,0x87005b44090f,0x8b005c45090f,0x91005c450910,0x99005d460911,0x9b0058460812,0x9e005f470812,0xa60066480813,0xab0066480814,0xae006c490814,0xb2006c490815,0xb500724a0815,0xbc00784b0717,0xc2007d4c0718,0xc900824d0719,0xcb00874e0719,0xd1008c4f071a,0xca008c4f061a,0xcf009050061b,0xd4009551061c,0xd6009952061c,0xd9009952061d,0xda009d53061d,0xd0009d53051d,0xd200a154051d,0xd400a154051e,0xd500a555051e,0xd600a956051e,0xc800a956041f,0xc900ad57041f,0xc900b158041f,0xb500b559031f,0xb500b559021f,0xb500b559021e,0xb500b559021d,0xb100b158021d,0xb100b158011d,0xb100b158011c,0xad00ad57011b,0xad00ad57011a,0xa900a956011a,0xa900a9560019,0xa500a5550019,0xa500a5550018,0xa100a1540018,0xa100a1540017,0x9d009d530017,0x9d009d530016,0x990099520015,0x950095510014,0x900090500014,0x900090500013,0x8c008c4f0012,0x8700874e0011,0x8200824d0010,0x7d007d4c000f,0x7800784b000e,0x7200724a000d,0x7200724a000c,0x3e003e430005,0x3a0206]
  | 75 => #[0x390206,0x390207,0x380208,0x380209,0x37020a,0x36020b,0x35030c,0x35030d,0x35030e,0x35030f,0x34030f,0x340310,0x330412,0x330413,0x330414,0x400016330516,0x620025340519,0x7f003435061b,0x84003636061b,0x8a003836061c,0x8e003937061c,0x9d004337071d,0xa0004438071d,0xa9004639071e,0xad00473a071e,0xb000483b071e,0xbd00513b081f,0xc000523c081f,0xc300523d081f,0xc600533e081f,0xd0005c3f091f,0xd3005d40091f,0xd5005d41091f,0xd7005d42091f,0xe00066430a1f,0xda0066430a1e,0xdd0066440a1e,0xdf0066450a1e,0xdc0067460a1d,0xe3006f470b1d,0xde006f470b1c,0xe00070480b1c,0xdb0070480b1b,0xd80070490b1a,0xd30070490b19,0xd60078490c19,0xd300784a0c18,0xce00784a0c17,0xc800784a0c16,0xc000804a0d14,0xbb007f4a0d13,0xb5007f4a0d12,0xad007d490d11,0xa90081490e10,0xa30080490e0f,0x9a007c480e0e,0x94007a480e0d,0x8f0078480e0c,0x8b0075470e0c,0x850072470e0b,0x80006f470e0a,0x7d006e460f0a,0x77006a460f09,0x6c0062450f08]
  | 76 => #[0x66005e450f07,0x5b0055440f06,0x4e004a430f05,0x480045430f04,0x3a0039420f03,0x3b0039421003,0x2a0029411002,0x240024411001,0x401000,0x3f1000,0x3e1000,0x3d1001,0x3c1002,0x3c1103,0x3b1103,0x3a1104,0x391105,0x381106,0x371107,0x361108,0x351109,0x35110a,0x34110a,0x33120b,0x32120c,0x31120d,0x30120e,0x30120f,0x2f120f,0x2e1210,0xa00022e1211,0x2d1311,0x1200052c1312,0x2500132b1313,0x3e00272b1314,0x33001d2a1314,0x3e0025291315,0x48002c281316,0x590039281317,0x560038271417,0x660044271418,0x5f003e261418,0x6e0049261419,0x670043251419,0x70004824141a,0x78004d23141b,0x85005623141c,0x84005722151c,0x91005f22151d,0x8c005b21151d,0x98006421151e,0x93006020151e,0x98006520161e,0xa8007021161f,0xb4007b23171f,0xb8007e24171f,0xb1007a25171e,0xb5007e26171e,0xb9008127171e,0xb2007d28171d,0xb6008129171d,0xb200812a181c,0xb600852b181c,0xb000812c181b]
  | 77 => #[0xb400852d181b,0xa9007e2d181a,0xad00822e181a,0xa7007e2f1819,0xab0082301819,0xa5007f311818,0xa2007f321917,0xa60083331917,0x9c007c331916,0x960079341915,0x910076351914,0x95007a361914,0x8b0072361913,0x86006f371912,0x81006c381911,0x860071391911,0x7c0069391910,0x7700673a190f,0x7400663b1a0e,0x6a005d3b1a0d,0x6000543b1a0c,0x66005b3c1a0c,0x5c00523c1a0b,0x5800503d1a0a,0x4d00463d1a09,0x4a00453e1a08,0x3f003a3e1a07,0x32002f3f1a05,0x2500233f1a04,0x1400133f1b03,0x3f1b02,0x3f1b01,0x3e1b02,0x3e1b03,0x3d1b04,0x100003d1b05,0x2400213d1b06,0x400023c1b06,0x2600223c1b07,0x2a00253b1b08,0x3b00343b1b09,0x4100393a1c0a,0x46003d391c0b,0x540049391c0c,0x4b0041381c0c,0x510046371c0d,0x5e0051371c0e,0x640055361c0f,0x5e004f351c0f,0x6a005a351c10,0x71005e341c11,0x6a0058331c11,0x770063331c12,0x7f0066301c14,0x8c00702e1c16,0x9300742d1c17,0x8f00702c1c17,0x9a00792c1c18,0x9600752b1c18,0xa0007c2a1d19,0x9b0078291d19,0xa3007d281d1a,0xaa0082271d1b,0xa6007e261d1b]
  | 78 => #[0xb20086261d1c,0xae0083251d1c,0xaa007f241d1c,0xb50087241d1d,0xb20084231d1d,0xb90089221d1e,0xb50085201e1e,0xb90089211e1e,0xad0080211e1d,0xb10084221e1d,0xa4007b221e1c,0xa8007f231e1c,0x9c0076231e1b,0x940070241e1a,0x8b006a251e19,0x90006f261e19,0x830064261e18,0x880069271e18,0x7a005e271e17,0x800063281e17,0x710058281e16,0x110011401e01,0x810078441e0a,0x9b008d451d0d,0xa60096461d0e,0xad009b461d0f,0xb500a1461d10,0xbc00a6461d11,0xc400ab461d12,0xcb00af461d13,0x10b00c83d1c1e,0x10800c63c1c1e,0x10500c43b1c1e,0x10e00c83b1c1f,0x10b00c63a1c1f,0x10900c4391c1f,0x10600c2381c1f,0x10300c0371c1f,0x10100be361c1f,0xfe00bc351c1f,0xfb00ba341c1f,0xf800b8331c1f,0xef00b3331c1e,0xec00b1321c1e,0xe600ab311b1e,0xdd00a6311b1d,0xda00a4301b1d,0xcd009b2f1b1c,0xc300952f1b1b,0xc000922e1b1b,0xb5008c2e1b1a,0xab00852e1b19,0x7b00612e1a15,0x74005c2f1a14,0x6700512f1a13,0x5900452f1a12,0x60004c301a12,0x51003f301a11,0x480039311a10,0x350027311a0f,0x26001a32190e,0x32190d,0x33190c,0x34190b]
  | 79 => #[0x35190a,0x361909,0x361908,0x371907,0x381906,0x391905,0x3a1904,0x3b1903,0x3c1803,0x3c1802,0x3d1801,0x3e1800,0x401800,0x240024411801,0x2b002b411802,0x3d003b421803,0x450043431803,0x4b0049431804,0x580055441705,0x640060451706,0x70006a461707,0x7b0073471708,0x810078471709,0x8b008148170a,0x8f008449170a,0x95008949170b,0x9f00904a170c,0xa300934b170c,0xa900974b170d,0xb2009e4c170e,0xb800a14c170f,0xba00a24d160f,0xc300a74e1610,0xc900aa4e1611,0xcc00ac4f1611,0xd200af4f1612,0xd500b1501612,0xdb00b3501613,0xe300b7511614,0xec00ba521615,0xf400bd531616,0xf900b9531517,0x10100bb541518,0x10700bc541519,0x10900bc551519,0x11000bd55151a,0x11800bd56151b,0x11500b756141b,0x11b00b756141c,0x12200b756141d,0x12800b756141e,0x12b00b056131f,0x12900b055131f,0x12800b054131f,0x12400a954121f,0x12200a953121f,0x12100a952121f,0x11f00a951121f,0x11900a851121e,0x11300a150111e,0x11200a14f111e,0x10900a04e111d,0x10800a04d111d,0xff009f4c111c]
  | 80 => #[0xfd009f4b111c,0xf400984b101b,0xf200974a101b,0xec00974a101a,0xe9009649101a,0xe30096491019,0xe10095481019,0xd80093471018,0xcd008b460f17,0xc40088450f16,0xbe0087450f15,0xbb0085440f15,0xb50084440f14,0xb20082430f14,0xab0080430f13,0xa1007b420f12,0x9f0077420e12,0x990074420e11,0x950072410e11,0x8e006f410e10,0x87006b410e0f,0x840068400e0f,0x7c0064400e0e,0x750060400e0d,0x6e005c400e0c,0x6600543f0d0c,0x5e004e3f0d0b,0x5600493f0d0a,0x4e00433f0d09,0x45003c3f0d08,0x3c00353f0d07,0x33002d3f0d06,0x2700223f0c05,0x1a00173f0c04,0x3f0c03,0x3f0c02,0x3f0c01,0x3f0c00,0xd000d400801,0x170016400802,0x20001e400803,0x290025400804,0x31002b400805,0x37002e400706,0x3f0036410706,0x460039410707,0x4c003c410708,0x52003f410709,0x5e004542070a,0x63004642070b,0x6e004943070c,0x6b004043060c,0x70004043060d,0x79004844060e,0x7e004844060f,0x82005045060f,0x870050450610,0x8f0058460611,0x8e0058460512,0x91005f470512,0x990066480513,0x9c0066480514,0x9f006c490514,0xa3006c490515]
  | 81 => #[0xa600724a0515,0xa700784b0417,0xac007d4c0418,0xb000824d0419,0xb300874e0419,0xb7008c4f041a,0xa8008c4f031a,0xab009050031b,0xad009551031c,0xae009952031c,0x99009952021d,0x9d009d53021d,0xa100a154021d,0xa100a154021e,0xa500a555021e,0xa900a956021e,0xa900a956011f,0xad00ad57011f,0xb100b158011f,0xb100b158001f,0xb500b559001f,0xb500b559001e,0xb500b559001d,0xb100b158001d,0xb100b158001c,0xad00ad57001b,0xad00ad57001a,0xa900a956001a,0x8200824d0110,0x7800784b010e,0x7200724a010d,0x6c006c49010c,0x6b006648020a,0x67005f47020a,0x65005f470209,0x5d0058460208,0x550050450207,0x42003e430205,0x41003e430304,0x340033420303,0x250024410302,0x240024410301,0x400300,0x3b0403,0x3a0506,0x390506,0x390507,0x380508,0x380509,0x37050a,0x35060c,0x35060d,0x35060e,0x35060f,0x1b0007330712,0x2f0013330713,0x3e001b330714,0x5c002f330816,0x6b0037340817,0x74003b340818,0x7c003e340819,0x870048350919,0x8e004b35091a,0x96004d35091b]
  | 82 => #[0x9a004f36091b,0xa1005136091c,0xa4005237091c,0xb1005c370a1d,0xb5005d380a1d,0xbe005f390a1e,0xc200613a0a1e,0xc500623b0a1e,0xd1006a3b0b1f,0xd4006b3c0b1f,0xd6006c3d0b1f,0xd9006d3e0b1f,0xdc006d3f0b1f,0xe40076400c1f,0xe60077410c1f,0xe90077420c1f,0xeb0077430c1f,0xea007f430d1e,0xec007f440d1e,0xee0080450d1e,0xea0080460d1d,0xec0080470d1d,0xea0088470e1c,0xed0088480e1c,0xe70088480e1b,0xe30088490e1a,0xdd0088490e19,0xe0008f490f19,0xdd008f4a0f18,0xd7008f4a0f17,0xd1008e4a0f16,0xcb008d4a0f15,0xc5008d4a0f14,0xc100914a1013,0xbb008f4a1012,0xb2008c491011,0xac008a491010,0xa6008849100f,0x9f008648110e,0x99008348110d,0x92008048110c,0x8f007c47110c,0x89007947110b,0x83007547110a,0x7f007146110a,0x78006d461109,0x6e0065451108,0x670060451107,0x5c0057441106,0x5d0057441206,0x50004c431205,0x4a0047431204,0x3b003a421203,0x2a0029411202,0x240024411201,0x401200,0x3f1200,0x3e1300,0x3d1301,0x3c1302,0x3c1303,0x3b1303,0x3a1304,0x391305]
  | 83 => #[0x381306,0x371407,0x361408,0x351409,0x35140a,0x34140a,0x33140b,0x32140c,0x31140d,0x30140e,0x30140f,0x2f150f,0x2e1510,0x2800182e1511,0x1100062d1511,0x2500152c1512,0x33001f2b1513,0x4800302b1514,0x3e00282a1514,0x48002f291515,0x4d0034291615,0x56003b281616,0x660047281617,0x5f0041271617,0x6e004d271618,0x680047261618,0x760052261619,0x70004d251619,0x78005224161a,0x80005723161b,0x84005b23171b,0x91006423171c,0x8c006022171c,0x99006922171d,0x94006521171d,0xa0006d21171e,0xac007620181f,0xb0007921181f,0xb4007c22181f,0xb8007f23181f,0xbb008323191f,0xbf008624191f,0xbf008927191e,0xb900882b191c,0xb600892c1a1b,0xb9008c2d1a1b,0xaf00852d1a1a,0xb300892e1a1a,0xad00852f1a19,0xb00089301a19,0xaa0085311a18,0xa40082321a17,0xa80086331a17,0x9e007f331a16,0x99007b341a15,0x930078351a14,0x99007f361b14,0x8f0077361b13,0x8a0074371b12,0x840071381b11,0x890075391b11,0x7f006d391b10,0x7a006a3a1b0f,0x7600673b1b0e]
  | 84 => #[0x6c005f3b1b0d,0x6100563b1b0c,0x67005c3c1b0c,0x5d00533c1b0b,0x5900513d1b0a,0x4e00473d1b09,0x4b00463e1b08,0x40003c3e1c07,0x3400303e1c06,0x3300313f1c05,0x2600243f1c04,0x1500143f1c03,0x3f1c02,0x3f1c01,0x3e1c02,0x3e1c03,0x3d1c04,0x700053d1c05,0x2500223d1c06,0xa00073c1c06,0x2700233c1c07,0x2b00263b1c08,0x3c00363b1c09,0x42003b3a1d0a,0x47003f391d0b,0x55004b391d0c,0x4d0043381d0c,0x530047371d0d,0x600053371d0e,0x660057361d0f,0x5f0051351d0f,0x6c005c351d10,0x720060341d11,0x8f00722e1d16,0x9600772d1d17,0x9100732c1d17,0x9d007c2c1d18,0x9800782b1d18,0xb40087231e1d,0xbc008c221e1e,0xc1008e201e1f,0x3c1d02,0x110011401d01,0x800078441d0a,0xcf00b0451c14,0xd700b4451c15,0xde00b8451c16,0xe600bd451c17,0xe400bb441c17,0xeb00bf441c18,0xf100c1431c19,0xf600c3421c1a,0xfe00c6421c1b,0xfc00c5411c1b,0x10400c8411c1c,0x10200c7401c1c,0x10800c83f1c1d,0x10500c63e1c1d,0x10800c43d1b1e,0x10600c23c1b1e,0x10300c13b1b1e,0x10b00c43b1b1f,0x10900c23a1b1f,0x10600c0391b1f]
  | 85 => #[0x10300be381b1f,0x10100bc371b1f,0xfe00ba361b1f,0xfb00b8351b1f,0xf600b2341a1f,0xf300b0331a1f,0xea00ac331a1e,0xe700aa321a1e,0xe400a7311a1e,0xda00a3311a1d,0xd700a0301a1d,0xca00982f1a1c,0xbe008f2f191b,0xba008b2e191b,0xb000852e191a,0x9b00772e1918,0x90006f2e1917,0x8500672e1916,0x79005e2e1915,0x7200592f1914,0x6f00562f1814,0x62004b2f1813,0x53003f2f1812,0x5b0046301812,0x4b0039301811,0x430033311810,0x2e002031180f,0x21001632180e,0x32180d,0x33180c,0x33170c,0x34170b,0x35170a,0x361709,0x361708,0x371707,0x381706,0x391705,0x3a1704,0x3b1703,0x3c1703,0x3c1702,0x3d1601,0x3e1600,0x240024411601,0x2b002a411602,0x3c003b421603,0x440043431603,0x4b0049431604,0x580055441605,0x64005f451606,0x63005f451506,0x6f0069461507,0x790072471508,0x800076471509,0x8a007f48150a,0x8e008249150a,0x94008649150b,0x9d008d4a150c,0xa100904b150c,0xa700944b150d,0xaf00984c140e,0xb5009b4c140f,0xb8009d4d140f]
  | 86 => #[0xc100a24e1410,0xc700a44e1411,0xc900a64f1411,0xcf00a84f1412,0xd200aa501412,0xd800ac501413,0xe000af511414,0xe700ac521315,0xef00ae531316,0xf500ae531317,0xfd00af541318,0x10300af541319,0x10500b0551319,0x10800a955121a,0x11000a956121b,0x11600a956121c,0x11f00a956111e,0x12400a956111f,0x12300a555111f,0x11f00a555101f,0x11d00a154101f,0x11b009d53101f,0x119009952101f,0x1160099520f1f,0x1140095510f1f,0x10e0095510f1e,0x10c0091500f1e,0x10a00914f0f1e,0x10300914e0f1d,0xff00894e0e1d,0xfd00894d0e1d,0xf500894c0e1c,0xf300894b0e1c,0xed00894b0e1b,0xeb00894a0e1b,0xe500884a0e1a,0xe00080490d1a,0xda0080490d19,0xd80080480d19,0xcf007f470d18,0xc7007e460d17,0xbe007c450d16,0xb50075450c15,0xb30074440c15,0xad0073440c14,0xaa0071430c14,0xa40070430c13,0x9a006d420c12,0x910066420b11,0x8e0064410b11,0x870062410b10,0x81005f410b0f,0x7d005c400b0f,0x760059400b0e,0x6f0056400b0d,0x680053400b0c,0x62004d3f0b0c,0x5900463f0a0b,0x5100413f0a0a,0x49003c3f0a09,0x4100363f0a08,0x3800303f0a07,0x2f00283f0a06,0x24001f3f0a05]
  | 87 => #[0x1500123f0904,0x3f0903,0x3f0902,0x3f0901,0xc000b400501,0x150013400502,0x1d001a400503,0x25001f400504,0x2c0024400505,0x310023400406,0x3a002a410406,0x40002b410407,0x45002b410408,0x4a002b410409,0x55003342040a,0x5a003342040b,0x64003e43040c,0x5f003e43030c,0x63003e43030d,0x6c004844030e,0x6f004844030f,0x73005045030f,0x770050450310,0x740058460211,0x760058460212,0x79005f470212,0x7e0066480213,0x800066480214,0x83006c490214,0x84006c490215,0x7200724a0116,0x7800784b0117,0x8200824d0119,0x8700874e0119,0x8c008c4f001a,0x90009050001b,0x95009551001c,0x99009952001c,0x99009952001d,0x9d009d53001d,0xa100a154001d,0xa100a154001e,0xa500a555001e,0xa900a956001e,0xa900a956001f,0xad00ad57001f,0xa900a9560219,0xa500a5550219,0xa500a5550218,0xa100a1540218,0xa100a1540217,0x9d009d530217,0x9d009d530216,0x990099520215,0xa70099520315,0xa30095510314,0xa10090500314,0xa00090500313,0x9b008c4f0312,0x9800824d0410,0x8c00784b040e,0x8500724a040d,0x7a006648050b,0x76006648050a]
  | 88 => #[0x72005f47050a,0x6e005f470509,0x48003e430605,0x43003e430604,0x380809,0x37080a,0x35090c,0x35090d,0x35090e,0x10000435090f,0x34090f,0x170008340910,0x36001d340a11,0x440027340a12,0x3a001f330a12,0x480029330a13,0x540030330a14,0x5f0037330a15,0x6e0042330b16,0x7d004b340b17,0x85004f340b18,0x8d0053340b19,0x920056350b19,0x9a0059350b1a,0x9e005f350c1a,0xa60062350c1b,0xaa0064360c1b,0xb10066360c1c,0xb50068370c1c,0xbc006a370c1d,0xc40072380d1d,0xce0076390d1e,0xd100773a0d1e,0xd400783b0d1e,0xdb00793b0d1f,0xe300813c0e1f,0xe500833d0e1f,0xe800843e0e1f,0xeb00843f0e1f,0xee0085400e1f,0xf4008d410f1f,0xf6008e420f1f,0xf8008e430f1f,0xf2008e430f1e,0xf4008e440f1e,0xfa009645101e,0xf6009646101d,0xf8009647101d,0xf2009647101c,0xf4009748101c,0xf1009d48111b,0xec009d49111a,0xe6009c491119,0xe2009c4a1118,0xdc009b4a1117,0xd8009f4a1216,0xd2009d4a1215,0xcb009c4a1214,0xc5009a4a1213,0xbf00984a1212,0xb60093491211,0xb70097491311,0xb10094491310,0xab009149130f]
  | 89 => #[0xa1008b48130e,0x9b008748130d,0x95008448130c,0x91008047130c,0x8b007c47130b,0x84007847130a,0x81007646140a,0x7b0071461409,0x700068451408,0x690063451407,0x5e0059441406,0x51004d431405,0x4a0048431404,0x3c003a421403,0x2b002a411402,0x240024411501,0x3e1500,0x3d1501,0x3c1502,0x3c1503,0x3b1503,0x3a1504,0x391605,0x381606,0x371607,0x361608,0x351609,0x35160a,0x34160a,0x33160b,0x32160c,0x31160d,0x30170e,0x14000a30170f,0x2f170f,0xb00032e1710,0x3200222e1711,0x2300142d1711,0x3100202c1712,0x3d00292b1713,0x5000392b1714,0x4700312a1714,0x510038291715,0x5a003f281716,0x6d004f281817,0x670049271817,0x760055271818,0x70004f261818,0x7d005a261819,0x780055251819,0x80005a24181a,0x94006922191c,0xa0007122191d,0x9c006d21191d,0xa4007220191e,0xc2008e261b1e,0xc60091271b1e,0xbf008d281b1d,0xc20090291b1d,0xbb008c2a1b1c,0xbf00902b1b1c,0xb8008c2c1b1b,0xbc008f2d1b1b,0xb200882d1b1a]
  | 90 => #[0xaf00882f1b19,0xb3008c301b19,0xad0088311b18,0xa90088321c17,0xad008b331c17,0xa30084331c16,0x9d0080341c15,0x97007d351c14,0x9b0081361c14,0x910079361c13,0x8b0076371c12,0x860073381c11,0x8b0077391c11,0x81006f391c10,0x7c006c3a1c0f,0x7700693b1c0e,0x6d00613b1c0d,0x6200573b1c0c,0x68005e3c1c0c,0x5e00553c1c0b,0x5a00523d1c0a,0x4f00483d1c09,0x4c00473e1c08,0x41003d3e1d07,0x3400313e1d06,0x3400313f1d05,0x2600253f1d04,0x1500143f1d03,0x3f1d02,0x3f1d01,0x3e1d02,0x3e1d03,0x3d1d04,0xa00083d1d05,0x2600233d1d06,0xd000a3c1d06,0x2900253c1d07,0x2d00283b1d08,0x3d00373b1d09,0x7b0067331e12,0x83006b301e14,0x9100752e1e16,0x98007a2d1e17,0x9300762c1e17,0x9f007e2c1e18,0x9b007a2b1e18,0xa2007f2a1e19,0x9e007b291e19,0xa50080281e1a,0xad0085271e1b,0xa90081261e1b,0xb40089261e1c,0xb10086251e1c,0xad0083241e1c,0xb8008b241e1d,0x2c002b411c02,0x350033411c03,0x7f0077441c0a,0x9a008c451c0d,0xc900ab461b13,0xcd00ad451b14,0xd500b2451b15,0xdd00b6451b16,0xe400ba451b17]
  | 91 => #[0xe200b8441b17,0xea00bc441b18,0xef00be431b19,0xf400c0421b1a,0xfc00c3421b1b,0xfa00c1411b1b,0x10200c5411b1c,0xfe00c0401a1c,0x10300c13f1a1d,0x10000bf3e1a1d,0x10600c03d1a1e,0x10300bf3c1a1e,0x10000bd3b1a1e,0x10900c03b1a1f,0x10600be3a1a1f,0x10300bc391a1f,0x10100b839191f,0xfe00b638191f,0xfb00b437191f,0xf800b236191f,0xf600b035191f,0xf300ae34191f,0xf000ac33191f,0xe700a833191e,0xe400a632191e,0xde00a031181e,0xd5009b31181d,0xd2009830181d,0xc500912f181c,0xbb008b2f181b,0xb700882e181b,0xab007e2e171a,0xa000772e1719,0x7300572e1715,0x6c00532f1714,0x5f00482f1713,0x4d00382f1612,0x550040301612,0x450032301611,0x3c002c311610,0x25001731160f,0x15000b32160e,0x32160d,0x33160c,0x34160b,0x35150a,0x361509,0x361508,0x371507,0x381506,0x391505,0x3c1403,0x3c1402,0x3d1401,0x3e1400,0x401400,0x240024411401,0x440042431403,0x4a0047431304,0x570053441305,0x62005e451306,0x6e0067461307,0x780070471308,0x7e0074471309]
  | 92 => #[0x88007c48130a,0x8c007f49130a,0x92008349130b,0x9a00884a120c,0x9e008b4b120c,0xa4008e4b120d,0xad00934c120e,0xb200954c120f,0xb500974d120f,0xbe009b4e1210,0xc4009d4e1211,0xc6009f4f1211,0xca009c4f1112,0xcd009d501112,0xd3009e501113,0xdb009f511114,0xe300a0521115,0xeb00a1531116,0xf000a1531117,0xf800a1541118,0xf600a1541018,0xfb00a1541019,0xfd00a5551019,0x10300a555101a,0x10a00a956101b,0x11000a956101c,0x11200a9560f1d,0x11700a9560f1e,0x11900a9560e1f,0x11700a5550e1f,0x11100a1540d1f,0x10f009d530d1f,0x10d0099520d1f,0x10b0095510d1f,0x1010095510c1e,0xff0090500c1e,0xfe008c4f0c1e,0xf600874e0c1d,0xf000824d0b1d,0xe9007d4c0b1c,0xe700784b0b1c,0xe200784b0b1b,0xdf00724a0b1b,0xda00724a0b1a,0xce006c490a19,0xcc0067480a19,0xc40067470a18,0xbc0066460a17,0xb40066450a16,0xaf0066450a15,0xa8005d440915,0xa3005d440914,0xa0005c430914,0x9a005c430913,0x91005a420912,0x8b0059420911,0x880057410911,0x7f004f410810,0x79004e41080f,0x74004c40080f,0x6e004b40080e,0x68004940080d,0x62004640080c,0x5b00413f080c]
  | 93 => #[0x5100393f070b,0x4a00363f070a,0x4200323f0709,0x3b002d3f0708,0x3200283f0707,0x2900213f0706,0x1f00193f0705,0xe000a3f0604,0x3f0603,0x3f0602,0x3f0601,0x400001,0x400002,0x400003,0x400004,0x400005,0x400006,0x240024410006,0x240024410007,0x240024410008,0x240024410009,0x33003342000a,0x33003342000b,0x3e003e43000c,0x3e003e43000d,0x48004844000e,0x48004844000f,0x50005045000f,0x500050450010,0x580058460011,0x5f005f470012,0x660066480013,0x660066480014,0x6c006c490014,0x6c006c490015,0x7800784b0017,0x8200824d0019,0x8700874e0019,0x8c008c4f0019,0x90009050001a,0x95009551001b,0xad00ad57001e,0xb500b559011f,0xb800b85a021f,0xbc00bc5b021e,0xbc00bc5b031e,0xb800b85a031e,0xb800b85a031d,0xce00ad570519,0xca00a9560518,0xc600a5550517,0xbf009d530614,0xbd0099520614,0xb70095510613,0xb30095510612,0xb10090500612,0x84006c49080b,0x80006c49080a,0x7c006648080a,0x73005f470809,0x6e005f470808,0x650058460807,0x5b0050450806,0x510049440805]
  | 94 => #[0x450041430904,0x41003e430903,0x380036420903,0x280027410902,0x3a0b06,0x390b06,0x390b07,0x380b08,0x380b09,0x370b0a,0x360b0b,0x360b0c,0x360c0c,0x350c0d,0x120007350c0e,0x2d001a350c0f,0x1b000c340c0f,0x32001d340c10,0x420029340c11,0x4f0033340c12,0x530038340d12,0x5f003f340d13,0x690046340d14,0x6e0048330d15,0x7d0052340d16,0x860057340d17,0x930060340e18,0x9b0064340e19,0x9f0067350e19,0xa7006b350e1a,0xaf006e350e1b,0xb30070360e1b,0xbf0079360f1c,0xc2007b370f1c,0xca007d370f1d,0xcd007f380f1d,0xd70083390f1e,0xde008a3a101e,0xe1008c3b101e,0xe8008d3b101f,0xeb008f3c101f,0xee00903d101f,0xf100913e101f,0xf700993f111f,0xfa009a40111f,0xfc009a41111f,0xfe009b42111f,0x100009c43111f,0xf9009b43111e,0xfc009c44111e,0xff00a244121e,0x10100a345121e,0xfc00a346121d,0xff00a447121d,0xf800a347121c,0xfa00a348121c,0xf600a848131b,0xf800a949131b,0xeb00a7491319,0xee00a84a1319,0xe700a74a1318,0xe100a54a1317,0xc2009f4a1412,0xbc009c4a1411]
  | 95 => #[0xb20096491410,0xac009349140f,0xad009549150f,0xa7009249150e,0x9d008b48150d,0x97008748150c,0x8d007f47150b,0x86007b47150a,0x7c0072461509,0x75006e461508,0x6a0064451507,0x5f005a441606,0x351709,0x34170a,0x33170b,0x32170c,0x31180d,0x30180e,0x1c001030180f,0x2f180f,0x17000b2e1810,0x3700262e1811,0x29001a2d1811,0x3600242c1812,0x41002d2b1813,0x54003d2b1814,0x4c00352a1814,0x55003c291815,0x5e0043281816,0x99006d23191c,0xc6008e251a1f,0xc600932a1b1d,0xc300932c1b1c,0xa70085321b17,0xab0088331b17,0xa10081331b16,0x9b007e341b15,0x95007b351b14,0xd000b3e1c04,0x2500223e1c05,0x3500313d1c07,0x3800333c1c08,0x4600403c1c09,0x52004b3c1c0a,0x4a00423b1c0a,0x57004d3b1c0b,0x5b00513a1c0c,0x600054391c0d,0x6c005e391c0e,0x710061381c0f,0x760065371c10,0x7c0069361c11,0x82006d351c12,0x880071341c13,0x8e0074331c14,0x940078321c15,0xa00080301c17,0x9c007c2f1c17,0xa700842f1c18,0x4200302c1b12,0x3600272d1b11,0x351a09,0x361a08,0x3d1901]
  | 96 => #[0x3e1900,0x240024411901,0x2b002b411902,0x4c004a431904,0x530050431905,0x60005c441906,0x6c0067451907,0x73006c451908,0x7a0072451909,0x85007c46190a,0x8b008046180b,0x96008847180c,0x9d008d47180d,0xa4009147180e,0xab009647180f,0xae009948180f,0xb5009d481810,0xbc00a1481811,0xc300a5481812,0xca00a9481813,0xd100ac481814,0xd600ad481715,0xdd00b0481716,0xe200b1471717,0xf000b6471719,0xee00b5461719,0xf500b746171a,0xf300b645171a,0xfa00b845171b,0xff00b944171c,0xfd00b544161c,0x10200b543161d,0x10000b442161d,0x10500b541161e,0x10300b440161e,0x10000b23f161e,0x10800b43f161f,0x10200ae3e151f,0x10000ac3d151f,0xfd00ab3c151f,0xfa00a93b151f,0xf700a83a151f,0xf500a639151f,0xef009f38141f,0xec009e37141f,0xe4009b37141e,0xe1009936141e,0xde009735141e,0xd2009134141d,0xcf008f33141d,0xc3008633131c,0xc0008432131c,0xb7007f32131b,0xae007b32131a,0xa10072311319,0x97006d311318,0x8a0062311217,0x80005c311216,0x750054311215,0x69004c311214,0x5d0043311213,0x57003f321212,0x54003b321112,0x450030321111]
  | 97 => #[0x3f002c331110,0x2b001c33110f,0x23001534110e,0x34110d,0x34110c,0x35110c,0x35110b,0x36100a,0x371009,0x371008,0x381007,0x391006,0x3a1005,0x3a1004,0x3b1003,0x3c0f03,0x3d0f02,0x3d0f01,0x3e0f00,0x3f0f00,0x400f00,0x240024410f01,0x2a0029410f02,0x3a0038420e03,0x420040430e03,0x4f004c440e04,0x540050440e05,0x600059450e06,0x65005e460e06,0x6a0062460e07,0x74006a470e08,0x7e0070480e09,0x820070480d0a,0x860074490d0a,0x8f00784a0d0b,0xa900824d0d0e,0xb7008c4f0c10,0xcd0099520c13,0xd20099520c14,0xd4009d530c14,0xd900a1540b15,0xdd00a1540b16,0xe400a5550b17,0xeb00a9560b18,0xef00a9560b19,0xf100ad570b19,0xf100ad570a1a,0xf300b1580a1a,0xf700b1580a1b,0xfc00b1580a1c,0xfd00b5590a1c,0x10100b5590a1d,0xfc00b559091d,0xff00b559091e,0xfc00b559081f,0xfa00b158081f,0xf800ad57081f,0xee00a956071f,0xed00a555071f,0xe800a154071e,0xdf00a154061e,0xdd009d53061e,0xdc009952061e,0xd7009551061d]
  | 98 => #[0xd5009050061d,0xc9009050051c,0xc7008c4f051c,0xc200874e051b,0xbd00824d051a,0xae007d4c0419,0xac00784b0419,0xa700724a0418,0xa2006c490417,0x9f0066480417,0x9c0066480416,0x8d005f470315,0x870058460314,0x810050450313,0x7d0050450312,0x7a0048440312,0x6d0048440211,0x66003e430210,0x63003e43020f,0x5e003342020f,0x5b003342020e,0x57003342020d,0x4e002441020c,0x40002441010b,0x3d002441010a,0x35000b40010a,0x31000b400109,0x2d000b400108,0x29000b400107,0x24000b400106,0x900013f0106,0x3f0005,0x3f0004,0x3f0003,0x3f0002,0x3f0001,0x240024410004,0x240024410005,0x330033420007,0x330033420008,0x330033420009,0x3e003e43000a,0x48004844000b,0x48004844000c,0x50005045000c,0x50005045000d,0x58005846000e,0x58005846000f,0x5f005f470010,0x660066480011,0x6c006c490012,0x7800784b0014,0x8700874e0017,0x8c008c4f0018,0x900090500019,0x950095510019,0x99009952001a,0x9d009d53001b,0xa100a154001c,0xa500a555001c,0xa500a555001d,0xa900a956001d,0xad00ad57001d,0xb100b158001e]
  | 99 => #[0xb800b85a011f,0xbc00bc5b011f,0xbc00bc5b021f,0xbf00bf5c021f,0xbf00bf5c021e,0xbf00bf5c031e,0xbc00bc5b031d,0xd000b1580519,0xab00874e0711,0x9d007d4c070f,0x6a0058460808,0x55004b440806,0x390b08,0x390b09,0x380b0a,0x380b0b,0x370b0c,0x370c0c,0x240015370c0d,0x360024370c0e,0x44002e370c0f,0x390025360c0f,0x47002f360c10,0x530038360c11,0x5e003f360c12,0x620044360d12,0x6c004a360d13,0x750050360d14,0x7e0055360d15,0x940061370d17,0x9f006a370e18,0xa7006d370e19,0xab006f380e19,0xb30072380e1a,0xb60074390e1a,0xbd0077390e1b,0xcc00813a0f1c,0xcf00823b0f1c,0xd600843b0f1d,0xd900863c0f1d,0xe300883d0f1e,0xea00903e101e,0xed00913f101e,0xf300923f101f,0xf6009340101f,0xf8009441101f,0xfa009542101f,0xfc009543101f,0x102009d44111f,0x104009d45111f,0x106009e46111f,0x108009e47111f,0x102009e47111e,0x104009e48111e,0x10700a548121e,0x10900a649121e,0x10300a549121d,0x10500a64a121d,0x10000a64b121c,0xff00ac4c131b,0xf200aa4c1319,0xe500a84c1317,0xd400a74c1414,0xce00a54c1413]
  | 100 => #[0xc700a34c1412,0xbf009e4b1411,0xb8009b4b1410,0xb200984b140f,0xb000984a150f,0xaa00954a150e,0xa0008e49150d,0x9a008a49150c,0x90008348150b,0xca0090261a1f,0xcd0093271a1f,0xd10096281a1f,0xc90094281b1e,0xcd0096291b1e,0xd000992a1b1e,0xd3009c2b1b1e,0xc900962b1b1d,0xcd00992c1b1d,0xd0009c2d1b1d,0xca00992e1b1c,0xc70098301b1b,0xc00095311b1a,0xba0092321b19,0xbe0095331b19,0xb80092341b18,0xb2008f351b17,0xb60093361b17,0xad008c361b16,0xa70089371b15,0xa20086381b14,0xa40089381c14,0x9e0086391c13,0x95007f391c12,0x9900833a1c12,0x90007c3a1c11,0x9400803b1c11,0x8b00793b1c10,0x8600763c1c0f,0x8200733d1c0e,0x78006c3d1c0d,0x6f00643d1c0c,0x7400693e1c0c,0x6b00613e1c0b,0x6100593e1c0a,0x5e00573f1c09,0x54004f3f1c08,0x4a00453f1c07,0x3f003c3f1c06,0x340033401c04,0x290028401c03,0x1e001d401c02,0x110011401c01,0x59004d381c0d,0x7d0067321c13,0x8a0070301c15,0x361a09,0x371a08,0x3b1a04,0x340033411903,0x450043421904,0x5a0056431906,0x670062441907,0x6e0068441908,0x76006e441909]
  | 101 => #[0x81007845190a,0x88007c45180b,0x8f008145180c,0x99008a46180d,0xa1008e46180e,0xa8009346180f,0xaf0098461810,0xb6009c461811,0xbd00a0461812,0xc400a4461813,0xc900a6451814,0xce00a7451715,0xd600aa451716,0xdd00ad451717,0xda00ac441717,0xe200af441718,0xe900b2441719,0xe700b0431719,0xec00b142171a,0xf300b442171b,0xf100b241171b,0xf900b541171c,0xf400af40161c,0xf900b03f161d,0xf600ae3e161d,0xfb00af3d161e,0xf800ad3c161e,0xf500ac3b161e,0xfd00ae3b161f,0xf200a438151f,0xef00a237151f,0xec00a136151f,0xe9009f35151f,0xe3009834141f,0xe0009633141f,0xd7009233141e,0xd4009032141e,0xd1008e31141e,0xc8008a31141d,0xc5008730141d,0xb8007e30131c,0xb5007c2f131c,0xab00772f131b,0xa200712f131a,0x9e006e2e131a,0x9400682e1319,0x8900612e1318,0x86005d2e1218,0x7b00552e1217,0x7500522f1216,0x69004a2f1215,0x5c00402f1214,0x4e00352f1213,0x460030301212,0x42002c301112,0x2e001c301111,0x3b0027311111,0x240015311110,0x31110f,0x18000c32110f,0x32110e,0x33110d,0x33110c,0x34110b]
  | 102 => #[0x35100a,0x361009,0x371007,0x381006,0x391005,0x3c0f02,0x350034420f02,0x6f0066470e07,0xe200a1540b17,0xe900a5550b18,0xef00a9560a1a,0xf600ad570a1b,0xfa00ad570a1c,0xfe00ad570a1d,0xfa00b158091d,0xf800ad57091d,0xfc00ad57091e,0xf700a956081f,0xf500a555081f,0xeb00a154071f,0xe9009d53071f,0xe8009952071f,0xe3009551071e,0xda009551061e,0xd8009050061e,0xd6008c4f061e,0xd3008c4f061d,0xd100874e061d,0xcf00824d061d,0xc300824d051c,0xc1007d4c051c,0xba00724a051b,0xb700724a051a,0xa8006c490419,0xa50066480419,0xa0005f470418,0x9a0058460417,0x930050450416,0x870050450315,0x840048440315,0x800048440314,0x7d003e430314,0x7a003e430313,0x76003e430312,0x720033420312,0x650033420211,0x600024410211,0x5d0024410210,0x59002441020f,0x54001640020f,0x50001640020e,0x4c001640020d,0x47001640020c,0x3f00153f020c,0x2e000a3f010b,0x29000a3f010a,0x2300093f0109,0x1d00083f0108,0x1500063f0107]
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
  k < 6587 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6560 : ∀ i : Fin 27, validPacked (6560+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6587) : validPacked i := by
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
  have hh := validCert_6560 ⟨i-6560,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,528,24⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x2a0029002800270026002500240023002200210020001f001e001d001c001b,0x31003100310031003000300030002f002e002d002d002c002c002b002b002b,0x37003700370036003400350034003400330033003300330033003300330032,0x410040003f003e003e003d003d003d003c003c003b003a0039003900380037,0x510050004f004e004d004c004b004a00490048004700460045004400430042,0x610060005f005e005d005c005b005a00590058005700560055005400530052,0x70006f006f006e006d006c006b006a00690068006700660065006400630062,0x7e007d007c007c007b007a007a007900780077007600750074007300720071,0x8a00890088008800870086008500840083008200820081008100800080007f,0x93009200920091009100900090008f008e008d008d008c008c008b008b008b,0x9c009b009b009a009a00990099009800970097009600960095009400940093,0xa700a600a600a500a500a400a300a300a200a200a100a0009f009f009e009d,0xb100b100b000af00ae00ae00ad00ac00ac00ab00ab00aa00a900a900a800a8,0xc000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b300b2,0xd000cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c1,0xde00dd00dc00db00da00d900d900d800d700d600d500d400d300d200d100d1,0xeb00ea00ea00e900e800e800e700e700e600e500e400e300e200e100e000df,0xf200f100f100f100f000f000f000f000ef00ed00ed00ee00ed00ec00ec00ec,0xfa00fa00f900f800f800f700f700f600f500f400f400f400f300f300f300f3,0x107010601050104010401030102010201010101010000ff00fe00fd00fc00fb,0x115011401130112011101110110010f010e010d010d010c010b010a01090108,0x12101210120011f011e011e011d011c011b011b011a01190118011701170116,0x12d012c012b012a01290128012701260125012401230122011f012001210121,0x139013801370137013601350134013301330132013101310130012f012e012e,0x14601450145014401430142014101410140013f013f013e013d013c013b013a,0x14e014e014e014e014d014c014c014c014b014b014a014a0149014801470147,0x1530153015301520151015101510150014f014f014f014f014f014f014f014f,0x160015f015e015d015c015b015a015a01590159015801570156015501550154,0x16d016d016c016b016a01690168016701660165016501640163016201610161,0x17d017c017b017a0179017801770176017501740173017201710170016f016e,0x18a018901890188018701860185018501840183018201810180017f017e017d,0x196019601950194019301920192019101910190018f018e018d018c018b018b,0x1a0019f019f019f019e019e019d019c019b019b019a01990199019801980197,0x1a901a801a801a701a701a601a601a501a401a301a301a201a201a101a101a0,0x1b101b101b101b001b001af01af01ae01ad01ac01ac01ab01ab01aa01aa01a9,0x1ba01b901b901b801b801b701b701b701b601b601b501b501b401b301b301b2,0x1c501c401c301c201c101c101c001bf01bf01be01be01bd01bc01bc01bb01bb,0x1d301d201d101d001cf01ce01cd01cc01cb01cb01ca01c901c801c701c701c6,0x1e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d3,0x1f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e3,0x1fd01fc01fc01fb01fa01f901f801f701f601f601f501f401f401f301f301f2,0x20102000200020001ff01ff01ff01ff01fe01fe01fe01fe01fe01fd01fd01fd,0x208020802070206020502050204020402030203020302020202020102010201,0x2150214021302120212021102110210020f020e020d020c020b020b020a0209,0x22102210220021f021e021d021c021b021b021a021902180217021702160216,0x22f022e022d022c022c022b022a02290228022702260225022402230222]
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

def localPhase1 : Phase := ⟨0,32,552,12⟩
def refs1 : Array ℕ := #[0x2390238000c0237023602350234023302320231023002300003000200010000,0x24602450244024302420241001502400240023f023e023d023c023b023a023a,0x255025400290253025202510250024f024e024d024c024b024a024902480247,0x25c025c025c025c025b025b025b025a02590258025802570257025602560256,0x26102610261025f0260025f025e025e025d025d025d025d025d025d025d0033,0x26b026a026a0269026802670267026702660266026502650264026302620261,0x27b027a0279027802770276027502740273027202710270026f026e026d026c,0x28a02890288028702860285028402830282028202810280027f027e027d027c,0x298029702970296029502940293029202910290028f028e028d028c028b028a,0x2a502a402a302a202a102a002a0029f029f029e029d029c029b029a02990299,0x2b202b102b002af02ae02ad02ac02ac02ab02aa02aa02a902a802a702a702a6,0x2bc02bb02bb02ba02b902b802b802b702b602b502b502b402b402b302b302b3,0x9d02c402c402c302c302c202c202c102c002c002bf02bf02be02bd02bd02bc,0xa700a600a600a500a500a400a300a300a200a200a100a0009f009f009e009d,0x2cf02cf02ce02cd02cc02cc02cb02ca02c902c802c802c702c602c602c502c5,0x2de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d102d0,0x2ed02ec02eb02ea02e902e802e702e702e602e502e402e302e202e102e002df,0x2fb02fa02f902f802f702f602f602f502f402f302f202f102f002ef02ee02ee,0x3080307030703060305030503040304030303020301030002ff02fe02fd02fc,0x30f030e030e030e030d030d030d030d030c030a030a030b030a030903090309,0x317031703160315031503140314031303120311031103110310031003100310,0x32403230322032103210320031f031f031e031e031d031c031b031a03190318,0x3310330032f032e032d032d032c032b032a0329032903280327032603250325,0x33d033d033c033b033a033a0339033803370337033603350334033303330332,0x34c034b034a0349034803470346034503440343034203410340033f033e033d,0x35703560355035503540353035303520352035103500350034f034e034d034d,0x36403630363036203610360035f035f035e035d035d035c035b035a03590358,0x36b036b036b036b036a036a036a036a03690369036803680367036603650365,0x37003700370036f036e036e036e036e036d036d036c036c036c036c036c036c,0x37d037c037b037a037903780377037703760376037503740373037203720371,0x38a038a03890388038703860385038403830382038203810380037f037e037e,0x39a0399039803970396039503940393039203910390038f038e038d038c038b,0x3a603a503a503a403a303a203a103a103a0039f039e039e039d039c039b039a,0x3b203b203b103b103b003af03af03ae03ae03ad03ac03ab03aa03a903a803a7,0x3bc03bb03bb03bb03ba03ba03b903b803b703b703b603b503b503b403b403b3,0x3c703c603c503c403c303c203c203c103c003bf03bf03be03be03bd03bd03bc,0x3cf03cf03cf03ce03ce03cd03cd03cc03cb03ca03ca03c903c903c803c803c7,0x3d803d703d703d603d603d503d503d503d403d403d303d303d203d103d103d0,0x1c501c401c301c201c101c101c003dc01bf01be03db01bd01bc03da03d903d9,0x1d301d201d101d001cf01ce01cd01cc01cb01cb01ca01c901c801c701c701c6,0x3e503e403e303e203e103e003df03de03dd01d901d801d701d601d501d401d3,0x1f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e503e703e603e6,0x1fd01fc01fc01fb01fa01f901f801f701f601f601f501f401f401f301f301f2,0x3e802000200020001ff01ff01ff01ff01fe01fe01fe01fe01fe01fd01fd01fd,0x3e902080207020602050205020402040203020302030202020203e803e803e8,0x3ee03ed021302120212021102110210020f020e020d020d03ec03ec03eb03ea,0x3f303f303f203f1021e021d021c021b021b021a0219021803f003f003ef03ef,0x3fa03f903f803f803f7022a0229022802270226022503f603f503f4]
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

def localPhase2 : Phase := ⟨0,32,564,12⟩
def refs2 : Array ℕ := #[0x40804070238040604050404040304020401040003ff03ff03fe03fd03fc03fb,0x415041404130412041104100410040f040f040e040d040c040b040a04090409,0x42404230423042204210420041f041e041d041c041b041a0419041804170416,0x42c042c042b042b042a042a042a042904280427042704260426042504250425,0x431043104310430042f0430042f042f042e042d042d042d042d042d042d042d,0x43b043a043a0439043904380438043704360436043504350434043404330432,0x44b044a0449044804470446044504440443044204410440043f043e043d043c,0x45a04590458045704560455045404530452045204510450044f044e044d044c,0x4690468046804670466046504640463046204610460045f045e045d045c045b,0x477047604750475047404730473047204710470046f046e046d046c046b046a,0x482048104800480047f047e047d047d047c047b047b047a047a047904790478,0x48b048a048a0489048904880488048704860485048504840484048304830483,0x9d02c402c402c302c302c202c202c102c002c002bf02bf048d048c048c048b,0x496049504950494049304920491049104900490048f048e009f009f009e009d,0x4a104a104a0049f049e049d049c049b049b049a049a04990498049804970497,0x4b004af04ae04ad04ac04ab04aa04a904a804a704a604a504a404a304a304a2,0x4bc04bb04ba04b904b804b704b604b604b504b40460045f04b304b204b104b0,0x4c904c904c804c704c604c504c504c404c304c204c104c004bf04be04bd04bd,0x4d604d504d504d404d304d204d104d104d004d004cf04ce04cd04cc04cb04ca,0x4db04db04db04db04da04da04da04da04d804d804d804d904d804d704d704d7,0x4e404e404e304e204e204e104e104e004df04de04de04dd04dc04dc04dc04dc,0x4f204f104f004ef04ef04ee04ed04ed04ec04eb04ea04e904e804e704e604e5,0x4ff04fe04fd04fc04fb04fb04fa04f904f804f704f704f604f504f404f304f3,0x5070507033f0340034103410506050503450345050405030502050105010500,0x51505140513051205110510050f050e050d050c050b050a0509050805070507,0x520051f051e051e051d051c051c051b051b051a051905190518051705160516,0x52c052b052b052a036105290528052805270526052605250524052305220521,0x53305330533053305320532036a036a0531053105300530052f052e052d052d,0x536053605360535053405340534036e036d036d036d036d036d036d036d036d,0x540053f053e053d053c053b053a037703760376037503750539053805380537,0x546054605450388038703860385038403830382038205440543054205410541,0x39a039903980397039603950394054f054e054d054c054b054a054905480547,0x55705560556055505540553055205520551055001d7039e039d039c039b039a,0x3b203b203b103b103b003af03af03ae03ae03ad03ac03ab03aa03a903a803a8,0x55803bb03bb03bb03ba03ba03b903b803b703b703b603b503b503b403b403b3,0x55e03c603c603c303c3055d055d055c055b055a055a03be03be055903bd03bc,0x3cf03cf03cf03ce03ce03cd03cd03cc03cb03ca03ca03c903c903c803c8055e,0x1ba01b901b903d601b801b703d501b701b603d403d303d303d203d103d103d0,0x1c501c401c301c201c101c101c001bf01bf01be01be01bd01bc01bc01bb01bb,0x1d301d201d101d001cf01ce01cd01cc01cb01cb01ca01c901c801c701c701c6,0x1e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d3,0x55f01f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e3,0x1fd01fc01fc01fb01fa01fa0566056505640564056305620562056105610560,0x3e805690569056905680568056805680567056705670567056701fd01fd01fd,0x3e903e9056f056e056d056d056c056c056b056b056b056a056a03e803e803e8,0x3ee03ed05770576057605750575057405730572057105710570057003eb03ea,0x5820582058103f10580057f057e057d057d057c057b057a0579057905780578,0x3fb03fb058e058d058c058c058b058a05890007058805870586058505840583]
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

def localPhase3 : Phase := ⟨0,16,576,24⟩
def refs3 : Array ℕ := #[0x59b059a059a05990598059705960595059405930592059205910590058f033d,0x5a905a805a705a605a505a405a405a305a305a205a105a0059f059e059d059c,0x5b705b605b505b505b405b405b305b205b105b005af05ae05ad05ac05ab05aa,0x5c005c005bf05bf05bf05be05be05be05bd05bc05bb05bb05ba05b905b805b8,0x5c505c505c505c405c405c405c405c405c305c205c205c205c205c205c105c1,0x5d005cf05cf05ce05ce05cd05cc05cb05ca05ca05c905c805c705c705c705c6,0x5dd05dd05dc05db05da05da05d905d805d705d605d505d405d305d305d205d1,0x2df05ea05e905e805e704ab05e605e505e405e305e205e105e005df05df05de,0x5f705f605f605f505f405f305f205f105f005ef05ee05ee05ed05ec05eb02de,0x602060206010601060005ff05ff05fe05fd05fc05fb05fb05fa05f905f805f8,0x60c060b060b060a060906090608060806070606060606050605060406040603,0x48b048a048a048904890488048804870610060f060f060e060e060d060d060d,0x9c009b009b009a009a00990099009902c002c002bf048d048d048d048c048b,0x61c061b061b061a061a06190618061706160616061506140613061306120611,0x6280627062606250624062406230622062106200620061f061e061e061d061d,0x45b063506340633063206310630062f062e05e4062d062c062b062a062a0629,0x64206410640063f063e063d063c006b063b063a028f0639063806370636045a,0x64f064f064e064d064c064b064b064a06490648064706460645064406430643,0x65b065a065a0659065806580657065706560656065506540653065206510650,0x66106610660066006600660065f065f065e065e065e065e065e065d065d065c,0x66906680667066606650665066406640663066306630662066204de06610661,0x675067406730672067106700670066f066e04ec066d066c066b066a066a0669,0x683068206810680067f067f067e067d067c067b067b067a0679067806770676,0x3fb050705080509050a050a068a0689050e050e068806870686068506850684,0x69106900690068f068e0510068d068d068c068b058c058c058d058e03fb03fb,0x69d069d069c069b069a06990699069806970696069506950694069306920692,0x6a9052a06a806a806a706a606a506a406a306a206a1052406a0069f069f069e,0x532053206af06af06af06af06ae06ae06ad06ad06ac06ac06ab052c06aa06aa,0x536053605360535053405340534053406b106b106b006b006b0053305320532,0x540053f053e053d053c053b053a053a06b306b306b203750539053805380537,0x546054605450388038703860385038403830382038205440543054205410541,0x39a03990398039703960395039406b5054e054d054c054b06b4054905480547,0x6b806b703a506b603a303a201db03a101da039f039e039e039d039c039b039a,0x6c206c206c106c106c006bf06bf06be06be06bd06bc03ac06bb06ba06b903a7,0x6cd06cc06cb06cb06ca06c906c806c806c706c706c706c606c506c406c406c3,0x3c403c203c203c103c106d206d106d103be06d006d006cf06cf06ce06ce06cd,0x6d606d606d501ae01ae06d406d406d301ab01aa01aa03c703c703c503c503c4,0x6e006df06df06de06de06dd06dd06dd06dc06db06da06da06d906d806d806d7,0x6ec06eb06ea06e906e806e806e706e606e606e506e506e406e306e206e106e1,0x6f906f806f706f606f5039506f406b506f3054e06f206f106f006ef06ee06ed,0x706070507050704070307020701070006ff06fe06fd018206fc06fb06fa06f9,0x7130712071107110710070f070e070d070d070c070b070b070a070907080707,0x71e071d071d071d071c071c071b071a07190719071807170716071507150714,0x72307230722072207220722072207220721072007210720071f071e071e071e,0x72c072b072b072a072907290728072807270726072607260725072407230723,0x73807370737073607350734073307330732073207310730072f072e072e072d,0x7430743023b07420741023d0740073f073f073e073e073d073c073b073a0739,0x33d033d033f03400341074b074a074907480748074707460745074407440239]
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

def localPhase4 : Phase := ⟨16,16,576,24⟩
def refs4 : Array ℕ := #[0x74f074e059a074d074c059705960596059405930592059205910590058f033d,0x7590759075805a7075707560756075507550754075305a1075207510750059c,0x5b9076107600760075f075f075e075e075d05b105b1075c075c075b05ac075a,0x765076505c005c005c005bf05bf05bf0764076305bc05bc05bb0762076205b9,0x5c505c505c5076807680768076807680767076607660766076605c205c205c2,0x5d005cf05cf05ce05ce05cd05cc05cb05ca05ca05c805c805c705c7076905c6,0x76c05dd05dc05db076b05da05d9076a05d705d605d605d405d305d305d205d1,0x2df05ea05e905e805e704ab04aa05e505e405e405e205e105e0076d05df05de,0x5f705f6077205f5077105f3077005f1076f05ef05ee05ee05ed076e05eb02de,0x77d077d077c077c077b077a077a077907780777077607760775077405f80773,0x787078607850785078407830782078207810781078107800780077f077f077e,0x48d048d048c048b048b048a048a0489078a0789078906100610078807880788,0x78f078f078f078e078e078d078d009a078c078b078b078b02c002c002bf048d,0x79a079907990798079807970797079607950794079307930792079107910790,0x62807a407a3062507a207a2062307a107a0079f079f079e079d079d079c079b,0x45b063506340633063206310630062f07a705e405e2062c07a6062a076d07a5,0x64206410640063f063e063d063c063c063b063a028f063907a806370636045a,0x64f064f064e064d064c064b064b064a06490648064706460645064406430643,0x65b065a06590659065806580657065706560656065506540653065206510650,0x4de04de066106610661066104db04db07aa07aa07aa07aa07aa07a907a9065b,0x7b00669066907af07ae07ad07ad066507ac07ab07ab07ab066304df04df04de,0x7ba07b907b907b8067207b707b6067007b507b407b307b207b107b1066b07b0,0x7c5068307c407c307c207c207c107c0067d07bf07be07bd07bc067907bb0677,0x3fb07cb03fd0509050a050a068a068907ca07ca07c9068707c807c7068507c6,0x69107d0069007cf07ce051007cd068d068c068b07cc058c058d058e03fb03fb,0x52007d707d607d607d507d407d4051b051b051a0519051907d307d207d107d1,0x52c052b052a052a07da07da07d906a507d806a306a205250524052205220521,0x5330533053205320532053206af06af07dc07db07db06ad052f052d052d052c,0x536053605360535053405340534053406b106b106b106b106b1036d05330533,0x540053f053e053d053c053b053a053a06b306b306b203750539053805380537,0x7dd054605450388038703860385038403830382038205440543054205410541,0x39a0399039803970396039506f406b5054e054d054c07df06b40549054807de,0x3a603a503a503a403a303a203a103a103a0039f039e039e039d039c039b039a,0x3b203b203b103b103b003af03af03ae03ae03ad03ac03ac03aa03a903a803a7,0x3bc03bb03bb03bb03ba03ba03b803b803b703b703b603b503b503b403b403b3,0x3c703c503c503c403c403c203c203c103c003bf03bf03be03be03bd03bd03bc,0x1b101b106d701b001b001af01af01ae01ad01ac01ac01ab01ab01aa01aa03c7,0x7e507e407e407e307e307e207e207e107e001b601b501b501b301b301b301b1,0x6eb06eb07ed06e907ec07ec07eb07ea07ea07e907e907e807e707e707e607e6,0x6f906f806f706f606f5039506f406b5054e054e06f206f106f006ee06ee07ee,0x70607ef07050704070307020701070006ff06fe06fd018206fc06fb06fa06f9,0x7120712071107110710070f070e070d070d070c07f0070b070a070907080707,0x71e07f207f207f2071c071c071a071a07190718071807170716071507f10714,0x72407240724072307230723072307230721072107210721071f071e071e071e,0x7f707f607f607f507f5072a072a072907f407f407270727072607f307f30724,0x7ff07fe07fd07fc07fc07fb07fb073407fa07fa07f907f907f807f8072f07f7,0x809080908080807080607410805080408040803080308020801080108000800,0x33d033d033f03400341034105060505080d074807470746080c080b0744080a]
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

def localPhase5 : Phase := ⟨32,32,528,24⟩
def refs5 : Array ℕ := #[0x8140813081308120811081000080008080f080e000400040003000200010000,0x8200820081f081e081d081c081c081b081b081a081908190818081708160815,0x82b082a08290829082808280827082708260825082508240824082308220821,0x8300830083000320032003200310031082f082e082e082e002e082d082c082c,0x83408340834025e003400340833083308320832083208320832083108310830,0x410040003f003e003e003d003d0835003c003c003b003a0039003800380037,0x5100510838004e0837004d004b0836004a0048004800460045004500430043,0x610060005f005e005d005d005b005a083a0058005708390055005400540052,0x84108400840083f083e006c083d006a083c0068006600660065083b00630062,0x84e084e084d084d084c084b084b084a08490848084708460845084408430842,0x85908580857085708560856085508540853085308520851085108500850084f,0x970862086108610860085f085f085e085d085c085c085b085b085a085a085a,0x86a086a08690868086808670867078e08660865086508650864086408630097,0x8750874087308720871087008700870086f086f086e086d086c086c086c086b,0x8800880087f087e087d087c087b087a087a0879087908780877087708760876,0xc000bf00be00bd00bc00bb00ba00b900b700b7088400b5088300b308820881,0xd000cf00ce00cd00cc00cb00ca00c900c800c700c600c500c400c300c200c1,0xde00dd00dc00db00da00d900d900d800d700d600d500d400d300d200d100d1,0xeb00e900e900e900e800e800e700e700e600e500e400e300e200e100e000df,0xf5088a088a088a088908890889088908880887088608860886088508850885,0x8930893089208910890088f088f088e088d088c088c088c088b088b00f500f5,0x89f089e089d089c089c089b089a089a08990899089808970896089508950894,0x8ad08ac08ab08aa08a908a908a808a708a608a508a408a308a208a208a108a0,0x12108b808b708b608b508b508b4011c08b308b308b208b108b008af08af08ae,0x8c108c008c008bf08be08bd08bc012708bb08ba0123012308b9012001210121,0x8cf08ce08cd08cc08cb08ca08c908c808c808c708c608c608c508c408c308c2,0x14808db08da08da08d908d808d708d608d508d508d408d308d308d208d108d0,0x14f014f014f014f014f08e008e008e008df08df08de08de014b08dd08dc08dc,0x1530153015301520151015101510150014f014f014f014f014f014f014f014f,0x160015f015e015d015c015b015a015a01590159015801570156015501550154,0x8e1016d016c016b016a01690168016701660165016501640163016201610161,0x17d017c017b017a0179017808e708e60175017408e508e408e30170016f08e2,0x8ef08ee08ee08ed08ec08eb08ea08ea018408e9018208e80180017f017e017d,0x8fa08fa08f908f808f708f608f608f508f508f408f308f308f208f108f008f0,0x90609050905090409030902090109010900090008ff08fe08fe08fd08fc08fb,0x90e090d090d090c090c090b090b01a9090a0909090909080908090709060906,0x9170917091609150915091409140913091209110911091009100910090f090e,0x920091f091f091e091e091d091d091d091c091b091a091a0919091909180917,0x1c4092c092b092a092909280927092609250924092409230922092209210921,0x1d301d201d1093301cf01ce01cd093201cb0931093001c9092f092e092e092d,0x1e201e101e101df01de093501dc01db01da01d901d801d7093401d501d401d3,0x1f001f001ee01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e3,0x93c093b093b093b093a093901f7093801f501f501f50937093701f3093601f2,0x9400940093f093f093f093f02010201093e093e093e093e093e093c093c093d,0x949094909480947094609460945094509440944094309430942094109410940,0x95509540954095309530952095209510950094f094e094d094c094c094b094a,0x96509640963096209610960095f095e095d095c095b095a0959095809570956,0x22f022e022d022c022c022b022a02290229096a09690968096709670966]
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

def localPhase6 : Phase := ⟨32,32,552,12⟩
def refs6 : Array ℕ := #[0x97109700813096f096e096d02340234096c096b023002300003000200010000,0x97d097d097c097b097a0979081c097809780977097609760975097409730972,0x9880987098609860985098509840984098309820982098109810980097f097e,0x83108310831003300330033025c025c098c098b098b098b0259098a09890989,0x99009900990026002600260098f098f098e098e098e098e098e098d098d0831,0x26b026a026a0269026802670267099102660266026502650264026202620261,0x27b027b0994027809930277027509920274027202720270026f026f026d026d,0x28a02890288028702860286028402830996028202810995027f027e027e027c,0x99c099b099b099a0999029402920292099802900639028e028d0997028b028a,0x9a809a809a709a609a509a409a409a309a309a209a109a0099f099e099d099d,0x9b509b409b309b209b109b109b009af09ae09ae09ad09ac09ab09aa09aa09a9,0x9bb09bb09ba09ba009500940094009309b909b809b809b709b709b609b609b6,0x86b086b09c309c209c209c109c109c009bf09be09be09be09bd09bd09bc09bb,0x8750874087308720871087008700870086f086f086e086d086c086c086c086b,0x9cf09cf09ce09cd09cc09cb09ca09c909c809c709c709c609c509c509c409c4,0x2de02dd02dc02db02da02d902d802d709d402d509d302d309d202d109d109d0,0x2ed02ec02eb02ea02e902e802e702e702e602e502e402e302e202e102e002df,0x2fb02fa02f902f802f702f602f602f502f402f302f202f102f002ef02ee02ee,0x3080306030603060305030503040304030303020301030002ff02fe02fd02fc,0x31209da09da09da09d909d909d909d909d809d709d609d609d609d509d509d5,0x9e309e309e209e109e009df09df09de09dd09dc09dc09dc09db09db03120312,0x9ef09ee09ed09ec09ec09eb09ea09ea09e909e909e809e709e609e509e509e4,0x9fd09fc09fb09fa09f909f909f809f709f609f509f409f309f209f109f009f0,0x33d058f0590059105920592059303380a030a030a020a010a0009ff09ff09fe,0xa0c0a0b0a0b0a0a0a090a080a0703460a060a05034203420a04033f033e033d,0xa1a0a190a180a170a160a150a140a130a130a120a110a110a100a0f0a0e0a0d,0x3660a260a250a250a240a230a220a210a200a200a1f0a1e0a1e0a1d0a1c0a1b,0x36c036c036c036c036c036c036c036c015201520a290a2903690a280a270a27,0x37003700370036f036e036e036e036e036d036d036c036c036c036c036c036c,0x37d037c037b037a037903780377037703760376037503740373037203720371,0xa2a038a03890388038703860385038403830382038203810380037f037e037e,0x39a0399039803970396039506f40a2f039203910a2e0a2d0a2c038d038c0a2b,0xa370a360a360a350a340a330a320a3203a00a31039e0a30039d039c039b039a,0xa430a430a420a410a400a3f0a3f0a3e0a3e0a3d0a3c0a3c0a3b0a3a0a390a38,0xa4f0a4e0a4e0a4d0a4c0a4b0a4a0a4a0a490a490a480a470a470a460a450a44,0x1ad03ca01ac01ab03c901aa01aa03c70a530a520a520a510a510a500a4f0a4f,0xa5c0a5c0a5b0a5a0a5a0a590a590a580a570a560a560a550a550a550a5401ad,0xa650a640a640a630a630a620a620a620a610a600a5f0a5f0a5e0a5e0a5d0a5c,0x1c4092c092b092a0929092809270a69092509240a68092309220a670a660a66,0x1d301d201d1093301cf01ce01cd093201cb0931093001c9092f092e092e092d,0x3e503e403e403e203e10a6a03df03de03dd01d901d801d7093401d501d401d3,0x1f001f001ee01ee01ed01ec01eb01ea01e901e801e701e601e503e703e603e6,0x93c093b093b093b093a093901f7093801f501f501f50937093701f3093601f2,0x2030940093f093f093f093f02010201093e093e093e093e093e093c093c093d,0xa6b094909480947094609460945094509440944094309430942094209420203,0xa710a700954095309530952095209510950094f094e0a6f0a6e0a6e0a6d0a6c,0xa790a780a770a7609610960095f095e095d095c095b095a0a750a740a730a72,0x3fa03f903f803f803f7022a02290229096a096909680a7b0a7b0a7a]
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

def localPhase7 : Phase := ⟨32,32,564,12⟩
def refs7 : Array ℕ := #[0xa820a8109700a800a7f0a7e040304030a7d0a7c03ff03ff03fe03fd03fc03fb,0xa8e0a8e0a8d0a8c0a8b0a8a0a8a0a890a890a880a870a870a860a850a840a83,0xa990a980a970a970a960a960a950a950a940a930a930a920a920a910a900a8f,0xaa00aa0098d025d025d025d042b042b0a9f0a9e0a9e0a9d0a9c0a9b0a9a0a9a,0xaa40aa40aa4042f042f042f0aa30aa30aa20aa10aa10aa10aa10aa00aa00aa0,0x43b043a043a04390439043804380aa504360436043504350434043304330432,0x44b044b0aaa04480aa9044704450aa80aa7044204420440043f043f043d0aa6,0x45a04590458045704560456045404530aac045204510aab044f044e044e044c,0xab30ab20ab20ab10ab004650aaf04630aae0461045f045f045e0aad045c045b,0xac00ac00abf0abf0abe0abd0abd0abc0abb0aba0ab90ab80ab70ab60ab50ab4,0xacc0acb0aca0aca0ac90ac90ac80ac70ac60ac50ac40ac30ac30ac20ac20ac1,0x2c002c002bf02bf048d048c048c048b0ad00acf0acf0ace0ace0acd0acd0acd,0x86b086b09c309c209c209c109c109c009bf09be09be09be078c078c078b02c0,0xad90ad80ad70ad60ad50ad40ad40ad40ad30ad30ad20ad1086c086c086c086b,0xae40ae40ae30ae20ae10ae00adf0ade0ade0add0add0adc0adb0adb0ada0ada,0x4b004af04ae04ad04ac04ab04aa04a904a704a70ae804a50ae704a30ae60ae5,0x4bc04bb04ba04b904b804b704b604b604b504b40460045f04b304b204b104b0,0x4c904c904c804c704c604c504c504c404c304c204c104c004bf04be04bd04bd,0x4d604d404d404d404d304d204d104d104d004d004cf04ce04cd04cc04cb04ca,0xaeb04dd04dd04dd03100310031003100aea0aea0ae90ae90ae904d604d604d6,0xaf50af50af40af30af20af10af10af00aef0aee0aee0aed0aec0aec0aeb0aeb,0xb020b010b000aff0aff0afe0afd0afd0afc0afb0afa0af90af80af70af70af6,0xb0f0b0e0b0d0b0c0b0b0b0b0b0a0b090b080b070b060b050b040b040b030b03,0x50707cb0b160b15074b074b074a0505080d080d0b140b130b120b110b110b10,0xb1f0b1e0b1e0b1d0b1c0b1b0b1a050f0b190b18050b050b0b17050805070507,0xb2d0b2c0b2b0b2a0b290b280b270b260b260b250b240b240b230b220b210b20,0x52e0b380b370b370a240b360b350b340b330b330b320b310b310b300b2f0b2e,0x36d036d036d036d036d036d036c036c0b3c0b3c0b3b0b3b05310b3a0b390b39,0x536053605360535053405340534036e036d036d036d036d036d036d036d036d,0x540053f053e053d053c053b053a037703760376037503750539053805380537,0x7dd054605450388038703860385038403830382038205440543054205410541,0x39a0399039803970396039506f406b5054e054d06f207df06b40549054807de,0xb430b420b420b410b400b3f0b3e0b3e05510b3d01d70a30039d039c039b039a,0xa430a430a420a410a400a3f0a3f0a3e0a3e0a3d0a3c0a3c0a3b0a3a0a390a39,0xb440a4e0a4e0a4d0a4c0a4b0a4a0a4a0a490a490a480a470a470a460a450a44,0x3cb03ca03ca03c903c903c803c8055e0b470b460b460a510a510b450a4f0a4f,0xa5c0a5c0a5b0a5a0a5a0a590a590a580a570a560a560a550a550a550a5403cb,0x920091f091f0a63091e091d0a62091d091c0a600a5f0a5f0a5e0a5e0a5d0a5c,0x1c4092c092b092a092909280927092609250924092409230922092209210921,0x1d301d201d1093301cf01ce01cd093201cb0931093001c9092f092e092e092d,0x1e201e101e101df01de093501dc01db01da01d901d801d7093401d501d401d3,0xb4801f001ee01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e3,0x93c093b093b093b093a093a05650b4b0563056305630b4a0b4a05610b490560,0x2030203020202020202020203e803e80b4c0b4c0b4c0b4c0b4c093c093c093d,0xa6b0a6b0b530b520b510b510b500b500b4f0b4f0b4e0b4e0b4d094209420203,0xa710a700a700b5b0b5b0b5a0b5a0b590b580b570b560b550b540b540a6d0a6c,0xb6a0b690b680a760b670b660b650b640b630b620b610b600b5f0b5e0b5d0b5c,0x3fb03fb058e058d058c058c058b058a058905890b6f0b6e0b6d0b6c0b6c0b6b]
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

def localPhase8 : Phase := ⟨32,16,576,24⟩
def refs8 : Array ℕ := #[0xb73074e074e074d074c0b72059605960b710b700592059205910590058f033d,0xb7e0b7e0b7d0b7d0b7c0b7b0b7b0b7a0b7a0b790b7807530b770b760b750b74,0x7620b880b870b860b850b840b830b830b820b82075d0b810b810b800b800b7f,0xb8c076507650765076505c005c005c00b8b0b8a0763076307630b890b890762,0x5c50b8d0b8d0768076807680768076807670766076607660766076607660766,0x5d00b8f05cf0b8e05ce05cd05cc05cb05ca05ca05c805c805c70769076905c6,0x76c05dd05dc0b93076b05da0b92076a05d70b9105d605d40b9005d305d205d1,0x2df05ea05e905e805e704ab04aa05e505e405e405e205e107a6076d05df0b94,0xb97077207720b9607710b95077005f1076f05ef05ee05ee05ed076e05eb02de,0xba10ba10ba00ba00b9f0b9e0b9e0b9d0b9c0b9b07760b9a0b990b9807730773,0xbab0baa0ba90ba90ba80ba80ba70ba60ba50ba50ba50ba40ba40ba30ba30ba2,0x2c002c002bf048d048d048d048c048b0bae0bad0bad078a078a0bac0bac0bab,0x86a086a08690868086808670867078e09bf09bf09be09be078c078b078b078b,0xbb80bb70bb70bb60bb60bb50bb50bb40bb30bb30bb20bb10bb00bb00bb00baf,0xbc207a40bc10bc007a20bbf0bbe07a10bbd0bbc0bbc0bbb0bba0bba0bb90bb9,0x45b063506340bc3063206310630062f07a705e405e2062c07a6062a076d07a5,0x64206410640063f063e063d063c063c063b063a028f063907a806370636045a,0x64f064f064e064d064c064b064b064a06490648064706460645064406430643,0xbc50659065906590bc40bc40657065706560656065506540653065206510650,0x4df04df04df04de04de04de04dc04dc0bc70bc70bc70bc70bc70bc60bc60bc5,0xbcc0bcc07b00bcb0bca0bca07ae07ae0bc90bc907ac07ac07ac0bc80bc80bc8,0xbd50bd40bd40bd30bd30bd20bd207b70bd10afc0bd00bd00bcf0bce0bce0bcd,0xbdf07c50bde0bdd0bdc0bdc0bdb0bda07c00bd907bf0bd80bd70bd70bd60bd6,0x3fb07cb03fd03fe03ff03ff0400068907ca07ca07c90be20be107c707c70be0,0xbe507d007d00be407ce0b1b07cd07cd0be3068b07cc07cc058d058e03fb03fb,0xbef05200bee0bee0bed0bec0bec0beb0beb0bea0be90be90be80be70be60be6,0x52d0bf60bf6052b0bf50bf40bf30bf30bf207d807d80bf105250b2f05230bf0,0x36d036d0533053305330533053205320bf707dc07dc07db0530052e052e052d,0x536053605360535053405340534053406b106b106b106b106b1036d036d036d,0x540053f053e053d053c053b053a053a06b306b306b203750539053805380537,0x7dd05460bf90bf8038703860385038403830382038205440543054205410541,0x39a03990bfa03970396039506f406b5054e054d06f207df06b40549054907de,0x3a60a360a3603a403a30a3303a10a3203a0039f039e039e039d039c039b039a,0xc020c020c010c010c000bff0bff0bfe0bfe0bfd03ab03ab03aa0a3a0bfc0bfb,0xc0c0c0b0c0b0c0a0c090c090c080c080c070c070c070c060c050c040c040c03,0x1ab01aa01aa03c703c703c503c503c40a510c0e0c0e03c003c00c0d0c0d0c0c,0xc100c1001b2091309130c0f0c0f01b00910090f090f01ad01ad01ac01ac01ab,0xc180c170c170c160c160c150c150c150c140c130c120c120c110c110c110c10,0xc210c2107ed0c2007ec0c1f0c1e07ea0c1d0c1c0c1c0c1b0c1a0c1a0c190c19,0x6f906f806f706f606f50395039406b5054e054d06f207df06f006ee054907ee,0x70607ef070507040c230702070107000c2206fe06fd018206fc06fb06fa06f9,0x7120712071107110710070f070e070d070d070c07f0070b070a0c2407080707,0xc2707f207f20c260c250c25071a071a07180718071807160716071507f10714,0x7f307f307f3072407240724072407240c290c290c290c290c280c270c270c27,0xc300c2f0c2e0c2d0c2c0c2c07f507f50c2b0c2b0c2b07f407f40c2a0c2a0c2a,0xc3d0c3c07fe0c3b0c3a0c390c380c380c370c360c350c340c330c320c320c31,0xc4808090c470c460c4508060c440c430c430c420c410c400c3f0c3f0c3e0c3e,0x33d033d033f03400341034105060505080d080d0b140be20be1080b080b0c49]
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

def localPhase9 : Phase := ⟨48,16,576,24⟩
def refs9 : Array ℕ := #[0xb730c4e074e0c4d0c4c0b720c4b05960b710b700c4a059205910590058f033d,0xc560c560c550c550c540c530c530c520c520c510b780b780b770c500b750c4f,0xb890c600c5f0b870c5e0b850c5d0c5c0c5b0c5b0b820c5a0c590c580c580c57,0xb8c0b8c0b8c0b8c0b8c0765076507650c62043004300b8a0b8a0c610c610b89,0xb8d0b8d0b8d076807680c650c650c650c640c630c630c630c630c630c630766,0x5d00b8f05cf0b8e05ce05cd05cc05cb05ca05ca05c805c805c70769076905c6,0x76c05dd0c690b93076b076b0b92076a0c680b9105d60c670b9005d30c6605d1,0x2df05ea05e905e805e705e704aa05e50c6a05e405e2062c07a6076d076d0b94,0xb970c6f0c6f0b960c6e0b9507700c6d076f0c6c05ee0c6b05ed076e05eb02de,0xc790c790c780c780c770c760c760c750c740c730b9a0b9a0c720c710c700c70,0xc830c820c810c810c800c800c7f0c7f0c7e0c7d0c7d0c7c0c7c0c7b0c7b0c7a,0x78c078b078b078b02c002c002bf048d0c860c860c850bae0bae0c840c840c84,0xc8c0c8c0c8b0c8a0c8a0c890c8908680c880c870c8709bf09bf09bf09be09be,0xc970c960c960c950c950c940c940c930c920c910c900c900c8f0c8f0c8e0c8d,0xbc20c9f0bc10c9e0bbf0bbf0c9d0c9c0bbd0c9b0c9b0c9a0c990c990c980c98,0x45b063506340bc3063206310ca1062f07a705e305e205e107a6076d076d0ca0,0x64206410640063f063e063d063c063c063b063a028f063907a806370636045a,0x64f064f064e064d064c064b064b064a06490648064706460645064406430643,0xca40ca30ca30ca30bc40bc40ca20ca206560655065506540653065206510650,0xaee0bc80bc80bc804df04df0aeb04dd0ca60ca60ca60ca60ca60ca50ca50ca4,0xcac0bcd0bcd0cab0caa0ca90ca90bca0ca80ca70ca70bc90bc90aef0aee0aee,0xcba0cb90cb80cb70cb60cb50cb40cb40cb30cb20cb10cb00caf0cae0bcf0cad,0xbdf0bdf0cc40bdd0cc30cc30cc20cc10cc10cc00cc00cbf0cbe0cbd0cbc0cbb,0x3fb07cb03fd03fe03ff03ff04000401040204020cc70be20be10cc60cc60cc5,0xccd0ccc0ccc0be40ccb0b1b0cca07cd0be30cc907cc07cc0cc8058e03fb03fb,0xb2d0bef0cd20cd20cd10cd00cd00b260b260b250b240b240ccf0be70cce0be6,0x52e0b370b370bf60cd50bf50cd40cd40cd30cd30bf20b310b310b300b2f0b2e,0x36d036d036d036d036d036d05330533036f0bf70bf707dc05310b390b390b39,0x536053605360535053405340534053406b106b106b106b106b1036d036d036d,0x540053f053e053d053c053b053a053a06b306b306b203750539053805380537,0x7dd07dd0bf90bf8038703870cd7038403830cd6038205440543054205410541,0x39a03990bfa03970396039606f406b5054e054e06f207df06b406ee054907de,0xa370a360a360a350a340a3303a10a3203a00a31039e0a30039d039c039b039a,0xa430a430a420a410a400a3f0a3f0a3e0a3e0a3d0a3c0a3c0a3b0a3a0bfc0a38,0xa4f0a4e0a4e0a4d0a4c0a4b0a4a0a4a0a490a490a490a470a470a460a450a44,0x1ad01ac01ac01ab01ab01aa01aa03c70a530a520a520a510a510a500a500a4f,0x917091609160915091409140914091309120911091109100910090f090f01ad,0xcdd0cdc0cdc0cdb0cda0cd90cd90cd90cd8091b091a091a0919091909180917,0xc2107dd0ce40c200c1f0c1f0ce30c1d0ce20ce10ce10ce00cdf0cdf0cde0cde,0x6f906f806f70ce506f50395039406b5054e054d06f207df06b406ee054907de,0x70607ef070507040c230702070107000c2206fe06fd018206fc06fb06fa06f9,0x7120712071107110710070e070e070d070d070c07f0070b070a0c2407080707,0xcea0c260c260c260c250ce90ce80ce8071807180ce70716071607f107f10ce6,0xced0c2a0c2a0c2a07f307f307f307f30cec0cec0cec0cec0ceb0cea0cea0cea,0xcf30cf20cf20cf10cf10c2d0c2d0c2c0cf00cef0cef0cef0c2b0cee0ced0ced,0xcfb0cfa0cfa0cf90cf90cf80cf80c390cf70cf70cf60cf60cf50cf50c330cf4,0xd080c480d070d060d050c450d040d030d020d010c420d000cff0cfe0cfd0cfc,0x33d033d033f03400341034105060505080d080d0b140be20be10d0a0d0a0d09]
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

def localPhase10 : Phase := ⟨0,32,600,24⟩
def refs10 : Array ℕ := #[0xd120d110d110d100d0f0d0e0d0d0d0c0d0b08b408b508b508b608b708b80121,0xd1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d190d180d170d160d150d140d130d13,0xd2e0d2d0d2d0d2c0d2b0d2a0d290d280d270d260d250d240d230d220d210d20,0xd350d350d350d350d340d340d340d330d320d310d310d300d300d2f0d2f0d2f,0xd3b0d3b0d3b0d3a0d390d3a0d390d380d370d370d370d370d370d370d370d36,0xd450d440d440d430d430d420d420d410d400d400d3f0d3f0d3e0d3e0d3d0d3c,0xd550d540d530d520d510d500d4f0d4e0d4d0d4c0d4b0d4a0d490d480d470d46,0xc10d600d5f0d5e0d5d0d5c0d5b0d5a0d5902d509d30d5809d209d10d570d56,0xd6e0d6d0d6d0d6c0d6b0d6a0d690d680d670d660d650d640d630d620d6100c0,0xd7a0d790d780d780d770d760d760d750d750d740d730d720d710d700d6f0d6f,0x60c060b060a060a06090d7b0608060806070606060606050605060406040603,0x930d7c0d7c02b902b902b802b802b704860485048504840484048304830483,0xd820d810d810d800d800d7f0d7f0d7e0d7d0862086108610860085f085f0093,0xd8e0d8d0d8d0d8c0d8c0d8b0d8a0d8a0d890d880d870d860d850d850d840d83,0xd9a0d990d980d970d960d960d950d940d930d920d920d910d900d900d8f0d8f,0x620da00d9f02870286028502840283099604520d9e0aab0d9d0d9c0d9c0d9b,0xdaf0dae0dad0dac0dab0daa0da90da80da70da60da50da40da30da20da10061,0xdbc0dbc0dbb0dba0db90db80db80db70db60db50db40db30db20db10db00db0,0xdc90dc80dc80dc70dc60dc50dc40dc40dc30dc30dc20dc10dc00dbf0dbe0dbd,0xdd00dcf0dcf0dcf0dce0dce0dce0dce0dcd0dcd0dcd0dcc0dcb0dca0dca0dca,0xdd80dd80dd70dd60dd60dd50dd50dd40dd30dd20dd20dd20dd10dd10dd10dd1,0xde50de40de30de20de20de10de00de00ddf0ddf0dde0ddd0ddc0ddb0dda0dd9,0xdf20df10df00def0dee0dee0ded0dec0deb0dea0dea0de90de80de70de60de6,0x3fa03f903f803f803f70df80df70df70df60df5068f0df40df40df3,0xe030e020e010e000dff0dfe0dfd0dfc0dfb0dfa0df9022c022d022e022f0000,0xe0e0e0d0e0c0e0c0e0b0e0a0e0a0e090e090e080e070e070e060e050e040e04,0xe1b0e1a0e1a0e190e180e170e160e160e150e140e140e130e120e110e100e0f,0xe220e220e2206b00e210e210e210e210e200e200e1f0e1f0e1e0e1d0e1c0e1c,0xe260e260e260e250e240e240e240e240e230e230e230e230e230e230e230e23,0xe320e310e300e2f0e2e0e2d0e2c0e2c0e2b0e2b0e2a06b20e290e280e280e27,0x546054605450e3d0e3c0e3b0e3a0e390e380e370e370e360e350e340e330e33,0x1d301d201d101d001cf01ce01cd054f054e054d054c054b054a054905480547,0x55705560556055505540553055205520551055001d701d701d601d501d401d3,0x3b203b203b103b103b003af03af03ae03ae03ad03ac03ab03aa03a903a803a8,0x3bc03bb03bb03bb03ba03ba03b903b803b703b703b603b503b503b403b403b3,0x1a903c503c503c403c403c203c203c103c003bf03bf03be03be03bd03bd03bc,0xe410e410e410e400e400e3f0e3f0e3e090e090d090d090c090c090b090b01a9,0x7e507e407e407e307e307e207e207e207e007e00e450e450e440e430e430e42,0xe4f0e4e0e4d0e4c0e4b0e4b0e4a0e490e490e480e480e470e4607e707e607e6,0x17d017c017b017a01790e540e530a2f039203920a2e0a2d0e520e510e510e50,0xe5f0e5e0e5d0e5c0e5b0e5a0e590e580e570e560e5501810180017f017e017d,0xe6e0e6d0e6c0e6b0e6a0e690e680e670e660e650e640e630e620e610e600e60,0xe7a0e790e790e780e770e760e750e740e730e730e720e710e710e700e700e6f,0xe7f0e7e0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7b0e7b0e7b0e7b0e7a0e7a0e7a,0xe860e860e850e840e830e830e820e820e810e810e810e800e800e7f0e7f0e7f,0xe920e910e900e8f0e8f0e8e0e8e0e8d0e8c0e8b0e8a0e8a0e890e890e880e87,0xe9e0e9e0e9d0e9c0e9b0e9a0e990e980e980e970e960e950e940e940e930e93,0x12101210120011f012201220ea70ea60ea505950ea40ea30ea20ea10ea00e9f]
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

def localPhase11 : Phase := ⟨0,32,624,24⟩
def refs11 : Array ℕ := #[0xeb50eb40eb40eb30eb20eb10eb00eaf0eae0ead0eac0eac0eab0eaa0ea90ea8,0xec20ec10ec00ebf0ebe0ebd0ebd0ebc0ebc0ebb0eba0eb90eb80eb70eb60eb6,0xed10ed00ed00ecf0ece0ecd0ecc0ecb0eca0ec90ec80ec70ec60ec50ec40ec3,0xed90ed90ed90ed90ed80ed80ed80ed70ed60ed50ed50ed40ed40ed30ed30ed2,0xedf0edf0edf0ede0edd0ede0edd0edc0edb0edb0edb0edb0edb0edb0edb0eda,0xee90ee80ee80ee70ee70ee60ee60ee50ee40ee40ee30ee30ee20ee20ee10ee0,0xef90ef80ef70ef60ef50ef40ef30ef20ef10ef00eef0eee0eed0eec0eeb0eea,0xf040f030f020f010f000eff0efe0efd00b700b708840efc088308820efb0efa,0xd6e0d6d0d6d0d6c0d6b0d6a0d690d680f0b0f0a0f090f080f070f060f050f04,0x6020f0c06010601060005ff05ff05fe0d750d740d730d720d710d700d6f0d6f,0xf1402b102b002b00f130f120f11047d047c0f100f100f0f0f0f0f0e0f0e0f0d,0xf190f180f180f170f170f160f160f15008e008d008d008c008c008b008b008b,0xf230f220f220f210f210f200f200f1f0f1e0f1d0f1c0f1c0f1b0f1a0f1a0f19,0xec30f2e0f2e0f2d0f2d0f2c0f2b0f2b0f2a0f290f280f270f260f260f250f24,0xf390f390f380f370f360f360f350f340f330f320f320f310f300f300f2f0f2f,0xf460f450f440f430f420f410f400f3f0f3e00580f3d08390f3c0f3b0f3b0f3a,0xf540f530f520f510f500f4f0f4e0f4e0f4d0f4c0f4b0f4a0f490f480f470f46,0xf610f610f600f5f0f5e0f5d0f5d0f5c0f5b0f5a0f590f580f570f560f550f55,0xf6e0f6d0f6d0f6c0f6b0f6b0f6a0f6a0f690f680f670f660f650f640f630f62,0xf740f740f740f740f730f730f720f720f700f700f700f710f700f6f0f6f0f6f,0xf7e0f7d0f7c0f7b0f7b0f7a0f7a0f790f780f770f770f760f750f750f750f75,0xf8b0f8a0f890f880f880f870f860f860f850f850f840f830f820f810f800f7f,0xf970f960f950f940f930f930f920f9106970f900f900f8f0f8e0f8d0f8c0f8c,0xfa30fa30fa20fa10fa00fa00f9f0f9e0f9d0f9d0f9c0f9b0f9a0f990f990f98,0xfaf0fae0fad0fac0fab0faa0fa90fa80fa70fa60fa50fa40fa10fa20fa30fa3,0xfba0fb90fb80fb80fb70fb60fb60fb50fb50fb40fb30fb30fb20fb10fb00fb0,0xfc70fc60fc60fc50fc40fc30fc20fc20fc10fc00fc00fbf0fbe0fbd0fbc0fbb,0xfce0fce0fce0e220fcd0fcd0fcd0fcd0fcc0fcc0fcb0fcb0fca0fc90fc80fc8,0xfd20fd20fd20fd10fd00fd00fd00fd00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf,0xe320e310e300e2f0e2e0e2d0e2c0e2c0e2b0e2b0e2a0e2a0fd50fd40fd40fd3,0xfe20fe20fe10fe00fdf0fde0fdd0fdc0fdb0fda0fda0fd90fd80fd70fd60e33,0x1d301d201d101d001cf01ce01cd093201cb093109300fe60fe5092e0fe40fe3,0x55705560556055505540553055205520551055001d701d701d601d501d401d3,0x3b203b203b103b103b003af03af03ae03ae03ad03ac03ab03aa03a903a803a8,0x1a0019f019f019f019e019e019d019c019b03b703b603b503b503b403b403b3,0x1a901a801a801a701a701a601a601a501a401a301a301a201a201a101a101a0,0xfe80fe80fe80fe70fe70e3f0e3f0e3e090e090d090d090c090c090b090b01a9,0xff10ff00ff00fef0fef0fee0fee0fee0fed0fed0fec0fec0feb0fea0fea0fe9,0xffc0ffb0ffa0ff90ff80ff80ff70ff60ff60ff50ff50ff40ff30e460ff20ff2,0x1009100810071006100510041003100210011001100008e40fff0ffe0ffe0ffd,0x101810171016101510141013101210111010100f100e100d100c100b100a1009,0x10271026102510241023102210211020101f101e101d101c101b101a10191019,0x1032103110311030102f102f102e102d102c102c102b102a102a102910291028,0x1037103610361036103510351035103410331033103310331033103210321032,0x103e103e103d103c103b103b103a103a10391039103910381038103710371037,0x104a10491048104710471046104610451044104310421042104110411040103f,0x1057105710561055105410531052105110511050104f104e104d104d104c104b,0xea80ea8106410631062106210611060105f105e105d105c105b105a10591058]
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

def localPhase12 : Phase := ⟨32,32,600,24⟩
def refs12 : Array ℕ := #[0x106b106a106a1069106810670d0d0d0d1066106508b508b508b608b708b80121,0x107810771076107510741073107310721072107110701070106f106e106d106c,0x108310821081108110801080107f107f107e107d107d107c107c107b107a1079,0x1088108810880d360d360d360d350d3510871086108610860d32108510841084,0x108d108d108d0d390d390d39108c108b108a108a108a108a108a108910891088,0xd450d440d440d430d430d420d42108e0d400d400d3f0d3f0d3e0d3d0d3d0d3c,0xd550d5510930d5210920d510d4f109110900d4c0d4c0d4a0d490d490d47108f,0xc10d600d5f0d5e0d5d0d5d0d5b0d5a109402d509d302d309d209d109d10d56,0x109a10991099109810970d6a0d680d6810960d660d640d640d6310950d6100c0,0x10a510a510a410a410a310a210a210a110a110a0109f109e109d109c109b109b,0xbab0baa0ba90ba90ba80ba80ba70ba60ba50ba510a70ba40ba40ba30ba310a6,0x9700970096009600950094009400930ad00acf0acf0ace0ace0acd0acd0acd,0x10b010b010af10ae10ae10ad10ad10ac10ab10aa10aa10aa10a910a910a80097,0x10bc10bb10ba10b910b810b710b710b710b610b510b410b310b210b210b210b1,0x10c910c810c710c610c510c410c310c210c110c010c010bf10be10be10bd10bd,0x620da00d9f028702860285028402830282045204510aab044f0d9c044e10ca,0xdaf0dae0dad0dac0dab0daa0da90da80da70da60da50da40da30da20da10061,0xdbc0dbc0dbb0dba0db90db80db80db70db60db50db40db30db20db10db00db0,0xdc90dc70dc70dc70dc60dc50dc40dc40dc30dc30dc20dc10dc00dbf0dbe0dbd,0xdd310cf10cf10cf10ce10ce10ce10ce10cd10cd10cc10cc10cb0dc90dc90dc9,0x10d810d810d710d610d510d410d410d310d210d110d110d110d010d00dd30dd3,0x10e510e410e310e210e210e110e010e010df10df10de10dd10dc10db10da10d9,0x10f210f110f010ef10ee10ee10ed10ec10eb10ea10e910e810e710e710e610e6,0x1000200030004000400050df8058905890b6f0b6e0b6d10f410f410f3,0x10fd10fc10fc10fb10fa10f910f80dfd10f710f60df90df910f5022e022f0000,0x110b110a11091108110711061105110411041103110211021101110010ff10fe,0xe1d1117111611161115111411131112111111111110110f110f110e110d110c,0xe230e230e2306b106b106b106b106b105350535111a111a0e20111911181118,0xe260e260e260e250e240e240e240e240e230e230e230e230e230e230e230e23,0xe320e310e300e2f0e2e0e2d0e2c0e2c0e2b0e2b0e2a06b20e290e280e280e27,0x7dd054605450e3d0e3c0e3b0e3a0e390e380e370e370e360e350e340e330e33,0x1d301d201d101d001cf01ce111b06b5054e054d06f207df06b40549054807de,0xb430b420b420b410b400b3f0b3e0b3e05510b3d01d7111c01d601d501d401d3,0xa430a430a420a410a400a3f0a3f0a3e0a3e0a3d0a3c0a3c0a3b0a3a0a390a39,0xa4f0a4e0a4e0a4d0a4c0a4b0a4a0a4a0a490a490a480a470a470a460a450a44,0x90e01ac01ac01ab01ab01aa01aa03c70a530a520a520a510a510a500a4f0a4f,0x112511251124112311231122112211211120111f111f111e111e111e111d090e,0xcdd112b112b0cda0cda112a112a112a11290cd8112811281127112711261125,0xe4e0a2a113511341133113211311130112f112e112e112d112c0cdf0cde0cde,0x17d017c017b113601790e540e5303930392039103900a2d0a2c038d038d0a2b,0xe5f0e5e0e5e0e5c0e5b11380e590e580e570e560e5501811137017f017e017d,0xe6d0e6d0e6b0e6b0e6a0e690e680e670e660e650e640e630e620e610e600e60,0x113f113e113e113e113d113c0e74113b0e720e720e72113a113a0e7011390e6f,0x114311430e800e800e800e800e7f0e7f11421141114111411141113f113f1140,0x114c114c114b114a114911491148114811471147114611451144114411441143,0x115811571157115611561155115511541153115211511150114f114f114e114d,0x116811671166116511641163116211611160115f115e115d115c115b115a1159,0x12101210120011f012201220ea70ea60ea50ea50a020a010a00116a116a1169]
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

def localPhase13 : Phase := ⟨32,32,624,24⟩
def refs13 : Array ℕ := #[0x117111701170116f116e116d0eb00eb0116c116b0eac0eac0eab0eaa0ea90ea8,0x117d117d117c117b117a11791179117811781177117611761175117411731172,0x11891188118711871186118611851184118311821182118111811180117f117e,0x118f118f118f0eda0eda0eda0ed90ed9118e118d118d118d0ed6118c118b118a,0x1194119411940edd0edd0edd119311921191119111911191119111901190118f,0xee90ee80ee80ee70ee70ee60ee611950ee40ee40ee30ee30ee20ee10ee10ee0,0xef90ef911990ef611980ef50ef3119711960ef00ef00eee0eed0eed0eeb0eeb,0xf040f030f020f010f000f000efe0efd00b800b7088400b50883088208820efa,0x109a10991099109810970d6a0d680d68119b0f0a0f080f080f07119a0f050f04,0xba10ba10ba00ba00b9f0b9e0b9e0b9d10a110a0109f109e109d109c109b109b,0x11a209b409b309b311a111a111a00ac70ac60ac6119f119e119e119d119d119c,0xf1d11a711a611a611a511a411a411a3085d085c085c085b085b085a085a085a,0x11b011b011af11ae11ae11ad11ad11ac11ab11aa11aa11aa11a911a911a80f1d,0x117e11bb11ba11b911b811b711b711b711b611b511b411b311b211b211b211b1,0x11c711c711c611c511c411c311c211c111c011bf11bf11be11bd11bd11bc11bc,0xf460f450f440f430f420f410f400f3f005800580057083900550f3b005411c8,0xf540f530f520f510f500f4f0f4e0f4e0f4d0f4c0f4b0f4a0f490f480f470f46,0xf610f610f600f5f0f5e0f5d0f5d0f5c0f5b0f5a0f590f580f570f560f550f55,0xf6e0f6c0f6c0f6c0f6b0f6b0f6a0f6a0f690f680f670f660f650f640f630f62,0x11cd0f760f760f760f750f7511cc11cc11cb11cb11ca11ca11ca11c911c911c9,0x11d811d711d611d511d411d311d311d211d111d011d011cf11ce11ce11cd11cd,0x11e411e311e211e111e111e011df11df11de11de11dd11dc11db11da11da11d9,0x11f111f011ef11ee11ed11ed11ec11eb11ea11e911e811e711e611e611e511e5,0xfa311fa11f911f811f711f711f60f9e11f511f511f40969096811f311f311f2,0x1203120212021201120011ff11fe0fa911fd11fc0fa50fa511fb0fa20fa30fa3,0x120f120e120d0ff3120c0ff5120b120a120a1209120812081207120612051204,0xfc9121b121a121a121912181217121612151215121412131213121212111210,0xfcf0fcf0fcf0e230e230e230e230e230e250e25121e121e0fcc121d121c121c,0xfd20fd20fd20fd10fd00fd00fd00fd00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf,0xe320e310e300e2f0e2e0e2d0e2c0e2c0e2b0e2b0e2a0e2a0fd50fd40fd40fd3,0x92c0fe20fe10fe00fdf0fde0fdd0fdc0fdb0fda0fda0fd90fd80fd70fd60e33,0x1d301d201d101d001cf01ce111b01cc01cb093101ca01c9092f092e0fe4092d,0xb430b420b420b410b400b3f0b3e0b3e05510b3d01d7111c01d601d501d401d3,0xa430a430a420a410a400a3f0a3f0a3e0a3e0a3d0a3c0a3c0a3b0a3a0a390a39,0x906090509050904090309020901090109000a490a480a470a470a460a450a44,0x90e090d090d090c090c090b090b01a9090a0909090909080908090709060906,0x122112211220121f121f1122112211211120111f111f111e111e111e111d090e,0x122a122912291228122812271227122712261225122412241223122312221221,0xffb1236123512341233123212311230122f122e122e122d122c112c122b122b,0x100910081007123c100510041003123b1001123a123908e408e3123812381237,0x10181017101710151014123e101210111010100f100e100d123d100b100a1009,0x123f1026102410241023102210211020101f101e101d101c101b101a10191019,0x124612451245124412431243102d1242102b102b102b12411241102912401028,0x124b124b124a124a124a124a1037124912481248124812481248124612461247,0x12541254125312521251125112501250124f124f124e124e124d124c124c124b,0x1260125f125f125e125e125d125d125c125b125a125912581257125712561255,0x1270126f126e126d126c126b126a126912681267126612651264126312621261,0xea80ea8106410631062106210611060105f105f127308b108b0127212721271]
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

def localPhase14 : Phase := ⟨0,64,648,24⟩
def refs14 : Array ℕ := #[0x127f127e127e127d127c127b127a127912781277127612761275127400600061,0x128e128d128c128b128a12891288128712871286128512841283128212811280,0x1298129712961296129512951294129312921292129112901290128f128f0d8e,0x12a112a112a112a012a012a012a0129f129e129d129d129d129c129b129a1299,0x12a612a512a512a412a412a412a412a412a312a212a212a212a212a212a212a1,0x12b212b112b012af12ae12ad12ad12ac12ab12aa12a912a912a812a812a812a7,0x88012bd12bc12bb12ba12ba12b912b812b812b712b712b612b512b412b312b3,0xf040f030f020f010f000f000efe12be00b800b700b600b5088300b308820881,0x12c512c412c412c312c212c112c012bf0d670d660d650d640d630d620d6100c0,0x476047612ce12ce12cd12cc04730472047212cb12ca12c912c812c712c605f8,0x12d512d412d312d312d212d100840084008312d012d002a802a802a702a712cf,0x12de12dd12dd12dc12dc12db12db12da12d912d812d812d712d712d612d612d6,0x12e612e612e612e512e512e412e412e312e212e112e112e012e012e012df12de,0x12f012ef12ef12ee12ee12ed12ed12ec12eb12eb12ea12ea12e912e812e812e7,0x12fa12f912f812f712f612f612f512f412f412f312f312f212f112f10d1f0d1f,0x1309130813071306130513041303130213011301130012ff12fe12fd12fc12fb,0x131713161315131413131312131113111310130f130e130d130c130b130a1309,0x1324132413231322132113201320131f131e131d131c131b131a131913181318,0x1330132f132f132e132d132d132c132c132b132b132a13291328132713261325,0x13351335133508e008e008e008e008e013341333133313331332133113311331,0x133c133b133b133a133913391338133813371337133613361336014c014c014c,0x13481347134613451345134413431343134213411340133f133e133e133d133c,0x1355135413531352135113511350134f134e134d134d134c134b134a13491349,0x17d017d135f135e135d0fa4135c135b0fa80fa8135a13591358135713571356,0x136a136913691368136713661365136413631362136113611360135f017d017d,0x122b122b13750e460e470e4813741373137213711370136f136e136d136c136b,0x1383138213811380137f137e137d137d137c137b137b137a1379137813771376,0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fd00fd00fd10fd113850fd313841384,0x13881388138813871386138613860fd00fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf,0x13941393139213911390138f138e138e138d138d138c138c138b138a138a1389,0xfe20fe20fe10fe00fdf0fde0fdd0fdc0fdb0fda0fda0fd90fd80fd70fd60fd6,0x1d301d201d1093301cf01ce01cd09320931093109300fe60fe5092e0fe40fe3,0xa370b4213960b410b400b3f0b3e0b3e05510b3d01d7111c01d6139501d401d3,0x8fa08fa08f908f9139d139c139c139b139b139a13991399139813970a380a38,0x906090509050904090309020901090109000900090008fe08fe08fd08fc08fb,0x13a513a413a413a313a313a213a213a113a0139f139f139e139e090709070906,0x13ae13ae13ad13ac13ac13ab13ab13aa13a913a913a813a713a713a613a613a6,0x110c110d110d0fbf0fbf13b313b313b313b213b213b113b013af13af13af13ae,0x13be13be13bd13bc13bb13bb13ba13b913b913b813b713b613b513b513b413b4,0x22f13cb13ca13c913c813c713c613c513c413c413c313c213c113c013c013bf,0x13d913d813d713d613d513d413d313d313d213d113d013cf13ce13cd13cc022f,0x13e713e713e613e613e513e413e313e213e113e013df13de13dd13dc13db13da,0x13f113f013f013f013ef13ee13ed13ed13ec13ec13eb13ea13ea13e913e913e8,0x13f513f413f413f413f413f313f313f3002d002d13f213f213f213f113f113f1,0x13fe13fd13fd13fc13fc13fb13fb13fa13f913f813f813f813f713f713f613f6,0x140914081408140714071406140614051404140314021401140013ff13ff13fe,0x1419141814171416141514141413141214111410140f140e140d140c140b140a,0x611425142414231422142214211420141f141f141e141d141c141b141b141a]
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

def localPhase15 : Phase := ⟨0,64,672,24⟩
def refs15 : Array ℕ := #[0x143114301430142f142e142d142c142b142a142914281428142714260459028a,0x1440143f143e143d143c143b143a143914391438143714361435143414331432,0x144a14491448144814471447144614451444144414431442144214411441061c,0x14521452145214511451145114511450144f144e144e144e144d144c144b144b,0x1457145614561455145514551455145514541454145414541454145414541453,0x12b212b112b012af12ae12ad12ad12ac145b145a145914591458145814581457,0x145f0ef9145e145d11981198145c119712b812b712b712b612b512b412b312b3,0x2de146a14691468146714671466146510940d591464146314621461146009d0,0x469147114711470146f146e146d146c05f005ef146b05ee05ed05ec05eb02de,0x7d007d1478147814771476007a00790079029e029d1475147414731472046a,0x14831482148114811480147f147e147e147d147c147c147b147b147a147a1479,0x148c148b148b148a148a14891489148814871486148614851485148414841484,0x149414941494149314931492149214911490148f148f148e148e148e148d148c,0x149e149d149d149c149c149b149a149a14991499149814981497149614961495,0x14a914a814a714a614a514a514a414a314a314a214a214a1075814a0149f149f,0x14b814b714b614b514b414b414b314b214b114b014af14ae14ad14ac14ab14aa,0x14c614c514c414c314c214c114c014c014bf14be14bd14bc14bb14ba14b9033d,0x14d414d314d214d114d014cf14cf14ce14cd14cc14cb14ca14c914c814c714c7,0x14e114e014e014df14de14dd14dc14dc14db14db14da14d914d814d714d614d5,0x14e514e514e514e414e414e414e4014f015001500150015014e314e214e214e2,0x6a906aa06aa14ea06ab06ab052f052f14e914e914e814e714e714e614e614e6,0x14f514f414f314f214f214f114f014f014ef14ee14ed14ec14eb14eb06a806a9,0x15021501150014ff14fe14fe14fd14fc14fb14fa14fa14f914f814f714f614f6,0x6f906f9150d150c150b150b150a150915081508150715061505150415041503,0x1518151715171516151515141513151215111510150f150f150e150d06f906f9,0xcde0cde0c1a07e70c1b07e906e506e61520151f151e151d151c151b151a1519,0x1383138213811380137f137e137d137d137c137b137b15251524152315221521,0x1528152815281528152815281528152813861386138713871527138915261384,0x1388138813881387138613861386138615281528152815281528152815281528,0x13941393139213911390138f138e138e138d138d138c138c138b138a138a1389,0xfe20fe20fe10fe00fdf0fde0fdd0fdc0fdb0fda0fda0fd90fd80fd70fd60fd6,0x39a039903981529039603950394054f054d093109300fe60fe5092e0fe40fe3,0xa370a36152b0a350a340a330a320a3203a00a31039e0a30039d152a039b039a,0x152d152d152c152c08f7139c139c139b139b139a13991399139813970a380a38,0x15381537153715361535153415331533153215321532153115311530152f152e,0x154115401540153f153f153e153e153d153c153b153b153a153a153915391538,0x154a154a15491548154815471547154615451545154415431543154215421542,0x155115501550154f154f06a206a206a2154e154e154d154c154b154b154b154a,0x155e155d155c155b155a155a1559155815581557155615551554155315521552,0x3fb156b156a156915681567156615651564156415631562156115601560155f,0x1579157815771576157515741573157215711570156f156e156d156c03fc03fb,0x1587158715861586158515841583158215811580157f157e157d157c157b157a,0x989158f158f158f158e158e158d158d158c158c158b158a158a158915891588,0x15941593159315931592159115911591159015901590159015900a9a0a9a0989,0x159e159d159c159b159b159a159a159915981597159715961595159515941594,0x15a915a815a815a715a715a615a615a515a415a315a215a115a0159f159f159e,0x15b815b715b615b515b415b315b215b115b015af15af15ae15ad15ac15ab15aa,0x28a028a15c315c215c115c115c015bf15be15be15bd15bc15bb15ba15ba15b9]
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

def localPhase16 : Phase := ⟨0,64,696,24⟩
def refs16 : Array ℕ := #[0x15cf15ce15ce15cd15cc15cb15ca15c915c815c715c615c615c515c405ea04b0,0x49715dd15dc15db15da15d915d815d715d715d615d515d415d315d215d115d0,0x15e615e515e415e415e315e315e215e215e115e115e00ad50ad515df15df15de,0x14531453145315ed15ed15ed15ed15ec15eb15ea15ea15ea15e915e815e715e7,0x1457145614561455145514551455145514541454145414541454145414541453,0x15f415f315f215f115f015ef15ef15ee12ab12aa12a912a912a812a812a812a7,0xae40d5515fd15fc1092109215fb1091109115fa15fa15f915f815f715f615f5,0x45b04af04ae04ad04ac04ac160316020c6a04a704a604a51601160015ff15fe,0x701605160516040295029402930292046204610460045f045e045d045c045b,0x1611161116101610160f160e160d160c160c160b160a16091608160716060071,0x161d161c161b161b161a16191618161716161615161516141614161316131612,0x16261625162516241624162316231622162116201620161f161f161e161e161e,0x162e162e162e162d162d162c162c162b162a1629162916281628162816271626,0x163716361636163516351634163416341633163316321632163116301630162f,0x1643164216411640163f163f163e163d163c163b163b163a1639163916381638,0x50707cb164f164e164d164d164c164b164a164a164916481647164616451644,0x165d165c165b165a165916581657165716561655165416531652165116500507,0x166a166a16691668166716661666166516641663166216611660165f165e165e,0x16741673167301560157015716721672167116711670166f166e166d166c166b,0x53305330533036d036c036c036c036c16761676167616760b3c167516751675,0x167a167916791678167706ac06ad06ad06ae06ae06af06af06af053205320532,0x1685168416831682168216811680168013b2167f167e167d167c167c167b167a,0x169216911690168f168e168e168d168c168b168a168a16891688168716861686,0x39a039a169d169c169b169b169a169916981698169716961695169416941693,0x15181517151716a616a516a416a316a216a116a0169f169f169e169d039a039a,0x921092116a801bc01bd01be16a706e61520151f151e151d151c151b151a1519,0x16b616b516b416b316b216b116b016b016af16ae16ae16ad16ac16ab16aa16a9,0x1528152815281528152815281528152813861386138713871527138915261526,0x1388138813881387138613861386138615281528152815281528152815281528,0xe321393139213911390138f138e138e138d138d138c138c138b138a138a1389,0x546054605450e3d0e3c0e3b0e3a0e390e380e370e370e360e350e340e330e33,0x39a039903981529039603950394054f054d054d054c054b054a054905480547,0x8ef08ee16b908ed08ec08eb08ea08ea018408e9018216b816b7152a039b039a,0x16bd16bd16bc16bc16bb08f608f608f508f508f408f308f308f216ba08f008f0,0x16c816c716c716c616c516c416c316c316c216c216c216c116c116c016bf16be,0x16d216d116d116d016cf16ce16ce16cd16cc16cb16cb16ca16ca16c916c916c8,0x16db16db16da16d916d916d816d816d716d616d616d516d416d416d316d316d3,0xa1b0a1c0a1c035c035c16e016e016e016df134216de16dd16dc16dc16dc16db,0x16eb16eb16ea16e916e816e816e716e616e616e516e416e316e216e216e116e1,0x33e16f616f516f416f31654165516f216f116f116f016ef16ee16ed16ed16ec,0x17021701170016ff16fe16fd16fc16fc16fb16fa16f9164d164e16f816f7033e,0x17101710170f170f170e170d170c170b170a1709170817071706170517041703,0x171a0c5f0c5f1719171817181717171717161716171517141713171217121711,0x171e171d171d171d171d171c171c171c05bb05bb171b171b171b171a171a171a,0x172617251725172417241723172317221721172017201720171f171f171e171e,0x1730172f172f172e172e172d172d172c12eb172b172a17291728172717271726,0x173f173e173d173c173b173a1739173817371736173617351734173317321731,0x4b004b0174a1749174817481747174617451745174417431742174117411740]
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

def localPhase17 : Phase := ⟨0,32,720,48⟩
def refs17 : Array ℕ := #[0x17561755175517541753175217511750174f174e174d174d174c174b0f030f04,0xa8176217611760175f175e175e175d175d175c175b175a1759175817571757,0x15e715e515e515e4176815e3176715e2176617651764087208710874176300a7,0x176a176a176a176a1452145214521451176915eb15eb15ea15ea15e815e815e8,0x176f176f176f176e176d176e176d176c176b176b176b176b176b176b176b176b,0xd4517721772177117711770177017700ee40ee40ee30ee30ee20ee20ee10ee0,0x76c05dd05dc0b93076b05da0b92076a05d817771776177517741773108f0d46,0x28a028902881783178217811780177f177e177e177d177c177b177a17791778,0x178a178917891788178717861785178400690068006700660065006400630062,0x1081797179617961795179417931792179217911790178f178e178d178c178b,0x17a217a117a017a0179f179e179d179d179c179b179b179a179a179917991798,0x17ab17aa17aa17a917a917a817a817a717a617a517a517a417a417a317a317a3,0x17b517b417b417b317b317b217b117b017af17af17ae17ae17ad17ac17ac17ab,0x24717bd17bd17bc17bc17bb17ba17ba125b125b17b917b817b717b717b617b5,0x17c517c517c417c317c217c117c017bf17bf17be17be097a097b097b02460246,0x3fb03fc156c156d156e156f1570157117cb157317ca17c917c817c717c717c6,0x17ce17cd156017cc156215631564156415651566156715681569156a156b03fb,0x17db17db17da17d917d817d717d717d617d517d417d317d217d117d017cf17cf,0x16741673167317dd0158015801590159015a015a015b015c015d015e015f17dc,0x5320532053205320533053305330533036f036f036f036e036f167516751675,0x167a167a167916781678167716770e1e17de06ae06ae06ae06af06af06af06af,0x17e317e217e11682168216811680168013b213b2167e167d17e0167c167b17df,0x169216911690168f168e168e168d168c168b168a168a1689168817e517e417e4,0x6f906f9150d150c150b150b150a150915081508150716961695169416941693,0x17ed17ec17eb17ea17e917e81512150817e717e6150f150b150c150d06f906f9,0xff217f717f617f617f517f417f417f317f317f217f117f117f017ef17ee17ee,0xfc70fc60fc60fc50fc40fc30fc20fc20fc10fc00fc0122817fa17f917f80ff1,0xe220e220e220e220fcd0fcd0fcd0fcd0fcc0fcc0fcb0fcb0fca0fc90fc80fc8,0x536053605360e250e240e240e240e240e230e230e230e230e230e230e230e23,0x37d037c037b037a037903780377037703760376037503750539053805380537,0x16d016d016c016b016a01690168016717fc17fb17fb03810380037f037e037e,0xfa3180017ff1006100510041003123b1001123a123917fe17fd0170016f016e,0x180a180918091808180718061805180518041803100d100d1802180111fa0fa3,0x1815181518141814181318121812181118111810180f180e180d180c180b180b,0x181f181e181e181d181c181c181b181a1819181918180cf90cf9181718171816,0x182818271827182618261825182518241823182218221821182118201820181f,0x183018301830182f182f182e182e182d182c182b182b182a182a182918291828,0x1839183818380671183718361836183618351835183418341833183218321831,0x1845184418431842184118411840183f183f183e183d183c183b183b183a183a,0x1853185218511850184f184e184d184c184b184b184a18491848184718471846,0x186218611860185f185e185d185c185b185a1859185818571856185518541853,0x18680aa618671866186502710272027302741864004c004d1863004f00500050,0x187318721872187118701870186f186e186d186d186c186b186b186a186a1869,0x18781877187718771876187618761876118e1875187518751875187418741874,0x187f187f1298187e187d187d187c187b187a187a187a187918790ed70ed70ed7,0x188a188918881887188718861886188510b51884188318831882188218811880,0x189618961895189418931892189118901890188f188e188d188c188c188b188b,0xf040f0418a318a218a118a118a0189f189e189d189c189b189a189918981897]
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

def localPhase18 : Phase := ⟨32,32,720,48⟩
def refs18 : Array ℕ := #[0x18aa18a918a918a818a718a61751175118a518a4174d174d174c174b0f030f04,0x876087618b300a900aa18b218b218b118b118b018af18af18ae18ad18ac18ab,0x18bc18bb18ba18ba18b918b918b818b818b718b618b618b518b518b408730875,0x18c118c118c118c018c018c0176a176a145518bf18bf18bf176918be18bd18bd,0x18c618c618c6176d176d176d18c518c418c318c318c318c318c318c218c218c2,0xd4517721772177117711770177018c70ee40ee40ee30ee30ee20ee10ee10ee0,0x76c076c0c690b9318c9076b0b9218c8076a17771777177517741774108f108f,0x28a028902881783178217821780177f18cb177e177d18ca177b177a177a1778,0x18cf18ce18ce18cd18cc178617841784083c0068006600660065083b00630062,0x18dc18dc18db18db18da18d918d818d718d718d618d518d418d318d218d118d0,0x18e618e518e418e418e318e318e218e118e018e018df18de18de18dd18dd089f,0x17af18ef18ee18ee18ed18ec18ec18eb18ea18e918e918e818e818e718e718e7,0x18f918f918f818f718f718f618f518f418f318f218f218f218f118f118f017af,0x97e18fd0a90024b024a18fc18fc18fc1044104418fb125818fa18fa18fa18f9,0x1907190719061905190419031902190119011900190018ff18fe18fe097d097d,0x3fb03fc156c156d156e156f1570157115721573157417c9157617c715771908,0x17ce17cd156017cc156215631564156415651566156715681569156a156b03fb,0x17db17db17da17d917d817d717d717d617d517d417d317d217d117d017cf17cf,0x167417dd17dd17dd0158015801590159015a015a015b015c015d015e015f17dc,0x17de06ae06ae06ae06af06af06af06af07dc07dc0bf70bf70bf7167416741674,0x191119111910190f190e190d190d190c190b190a190a190a1909190917de17de,0x191b191a19191918191819171916191619151915191413b013af191319131912,0x19291928192719261925192519241923192219211920191f191e191d191c191c,0x6f906fa193319321931193119301509192f192f192e192d192c192b192b192a,0x136a136913691516151515141513151215111510150f150f150e150d06f906f9,0x122b193613750e4619350e481374137213721371136f136f136e1934136c136b,0xfc9121b121a121a121912181217121612151215121413791379137712291376,0xe230e230e230e230e230e230e230e230e250e25121e121e0fcc121d121c121c,0x536053605360e250e240e240e240e240e230e230e230e230e230e230e230e23,0x37d037c037b037a037903780377037703760376037503750539053805380537,0x8e1016d016c016b016a01690168016717fc17fb17fb03810380037f037e037e,0xfa3180017ff100610051004193910021001123a1000193819370170016f08e2,0x194119401940193f193e193d193c193c1804193b100d193a1802180111fa0fa3,0x194b194b194a0579194919481948194719471946194519451944194319421942,0x19571956195619551954195319521952195119511950194f194f194e194d194c,0x195e195d195d182a182a18291829195c195b195a195a19591959195819571957,0x19671967196619651965196419641963196219611961196019601960195f195e,0x197119701970196f196e196d196d196d196c196b196a196a1969196919681967,0x1844197e197d197c197b197a1979197819771976197519741973197319721972,0x1853185218511985184f184e184d1984184b198319821849198119801980197f,0x186218611861185f185e1987185c185b185a1859185818571986185518541853,0x43d0aa618661866186502710272027302741864004c004d1863004f00500050,0x198d198c198c198c198b198b186e198a186c186c186c19891989186a19881869,0x199219921991199119911991187818780ed61990199019901990198f198f198e,0x199b199b199a199919981998199719961995199519941994199319931993187a,0x19a519a419a419a319a319a219a219a10d8819a0199f10b3199e199e199d199c,0x19b519b419b319b219b119b019af19ae19ad19ac19ab19aa19a919a819a719a6,0xf040f0418a318a218a118a118a0189f189e189e19ba19b919b819b719b719b6]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  by_cases hcut0 : γ ≤ ((600:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((32:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((564:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((564:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((552:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((564:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((564:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((576:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((564:ℝ)*(Real.pi/768)) ((576:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((16:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((16:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut4⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
              182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hL1.2⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
              182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((564:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((564:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((552:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((564:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((564:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((576:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((564:ℝ)*(Real.pi/768)) ((576:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((48:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
              182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR1.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
              182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((648:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((624:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((624:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
            182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
            182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((696:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((696:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((672:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
            182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((696:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
            182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((696:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((720:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((696:ℝ)*(Real.pi/768)) ((720:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase16,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
            182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((720:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : φ ≤ ((32:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
              182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase18 localHeights18
              182741 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
