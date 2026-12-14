import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
  | 0 => #[0x3f1000,0x401000,0xa000a401001,0x120012411002,0x120011410f02,0x190018410f03,0x20001e420f04,0x260024430f05,0x2c0029440f06,0x32002e440f07,0x370033450f08,0x3d0037460f09,0x42003b470f0a,0x41003a470e0a,0x47003e480e0b,0x4c0042490e0c,0x5100454a0e0d,0x5600494b0e0e,0x5b004c4c0e0f,0x60004f4c0e10,0x60004f4d0e10,0x5f004c4d0d10,0x64004f4e0d11,0x6900514f0d12,0x690051500d12,0x6e0053500d13,0x6e0053510d13,0x720055510d14,0x720055520d14,0x750053520c15,0x750053530c15,0x7a0055540c16,0x7a0055550c16,0x7e0056550c17,0x7c0051550b17,0x79004c550a17,0x79004c540a17,0x74004b540a16,0x74004b530a16,0x70004a530a15,0x6d0045520915,0x6d0045510915,0x690045510914,0x690045500914,0x640044500913,0x6400444f0913,0x6000424f0912,0x5d003e4e0812,0x59003d4d0811,0x55003b4c0810,0x55003b4b0810,0x51003a4b080f,0x51003a4a080f,0x4c00384a080e,0x4a003449070e,0x46003349070d,0x41003148070c,0x3d002f47070b,0x38002d46070a,0x34002a450709,0x2f0027440708,0x2e0025440608,0x290022440607,0x24001f430606]
  | 1 => #[0x1f001b420605,0x1a0017420604,0x1a0017410604,0x150013410603,0xf000e410602,0x80008400501,0x400500,0x3f0500,0x3f0501,0x3e0501,0x3e0502,0x3e0403,0x3e0404,0x3d0404,0x3d0405,0xa00063d0406,0x14000d3d0407,0x1b00123d0408,0x17000e3d0308,0x1d00113d0309,0x2300143d030a,0x2700163d030b,0x2c00173d030c,0x2f00193e030c,0x3300193e030d,0x37001a3e030e,0x3100123e020e,0x3400123e020f,0x3700123f020f,0x3900133f0210,0x3e0013400211,0x410013400212,0x340009410112,0x350009410113,0x350009420113,0x370009420114,0x370009430114,0x380009440115,0x450015,0x450016,0x460016,0x470016,0x470017,0x480017,0x490017,0x4a0017,0x4b0017,0x4c0017,0x4d0017,0x4e0016,0x3900094e0116,0x3800094e0115,0x3800094f0115,0x3700094f0114,0x3700094e0114,0x4500134e0214,0x4300134e0213,0x4100134e0212,0x3e00134e0211,0x3e00134d0211,0x43001b4d0310,0x40001b4d030f,0x40001b4c030f,0x3c001b4c030e]
  | 2 => #[0x39001b4b030d,0x36001b4b030c,0x36001b4a030c,0x32001b4a030b,0x3600224a040b,0x32002149040a,0x2e0020480409,0x2a001e470408,0x26001c460407,0x21001a460406,0x23001d450506,0x1e001a450505,0x1e001a440505,0x190016440504,0x190016430504,0x140012430503,0xe000d420502,0x80008410501,0x400600,0x3f0600,0x3e0600,0x3e0601,0x3d0601,0x3d0602,0x3c0602,0x3b0603,0x3b0604,0x3a0604,0x3a0705,0x390705,0x390706,0x380706,0x370707,0x370708,0x360708,0x360709,0x350709,0x35070a,0x34070a,0x34070b,0x33080b,0x9000333080c,0x32080c,0x13000a32080d,0x1a000e31080e,0x25001731080f,0x20001230080f,0x290019300810,0x2e001e300910,0x350023300911,0x3200212f0911,0x3a00262f0912,0x41002a2f0913,0x47002e2f0914,0x4b00322f0a14,0x5100362f0a15,0x5700392f0a16,0x59003a300a16,0x620041300b17,0x640043310b17,0x660044320b17,0x670045330b17,0x690046340b17,0x6c004a340c17]
  | 3 => #[0x6e004b350c17,0x6f004d360c17,0x71004e370c17,0x6c004c370c16,0x6d004d380c16,0x720052390d16,0x6c004f390d15,0x6e00513a0d15,0x6f00523b0d15,0x6a004f3b0d14,0x6c00513c0d14,0x67004e3c0d13,0x6900503d0d13,0x6700513e0e12,0x6400503f0e11,0x5f004d3f0e10,0x60004f400e10,0x5b004c400e0f,0x560049400e0e,0x560049410e0e,0x510045410e0d,0x520047410f0d,0x4d0043410f0c,0x480040410f0b,0x42003b420f0a,0x3d0037420f09,0x370033420f08,0x32002e420f07,0x2c0029420f06,0x2c0029410f06,0x260024411005,0x20001f411004,0x190018411003,0x120012401002,0x3e1001,0x3d1102,0x3d1103,0x3c1104,0x3b1105,0x3a1106,0xe000b391107,0x150012381108,0x1c0018371109,0x22001d36110a,0x24001e36120a,0x29002335120b,0x2f002834120c,0x2b002433120c,0x34002c33120d,0x31002932120d,0x3a003032120e,0x37002d31120e,0x3f003431120f,0x3c003130120f,0x440038301210,0x4200352f1210,0x3f00332e1210,0x4700392e1211,0x4600392d1311,0x4e003f2d1312,0x4c003d2c1312,0x5300432c1313,0x5100412b1313,0x5900472b1314]
  | 4 => #[0x5700452a1314,0x5e004a2a1315,0x5c0048291315,0x63004d291316,0x62004c281316,0x64004e281416,0x6b0053281417,0x6d0056281517,0x660051281516,0x680052291516,0x60004d291515,0x62004f2a1515,0x5b00492a1514,0x5d004b2b1514,0x5700472c1513,0x5900492d1513,0x5200432d1512,0x5400462e1512,0x4c003f2e1511,0x4e00422f1511,0x49003e301510,0x4c0040311510,0x44003a31150f,0x46003c32150f,0x40003732160e,0x42003a33160e,0x3a003233160d,0x3d003534160d,0x38003135160c,0x32002d36160b,0x2d002837160a,0x280023381609,0x22001f391608,0x1c001a3a1607,0xd000c3a1606,0x1700153b1606,0x3b1605,0x1100103c1605,0x3c1604,0xc000b3d1604,0x3d1603,0x3d1602,0x3e1602,0x3e1601,0x3f1601,0x3f1600,0x401600,0xb000b401601,0x130013401602,0x140013401702,0x1b001b401703,0x220021411704,0x290028411705,0x30002e411706,0x360033411707,0x3c0039411708,0x43003e411709,0x43003e401709,0x49004340170a,0x4f004840170b,0x54004d40170c,0x52004b3f170c,0x5800503f170d,0x5e00543f170e]
  | 5 => #[0x5c00533e170e,0x6200573e170f,0x68005c3e1710,0x66005a3d1710,0x6c005e3d1711,0x6b005d3c1711,0x7100613c1712,0x6f005f3b1712,0x7500643b1713,0x7400623a1713,0x780065391714,0x7d0068381715,0x7b0066371715,0x7a0065361715,0x800069361716,0x7f0068351716,0x7d0067341716,0x84006b341717,0x820069331717,0x810068321717,0x7f0067311717,0x7e0066301717,0x7c00642f1717,0x7b00632e1717,0x74005e2e1716,0x72005d2d1716,0x6b00582d1715,0x6400532d1714,0x5c004d2d1713,0x5500472d1712,0x5700492e1712,0x4f00432e1711,0x4a003f2f1710,0x44003a30170f,0x3b003330170e,0x3e003631170e,0x35002e31170d,0x38003132170d,0x2f002832170c,0x32002c33170c,0x28002333170b,0x2c002734170b,0x21001c34170a,0x26002135170a,0x190015351709,0x1f001b361709,0xe000b361708,0x170014371708,0x371707,0x381706,0x391706,0x391605,0x3a1605,0x3a1604,0x3b1604,0x3b1603,0x3c1602,0x3d1601,0x3e1600,0xb000b411601,0x130013421602,0x1b001a431603,0x220021431604,0x220021441604]
  | 6 => #[0x290027441605,0x290027451605,0x2f002d451606,0x2f002d461606,0x360033461607,0x3c0038471608,0x42003e471609,0x42003e481609,0x48004348160a,0x48004349160a,0x4e004749160b,0x53004b4a150c,0x59004f4a150d,0x59004f4b150d,0x5e00544b150e,0x6400584b150f,0x6400584c150f,0x69005c4c1510,0x6f00604c1511,0x7500634d1512,0x7a00674d1513,0x80006a4d1514,0x85006d4d1515,0x85006d4c1515,0x8a006e4c1416,0x8a006e4b1416,0x8f00714b1417,0x8f00714a1417,0x8f0071491417,0x8f0071481417,0x8f0071471417,0x8f0071461417,0x8d006e461317,0x8d006e451317,0x88006c441316,0x88006c431316,0x820069421315,0x820069411315,0x7d0066411314,0x7d0066401314,0x7600623f1313,0x74005f3f1213,0x6f005c3f1212,0x6d005b3e1212,0x6800573e1211,0x6600563d1211,0x6000523d1210,0x5b004e3d120f,0x59004c3c120f,0x5300483c120e,0x4d00433c120d,0x4c00423c110d,0x46003d3c110c,0x4000383c110b,0x3900333c110a,0x32002d3c1109,0x2b00273c1108,0x2300203c1107,0x1900173c1106,0xc000a3c1105,0x1500133d1005,0x200013d1004,0x3d1003,0x3e1002]
  | 7 => #[0x3f0f00,0x400f00,0xa000a400f01,0x31002d440e07,0x370032450e08,0x3c0036460e09,0x5500474b0d0e,0x5a00494c0d0f,0x5f004c4c0d10,0x6b0050500c13,0x6b0050510c13,0x700052510c14,0x700052520c14,0x770050540b16,0x770050550b16,0x710046540916,0x710046530916,0x6d0045530915,0x66003f510814,0x66003f500814,0x62003e500813,0x62003e4f0813,0x5d003e4f0812,0x5200374c0710,0x5200374b0710,0x4e00354b070f,0x4e00354a070f,0x4a00344a070e,0x3b002b47060b,0x37002946060a,0x320027450609,0x1e001a420505,0x190016420504,0x190016410504,0x140012410503,0xe000d410502,0x3f0400,0x3f0401,0x3e0401,0x3e0402,0x3d0305,0x3d0306,0x1000093d0307,0x22000f3d020b,0x2600103d020c,0x2a00113e020c,0x2d00123e020d,0x2e00093f0110,0x330009400111,0x340009400112,0x420014,0x430014,0x440015,0x3a00094d0117,0x4700134e0215,0x4700134f0215,0x4500134f0214,0x4c001c4e0313,0x49001c4e0312,0x46001b4e0311,0x46001b4d0311,0x4100234c040e,0x3d00234b040d,0x3a00224b040c]
  | 8 => #[0x3a00224a040c,0x300024480509,0x2c0022470508,0x270020460507,0x23001d460506,0x1a0017430604,0x150013430603,0xf000e420602,0x80008410601,0x3d0701,0x3d0702,0x3c0702,0x3b0703,0x3b0704,0x3a0704,0x360808,0x360809,0x350809,0x35080a,0x34080a,0x34080b,0x19000f32090d,0x1f001331090e,0x29001b31090f,0x24001730090f,0x3d002a2f0a12,0x44002e2f0a13,0x54003a2f0b15,0x5a003d2f0b16,0x5c003e300b16,0x690048320c17,0x6a0049330c17,0x720051360d17,0x740052370d17,0x6e004f370d16,0x700050380d16,0x6c00533b0e14,0x6e00543c0e14,0x6900513c0e13,0x6a00533d0e13,0x620051400f10,0x5d004e400f0f,0x58004b400f0e,0x58004b410f0e,0x3e0038421009,0x380034421008,0x32002f421007,0x2c002a421006,0x2c002a411006,0x401100,0x3f1100,0x3e1101,0x10000d391207,0x170014381208,0x1e0019371209,0x41003631130f,0x3e003330130f,0x46003a301310,0x4300382f1310,0x4100352e1310,0x49003b2e1311,0x5e004b291415,0x660050291416,0x5000432f1611]
  | 9 => #[0x4b003f301610,0x4d0042311610,0x45003b31160f,0x48003e32160f,0x3f1700,0x401700,0xb000b401701,0x1d001a361609,0xb0008361608,0x160012371608,0x371607,0x381606,0x391606,0x41003d471509,0x41003d481509,0x47004248150a,0x47004249150a,0x4d004649150b,0x7e00684d1414,0x84006b4d1415,0x84006b4c1415,0x8d006e481317,0x8d006e471317,0x810066411215,0x7b0064411214,0x7b0064401214,0x5f00503d1110,0x5a004c3d110f,0x58004b3c110f,0x5200463c110e,0x2a00263c1008,0x22001f3c1007,0x1800163c1006,0xa00083c1005,0x1f001e420e04,0x250023430e05,0x2b0028440e06,0x46003d480d0b,0x4b0040490d0c,0x5000434a0d0d,0x5d00494d0c10,0x62004c4e0c11,0x67004e4f0c12,0x67004e500c12,0x73004f520b15,0x73004f530b15,0x750047550917,0x750047540917,0x6a0040530815,0x6a0040520815,0x6a0040510815,0x5e00394f0713,0x5a00384f0712,0x5a00384e0712,0x5600374d0711,0x47002f49060e,0x43002e49060d,0x3f002d48060c,0x2c0022440508,0x270020440507,0x23001d430506,0xe000d410402,0x80007400401,0x400400]
  | 10 => #[0x3e0301,0x3e0302,0x3e0303,0x3e0304,0x3d0304,0x1200083d0208,0x18000b3d0209,0x1d000d3d020a,0x2400093e010d,0x2700093e010e,0x2900093e010f,0x2c00093f010f,0x400012,0x410012,0x410013,0x420013,0x3a00094b0117,0x3a00094c0117,0x4900134e0216,0x51001c4f0315,0x4e001c4f0314,0x4e001c4e0314,0x4800234d0410,0x4400234d040f,0x4400234c040f,0x3d00284b050c,0x3d00284a050c,0x3900274a050b,0x34002649050a,0x290022460607,0x24001f460606,0x24001f450606,0x1f001b450605,0x1f001b440605,0x1a0017440604,0x90008410701,0x400700,0x3f0700,0x3e0700,0x3e0701,0x3a0805,0x390805,0x390806,0x380806,0x370807,0x370808,0x34090a,0x5000134090b,0x33090b,0x11000933090c,0x32090c,0x310022300a10,0x390027300a11,0x3600252f0a11,0x4e00362f0b14,0x650045300c17,0x670047310c17,0x6f004e340d17,0x71004f350d17,0x740055390e16,0x6e0053390e15,0x7000543a0e15,0x7200553b0e15,0x6900543e0f12]
  | 11 => #[0x6500523f0f11,0x60004f3f0f10,0x4e004541100c,0x49004141100b,0x43003d42100a,0x20001f411104,0x1a0019411103,0x120012411102,0x120012401102,0xa000a401101,0x3c1204,0x3b1205,0x400023a1206,0x30002934130c,0x2d002633130c,0x36002e33130d,0x33002b32130d,0x3b003232130e,0x38002f31130e,0x5300432b1413,0x5b00492b1414,0x5900472a1414,0x60004c2a1415,0x5900492c1613,0x5b004b2d1613,0x5300452d1612,0x5500472e1612,0x4e00412e1611,0x3d1703,0x3d1702,0x3e1702,0x3e1701,0x3f1701,0x31002b33160c,0x27002133160b,0x2b002534160b,0x1f001b34160a,0x24002035160a,0x170013351609,0x290027451505,0x2f002d451506,0x2f002d461506,0x350032461507,0x3b0038471508,0x7300624d1412,0x7900654d1413,0x8d006e4a1317,0x8d006e491317,0x860069431216,0x810066421215,0x6c00593e1112,0x6600553e1111,0x6500543d1111,0x3e00373c100b,0x3800323c100a,0x31002c3c1009,0x3d0f03,0x3e0f02,0x3e0f01,0x400e00,0xa000a400e01,0x120011410e02,0x190018410e03,0x360031450d08]
  | 12 => #[0x3b0035460d09,0x400039470d0a,0x5300444b0c0e,0x5800474c0c0f,0x5d00494c0c10,0x69004c500b13,0x69004c510b13,0x6e004e510b14,0x6e004e520b14,0x74004b550a16,0x720041540817,0x6e0040540816,0x6e0040530816,0x66003a510715,0x620039510714,0x620039500714,0x5e0039500713,0x4f00314c0610,0x4f00314b0610,0x4b00304b060f,0x4b00304a060f,0x47002f4a060e,0x39002747050b,0x34002646050a,0x300024450509,0x21001a430406,0x1d0018420405,0x180015420404,0x180015410404,0x130011410403,0x70007400301,0x400300,0x3f0300,0x3f0301,0x3d0205,0x3d0206,0x800023d0207,0x1400053d010a,0x1800063d010b,0x1c00073d010c,0x2100083e010c,0x3f000f,0x3f0010,0x400011,0x3a0009490117,0x3a00094a0117,0x4b00134c0217,0x4b00134d0217,0x53001c4e0316,0x51001c4e0315,0x5200244e0413,0x4f00244e0412,0x4b00244e0411,0x4b00244d0411,0x48002a4d050f,0x48002a4c050f,0x44002a4c050e,0x4100294b050d,0x37002949060a,0x320027480609,0x2e0025470608,0x1b0019440704,0x1b0019430704,0x150014430703]
  | 13 => #[0xf000f420702,0x3d0801,0x3d0802,0x3c0802,0x3b0803,0x3b0804,0x3a0804,0x370907,0x370908,0x360908,0x360909,0x350909,0x35090a,0x1d0013320a0d,0x230017310a0e,0x2c001f310a0f,0x28001b300a0f,0x40002e2f0b12,0x4700322f0b13,0x57003e2f0c15,0x5d00412f0c16,0x5f0042300c16,0x6c004c320d17,0x6d004d330d17,0x750054360e17,0x760055370e17,0x710053370e16,0x720054380e16,0x7000573c0f14,0x6b00543c0f13,0x6c00553d0f13,0x5e005040100f,0x59004c40100e,0x59004c41100e,0x54004941100d,0x330030421107,0x2d002a421106,0x2d002a411106,0x270025411105,0x3f1200,0x3e1201,0x3d1202,0x3d1203,0x1f001b371309,0x25002036130a,0x2b002535130b,0x48003b2d1411,0x5000412d1412,0x4e003f2c1412,0x5500452c1413,0x6400512a1615,0x5c004b2a1614,0x5e004d2b1614,0xf000d3a1706,0x1800163b1706,0x3b1705,0x1200113c1705,0x3c1704,0xd000c3d1704,0x42003930160f,0x3a003130160e,0x3d003431160e,0x34002c31160d,0x37002f32160d]
  | 14 => #[0x2d002732160c,0x130013421502,0x1b001a431503,0x220021431504,0x220021441504,0x290027441505,0x68005a4c1410,0x6e005e4c1411,0x88006c4b1316,0x8d006e4b1317,0x8c006b461217,0x8c006b451217,0x860069441216,0x7a0061401114,0x73005d3f1113,0x6e005a3f1112,0x5000453c100e,0x4b00403c100d,0x45003c3c100c,0x1700153c0f06,0x800063c0f05,0x1400123d0f05,0x3d0f04,0x3f0e00,0xa000a400d01,0x110011410d02,0x180017410d03,0x1f001d420d04,0x250022430d05,0x2b0027440d06,0x30002c440d07,0x35002f450c08,0x3a0033460c09,0x3f0037470c0a,0x44003b480c0b,0x49003e490c0c,0x4e00414a0c0d,0x5200424b0b0e,0x5700444c0b0f,0x5b00474c0b10,0x5b00474d0b10,0x6000494e0b11,0x65004a4f0b12,0x65004a500b12,0x670048500a13,0x670048510a13,0x6b0049510a14,0x6b0049520a14,0x70004a520a15,0x710046550916,0x720041550817,0x6e003a550717,0x6e003a540717,0x6a003a540716,0x6a003a530716,0x66003a530715,0x66003a520715,0x620033510615,0x5f0033510614,0x5f0033500614,0x5b0032500613,0x5b00324f0613,0x5700324f0612,0x5700324e0612]
  | 15 => #[0x53002b4e0512,0x50002b4d0511,0x4c002b4c0510,0x4c002b4b0510,0x48002a4b050f,0x48002a4a050f,0x44002a4a050e,0x44002a49050e,0x41002949050d,0x3a002248040c,0x36002247040b,0x32002146040a,0x2e0020450409,0x2a001e440408,0x270019440308,0x230018440307,0x1f0017430306,0x1b0015420305,0x170012420304,0x170012410304,0x12000f410303,0xd000c410302,0x70006400201,0x400200,0x3f0200,0x3f0201,0x3e0201,0x3e0202,0x3e0103,0x3e0104,0x3d0104,0x3d0105,0x3d0106,0x3d0107,0x200003d0108,0xe00033d0109,0x3d0009,0x3d000a,0x3d000b,0x3d000c,0x3e000c,0x3e000d,0x3e000e,0x3e000f,0x390009460116,0x390009470116,0x3a0009470117,0x3a0009480117,0x4b00134a0217,0x4b00134b0217,0x56001c4d0317,0x5800244f0415,0x5500244f0414,0x5500244e0414,0x50002b4e0511,0x4c002b4d0510,0x3f002d4b060c,0x3f002d4a060c,0x3b002b4a060b,0x2f0027470708,0x2a0024460707,0x250021460706,0x250021450706,0x20001d450705]
  | 16 => #[0x20001d440705,0x90009410801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3b0904,0x3a0904,0x3a0905,0x390905,0x390906,0x380906,0x350a0a,0x340a0a,0xe0008340a0b,0x330a0b,0x16000e330a0c,0xd0006320a0c,0x340025300b10,0x3c002b300b11,0x3900282f0b11,0x51003a2f0c14,0x680049300d17,0x6a004b310d17,0x720052340e17,0x730053350e17,0x7200573a0f15,0x7400583b0f15,0x6e00563b0f14,0x6700553f1011,0x6100523f1010,0x630053401010,0x44003e42110a,0x3f0039421109,0x390035421108,0x130012401202,0xa000a401201,0x401200,0x11000f391307,0x190015381308,0x4500392f1410,0x4200372e1410,0x4a003e2e1411,0x62004f291615,0x70005b2d1616,0x6900562d1615,0x6200512d1614,0x48003d2f1610,0x391505,0x3a1505,0x3a1504,0x3b1504,0x3b1503,0x3c1502,0x3d1502,0x3d1501,0x3e1501,0x3e1500,0x3f1500,0x401500,0xb000b411501,0x3b0037471408,0x41003c471409,0x41003c481409]
  | 17 => #[0x47004148140a,0x47004149140a,0x4c004549140b,0x52004a4a140c,0x58004e4a140d,0x58004e4b140d,0x5d00524b140e,0x6300564b140f,0x6300564c140f,0x7200604d1312,0x7700634d1313,0x7d00664d1314,0x8200694d1315,0x8200694c1315,0x88006c4c1316,0x8c006b4b1217,0x8c006b4a1217,0x8c006b491217,0x8c006b481217,0x8c006b471217,0x8a0068451117,0x840066441116,0x840066431116,0x7f0064421115,0x7f0064411115,0x7a0061411114,0x71005b3f1013,0x6c00583f1012,0x6a00563e1012,0x6500533e1011,0x6300523d1011,0x5e004e3d1010,0x58004b3d100f,0x5600493c100f,0x49003f3c0f0d,0x43003a3c0f0c,0x3d00363c0f0b,0x3700303c0f0a,0x30002b3c0f09,0x2900253c0f08,0x21001e3c0f07,0x1600143c0e06,0x500033c0e05,0x1300113d0e05,0x3d0e04,0x3d0e03,0x3e0e02,0x3e0e01,0xa000a411001,0x190018420f03,0x20001e430f04,0x260024440f05,0x2c0029450f06,0x32002e450f07,0x370033460f08,0x3d0037470f09,0x41003a480e0a,0x47003e490e0b,0x4c00424a0e0c,0x5100454b0e0d,0x5600494c0e0e,0x5b004c4d0e0f,0x60004f4e0e10,0x5f004c4e0d10]
  | 18 => #[0x64004f4f0d11,0x750053540c15,0x79004c530a17,0x74004b520a16,0x6d0045500915,0x6900454f0914,0x6400444e0913,0x6000424d0912,0x5d003e4d0812,0x5d003e4c0812,0x59003d4c0811,0x59003d4b0811,0x55003b4a0810,0x51003a49080f,0x4c003849080e,0x4a003448070e,0x46003348070d,0x46003347070d,0x41003147070c,0x41003146070c,0x3d002f46070b,0x38002d45070a,0x34002a440709,0x2e0025430608,0x290022430607,0x24001f420606,0xf000e400602,0x3f0502,0xc00093e0405,0x15000f3e0406,0x1b00143e0407,0x2100173e0408,0x1e00133e0308,0x2300153e0309,0x2700173e030a,0x2b00193f030a,0x2f001a3f030b,0x33001a3f030c,0x36001a3f030d,0x39001b40030d,0x3c001b40030e,0x37001340020e,0x39001340020f,0x39001341020f,0x3c0013410210,0x3c0013420210,0x3e0013420211,0x410013430212,0x340009430112,0x350009440113,0x350009450113,0x370009450114,0x370009460114,0x380009460115,0x380009470115,0x470015,0x480015,0x480016,0x490016,0x4a0016,0x4e0017,0x4f0017,0x500016,0x390009500116]
  | 19 => #[0x380009500115,0x370009500114,0x450013500214,0x430013500213,0x4300134f0213,0x4100134f0212,0x3e00134f0211,0x43001b4e0310,0x3c001b4d030e,0x39001b4c030d,0x14000c34080c,0x1a001033080d,0x20001332080e,0x29001a32080f,0x2d001d310810,0x310021310910,0x390026310911,0x3f002a310912,0x46002e310913,0x4c0032310914,0x4f0036310a14,0x550039310a15,0x5d003d320a16,0x5f003e330a16,0x6b0047350b17,0x6c0048360b17,0x6e0049370b17,0x73004f380c17,0x740050390c17,0x7600513a0c17,0x71004f3a0c16,0x7200503b0c16,0x7600553c0d16,0x7100533c0d15,0x7300543d0d15,0x7400553e0d15,0x6f00533e0d14,0x7100543f0d14,0x6c00523f0d13,0x6e0053400d13,0x6a0054400e12,0x6a0054410e12,0x650051410e11,0x60004f410e10,0x60004f420e10,0x5b004c420e0f,0x560049420e0e,0x510045430e0d,0x520047430f0d,0x4d0043430f0c,0x480040430f0b,0x42003b430f0a,0x3d0037430f09,0x370033430f08,0x32002e430f07,0x260024421005,0x20001f421004,0x3c1103,0x3b1104,0x3a1105,0x391106,0x381107,0xb0008371108,0x150011361109]
  | 20 => #[0x1d001735110a,0x1e001935120a,0x25001f34120b,0x2d002531120d,0x33002a30120e,0x39002f2f120f,0x6400502b1515,0x5f004d2c1514,0x5b004b2e1513,0x5600482f1512,0x510044301511,0x4e0042321510,0x49003e33150f,0x45003c34160e,0x40003835160d,0x3b003436160c,0x36003037160b,0x31002c38160a,0x2c0028391609,0x2700233a1608,0x22001f3b1607,0x1d001b3c1606,0x220021401704,0x290028401705,0x30002e401706,0x360033401707,0x3c0039401708,0x3a00363f1708,0x40003c3f1709,0x4600413f170a,0x4c00463f170b,0x4a00443e170b,0x5000493e170c,0x54004c3d170d,0x5a00513d170e,0x5e00543c170f,0x6300573b1710,0x67005a3a1711,0x6c005c391712,0x70005f381713,0x6f005e371713,0x750062371714,0x730061361714,0x780064351715,0x770062341715,0x7c0065331716,0x7a0064321716,0x7900622d1717,0x7700602c1717,0x6f005a2b1716,0x6700552b1715,0x60004f2b1714,0x6200512c1714,0x5a004b2c1713,0x5300452c1712,0x4d00412d1711,0x47003c2e1710,0x4100382f170f,0x3c0038461608,0x4e004748160b,0x53004b49150c,0x59004f49150d,0x5e00544a150e,0x6400584a150f]
  | 21 => #[0x69005c4b1510,0x6f00604b1511,0x7500634b1512,0x7a00674b1513,0x80006a4b1514,0x85006d4b1515,0x85006d4a1515,0x8a006e4a1416,0x8a006e491416,0x8f0071451417,0x8f0071441417,0x8f0071431417,0x8d006e431317,0x8d006e421317,0x88006c411316,0x88006c401316,0x8100683f1315,0x8000673e1315,0x7a00633e1314,0x7800623d1314,0x73005f3d1313,0x71005d3d1213,0x70005b3c1213,0x6a00583c1212,0x6800563b1212,0x6300533b1211,0x5d004f3b1210,0x5500483a120f,0x4f00443a120e,0x48003f3a120d,0x47003d3a110d,0x4100383a110c,0x3a00333a110b,0x33002d3a110a,0x2b00263a1109,0x2f002a3b1109,0x2700233b1108,0x1e001a3b1107,0x11000f3b1106,0x3c1004,0x3d1002,0xa000a410f01,0x31002d450e07,0x370032460e08,0x3c0036470e09,0x5500474c0d0e,0x5a00494d0d0f,0x710046520916,0x66003f4f0814,0x62003e4e0813,0x5200374a0710,0x4e003549070f,0x3b002b46060b,0x37002945060a,0x320027440609,0xe000d400502,0x3f0402,0x800043e0305,0x12000b3e0306,0x1800103e0307,0x2a00123f020b,0x2e00123f020c,0x3100123f020d,0x34001340020d]
  | 22 => #[0x310009410110,0x310009420110,0x330009420111,0x450014,0x460014,0x460015,0x3a00094f0117,0x470013500215,0x4c001c4f0313,0x49001c4f0312,0x46001b4f0311,0x3d00234c040d,0x1f001433090d,0x24001832090e,0x2d001e32090f,0x43002e310a12,0x490032310a13,0x58003d310b15,0x600041320b16,0x620043330b16,0x770054390d17,0x7800553a0d17,0x7300533a0d16,0x7500543b0d16,0x7100563e0e14,0x7300573f0e14,0x6e00553f0e13,0x6f0056400e13,0x620051420f10,0x5d004e420f0f,0x58004b420f0e,0x3e0038431009,0x380034431008,0x32002f431007,0x381207,0xe000b371208,0x170013361209,0x3b00312f130f,0x520046301611,0x4f0044321610,0x4a004033160f,0x4d004648150b,0x7e00684b1414,0x84006b4b1415,0x84006b4a1415,0x8d006e441317,0x7e00643e1215,0x7800613e1214,0x7700603d1214,0x5b004d3b1110,0x5300473a110f,0x4d00423a110e,0x2600223b1008,0x1c00193b1007,0x10000e3b1006,0x1f001e430e04,0x250023440e05,0x2b0028450e06,0x46003d490d0b,0x4b00404a0d0c,0x5000434b0d0d,0x5d00494e0c10,0x62004c4f0c11,0x73004f540b15]
  | 23 => #[0x750047530917,0x6a0040500815,0x5e00394e0713,0x5a00384d0712,0x5a00384c0712,0x5600374c0711,0x5600374b0711,0x47002f48060e,0x43002e48060d,0x43002e47060d,0x3f002d47060c,0x3f002d46060c,0x2c0022430508,0x270020430507,0x23001d420506,0xe000d400402,0x3f0302,0x19000d3e0208,0x1e000f3e0209,0x2200103e020a,0x2700123f020a,0x2800093f010d,0x2b000940010d,0x2d000940010e,0x2f000940010f,0x2f000941010f,0x430012,0x440013,0x450013,0x3a00094e0117,0x490013500216,0x51001c500315,0x4e001c500314,0x4c001c500313,0x4800234e0410,0x4100234d040e,0x19001034090c,0x350025310a10,0x3c002a310a11,0x52003a310b14,0x750053380d17,0x7900583c0e16,0x7300563c0e15,0x7500573d0e15,0x7600583e0e15,0x6c0057400f12,0x6c0057410f12,0x670054410f11,0x620051410f10,0x4e004543100c,0x49004143100b,0x43003d43100a,0x3b1204,0x3a1205,0x391206,0x2f002731130d,0x35002c30130e,0x5d004d2e1613,0x5800492f1612,0x3b0038461508,0x7300624b1412,0x7900654b1413,0x860069411216,0x860069401216]
  | 24 => #[0x7f00653f1215,0x6900563c1112,0x6700543b1112,0x6100513b1111,0x3900313a100b,0x31002b3a100a,0x2a00253a1009,0x2e00283b1009,0x3d0f02,0xa000a410e01,0x190018420e03,0x360031460d08,0x3b0035470d09,0x400039480d0a,0x5300444c0c0e,0x5800474d0c0f,0x720041530817,0x6e0040520816,0x66003a500715,0x6200394f0714,0x4f00314a0610,0x4b003049060f,0x39002746050b,0x34002645050a,0x300024440509,0x21001a420406,0x3e0205,0xd00063e0206,0x14000a3e0207,0x1a00083e010a,0x2000093f010a,0x2200093f010b,0x2500093f010c,0x41000f,0x410010,0x420010,0x420011,0x4b00134e0217,0x4b00134f0217,0x53001c500316,0x5200244f0413,0x4f00244f0412,0x4b00244f0411,0x44002a4d050e,0x4100294c050d,0x220018330a0d,0x28001c320a0e,0x300022320a0f,0x460032310b12,0x4c0036310b13,0x5b0041310c15,0x630045320c16,0x650047330c16,0x790057390e17,0x7b00583a0e17,0x7500563a0e16,0x7700573b0e16,0x7300593e0f14,0x75005a3f0f14,0x7000583f0f13,0x710059400f13,0x5e005042100f,0x59004c42100e,0x54004943100d]
  | 25 => #[0x330030431107,0x270025421105,0x20001f421104,0x3c1203,0x190015361309,0x20001b35130a,0x27002134130b,0x6600532b1615,0x60004f2c1614,0x1e001c3c1706,0x68005a4b1410,0x6e005e4b1411,0x88006c491316,0x8c006b431217,0x8c006b421217,0x75005d3d1114,0x70005a3d1113,0x6e00593c1113,0x4c00403a100e,0x46003c3a100d,0x3f00373a100c,0xe000c3b0f06,0x3c0f04,0xa000a410d01,0x180017420d03,0x1f001d430d04,0x250022440d05,0x2b0027450d06,0x30002c450d07,0x35002f460c08,0x3a0033470c09,0x3f0037480c0a,0x44003b490c0b,0x49003e4a0c0c,0x4e00414b0c0d,0x5200424c0b0e,0x5700444d0b0f,0x5b00474e0b10,0x6000494f0b11,0x70004a540a15,0x6e003a530717,0x6a003a520716,0x620033500615,0x5f00334f0614,0x5b00324e0613,0x5700324d0612,0x53002b4c0512,0x50002b4c0511,0x50002b4b0511,0x4c002b4a0510,0x48002a49050f,0x44002a48050e,0x41002948050d,0x41002947050d,0x3a002247040c,0x3a002246040c,0x36002246040b,0x32002145040a,0x2e0020440409,0x270019430308,0x230018430307,0x1f0017420306,0xd000c400302,0x3f0202]
  | 26 => #[0x3e0105,0x3e0106,0xb00033e0107,0x1200053e0108,0x1600073e0109,0x3e0009,0x3e000a,0x3f000a,0x3f000b,0x3f000c,0x3f000d,0x40000d,0x40000e,0x40000f,0x390009490116,0x3900094a0116,0x56001c4f0317,0x580024500415,0x550024500414,0x520024500413,0x53002b4f0512,0x50002b4f0511,0x4c002b4e0510,0x1d0014340a0c,0x380028310b10,0x3f002d310b11,0x55003d310c14,0x780056380e17,0x77005b3d0f15,0x78005c3e0f15,0x680056411011,0x630053411010,0x630053421010,0x44003e43110a,0x3f0039431109,0x390035431108,0x130012411202,0x381307,0x10000d371308,0x6d00582b1616,0x5100432c1612,0x4b003f2d1611,0x46003b2e1610,0x4000362f160f,0x4c004548140b,0x52004a49140c,0x58004e49140d,0x5d00524a140e,0x6300564a140f,0x7200604b1312,0x7700634b1313,0x7d00664b1314,0x8200694b1315,0x8200694a1315,0x88006c4a1316,0x8c006b441217,0x8a0068421117,0x840066411116,0x840066401116,0x7e00633f1115,0x7c00613e1115,0x77005f3e1114,0x6e00583d1013,0x6c00573c1013]
  | 27 => #[0x6700533c1012,0x6500523b1012,0x60004e3b1011,0x5a004b3b1010,0x5200453a100f,0x44003a3a0f0d,0x3e00353a0f0c,0x3700303a0f0b,0x30002a3a0f0a,0x2800233a0f09,0x2c00273b0f09,0x2500203b0f08,0x1b00183b0f07,0xc000a3b0e06,0x3c0e04,0x3d0e02,0x3f0d00,0x400d00,0xa0009400c01,0x110011410c02,0x180017410c03,0x1e001c420c04,0x240022430c05,0x2a0027430c06,0x2a0027440c06,0x2f002b440c07,0x34002e450b08,0x390032460b09,0x3e0036460b0a,0x3e0036470b0a,0x430039470b0b,0x430039480b0b,0x48003c480b0c,0x48003c490b0c,0x4d003f490b0d,0x4d003f4a0b0d,0x50003f4a0a0e,0x50003f4b0a0e,0x5500414b0a0f,0x5900434c0a10,0x5900434d0a10,0x5e00454d0a11,0x5e00454e0a11,0x6200474e0a12,0x6200474f0a12,0x690033530617,0x690033520617,0x660033520616,0x660033510616,0x5e002c500515,0x5e002c4f0515,0x5a002c4f0514,0x5a002c4e0514,0x57002c4e0513,0x57002c4d0513,0x53002b4d0512,0x4f00244c0412,0x4b00244b0411,0x4800234b0410,0x4800234a0410,0x44002349040f,0x41002348040e,0x3c001b48030e,0x39001b48030d]
  | 28 => #[0x39001b47030d,0x36001b47030c,0x36001b46030c,0x32001b46030b,0x32001b45030b,0x2f001a45030a,0x2b001a440309,0x240012430208,0x200012430207,0x1d0011420206,0x190010420205,0x190010410205,0x15000f410204,0x10000d410203,0xa0007400102,0x60005400101,0x400100,0x3f0100,0x3f0101,0x3e0101,0x3e0102,0x3e0002,0x3e0003,0x3e0004,0x3d0004,0x3d0005,0x3d0006,0x3d0007,0x3d0008,0x380009430115,0x380009450115,0x390009450116,0x490013460216,0x490013470216,0x4b0013470217,0x4b0013480217,0x4b0013490217,0x56001c490317,0x56001c4a0317,0x56001c4b0317,0x56001c4c0317,0x5e00244d0417,0x5b00244d0416,0x5b00244e0416,0x5800244e0415,0x5e002c4e0515,0x5300324d0611,0x4f00314d0610,0x4b00304c060f,0x47002f4b060e,0x4a00344b070e,0x4600334b070d,0x4600334a070d,0x4100314a070c,0x3d002f49070b,0x38002d49070a,0x38002d48070a,0x34002a480709,0x34002a470709,0x310029460808,0x2c0026460807,0x260022450806,0x21001e440805,0x1c001a440804]
  | 29 => #[0x1c001a430804,0x160015430803,0x10000f420802,0x10000f420902,0x90009410901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0901,0x3d0902,0x3c0902,0x3b0a03,0x3b0a04,0x3a0a04,0x3a0a05,0x390a05,0x390a06,0x380a06,0x370a07,0x370a08,0x360a08,0x360a09,0x350a09,0x90004350b0a,0x340b0a,0x13000c340b0b,0x60002330b0b,0x1a0012330b0c,0x13000b320b0c,0x210017320b0d,0x1b0012310b0d,0x26001b310b0e,0x2c001f300b0f,0x370029300c10,0x3400262f0c10,0x3c002c2f0c11,0x4300312f0c12,0x41002f2e0c12,0x4800342e0c13,0x4f00382e0c14,0x51003b2e0d14,0x58003f2e0d15,0x5a00412f0d15,0x6000452f0d16,0x620046300d16,0x6b004d300e17,0x6d004e310e17,0x6e004f320e17,0x700051330e17,0x760056350f17,0x770058360f17,0x790059370f17,0x730056370f16,0x750057380f16,0x760058390f16,0x710056390f15,0x74005a3a1015,0x76005b3b1015,0x7000583b1014,0x72005a3c1014,0x6300533f1110,0x650055401110,0x5f005240110f]
  | 30 => #[0x5a004e40110e,0x5a004e41110e,0x55004a41110d,0x4f004641110c,0x4a004241110b,0x3f003a421209,0x3a0035421208,0x340030421207,0x2e002b421206,0x2e002b411206,0x270025411205,0x21001f411204,0x1a0019411203,0x3f1300,0x3e1301,0x3d1302,0x3c1303,0x3c1304,0x3b1304,0x3a1305,0x391306,0x22001d35140a,0x28002234140b,0x23001e33140b,0x2e002733140c,0x2a002432140c,0x34002c32140d,0x31002931140d,0x3a003131140e,0x37002e30140e,0x3f003530140f,0x3d00322f140f,0x6f0058281617,0x680053281616,0x690055291616,0x5700472b1613,0x34002e34160c,0x2f002935160b,0x2e002937170a,0x290025381709,0x230020391708,0x1d001b3a1707,0x58004f3c170e,0x790063311716,0x7900612e1617,0x77005f2d1617,0x76005e2c1617,0x74005d2b1617,0x30002933150c,0x25001f33150b,0x2a002434150b,0x1e001934150a,0x23001e35150a,0x150011351509,0x1c0018361509,0x80005361508,0x140011371508,0x371507,0x381506,0x391506,0xb000b401501,0xb000b411401,0x130013411402,0x130013421402]
  | 31 => #[0x1a001a421403,0x210020431404,0x280026441405,0x2f002c451406,0x350032451407,0x3b0037461408,0x47004147140a,0x57004d49130d,0x5c00514a130e,0x6200554a130f,0x6700594a1310,0x6d005c4a1311,0x6d005c4b1311,0x7d00664a1314,0x7b00644a1214,0x8100664a1215,0x860069491216,0x8a0068461117,0x8a0068441117,0x8a0068431117,0x830063411016,0x830063401016,0x7c00603f1015,0x7a005f3e1015,0x75005c3e1014,0x73005b3d1014,0x6500513c0f12,0x5e004c3b0f11,0x5800493b0f10,0x5000433a0f0f,0x4b003f3a0f0e,0x4300383a0e0d,0x3d00333a0e0c,0x36002e3a0e0b,0x2f00283a0e0a,0x2700223a0e09,0x23001f3b0e08,0x1a00173b0e07,0x3c0d05,0x3c0d04,0x3d0d03,0x3d0d02,0x3e0d01,0x3f0c00,0x400c00,0x90009400b01,0x110010410b02,0x170016410b03,0x1e001c420b04,0x230021430b05,0x290026430b06,0x290026440b06,0x2f002a440b07,0x33002d450a08,0x380030460a09,0x3d0034460a0a,0x3d0034470a0a,0x420037470a0b,0x420037480a0b,0x47003a480a0c,0x47003a490a0c,0x4b003d490a0d,0x4b003d4a0a0d,0x4e003c4a090e]
  | 32 => #[0x4e003c4b090e,0x53003e4b090f,0x57003f4c0910,0x57003f4d0910,0x5c00414d0911,0x5c00414e0911,0x6000424e0912,0x690033540617,0x64002c530517,0x64002c520517,0x61002c520516,0x61002c510516,0x5e002c510515,0x4c001c4d0313,0x49001c4d0312,0x49001c4c0312,0x46001b4b0311,0x43001b4b0310,0x43001b4a0310,0x40001b49030f,0x37001348020e,0x34001348020d,0x34001347020d,0x31001347020c,0x31001346020c,0x2e001346020b,0x2e001345020b,0x2b001245020a,0x210009440109,0x1f0009430108,0x1c0009430107,0x190009420106,0x150009420105,0x150009410105,0x120009410104,0x410003,0x400002,0x400001,0x400000,0x3f0000,0x3f0001,0x3e0001,0x430013410213,0x430013420213,0x450013420214,0x450013430214,0x470013430215,0x470013440215,0x51001c450315,0x53001c450316,0x53001c460316,0x53001c470316,0x56001c470317,0x56001c480317,0x5e0024490417,0x5e00244a0417,0x5e00244b0417,0x5e00244c0417,0x64002c4c0517,0x64002c4d0517,0x61002c4d0516,0x61002c4e0516,0x6200334e0615,0x5f00334e0614]
  | 33 => #[0x5200374d0710,0x4e00354c070f,0x4c00384b080e,0x4800364b080d,0x4800364a080d,0x4300344a080c,0x3f003249080b,0x3a002f49080a,0x3a002f48080a,0x35002d480809,0x37002f470909,0x32002b470908,0x32002b460908,0x2d0027460907,0x270023450906,0x22001f440905,0x1c001a440904,0x1c001a430904,0x160015430903,0x100010420a02,0x90009410a01,0x400a00,0x3f0a00,0x3e0a00,0x3e0a01,0x3d0a01,0x3d0a02,0x3c0a02,0x3b0b03,0x3b0b04,0x3a0b04,0x3a0b05,0x390b05,0x390b06,0x380b06,0x370b07,0x370b08,0x360b08,0x360b09,0x350b09,0xf0009350c0a,0x340c0a,0x170010340c0b,0xe0008330c0b,0x1e0016330c0c,0x170010320c0c,0x24001a320c0d,0x1f0015310c0d,0x29001e310c0e,0x2f0022300c0f,0x3a002c300d10,0x3700292f0d10,0x3f002f2f0d11,0x4600342f0d12,0x4300322e0d12,0x4b00372e0d13,0x54003f2e0e14,0x5b00432e0e15,0x5d00442f0e15,0x6300482f0e16,0x65004a300e16,0x6f0052310f17,0x710053320f17,0x720054330f17]
  | 34 => #[0x740055340f17,0x78005a351017,0x79005b361017,0x7b005c371017,0x750059371016,0x77005a381016,0x78005c391016,0x730059391015,0x72005b3b1114,0x74005c3c1114,0x6800573f1111,0x61005340120f,0x5b005040120e,0x5b005041120e,0x56004c41120d,0x50004841120c,0x4b004341120b,0x45003f42120a,0x280026411305,0x210020411304,0x1a0019411303,0x130012411302,0x130012401302,0xb000a401301,0x401300,0x3c1404,0x3b1404,0x3a1405,0x391406,0x50003381407,0x1a0017381408,0x12000f371408,0x1b0017361409,0x3e00342f150f,0x47003b2f1510,0x4400392e1510,0x4a003d2d1511,0x4f00412c1512,0x5500452b1513,0x4c0041301710,0x46003d31170f,0x41003832170e,0x3b003433170d,0x3e003734170d,0x36002f34170c,0x39003235170c,0x30002a35170b,0x33002e36170b,0x780062321616,0x770060311616,0x7d0065311617,0x7c0063301617,0x7a00622f1617,0x41003730150f,0x38003030150e,0x3b003331150e,0x32002b31150d,0x36002e32150d,0x2c002532150c,0x3a1404,0x3b1403,0x3c1402,0x3d1402,0x3d1401]
  | 35 => #[0x3e1401,0x3e1400,0x3f1400,0x401400,0xb000b401401,0x340031451307,0x3a0036461308,0x40003b471309,0x46004047130a,0x46004048130a,0x4b004448130b,0x51004949130c,0x6600574a1210,0x6b005a4a1211,0x6b005a4b1211,0x71005e4b1212,0x7600614b1213,0x7b00644b1214,0x840066491116,0x8a0068481117,0x8a0068471117,0x880065451017,0x880065441017,0x880065431017,0x880065421017,0x7a005d3f0f15,0x7200583d0f14,0x63004e3c0e12,0x5c004a3b0e11,0x5700463b0e10,0x4f00413a0e0f,0x49003d3a0e0e,0x35002c3a0d0b,0x2d00273a0d0a,0x2600203a0d09,0x22001d3b0d08,0x1900153b0d07,0xa00073b0d06,0x3c0c05,0x3c0c04,0x3d0c03,0x3d0c02,0x3e0c01,0x3f0b00,0x400b00,0x90009400a01,0x100010410a02,0x170016410a03,0x1d001b420a04,0x230020430a05,0x280025430a06,0x280025440a06,0x2e0029440a07,0x32002b450908,0x37002f460909,0x3c003246090a,0x3c003247090a,0x40003547090b,0x40003548090b,0x45003748090c,0x45003749090c,0x4a003a49090d,0x55003b4d0810,0x59003d4e0811]
  | 36 => #[0x620033520615,0x660033530616,0x64002c540517,0x5e0024530417,0x5e0024520417,0x5b0024520416,0x53001c510316,0x51001c510315,0x4300134d0213,0x4100134d0212,0x4100134c0212,0x3e00134b0211,0x3c00134b0210,0x3c00134a0210,0x2f000949010f,0x2d000948010e,0x2b000948010d,0x2b000947010d,0x29000947010c,0x29000946010c,0x26000946010b,0x26000945010b,0x24000945010a,0x45000a,0x440009,0x430008,0x430007,0x420006,0x420005,0x410005,0x410004,0x49001c400312,0x49001c410312,0x4c001c410313,0x4c001c420313,0x4e001c420314,0x4e001c430314,0x51001c430315,0x51001c440315,0x580024450415,0x5b0024450416,0x5b0024460416,0x5b0024470416,0x5e0024470417,0x5e0024480417,0x64002c480517,0x64002c490517,0x64002c4a0517,0x64002c4b0517,0x6900334c0617,0x6900334d0617,0x6600334d0616,0x6a003a4e0716,0x66003a4e0715,0x6200394e0714,0x51003a4c080f,0x53003e4c090f,0x4a003a4b090d,0x4a003a4a090d,0x4500374a090c,0x40003549090b,0x3c003249090a,0x3c003248090a,0x380030480a09]
  | 37 => #[0x380030470a09,0x33002d470a08,0x33002d460a08,0x2e0029460a07,0x280025450a06,0x230020440a05,0x1d001b440a04,0x1d001b430a04,0x170016430a03,0x110010420b02,0x90009410b01,0x3e0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3c0b02,0x3b0c03,0x3b0c04,0x3a0c04,0x3a0c05,0x390c05,0x390c06,0x380c06,0x370c07,0x370c08,0x360c08,0x360c09,0x350c09,0x13000d350d0a,0x30000340d0a,0x1a0013340d0b,0x12000c330d0b,0x210019330d0c,0x1b0013320d0c,0x27001d320d0d,0x220019310d0d,0x2c0021310d0e,0x310025300d0f,0x3c002f300e10,0x39002c2f0e10,0x4100322f0e11,0x4800372f0e12,0x4600352e0e12,0x4d003a2e0e13,0x5d00462e0f15,0x5f00482f0f15,0x65004b2f0f16,0x67004d300f16,0x6d0050300f17,0x710055311017,0x730056321017,0x750057331017,0x760058341017,0x7c005e361117,0x7d005f371117,0x77005c371116,0x79005d381116,0x7a005e391116,0x75005b391115,0x76005d3a1115,0x78005e3b1115,0x6a00593f1211,0x6400553f1210,0x660057401210]
  | 38 => #[0x51004941130c,0x4b004441130b,0x46004042130a,0x40003b421309,0x3a0036421308,0x340031421307,0x2e002c421306,0x2e002c411306,0x130013401402,0x3c1403,0x5e004d2a1714,0x5800492b1713,0x5100452f1711,0x6f005e381613,0x6d005c371613,0x740060371614,0x72005f361614,0x770062351615,0x750060341615,0x7a0063331616,0x1c001734140a,0x13000f351409,0x10000361408,0x371407,0x381406,0x391405,0xb000a411301,0x130012421302,0x1a0019421303,0x210020431304,0x280026441305,0x2e002c451306,0x45003f48120a,0x4b004348120b,0x50004849120c,0x56004c49120d,0x5b00504a120e,0x6100534a120f,0x6f005b4b1112,0x74005e4b1113,0x7a00614b1114,0x7a00614a1114,0x7f00644a1115,0x830063491016,0x880065481017,0x880065471017,0x880065461017,0x860062440f17,0x860062430f17,0x860062420f17,0x810060410f16,0x810060400f16,0x78005a3f0e15,0x7000553d0e14,0x5a00473b0d11,0x5500443b0d10,0x4d003e3a0d0f,0x47003b3a0d0e,0x4100363a0d0d,0x3b00323a0d0c,0x33002b3a0c0b,0x2c00253a0c0a,0x24001e3a0c09,0x21001c3b0c08]
  | 39 => #[0x1700133b0c07,0x700043b0c06,0x3c0b05,0x3c0b04,0x3d0b03,0x90009400901,0x10000f410902,0x160015410903,0x1c001a420904,0x22001f430905,0x270023430906,0x270023440906,0x2c0026440807,0x310029450808,0x35002d460809,0x3a002f46080a,0x3a002f47080a,0x3f003247080b,0x3f003248080b,0x43003448080c,0x41003149070c,0x5600374e0711,0x5e002c520515,0x61002c530516,0x5e0024540417,0x56001c540317,0x56001c530317,0x56001c520317,0x53001c520316,0x490013510216,0x470013510215,0x3500094e0113,0x3500094d0113,0x3400094d0112,0x3400094c0112,0x3300094b0111,0x3100094b0110,0x3100094a0110,0x4a0010,0x49000f,0x48000e,0x48000d,0x47000d,0x47000c,0x46000c,0x46000b,0x45000b,0x3b001a3e030f,0x3d001b3f030f,0x40001b3f0310,0x46001b400311,0x4f0024400412,0x4f0024410412,0x520024410413,0x520024420413,0x550024420414,0x550024430414,0x5e002c430515,0x5e002c440515,0x5e002c450515,0x61002c450516,0x61002c460516,0x61002c470516,0x64002c470517]
  | 40 => #[0x690033480617,0x690033490617,0x6900334a0617,0x6900334b0617,0x6e003a4b0717,0x6e003a4c0717,0x6e003a4d0717,0x6a003a4d0716,0x6e00404e0816,0x6a00404e0815,0x66003f4e0814,0x5500414c0a0f,0x4b003d4b0a0d,0x47003a4a0a0c,0x420037490a0b,0x3d0034490a0a,0x3d0034480a0a,0x390032480b09,0x390032470b09,0x34002e470b08,0x34002e460b08,0x2f002a460b07,0x290026450b06,0x230021440b05,0x1e001c440b04,0x1e001c430b04,0x170016430b03,0x110011420c02,0xa0009410c01,0x3e0c00,0x3d0c01,0x3c0c02,0x3b0d03,0x3b0d04,0x3a0d04,0x3a0d05,0x390d05,0x390d06,0x380d06,0x370d07,0x370d08,0x360d08,0x70003360d09,0x350d09,0x160010350e0a,0xb0007340e0a,0x1d0016340e0b,0x160010330e0b,0x23001b330e0c,0x1e0016320e0c,0x290020320e0d,0x24001c310e0d,0x2f0024310e0e,0x340028300e0f,0x4300342f0f11,0x4b003a2f0f12,0x4800382e0f12,0x50003d2e0f13,0x5600422e0f14,0x5f00492e1015,0x61004a2f1015,0x68004e2f1016,0x6a0050301016,0x700053301017]
  | 41 => #[0x750059321117,0x77005a331117,0x78005b341117,0x7a005d351117,0x7b0060381216,0x7c0061391216,0x76005e391215,0x78005f3a1215,0x7900613b1215,0x74005d3b1214,0x75005f3c1214,0x6b005b3f1311,0x6500573f1310,0x670059401310,0x62005540130f,0x5c005140130e,0x5c005141130e,0x57004d41130d,0x41003c421409,0x3b0037421408,0x350032421407,0x2f002c421406,0x2f002c411406,0x280026411405,0x210020411404,0x1a001a411403,0x3c1503,0x3c1504,0x90006381507,0x1b0018381508,0x71005a281717,0x690055281716,0x6b0057291716,0x640051291715,0x6600532a1715,0x57004e3c160e,0x5d00523c160f,0x6200553b1610,0x6600583a1611,0x6a005b391612,0x74005c2c1517,0x72005a2b1517,0x6b00552b1516,0x391305,0x3a1304,0x3b1303,0x3c1302,0x3d1301,0x3e1300,0x21001f431204,0x270025441205,0x2e002b451206,0x340030451207,0x3a0035461208,0x3f003a471209,0x45003f47120a,0x55004a49110d,0x5a004e4a110e,0x5f00524a110f,0x6500554a1110,0x6a00584a1111,0x6a00584b1111,0x73005c4b1013,0x78005e4b1014]
  | 42 => #[0x78005e4a1014,0x7d00614a1015,0x860062480f17,0x860062470f17,0x860062460f17,0x860062450f17,0x83005e440e17,0x83005e430e17,0x83005e420e17,0x7e005c410e16,0x7e005c400e16,0x6e00523d0d14,0x62004c3c0d12,0x5800443b0c11,0x5300413b0c10,0x4b003c3a0c0f,0x4600383a0c0e,0x4000343a0c0d,0x3a00303a0c0c,0x3100283a0b0b,0x2a00233a0b0a,0x22001c3a0b09,0x1f001a3b0b08,0x1500113b0b07,0x3b0b06,0x3c0a05,0x3c0a04,0x3d0a03,0x90009400801,0x10000f410802,0x160015410803,0x1c001a420804,0x21001e430805,0x250021440706,0x2a0024440707,0x2f0027450708,0x34002a460709,0x38002d47070a,0x3d002f48070b,0x3f002d49060c,0x43002e4a060d,0x53002b500512,0x57002c500513,0x57002c510513,0x5a002c510514,0x5a002c520514,0x580024520415,0x580024530415,0x5b0024540416,0x53001c550316,0x56001c550317,0x4b0013550217,0x4b0013540217,0x390009540116,0x390009530116,0x380009530115,0x380009520115,0x380009510115,0x370009510114,0x510014,0x500014,0x500013,0x4f0013,0x4f0012]
  | 43 => #[0x4e0012,0x4d0011,0x4c0010,0x4b0010,0x4b000f,0x4a000f,0x4a000e,0x49000e,0x49000d,0x48000c,0x47000b,0x46000a,0x450009,0x440008,0x440007,0x430006,0x120009420104,0xe0009410103,0xa0007410102,0x3e0203,0x3e0204,0x3d0204,0x33001f3e040c,0x3800203e040d,0x3c00213e040e,0x3f00223e040f,0x4200233f040f,0x4600233f0410,0x4a002a3f0510,0x50002b400511,0x53002b400512,0x53002b410512,0x57002c410513,0x57002c420513,0x5a002c420514,0x5a002c430514,0x620033440615,0x620033450615,0x660033450616,0x660033460616,0x660033470616,0x6a003a470716,0x6e003a470717,0x6e003a480717,0x6e003a490717,0x6e003a4a0717,0x7200414b0817,0x7200414c0817,0x7200414d0817,0x7100464e0916,0x6d00454e0915,0x6d00454f0915,0x6900454e0914,0x6b00494e0a14,0x6700484e0a13,0x4d003f4b0b0d,0x48003c4b0b0c,0x48003c4a0b0c,0x4300394a0b0b,0x3e0036490b0a,0x3a0033480c09,0x35002f470c08,0x2f002b460c07,0x2a0027460c06]
  | 44 => #[0x2a0027450c06,0x240022450c05,0x240022440c05,0x1e001c440c04,0x1e001c430c04,0x180017430c03,0x110011420d02,0x3e0d00,0x3d0d01,0x3c0d02,0x3b0e03,0x3b0e04,0x3a0e04,0x3a0e05,0x390e05,0x390e06,0x380e06,0x370e07,0x370e08,0x360e08,0xc0008360e09,0x350e09,0x190013330f0b,0x25001e330f0c,0x200019320f0c,0x2b0022320f0d,0x310027310f0e,0x39002e310f0f,0x36002b300f0f,0x3e0031300f10,0x480039301011,0x4600372f1011,0x4d003d2f1012,0x5400422f1013,0x5b00462f1014,0x64004d2f1115,0x6a00512f1116,0x6c0053301116,0x720056301117,0x740058311117,0x79005d331217,0x7b005e341217,0x7c0060351217,0x7e0061361217,0x7f0062371217,0x79005f371216,0x7a00623a1315,0x7b00633b1315,0x7500603b1314,0x7700613c1314,0x71005e3c1313,0x6f005d3e1312,0x63005640140f,0x5d005240140e,0x5d005241140e,0x58004e41140d,0x52004a41140c,0x4c004541140b,0x47004142140a,0x1b001a411503,0x130013411502,0x130013401502,0x3d1503,0x3b1505]
  | 45 => #[0xc000a3a1506,0x140012391507,0x22001e371509,0x28002336150a,0x29002436160a,0x4e0043311710,0x49003f32170f,0x44003b33170e,0x3c0038411608,0x42003e411609,0x42003e401609,0x48004340160a,0x4e004740160b,0x54004c40160c,0x51004a3f160c,0x57004f3f160d,0x5d00533f160e,0x5b00513e160e,0x6100563e160f,0x67005a3e1610,0x6500583d1610,0x6b005d3d1611,0x69005b3c1611,0x6f005f3c1612,0x6e005e3b1612,0x7400623b1613,0x7200613a1613,0x770063391614,0x7b0066381615,0x7a0064371615,0x780063361615,0x7f0067361616,0x7d0066351616,0x7c0064341616,0x820068341617,0x800067331617,0x7f0065331517,0x7d0064321517,0x7c0062311517,0x7a0061301517,0x7900602f1517,0x77005e2e1517,0x70005a2e1516,0x6f00582d1516,0x6800542d1515,0x6600512d1415,0x5f004d2d1414,0x5700472d1413,0x5200442e1412,0x22001c33130b,0x1a001534130a,0x11000d351309,0x361308,0x371307,0x381306,0x3d1201,0x3e1200,0xa000a411201,0x130012421202,0x1a0019431203,0x21001f441204,0x270025451205,0x2e002b461206,0x330030461107]
  | 46 => #[0x390035471108,0x3f0039471109,0x3f0039481109,0x44003e48110a,0x44003e49110a,0x4a004249110b,0x4f00464a110c,0x55004a4a110d,0x55004a4b110d,0x5a004e4b110e,0x5e00504b100f,0x5e00504c100f,0x6300534c1010,0x6800564c1011,0x6e00594d1012,0x73005c4d1013,0x78005e4d1014,0x76005c4d0f14,0x7b005e4d0f15,0x7b005e4c0f15,0x8100604c0f16,0x8100604b0f16,0x8600624b0f17,0x83005e4b0e17,0x83005e4a0e17,0x83005e490e17,0x83005e480e17,0x83005e470e17,0x83005e460e17,0x81005a460d17,0x81005a450d17,0x7c0059440d16,0x7c0059430d16,0x770057420d15,0x750053410c15,0x700052410c14,0x700052400c14,0x6a004f3f0c13,0x65004d3f0c12,0x63004b3e0c12,0x5e00493e0c11,0x5a00443d0b11,0x5500423d0b10,0x50003f3d0b0f,0x4e003d3c0b0f,0x49003a3c0b0e,0x4300373c0b0d,0x3e00333c0b0c,0x36002c3c0a0b,0x3000283c0a0a,0x2a00233c0a09,0x23001d3c0a08,0x1b00163c0a07,0x10000d3c0a06,0xc00093d0905,0x3d0904,0x3d0903,0x3e0902,0x90008400701,0xf000f410702,0x150014410703,0x1b0019420704,0x20001d430705,0x24001f440606]
  | 47 => #[0x2e0025450608,0x320027460609,0x37002947060a,0x39002748050b,0x3d002849050c,0x4100294a050d,0x44002a4b050e,0x4f0024500412,0x520024510413,0x4e001c510314,0x4e001c520314,0x51001c520315,0x51001c530315,0x53001c540316,0x490013550216,0x3a0009550117,0x3a0009540117,0x540017,0x540016,0x530016,0x530015,0x520015,0x510015,0x26000947010b,0x24000946010a,0x210009450109,0x1f0009440108,0x1c0009440107,0x190009430106,0x15000f420204,0xc000a410202,0x2100163d0409,0x2700193d040a,0x2f00203d050b,0x3400223d050c,0x3700243e050c,0x3b00263e050d,0x3f00273e050e,0x4300283e050f,0x4600293f050f,0x4d00303f0610,0x530032400611,0x570032400612,0x570032410612,0x5b0032410613,0x5b0032420613,0x620039420714,0x620039430714,0x66003a440715,0x66003a450715,0x6a003a450716,0x6a003a460716,0x6e0040470816,0x720041470817,0x720041480817,0x720041490817,0x7200414a0817,0x7500474b0917,0x7500474c0917,0x7500474d0917,0x74004b4e0a16,0x70004a4e0a15,0x70004a4f0a15,0x6b00494f0a14]
  | 48 => #[0x6e004e4e0b14,0x69004c4e0b13,0x65004a4e0b12,0x6000494d0b11,0x49003e4b0c0c,0x44003b4a0c0b,0x3f0037490c0a,0x3b0035480d09,0x360031470d08,0x30002c460d07,0x2b0027460d06,0x250022450d05,0x1f001d440d04,0x180017430d03,0x120011420e02,0x3e0e00,0x3d0e01,0x3c0e02,0x3a0f05,0x390f05,0x390f06,0x380f06,0x370f07,0x370f08,0x360f08,0x10000c360f09,0x350f09,0x180013350f0a,0x10000b340f0a,0x1f0019340f0b,0x1c001533100b,0x27002033100c,0x23001b32100c,0x2d002532100d,0x33002931100e,0x3b003031100f,0x38002d30100f,0x400034301010,0x4f003f2f1112,0x5600442f1113,0x5d00492f1114,0x6e0055301216,0x740059301217,0x76005b311217,0x77005c321217,0x7e0062351317,0x800063361317,0x810065371317,0x7b0061371316,0x7c0063381316,0x7e0064391316,0x780060391315,0x7300603c1413,0x7400613d1413,0x70005f3e1412,0x6c005d3f1411,0x6700593f1410,0x68005a401410,0x47004242150a,0x41003d421509,0x3b0038421508,0x350032421507,0x2f002d421506,0x2f002d411506]
  | 49 => #[0x290027411505,0x220021411504,0x160013391607,0x1d0019381608,0x23001f371609,0x1b001a401603,0x220021411604,0x290027411605,0x2f002d411606,0x360033411607,0x7a0064381515,0x780062371515,0x770061361515,0x7d0065361516,0x7b0064351516,0x7a0062341516,0x800066341517,0x75005c2e1417,0x6e00582e1416,0x6d00562d1416,0x29002232130c,0x361208,0x371207,0x381206,0x391205,0x3a1204,0x3b1203,0x3c1202,0xa000a411101,0x120012421102,0x1a0019431103,0x20001f431104,0x20001f441104,0x270025441105,0x270025451105,0x2d002a451106,0x2d002a461106,0x3e0038471009,0x3e0038481009,0x43003d48100a,0x43003d49100a,0x49004149100b,0x4e00454a100c,0x5400494a100d,0x5400494b100d,0x59004c4b100e,0x6200514c0f10,0x6700544c0f11,0x6c00574d0f12,0x7100594d0f13,0x7400594d0e14,0x79005b4d0e15,0x79005b4c0e15,0x7e005c4c0e16,0x7e005c4b0e16,0x81005a4a0d17,0x81005a490d17,0x81005a480d17,0x81005a470d17,0x7e0056460c17,0x7e0056450c17,0x7a0055440c16,0x7a0055430c16,0x750053420c15]
  | 50 => #[0x73004f410b15,0x6e004e410b14,0x6e004e400b14,0x68004b3f0b13,0x6300493f0b12,0x6100483e0b12,0x5c00463e0b11,0x5800413d0a11,0x53003f3d0a10,0x4e003c3d0a0f,0x4c003a3c0a0f,0x4700373c0a0e,0x4200343c0a0d,0x3c00303c0a0c,0x35002a3c090b,0x2f00263c090a,0x2800213c0909,0x21001b3c0908,0x1900153c0907,0xe000b3c0906,0x3c0805,0x900073d0805,0x3d0804,0x3d0803,0x3e0802,0x1f001b430605,0x300024460509,0x34002647050a,0x4100234b040e,0x4800234c0410,0x49001c500312,0x4c001c510313,0x470013530215,0x490013540216,0x550017,0x3100094c0110,0x2f00094b010f,0x2f00094a010f,0x2d00094a010e,0x2d000949010e,0x2b000949010d,0x29000948010c,0x2e001347020b,0x2b001246020a,0x270012450209,0x240012440208,0x200012440207,0x3d0504,0x3d0505,0xe000a3d0506,0x1700113d0507,0x1e00163d0508,0x24001a3d0509,0x2c00213d060a,0x3200243d060b,0x3600273d060c,0x3900293e060c,0x3e002b3e060d,0x42002c3e060e,0x47002e3e060f,0x4c00343f070f,0x5000353f0710,0x560037400711,0x5a0038400712]
  | 51 => #[0x5a0038410712,0x5e0039410713,0x5e0039420713,0x66003f420814,0x66003f430814,0x6a0040440815,0x6a0040450815,0x6e0040450816,0x6e0040460816,0x710046460916,0x710046470916,0x750047470917,0x750047480917,0x750047490917,0x7500474a0917,0x79004c4a0a17,0x79004c4b0a17,0x79004c4c0a17,0x79004c4d0a17,0x7700504e0b16,0x73004f4e0b15,0x73004f4f0b15,0x6e004e4f0b14,0x7000524e0c14,0x6b00504e0c13,0x67004e4e0c12,0x62004c4d0c11,0x4b00404b0d0c,0x46003d4a0d0b,0x400039490d0a,0x3c0036480e09,0x370032470e08,0x31002d460e07,0x2b0028460e06,0x250023450e05,0x1f001e440e04,0x190018430e03,0x120011420f02,0x3e0f00,0x3d0f01,0x3c0f02,0x3b0f03,0x3b0f04,0x3a0f04,0x3a1005,0x391005,0x391006,0x381006,0x371007,0x70004371008,0x361008,0x13000e361009,0x40001351009,0x1b001535100a,0x13000e34100a,0x21001b34100b,0x2f002732110d,0x35002b31110e,0x3d003231110f,0x3a002f30110f,0x420036301110,0x4a003c301111,0x4800392f1111,0x5800462f1213]
  | 52 => #[0x5f004b2f1214,0x6600502f1215,0x6c00542f1216,0x76005c301317,0x78005d311317,0x79005f321317,0x7b0060331317,0x7d0061341317,0x810066361417,0x830067371417,0x7d0064371416,0x7e0065381416,0x800066391416,0x7a0063391415,0x7b00643a1415,0x7d00653b1415,0x7700623b1414,0x7800633c1414,0x6d005e3f1511,0x68005a3f1510,0x69005c401510,0x64005840150f,0x5e005440150e,0x5e005441150e,0x59004f41150d,0x53004b41150c,0x4d004641150b,0x1b001a411603,0x130013411602,0x750061391514,0x77005d2f1417,0x5000412e1312,0x18001334120a,0xe000a351209,0x3d1101,0x3e1100,0x260024451005,0x2c002a451006,0x2c002a461006,0x32002f461007,0x380034471008,0x5200474b0f0d,0x58004b4b0f0e,0x5d004e4b0f0f,0x5d004e4c0f0f,0x6f00564d0e13,0x7c00594b0d16,0x81005a4b0d17,0x7e0056480c17,0x7e0056470c17,0x770050430b16,0x73004f420b15,0x6500473f0a13,0x6100453f0a12,0x5f00443e0a12,0x5a00423e0a11,0x4500343c090e,0x4000313c090d,0x3a002e3c090c,0x26001f3c0809,0x1f00193c0808,0x1700123c0807,0xb00083c0806,0x3d0703]
  | 53 => #[0x3e0702,0x160015420803,0x2a0024450707,0x2f0027460708,0x43002e4b060d,0x47002f4c060e,0x4b00304d060f,0x4f00314e0610,0x580024540415,0x5b0024550416,0x4b0013530217,0x390009520116,0x4f0014,0x4e0013,0x4d0012,0x4c0012,0x4c0011,0x4b0011,0x3700213f040c,0x3b00223f040d,0x3d002340040d,0x41002340040e,0x44002340040f,0x44002341040f,0x480023410410,0x4c002b420510,0x50002b420511,0x53002b430512,0x57002c440513,0x57002c450513,0x5a002c450514,0x5a002c460514,0x620033460615,0x620033470615,0x620033480615,0x660033480616,0x660033490616,0x6a003a4a0716,0x6e003a4e0717,0x7200414e0817,0x7200414f0817,0x6e0040500816,0x710046500916,0x6b0049500a14,0x6700484f0a13,0x5e00454f0a11,0x5900434e0a10,0x5200424d0b0e,0x4d003f4c0b0d,0x2a0022340f0c,0x2f0026330f0d,0x34002a320f0e,0x3c0030320f0f,0x410034310f10,0x4a003c311011,0x510041311012,0x580045311013,0x5f004a311014,0x65004e311015,0x670050311115,0x6f0056321116,0x710057331116,0x810063381217,0x820064391217]
  | 54 => #[0x8300653a1217,0x7e00623a1216,0x7f00643b1216,0x8100653c1216,0x7b00623c1215,0x7c00633d1215,0x7e00653d1315,0x7b00653f1314,0x770063401313,0x720060401312,0x720060411312,0x6d005c411311,0x670059411310,0x670059421310,0x62005542130f,0x63005642140f,0x5d005242140e,0x58004e43140d,0x52004a43140c,0x4c004543140b,0x47004143140a,0x41003c431409,0x3b0037431408,0x350032431407,0x280026421405,0x210020421404,0x5e004f2e1713,0x59004b2f1712,0x540047301711,0x510045321710,0x4b004233170f,0x46003e34170e,0x41003935170d,0x3c003536170c,0x37003137170b,0x32002d38170a,0x2d0029391709,0x2800243a1708,0x2300203b1707,0x3900353f1608,0x3f003b3f1609,0x4500403f160a,0x4c00453f160b,0x4900433e160b,0x4f00483e160c,0x53004b3d160d,0x59004f3d160e,0x75005d2d1517,0x62004e2b1415,0x5d004b2c1414,0x390035461108,0x4a004248110b,0x4f004649110c,0x5e00504a100f,0x6300534b1010,0x6800564b1011,0x6e00594b1012,0x76005c4b0f14,0x7b005e4b0f15,0x7b005e4a0f15,0x8100604a0f16,0x810060490f16,0x83005e450e17,0x81005a430d17]
  | 55 => #[0x81005a420d17,0x7c0059410d16,0x7c0059400d16,0x7600563f0d15,0x7200513e0c15,0x6d004f3e0c14,0x6b004e3d0c14,0x66004c3d0c13,0x65004b3c0c13,0x6000493c0c12,0x5e00473b0c12,0x5600413b0b11,0x51003e3b0b10,0x4900393a0b0f,0x4400363a0b0e,0x3e00323a0b0d,0x38002d3a0b0c,0x3000263a0a0b,0x2900213a0a0a,0x21001a3a0a09,0x26001f3b0a09,0x1d00183b0a08,0x13000f3b0a07,0x3b0a06,0x3c0905,0x3c0904,0x150014420703,0x290022450607,0x2e0025460608,0x320027470609,0x37002948060a,0x39002749050b,0x51001c540315,0x530017,0x520016,0x500015,0xc000a400202,0x26001a3e0409,0x2b001c3e040a,0x2e001f3f040a,0x3500253f050b,0x3a00263f050c,0x3e00283f050d,0x41002940050d,0x44002a40050e,0x48002a40050f,0x48002a41050f,0x4c002b410510,0x4f0031420610,0x530032420611,0x570032430612,0x5b0032440613,0x5b0032450613,0x620039450714,0x620039460714,0x66003a460715,0x66003a470715,0x66003a480715,0x6a003a480716,0x6a003a490716,0x6e00404a0816,0x7500474e0917,0x7500474f0917,0x74004b500a16]
  | 56 => #[0x70004a500a15,0x6e004e500b14,0x69004c4f0b13,0x5300444d0c0e,0x4e00414c0c0d,0x2c002434100c,0x31002833100d,0x36002c32100e,0x3e003332100f,0x430036311010,0x530043311112,0x5a0048311113,0x61004c311114,0x710058321216,0x73005a331216,0x820066381317,0x840067391317,0x8500683a1317,0x7f00653a1316,0x8100663b1316,0x8200673c1316,0x7d00643c1315,0x7700643f1413,0x790065401413,0x730062401412,0x730062411412,0x6e005e411411,0x68005a411410,0x68005a421410,0x47004243150a,0x41003d431509,0x3b0038431508,0x350032431507,0x290027421505,0x220021421504,0xb0009381607,0x220021401604,0x290027401605,0x2f002d401606,0x360033401607,0x3c0038401608,0x750060351515,0x74005e341515,0x780061331516,0x770060321516,0x7200592c1417,0x6900532b1416,0x49004148100b,0x4e004549100c,0x54004949100d,0x59004c4a100e,0x6200514b0f10,0x6700544b0f11,0x6c00574b0f12,0x7100594b0f13,0x7400594b0e14,0x79005b4b0e15,0x79005b4a0e15,0x7e005c4a0e16,0x7e005c490e16,0x81005a440d17,0x7e0056430c17,0x7e0056420c17,0x7a0055410c16]
  | 57 => #[0x7a0055400c16,0x7300523f0c15,0x6f004d3e0b15,0x6b004c3e0b14,0x69004b3d0b14,0x6400493d0b13,0x6200473c0b13,0x5d00453c0b12,0x5c00443b0b12,0x54003e3b0a11,0x4f003b3b0a10,0x4700363a0a0f,0x4200333a0a0e,0x3c002f3a0a0d,0x36002b3a0a0c,0x2e00243a090b,0x27001e3a090a,0x1f00183a0909,0x24001d3b0909,0x1c00163b0908,0x11000d3b0907,0x3b0906,0x3c0804,0x150013420603,0x300024470509,0x34002648050a,0x470013540215,0x270012440209,0x3e0504,0xf000c3e0505,0x1700123e0506,0x1e00173e0507,0x23001b3e0508,0x29001e3e0509,0x3000243e060a,0x3300273f060a,0x3800293f060b,0x3c002b3f060c,0x41002d3f060d,0x43002e40060d,0x47002f40060e,0x4b003040060f,0x4e003541070f,0x520037410710,0x520037420710,0x560037420711,0x5a0038430712,0x5e0039440713,0x5e0039450713,0x66003f450814,0x66003f460814,0x6a0040460815,0x6a0040470815,0x6a0040480815,0x6e0040480816,0x710046490916,0x7100464a0916,0x79004c4e0a17,0x79004c4f0a17,0x770050500b16,0x73004f500b15,0x700052500c14,0x6b00504f0c13,0x5500474d0d0e]
  | 58 => #[0x5000434c0d0d,0x33002a33110d,0x38002e32110e,0x40003532110f,0x450038311110,0x4c003e311111,0x5c004a311213,0x63004f311214,0x690053311215,0x860069391417,0x87006b3a1417,0x8100673a1416,0x8300693b1416,0x84006a3c1416,0x7e00673c1415,0x8000683d1415,0x8100693e1415,0x7b00663e1414,0x7d00673f1414,0x6f0060411511,0x69005c411510,0x69005c421510,0x64005842150f,0x5e005442150e,0x59004f43150d,0x53004b43150c,0x4d004643150b,0x3c1603,0x70005d361514,0x380034461008,0x5200474a0f0d,0x58004b4a0f0e,0x5d004e4a0f0f,0x6f00564b0e13,0x7c0059490d16,0x7e0056440c17,0x770050410b16,0x770050400b16,0x71004e3f0b15,0x6200453d0a13,0x6000443c0a13,0x5b00423c0a12,0x5900403b0a12,0x4000303a090e,0x3a002c3a090d,0x3400283a090c,0x22001a3b0809,0x1900143b0808,0xe000a3b0807,0x3b0806]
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
  k < 3762 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3744 : ∀ i : Fin 18, validPacked (3744+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3762) : validPacked i := by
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

def localPhase0 : Phase := ⟨128,32,576,6⟩
def refs0 : Array ℕ := #[0xa000a00090008000800070007000600060005000400030002000200010000,0x140013001200120011001100100010000f000f000e000e000d000c000b000b,0x1e001e001e001d001c001c001b001a00190019001800170017001600160015,0x220022002200220022002200220022002100210020001f001f001f001f001e,0x27002600260025002500250024002400230023002300230022002200220022,0x3100300030002f002f002e002d002d002c002b002a002a0029002800280028,0x3b003b003a003a003900390038003800370037003600350034003300320031,0x470046004500450044004400430042004100400040003f003f003e003d003c,0x5200510050004f004f004e004e004d004c004b004a004a0049004800470047,0x5d005d005c005b005a00590058005800570056005500550054005400530053,0x6600650065006500640064006300620062006100600060005f005e005e005d,0x6e006d006d006d006c006c006c006b006b006a006900690068006800670066,0x730072007200720072007100700070007000700070006f006f006f006e006e,0x7c007b007a0079007900790078007800780077007600750074007300730073,0x86008600850085008400830082008100800080007f007f007e007d007c007c,0x9300920091009100900090008f008e008d008c008b008a0089008800870087,0xa200a100a0009f009e009d009c009b009a0099009800970096009500940093,0xb000af00ae00ad00ac00ac00ab00ab00aa00a900a800a700a600a500a400a3,0xb700b700b700b700b600b600b500b400b400b400b300b300b300b200b100b0,0xbd00bc00bc00bc00bb00bb00bb00bb00ba00ba00b900b900b900b800b800b7,0xc600c500c400c400c400c300c200c100c100c000c000c000bf00bf00be00bd,0xcf00ce00ce00cd00cd00cd00cc00cc00cb00ca00ca00c900c800c800c700c7,0xd900d900d800d800d700d700d600d600d500d400d300d200d100d100d000cf,0x10002000200e1000300e000df00df00de00de00dd00dc00db00da00da,0xe900e900e800e700e700e600e600e500e500e400e300e300e200e200000000,0xf700f600f500f400f300f200f100f000ef00ee00ed00ed00ec00eb00ea00ea,0x1020102010101010100010000ff00fe00fe00fd00fc00fc00fb00fa00f900f8,0x106010601060106010601060106010601060106010501050104010301030102,0x10a010901090108010801080107010601060106010601060106010601060106,0x11401130112011101110110010f010e010e010d010d010c010b010b010a010a,0x11f011f011e011e011d011d011c011c011b011a011901180117011601150114,0x12d012d012c012b012a01290128012701260125012401230122012101200120,0x13701370136013501350134013401330133013201310130012f012f012e012d,0x1430142014101410140013f013e013e013d013c013b013b013a013a01390138,0x14c014c014b014b014a014a014a014901490148014701470146014501440143,0x1550154015401540153015301520152015201510150014f014f014e014e014d,0x15a015901590159015901580157015701570157015601560156015501550155,0x160015f015f015e015e015d015c015c015c015b015b015b015a015a015a015a,0x16d016c016b016a016901680167016601650164016301620161016101600160,0x12d017a012b01790129017801770176017501740173017201710170016f016e,0x185018501840183018201810180017f017e017d017c017c017b017b012e012d,0x19101910190018f018e018e018d018c018b018b018a018a0189018801870186,0x197019701960196019501950195019401940194019301930193019201920191,0x19d019c019c019c019b019b019b019a019a019a019901990198019801980197,0x1a401a301a301a301a201a201a101a101a101a0019f019e019e019e019d019d,0x1ae01ad01ac01ab01ab01aa01a901a901a801a701a701a601a501a501a401a4,0x1b701b701b601b601b501b501b401b401b301b201b101b101b001af01ae01ae,0xe200e201bf01bf01be01bd01bd01bc01bb01ba01ba01b901b801b8]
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

def localPhase1 : Phase := ⟨128,32,582,6⟩
def refs1 : Array ℕ := #[0x1c401c401c300080008000700070006000600050004000401c201c201c101c0,0x1501c801c701c701c601c600100010000f000f000e000e000d000d01c501c5,0x1e001e001e001d01cc01cc01cb01ca01c901c9001800170017001600160015,0x2300230022002200220022002200220022002201ce01cd01cd01cd001f001e,0x1d101d001d001cf01cf01cf0024002400230023002300230023002300230023,0x1d700300030002f002f01d601d501d501d401d301d2002a0029002800280028,0x1de01de01dd01dd01dc00390038003800370037003601db01da01d901d801d7,0x4700460045004501e301e301e201e101e001df0040003f003f003e003d003d,0x52005201ea01e901e901e801e8004d004c004b01e701e701e601e501e401e4,0x1ef01ef005c005b005a005a01ee01ee01ed01ec01eb00550054005400530053,0x6601f401f401f401f301f301f20062006200610060006001f101f001f001ef,0x6e006d006d006d006c006c006c006b006b006a006900690068006800670066,0x730072007200720072007201f501f501f501f501f5006f006f006f006e006e,0x7c01fc01fb01fa01fa01fa01f9007800780077007701f801f701f601f601f6,0x20102010085008500840084020001ff01fe01fe01fd007f007e007d007c007c,0x930092020802080207020702060205008d008c008b008a0204020302020202,0x20f00a100a0009f009e009d009c020e020d020c020b020a0209009500940093,0xb000b00218021702160216021500ab00aa00a900a802140213021202110210,0xb700b700b700b700b600b600b6021a021a021a0219021900b300b200b100b0,0x21f021e021e021e00bb00bb00bb00bb00ba00ba021d021d021d021c021c021b,0xc600c502230223022302220221022000c100c000c000c000bf00bf00bf021f,0xcf00ce00ce00cd00cd00cd02270227022602250225022400c800c800c700c7,0x22c00d900d800d800d700d700d600d600d500d5022b022a02290229022800cf,0x23202310002000200e1000300e000df00df00de00de0230022f022e022d022d,0x2350235023400e700e700e600e600e500e500e400e300e30233023302320232,0x23a02390238023700f300f200f100f000ef00ee00ed00ed00ec00ec02360236,0x23d023d010101010100010000ff00fe00fe00fd00fc00fc00fb00fa023c023b,0x106010601060106010601060106010601060106010501050105023e023e023d,0x10a010901090108010801080107010701070107010701070107010601060106,0x240023f0112011101110110010f010e010e010d010d010c010b010b010a010a,0x11f011f011e011e011d011d011c011c011b011a011901180243024202410240,0x244012d012c012b012a01290128012701260125012401230122012101200120,0x137013701360135013501340134013301330132013101310246024602450244,0x1430142014101410140013f013e013e013d013c013b013b013a013a01390138,0x14c014c014b014b014a014a014a014901490148014701470146014501440143,0x1550154015401540153015301520152015201510150014f014f014e014e014d,0x15a015901590159015901580157015701570157015601560156015501550155,0x160015f015f015e015e015d015c015c015c015b015b015b015a015a015a015a,0x247016c016b016a016901680167016601650164016301620161016101600160,0x12d017a012b01790129017801770176017501740173024c024b024a02490248,0x185018501840183018201810180017f017e017d017c017c017b017b012e012d,0x19101910190018f018e018e018d018c018b018b025102510250024f024e024d,0x254025402530253025201950195019401940194019301930193019201920191,0x19d019c019c019c019b019b019b019a019a019a019901990198019801980254,0x1a401a301a301a301a201a201a101a101a101a001a002560256025602550255,0x1ae01ad01ac01ab01ab01aa01a901a901a90259025902580257025701a401a4,0x1b701b701b601b601b501b501b401b401b301b3025d025d025c025b025a01ae,0x1c0000000e200e201bf01bf01be01bd01bd01bc026102600260025f025e025e]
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

def localPhase2 : Phase := ⟨128,32,588,6⟩
def refs2 : Array ℕ := #[0x1c401c401c302640264026302630262026200050004000401c201c201c101c0,0x1501c801c701c701c601c6026702670266026602650265000d000d01c501c5,0x26d026d026d026c01cc01cc01cb01ca01c901c9026b026a026a026902690268,0x2300230023002300230023002300230022002201ce01cd01cd01cd01cd026d,0x27001d001d001cf01cf01cf026f026f026e026e026e026e0023002300230023,0x1d702760276027502750274027301d501d401d301d201d20272027102710271,0x1de01de01dd01dd01dc01dc0279027902780278027701db01da01d901d801d7,0x1e4027f027e027e027d027d01e201e101e001df01df027c027c027b027a027a,0x285005201ea01e901e901e801e802840283028202810281028001e501e401e4,0x1ef01ef028b028a028902890288028801ed01ec01eb01eb0287028702860286,0x6601f401f401f401f301f301f2028f028f028e028d028d028c01f001f001ef,0x290006d006d006d006c006c006c006b006b006a006900690068006800670066,0x1f60292029202920292029201f501f501f501f501f502910291029102900290,0x29601fc01fb01fa01fa01fa01f901f901f9029502950294029301f601f601f6,0x2010201029c029c029b029b029a029901fe01fe01fd01fd0298029702960296,0x2a502a402a30208020702070206020502a202a102a0029f029e029d02020202,0x20f02ad02ac02ab02aa02a902a8020e020d020c020b020a020902a702a602a5,0x2b302b302180217021602160215021502b202b102b002af02ae021202110210,0x21b021b021b021b02b602b600b6021a021a021a02190219021902b502b402b3,0x21f021e021e021e02b802b802b802b802b702b7021d021d021d021c021c021b,0x2bc02bb022302230223022202210220022002ba02ba02ba02b902b900bf021f,0x2c102c002c002bf02bf00cd02270227022602250225022402be02be02bd02bd,0x22c022c02c402c402c302c302c200d600d500d5022b022a02290229022802c1,0x232023102c902c902c802c702c602c500df00de00de0230022f022e022d022d,0x2350235023402cc02cc02cb02cb02ca02ca00e400e300e30233023302320232,0x23a02390238023702d202d102d002cf02ce02cd00ed00ed00ec00ec02360236,0x23d023d02d602d602d502d502d402d300fe00fd00fc00fc00fb00fa023c023b,0x107010701070106010601060106010601060106010501050105023e023e023d,0x10a010901090108010801080107010701070107010701070107010701070107,0x240023f02db02da02da02d902d802d7010e010d010d010c010b010b010a010a,0x11f011f011e011e011d011d011c011c011b011a011901180243024202410240,0x244024402e002df02de02dd02dc012701260125012401230122012101200120,0x137013701360135013501340134013301330132013101310246024602450244,0x1430142014101410140013f013e013e013d013c013b013b013a013a01390138,0x14c014c014b014b014a014a014a014901490148014701470146014501440143,0x1550154015401540153015301520152015201510150014f014f014e014e014d,0x15a015901590159015901580157015701570157015601560156015501550155,0x160015f015f015e015e015d015c015c015c015b015b015b015a015a015a015a,0x24702e602e502e402e302e202e1016601650164016301620161016101600160,0x12d017a012b01790129017801770176017501740173024c024b024a02490248,0x2eb02eb02ea02e902e802e70180017f017e017d017c017c017b017b012e012d,0x19101910190018f018e018e018d018c018b018b025102510250024f024e024d,0x25402540253025302520252025202ed02ed02ed02ec01930193019201920191,0x25502ef02ef02ef02ee02ee019b019a019a019a019901990198019801980254,0x2f102f002f002f001a201a201a101a101a101a001a002560256025602550255,0x25a02f402f302f202f201aa01a901a901a90259025902580257025702f102f1,0x2f702f702f602f602f502f501b401b401b301b3025d025d025c025b025a025a,0x1c001c002fa02fa02f902f902f801bd01bd01bc026102600260025f025e025e]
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

def localPhase3 : Phase := ⟨128,32,594,6⟩
def refs3 : Array ℕ := #[0x2ff02ff01c302640264026302630262026202fe02fd02fd02fc02fc02fb01c0,0x268030403030303030203020267026702660266026502650301030103000300,0x26d026d026d026c030803080307030603050305026b026a026a026902690268,0x26e026e00230023002300230023002300230023030900250025002501cd026d,0x270030c030c030b030b030b030a026f026e026e026e026e026e026e026e026e,0x31102760276027502750274027302730310030f030e030e030d027102710271,0x318031803170317031603160279027902780278027703150314031303120311,0x320031f031e027e027d027d031d031c031b031a031a0319027c027b027a027a,0x285028503240323032303220322028402830282028102810280032103200320,0x32a032a0329028a028902890288028803280327032603260325032502860286,0x6601f401f401f401f301f301f2028f028f028e028d028d028c032b032b032a,0x290032d032d032d032c032c032c006b006b006a006900690068006800670066,0x33103300330029202920292032f032f032f032f032f032e0291029102900290,0x29603350334033303330333033201f901f90295029502940293033103310331,0x33b033b033a033a029b029b029a029903390339033803380337033602960296,0x2a502a402a302a303400340033f033e033d02a102a0029f029e029d033c033c,0x3490348034702ab02aa02a902a803460345034403430342034102a702a602a5,0x2b302b30350034f034e034e034d034d02b202b102b002af02ae034c034b034a,0x21b021b021b021b02b602b602b603520352035203510351021902b502b402b3,0x35703560356035602b802b802b802b802b702b7035503550355035403540353,0x2bc02bb035b035b035b035a03590358022002ba02ba02ba02b902b902b90357,0x2c102c002c002bf02bf02bf035e035e035d035c035c022402be02be02bd02bd,0x22c022c02c402c402c302c302c202c20362036203610360035f0229022802c1,0x232023102c902c902c802c702c602c502c503660366036503640363022d022d,0x2350235023402cc02cc02cb02cb02ca02ca036a036903690368036803670232,0x23a02390238023702d202d102d002cf02ce02cd036d036d036c036c036b036b,0x23d023d02d602d602d502d502d402d302d3037103700370036f036e023c023b,0x107010701070107010701070107010701070106010501050105023e023e023d,0x10a010901090108010801080107010701070107010701070107010701070107,0x240023f02db02da02da02d902d802d702d703740374037303720372010a010a,0x11f011f011e011e011d011d011c011c011b011a011901180243024202410240,0x244024402e002df02de02dd02dc037a03790378037703760375012101200120,0x137013701360135013501340134013301330132013101310246024602450244,0x1430142014101410140013f013e013e013d013c013b013b013a013a01390138,0x14c014c014b014b014a014a014a014901490148014701470146014501440143,0x1550154015401540153015301520152015201510150014f014f014e014e014d,0x15a015901590159015901580157015701570157015601560156015501550155,0x160015f015f015e015e015d015c015c015c015b015b015b015a015a015a015a,0x24702e602e502e402e302e202e10380037f037e037d037c037b016101600160,0x12d017a012b01790129017801770176017501740173024c024b024a02490248,0x2eb02eb02ea02e902e802e7038503840383038203810381017b017b012e012d,0x38601910190018f018e018e018d018c018b018b025102510250024f024e024d,0x25402540253025302520252025202ed02ed02ed02ec02ec02ec038703870386,0x25502ef02ef02ef02ee02ee02ee038903890389038803880198019801980254,0x2f102f002f002f0038c038c038b038b038b038a01a002560256025602550255,0x25a02f402f302f202f2038f038e038e038e038d038d02580257025702f102f1,0x2f702f702f602f602f502f5039203920391039103900390025c025b025a025a,0x1c001c002fa02fa02f902f902f8039603960395039403930393025f025e025e]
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

def localPhase4 : Phase := ⟨128,32,600,12⟩
def refs4 : Array ℕ := #[0x39f039f039e039d039d039c039c039b039b039a039903990398039802fb0397,0x3a803a703a603a603a503a503a403a403a303a303a203a203a103a103a003a0,0x270027002703b003af03af03ae03ad03ac03ac03ab03aa03aa03a903a903a8,0x3b203b203b2026e026e026e026e026e026e026e03b101cf01cf01cf00250027,0x3b703b603b603b503b503b503b403b403b303b203b203b203b203b203b203b2,0x3c203c103c103c003bf03be03bd03bd03bc03bb03ba03ba03b903b803b803b8,0x3cc03cc03cb03cb03ca03ca03c903c903c803c803c703c603c503c403c303c2,0x3d803d703d6031e03d503d503d403d303d203d103d103d003d003cf03ce03cd,0x3e203e203e103e003e003df03df03de03dd03dc03db03db03da03d903d803d8,0x32a032a032903eb03ea03ea03e903e903e803e703e603e603e503e503e403e3,0x6601f401f401f401f301f301f2028f028f028e028d028d028c032b032b032a,0x3f103f0032d032d032c032c032c03ef03ef03ee03ed03ed03ec006800670066,0x3310330033003300330033003f203f203f2032f032f032e032e032e03f103f1,0x3f703c103f603c00333033303320332033203f503f503f403f3033103310331,0x33b033b033a033a03fa03fa03f903f803390339033803380337033603f703f7,0x4030402040102a303400340033f033e033d040003ff03fe03fd03fc03fb033c,0x34903480347040b040a04090408040704060344034303420341040504040403,0x41204120350034f034e034e034d034d04110410040f040e040d040c034b034a,0x3530353035303530415041502b6035203520352035103510351041404130412,0x357035603560356041704170417041704160416035503550355035403540353,0x2bc02bb035b035b035b035a0359035803580419041904190418041802b90357,0x41e041d041d02bf02bf02bf035e035e035d035c035c041c041b041b041a02bd,0x42104210420042002c302c302c202c20362036203610360035f035f041f041e,0x367042504240424042302c702c602c502c50366036603650364036304220422,0x4270427042602cc02cc02cb02cb02ca02ca036a036903690368036803670367,0x42802390238023702d202d102d002cf02ce02cd036d036d036c036c036b036b,0x23d023d02d602d602d502d502d402d302d3037103700370036f036e042a0429,0x107010701070107010701070107010701070107010801050105023e023e023d,0x42b010901090108010801080107010701070107010701070107010701070107,0x240023f02db02da02da02d902d802d702d703740374037303720372042b042b,0x11f011f011e011e011d011d011c011c011b011a011901180243024202410240,0x244024402e002df02de02dd02dc012701260125012401230122012101200120,0x137013701360135013501340134013301330132013101310246024602450244,0x1430142014101410140013f013e013e013d013c013b013b013a013a01390138,0x14c014c014b014b014a014a014a014901490148014701470146014501440143,0x1550154015401540153015301520152015201510150014f014f014e014e014d,0x42d042c042c042c042c01580157015701570157015601560156015501550155,0x42f02db02db02da02da02d902d802d802d8042e042e042e042d042d042d042d,0x24702e602e502e402e302e202e10380037f037e037d037c037b037b042f042f,0x43a0439043804370436043504340433043204310430024c024b024a02490248,0x43d02eb02ea02e902e802e7038503840383038203810381043c043c043b043a,0x3860386044804470446044604450444044304430442044204410440043f043e,0x44d044d044c044c044b044b044b044a044a044a044902ec02ec038703870386,0x452045104510451045004500450044f044f038903880388044e044e044e044d,0x457045604560456045504550454038b038b038a038a04530453045304520452,0x45f045e045d045c045c045b045a045a038e038d038d04590458045804570457,0x4660466046504650464046404630463046203910390039004610460045f045f,0x3970397046f046f046e046e046d046c046c046b046a04690469046804670467]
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

def localPhase5 : Phase := ⟨160,32,576,6⟩
def refs5 : Array ℕ := #[0x476047604750474000804730007047200060471000400030470000200010000,0x47e0014047d0012047c0011047b0010047a000f0479000e0478000c0477000b,0x481001e001e001e001c001c001c001a001a001a00180018001804800480047f,0x2200220022002200220022002200220021002100200020001f001f001f0481,0x3b0048304830026002600260482002400240024002400240022002200220022,0x32048b048a04890488048704860486002d04850485002b0484002900290029,0x496049604950495049404940493049204910490048f048e048d0034048c0032,0x47004600450045049a049a004300420042004000400499003f04980497003c,0x4a0049f049e049d049d049c049c004c004c004b004a049b0048004800470047,0x4ac04ac04ab04aa04a904a804a704a604a504a504a404a404a304a204a104a1,0x4b704b604b604b504b404b304b304b204b104b104b004b004af04ae04ae04ad,0x7000700070006f006f006f006e006e006e006d04bb04ba04ba04b904b904b8,0x4c004bf04bf04bf04bf04be04bd04bd04bd04bd04bd04bc04bc04bc04bc04bc,0x4c7007a04c604c504c504c504c404c304c304c204c104c104c004c004c004c0,0x86008600850085008400830081008104c904c9007f04c8007d007d04c704c7,0x9300920091009100900090008f008e008d008c008b008a0089008800870087,0xa100a100a0009f009e009d009c009b009a0099009800970096009500940093,0x4cf04ce04cd04cd04cc04cc04cb04cb00a904ca021400a700a500a500a300a3,0x4d504d504d504d504d404d404d304d204d204d204d104d104d104d004d004cf,0x4d904d804d804d800be00be00be00bd00bd00bd04d704d604d604d604d604d5,0x4e104e004df04df04de04de04dd04dc04dc04db04db04db00c200c204da04d9,0x4eb04ea04ea04e904e804e804e704e604e604e504e404e404e304e204e204e2,0x4f404f404f304f304f204f204f104f104f004ef04ee04ee04ed04ed04ec04ec,0x1000200020003000300e000df04f804f704f700dc00dc04f604f504f5,0x4fe00e904fd04fc04fc04fb00e604fa00e504f900e300e300e200e200000000,0xf800f7050500f5050400f3050300f100ef00ef050205020501050004ff00ea,0x1020102010101010100010000ff00fe00fe00fd00fc00fc00fb00fa00f900f8,0x106010601060106010601060106010601060106010501050104010301030102,0x10a010901090108010801080107010601060106010601060106010601060106,0x115050a050a0509050901110508010f010f05070507050705060506010b010b,0x51205120511051105100510050f050f050e050e050d050d050c050c050b050b,0x12d012d012c012b012a012a0128012701270125012505150123051405130513,0x51b051a0519051805180517051705160516013201310130012f012f012e012d,0x524052405230523052205220521052105200520051f051e051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x157015701560156015601550155015501540154052e052e052e052d052d052c,0x5320531053105310531053105300530053005300530052f052f052f052f0157,0x538015f0537015d015d05360535053505350534053305330532053205320532,0x16d016c016b016a016901680167016601650164016301620161053901600538,0x12d017a012b01790129017801770176017501740173017201710170016f016e,0x185053a01840182018201810180017f017e017d017c017c017b017b012e012d,0x5400540053f053f053e053e018c053d053c053c018a053b0188018801860186,0x546054605460545054405440544054305430543054205420542054105410540,0x19f019f019f019e019e019e019d019d019d019d054805480548054805470546,0x550054f054f054e054e054e054d054d054d054c054b054a054a054a05490549,0x55a055905590558055705570556055505540553055305520551055105500550,0x56305620561056105600560055f055f055e055d055c055c055b055b055a055a,0xe200e201bf056801be01bd0567026101bb05660566056505640564]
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

def localPhase6 : Phase := ⟨160,32,582,6⟩
def refs6 : Array ℕ := #[0x56b056b056a047400080473000704720006047100040004056901c201c101c0,0x47f0015056e01c7056d01c6047b0010047a000f0479000e0478000d056c01c5,0x481001e001e001e01cc01cc01cc01ca01ca01ca00180018001804800480047f,0x2300230022002200220022002200220022002201ce01ce01cd01cd001f0481,0x28056f056f01d001d001d00482002400240024002400240023002300230023,0x1d8048b048a0489048804880571057101d505700570002b0484002900290029,0x576057605750575057404940493049204910490048f0036057301da057201d8,0x470046004500450577057701e201e101e101df00400499003f04980497003d,0x4a004a0057b057a057a05790579004c004c004b01e7057801e501e501e401e4,0x580058004ab04aa04a904a9057f057e057d057d057c04a404a304a204a104a1,0x4b704b704b7058505840583058304b204b104b104b004b004b0058205820581,0x7000700070006f006f006f006e006e006e006d04bb04ba04ba04b904b904b8,0x4c004bf04bf04bf04bf04bf0586058605860586058604bc04bc04bc04bc04bc,0x4c701fb058a058905890589058804c304c304c204c204c20587058705870587,0x2010201008500850084008401ff01ff058b058b01fd04c8007d007d04c704c7,0x930092020802080207020702060205008d008c008b008a0204020302020202,0x2ad00a100a0009f009e009d009c020e020d020c020b020a0209009500940093,0x4cf04cf058e058e058d058d058c04cb00a904ca021402140212021202100210,0x4d504d504d504d504d404d404d4059005900590058f058f04d104d004d004cf,0xc100c000c000c000be00be00be00bd00bd00bd059305920592059205920591,0x4e104e005970597059605960595059404dc04db04db04db00c200c200c200c1,0x4eb04ea04ea04e904e804e8059b059a059a05990598059804e304e204e204e2,0x59f04f404f304f304f204f204f104f104f004f0059e059e059d059d059c04ec,0x2320231000200020003000300e000df04f804f704f7022f022f05a105a005a0,0x5a3023505a204fc04fc04fb00e604fa00e504f900e300e30233023302320232,0x23b023a05a50238050400f3050300f100ef00ef050205020501050105a40236,0x23d023d010101010100010000ff00fe00fe00fd00fc00fc00fb00fa023c023b,0x106010601060106010601060106010601060106010501050105023e023e023d,0x10a010901090108010801080107010701070107010701070107010601060106,0x24105a6050a0509050901110508010f010f05070507050705060506010b010b,0x51205120511051105100510050f050f050e050e050d050d05a805a805a705a7,0x244012d012c012b012a012a0128012701270125012505150123051405130513,0x51b051a05190518051805170517051605160132013101310246024602450244,0x524052405230523052205220521052105200520051f051e051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x157015701560156015601550155015501540154052e052e052e052d052d052c,0x5320531053105310531053105300530053005300530052f052f052f052f0157,0x538015f0537015d015d05360535053505350534053305330532053205320532,0x247016c016b016a016901680167016601650164016301620161053901600538,0x12d017a012b01790129017801770176017501740173024c024b024a02490248,0x185053a01840182018201810180017f017e017d017c017c017b017b012e012d,0x5400540053f053f053e053e018c053d053c053c025105a9024f024f024d024d,0x5ac05ac05ac05ab05aa05440544054305430543054205420542054105410540,0x19f019f019f019e019e019e019d019d019d019d0548054805480548054705ac,0x550054f054f054e054e054e054d054d054d054c054c05ad05ad05ad01a101a1,0x55a0559055905580557055705560555055505b005b005af05ae05ae05500550,0x56305620561056105600560055f055f055e055e05b305b305b205b205b1055a,0x1c0000000e200e201bf056801be01bd05670261026105b605b605b505b405b4]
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

def localPhase7 : Phase := ⟨160,32,588,6⟩
def refs7 : Array ℕ := #[0x56b056b056a05b9026405b8026305b70262047100040004056901c201c101c0,0x47f0015056e01c7056d01c605bc026705bb026605ba02650478000d056c01c5,0x5bf026d026d026d01cc01cc01cc01ca01ca01ca026b026b026b05be05be05bd,0x2300230023002300230023002300230022002201ce01ce01cd01cd01cd05bf,0x271056f056f01d001d001d005c0026f026f026f026f026f0023002300230023,0x1d805c605c505c405c305c305c2057101d50570057001d305c1027202720272,0x5760576057505750574057405cb05ca05c905c805c70036057301da057201d8,0x1e4027f027e027e05cf05cf01e201e101e101df01df05ce027c05cd05cc027a,0x5d104a0057b057a057a05790579028302830282028105d0032101e501e401e4,0x580058005d905d805d705d705d605d5057d057d057c057c05d405d305d205d2,0x4b704b704b7058505840583058305dc05db05db05da05da05da058205820581,0x1f500700070006f006f006f006e006e006e006d04bb04ba04ba04b904b904b8,0x58705de05de05de05de05de0586058605860586058605dd05dd05dd05dd05dd,0x5e201fb058a058905890589058805e105e105e005e005e005df058705870587,0x2010201029c029c029b029b02990299058b058b01fd05e30297029705e205e2,0x2a502a402a30208020702070206020502a202a102a0029f029e029d02020202,0x2ad02ad02ac02ab02aa02a902a8020e020d020c020b020a020902a702a602a5,0x5e505e5058e058e058d058d058c058c02b105e402af02af034c021202100210,0x59105910591059105e705e704d4059005900590058f058f058f05e605e605e5,0xc100c000c000c000bf00bf00bf021f021f021f059305920592059205920591,0x5ea05e9059705970596059605950594059405e805e805e80221022100c200c1,0x5f005ef05ef05ee05ed04e8059b059a059a05990598059805ec05eb05eb05eb,0x59f059f05f305f305f205f205f104f104f004f0059e059e059d059d059c059c,0x232023102c902c902c702c702c602c504f804f704f7022f022f05a105a005a0,0x5a3023505a205f605f605f502cb05f402ca04f900e300e30233023302320232,0x23b023a05a5023805f802d205f702d002ce02ce050205020501050105a40236,0x23d023d02d602d602d502d502d402d300fe00fd00fc00fc00fb00fa023c023b,0x107010701070106010601060106010601060106010501050105023e023e023d,0x10a010901090108010801080107010701070107010701070107010701070107,0x24105a605a605fa05fa02da05f902d8010f05070507050705060506010b010b,0x51205120511051105100510050f050f050e050e050d050d05a805a805a705a7,0x244024402e002df02de02de02dc012701270125012505150123051405130513,0x51b051a05190518051805170517051605160132013101310246024602450244,0x524052405230523052205220521052105200520051f051e051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x157015701560156015601550155015501540154052e052e052e052d052d052c,0x5320531053105310531053105300530053005300530052f052f052f052f0157,0x538015f0537015d015d05360535053505350534053305330532053205320532,0x24702e602e502e402e302e202e1016601650164016301620161053901600538,0x12d017a012b01790129017801770176017501740173024c024b024a02490248,0x2eb05fb02ea02e802e802e70180017f017e017d017c017c017b017b012e012d,0x5400540053f053f053e053e018c053d053c053c025105a9024f024f024d024d,0x5ac05ac05ac05ab05aa05aa05aa05fd05fd05fd05fc05420542054105410540,0x1a001a001a0025602560256019d019d019d019d0548054805480548054705ac,0x60005ff05ff05fe054e054e054d054d054d054c054c05ad05ad05ad01a101a1,0x5b10603060306020601055705560555055505b005b005af05ae05ae06000600,0x60706060605060506040604055f055f055e055e05b305b305b205b205b105b1,0x1c001c002fa02fa02f9060802f801bd05670261026105b605b605b505b405b4]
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

def localPhase8 : Phase := ⟨160,32,594,6⟩
def refs8 : Array ℕ := #[0x60b060b056a05b9026405b8026305b70262060a02fd02fd060902fc02fb01c0,0x5bd0268060f0303060e030205bc026705bb026605ba0265060d0301060c0300,0x5bf026d026d026d030803080308030603060306026b026b026b05be05be05bd,0x26e026e00230023002300230023002300230023030903090025002501cd05bf,0x27106110611030c030c030c0610026f026f026f026f026f026e026e026e026e,0x31205c605c505c405c305c305c205c2027306130613030f0612027202720272,0x6180618061706170616061605cb05ca05c905c805c702770615031406140312,0x320031f031e027e05cf05cf031d031c031c031a031a0619027c05cd05cc027a,0x5d105d1061c061b061b061a061a028302830282028105d00321032103200320,0x6220622062105d805d705d705d605d506200620061f061f061e061d05d205d2,0x4b704b704b7058505840583058305dc05db05db05da05da05da062406240623,0x1f501f501f50291029102910290006e006e006d04bb04ba04ba04b904b904b8,0x5df0627062705de05de05de06260626062606260626062505dd05dd05dd05dd,0x5e20334062a062906290629062805e105e105e005e005e005df05df05df05df,0x33b033b033a033a029b029b02990299062c062c0338062b0336033605e205e2,0x2a502a402a302a303400340033f033e033d02a102a0029f029e029d033c033c,0x3480348034702ab02aa02a902a803460345034403430342034102a702a602a5,0x5e505e5062f062f062e062e062d062d02b105e402af02af034c034c034a034a,0x59105910591059105e705e705e706310631063106300630058f05e605e605e5,0x22002ba02ba02ba00bf00bf00bf021f021f021f063406330633063306330632,0x5ea05e9063806380637063706360635059405e805e805e80221022102210220,0x5f005ef05ef05ee05ed05ed063c063b063b063a0639059805ec05eb05eb05eb,0x59f059f05f305f305f205f205f105f1063f063f063e063e063d059d059c059c,0x232023102c902c902c702c702c602c506420641064103640364064005a005a0,0x5a3023505a205f605f605f502cb05f402ca0643036903690368036803670232,0x23b023a05a5023805f802d205f702d002ce02ce06460646064506450644036b,0x23d023d02d602d602d502d502d402d302d3037103700370036f036e023c023b,0x107010701070107010701070107010701070106010501050105023e023e023d,0x10a010901090108010801080107010701070107010701070107010701070107,0x24105a605a605fa05fa02da05f902d802d806480648064806470647010b010b,0x51205120511051105100510050f050f050e050e050d050d05a805a805a705a7,0x244024402e002df02de02de02dc037a037a0378037806490376051405130513,0x51b051a05190518051805170517051605160132013101310246024602450244,0x524052405230523052205220521052105200520051f051e051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x157015701560156015601550155015501540154052e052e052e052d052d052c,0x5320531053105310531053105300530053005300530052f052f052f052f0157,0x538015f0537015d015d05360535053505350534053305330532053205320532,0x24702e602e502e402e302e202e10380037f037e037d037c037b053901600538,0x12d017a012b01790129017801770176017501740173024c024b024a02490248,0x2eb05fb02ea02e802e802e7038503840383038203810381017b017b012e012d,0x64a0540053f053f053e053e018c053d053c053c025105a9024f024f024d024d,0x5ac05ac05ac05ab05aa05aa05aa05fd05fd05fd05fc05fc05fc064b064b064a,0x1a001a001a00256025602560255025502550255064c064c05480548054705ac,0x60005ff05ff05fe05fe05fe064e064e064e064d054c05ad05ad05ad01a101a1,0x5b106030603060206010601065106500650064f064f05af05ae05ae06000600,0x6070606060506050604060406540654065306530652065205b205b205b105b1,0x1c001c002fa02fa02f9060802f803960656039403940655065505b505b405b4]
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

def localPhase9 : Phase := ⟨160,32,600,12⟩
def refs9 : Array ℕ := #[0x65d065d065c065b039d065a039c0659039b0658039903990657039802fb0397,0x66503a8066403a6066303a5066203a4066103a3066003a2065f03a1065e03a0,0x66700270027002703af03af03af03ad03ad03ad03ab03ab03ab066606660665,0x3b203b203b2026e026e026e026e026e026e026e03b103b101cf01cf00250667,0x3b80669066903b603b603b6066803b403b4030a030a030a03b203b203b203b2,0x3c30670066f066e066d066d066c066c03bd066b066b03bb066a030d030d030d,0x67a067a06790679067806780677067606750674067303c7067203c5067103c3,0x3d803d703d6031e067e067e03d403d303d303d103d1067d03d0067c067b03cd,0x68306830682068106810680068003dd03dd03dc03db067f03d903d903d803d8,0x62206220621068d068c068c068b068a06890689068806880687068606850684,0x4b704b704b7058505840583058305dc05db05db05da05da05da062406240623,0x32f032f01f5029102910291029002900290032d068f068e068e04b904b904b8,0x5df062706270627062706270690069006900626062606250625062506250625,0x69603f60695069406290629062806930693069206920692069105df05df05df,0x33b033b033a033a03fa03fa03f803f8062c062c0338062b0336033606960696,0x4030402040102a303400340033f033e033d040003ff03fe03fd03fc03fb033c,0x34803480347040b040a04090408040704060344034303420341040504040403,0x6980698062f062f062e062e062d062d04100697040e040e040c040c034a034a,0x632063206320632069a069a05e7063106310631063006300630069906990698,0x22002ba02ba02ba02b902b902b9035703570357063406330633063306330632,0x5ea05e90638063806370637063606350635069b069b069b0359035902210220,0x69f069e069e05ee05ed05ed063c063b063b063a06390639069d069c069c05eb,0x6a206a206a106a105f205f205f105f1063f063f063e063e063d063d06a006a0,0x36704250424042406a402c702c602c506420641064103640364064006a306a3,0x6a6042706a505f605f605f502cb05f402ca0643036903690368036803670367,0x429023a05a5023805f802d205f702d002ce02ce06460646064506450644036b,0x23d023d02d602d602d502d502d402d302d3037103700370036f036e042a0429,0x107010701070107010701070107010701070107010801050105023e023e023d,0x42b010901090108010801080107010701070107010701070107010701070107,0x24105a605a605fa05fa02da05f902d802d80648064806480647064703720372,0x51205120511051105100510050f050f050e050e050d050d05a805a805a705a7,0x244024402e002df02de02de02dc012701270125012505150123051405130513,0x51b051a05190518051805170517051605160132013101310246024602450244,0x524052405230523052205220521052105200520051f051e051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x157015701560156015601550155015501540154052e052e052e052d052d052c,0x64706a706a706a706a7053105300530053005300530052f052f052f052f0157,0x6aa02db06a902d902d906a802d702d702d70648037403740647064706470647,0x24702e602e502e402e302e202e10380037f037e037d037c037b06ab042f06aa,0x43a0439043804370436043504340433043204310430024c024b024a02490248,0x43d05fb02ea02e802e802e7038503840383038203810381043c043c043b043a,0x64a064a06b006b006af06af044406ae06ad06ad044206ac04400440043e043e,0x6b506b506b506b406b306b306b306b206b206b206b105fc05fc064b064b064a,0x38a038a038a0453045304530452045204520255064c064c064c064c06b606b5,0x6bb06ba06ba06b906b906b906b8064e064e064d064d06b706b706b7038b038b,0x6c306c206c206c106c006c006bf06be0650064f064f06bd06bc06bc06bb06bb,0x6ca06c906c806c806c706c706c606c606c506530652065206c406c406c306c3,0x3970397046f046f046e06cf046d046c06ce046a046a06cd06cd06cc06cb06cb]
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

def localPhase10 : Phase := ⟨128,64,612,12⟩
def refs10 : Array ℕ := #[0x6da06da06d906d806d706d606d606d506d506d406d306d306d206d206d106d0,0x6e706e706e606e606e506e406e306e206e106e006df06de06dd06dc06db06db,0x28002800290029002a002a002b002c002c002d06ec06eb06eb06ea06e906e8,0x3b403b403b403b403b4030a030a030a06100610030c030c030c030c06110028,0x3b906f006f006ef06ef06ef06ee06ed06ed066806680668066803b403b403b4,0x6fa06f906f906f8066e06f706f606f506f506f406f306f306f206f106f106f1,0x7060706070507050704070307020701070006ff06fe06fd06fc06fc06fb06fb,0x7110710070f070f070e070e070d070c070c070b070a0709070907080707067b,0x71c071c071b071a071a07190719071807170716071507140713071207110711,0x32a032a032903eb03ea03ea03e903e903e803e703e603e603e503e503e403e4,0x71e00650065071d00640064006300620062028e028d028d028c032b032b032a,0x7260726072607250725072407230723072307220721072107200720071f071e,0x72c072b072b072a072a072a0729072907290728072807280728072707270727,0x72f072e072e066d06f706f706f506f506f506f406f406f4072d072d072d072d,0x73a073907380737073607360735073507340733073207310730073003110311,0x7460745074407440743074207410740073f073e073e073d073d073c073b03fb,0x75507540753075207510750074f074e074d074c074b074a0749074807470746,0x76307620761076107600760075f075e075d075c075b075a0759075807570756,0x76b076a076a076a076907690768076707670767076607650765076407640763,0x771077007700770076f076f076f076e076e076e076d076c076c076c076c076b,0x778077707760776077607750774077307730772077204190418041804180771,0x41e041d041d045c045c045c06be06be06bf077c077c077b077a07790779041a,0x78504210420042007840784078307830782078207810780077f077f077e077d,0x367042504240424042306a4078c078b078b078a078a07890788078707860786,0x6a6042706a50794079407930793079207910790078f078f078e078e078d0367,0x4290428079f079e079d079c079b079a07990798079707960795064506440644,0x10a010a010b010b010c010c010d02d302d3037103700370036f036e042a0429,0x10701070107010701070107010701070107010701080108010801090109010a,0x42b07a207a207a107a107a107a007a007a007a007a007a007a0010701070107,0x42f023f02db02d902d906a802d707a307a303740373037303720372042b042b,0x7a707a707a6011e011d07a5011c07a4011b011a011801180242024202400240,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0x51b051a05190518051805170517051605160132013101310246024602450244,0x52405240523052307aa05220521052105200520051f051f051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x7ac01570157015601560156015501550155015407ab052e052e052d052d052c,0x64706a706a706a706a706a707af07af07af07ae07ae07ae07ae07ad07ad07ad,0x6aa02db06a902d906a806a802d707a307a30374037403740647064706470372,0x7b607b507b407b307b207b107b00380037f037e037d037c037b06ab042f06aa,0x43a043904380437043604350434043304320431043007bb07ba07b907b807b7,0x7c507c507c407c307c307c207c207c107c107c007bf07be07bd07bc043b043a,0x7ca07ca07c907c907c807c807c706ae06ad06ad06ac06ac044007c6043e043e,0x7cf07cf07cf07cf07ce07cd06b306b206b206b206b106b106b107cc07cb07ca,0x45407d107d1038a04530453045304520452045207d007d007d007d007d007cf,0x7d607d507d507d406b906b906b806b806b807d307d307d207d207d204540454,0x7dc07db07db07da07da06c006bf06be06be07d907d907d807d707d707d607d6,0x7e307e307e207e207e107e107e007e007df06c507de07de07dd07dd07dc07dc,0x6d006d007ea07ea07e907e907e807e707e707e6046a06cd06cd07e507e407e4]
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

def localPhase11 : Phase := ⟨128,64,624,12⟩
def refs11 : Array ℕ := #[0x7f507f507f407f307f207f107f107f007f007ef07ee07ee07ed07ed07ec07eb,0x802080208010801080007ff07fe07fd07fc07fb07fa07f907f807f707f607f6,0x3b802710272027201d201d201d301d401d401d501d608060806080508040803,0x807080708070807080703b403b403b40668066803b603b603b603b6066903b8,0x80c080b080b080a080a080a08090808080808080808080806ed080708070807,0x81108100810080f080f080e080d0332033203f503f403f403f3069106910691,0x81c081c081b081b081a08190818081708160815081406fe0813081308120812,0x8270826082508250824082408230822082208210820081f081f081e081d081d,0x71c071c071b071a071a07190719071807170716071507150829082808270827,0x1ef01ef028b028a028903ea03e903e903e803e703e603e603e503e503e403e4,0x830082f082f082e082d082d082c082b082b082a0060006001f101f001f001ef,0x837083708370836083607250835083508350834083308330832083208310830,0x72d083d083d083c083c083c083b083b083b083a083a083a0839083808380838,0x8400276027605c305c305c305c2066c066c083f083f083f083e083e083e083e,0x84a084908480847084608460845084508440843084207320841084101d701d7,0x85608550854085408530853085208510850084f084f084e084e084d084c084b,0x86508640863086208610860085f085e085d085c085b085a0859085808570856,0x87308720871087108700870086f086e086d086c086b086a0869086808670866,0x87a087908790879087808780769087708770877087608750875087408740873,0x87f087e087e087e087d087d087d076e076e076e087c087b087b087b087b087a,0x88708860885088508850884088308820882088108810772088008800880087f,0x77d088a088a02f202f202f2065006500651088908890888077a077907790779,0x78507850891089108900890088f088f088e088e088d088c088b077f077e077d,0x78d089808970897089608950894089308930892089207890788078707860786,0x89f089e089d089c089c089b089b089a08990790078f078f078e078e078d078d,0x8a308a208a1079e079d079c079b079a07990798079707960795079508a008a0,0x10a010a010b010b010c010c010d08a608a6010e08a508a5011008a4011208a3,0x7a007a007a007a007a007a007a007a007a0010701080108010801090109010a,0x42b07a207a207a107a107a107a007a007a007a007a007a007a007a007a007a0,0x42f023f02db02d902d906a802d707a307a303740373037303720372042b042b,0x7a707a707a607a608af08ae08ad08ac08ab08aa08a908a908a808a808a70240,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0x51b051a05190518051805170517051605160132013101310246024602450244,0x52405240523052307aa05220521052105200520051f051f051d051d051c051c,0x52c052c052b052b052a052a0529052805270527052605260526052505250524,0x7ac07ac07ac08b408b408b408b308b308b308b208b108b008b0052d052d052c,0x64706a706a706a706a706a707af07af07af07ae07ae07ae07ae07ad07ad07ad,0x8a3011208a402d906a806a802d707a307a30374037403740647064706470372,0x7b607b507b407b307b207b107b008ba08b908b808b708b608b508a108a208a3,0x8c208c108c008bf08be08bd08bc089a08bb0431043007bb07ba07b907b807b7,0x8c608c608c507c307c307c207c207c107c107c007bf07be07bd08c408c308c2,0x8cc07ca07c907c907c807c807c707c708cb08cb08ca08ca08c908c808c708c7,0x7cf07cf07cf07cf07ce07ce08d108d008d008d008cf08cf08cf08ce08cd08cc,0x45407d107d107d108d408d408d408d308d308d308d208d208d208d208d207cf,0x8d907d507d507d407d407d408d808d808d808d708d708d608d608d608d508d5,0x8dd08dc08dc08db08db07da035d035e035e08da08da0639069d069d08d908d9,0x8e208e208e108e108e008e007e007e007df07df08df08df08de08de08dd08dd,0x7eb07eb08ea08ea08e908e908e808e708e708e607e608e508e508e408e308e3]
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

def localPhase12 : Phase := ⟨128,64,636,12⟩
def refs12 : Array ℕ := #[0x8f508f508f408f308f208f108f108f008f008ef08ee08ee08ed08ed08ec08eb,0x3100310033003308420035084408fd08fc08fb08fa08f908f808f708f608f6,0x90003b8030d030d030e030e030f03100310027302740275027508ff003008fe,0x902090209020902090209020902090206ed06ed090109010901090106ef0900,0x907090609060905090509050904090309030903090309030808090209020902,0x90c090b090b090a090a0909090801f901f9029502940294029305df05df05df,0x918091809170916091509140913091209110910090f090f090e090e090d090d,0x827082608250825082408240823091e091e091d091c091b091b091a09190919,0x3e2071c071b071a071a07190719071807170716071507150829082808270827,0x5d005d005c005b005a005a0288028803280327032603260325032503e303e3,0x92709260926092509240924092309220922092109200920091f005e005e005d,0x92f092f092f092e092e092e092d092d092c092b092a092a0929092909280927,0x93509340934093309330933093209320932093109310931083a093009300930,0x8fe00300030048804880488057105c205c20936093609360935093509350935,0x940093f093e093d093c093c093b093b093a0939080008000938093700310031,0x8eb08ec094a094a094909490948094709460945094509440944094309420941,0x959095809570956095509540953095209510950094f094e094d094c094b08eb,0x967096609650965096409640963096209610960095f095e095d095c095b095a,0x96d096c096c0879087808780878096b096b096b096a09690969096809680967,0x973097209720972097109710971097009700970096f096e096e096e096e096d,0x97a097909780978097809770976097508820881088108810974097409740973,0x97e097d097d01ab01ab01ab055505550556088908890888097c097b097b097b,0x983098309820982098109810980088f088e088e088d088c088b088b097f097e,0x8c208c308c408c4098808950894089308930892089209870986098509840984,0x89f089e089d089c089c089b089b089a0899098908be08be08c008c008c208c2,0x8a308a208a108b508b608b708b808b908ba07b007b107b207b407b407b608a0,0x42b042b037203720373010c010d08a608a6010e08a508a5011008a4011208a3,0x7a007a007a007a007a007a007a007a007a007a007a107a107a107a207a2042b,0x42b07a207a207a107a107a107a007a007a007a007a007a007a007a007a007a0,0x160098c015f015d015d05360535098b098b0533098a037303720372042b042b,0x7a707a707a607a608af08ae08ad08ac08ab08aa08a908a908a808a808a708a7,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0x51b051a05190518051805170517051605160132013101310246024602450244,0x52405240523052307aa05220521052105200520051f051f051d051d051c051c,0x99209920991099109900990098f098e098d0527052605260526052505250524,0x7ac07ac07ac08b408b408b408b308b308b308b208b108b008b0099309930992,0x64706a706a706a706a706a707af07af07af07ae07ae07ae07ae07ad07ad07ad,0x8a3011208a4011008a508a5010e08a608a6010d010d010d0506050605060372,0x8a0099507950994079607b107b008ba08b908b808b708b608b508a108a208a3,0x8c208c108c008bf08be08bd08bc089a08bb089b0999089c09980997089f0996,0x8c608c608c5099f099f099e099e099d099d099c099b0895099a0897089808c2,0x8cc08cc09a509a509a409a409a309a309a209a209a109a109a008c808c708c7,0x9aa09aa09aa09aa09a909a909a809a709a709a709a608cf08cf08ce08cd08cc,0x8d509ae09ae09ae09ad09ad09ad09ac09ac09ac09ab09ab08d208d208d209aa,0x9b409b309b309b209b209b209b109b109b109b009b009af09af08d608d508d5,0x9b709b608dc08db08db08db02260227022709b509b5059805ec05ec09b409b4,0x9be09be09bd09bd09bc09bc09bb09bb09ba09ba09b909b909b809b809b709b7,0x8eb08eb094c094c094e094e09c409c309c309c208e609c109c109c009bf09bf]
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

def localPhase13 : Phase := ⟨128,64,648,12⟩
def refs13 : Array ℕ := #[0x9cd09cd09cc09cb09ca09c909c909c809c809c709c609c609c509c508550856,0x1d701d701d901d9073201db0734003709d409d309d209d109d009cf09ce09ce,0x9d609d6080c080c03ba03ba03bb03bc03bc03bd03be03bf03bf09d502760840,0x9d809d809d809d809d809d809d809d80808080809d709d709d709d7080a09d6,0x9de09dd09dd09dc09dc09dc09db09da09da09da09da09da09da09d909d909d8,0x9e409e309e309e209e209e109e009df09df007601f801f801f7058705870587,0x91809180917091709ee09ed09ec09eb09ea09e909e809e809e709e709e609e5,0x827082608250825082408240823091e091e091d091c091b091b091a09190919,0x285028503e103e003e003df03df03de03dd03dc071407140713082808270827,0x9f109f109f009ef0059005900580058005701ec01eb01eb0287028702860286,0x9fb09fa09fa09f909f809f809f709f609f609f509f409f409f309f209f209f1,0xa020a020a020a010a010a010a000a00092d09ff09fe09fe09fd09fd09fc09fb,0xa090a080a080a070a070a070a060a060a060a050a050a050a050a040a040a03,0x803080408040487048704870486048604860a0a0a0a0a0a0a090a090a090a09,0xa120a110a100a0f0a0e0a0e0a0d0a0d07fe0a0c06e506e50a0b0a0b08020802,0x7eb07ec0a1c0a1c0a1b0a1b0a1a0a190a180a170a170a160a160a150a140a13,0xa290a280a270a260a250a240a230a220a210a200a1f08e90a1e08ea0a1d07eb,0x96709660a350a350a340a340a330a320a310a300a2f0a2e0a2d0a2c0a2b0a2a,0xa3c0a3b0a3b096c0a3a0a3a0a3a0a390a390a390a380a370a370a360a360967,0xa410a400a400a400971097109710a3f0a3f0a3f0a3e0a3d0a3d0a3d0a3d0a3c,0xa460a450a440a440a4409770976097509750a430a430a430a420a420a420a41,0xa4c0a4b0a4b01ab01ab01ab0555055505560a4a0a4a0a490a480a470a470a47,0xa5209830982098209810981098009800a510a510a500a4f0a4e0a4e0a4d0a4c,0x8c208c308c408c4098807be0a590a580a580a570a570a560a550a540a530a53,0x7b80a5d0a5c07bb07bb0431043104330a5b0a5a043608be08c008c008c208c2,0x6aa08a208a108b508b608b708b808b908ba07b007b107b207b407b407b607b6,0x42b042b0372037203730373037407a307a302d706a806a802d906a902db06aa,0x7a007a007a007a007a007a007a007a007a007a007a107a107a107a207a2042b,0xa610a600a600a5f0a5f0a5f0a5e07a007a007a007a007a007a007a007a007a0,0x160098c015f015d015d05360535098b098b0533098a098a0a620a620a610a61,0x7a707a707a607a608af08ae08ad08ac08ab08aa08a908a908a808a808a708a7,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0x51b051a05190518051805170517051605160132013101310246024602450244,0xa650a650a640a640a6305220521052105200520051f051f051d051d051c051c,0x99209920991099109900990098f098e098d098d0a670a670a670a660a660a65,0x7ac07ac07ac08b408b408b408b308b308b308b208b108b008b0099309930992,0x5060a6a0a6a0a6a0a6a0a6a0a690a690a690a680a6807ae07ae07ad07ad07ad,0x429011208a4011008a508a5010e08a608a6010d010d010d050605060506010b,0x8a00995079509940796079707980799079a079b079c079d079e079f04280429,0x78d0a70078e0a6f078f0a6e0a6d07920a6c07930a6b089c09980997089f0996,0xa750a750a740a730a730a720a720a710a71099c099b0895099a08970898078d,0xa7b0a7b0a7a0a7a0a790a790a7809a309a209a209a109a109a00a770a760a76,0xa810a810a810a810a800a800a7f0a7e09a709a709a609a609a60a7d0a7c0a7b,0xa850a840a840a840a830a830a830a820a8209ac09ab09ab09ab09ab09ab0a81,0x9b40a8a0a8a0a890a890a890a880a880a880a870a870a860a8609af0a850a85,0xa8e0a8d09b60a8c0a8c0a8c00cb00cc00cc0a8b0a8b04e404e304e309b409b4,0xa950a950a940a940a930a930a920a920a910a910a900a900a8f0a8f0a8e0a8e,0x856085608580858085a085a0a9b0a9a0a9a0a9909c20a980a980a970a960a96]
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

def localPhase14 : Phase := ⟨128,32,660,12⟩
def refs14 : Array ℕ := #[0xaa30aa30aa20aa10aa10aa00aa00a9f0a9f0a9e0a9d0a9d0a9c0a9c04020746,0x72f031107300730073107310aa80aa80aa709d40aa60aa60aa50aa50aa40aa4,0xaaf0aaf0aaf0aae0aad0aad0aac0aab0aaa0aaa0aa90694069403f603f603f7,0xab20ab20ab20ab20ab20ab20ab20ab20ab20ab20ab10ab00ab00ab00ab00aaf,0xab70ab60ab60ab50ab50ab50ab40ab40ab30ab30ab30ab30ab30ab30ab30ab2,0xac20ac10ac10ac00ac00abf0abe0abe0abd0abc0abb0aba0ab90ab80ab80ab8,0xacc0acc0acb0acb0aca0aca0ac90ac90ac80ac80ac70ac60ac50ac40ac30ac2,0x7110710070f070f0ad20ad20ad108220ad0091c091c0acf0acf0ace0acd0acd,0x52005201ea01e901e9032203220ad50ad40ad303db03db03da03d907110711,0xadb0adb0ada0ad90ad80ad80ad70ad70ad60056005500550054005400530053,0xae50ae40ae40ae40ae30ae30ae20ae10ae10ae00adf0adf0ade0add0add0adc,0xa040aed0aed0aed0aec0aec0aec0aeb0aeb0aea0ae90ae80ae70ae70ae60ae5,0xaf20af10af10af10af10a080af00af00af00af00af00aef0aef0aef0aee0a04,0x6e806e906ea06eb06eb06eb0af60af60af60af50af404850af30af20af20af2,0xafc0afc0afb0afb0afa0afa0af90af80af70af70663066303a6066406e806e8,0x6d006d1065706570b060b060b050b040b030b020b010b000aff0afe0afd0afd,0xb130b120b110b100b0f0b0e0b0d0b0c0b0b0b0a0b0907e90b0807ea0b0706d0,0xb1d0b1d0b1c0b1b0b1a0b1a0b190b190b180b170b160a2e0a2d0a2c0b150b14,0xa3c0a3c0a3c0a3c0b220b220b220b210b210b210b200b200b200b1f0b1e0b1d,0xb280a400a400a400b270b270b270b270b260b260b250b250b250b240b240b23,0xa460a450a440a440a440b2d0b2c0b2b0b2b0b2a0b2a0b2a0b290b290b290b28,0xa4c0a4b0a4b0b330b330b33055405540b320b310b310b300b2f0b2f0b2e0a47,0xa520a520b3a0b3a0b390b390b380b380b370b370b360b350b340a4e0a4d0a4c,0x43a043b07bc07bc0b3d0b3c0b3b0a580a580a570a570a560a550a540a530a53,0xa5d0a5d0b410b400b400b3f0b3f0a5b0a5b0b3e0436043604380438043a043a,0x42f0240037b0242037d0118037f011a02e107a407a507a50b440b430b420b42,0x42b042b0372037203730373037407a307a302d706a806a802d906a902db06aa,0xa5e0a5e0a5e07a007a007a007a007a007a007a007a107a107a107a207a2042b,0xa610a600a600a5f0a5f0a5f0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e,0x8a7098c015f015e015e015d015c0535053505330533098a0a620a620a610a61,0x7a707a707a607a608af08af08ad08ad08ab08aa0b4708a90b4608a80b4508a7,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0xb48013701360135013501340134013301330132013101310246024602450244,0xb540b530b520b520b510b500b4f0b4f0b4e0b4d0b4c0b4c0b4b0b4b0b4a0b49,0xb5d0b5d0b5c0b5c0b5b0b5b0b5b0b5a0b5a0b590b580b580b570b560b550b54,0xb670b660b660b660b650b650b640b630b630b620b610b600b600b5f0b5f0b5e,0xb6c0b6b0b6b0b6b0b6b0b6a0b690b690b690b690b680b680b680b670b670b67,0x428042a042a0b700b70036f0b6f0b6f0b6f0b6e0b6e0b6e0b6d0b6c0b6c0b6c,0x6440b7306450b7206460b7102ce0799079a079b079c079d079e079e04280428,0x3670b7803680b7703690a6e0a6d07920a6c07930a6b07940b760b7506a60b74,0xb800b800b7f0b7e0a730b7d0a720b7c0a710b7b0b7a0b7a0b790b7904250367,0xb8c0b8c0b8b0b8a0b890b890b880b870b860b860b850b850b840b830b820b81,0xb930b930b920b920b910b900b900b8f0b8f0b8f0b8e0b8e0b8e0b8d0b8d0b8c,0xb9a0b990b990b990b980b980b980b970b970b960b950b950b940b940b940b93,0xba10ba00ba00ba00b9f0b9f0b9e0b9e0b9e0b9d0b9c0b9b0b9b0b9b0b9a0b9a,0xbaa0ba90ba80ba70ba70ba60ba50ba50ba50ba40ba40ba30ba20ba20ba10ba1,0xbb20bb20bb10bb10bb00bb00baf0baf0bae0bae0bad0bad0bac0bab0baa0baa,0x7460746074807480bb90bb90bb80bb70bb70bb60a990bb50bb50bb40bb30bb3]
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

def localPhase15 : Phase := ⟨128,32,672,12⟩
def refs15 : Array ℕ := #[0xbc00bc0003e0bbf0bbf0bbe0bbe0bbd0bbd0bbc0bbb0bbb0bba0bba02a402a5,0x3f703c2033703370bc60bc60bc50bc50bc40bc40bc30bc30bc20bc20bc10bc1,0xbcc0bcc0bcc0bcb0bca0bca0bc90bc8069306930bc706290629033403340296,0xbcf0bcf0ab30ab30ab30ab30ab30ab30ab30ab30bce0bcd0bcd0bcd0bcd0bcc,0xbd40bd30bd30bd20bd20bd20bd10bd00bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf,0xac20ac10ac10ac00ac00abf0abe0abe0abd0abc0abb0abb0bd60bd50bd50bd5,0xbd90bd90bd80bd80bd70aca0ac90ac90ac80ac80ac70ac60ac50ac40ac30ac2,0x32003d703d603d60bde0bde070d070c0bdd070a08200bdc0bdc0bdb0bda0bda,0x5100510050004f004f01e801e8028402830282028102810280032103200320,0xadc0adc0be70be60be50be50be40be40be30be20be10be10be00be00bdf0bdf,0xbf10bf00bf00bf00bef0bef0bee0bed0bed0bec0beb0beb0bea0be90be90be8,0xbf90bf80bf80bf80bf70bf70bf70bf60bf60bf50bf40ae90bf30bf30bf20bf1,0xbfd0bfc0bfc0bfc0bfc0bfc0bfb0bfb0bfb0bfb0bfb0bfa0bfa0bfa0bf90bf9,0x3a80c0303a90c020c020c020c010c010c010c000af50bff0bfe0bfd0bfd0bfd,0xc070c070c060c060c050c0506610c0406620662060e060e0303060f03a803a8,0x39702fb060906090c0e0c0e0c0d06590c0c065a0c0b065b0c0a0c090c080c08,0xc180c170c160c150c140c130c120b0c0b0b0b0a0c1106cf0c10046f0c0f0397,0xc250c250c240c230c220c220c210c210c200c1f0c1e0c1d0c1c0c1b0c1a0c19,0xb230b230b230b230c280c280c280c270c270c270c260c260b200b1f0b1e0c25,0xb280c2c0c2c0c2c0c2b0c2b0c2b0c2b0c2a0c2a0c290c290c290b240b240b23,0xc330c320c310c310c310c300c2f0c2e0c2e0c2d0c2d0b2a0b290b290b290b28,0xc380c370c370c360c360c360c350c350c340b310b310b300b2f0b2f0b2e0b2e,0xc3b0c3b0c3a0b3a0b390b390b380b380b370b370b360b350b340b340c390c38,0x43a043b07bc07bc0b3d0b3c0b3b0c410c410c400c400c3f0c3e0c3d0c3c0c3c,0xc430c430c420122012201240124012601260b3e0436043604380438043a043a,0x42f0240037b0242037d0118037f011a02e107a407a507a50b440b440c440c44,0x42b042b0372037203730373037407a307a302d706a806a802d906a902db06aa,0xa5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5f0a5f0a5f0a600a60042b,0xa610a600a600a5f0a5f0a5f0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e,0x8a7098c015f015e015e015d015c0535053505330533098a0a620a620a610a61,0x7a707a707a607a608af08af08ad08ad08ab08aa0b4708a90b4608a80b4508a7,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0xb480b480c490c480c480c470c470c460c460c4501300130012f024602450244,0xb540b530b520b520b510b500b4f0b4f0b4e0b4d0b4c0b4c0b4b0b4b0b4a0b49,0xc4b0c4b0c4a0b5c0b5b0b5b0b5b0b5a0b5a0b590b580b580b570b560b550b54,0xb670b660b660b660b650b650b640b640b640c500c4f0c4e0c4e0c4d0c4d0c4c,0xb6d0c530c530c530c530c520c510c510c510b690b680b680b680b670b670b67,0x23a023c023c0b700b70036f0b6f0b6f0b6f0b6e0b6e0b6e0b6d0b6d0b6d0b6d,0x5a40b7306450b7206460b7102ce0c5402d005f702d205f802380238023a023a,0x3670b7803680b7703690c5b0c5a05f40c5905f50c5805f60c570c5605a30c55,0xb800b800b7f0c640c630c620c610c600c5f0c5e0c5d0c5d0c5c0c5c02310367,0xc6e0b8c0b8b0b8a0c6d0c6d0c6c0c6b0c6a0c6a0c690c690c680c670c660c65,0xc740c740c730c730c720b910b910c710c710c710c700c700c700c6f0c6f0c6e,0xc790c780c780c780c770c770b980b970b970b970c760c760c750c750c750c74,0xc7f0c7e0c7e0c7e0c7d0c7d0c7c0c7c0c7c0c7b0b9d0c7a0c7a0c7a0c790c79,0xc880c870c860c850c850c840c830c830c830c820c820c810c800c800c7f0c7f,0xc900c900c8f0c8f0c8e0c8e0c8d0c8d0c8c0c8c0c8b0c8b0c8a0c890c880c88,0x2a50403040504050c980c980c970c960c960c950c940c930c930c920c910c91]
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

def localPhase16 : Phase := ⟨128,32,684,6⟩
def refs16 : Array ℕ := #[0xbc00bc0003e0bbf0bbf0c990c9900410041004300440bbb0bba0bba02a402a5,0x2960c9d029802980c9c0c9c0bc50bc50bc40bc40bc30bc30c9b0c9b0c9a0c9a,0xca00bcc0bcc0bcb0bca0bca0bc90c9f05e105e10c9e05890589033403340296,0xbcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0ab30ab30bce0ca10ca10ca10ca10ca0,0xbd40bd30bd30bd20bd20bd20bd10bd10ca20ca20ca20ca20ca20bcf0bcf0bcf,0xca30ac10ac10ac00ac00abf0abe0abe0abd0abc0abb0abb0bd60bd50bd50bd5,0xcac0cac0cab0cab0caa0caa0ca90ca90ca80ca80ca70ca60ca50ca409e40ca3,0x1e4031f031e031e03d503d503d403d303d203d103d103d003d00cae0cad0cad,0xcb30cb30cb20cb10cb10cb00cb00caf004c004b01e701e701e601e501e401e4,0xcbd0cbd0cbc0cbb0cba0cba0cb90cb90cb80cb70cb60cb60cb50cb50cb40cb4,0xcc60cc50cc50cc50cc40cc40cc30cc20cc20cc10cc00cc00cbf0cbe0cbe0cbd,0xcd00ccf0cce0cce0ccd0ccd0ccd0ccc0ccc0ccb0cca0cca0cc90cc80cc70cc6,0xcd40cd30cd30cd30cd30cd30cd20cd20cd20cd20cd20cd10cd10cd10cd00cd0,0x2680cda02690cd90cd90cd90cd80cd80cd80cd70c000cd60cd50cd40cd40cd4,0xcde0cde0cdd0cdd0cdc0cdc05bb0cdb05bc05bc056d056d01c7056e02680268,0x1c001c1056905690ce50c0e0ce405b70ce305b80ce205b90ce10ce00cdf0cdf,0xcf20cf10cf00cef0cee0ced0cec0ceb0cea0ce90ce806080ce702fa0ce601c0,0xcfc0cfc0cfb0cfa0cf90cf90cf80cf80c200c1f0c1e0cf70cf60cf50cf40cf3,0xd010d010d010d010d000d000d000cff0cff0c270c260c260c260cfe0cfd0cfc,0xd060d050d050d050d040d040d040d040d030d030c290c290c290d020d020d01,0xd0d0d0c0d0b0d0b0d0b0d0a0d090d080c2e0c2d0c2d0c2d0d070d070d070d06,0xd130d120d120c360c360c360c350c350c340d110d110d100d0f0d0f0d0e0d0e,0xc3b0c3b0c3a0c3a0d1a0d1a0d190d190d180d180d170d160d150d150d140d13,0x12d012e012f012f01300d1c0d1b0c460c410c400c400c3f0c3e0c3d0c3c0c3c,0xc430c430c42012201220124012401260126012801290129012b012b012d012d,0x16008a7016108a8016308a90165011a02e107a407a507a50b440b440c440c44,0xa610a610a620a62098a098a0533098b098b053505360536015d0537015f0538,0xa5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5f0a5f0a5f0a600a600a61,0xa610a600a600a5f0a5f0a5f0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e,0x8a7098c015f015e015e015d015c0535053505330533098a0a620a620a610a61,0x7a707a707a607a608af08af08ad08ad08ab08aa0b4708a90b4608a80b4508a7,0x244024402e002df02de02dd02dc037a0379037803770376037507a907a807a8,0xb480b480c490c480c480c470c47013301330132013101310246024602450244,0xb540b530b520b520b510b500b4f0b4f0b4e0b4d0b4c0b4c0b4b0b4b0b4a0b49,0xc4b0c4b0c4a0c4a0d1d0d1d0b5b0b5a0b5a0b590b580b580b570b560b550b54,0xb670b660b660b660b650b650b640b640b640c500c4f0c4e0c4e0c4d0c4d0c4c,0xb6d0c530c530c530c530c520c510c510c510c510d1e0b680b680b670b670b67,0x23a023c023c0d1f0d1f00fb0b6f0b6f0b6f0b6e0b6e0b6e0b6d0b6d0b6d0b6d,0x5a40d2105010d2006460b7102ce0c5402d005f702d205f802380238023a023a,0x2320d2302330d2200e30c5b0c5a05f40c5905f50c5805f60c570c5605a30c55,0xd280d280d270d260d250d240c610c600c5f0c5e0c5d0c5d0c5c0c5c02310232,0xc6e0c6e0d2c0d2b0d2a0d2a0d290c6b0c6a0c6a0c690c690c680c670c660c65,0xc740c740c730c730c720c720c720d2d0d2d0c710c700c700c700c6f0c6f0c6e,0xc790c780c780c780c770c770c770d2f0d2f0d2f0d2e0d2e0c750c750c750c74,0xd330d320d320d320c7d0c7d0c7c0c7c0c7c0c7b0c7b0d310d310d310d300d30,0xc880c870d370d360d360d350d340d340c830c820c820c810c800c800d330d33,0xd3b0c900c8f0c8f0c8e0c8e0d3a0d3a0d390d390d380d380c8a0c890c880c88,0x2a502a502a702a70d400d400d3f0c960c960c950c940d3e0d3e0d3d0d3c0d3c]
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

def localPhase17 : Phase := ⟨160,32,660,12⟩
def refs17 : Array ℕ := #[0xd430d430d4203fe0aa1073e0aa007400a9f0d410a9d0a9d04010a9c04020746,0xd47072f0d4607300d4507310d440aa803f909d407360aa607380aa5073a0aa4,0xd480aaf0aaf0aaf0aad0aad0aad0aab0aab0aab0aa90aa90aa9069506950696,0xab20ab20ab20ab20ab20ab20ab20ab20ab20ab20ab10d490ab00ab00ab00d48,0xab80d4b0d4b0ab60ab60ab60d4a0ab40ab40ab40ab40ab40ab30ab30ab30ab2,0xac30d510d500d4f0d4e0d4e0d4d0d4d0abe0d4c0d4c04c104c00ab90ab90ab9,0x91809180917091709ed09ed09ec09eb09ea09e909e80ac709e70ac509e60ac3,0x7110710070f070f070e070e0ad108220822091c091c091b0acf091a09190acd,0x4a004a0057b057a057a061a061a0ad40ad40ad303db067f03d903d907110711,0xd580d580d570d560d550d550d540d530d5204a504a404a404a304a204a104a1,0xd610d610d610d600d5f0d5e0d5e0d5d0d5c0d5c0d5b0d5b0d5b0d5a0d5a0d59,0xa060a060a060a050a050a050a040a040a040aed0d650d640d640d630d630d62,0x4840d6a0d6a0d6a0d6a0d690d680d680d680d680d680d670d670d670d670d66,0xd6e06ea0d6d06ec06ec06ec0d6c03ac03ac0d6b002b002b0484048404840484,0xafc0afc0afb0afb0afa0afa0af80af80d700d7006630d6f066406640d6e0d6e,0x6d006d1065706570b060b060b050b040b030b020b010b000aff0afe0afd0afd,0xb120b120b110b100b0f0b0e0b0d0b0c0b0b0b0a0b0907e90b0807ea0b0706d0,0xd750d750d740d740d730d730d720d720b170d710c1d0a2e0a2c0a2c0b140b14,0xd7a0d7a0d7a0d7a0d790d790d790d780d780d780d770d770d770d760d760d75,0xb2b0a430a430a430a420a420a420a410a410a410d7d0d7c0d7c0d7c0d7c0d7b,0xd840d830d820d820d810d810d800d7f0d7f0d7e0d7e0d7e0b2c0b2c0b2c0b2b,0xd8c0d8b0d8b0d8a0d890d890d8801a801a80d870552055205510d860d860d85,0xd950d950d940d940d930d930d920d920d910d910d900d900d8f0d8e0d8d0d8d,0x43a043b07bc07bc0b3c0b3c0b3b0a580d990d980d980a550a550d970d960d96,0x7b80a5d0a5c07bb07bb04310b3f04330a5b0a5a0436043604380438043a043a,0x6aa042f06ab037b037c037d037e037f02e102e102e302e302e507b407b60b42,0x42b042b0372037203730373037407a307a302d706a806a802d906a902db06aa,0xa5e0a5e0a5e07a007a007a007a007a007a007a007a107a107a107a207a2042b,0xa610a600a600a5f0a5f0a5f0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e,0xb450d9c0d9c0d9b0d9b015e0d9a015c015c053405340534053205320a620a62,0xda40da40da30da30da20da20da10da10da00da00d9f0d9f0d9e0d9e0d9d0d9d,0x244024402e002df02de02de02dc037a037a03780378064903760da60da50da5,0xda7051a05190518051805170517051605160132013101310246024602450244,0xa650a650a640a640dae0dae0dad0dad0dac0dac0dab0daa0da90da90da80da8,0x99209920991099109900990098f098e098d098d0a670a670a670a660a660a65,0xb690b690b680b680b680b670b6708b308b208b208b008b008b0099309930992,0x5060a6a0a6a0a6a0a6a0a6a0a680a680a680a680a680daf0daf0daf0daf0b69,0x429042a036e036f036f03700371037103710db102d402d40db0050605060506,0x6440b7306450b7206460b7102ce0799079a079b079c079d079e079f04280429,0x3670b7803680b7703690a6e0a6d07920a6c07930a6b07940b760b7506a60b74,0xb800db20b7f0a730a730b7d0a720b7c0a710b7b0b7a0b7a0b790b7904250367,0xdb60db60db50db50a790a790b870a780db40db40b850db30b830b830b810b81,0xdbb0dbb0dbb0dba0db90a7f0a7f0a7e0a7e0a7e0db80db80db80db70db70db6,0xb9c0b9c0b9c0b9b0b9b0b9b0b9a0b9a0b9a0a820dbd0dbd0dbd0dbd0dbc0dbb,0xdc30dc20dc20dc10dc10dc10dc00dc00dc00dbf0a870a860a860a860dbe0dbe,0xdcc0dcb0a8d0dca0dc90dc90dc80dc70dc70dc60dc60dc50dc40dc40dc30dc3,0xdd40dd30dd20dd20dd10dd10dd00dd00dcf0dcf0dce0dce0dcd0dcd0dcc0dcc,0x7460746074807480bb9074a0bb80bb70dd90dd80a990dd70dd70dd60dd50dd5]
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

def localPhase18 : Phase := ⟨160,32,672,12⟩
def refs18 : Array ℕ := #[0xddc0ddc0ddb029f0bbf04000bbe033e0bbd0dda0bbb0bbb02a30bba02a402a5,0x69603f70336033703380bc603390bc5029a0bc40ddf0bc30dde0bc20ddd0bc1,0xde00bcc0bcc0bcc0bca0bca0bca0bc80bc80bc80bc70bc70bc7062a062a05e2,0xbcf0bcf0ab30ab30ab30ab30ab30ab30ab30ab30bce0ab10bcd0bcd0bcd0de0,0xbd50de20de20bd30bd30bd30de10bd00bd00bd00bd00bd00bcf0bcf0bcf0bcf,0xac30d510d500d4f0d4e0d4e0d4d0d4d0abe0d4c0d4c0abc0de30bd60bd60bd6,0x81c081c09160916091409ed09ec09eb09ea09e909e80ac709e70ac509e60ac3,0x32003d703d603d60de40de4070d070c070c070a0820081f0bdc081e081d0bda,0x49f049f049e049d049d05790579028302830282028105d00321032103200320,0xdef0def0dee0ded0dec0dec0deb0dea0de90de90de80de80de70de60de50de5,0xdf80df80df80df70df60df50df50df40df30df30df20df20df20df10df10df0,0xbfb0af00af00aef0aef0aef0aee0aee0aee0bf80dfc0dfb0dfb0dfa0dfa0df9,0xe000dff0dff0dff0dff0dff0dfe0dfe0dfe0dfe0dfe0dfd0dfd0dfd0dfd0dfd,0x66503a9066603aa03aa03aa0e02030503050e010d6b0d6b0e000e000e000e00,0xc070c070c060c060c050c050c040c040e040e04060e0e03060f060f06650665,0x39702fb060906090c0e0c0e0c0d06590c0c065a0c0b065b0c0a0c090c080c08,0xc170c170c160c150c140c130c120b0c0b0b0b0a0c1106cf0c10046f0c0f0397,0xe090e090e080e080e070e070e060e060c1f0e050cf70c1d0c1b0c1b0c190c19,0xd7b0d7b0d7b0d7b0e0c0e0c0e0c0e0b0e0b0e0b0e0a0e0a0d770d760d760e09,0xb2b0b2a0b2a0b2a0b290b290b290b280b280b280e0e0e0d0e0d0d7c0d7c0d7b,0xe150e140e130e130e120e120e110e100e100e0f0e0f0d7e0b2c0b2c0b2c0b2b,0xe1b0e1a0e1a0e190e180e180e170e160e160d870552055205510d860d860d86,0xe1e0e1e0e1d0d940d930d930d920d920d910d910d900d900d8f0d8f0e1c0e1c,0x43a043b07bc07bc0b3c0b3c0b3b0c410e220e210e210c3e0c3e0e200e1f0e1f,0x2490c430e23024c024c01740124017601260a5a0436043604380438043a043a,0x6aa042f06ab037b037c037d037e037f02e102e102e302e302e502e502470c44,0x42b042b0372037203730373037407a307a302d706a806a802d906a902db06aa,0xa5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5f0a5f0a5f0a600a60042b,0xa610a600a600a5f0a5f0a5f0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e,0xb450d9c0d9c0d9b0d9b015e0d9a015c015c053405340534053205320a620a62,0xda40da40da30da30da20da20da10da10da00da00d9f0d9f0d9e0d9e0d9d0d9d,0x244024402e002df02de02de02dc037a037a03780378064903760da60da50da5,0xda70e280e270e260e260e250e250e240e240c4501300130012f024602450244,0xa650a650a640a640dae0dae0dad0dad0dac0dac0dab0daa0da90da90da80da8,0xe2a0e2a0e29099109900990098f098e098d098d0a670a670a670a660a660a65,0xb690b690b680b680b680b670b670b670b660b660e2c0e2c0e2c0e2b0e2b0e2a,0xdb00e2e0e2e0e2e0e2e0e2e0e2d0e2d0e2d0a680a680daf0daf0daf0daf0b69,0x23b023c00fa036f036f03700371037103710db102d402d40db00db00db00db0,0x5a40b7306450b7206460b7102ce0c5402d005f702d205f8023805a5023a023b,0x3670b7803680b7703690c5b0c5a05f40c5905f50c5805f60c570c5605a30c55,0xb800db20b7f0c630c630c620c610c600c5f0c5e0c5d0c5d0c5c0c5c02310367,0xe330db60db50db50e320e320c6b0e310e300e300c690e2f0c670c670c650c65,0xe390e390e390e380e370db90db90e360e360e360e350e350e350e340e340e33,0xb9d0b9d0b9d0c7a0c7a0c7a0b9a0b9a0b9a0b9a0e3b0e3b0e3b0e3b0e3a0e39,0xe410e400e400e3f0e3f0e3f0e3e0e3e0e3e0e3d0dbf0e3c0e3c0e3c0b9e0b9e,0xe4a0e490dcb0e480e470e470e460e450e450e440e440e430e420e420e410e41,0xe520e510e500e500e4f0e4f0e4e0e4e0e4d0e4d0e4c0e4c0e4b0e4b0e4a0e4a,0x2a50403040504050c9803420c970c960e560c940c940e550e550e540e530e53]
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

def localPhase19 : Phase := ⟨160,32,684,6⟩
def refs19 : Array ℕ := #[0xddc0ddc0ddb029f0bbf02a10c99020500410e5700440bbb02a30bba02a402a5,0x5e202960297029801fd0c9c03390bc5029a0bc40ddf0bc30e590c9b0e580c9a,0xe5a0bcc0bcc0bcc0bca0bca0bca0c9f0c9f0c9f0c9e0c9e0c9e062a062a05e2,0xbcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0ab30ab30bce0bce0ca10ca10ca10e5a,0xbd50de20de20bd30bd30bd30de10bd10bd10bd10bd10bd10ca20bcf0bcf0bcf,0x9e40d510d500d4f0d4e0d4e0d4d0d4d0abe0d4c0d4c0abc0de30bd60bd60bd6,0xe5b0e5b081b081b081908190913091209110910090f0ca7090e0ca509e509e4,0x1e4031f031e031e067e067e03d403d303d303d103d1067d03d0070807070cad,0xe600e600e5f0e5e0e5e0e5d0e5d0e5c004c004b01e7057801e501e501e401e4,0xe6b0e6b0e6a0e690e680e680e670e660e650e650e640e640e630e620e610e61,0xe740e740e740e730e720e710e710e700e6f0e6f0e6e0e6e0e6e0e6d0e6d0e6c,0xcd20cd20bfb0bfa0bfa0bfa0bf90bf90bf90cce0e780e770e770e760e760e75,0xe7c0e7b0e7b0e7b0e7b0e7b0e7a0e7a0e7a0e7a0e7a0e790e790e790e790e79,0x5bd026905be026a026a026a0e7e01c901c90e7d0e010e010e7c0e7c0e7c0e7c,0xcde0cde0cdd0cdd0cdc0cdc0cdb0cdb0e800e80056d0e7f056e056e05bd05bd,0x1c001c1056905690ce50c0e0ce405b70ce305b80ce205b90ce10ce00cdf0cdf,0xcf10cf10cf00cef0cee0ced0cec0ceb0cea0ce90ce806080ce702fa0ce601c0,0xe840e840e830e830e820e820e810e810c1f0e050cf70cf70cf50cf50cf30cf3,0xe880e880e880e880e870e870e870e860e860e0b0e0a0e0a0e0a0e850e850e84,0xc2e0c2d0c2d0c2d0d070d070d070d060d060d060e0e0e0d0e0d0e0d0e0d0e88,0xe8e0e8d0e8c0e8c0e8b0e8b0e8a0e890e100e0f0e0f0e0f0c2f0c2f0c2f0c2e,0xe940e930e930e190e180e180e170e160e160e920e910e910e900e8f0e8f0e8f,0xe1e0e1e0e1d0e1d0e9a0e9a0e990e990e980e980e970e970e960e960e950e95,0x12d012e012f012f0d1c0d1c0d1b0c460e220e210e210c3e0c3e0e200e1f0e1f,0x2490c430e23024c024c01740124017601260e9b01290129012b012b012d012d,0x538016005390161016201630164037f02e102e102e302e302e502e502470c44,0xa610a610a620a62098a098a0533098b098b053505360536015d0537015f0538,0xa5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5f0a5f0a5f0a600a600a61,0xa610a600a600a5f0a5f0a5f0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e0a5e,0xb450d9c0d9c0d9b0d9b015e0d9a015c015c053405340534053205320a620a62,0xda40da40da30da30da20da20da10da10da00da00d9f0d9f0d9e0d9e0d9d0d9d,0x244024402e002df02de02de02dc037a037a03780378064903760da60da50da5,0xda70e280e270e260e260e250e25051605160132013101310246024602450244,0xa650a650a640a640dae0dae0dad0dad0dac0dac0dab0daa0da90da90da80da8,0xe2a0e2a0e290e290e9c0e9c098f098e098d098d0a670a670a670a660a660a65,0xb690b690b680b680b680b670b670b670b660b660e2c0e2c0e2c0e2b0e2b0e2a,0xdb00e2e0e2e0e2e0e2e0e2e0e2d0e2d0e2d0e2d0e2d0daf0daf0daf0daf0b69,0x23b023c00fa00fb00fb00fc0371037103710db102d402d40db00db00db00db0,0x5a40d2105010d2006460b7102ce0c5402d005f702d205f8023805a5023a023b,0x2320d2302330d2200e30c5b0c5a05f40c5905f50c5805f60c570c5605a30c55,0xd280e9d0d270d250d250d240c610c600c5f0c5e0c5d0c5d0c5c0c5c02310232,0xe330e330ea00ea00e9f0e9f0e9e0e310e300e300c690e2f0c670c670c650c65,0xe390e390e390e380e370e370e370ea10ea10e360e350e350e350e340e340e33,0xb9d0b9d0b9d0c7a0c7a0c7a0c790c790c790c790ea20ea20e3b0e3b0e3a0e39,0xea60ea50ea50ea40e3f0e3f0e3e0e3e0e3e0e3d0e3d0ea30ea30ea30c7c0c7c,0xe4a0e490e490eaa0ea90ea90ea80ea70e450e440e440e430e420e420ea60ea6,0xeae0e510e500e500e4f0e4f0ead0ead0eac0eac0eab0eab0e4b0e4b0e4a0e4a,0x2a502a502a702a70d40020a0d3f0c960e560c940c940eb10eb10eb00eaf0eaf]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((612:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((160:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((588:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((588:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((582:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((582:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((582:ℝ)*(Real.pi/768)) ((588:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((588:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((594:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((588:ℝ)*(Real.pi/768)) ((594:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((594:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((600:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((594:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
              91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
              91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((588:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((588:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((582:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((582:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((582:ℝ)*(Real.pi/768)) ((588:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((588:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((594:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((588:ℝ)*(Real.pi/768)) ((594:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((594:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((600:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((594:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
              91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((612:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
              91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((690:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((660:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((660:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((636:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((636:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((624:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((636:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((636:ℝ)*(Real.pi/768)) ((660:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((648:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((636:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((660:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((660:ℝ)*(Real.pi/768)) ((690:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((160:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((672:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((660:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((690:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((684:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
              91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((684:ℝ)*(Real.pi/768)) ((690:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((672:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((660:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
            91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((690:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((684:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
              91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((684:ℝ)*(Real.pi/768)) ((690:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase19.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase19,localGrid] using And.intro hR2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase19 localHeights19
              91371 checked19 mass19 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
