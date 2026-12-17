import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
  | 0 => #[0x3f0700,0x400700,0x90008400701,0xf000f400702,0x150014410703,0x1c001a410804,0x21001e420805,0x260022420806,0x260022430806,0x2c0026430807,0x310029430808,0x310029440808,0x35002d440809,0x37002f440909,0x3c003245090a,0x40003546090b,0x45003746090c,0x45003747090c,0x4a003a47090d,0x4a003a48090d,0x4e003c48090e,0x4e003c49090e,0x550041490a0f,0x5500414a0a0f,0x5900434a0a10,0x5900434b0a10,0x5e00454b0a11,0x5e00454c0a11,0x6200474c0a12,0x6200474d0a12,0x6700484e0a13,0x69004c4f0b13,0x6e004e4f0b14,0x6e004e500b14,0x73004f500b15,0x73004f510b15,0x73004f520b15,0x770050520b16,0x770050530b16,0x7a0055530c16,0x7e0056530c17,0x7e0056540c17,0x7e0056550c17,0x81005a550d17,0x7c0059550d16,0x7e005c540e16,0x79005b540e15,0x79005b530e15,0x740059520e14,0x6f0056510e13,0x710059510f13,0x6c0057500f12,0x6700544f0f11,0x6200514e0f10,0x6200514d0f10,0x5d004e4d0f0f,0x5d004e4c0f0f,0x58004b4c0f0e,0x58004b4b0f0e,0x5200474b0f0d,0x5400494a100d,0x4e00454a100c,0x4e004549100c,0x49004149100b]
  | 1 => #[0x49004148100b,0x43003d48100a,0x43003d47100a,0x3e0038471009,0x3e0038461009,0x380034461008,0x32002f451007,0x2c002a451006,0x2c002a441006,0x260024441005,0x270025431105,0x20001f431104,0x20001f421104,0x1a0019421103,0x120012411102,0xa000a411101,0xa000a401101,0x401100,0x3f1100,0x3e1101,0x3e1102,0x3d1202,0x3d1203,0x700063d1204,0x3c1204,0xd000b3c1205,0x1300103b1206,0x1f001b3b1207,0x2800243b1208,0x30002b3b1209,0x2c00273a1209,0x34002e3a120a,0x3c00353a130b,0x43003b3a130c,0x4900403a130d,0x5000453a130e,0x56004a3a130f,0x5e00503b1310,0x6400543b1311,0x6a00583b1312,0x6b005a3c1312,0x7300603c1413,0x7400613d1413,0x7a00643d1414,0x7b00663e1414,0x8100693e1415,0x83006a3f1415,0x8a006e401416,0x8a006e411416,0x8f0071421417,0x8f0071431417,0x910073441517,0x910073451517,0x910073461517,0x910073471517,0x910073481517,0x8b0070491516,0x8b00704a1516,0x85006d4a1515,0x85006d4b1515,0x80006a4b1514,0x81006c4b1614,0x7b00694b1613,0x7600654b1612]
  | 2 => #[0x7000614b1611,0x6a005d4b1610,0x6500594a160f,0x5f00554a160e,0x5900514a160d,0x59005149160d,0x54004c49160c,0x4e004749160b,0x4e004748160b,0x48004348160a,0x42003e471609,0x3c0038471608,0x3c0038461608,0x360033461607,0x2f002d451606,0x290027451605,0x290027441605,0x220021441704,0x220021431704,0x1b001b431703,0x140013421702,0xb000b411701,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1701,0x3d1702,0x3c1702,0x3b1703,0x3b1704,0x3a1704,0x3a1705,0x391705,0x391706,0x381706,0x371707,0x170014371708,0xe000b361708,0x1f001b361709,0x190015351709,0x26002135170a,0x21001c34170a,0x2c002734170b,0x28002333170b,0x32002c33170c,0x2f002832170c,0x38003132170d,0x35002e31170d,0x3e003631170e,0x3b003330170e,0x44003a30170f,0x4100382f170f,0x4a003f2f1710,0x47003c2e1710,0x4f00432e1711,0x4d00412d1711,0x5500472d1712,0x5300452c1712,0x5a004b2c1713,0x6200512c1714,0x60004f2b1714,0x6700552b1715,0x6f005a2b1716]
  | 3 => #[0x7700602c1717,0x7900622d1717,0x7b00632e1717,0x7c00642f1717,0x7e0066301717,0x7f0067311717,0x7a0064321716,0x7c0065331716,0x770062341715,0x780064351715,0x730061361714,0x750062371714,0x6f005e371713,0x70005f381713,0x6c005c391712,0x67005a3a1711,0x6300573b1710,0x5e00543c170f,0x5a00513d170e,0x54004c3d170d,0x53004b3d160d,0x4f00483e160c,0x4900433e160b,0x4c00453f160b,0x4500403f160a,0x3f003b3f1609,0x3900353f1608,0x3c0038401608,0x360033401607,0x2f002d401606,0x290027401605,0x220021401604,0x1b001a401603,0x130013401602,0xb000b401601,0x401600,0x3f1600,0x3f1601,0x3e1601,0x3e1602,0x3d1603,0xc000b3d1604,0xb000a3d1504,0x10000f3c1505,0x1d001b3c1506,0x1600143b1506,0x21001e3b1507,0x2600223a1508,0x2b0027391509,0x30002b38150a,0x35002f37150b,0x3a003336150c,0x3f003735150d,0x44003b34150e,0x49003e33150f,0x4e0042321510,0x4c0040311510,0x510044301511,0x5400462f1412,0x5200442e1412,0x5a00492e1413,0x5700472d1413,0x5d004b2c1414,0x62004e2b1415]
  | 4 => #[0x60004c2a1415,0x5e004b291415,0x660050291416,0x64004e281416,0x6b0053281417,0x690051281317,0x5f0049281216,0x61004b291216,0x5a0046291215,0x5c00472a1215,0x5500422a1214,0x5700442b1214,0x4f003f2b1213,0x4f003e2c1113,0x4800382c1112,0x4a003b2d1112,0x4200352d1111,0x4500372e1111,0x3d00312e1110,0x4000332f1110,0x37002c2f110f,0x3a002f30110f,0x31002830110e,0x35002b31110e,0x2b002331110d,0x2f002732110d,0x27002033100c,0x21001b34100b,0x1b001535100a,0x13000e361009,0x1a0016371009,0x70004371008,0x140010381008,0x381007,0x391006,0x3a1005,0x3b1005,0x3b0f04,0x3c0f04,0x3c0f03,0x3d0f02,0x3e0f01,0x3f0f00,0x400f00,0xa000a400f01,0x120011410f02,0x120011410e02,0x190018410e03,0x1f001e410e04,0x1f001e420e04,0x250023420e05,0x2b0028420e06,0x31002d430e07,0x370032430e08,0x3c0036430e09,0x400039430d0a,0x46003d430d0b,0x4b0040430d0c,0x500043430d0d,0x550047420d0e,0x5a0049420d0f,0x5d0049420c10,0x5d0049410c10,0x62004c410c11]
  | 5 => #[0x67004e410c12,0x67004e400c12,0x6b0050400c13,0x6a004f3f0c13,0x6f00513f0c14,0x6b004c3e0b14,0x6f004d3e0b15,0x6e004c3d0b15,0x6c004b3c0b15,0x71004d3c0b16,0x6f004c3b0b16,0x6e004b3a0b16,0x7000483a0a17,0x6e0047390a17,0x6d0046380a17,0x6b0045370a17,0x690044360a17,0x680043350a17,0x64003e350917,0x62003d340917,0x60003c330917,0x5b003a330916,0x590038320916,0x550033320816,0x4e0030310815,0x48002d310814,0x3e0025310713,0x380021310712,0x31001d310711,0x290018310710,0x25001632070f,0x1f001032060f,0x13000832060e,0xc000433060d,0x33060c,0x34060c,0x34060b,0x35060a,0x360509,0x370508,0x370507,0x380506,0x390506,0x390505,0x3a0505,0x3a0504,0x3b0404,0x3b0403,0x3c0402,0x3d0402,0x3d0401,0x3e0401,0x3e0400,0x3f0400,0x400300,0x70007410301,0xd000c420302,0x12000f430303,0x170012430304,0x170012440304,0x1b0015440305,0x1b0015450305,0x1f0017450306,0x1f0017460306]
  | 6 => #[0x200012460207,0x240012470208,0x270012480209,0x2b001249020a,0x2e00134a020b,0x2900094b010c,0x2b00094c010d,0x2d00094c010e,0x2d00094d010e,0x2f00094d010f,0x3100094e0110,0x4e0011,0x4f0011,0x4f0012,0x4f0013,0x500013,0x500014,0x500015,0x500016,0x4f0017,0x4e0017,0x3a00094e0117,0x3a00094d0117,0x3a00094c0117,0x3a00094b0117,0x4b00134b0217,0x4b00134a0217,0x4900134a0216,0x490013490216,0x490013480216,0x470013480215,0x470013470215,0x51001c470315,0x51001c460315,0x4e001c460314,0x4e001c450314,0x4c001c450313,0x4c001c440313,0x49001c430312,0x4b0024420411,0x480023420410,0x480023410410,0x44002341040f,0x44002340040f,0x41002340040e,0x41002940050d,0x3e00283f050d,0x3a00263f050c,0x3500253f050b,0x3100233f050a,0x2e00203e050a,0x29001e3e0509,0x25001e3e0608,0x20001a3e0607,0x1900153e0606,0x11000e3e0605,0x300023e0604,0x3e0603,0x3e0602,0x3f0702,0x3f0701,0x400800,0x90009400801,0x10000f400802]
  | 7 => #[0x160015410803,0x270023420906,0x270023430906,0x2d0027430907,0x32002b430908,0x32002b440908,0x47003a460a0c,0x47003a470a0c,0x4b003d470a0d,0x4b003d480a0d,0x50003f480a0e,0x50003f490a0e,0x6000494c0b11,0x65004a4c0b12,0x65004a4d0b12,0x69004c4e0b13,0x750053510c15,0x750053520c15,0x7a0055520c16,0x81005a540d17,0x83005e550e17,0x7e005c550e16,0x7b005e530f15,0x76005c520f14,0x6300534d1010,0x5e00504d100f,0x5e00504c100f,0x59004c4c100e,0x59004c4b100e,0x5400494b100d,0x390035461108,0x330030451107,0x2d002a451106,0x2d002a441106,0x270025441105,0x3f1200,0x3e1201,0x3e1202,0x2900253b1308,0x31002c3b1309,0x2d00283a1309,0x35002f3a130a,0x5f00523b1410,0x6500563b1411,0x6b005a3b1412,0x6d005c3c1412,0x8b0070411516,0x910073421517,0x910073431517,0x8700704a1615,0x8700704b1615,0x3c0039461708,0x360033461707,0x30002e451706,0x290028451705,0x290028441705,0x6200553b1610,0x5d00523c160f,0x59004f3d160e,0x3f1501,0x3e1501,0x3e1502,0x3d1503,0x47003d33140f]
  | 8 => #[0x4c0040321410,0x4a003e311410,0x4f0042301411,0x63004d291316,0x62004c281316,0x67004e281217,0x5a00452a1115,0x5200402a1114,0x5500422b1114,0x4d003c2b1113,0x35002a2f100f,0x38002d30100f,0x2f002630100e,0x33002931100e,0x29002131100d,0x2d002532100d,0x11000e380f08,0x380f07,0x390f06,0x3a0f05,0x3b0f05,0x3f0e00,0x400e00,0xa000a400e01,0x2b0027420d06,0x30002c430d07,0x360031430d08,0x3b0035430d09,0x4e0041430c0d,0x530044420c0e,0x580047420c0f,0x65004a400b12,0x69004c400b13,0x68004b3f0b13,0x6c004d3f0b14,0x6900473c0a15,0x6e00483c0a16,0x6d00473b0a16,0x6b00463a0a16,0x670040370917,0x66003f360917,0x5d0037330817,0x570035330816,0x4a002a310715,0x440028310714,0x2b0018310611,0x230013310610,0x33050c,0x34050c,0x34050b,0x35050a,0x370407,0x380406,0x390406,0x390405,0x3a0405,0x3a0404,0x3d0302,0x3d0301,0x3e0301,0x3e0300,0x3f0300,0x15000f430204,0x15000f440204]
  | 9 => #[0x190010440205,0x190010450205,0x1d0011450206,0x1d0011460206,0x210009480109,0x24000949010a,0x2600094a010b,0x4d000e,0x4d000f,0x4e0010,0x3a00094f0117,0x4b00134d0217,0x4b00134c0217,0x53001c490316,0x53001c480316,0x51001c480315,0x520024450413,0x520024440413,0x4f0024430412,0x4c002b410510,0x48002a41050f,0x48002a40050f,0x44002a40050e,0x3800293f060b,0x3300273f060a,0x3000243e060a,0x2b00213e0609,0x1300103e0705,0x700053e0704,0x3e0703,0x3e0702,0xf000f410702,0x1c001a420804,0x2c0026440807,0x35002d450809,0x37002f450909,0x3c003246090a,0x40003547090b,0x45003748090c,0x4a003a49090d,0x4e003c4a090e,0x5500414b0a0f,0x5900434c0a10,0x5e00454d0a11,0x6200474e0a12,0x6200474f0a12,0x6700484f0a13,0x69004c500b13,0x6e004e510b14,0x73004f530b15,0x770050540b16,0x7a0055540c16,0x7c0059540d16,0x79005b520e15,0x740059510e14,0x6f0056500e13,0x710059500f13,0x6c00574f0f12,0x6700544e0f11,0x6200514c0f10,0x5200474a0f0d,0x380034451008,0x32002f441007,0x260024431005]
  | 10 => #[0x1a0019411103,0x1700153d1205,0x1a00183c1206,0x2400213c1207,0x2c00283c1208,0x33002e3c1209,0x3a00343c120a,0x42003b3c130b,0x4800403c130c,0x4e00453c130d,0x5400493c130e,0x5a004e3c130f,0x5c00503d130f,0x6200543d1310,0x6700583d1311,0x6900593e1311,0x6f005d3e1312,0x70005e3f1312,0x7700643f1413,0x7e0068401414,0x7e0068411414,0x84006b411415,0x84006b421415,0x8a006e431416,0x8a006e441416,0x8f0071451417,0x8f0071461417,0x910073491517,0x9100734a1517,0x9100734b1517,0x8b00704b1516,0x8b00704c1516,0x85006d4c1515,0x85006d4d1515,0x80006a4d1514,0x81006c4d1614,0x7b00694d1613,0x7600654d1612,0x7000614c1611,0x6a005d4c1610,0x6500594c160f,0x6500594b160f,0x5f00554b160e,0x5900514b160d,0x54004c4a160c,0x48004349160a,0x42003e481609,0x2f002d461606,0x5700492e1712,0x5c004d2d1713,0x6400532d1714,0x6b00582d1715,0x72005d2d1716,0x74005e2e1716,0x810068321717,0x820069331717,0x84006b341717,0x7d0067341716,0x7f0068351716,0x800069361716,0x7a0065361715,0x7b0066371715,0x7d0068381715,0x780065391714]
  | 11 => #[0x7400623a1713,0x7500643b1713,0x6f005f3b1712,0x7100613c1712,0x6b005d3c1711,0x6c005e3d1711,0x66005a3d1710,0x68005c3e1710,0x6200573e170f,0x5c00533e170e,0x5e00543f170e,0x5800503f170d,0x57004f3f160d,0x51004a3f160c,0x54004c40160c,0x4e004740160b,0x48004340160a,0x42003e401609,0x42003e411609,0x3c0038411608,0x360033411607,0x2f002d411606,0x290027411605,0x220021411604,0x3d1602,0x3c1504,0x3b1505,0xc000a3a1506,0x1c00193a1507,0x21001e391508,0x260022381509,0x2c002737150a,0x31002b36150b,0x37003035150c,0x3c003434150d,0x39003133150d,0x41003833150e,0x3e003532150e,0x46003c32150f,0x44003a31150f,0x49003e301510,0x4e00422f1511,0x4c003f2e1511,0x5000412d1412,0x5500452c1413,0x5b00492b1414,0x5900472a1414,0x420036301110,0x3d003231110f,0x38002e32110e,0x33002a33110d,0x2c002434100c,0x26002035100b,0x20001b36100a,0xb0008391007,0x3a1006,0x3d0f03,0x120011400f02,0x250023410e05,0x2b0028410e06,0x31002d420e07,0x370032420e08,0x3c0036420e09,0x400039420d0a]
  | 12 => #[0x46003d410d0b,0x4b0040410d0c,0x500043410d0d,0x550047410d0e,0x550047400d0e,0x5a0049400d0f,0x5d0049400c10,0x5b00483f0c10,0x60004a3f0c11,0x63004b3e0c12,0x66004c3d0c13,0x65004b3c0c13,0x6a004d3c0c14,0x6700493c0b14,0x6600483b0b14,0x6b004a3b0b15,0x6900493a0b15,0x670048390b15,0x6c004a390b16,0x6b0049380b16,0x690048370b16,0x660042340a17,0x640041330a17,0x62003f320a17,0x5f003b320917,0x5d0039310917,0x5b0038300917,0x550036300916,0x4f002f2f0816,0x49002c2f0815,0x4300292f0814,0x3800212f0713,0x31001c2f0712,0x2900172f0711,0x2d001a300711,0x240014300710,0x1a000d30070f,0x19000c31060f,0x6000131060e,0x32060d,0x32060c,0x33060b,0x34060a,0x350509,0x360508,0x2900094a010c,0x2b00094b010d,0x2f00094c010f,0x3100094d0110,0x4d0011,0x4e0012,0x4e0013,0x4e0014,0x4f0014,0x4f0015,0x4e0015,0x4e0016,0x4d0017,0x4c0017,0x3a00094a0117,0x3a0009490117,0x3a0009480117,0x4b0013480217,0x4b0013470217]
  | 13 => #[0x490013470216,0x490013460216,0x490013450216,0x470013450215,0x51001c440315,0x4e001c430314,0x4e001c420314,0x4c001c420313,0x4c001c410313,0x49001c410312,0x49001c400312,0x4b0024400411,0x4600233f0410,0x4200233f040f,0x3f00223e040f,0x3c00213e040e,0x3b00263e050d,0x3700243e050c,0x3400223d050c,0x2f00203d050b,0x2a001d3d050a,0x24001a3d0509,0x2100193d0608,0x1a00143d0607,0x11000d3d0606,0x3d0605,0x3d0604,0x3e0701,0x10000f410802,0x2d0027440907,0x47003a480a0c,0x4b003d490a0d,0x50003f4a0a0e,0x6000494d0b11,0x65004a4e0b12,0x65004a4f0b12,0x750053530c15,0x7b005e520f15,0x76005c510f14,0x6300534c1010,0x390035451108,0x330030441107,0x2d00293c1308,0x34002f3c1309,0x3b00353c130a,0x6300553d1410,0x6900593d1411,0x6a005b3e1411,0x70005f3e1412,0x7200603f1412,0x8b0070441516,0x8700704c1615,0x8700704d1615,0x3c0039471708,0x30002e461706,0x67005a3e1610,0x6100563e160f,0x5b00513e160e,0x5d00533f160e,0x3d1502,0x42003831140f,0x48003c301410,0x4d00402f1411,0x4a003e2e1411]
  | 14 => #[0x3b003031100f,0x36002c32100e,0x31002833100d,0x80005390f07,0x3a0f06,0x120011400e02,0x30002c420d07,0x360031420d08,0x3b0035420d09,0x4e0041410c0d,0x530044410c0e,0x530044400c0e,0x580047400c0f,0x6100483e0b12,0x6400493d0b13,0x6200473c0b13,0x640044390a15,0x690045390a16,0x680044380a16,0x660043370a16,0x590034310817,0x570033300817,0x510031300816,0x4500272f0715,0x3f00242f0714,0x2300112f0611,0x270015300611,0x1e000f300610,0x11000630060f,0x32050c,0x33050b,0x34050a,0x4c000e,0x4c000f,0x4d0010,0x4b0013490217,0x53001c470316,0x53001c460316,0x53001c450316,0x51001c450315,0x520024420413,0x520024410413,0x4f0024410412,0x4f0024400412,0x4a002a3f0510,0x4600293f050f,0x4300283e050f,0x3f00273e050e,0x3200243d060b,0x2c00213d060a,0x27001d3d0609,0x500033d0705,0x3d0704,0x3f0800,0x10000f400902,0x160015410903,0x1c001a410904,0x22001f420905,0x380030440a09,0x3d0034450a0a,0x420037460a0b,0x570044490b0f,0x5700444a0b0f,0x5b00474a0b10]
  | 15 => #[0x5b00474b0b10,0x6000494b0b11,0x6b00504f0c13,0x7000524f0c14,0x700052500c14,0x750053500c15,0x7c0059530d16,0x81005a530d17,0x810060540f16,0x7b005e540f15,0x6e0059501012,0x6800564f1011,0x6300534e1010,0x4a004249110b,0x4a004248110b,0x44003e48110a,0x44003e47110a,0x3f0039471109,0x3f0039461109,0x1a0019421203,0x130012411202,0xa000a411201,0xa000a401201,0x401200,0x3c1304,0xe000d3c1305,0x1400123b1306,0x1f001d3b1307,0x5100473a140e,0x57004c3a140f,0x84006c3f1515,0x8b0070401516,0x8d0073491616,0x8d00734a1616,0x4f004848170b,0x49004348170a,0x43003e471709,0x6a005b391612,0x6600583a1611,0xb000b401501,0x401500,0x3f1500,0x38003136140c,0x3d003535140d,0x42003934140e,0x60004c2b1315,0x5e004a2a1315,0x5c0048291315,0x5f0048291116,0x580043291115,0x4800382d1012,0x4000322d1011,0x4300352e1011,0x3b002e2e1010,0x3e00312f1010,0x1f0019340f0b,0x180013350f0a,0x10000c360f09,0x180014370f09,0x370f08,0x3c0e03,0x3d0e02,0x3e0e01,0x180017410d03]
  | 16 => #[0x1f001d410d04,0x1f001d420d04,0x250022420d05,0x3f0037430c0a,0x44003b430c0b,0x49003e430c0c,0x5b0047420b10,0x5b0047410b10,0x600049410b11,0x65004a410b12,0x6800473e0a14,0x6d00493e0a15,0x6b00483d0a15,0x6c00433a0917,0x6b0042390917,0x690041380917,0x600039350817,0x5e0038340817,0x51002e320716,0x39001f310613,0x33001c310612,0x18000a32050f,0x4000032050e,0x33050d,0x35040a,0x360409,0x370408,0x390305,0x3a0305,0x3a0304,0x3b0304,0x3b0303,0x3c0302,0x400200,0x70006410201,0xc000a420202,0x10000d430203,0x150009450105,0x190009450106,0x190009460106,0x1c0009460107,0x1f0009470108,0x4a000b,0x4b000c,0x4c000d,0x390009500116,0x4b00134e0217,0x56001c4c0317,0x56001c4b0317,0x56001c4a0317,0x53001c4a0316,0x580024470415,0x580024460415,0x550024460414,0x550024450414,0x53002b430512,0x50002b420511,0x4c002b420510,0x47002f40060e,0x43002e40060d,0x41002d3f060d,0x3c002b3f060c,0x2d00243e0709,0x2700203e0708]
  | 17 => #[0x21001c3e0707,0x1b00173e0706,0x3f0802,0x3f0801,0x10000f410902,0x1c001a420904,0x380030450a09,0x3d0034460a0a,0x420037470a0b,0x5700444b0b0f,0x5b00474c0b10,0x6b0050500c13,0x700052510c14,0x6e00594f1012,0x6800564e1011,0x1a0019411203,0x900073d1304,0x1700163d1305,0x1b00193c1306,0x2500223c1307,0x55004b3c140e,0x5b004f3c140f,0x5d00513d140f,0x85006d421515,0x8b0070431516,0x8d00734b1616,0x8d00734c1616,0x4f004849170b,0x49004349170a,0x43003e481709,0x6e005e3b1612,0x6f005f3c1612,0x69005b3c1611,0x6b005d3d1611,0x6500583d1610,0x35002e35140c,0x3b003234140d,0x37002f33140d,0x40003633140e,0x3d003432140e,0x45003a32140f,0x400034301010,0x24001e350f0b,0x1f0019360f0a,0x3d0e03,0x250022410d05,0x2b0027410d06,0x3f0037420c0a,0x44003b410c0b,0x49003e410c0c,0x5b0047400b10,0x5900453f0b10,0x5e00473f0b11,0x6500453c0a14,0x6300443b0a14,0x6800463b0a15,0x6600453a0a15,0x5b0035320817,0x4d002b300716,0x4a002a2f0716,0x33001b2f0613,0x2b00172f0612,0x30050f,0xf000431050f]
  | 18 => #[0x31050e,0x32050d,0x34040a,0x350409,0x360408,0x4a000c,0x4b000d,0x3900094e0116,0x56001c490317,0x56001c480317,0x56001c470317,0x580024440415,0x550024430414,0x550024420414,0x53002b410512,0x53002b400512,0x50002b400511,0x42002c3e060e,0x3e002b3e060d,0x3900293e060c,0x3600273d060c,0x2900203d0709,0x23001c3d0708,0x1c00163d0707,0x1300103d0706,0x3e0802,0x3e0801,0x3f0900,0x400900,0x90009400901,0x230020420a05,0x280025420a06,0x280025430a06,0x2e0029430a07,0x33002d430a08,0x33002d440a08,0x48003c460b0c,0x48003c470b0c,0x4d003f470b0d,0x4d003f480b0d,0x520042480b0e,0x520042490b0e,0x62004c4c0c11,0x67004e4c0c12,0x67004e4d0c12,0x6b00504e0c13,0x770057510d15,0x770057520d15,0x7c0059520d16,0x83005e540e17,0x860062550f17,0x810060550f16,0x78005e521014,0x73005c511013,0x5a004e4c110e,0x5a004e4b110e,0x55004a4b110d,0x55004a4a110d,0x4f00464a110c,0x4f004649110c,0x2e002b451206,0x2e002b441206,0x270025441205,0x270025431205]
  | 19 => #[0x21001f431204,0x21001f421204,0x3d1302,0x3d1303,0x44003c3a140c,0x4a00423a140d,0x83006b3e1515,0x920076481617,0x7a00622f1617,0x7c0063301617,0x7d0065311617,0x780062321616,0x7a0063331616,0x750060341615,0x770062351615,0x72005f361614,0x740060371614,0x6d005c371613,0x6f005e381613,0x45003f3f150a,0x3f003a3f1509,0x3800353f1508,0x3b0038401508,0x350032401507,0x2f002d401506,0x290027401505,0x220021401504,0x1b001a401503,0x130013401502,0xa00093d1404,0xf000e3c1405,0x1c001a3c1406,0x1500133b1406,0x20001e3b1407,0x2500213a1408,0x2a0025391409,0x2f002938140a,0x34002d37140b,0x46003b33130f,0x4b003f321310,0x48003c311310,0x4e0040301311,0x5300432f1312,0x5000412e1312,0x5800472e1313,0x5600452d1313,0x5b00482c1314,0x64004b281117,0x5d0046281116,0x550040291015,0x5700422a1015,0x50003d2a1014,0x52003f2b1014,0x4b00392b1013,0x4d003c2c1013,0x4600362c1012,0x38002c2e0f10,0x3b002e2f0f10,0x3300272f0f0f,0x36002b300f0f,0x2d0023300f0e,0x310027310f0e,0x27001e310f0d,0x2b0022320f0d]
  | 20 => #[0x25001e330f0c,0x1d0016340e0b,0x160010350e0a,0xc0008360e09,0x160011370e09,0x370e08,0xf000b380e08,0x380e07,0x390e06,0x3a0e05,0x3b0e05,0x3b0e04,0x3c0e04,0x3d0d02,0x3e0d01,0x3f0d00,0x400d00,0xa000a400d01,0x110011410d02,0x180017410c03,0x1e001c410c04,0x1e001c420c04,0x240022420c05,0x2a0027420c06,0x2f002b430c07,0x35002f430c08,0x3a0033430c09,0x3e0036430b0a,0x430039430b0b,0x48003c430b0c,0x4d003f430b0d,0x520042420b0e,0x570044420b0f,0x590043420a10,0x590043410a10,0x5e0045410a11,0x620047410a12,0x620047400a12,0x670048400a13,0x6500473f0a13,0x6a00483f0a14,0x6500433e0914,0x6a00443e0915,0x6800433d0915,0x6600423c0915,0x6b00433c0916,0x6900423b0916,0x6800413a0916,0x64003c3a0816,0x69003d3a0817,0x67003c390817,0x65003c380817,0x64003b370817,0x5e0034360717,0x5c0033350717,0x5a0032340717,0x580031330717,0x53002f330716,0x4c0028320616,0x450025310615,0x39001c310514,0x330019310513,0x2d0016310512,0x250012310511]
  | 21 => #[0x1c000c310510,0x110005310410,0xb000232040f,0x32040e,0x33040d,0x33040c,0x34030c,0x34030b,0x35030a,0x360309,0x370308,0x370307,0x380306,0x390306,0x390205,0x3a0205,0x3a0204,0x3b0204,0x3b0203,0x3c0202,0x3d0202,0x3d0201,0x3e0201,0x3e0100,0x3f0100,0x400100,0x60005410101,0xa0007420102,0xe0009430103,0x120009430104,0x120009440104,0x440005,0x450005,0x450006,0x460006,0x460007,0x470008,0x480009,0x49000a,0x370009500114,0x380009500115,0x4b00134f0217,0x56001c4e0317,0x56001c4d0317,0x5b0024490416,0x5b0024480416,0x580024480415,0x5a002c460514,0x5a002c450514,0x57002c450513,0x57002c440513,0x4f0031410610,0x4b003041060f,0x4b003040060f,0x3f002f3f070c,0x3a002d3f070b,0x35002a3f070a,0x3200273e070a,0x1500123e0805,0xa00083e0804,0x3e0803,0x2e0029440a07,0x48003c480b0c,0x4d003f490b0d]
  | 22 => #[0x5200424a0b0e,0x62004c4d0c11,0x67004e4e0c12,0x67004e4f0c12,0x770057530d15,0x78005e511014,0x73005c501013,0x3e1302,0x4900413c140c,0x4f00463c140d,0x85006d411515,0x9200764b1617,0x7f0066321617,0x800067331617,0x820068341617,0x7c0064341616,0x7d0066351616,0x7f0067361616,0x780063361615,0x7a0064371615,0x7b0066381615,0x770063391614,0x7200613a1613,0x7400623b1613,0x47004240150a,0x41003d401509,0x41003d411509,0x3b0038411508,0x350032411507,0x2f002d411506,0x290027411505,0x220021411504,0x3c1404,0x3b1405,0xa00083a1406,0x1b00183a1407,0x20001d391408,0x250021381409,0x2b002637140a,0x30002a36140b,0x41003631130f,0x46003a301310,0x4b003e2f1311,0x49003b2e1311,0x4e003f2d1312,0x5300432c1313,0x5900472b1314,0x5700452a1314,0x3e0031300f10,0x39002e310f0f,0x34002a320f0e,0x2f0026330f0d,0x2a0022340f0c,0x22001b350e0b,0x1d0017360e0a,0x10000390e07,0x3a0e06,0x110011400d02,0x240022410c05,0x2a0027410c06,0x2f002b420c07,0x35002f420c08,0x3a0033420c09,0x3e0036420b0a]
  | 23 => #[0x430039410b0b,0x48003c410b0c,0x4d003f410b0d,0x520042410b0e,0x520042400b0e,0x570044400b0f,0x590043400a10,0x5700423f0a10,0x5c00443f0a11,0x5f00443e0a12,0x6200453d0a13,0x6000443c0a13,0x6200413c0914,0x6000403b0914,0x6500413b0915,0x6300403a0915,0x61003f390915,0x660041390916,0x640040380916,0x5f0039370816,0x62003a360817,0x560030320717,0x54002f310717,0x52002d300717,0x480025300616,0x4500242f0616,0x3f00212f0615,0x3300182f0514,0x2c00152f0513,0x2400102f0512,0x1b000b2f0511,0x20000e300511,0x150008300510,0x300410,0x30040f,0x31040f,0x31040e,0x32040d,0x32040c,0x33030c,0x33030b,0x34030a,0x350309,0x360308,0x3700094f0114,0x3800094f0115,0x3800094e0115,0x5b0024470416,0x5b0024460416,0x5b0024450416,0x580024450415,0x5a002c430514,0x5a002c420514,0x57002c420513,0x57002c410513,0x4d00303f0610,0x49002f3f060f,0x47002e3e060f,0x39002a3d070c,0x3400273d070b,0x2e00243d070a,0x900073d0805,0x3d0804,0x3f0a00]
  | 24 => #[0x400a00,0x90009400a01,0x100010400a02,0x170016410a03,0x1d001b410a04,0x230020410a05,0x230021420b05,0x290026420b06,0x2f002a430b07,0x34002e430b08,0x390032440b09,0x3e0036450b0a,0x430039450b0b,0x430039460b0b,0x49003e460c0c,0x49003e470c0c,0x4e0041470c0d,0x4e0041480c0d,0x530044480c0e,0x580047490c0f,0x5d00494a0c10,0x5d00494b0c10,0x62004c4b0c11,0x64004f4b0d11,0x6900514c0d12,0x6900514d0d12,0x6e00534d0d13,0x6e00534e0d13,0x7200554e0d14,0x7200554f0d14,0x7700574f0d15,0x770057500d15,0x79005b500e15,0x79005b510e15,0x7e005c510e16,0x7e005c520e16,0x83005e520e17,0x83005e530e17,0x860062540f17,0x860062530f17,0x880065531017,0x830063531016,0x830063521016,0x7d0061521015,0x7d0061511015,0x78005e501014,0x74005e501113,0x74005e4f1113,0x6f005b4f1112,0x6f005b4e1112,0x6a00584e1111,0x6a00584d1111,0x6500554d1110,0x6500554c1110,0x5f00524b110f,0x5a004e4a110e,0x56004c49120d,0x50004849120c,0x50004848120c,0x4b004348120b,0x4b004347120b,0x45003f47120a,0x45003f46120a,0x3f003a461209]
  | 25 => #[0x3a0035451208,0x340030441207,0x2e002b431206,0x1a0019411303,0x130012411302,0xb000a401301,0x401300,0x3f1300,0x3e1301,0x2900263b1408,0x2e00293a1409,0x3600303a140a,0x3d00373a140b,0x6700583b1511,0x6e005e3c1512,0x7400613c1513,0x7600633d1513,0x7b00663d1514,0x7d00683e1514,0x920076441617,0x920076451617,0x920076461617,0x920076471617,0x81006c4a1614,0x7000614a1611,0x6a005d4a1610,0x6000564a170e,0x5a005249170d,0x54004d49170c,0x49004347170a,0x360033451707,0x1b001b421703,0x140013411702,0xb000b401701,0x5800492b1713,0x6600532a1715,0x76005f2b1717,0x74005d2b1617,0x76005e2c1617,0x77005f2d1617,0x7900612e1617,0x770060311616,0x6000543b1510,0x5c00513c150f,0x56004c3c150e,0x58004e3d150e,0x52004a3d150d,0x4e00473e150c,0x4800423e150b,0x130013401402,0xb000b401401,0x401400,0x3f1400,0x3f1401,0x3e1401,0x3e1402,0x3d1402,0x3d1403,0x240020381309,0x2a002437130a,0x2f002936130b,0x2b002535130b,0x34002d35130c,0x30002934130c]
  | 26 => #[0x39003134130d,0x36002e33130d,0x3b003232130e,0x4300382f1310,0x4c003d2d1212,0x4a003b2c1212,0x5200412c1213,0x620048281017,0x5b0043281016,0x5d0045291016,0x55003f2a0f15,0x4e003a2a0f14,0x50003c2b0f14,0x4800372b0f13,0x4b00392c0f13,0x4300332c0f12,0x4600352d0f12,0x3e002f2d0f11,0x4100322e0f11,0x3600292e0e10,0x39002c2f0e10,0x3000252f0e0f,0x340028300e0f,0x2b0020300e0e,0x2f0024310e0e,0x24001c310e0d,0x290020320e0d,0x1e0016320e0c,0x23001b330e0c,0x160010330e0b,0x70003360d09,0x370d08,0xc0008380d08,0x380d07,0x390d06,0x3a0d05,0x3b0d04,0x3c0d04,0x3c0d03,0x3d0c02,0x3e0c01,0x3f0c00,0x400c00,0xa0009400c01,0x110011400c02,0x110011410c02,0x170016410b03,0x1e001c410b04,0x230021410b05,0x290026410b06,0x2f002a420b07,0x34002e420b08,0x390032420b09,0x3d0034420a0a,0x420037410a0b,0x47003a410a0c,0x4b003d410a0d,0x50003f410a0e,0x50003f400a0e,0x550041400a0f,0x57003f400910,0x55003e3f0910,0x5a00403f0911,0x5c00403e0912]
  | 27 => #[0x5f00403d0913,0x5d003f3c0913,0x5f003c3c0814,0x5d003b3b0814,0x61003c3b0815,0x60003b3a0815,0x5e003a390815,0x62003b390816,0x61003a380816,0x5d0035380716,0x5b0034370716,0x5f0035370717,0x53002b330617,0x51002a320617,0x4f0029310617,0x4d0027300617,0x470021300517,0x41001f300516,0x3f001e2f0516,0x39001b2f0515,0x3600192e0515,0x27000f2e0414,0x1f000b2e0413,0x1400052e0412,0x1b00092f0412,0x2f0311,0x2f0310,0x300310,0x30030f,0x31030e,0x31030d,0x32030d,0x32030c,0x33020c,0x33020b,0x34020b,0x34020a,0x35020a,0x350209,0x360209,0x360208,0x370208,0x370107,0x380106,0x390106,0x390105,0x3a0105,0x3a0104,0x3b0104,0x3b0103,0x3c0102,0x3d0102,0x3d0101,0x3e0001,0x3e0000,0x3f0000,0x400000,0x410001,0x420002,0x430003,0x430004,0x440004,0x460008,0x470009]
  | 28 => #[0x48000a,0x49000b,0x4a000d,0x4b000e,0x4c0010,0x3100094c0110,0x3300094d0111,0x3400094d0112,0x3500094e0113,0x3700094e0114,0x4500134e0214,0x4700134e0215,0x4900134e0216,0x53001c4d0316,0x5e00244b0417,0x5e00244a0417,0x5e0024490417,0x5e0024480417,0x64002c480517,0x64002c470517,0x61002c470516,0x61002c460516,0x61002c450516,0x5e002c450515,0x5e002c440515,0x5e002c430515,0x5f0033430614,0x5f0033420614,0x5b0032420613,0x5b0032410613,0x570032410612,0x570032400612,0x560037400711,0x5000353f0710,0x4c00343f070f,0x4a00333e070f,0x4500313e070e,0x41002f3e070d,0x3c002d3e070c,0x3b002e3d080c,0x36002a3d080b,0x3000273d080a,0x2b00233d0809,0x24001e3d0808,0x1e00193d0807,0x1700133d0906,0xc00093d0905,0x3d0904,0xb000a3e0904,0x3e0903,0x3e0902,0x3e0901,0x3f0901,0x3f0b00,0x400b00,0x90009400b01,0x110010400b02,0x3a0033440c09,0x3f0037450c0a,0x44003b450c0b,0x44003b460c0b,0x4b0040460d0c,0x4b0040470d0c,0x500043470d0d]
  | 29 => #[0x500043480d0d,0x550047480d0e,0x5a0049490d0f,0x5f004c4a0d10,0x5f004c4b0d10,0x6500514b0e11,0x6a00544c0e12,0x6a00544d0e12,0x6f00564d0e13,0x6f00564e0e13,0x7400594e0e14,0x7400594f0e14,0x79005b4f0e15,0x810060510f16,0x810060520f16,0x860062520f17,0x880065541017,0x840066531116,0x840066521116,0x7f0064521115,0x7f0064511115,0x7a0061511114,0x7a0061501114,0x71005e4e1212,0x6b005a4e1211,0x6b005a4d1211,0x6600574d1210,0x6600574c1210,0x6100534b120f,0x5b00504b120e,0x5b00504a120e,0x56004c4a120d,0x46004046130a,0x40003b461309,0x3a0036451308,0x340031441307,0x2e002c441306,0x2e002c431306,0x280026431305,0x210020421304,0x3e00383a150b,0x45003e3a150c,0x4c00433a150d,0x5200483a150e,0x58004d3a150f,0x86006e3f1615,0x8d0073401616,0x8d0073411616,0x920076421617,0x920076431617,0x7d006a4b1713,0x7700674b1712,0x7100634b1711,0x7100634a1711,0x6c005f4a1710,0x66005b4a170f,0x5e004d2b1614,0x6600532b1615,0x6400512a1615,0x6d00582b1616,0x70005d361514,0x72005e371514,0x6c005a371513,0x6e005c381513]
  | 30 => #[0x690059391512,0x6500563a1511,0x3e00393f1409,0x3800343f1408,0x3b0037401408,0x350032401407,0x2f002c401406,0x280026401405,0x210020401404,0x1a001a401403,0x3b1305,0x800063a1306,0x1900173a1307,0x1f001b391308,0x2f002834120c,0x38002f34120d,0x34002c33120d,0x3a003032120e,0x3f003431120f,0x440038301210,0x4200352f1210,0x49003c2f1211,0x4700392e1211,0x5f0045280f17,0x580040280f16,0x5a0042290f16,0x53003d290f15,0x52003c2a0e15,0x4b00372a0e14,0x4d00392b0e14,0x4600342b0e13,0x4800362c0e13,0x4100302c0e12,0x4300332d0e12,0x3b002d2d0e11,0x3e002f2e0e11,0x2e00222f0d0f,0x310025300d0f,0x28001e300d0e,0x2c0021310d0e,0x220019310d0d,0x27001d320d0d,0x1b0013320d0c,0x210019330d0c,0x12000c330d0b,0x1a0013340d0b,0x13000d350d0a,0x360c09,0x370c08,0x70004380c08,0x380c07,0x390c06,0x3a0c05,0x3b0c04,0x3c0c04,0x3c0c03,0x3d0b02,0x3e0b01,0x110010410b02,0x280025410a06,0x2e0029420a07,0x33002d420a08,0x380030420a09,0x3c003242090a]
  | 31 => #[0x40003541090b,0x45003741090c,0x4a003a41090d,0x4e003c41090e,0x4e003c40090e,0x53003e40090f,0x51003a40080f,0x55003b400810,0x53003a3f0810,0x57003b3f0811,0x5a003b3e0812,0x5c003c3d0813,0x5900363d0713,0x5700353c0713,0x5b00363c0714,0x5900353b0714,0x5e00363b0715,0x5c00363a0715,0x5a0035390715,0x5e0036390716,0x58002f380616,0x56002e370616,0x5b002f370617,0x59002e360617,0x57002d350617,0x4f0025340517,0x4d0024330517,0x4b0023320517,0x490022310517,0x3f001a300417,0x3a0018300416,0x3700172f0416,0x3100142f0415,0x23000a2e0315,0x1b00072e0314,0xe00022e0313,0x2e0312,0x600002f0312,0x2f0211,0x2f0210,0x300210,0x30020f,0x31020e,0x31010d,0x32010d,0x32010c,0x33010c,0x33010b,0x34010b,0x34010a,0x35010a,0x350109,0x360109,0x360108,0x370008,0x370007,0x380006,0x390006,0x390005,0x3a0005,0x3a0004,0x3b0004,0x3b0003,0x3c0002]
  | 32 => #[0x3d0002,0x3d0001,0x26000949010b,0x2b00094a010d,0x2d00094b010e,0x3c00134c0210,0x3c00134d0210,0x3e00134d0211,0x4100134d0212,0x4300134e0213,0x4c001c4e0313,0x4e001c4e0314,0x51001c4e0315,0x53001c4e0316,0x5b00244d0416,0x5e00244d0417,0x5e00244c0417,0x64002c4c0517,0x64002c4b0517,0x64002c4a0517,0x64002c490517,0x690033480617,0x690033470617,0x660033470616,0x660033460616,0x660033450616,0x620033450615,0x66003a440715,0x66003a430715,0x620039430714,0x620039420714,0x5e0039420713,0x5e0039410713,0x5a0038410712,0x5a0038400712,0x59003d400811,0x4e00383f080f,0x4c00373e080f,0x4800353e080e,0x4300333e080d,0x4500363e090d,0x4000333e090c,0x3d00303d090c,0x38002d3d090b,0x3200293d090a,0x2c00253d0909,0x2600203d0908,0x20001c3d0a07,0x1800153d0a06,0xe000b3d0a05,0x3d0a04,0xd000b3e0a04,0x3e0a03,0x3e0a02,0x3e0a01,0x3f0a01,0x3b0035440d09,0x400039450d0a,0x46003d450d0b,0x46003d460d0b,0x4c0042460e0c,0x4c0042470e0c,0x510045470e0d,0x510045480e0d]
  | 33 => #[0x560049480e0e,0x5b004c490e0f,0x60004f4a0e10,0x60004f4b0e10,0x6c00574d0f12,0x7100594d0f13,0x7100594e0f13,0x76005c4e0f14,0x76005c4f0f14,0x7b005e4f0f15,0x7b005e500f15,0x7b005e510f15,0x830063511016,0x880065521017,0x8a0068541117,0x8a0068531117,0x810066521215,0x810066511215,0x7b0064511214,0x7b0064501214,0x760061501213,0x7600614f1213,0x71005e4f1212,0x6700594c1310,0x6200554b130f,0x5c00514b130e,0x5c00514a130e,0x57004d4a130d,0x57004d49130d,0x51004949130c,0x51004948130c,0x4b004448130b,0x4b004447130b,0x46004047130a,0x2f002c441406,0x2f002c431406,0x280026431405,0x210020421404,0x1a001a411403,0x130013411402,0x2a00273b1508,0x2f002a3a1509,0x3700313a150a,0x7500633c1613,0x7700653d1613,0x7d00683d1614,0x7e006a3e1614,0x84006d3e1615,0x8e0075491716,0x8800724a1715,0x82006e4a1714,0x82006e4b1714,0x46003b2e1610,0x4e00412e1611,0x4b003f2d1611,0x5300452d1612,0x5100432c1612,0x5900492c1613,0x5700472b1613,0x7c0062311517,0x75005e311516,0x770060321516,0x780061331516,0x74005e341515]
  | 34 => #[0x750060351515,0x57004d3d140e,0x5100483d140d,0x4e00463e140c,0x4800413e140b,0x44003e3f140a,0x1a0019401303,0x130012401302,0x3f1301,0x400023a1206,0x1800153a1207,0x1e001a391208,0x23001e381209,0x28002337120a,0x2d002736120b,0x29002335120b,0x33002b35120c,0x4800392f1111,0x5c0041280e17,0x55003d280e16,0x57003e290e16,0x50003a290e15,0x4b00362b0d14,0x4300302b0d13,0x4600332c0d13,0x3e002d2c0d12,0x4100302d0d12,0x39002a2d0d11,0x3c002c2e0d11,0x3300262e0d10,0x3700292f0d10,0x2b001f2f0c0f,0x2f0022300c0f,0x25001a300c0e,0x29001e310c0e,0x1f0015310c0d,0x24001a320c0d,0x170010320c0c,0x1e0016330c0c,0xe0008330c0b,0x170010340c0b,0xf0009350c0a,0x360b09,0x370b08,0x380b08,0x380b07,0x390b06,0x3a0b05,0x3b0b04,0x3c0b04,0x3c0b03,0x3d0a02,0x100010410a02,0x22001f410905,0x270023410906,0x2d0027420907,0x32002b420908,0x37002f420909,0x35002d420809,0x3a002f42080a,0x3f003241080b,0x43003441080c,0x48003641080d,0x4c003841080e]
  | 35 => #[0x4a003440070e,0x4e003540070f,0x520037400710,0x5400363f0711,0x5700363e0712,0x5500303d0613,0x5300303c0613,0x5700303c0614,0x55002f3b0614,0x5a00303b0615,0x58002f3a0615,0x510028390515,0x550029390516,0x530028380516,0x510027370516,0x550028370517,0x530027360517,0x510026350517,0x48001e340417,0x46001d330417,0x44001c320417,0x41001b310417,0x380013310317,0x350012300317,0x300010300316,0x2d000f2f0316,0x27000c2f0315,0xd00012e0215,0x2e0214,0x2e0213,0x2e0112,0x2f0112,0x2f0111,0x2f0110,0x300110,0x30010f,0x31010e,0x31000e,0x31000d,0x32000d,0x32000c,0x33000c,0x33000b,0x34000b,0x34000a,0x35000a,0x350009,0x360009,0x360008,0x150009440105,0x1f0009460108,0x210009470109,0x2b001248020a,0x2e001349020b,0x3100134a020c,0x3400134a020d,0x3400134b020d,0x3700134b020e,0x3c001b4b030e,0x40001b4c030f,0x43001b4c0310,0x43001b4d0310,0x46001b4d0311,0x49001c4d0312]
  | 36 => #[0x5200244e0413,0x5500244e0414,0x5800244e0415,0x5e002c4e0515,0x61002c4e0516,0x61002c4d0516,0x64002c4d0517,0x6900334c0617,0x6900334b0617,0x6900334a0617,0x690033490617,0x6e003a490717,0x6e003a480717,0x6e003a470717,0x6a003a470716,0x6a003a460716,0x6a003a450716,0x66003a450715,0x6a0040440815,0x6a0040430815,0x66003f430814,0x66003f420814,0x62003e420813,0x62003e410813,0x5d003e410812,0x600042410912,0x600042400912,0x5c0041400911,0x51003c3f090f,0x4e003b3e090f,0x4a00383e090e,0x4700383e0a0d,0x4200353e0a0c,0x3f00333d0a0c,0x39002f3d0a0b,0x34002b3d0a0a,0x2e00273d0a09,0x2700223d0a08,0x22001e3d0b07,0x1a00173d0b06,0xf000d3d0b05,0x3d0b04,0xe000c3e0b04,0x3e0b03,0x3e0b02,0x3f0b01,0x3c0036440e09,0x41003a450e0a,0x47003e450e0b,0x47003e460e0b,0x520047480f0d,0x58004b480f0e,0x5d004e490f0f,0x6200514a0f10,0x6200514b0f10,0x6700544b0f11,0x6c00574c0f12,0x6e00594d1012,0x73005c4d1013,0x73005c4e1013,0x78005e4e1014,0x78005e4f1014,0x7d00614f1015,0x7d0061501015]
  | 37 => #[0x8a0068521117,0x8c006b541217,0x8c006b531217,0x860069531216,0x860069521216,0x7d0066511314,0x7d0066501314,0x770063501313,0x7700634f1313,0x7200604f1312,0x7200604e1312,0x6d005c4e1311,0x6d005c4d1311,0x6700594d1310,0x58004e49140d,0x52004a49140c,0x52004a48140c,0x4c004548140b,0x4c004547140b,0x47004147140a,0x47004146140a,0x41003c461409,0x3b0037451408,0x350032441407,0x46003f3a160c,0x4d00443a160d,0x53004a3a160e,0x59004f3a160f,0x68005a3b1611,0x940078461717,0x940078471717,0x940078481717,0x1f001b34160a,0x2b002534160b,0x27002133160b,0x31002b33160c,0x2d002732160c,0x37002f32160d,0x34002c31160d,0x3d003431160e,0x3a003130160e,0x42003930160f,0x4000362f160f,0x48003d2f1610,0x75005d2d1517,0x77005e2e1517,0x7900602f1517,0x7a0061301517,0x6a0058371413,0x6c005a381413,0x680057391412,0x6300553a1411,0x43003d3f130a,0x3d00383f1309,0x3700333f1308,0x3a0036401308,0x340031401307,0x2e002c401306,0x280026401305,0x210020401304,0x3f1201,0x3b1205,0x22001d381109,0x27002137110a]
  | 38 => #[0x2c002536110b,0x28002135110b,0x31002935110c,0x2d002634110c,0x36002d34110d,0x4600372f1011,0x520039280d16,0x54003b290d16,0x4d0036290d15,0x4f00382a0d15,0x4800332a0d14,0x4800322b0c14,0x40002d2b0c13,0x43002f2c0c13,0x3b002a2c0c12,0x3e002c2d0c12,0x3600262d0c11,0x3900292e0c11,0x3000232e0c10,0x3400262f0c10,0x28001b2f0b0f,0x2c001f300b0f,0x220017300b0e,0x26001b310b0e,0x1b0012310b0d,0x210017320b0d,0x13000b320b0c,0x1a0012330b0c,0x60002330b0b,0x13000c340b0b,0x90004350b0a,0x360a09,0x370a08,0x380a08,0x380a07,0x390a06,0x3a0a05,0x3b0a04,0x3c0a04,0x3c0a03,0x3d0902,0x21001e410805,0x260022410806,0x2c0026420807,0x310029420808,0x2f0027420708,0x34002a420709,0x38002d42070a,0x3d002f41070b,0x41003141070c,0x46003341070d,0x4a003441070e,0x4f0031400610,0x5100313f0611,0x5300313e0612,0x4f002a3e0512,0x51002a3d0513,0x4f00293c0513,0x53002a3c0514,0x5100293b0514,0x55002a3b0515,0x5300293a0515,0x4b0021390415,0x4e0021390416]
  | 39 => #[0x4d0021380416,0x4a0020370416,0x4e0021370417,0x4c0020360417,0x420017350317,0x3f0016340317,0x3d0015330317,0x3b0014320317,0x2b000b310217,0x28000a300217,0x220008300216,0x1e00062f0216,0x2f0116,0x2f0115,0x2e0115,0x2e0114,0x2e0113,0x2e0013,0x2e0012,0x2f0012,0x2f0011,0x2f0010,0x300010,0x30000f,0x3e0101,0x240012460208,0x270019470308,0x2b001a470309,0x2b001a480309,0x2f001a48030a,0x2f001a49030a,0x32001b49030b,0x36001b4a030c,0x39001b4a030d,0x39001b4b030d,0x4100234b040e,0x4400234c040f,0x4800234c0410,0x4800234d0410,0x4b00244d0411,0x4f00244d0412,0x53002b4d0512,0x57002c4e0513,0x5a002c4e0514,0x6200334e0615,0x6600334e0616,0x6600334d0616,0x6900334d0617,0x6e003a4c0717,0x6e003a4b0717,0x6e003a4a0717,0x720041490817,0x720041480817,0x720041470817,0x6e0040470816,0x6e0040460816,0x6e0040450816,0x6d0045450915,0x6d0045440915,0x6d0045430915,0x690045430914,0x690045420914,0x640044420913,0x640044410913]
  | 40 => #[0x5e0045400a11,0x5300403f0a0f,0x51003e3e0a0f,0x4c003b3e0a0e,0x48003b3e0b0d,0x4300383e0b0c,0x4000353d0b0c,0x3b00313d0b0b,0x35002d3d0b0a,0x2f00293d0b09,0x2900233d0b08,0x23001f3d0c07,0x1b00183d0c06,0x11000f3d0c05,0x3d0c04,0xf000d3e0c04,0x3e0c03,0x3e0c02,0x3f0c01,0x32002e430f07,0x370033430f08,0x3d0037440f09,0x42003b450f0a,0x480040450f0b,0x480040460f0b,0x4d0043460f0c,0x4d0043470f0c,0x520047470f0d,0x54004948100d,0x59004c48100e,0x5e005049100f,0x6300534a1010,0x6300534b1010,0x6800564b1011,0x6e00594c1012,0x74005e4e1113,0x7a00614e1114,0x7a00614f1114,0x7f00644f1115,0x7f0064501115,0x840066511116,0x8d006e531317,0x88006c531316,0x88006c521316,0x820069521315,0x820069511315,0x7300624e1412,0x6e005e4e1411,0x6e005e4d1411,0x68005a4d1410,0x68005a4c1410,0x6300564b140f,0x5d00524b140e,0x5d00524a140e,0x58004e4a140d,0x3b0038451508,0x350032441507,0x2f002d441506,0x2f002d431506,0x290027431505,0x220021421504,0x1b001a411503,0x130013411502,0x1700153b1606]
  | 41 => #[0x22001f3b1607,0x2b00283b1608,0x30002b3a1609,0x3700323a160a,0x3f00393a160b,0x8e0075411716,0x940078421717,0x940078431717,0x940078441717,0x940078451717,0x3b1604,0x3a1604,0x3a1605,0x391605,0x391606,0x381606,0x371607,0x160012371608,0xb0008361608,0x1d001a361609,0x170013351609,0x24002035160a,0x6b00552b1516,0x72005a2b1517,0x74005c2c1517,0x75005d321416,0x77005f331416,0x72005c341415,0x73005d351415,0x6f005b361414,0x71005c371414,0x56004b3d130e,0x5000473d130d,0x4d00443e130c,0x4700403e130b,0x2e002b401206,0x270025401205,0x21001f401204,0x1a0019401203,0x130012401202,0x3d1102,0x3d1103,0x500043d1104,0x3c1104,0xc000a3c1105,0x3b1105,0x11000f3b1106,0x3a1106,0x1700143a1107,0x1c0019391108,0x2a002436100b,0x2f002835100c,0x34002b34100d,0x59003d280d17,0x4f0035280c16,0x510037290c16,0x4a0033290c15,0x4c00352a0c15,0x4500302a0c14,0x44002e2b0b14,0x3d00292b0b13,0x3f002b2c0b13,0x3800262c0b12,0x3b00292d0b12]
  | 42 => #[0x3200232d0b11,0x3600262e0b11,0x2d001f2e0b10,0x3100222f0b10,0x2400172f0a0f,0x28001b300a0f,0x1d0013300a0e,0x230017310a0e,0x16000d310a0d,0x1d0013320a0d,0xd0006320a0c,0x16000e330a0c,0x330a0b,0xe0008340a0b,0x350a0a,0x360909,0x370908,0x380908,0x380907,0x390906,0x3a0905,0x3b0904,0x3c0904,0x3c0803,0x3d0802,0x1b0019410704,0x20001d410705,0x250021410706,0x250021420706,0x2a0024420707,0x2e0025420608,0x320027420609,0x37002942060a,0x3b002b41060b,0x3f002d41060c,0x41002941050d,0x44002a41050e,0x4c002b400510,0x4d002a3f0511,0x4a00233e0412,0x4c00233d0413,0x4a00223c0413,0x4d00223c0414,0x4b00223b0414,0x4f00223b0415,0x45001a3a0315,0x430019390315,0x47001a390316,0x450019380316,0x420018370316,0x460019370317,0x440018360317,0x36000f350217,0x34000e340217,0x31000d330217,0x2e000c320217,0x180003320117,0x120001310117,0x90000300117,0x300116,0x2f0016,0x2f0015,0x2e0015,0x2e0014]
  | 43 => #[0x370108,0x3e0200,0x3f0200,0x230018460307,0x270019460308,0x2a001e470408,0x2e0020470409,0x2e0020480409,0x32002148040a,0x32002149040a,0x36002249040b,0x3a00224a040c,0x4100294a050d,0x4100294b050d,0x44002a4b050e,0x48002a4c050f,0x4c002b4c0510,0x4c002b4d0510,0x50002b4d0511,0x5700324d0612,0x5b00324e0613,0x5f00334e0614,0x66003a4e0715,0x6a003a4e0716,0x6a003a4d0716,0x6e003a4d0717,0x7200414c0817,0x7200414b0817,0x7200414a0817,0x750047490917,0x750047480917,0x750047470917,0x710046470916,0x710046460916,0x74004b450a16,0x70004a450a15,0x70004a440a15,0x70004a430a15,0x6b0049430a14,0x6b0049420a14,0x670048420a13,0x670048410a13,0x600049400b11,0x5500433f0b0f,0x5200413e0b0f,0x4d003e3e0b0e,0x4a003d3e0c0d,0x45003a3e0c0c,0x4200373d0c0c,0x3c00333d0c0b,0x37002f3d0c0a,0x30002a3d0c09,0x2a00253d0c08,0x2400203d0d07,0x1c00193d0d06,0x1200103d0d05,0x3d0d04,0x10000f3e0d04,0x3e0d03,0x3e0d02,0x3f0d01,0x190018410f03,0x20001e410f04,0x260024410f05]
  | 44 => #[0x260024420f05,0x2c0029420f06,0x32002f431007,0x380034431008,0x3e0038441009,0x43003d45100a,0x49004145100b,0x49004146100b,0x4e004546100c,0x4e004547100c,0x54004947100d,0x5f005249110f,0x6500554a1110,0x6500554b1110,0x6a00584b1111,0x6f005b4c1112,0x6f005b4d1112,0x74005e4d1113,0x7b00644f1214,0x8100664f1215,0x810066501215,0x860069511216,0x8c006b521217,0x8d006e541317,0x84006b521415,0x84006b511415,0x7e0068511414,0x7e0068501414,0x790065501413,0x7900654f1413,0x7300624f1412,0x5e00544a150e,0x59004f4a150d,0x59004f49150d,0x53004b49150c,0x53004b48150c,0x4d004648150b,0x4d004647150b,0x47004247150a,0x47004246150a,0x41003d461509,0x3c1604,0x1100103c1605,0x7e006a3d1714,0x80006c3e1714,0x85006f3e1715,0x8700703f1715,0x8e0075401716,0x130013411602,0xb000b411601,0x3e1600,0x3d1601,0x3c1602,0x3b1603,0x4f00412c1512,0x5700472c1513,0x5500452b1513,0x5d004b2b1514,0x6400502b1515,0x62004f2a1515,0x73005a2d1417,0x75005c2e1417,0x77005d2f1417,0x78005f301417]
  | 45 => #[0x7a0060311417,0x73005c311416,0x6d0059361314,0x6f005a371314,0x690056371313,0x6b0058381313,0x660055391312,0x6200533a1311,0x4f00463d120d,0x4c00433e120c,0x46003f3e120b,0x42003c3f120a,0x3c00373f1209,0x3600323f1208,0x3a0035401208,0x340030401207,0x1a0019401103,0x120012401102,0x3f1101,0x3c1004,0xa00083c1005,0x10000e3b1006,0x1600123a1007,0x1b0017391008,0x20001b381009,0x25002037100a,0x330029340f0d,0x4300342f0f11,0x560039280c17,0x4b0031280b16,0x4e0033290b16,0x46002f290b15,0x4900312a0b15,0x42002c2a0b14,0x41002a2b0a14,0x3900252b0a13,0x3c00272c0a13,0x3400222c0a12,0x3700252d0a12,0x2f001f2d0a11,0x3200222e0a11,0x29001b2e0a10,0x2d001f2f0a10,0x1f00132f090f,0x24001730090f,0x19000e30090e,0x1f001331090e,0x10000831090d,0x19000f32090d,0x32090c,0x11000933090c,0x33090b,0x5000134090b,0x35090a,0x35080a,0x360809,0x370808,0x380808,0x380807,0x390806,0x3a0805,0x3b0704,0x3c0704,0x3c0703]
  | 46 => #[0x3d0702,0x80008400601,0xf000e400602,0xf000e410602,0x150013410603,0x1a0017410604,0x1f001b410605,0x24001f410606,0x23001d420506,0x270020420507,0x2c0022420508,0x300024420509,0x34002642050a,0x39002741050b,0x3d002841050c,0x3d002341040d,0x41002341040e,0x480023400410,0x44001b3f0311,0x44001b3e0312,0x45001b3d0313,0x43001a3c0313,0x46001a3c0314,0x44001a3b0314,0x48001a3b0315,0x3c00113a0215,0x390011390215,0x3c0011390216,0x3a0010380216,0x380010370216,0x290007370117,0x270006360117,0x230006350117,0x200005340117,0x1c0004330117,0x320017,0x310017,0x300017,0x300016,0x370207,0x380206,0x390206,0x80007410401,0xe000d420402,0x130011430403,0x180015430404,0x180015440404,0x1d0018440405,0x21001a450406,0x23001d450506,0x270020460507,0x2c0022460508,0x2c0022470508,0x300024470509,0x300024480509,0x34002648050a,0x34002649050a,0x39002749050b,0x3d00284a050c,0x43002e4a060d,0x43002e4b060d,0x47002f4b060e,0x4b00304c060f,0x4f00314c0610]
  | 47 => #[0x4f00314d0610,0x5600374d0711,0x5a00384d0712,0x5e00394e0713,0x6200394e0714,0x6a00404e0815,0x6e00404e0816,0x6e00404d0816,0x7200414d0817,0x7500474d0917,0x7500474c0917,0x7500474b0917,0x7500474a0917,0x79004c4a0a17,0x79004c490a17,0x79004c480a17,0x79004c470a17,0x74004b470a16,0x74004b460a16,0x770050450b16,0x73004f450b15,0x73004f440b15,0x73004f430b15,0x6e004e430b14,0x6e004e420b14,0x69004c420b13,0x69004c410b13,0x62004c400c11,0x5600453f0c0f,0x5400443e0c0f,0x4f00413e0c0e,0x4b003f3e0d0d,0x46003c3e0d0c,0x4300393d0d0c,0x3e00353d0d0b,0x3800313d0d0a,0x32002c3d0d09,0x2b00263d0d08,0x2500213d0e07,0x1d001a3d0e06,0x1300113d0e05,0x3d0e04,0x11000f3e0e04,0x3e0e03,0x3e0e02,0x3f0e01,0x401000,0xa000a401001,0x120012401002,0x190018411003,0x20001f411004,0x260024421005,0x2c002a421006,0x2c002a431006,0x380034441008,0x3f0039441109,0x44003e45110a,0x4a004246110b,0x4f004646110c,0x4f004647110c,0x55004a47110d,0x55004a48110d,0x5a004e48110e,0x5a004e49110e]
  | 48 => #[0x5f00524a110f,0x6600574b1210,0x6b005a4b1211,0x6b005a4c1211,0x71005e4c1212,0x71005e4d1212,0x7600614e1213,0x8d006e551317,0x8f0071551417,0x8a006e551416,0x8a006e541416,0x84006b541415,0x84006b531415,0x7e0068521414,0x790065511413,0x7a0067511513,0x750063501512,0x6f00604f1511,0x69005c4e1510,0x69005c4d1510,0x6400584d150f,0x6400584c150f,0x5e00544c150e,0x5e00544b150e,0x59004f4b150d,0x53004b4a150c,0x4d004649150b,0x47004248150a,0x41003d471509,0x3b0038461508,0x350032451507,0x2f002d441606,0x290027431605,0x220021431604,0x220021421604,0x1b001a421603,0x33002f3b1609,0x5b00503a170f,0x69005b3b1711,0x7700653c1713,0x7800663d1713,0x8e00754a1716,0x8800724b1715,0x6c005f4b1710,0x5a00524a170d,0x220021441604,0x1b001a431603,0x130013421602,0x32002b31150d,0x3b003331150e,0x38003030150e,0x41003730150f,0x3e00342f150f,0x47003b2f1510,0x4400392e1510,0x4a003d2d1511,0x5200432d1512,0x5f004d2c1514,0x6900532b1416,0x7200592c1417,0x78005d311317,0x73005b321316,0x75005c331316,0x70005a341315]
  | 49 => #[0x72005b351315,0x650053391212,0x6100513a1211,0x5d004f3b1210,0x59004c3c120f,0x55004a3d120e,0x4800413f120b,0x42003b3f110a,0x3c00363f1109,0x3600313f1108,0x390035401108,0x330030401107,0x2d002a401106,0x270025401105,0x20001f401104,0x3f1000,0x3f1001,0x3e1001,0x3e1002,0x3d1003,0x200013d1004,0x1700153c0f06,0xe000c3b0f06,0x1b00183b0f07,0x1f001b3a0f08,0x24001f390f09,0x280022380f0a,0x2d0026370f0b,0x310029360f0c,0x300027360e0c,0x34002a350e0d,0x39002e340e0e,0x3d0031330e0f,0x420034320e10,0x3f0031310e10,0x440034300e11,0x4800372f0e12,0x4600352e0e12,0x4b00372e0d13,0x4800352d0d13,0x4d00382c0d14,0x52003a2b0d15,0x520035280b17,0x47002d280a16,0x4a002f290a16,0x43002a290a15,0x45002c2a0a15,0x3e00282a0a14,0x3d00262b0914,0x3500202b0913,0x3800232c0913,0x30001e2c0912,0x3300202d0912,0x2b001a2d0911,0x2e001e2e0911,0x2500172e0910,0x2500162f0810,0x1a000d2f080f,0x20001230080f,0x12000830080e,0x1a000e31080e,0x5000131080d,0x13000a32080d,0x9000333080c]
  | 50 => #[0x34080b,0x34070b,0x35070a,0x360709,0x370709,0x370708,0x380708,0x380707,0x390706,0x3a0705,0x3b0705,0x3b0604,0x3c0604,0x3c0603,0x3d0602,0x3e0601,0x3f0600,0x3f0500,0x400500,0x80008400501,0xe000d410502,0x140012410503,0x190016410504,0x190016420504,0x1e001a420505,0x21001a420406,0x26001c430407,0x2a001e430408,0x2e0020430409,0x32002143040a,0x36002243040b,0x32001b43030b,0x36001b43030c,0x39001b43030d,0x3c001b42030e,0x40001b42030f,0x43001b420310,0x43001b410310,0x3e0013410211,0x410013410212,0x410013400212,0x430013400213,0x4100133f0213,0x4300133f0214,0x3300093e0114,0x3500093e0115,0x3300093d0115,0x3100093c0115,0x3200093c0116,0x3000093b0116,0x2e00083a0116,0x3a0016,0x3a0017,0x390017,0x380017,0x370017,0x360017,0x350017,0x340017,0x330017,0x330016,0x320016,0x310015,0x310014]
  | 51 => #[0x310113,0x310112,0x310111,0x310110,0x32020f,0x32020e,0x33020d,0x34020c,0x80008410501,0xe000d420502,0x140012430503,0x190016430504,0x190016440504,0x1e001a440505,0x1e001a450505,0x24001f460606,0x290022460607,0x2e0025470608,0x320027480609,0x37002949060a,0x3b002b4a060b,0x3d002f4a070b,0x4100314b070c,0x4600334c070d,0x4a00344c070e,0x4a00344d070e,0x4e00354d070f,0x5200374e0710,0x59003d4e0811,0x59003d4f0811,0x5d003e4f0812,0x62003e4f0813,0x62003e500813,0x66003f500814,0x690045500914,0x6d0045500915,0x710046500916,0x79004c4f0a17,0x79004c4e0a17,0x79004c4d0a17,0x7c00514d0b17,0x7c00514c0b17,0x7c00514b0b17,0x7c00514a0b17,0x7700504a0b16,0x770050490b16,0x770050480b16,0x7a0055480c16,0x750053480c15,0x750053470c15,0x750053460c15,0x700052460c14,0x700052450c14,0x6b0050450c13,0x6b0050440c13,0x690051430d12,0x64004f420d11,0x5f004c420d10,0x5f004c410d10,0x5a0049410d0f,0x510045400e0d,0x4f00433f0e0d,0x4a00403f0e0c,0x44003c3f0e0b]
  | 52 => #[0x3f00383f0e0a,0x3c00353e0e0a,0x3600303e0e09,0x30002b3e0e08,0x2900263e0e07,0x22001f3e0e06,0x1b00193e0f05,0x1200103e0f04,0x3e0f03,0x3e0f02,0x3f0f02,0x3f0f01,0x20001f411104,0x270025421105,0x2d002a421106,0x2d002a431106,0x330030431107,0x390035431108,0x390035441108,0x45003f45120a,0x4b004346120b,0x50004846120c,0x50004847120c,0x56004c47120d,0x56004c48120d,0x5b005048120e,0x5b005049120e,0x61005349120f,0x6100534a120f,0x6600574a1210,0x6d005c4c1311,0x7200604c1312,0x7200604d1312,0x7700634e1313,0x7d00664f1314,0x820069501315,0x8a006e531416,0x8f0071531417,0x8f0071541417,0x910073551517,0x8b0070551516,0x8b0070541516,0x85006d541515,0x85006d531515,0x80006a521514,0x5f00554c160e,0x48004347160a,0x42003e461609,0x360033451607,0x3d1703,0xd000c3d1704,0x3c1704,0x1200113c1705,0x1800163b1706,0x2300203b1707,0x2c00283b1708,0x3400303b1709,0x30002c3a1709,0x3800333a170a,0x40003a3a170b,0x4700403a170c,0x4e00453a170d,0x54004b3a170e,0x30002933150c]
  | 53 => #[0x2c002532150c,0x36002e32150d,0x76005c301317,0x690056381213,0x4e00443d110d,0x4b00423e110c,0x45003d3e110b,0x4700403f110b,0x260024401005,0x20001f401004,0x190018401003,0x3d0f04,0x800063c0f05,0x270021380e0a,0x2b0024370e0b,0x3d002e310d10,0x410031300d11,0x4600342f0d12,0x4300322e0d12,0x4f00372b0c15,0x4e0031280a17,0x3e0026290915,0x4100282a0915,0x3a00232a0914,0x2b00192c0812,0x2f001c2d0812,0x2600152d0811,0x2a00192e0811,0x2000122e0810,0x13000931070e,0x31070d,0xa000332070d,0x33070c,0x380608,0x380607,0x390606,0x3a0605,0x3b0605,0x3e0501,0x130011410403,0x180015410404,0x180015420404,0x1d0018420405,0x270019430308,0x2b001a430309,0x2f001a43030a,0x37001342020e,0x39001342020f,0x3c0013420210,0x3c0013410210,0x340009400112,0x350009400113,0x3400093f0113,0x3500093f0114,0x3d0015,0x3c0015,0x3c0016,0x3b0016,0x110001320116,0x310115,0x310114,0x1a0005310214,0x100002310213,0x310212]
  | 54 => #[0x310211,0x310310,0x32030f,0x32030e,0x33030d,0x34040b,0x3b0504,0x3b0503,0x3c0502,0x3d0502,0x3d0501,0x3e0600,0x400600,0x80008410601,0xf000e420602,0x150013430603,0x1a0017430604,0x1a0017440604,0x20001d440705,0x20001d450705,0x250021450706,0x250021460706,0x2a0024460707,0x2f0027470708,0x34002a480709,0x38002d49070a,0x3f00324a080b,0x4300344b080c,0x4800364c080d,0x4c00384c080e,0x4c00384d080e,0x51003a4d080f,0x55003b4e0810,0x57003f4e0910,0x5c00414e0911,0x5c00414f0911,0x6000424f0912,0x6400444f0913,0x640044500913,0x6b0049500a14,0x70004a500a15,0x74004b500a16,0x7c00514f0b17,0x7c00514e0b17,0x7e00564d0c17,0x7e00564c0c17,0x7e00564b0c17,0x7e00564a0c17,0x7a00554a0c16,0x7a0055490c16,0x7c0059480d16,0x770057480d15,0x770057470d15,0x770057460d15,0x720055460d14,0x720055450d14,0x6e0053450d13,0x6e0053440d13,0x6a0054430e12,0x650051420e11,0x60004f420e10,0x60004f410e10,0x5b004c410e0f,0x5b004c400e0f]
  | 55 => #[0x560049400e0e,0x5000453f0f0d,0x4b00413f0f0c,0x45003d3f0f0b,0x4000393f0f0a,0x3d00363e0f0a,0x3700313e0f09,0x31002c3e0f08,0x2a00273e0f07,0x2300203e0f06,0x1c001a3e1005,0x1200113e1004,0x3e1003,0x3f1002,0x340030431207,0x3a0035431208,0x3a0035441208,0x3f003a441209,0x62005549130f,0x6200554a130f,0x6700594a1310,0x6700594b1310,0x6d005c4b1311,0x8a006e521416,0x7000614f1611,0x6a005d4e1610,0x6a005d4d1610,0x6500594d160f,0x3e1702,0x1c0018361509,0x150011351509,0x23001e35150a,0x1e001934150a,0x2a002434150b,0x25001f33150b,0x7300592e1317,0x75005b2f1317,0x700059351215,0x6c0056361214,0x6d0058371214,0x670054371213,0x5b004d3b1110,0x58004b3c110f,0x5400483d110e,0x3500313f1008,0x380034401008,0x32002f401007,0x2c002a401006,0x1a00173b0e07,0x1e001a3a0e08,0x22001d390e09,0x37002b340d0e,0x3b002e330d0f,0x400031320d10,0x4800342e0c13,0x4500312d0c13,0x4a00342c0c14,0x430028280916,0x45002a290916,0x35001e2a0814,0x3800212b0814,0x30001b2b0813,0x33001e2c0813,0x19000c2e0710]
  | 56 => #[0x1f00102f0710,0x1200072f070f,0x5000130070e,0x360609,0x370609,0x370608,0x3b0505,0x3c0504,0x3c0503,0x400400,0x80007400401,0xe000d410402,0x1b0015420305,0x1f0017420306,0x230018430307,0x2e001343020b,0x31001343020c,0x34001343020d,0x310009420110,0x310009410110,0x330009410111,0x340009410112,0x3f0014,0x3e0014,0x3e0015,0x170003330116,0x200008310215,0x22000b310313,0x1a0007310312,0xe0002310311,0x34040c,0x3b0603,0x3c0602,0x3d0601,0x90008410701,0xf000f420702,0x150014430703,0x1b0019430704,0x1b0019440704,0x310029470808,0x35002d480809,0x3a002f49080a,0x4a003a4c090d,0x4e003c4c090e,0x4e003c4d090e,0x53003e4d090f,0x670048500a13,0x770050500b16,0x7e00564e0c17,0x81005a4b0d17,0x81005a4a0d17,0x7c00594a0d16,0x7c0059490d16,0x740059460e14,0x740059450e14,0x6f0056450e13,0x6f0056440e13,0x620051410f10,0x5d004e410f0f,0x5d004e400f0f,0x58004b400f0e,0x520047400f0d,0x3800323e1009,0x32002d3e1008]
  | 57 => #[0x2b00273e1007,0x2400213e1006,0x120012411002,0x20001f421004,0x3f0039451109,0x44003e46110a,0x4a004247110b,0x4f004648110c,0x55004a49110d,0x810066531215,0x88006c541316,0x7a0067501513,0x7500634f1512,0x6f00604e1511,0x69005c4c1510,0x1b001a411603,0x1900183d1605,0x1d001b3c1606,0x2700243c1607,0x2f002b3c1608,0x3600323c1609,0x3d00383c160a,0x44003e3c160b,0x4b00433c160c,0x5100493c160d,0x57004e3c160e,0x6000553d170f,0x6e00603e1711,0x7400643e1712,0x7500653f1712,0x7b00693f1713,0x82006e401714,0x82006e411714,0x880072411715,0x880072421715,0x8e0075431716,0x8e0075441716,0x940078491717,0x9400784a1717,0x9400784b1717,0x8e00754b1716,0x8e00754c1716,0x8800724c1715,0x8800724d1715,0x82006e4d1714,0x7d006a4d1713,0x7700674d1712,0x7100634c1711,0x6c005f4c1710,0x66005b4c170f,0x66005b4b170f,0x6000564b170e,0x5a00524b170d,0x54004d4a170c,0x5400462e1512,0x5900492d1513,0x60004f2d1514,0x6800542d1515,0x6f00582d1516,0x6d00562d1416,0x6e00582e1416,0x7b0061321417,0x7d0062331417,0x7d0061341317]
  | 58 => #[0x76005d341316,0x78005f351316,0x790060361316,0x73005c361315,0x75005e371315,0x77005f381315,0x72005d391314,0x6e005b3a1313,0x70005c3b1313,0x6800563b1212,0x6a00583c1212,0x6400543c1211,0x6600563d1211,0x6000523d1210,0x6200543e1210,0x5d00503e120f,0x57004c3e120e,0x59004e3f120e,0x54004a3f120d,0x4e00453f120c,0x50004840120c,0x4b004340120b,0x45003f40120a,0x44003e40110a,0x3f0039401109,0x3f0039411109,0x390035411108,0x330030411107,0x2d002a411106,0x270025411105,0x3d1002,0x1400113a0f07,0x190015390f08,0x1f001a380f09,0x24001e370f0a,0x290022360f0b,0x2e0026350f0c,0x2c0024350e0c,0x310027340e0d,0x2d0024330e0d,0x36002b330e0e,0x320027320e0e,0x3a002e320e0f,0x37002b310e0f,0x3c002f300e10,0x4100322f0e11,0x2a001a2f0910,0x290019300810,0x25001731080f,0x20001332080e,0x1a001033080d,0x14000c34080c,0xd000635080b,0x35070b,0x36070a,0x390707,0x3a0706,0x3d0603,0xe000d400502,0x1e001a410505,0x23001d410506,0x26001c420407,0x2a001e420408,0x2e0020420409]
  | 59 => #[0x32002142040a,0x36002241040b,0x32001b41030b,0x36001b41030c,0x39001b41030d,0x3c001b41030e,0x3c001b40030e,0x40001b40030f,0x43001b400310,0x40001b3f0310,0x3c00133f0211,0x3c00123e0212,0x3d00123d0213,0x3b00123c0213,0x3d00123c0214,0x2f00093c0114,0x2c00083b0114,0x2e00093b0115,0x2c00083a0115,0x290008390115,0x2c0008390116,0x290007380116,0x370016,0x2f0014,0x2f0113,0x300111,0x31020f,0x32020d,0x32020c,0x4100314a070c,0x4600334b070d,0x4e00354c070f,0x5200374d0710,0x59003d4d0811,0x5d003e4e0812,0x62003e4e0813,0x66003f4e0814,0x6900454f0914,0x6d00454f0915,0x6d00454e0915,0x7100464e0916,0x79004c4c0a17,0x79004c4b0a17,0x7c0051490b17,0x7c0051480b17,0x7c0051470b17,0x770050470b16,0x770050460b16,0x7a0055450c16,0x750053450c15,0x750053440c15,0x700052430c14,0x700052420c14,0x6b0050420c13,0x6b0050410c13,0x690051410d12,0x690051400d12,0x64004f400d11,0x5d004b3f0d10,0x5800483f0d0f,0x5600463e0d0f,0x5100433e0d0e,0x4d00413e0e0d,0x47003d3e0e0c]
  | 60 => #[0x45003b3d0e0c,0x3f00373d0e0b,0x3900323d0e0a,0x33002d3d0e09,0x2c00273d0e08,0x1400123d0f05,0x820069531315,0x85006d521515,0x80006a511514,0x3c0038451608,0x360033441607,0x1a00183d1705,0x1e001c3c1706,0x2700253c1707,0x30002c3c1708,0x3700333c1709,0x3e00393c170a,0x45003f3c170b,0x4c00453c170c,0x52004a3c170d,0x58004f3c170e,0x7b0060331317,0x6c00593a1213,0x6e005a3b1213,0x5200483f110d,0x4d00443f110c,0x4f004640110c,0x4a004240110b,0x260024411005,0x22001c370e0a,0x270020360e0b,0x3a002c300d10,0x3f002f2f0d11,0x1a000e32070e,0x15000b33070d,0xe000634070c,0x390607,0x3a0606,0x1d0018410405,0x21001a410406,0x270019420308,0x2b001a420309,0x2f001a42030a,0x37001340020e,0x39001340020f,0x3c0013400210,0x3900133f0210,0x3000093e0112,0x2f00093d0113,0x2d00093c0113,0x3a0015,0x390015,0x390016,0x380016,0x2f0114,0x800002f0214,0x2f0213,0x2f0212,0x300211,0x31030f,0x4300344a080c,0x4800364b080d,0x51003a4c080f,0x55003b4d0810]
  | 61 => #[0x57003f4d0910,0x5c00414d0911,0x6000424e0912,0x6400444e0913,0x6900454e0914,0x6b00494e0a14,0x6b00494f0a14,0x70004a4f0a15,0x70004a4e0a15,0x74004b4e0a16,0x7e0056490c17,0x7e0056480c17,0x7e0056470c17,0x7a0055470c16,0x7a0055460c16,0x7c0059450d16,0x770057450d15,0x770057440d15,0x720055430d14,0x720055420d14,0x6e0053420d13,0x6e0053410d13,0x6a0054410e12,0x6a0054400e12,0x650051400e11,0x5f004d3f0e10,0x59004a3f0e0f,0x5700483e0e0f,0x5200453e0e0e,0x4e00433e0f0d,0x48003f3e0f0c,0x46003d3d0f0c,0x4000383d0f0b,0x3a00333d0f0a,0x34002e3d0f09,0x2d00293d0f08,0x2600223d0f07,0x1e001b3d0f06,0x1500133d1005,0x3f003a451209,0x7000614e1611,0x5f004d2d1414,0x6600512d1415,0x79005f321317,0x75005d381215,0x71005b391214,0x6100523e1110,0x5c004e3e110f,0x56004a3e110e,0x58004c3f110e,0x380034411008,0x32002f411007,0x2c002a411006,0x12000f3a0e07,0x180014390e08,0x1d0018380e09,0x330028330d0e,0x300025320d0e,0x38002b320d0f,0x350028310d0f,0x20001231070f,0x35060b,0x36060a,0x3d0503]
  | 62 => #[0xe000d400402,0x1b0015410305,0x1f0017410306,0x230018420307,0x2e001341020b,0x31001341020c,0x34001341020d,0x37001341020e,0x310009400110,0x2e00093f0110,0x3000093f0111,0x3c0014,0x3b0014,0x3b0015,0x1600042f0215,0x1700052f0313,0x300311,0x33040b,0x4a003a4b090d,0x53003e4c090f,0x73004f4e0b15,0x7700504e0b16,0x81005a480d17,0x81005a470d17,0x7c0059470d16,0x7c0059460d16,0x740059430e14,0x740059420e14,0x6f0056420e13,0x6f0056410e13,0x60004f3f0f10,0x5b004c3f0f0f,0x59004a3e0f0f,0x5300473e0f0e,0x35002f3d1009,0x2e002a3d1008,0x2700233d1007,0x1f001c3d1006]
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
  k < 4006 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4000 : ∀ i : Fin 6, validPacked (4000+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4006) : validPacked i := by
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
  have hh := validCert_4000 ⟨i-4000,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨64,32,78,6⟩
def refs0 : Array ℕ := #[0xb000a00090008000700060006000500050004000300030002000200010000,0x19001800170016001500140013001200110010000f000f000e000e000d000c,0x23002300230022002100200020001f001e001e001d001d001c001b001a0019,0x2a002a002a002a002900290029002900290028002700270026002500250024,0x2e002d002d002d002c002c002b002b002b002b002b002b002b002b002b002b,0x3500340034003300330033003200310031003000300030002f002f002f002e,0x440043004200410040003f003e003d003c003b003a00390038003700360035,0x5200510050004f004e004e004d004c004b004a004900480047004600450045,0x5c005c005b005a005a00590059005800570056005500540053005300520052,0x6500650064006400630063006200620061006100600060005f005f005e005d,0x6e006e006d006d006c006b006b006a006a0069006800680067006600660065,0x74007400730073007300720072007100710071007000700070006f006f006e,0x7a007900780078007800780077007700770077007600760076007500750075,0x8100800080007f007f007f007e007e007e007d007c007c007b007a007a007a,0x8a008a00890089008800870086008600850084008300830082008200810081,0x97009600950095009400940093009200910090008f008e008e008d008c008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0xbe00be00be00be00bd00bd00bc00bb00bb00bb00ba00b900b900b800b700b6,0xc200c100c100c100c100c000c000c000c000c000bf00bf00bf00bf00bf00be,0xc800c700c700c600c600c600c500c500c400c400c400c300c300c300c200c2,0xd000cf00cf00ce00ce00ce00cd00cd00cc00cb00ca00ca00c900c900c800c8,0xd900d900d800d800d700d600d500d500d400d300d200d200d100d100d000d0,0xe400e300e200e200e100e100e000df00df00de00de00dd00dd00dc00db00da,0xef00ef00ee00ed00ec00eb00eb00ea00e900e800e700e700e600e500e400e4,0xf700f700f600f600f500f500f400f400f300f300f200f200f100f100f000f0,0x100010000ff00ff00fe00fe00fe00fd00fd00fc00fb00fa00fa00f900f900f8,0x105010501050105010501050105010501040104010301030103010201020101,0x108010701070106010601060105010501050105010501050105010501050105,0x11201110110010f010e010e010d010c010c010b010a010a0109010901080108,0x11e011d011c011c011b011b011a011a01190118011701160115011401130112,0x12a012a0129012901280128012701260125012401230122012201210120011f,0x13501350134013301330132013201310130012f012e012d012c012c012b012a,0x13d013d013c013c013b013b013a013a01390139013801380137013701360136,0x147014701470146014501450144014301430142014101410140013f013f013e,0x150014f014f014f014e014e014e014d014d014c014b014b014a014a01490148,0x158015701570156015601550154015401540153015301530152015201510150,0x15d015c015c015b015b015b015a015a015a0159015901590158015801580158,0x16601660165016501640164016301620161016101600160015f015e015d015d,0x17501740173017201710170016f016e016d016c016b016a0169016801670167,0x18101810180017f017e017d017c017b017a0179017801780177017701760175,0x18a018a01890189018801870186018601850185018401840183018301820182,0x191019101910191019001900190018f018f018e018d018d018d018c018b018a,0x195019501950194019401930193019301930193019201920192019201920191,0x19e019d019d019c019c019b019a019901980198019701970197019601960196,0x1a801a701a701a601a601a601a501a501a401a301a301a201a101a001a0019f,0x1b301b301b201b101b001b001af01af01ae01ad01ac01ac01ab01aa01a901a9,0x1bc01bc01bb01ba01b901b801b801b701b701b601b601b501b401b4]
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

def localPhase1 : Phase := ⟨64,32,84,6⟩
def refs1 : Array ℕ := #[0x1c501c401c301c201c1000600060005000501c001bf01bf01be01be01bd0000,0x1900180017001601cb01ca01c901c801c701c6000f000f000e000e000d000d,0x1d001d000230022002100200020001f01cf01cf01ce01ce01cd01cc001a0019,0x2b002b002b002b01d301d3002900290029002800270027002701d201d201d1,0x2e002d002d002d01d501d501d401d401d401d4002b002b002b002b002b002b,0x350034003400330033003300320032003201d701d701d701d6002f002f002e,0x440043004200410040003f003e003d003c01dd01dc01db01da01d901d80035,0x1e300510050004f004e004e004d004c004b004a01e201e101e001df01de01de,0x1e601e6005b005a005a00590059005800570056005501e501e401e401e301e3,0x650065006400640063006300620062006100610060006001e901e901e801e7,0x6e006e006d006d006c006b006b006a006a006901ed01ed01ec01eb01eb01ea,0x74007400730073007301f001f001ef01ef01ef01ee00700070006f006f006e,0x7a007900780078007800780077007700770077007600760076007500750075,0x8100800080007f007f007f007e007e007e007d007d007d01f201f101f101f1,0x8a008a00890089008800870086008600850084008300830082008200810081,0x970096009500950094009400930092009101f701f601f501f501f401f3008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0xbe00be00be00be00bd00bd00bc00bb00bb00bb00ba00b900b900b800b700b6,0xc200c100c100c100c100c000c000c000c000c000bf00bf00bf00bf00bf00be,0xc800c700c700c600c600c600c500c500c400c400c400c300c300c300c200c2,0xd000cf00cf00ce00ce00ce00cd00cd00cc00cb00ca00ca00c900c900c800c8,0xd900d900d800d800d700d600d500d500d400d401fa01fa01f901f901f800d0,0xe400e300e200e200e100e100e000df00df00de00de00dd00dd00dc00db00da,0xef00ef00ee00ed00ec00eb00eb00ea00ea01fe01fd01fd01fc01fb00e400e4,0x200020001ff00f600f500f500f400f400f300f300f200f200f100f100f000f0,0x100010000ff00ff00fe00fe00fe00fd00fd00fc00fb00fa00fa020202020201,0x105010501050105010501050105010501050105020402040204020301020101,0x108010701070106010601060205020502050205020502050105010501050105,0x11201110110010f010e010e010d020902090208020702070206010901080108,0x11e011d011c011c011b011b011a011a020f020e020d020c020b020a01130112,0x215012a0129012901280128012701260125021402130212021202110210011f,0x21a021a0219021801330132013201310130012f012e012e0217021702160215,0x13d013d021e021e021d021d021c021c013901390138013801370137021b021b,0x147014701470146014501450222022102210220021f021f0140013f013f013e,0x228022702270227014e014e014e014d014d014c022602260225022502240223,0x1580157015701570157022a0229022902290153015301530152015201520228,0x22e022d022d015b015b015b015a015a015a022c022c022c022b022b022b0158,0x166016602320232023102310230022f0161016101600160015f015f022e022e,0x23d023c023b023a02390170016f016e02380237023602350234023301670167,0x181018101800243024202410240023f023e017901780178017701770176023d,0x249024902480248024701870186018601850185024602460245024502440244,0x191019101910191019001900190018f018f018e018d018d018d018c018b0249,0x1950195019501950195024a024a024a024a0193019201920192019201920191,0x24f024e024e024d024d019b019a019901990199024c024c024c024b01960196,0x1a801a701a702520252025202510251025001a301a301a201a101a001a001a0,0x25a025a025902580257025701af01af01ae01ad025602560255025402530253,0x1bc01bc01bb025e025d025c025c025b025b01b601b601b501b401b4]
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

def localPhase2 : Phase := ⟨96,32,78,6⟩
def refs2 : Array ℕ := #[0xb000b02610008000800060006026000050004025f025f0002000200010000,0x26a001902690017026800150267026702660266026502650264026402630262,0x24002400240023027002700021026f026e026e026d026c026c026b026b026a,0x2a002a002a002a002a002a002a002a00290029027302730272002600260271,0x2f002d002d002d0274002c002b002b002b002b002b002b002b002b002b002b,0x36027a027a0279027900330278027700310276003000300275002f002f002f,0x4400440042004200400040003e003e003c027c003a003a00380038027b0036,0x52005100500050004e004e0280004c004c004a027f00480048027e027d027d,0x28402840283028202820059028100570057005601e500540053005300520052,0x28d028d028c028b028a028a0289028902880288028702870286028602850285,0x296029602950295029402930293029202920292029102900290028f028e028d,0x770077007600760076029a029a029902990299029802980297029702970296,0x2a0029f029f029f029e029e029d029d029d029c029c029c029b029b029b0077,0x2a702a602a602a502a502a502a402a402a402a302a202a202a102a102a002a0,0x8a02ae008902ad0087008702ac02ac008402ab02aa02aa02a902a802a702a7,0x97009600950095009400940093009200910090008f008e02af008d008b008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb500b500b300b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x2b302b302b302b302b202b202b202b102b102b100b902b002b000b700b700b5,0xc400c400c400c300c300c300c200c200c200c202b502b402b402b402b402b3,0x2bc02bb02bb02ba02ba02b902b802b702b702b702b602b600c500c500c500c4,0x2c602c502c402c302c202c202c102c002c002bf02bf02bf02be02be02bd02bd,0x2d202d102d002d002cf02cf02ce02cd02cc02cb02ca02c902c802c802c702c6,0xe400e300e200e200e100e100e002d702d702d602d602d502d502d402d302d3,0x2dd02dd02dc02db00ed02da00eb02d900e900e802d800e700e600e500e400e4,0x2e800f802e702e602e502e402e302e202e102e102e002e002df02df02de02de,0x10101010100010002ee02ed02ed02ec02ec00fd02eb00fb00fb02ea02e902e8,0x105010501050105010501050105010501040104010301030103010201020101,0x108010701070106010601060105010501050105010501050105010501050105,0x11201110110010f010e010e010d010c010c010b010a010a0109010901080108,0x11e011e02f502f502f402f402f3011a02f2011902f1011702f0011502ef0113,0x12a012a012901290128012802f8012601260124012402f702f702f601200120,0x2fd02fd02fc013302fb02fa02fa01300130012f012e02f9012c012c012b012a,0x3070306030503050304030303020302030103010300030002ff02ff02fe02fe,0x3100310030f030f030e030d030c030b030a030a030903090309030803080307,0x31603150315031501510151015101500150014f031403130313031303120311,0x31d031c031c031b031b031b031a031a03190319031903190318031803170316,0x32303220321032003200320031f031f031f031e031e031e031d031d031d031d,0x166032b0165032a016403290162032803270327032603260325032403230323,0x17501740173017201710170016f016e016d016c016b016a016901680167032c,0x18101810180017f017e017d017c017b017a0179017801780177017701760175,0x33003300189032f01870187032e032e0185032d018401840183018301820182,0x337033703370336033503340334033303330333033203320332018b03310330,0x19801980197033a033a03390339033903390339033803380338033803380337,0x34303420341034103400340033f033e033d033c033c033c033b033b033b0198,0x34c034b034b034a034903490348034703470346034503450344034403440343,0x355035503540354035303530352035103500350034f034f034e034d034c034c,0x1bc035b025e01ba01b901b8035a0359035903580358035703560356]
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

def localPhase3 : Phase := ⟨96,32,84,6⟩
def refs3 : Array ℕ := #[0x1c501c5035d01c201c2000600060260000501c0035c035c01be01be01bd0000,0x26a001902690017036001cb035f035f035e035e026502650264026402630263,0x1d101d100240023027002700021026f001f001f0363036203620361026b026a,0x2b002b002b002b002b002b002a002a00290029027302730273002700270364,0x2f002d002d002d002d01d501d401d401d401d4002b002b002b002b002b002b,0x36027a027a027902790033027802780032036601d701d70365002f002f002f,0x4400440042004200400040003e003e003c003c01dc01dc01da01da03670036,0x1e3005100500050004e004e0280004c004c004a004a01e101e1036903680368,0x36a036a0283028202820059028100570057005601e501e501e401e401e301e3,0x28d028d028c028b028a028a028902890288028802870287036c036c036b036b,0x296029602950295029402930293029202920292037103700370036f036e036d,0x77007700760076007600750075007400740074037202980297029702970296,0x2a0029f029f029f029e029e029d029d029d029c029c029c029b029b029b0077,0x2a702a602a602a502a502a502a402a402a402a302a302a30374037403730373,0x8a02ae008902ad0087008702ac02ac008402ab02aa02aa02a902a802a702a7,0x970096009500950094009400930092009101f701f601f5037601f40375008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb500b500b300b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x2b302b302b302b302b202b202b202b102b102b100b902b002b000b700b700b5,0xc400c400c400c300c300c300c200c200c200c202b502b402b402b402b402b3,0x2bc02bb02bb02ba02ba02b902b802b702b702b702b602b600c500c500c500c4,0x2c602c502c402c302c202c202c102c002c002bf02bf02bf02be02be02bd02bd,0x2d202d102d002d002cf02cf02ce02cd02cc02cc037a037903780378037702c6,0xe400e300e200e200e100e100e002d702d702d602d602d502d502d402d302d3,0x2dd02dd02dc02db00ed02da00eb02d900ea01fe037b01fd01fc01fb00e400e4,0x37d0201037c02e602e502e402e302e202e102e102e002e002df02df02de02de,0x10101010100010002ee02ed02ed02ec02ec00fd02eb00fb00fb037f037e037d,0x105010501050105010501050105010501050105020402040204020301020101,0x108010701070106010601060205020502050205020502050105010501050105,0x11201110110010f010e010e010d020902090208020702070206010901080108,0x11e011e02f502f502f402f402f3011a0382020f0381020d0380020b02ef0113,0x215012a012901290128012802f8012601260214021403840384038302100120,0x38703870386021802fb02fa02fa01300130012f012e03850217021702160215,0x3070306038c038c038b038a03890389030103010300030002ff02ff03880388,0x3100310030f030f030e030d030d038f038e038e038d038d0309030803080307,0x15401530153015301510151015101500150014f039303920392039203910390,0x31d031c031c0396039603960395039503940319031903190318031803180154,0x39b039a0399032003200320031f031f031f039803980398039703970397031d,0x166032b0232039f0231039e022f039d03270327032603260325039c039b039b,0x23d023c023b023a02390170016f016e0238023702360235023402330167032c,0x181018101800243024202410240023f023e017901780178017701770176023d,0x3a203a2024803a103a00187032e032e0185032d024602460245024502440244,0x337033703370336033503340334033303330333033203320332018b033103a2,0x198019801970197019701960196019601960339033803380338033803380337,0x3a703a603a503a503a40340033f033e033e03a303a303a3019a019a033b0198,0x34c034b034b03ab03aa03aa03a903a803a803460345034503440344034403a7,0x3b203b203b103b103b003b0035203510350035003af03af03ae03ad03ac03ac,0x1bc035b025e025e025d025c03b403b303b303580358035703560356]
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

def localPhase4 : Phase := ⟨64,32,90,6⟩
def refs4 : Array ℕ := #[0x1c501c401c301c201c103b903b903b803b803b703b601bf01be01be01bd03b5,0x3c003bf03be03bd01cb01ca01c901c801c701c603bc03bc03bb03bb03ba03ba,0x1d001d001d003c503c403c303c303c201cf01cf01ce01ce01cd01cc03c103c0,0x2b002b002b002b01d301d301d301d301d303c703c603c6002701d201d201d1,0x3c903c803c8002d01d501d501d401d401d401d401d401d401d401d401d401d4,0x3cc03cb03cb03ca03ca003300320032003201d701d701d701d601d601d603c9,0x3d203d103d003cf03ce03cd003e003d003c01dd01dc01db01da01d901d803cc,0x1e303d703d603d503d403d403d3004c004b004a01e201e101e001df01de01de,0x1e601e603db03da03da03d903d903d800570056005501e501e401e401e301e3,0x1ea01ea03dd03dd03dc03dc00620062006100610060006001e901e901e801e7,0x3de006e006d006d006c006b006b006a006a006901ed01ed01ec01eb01eb01ea,0x74007400730073007301f001f001ef01ef01ef01ee01ee01ee03df03df03de,0x1f103e103e003e003e003e00077007700770077007600760076007500750075,0x8100800080007f007f007f007e007e007e007d007d007d01f201f101f101f1,0x3e403e403e303e303e200870086008600850084008300830082008200810081,0x970096009500950094009400930092009101f701f601f501f501f401f30375,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0xbe00be00be00be00bd00bd00bc00bb00bb00bb00ba00b900b900b800b700b6,0xc200c100c100c100c100c000c000c000c000c000bf00bf00bf00bf00bf00be,0xc800c700c700c600c600c600c500c500c400c400c400c300c300c300c200c2,0x1f803e603e603e503e500ce00cd00cd00cc00cb00ca00ca00c900c900c800c8,0xd900d900d800d800d700d600d500d500d400d401fa01fa01f901f901f801f8,0x3e903e803e703e700e100e100e000df00df00de00de00dd00dd00dc00db00da,0xef00ef00ee00ed00ec00eb00eb00ea00ea01fe01fd01fd01fc01fb03e903e9,0x200020001ff01ff03ec03ec03eb03eb03ea00f300f200f200f100f100f000f0,0x3ee03ee03ed03ed00fe00fe00fe00fd00fd00fc00fb00fa00fa020202020201,0x2050205010501050105010501050105010501050204020402040203020303ef,0x3f103f003f00106010601060205020502050205020502050205020502050205,0x3f503f403f303f2010e010e010d020902090208020702070206020603f103f1,0x3fa03f903f803f803f7011b011a011a020f020e020d020c020b020a03f603f5,0x215021503fe03fe03fd03fd03fc0126012502140213021202120211021003fb,0x21a021a021902180218040204020401040003ff012e012e0217021702160215,0x4060406021e021e021d021d021c021c040504050404040404030403021b021b,0x40c040c040c040b040a040a0222022102210220021f021f0409040804080407,0x228022702270227040f040f040f040e040e040d022602260225022502240223,0x22b0412041204120412022a0229022902290411041104110410041004100228,0x22e022d022d041404140414041304130413022c022c022c022b022b022b022b,0x419041904180418023102310230022f041704170416041604150415022e022e,0x23d023c023b023a02390420041f041e041d041c041b023502340233041a041a,0x429042904280427042604250240023f023e042404230423042204220421023d,0x249024902480248024703a0042c042c042b042b042a02460245024502440244,0x191019101910191019001900190018f018f018e018d018d018d018c018b0249,0x42e042e042e042e0195024a024a024a024a024a042d042d042d042d042d0191,0x24f024e024e024d024d04320431043004300430042f024c024c024b024b024b,0x4390438043804370437043702510251025004360436043504340433043301a0,0x43e025a0259025802570257043d043d043c043b043a043a0255025402530253,0x3b503b5044304430442025e025d025c025c025b025b044104410440043f043f]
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

def localPhase5 : Phase := ⟨96,32,90,6⟩
def refs5 : Array ℕ := #[0x1c501c5035d01c201c203b903b9044503b803b70444035c01be01be01bd03b5,0x44a03c0044903be036001cb035f035f035e035e044804480447044704460446,0x1d101d101d101d0044c044c03c4044b001f001f03630362036203610361044a,0x2b002b002b002b002b002b002b002b01d301d3027402740273002700270364,0x1d603c803c8002d002d01d501d401d401d401d401d401d401d401d401d401d4,0x1d8044e044e044d044d0033027802780032036601d701d7036501d601d601d6,0x3d203d203d003d003ce03ce003e003e003c003c01dc01dc01da01da036701d8,0x1e303d703d603d603d403d4044f004c004c004a004a01e101e1036903680368,0x36a036a04530452045203d9045104500057005601e501e501e401e401e301e3,0x36d036d0456045504540454028902890288028802870287036c036c036b036b,0x457029602950295029402930293029202920292037103700370036f036e036d,0x77007700760076007600750075007400740074037203720458045804580457,0x373045a045a045a04590459029d029d029d029c029c029c029b029b029b0077,0x2a702a602a602a502a502a502a402a402a402a302a302a30374037403730373,0x3e4045d03e3045c045b008702ac02ac008402ab02aa02aa02a902a802a702a7,0x970096009500950094009400930092009101f701f601f5037601f403750375,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb500b500b300b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x2b302b302b302b302b202b202b202b102b102b100b902b002b000b700b700b5,0xc400c400c400c300c300c300c200c200c200c202b502b402b402b402b402b3,0x2bc02bb02bb02ba02ba02b902b802b702b702b702b602b600c500c500c500c4,0x46204610460045f045e02c202c102c002c002bf02bf02bf02be02be02bd02bd,0x2d202d102d002d002cf02cf02ce02cd02cc02cc037a03790378037803770462,0x3e903e803e703e700e100e100e002d702d702d602d602d502d502d402d302d3,0x2dd02dd02dc02db00ed02da00eb02d900ea01fe037b01fd01fc01fb03e903e9,0x37d0201037c04680467046604650464046302e102e002e002df02df02de02de,0x3ef03ef03ee03ee02ee02ed02ed02ec02ec00fd02eb00fb00fb037f037e037d,0x2050205010501050105010501050105010501050204020402040203020303ef,0x3f103f003f00106010601060205020502050205020502050205020502050205,0x3f503f403f303f2010e010e010d020902090208020702070206020603f103f1,0x3fa03fa046b046b046a02f402f3011a0382020f0381020d0380020b046903f6,0x215021503fe03fe03fd03fd046c012601260214021403840384038302100210,0x387038703860218046e046d046d0400040003ff012e03850217021702160215,0x4730472038c038c038b038a038903890471047104700470046f046f03880388,0x47804780477047704760475030d038f038e038e038d038d038d047404740473,0x154015301530153015201520152022802280227039303920392039203910390,0x397047b047b047a047a03960395039503940394039403940479047904790154,0x39b039a0399047d047d047d047c047c047c0398039803980397039703970397,0x4190483041804820231039e022f039d0481048104800480047f047e039b039b,0x23d023c023b023a02390420041f041e041d041c041b023502340233041a0484,0x429042904280427042604250240023f023e042404230423042204220421023d,0x3a203a2024803a103a003a004860486042b0485042a02460245024502440244,0x337033703370336033503340334033303330333033203320332018b033103a2,0x1990199024c024c019701960196019601960196048704870487048704870337,0x3a703a603a503a503a403a4048a048904890488048803a3019a019a019a0199,0x3ac04900490048f048e048e03a903a803a8048d048c048c048b048b048b03a7,0x49503b203b103b103b003b004940493049204920491049103ae03ad03ac03ac,0x3b503b50443049a0499025e025d025c03b403b303b304980498049704960496]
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

def localPhase6 : Phase := ⟨64,32,96,12⟩
def refs6 : Array ℕ := #[0x4a304a204a104a0049f049e03b903b803b803b703b603b6049d049d049c049b,0x3c003bf03be03bd04a904a804a704a604a504a403bc03bc03bb03bb03ba03ba,0x4ae04ae01d003c503c403c303c303c204ad04ad04ac04ac04ab04aa03c103c0,0x1d401d401d401d404b104b101d301d301d303c703c603c603c604b004b004af,0x3c903c803c803c804b304b304b201d401d401d401d401d401d401d401d401d4,0x3cc03cb03cb03ca03ca03ca04b504b504b504b404b401d701d601d601d603c9,0x3d203d103d003cf03ce03cd04bb04ba04b904b804b704b601da01d901d803cc,0x1e303d703d603d503d403d403d304c104c004bf04be04bd04bc01df01de01de,0x1e601e603db03da03da03d903d903d8045004c304c201e501e401e401e301e3,0x1ea01ea03dd03dd03dc03dc04c504c504c400610060006001e901e901e801e7,0x3de03de04c6006d006c006b006b006a006a006901ed01ed01ec01eb01eb01ea,0x74007400730073007301f001f001ef01ef01ef01ee01ee01ee03df03df03de,0x1f103e103e003e003e003e004c704c704c70077007600760076007500750075,0x8100800080007f007f007f007e007e007e007d007d007d01f201f101f101f1,0x8a008a00890089008800870086008600850084008300830082008200810081,0x970096009500950094009400930092009101f701f601f501f501f401f3008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0xbe00be00be00be00bd00bd00bc00bb00bb00bb00ba00b900b900b800b700b6,0xc200c100c100c100c100c000c000c000c000c000bf00bf00bf00bf00bf00be,0x4cd04cc04cc04cb04cb04cb04ca04ca04c904c904c904c804c800c300c200c2,0x1f803e603e603e503e503e504d204d204d104d004cf04cf04ce04ce04cd04cd,0x4d404d404d300d800d700d600d500d500d400d401fa01fa01f901f901f801f8,0x3e903e803e703e704dc04dc04db04da04da04d904d904d804d804d704d604d5,0x4e204e204e104e004df04de04de04dd04dd01fe01fd01fd01fc01fb03e903e9,0x4e704e704e601ff03ec03ec03eb03eb03ea03ea04e504e504e404e404e304e3,0x10903ee03ed03ed04ee04ee04ee04ed04ed04ec04eb04ea04ea04e904e904e8,0x205020502050205020502050205020502050205010601060106010701070108,0x3f103f003f004f004f004f004ef04ef04ef04ef04ef04ef04ef04ef04ef0205,0x4f803f403f303f204f704f704f604f504f504f404f304f304f204f204f104f1,0x504050305020502050103f70500050004ff04fe04fd04fc04fb04fa04f904f8,0x50f050f050e050e050d050d03fc050c050b050a050905080508050705060505,0x51905190518051705170516051605150514051305120512051105110510050f,0x521052105200520051f051f051e051e051d051d051c051c051b051b051a051a,0x52b052b052b052a052905290528052705270526052505250524052305230522,0x5350534053405340533053305330532053205310530052f052e052e052d052c,0x53b053a053a053a053a05390538053805380537053705370536053605360535,0x540053f053f053e053e053e053d053d053d053c053c053c053b053b053b053b,0x549054905480548054705470546054505440544054305430542054205410541,0x55805570556055505540553055205510550054f054e054d054c054b054a054a,0x56405640563056205610560055f055e055d055c055b055b055a055a05590558,0x249024902480248024703a0042c042c042b042b042a042a0566056605650565,0x568056805680568056701900190018f018f018e018d018d018d018c018b0249,0x56a042e042e042e042e05690569056905690569042d042d042d042d042d0568,0x56e056d056d056c056c04320431043004300430042f042f042f056b056b056b,0x4390438043804370437043705720572057105700570056f0434043304330433,0x43e043e05790578057705770576043d043c043b043a043a0575057405730573,0x49b03b50443044304420499057c057b057b057a057a044104410440043f043f]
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

def localPhase7 : Phase := ⟨96,32,96,12⟩
def refs7 : Array ℕ := #[0x4a304a3057d04a004a0049e03b9044503b803b704440444049d049d049c049b,0x44a03c0044903be058004a9057f057f057e057e044804480447044704460446,0x4af04af01d101d0044c044c03c4044b03c203c205830582058205810361044a,0x1d401d401d401d401d401d4002b002b01d301d302740274027403c603c60584,0x1d603c803c803c803c804b304b201d401d401d401d401d401d401d401d401d4,0x1d8044e044e044d044d03ca0586058604b5058504b401d7036501d601d601d6,0x3d203d203d003d003ce03ce04bb04bb04b904b904b704b701da01da036701d8,0x1e303d703d603d603d403d4044f04c104c104bf04bf04bd04bd036903680368,0x36a036a04530452045203d904510450045004c3058701e501e401e401e301e3,0x36d036d0456045504540454058905890588028802870287036c036c036b036b,0x4570457058a0295029402930293029202920292037103700370036f036e036d,0x77007700760076007600750075007400740074037203720458045804580457,0x373045a045a045a04590459058b058b058b029c029c029c029b029b029b0077,0x2a702a602a602a502a502a502a402a402a402a302a302a30374037403730373,0x8a02ae008902ad0087008702ac02ac008402ab02aa02aa02a902a802a702a7,0x970096009500950094009400930092009101f701f601f5037601f40375008b,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb500b500b300b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x2b302b302b302b302b202b202b202b102b102b100b902b002b000b700b700b5,0xc400c400c400c300c300c300c200c200c200c202b502b402b402b402b402b3,0x5920591059105900590058f058e058d058d058d058c058c04ca00c500c500c4,0x46204610460045f045e045e0597059605960595059505950594059405930593,0x59a0599059802d002cf02cf02ce02cd02cc02cc037a03790378037803770462,0x3e903e803e703e704dc04dc04db059f059f059e059e059d059d059c059b059b,0x5a405a405a305a204e005a104de05a004dd01fe037b01fd01fc01fb03e903e9,0x5a904e805a8046804670466046504640463046305a705a705a605a605a505a5,0x10803ef03ee03ee05af05ae05ae05ad05ad04ed05ac04eb04eb05ab05aa05a9,0x205020502050205020502050205020502050205010601060106010701070108,0x3f103f003f004f004f004f004ef04ef04ef04ef04ef04ef04ef04ef04ef0205,0x4f803f403f303f204f704f704f604f504f504f404f304f304f204f204f104f1,0x504050405b605b605b5046a05b4050005b304ff05b204fd05b104fb05b004f9,0x50f050f050e050e050d050d046c050c050c050a050a05b805b805b705060506,0x5bd05bd05bc051705bb05ba05ba051405140513051205b9051105110510050f,0x5c705c605c505c505c405c305c205c205c105c105c005c005bf05bf05be05be,0x5cf05cf05ce05ce05cd05cc047505cb05ca05ca05c905c905c905c805c805c7,0x53804110411041104100410041005d405d4053405d305d205d205d205d105d0,0x5da05d905d905d805d8047a05d705d705d605d605d605d605d505d505d50538,0x5e005df05de05dd05dd05dd05dc05dc05dc05db05db05db05da05da05da05da,0x54905ea054805e9054705e805e705e605e505e505e405e405e305e205e105e1,0x55805570556055505540553055205510550054f054e054d054c054b054a05eb,0x56405640563056205610560055f055e055d055c055b055b055a055a05590558,0x3a203a2024803a103a003a004860486042b0485042a042a0566056605650565,0x5ee05ee05ee05ed05ec03340334033303330333033203320332018b033103a2,0x4300199024c024c024c024b024b024b024b024b0487048704870487048705ee,0x5f205f105f005f005ef03a4048a048904890488048804880431043104310430,0x3ac04900490048f048e048e05f605f505f505f405f305f3048b048b048b05f2,0x495049505fc05fc05fb05fb05fa0493049204920491049105f905f805f705f7,0x49b03b50443049a04990499057c057b05fe05fd05fd04980498049704960496]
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

def localPhase8 : Phase := ⟨64,64,108,12⟩
def refs8 : Array ℕ := #[0x6090609060806070607060606050604060406030602060206010601060005ff,0x6140614061306130612061206110610060f060e060d060c060b060b060a060a,0x6200620061f061e061d061d061c061b061b061a061906180618061706160615,0x626062606260625062506250625062506250624062306230623062206220621,0x62b062a06290629062906290628062706260626062606260626062606260626,0x63406330632063106310630062f062e0586062d05850585062c062c062b062b,0x63f063f063e063d063c063b063a0639063804b9063704b70636063606350635,0x64706460645064506440644064304c104c104bf04bf064204bd064106400640,0x649064904e104e004e003d903d903d803d804c304c204c20648064806470647,0x1ea01ea03dd03dd03dc03dc04c504c504c404c4064c064c064b064b064a064a,0x3de03de04c604c606520651065106500650064f064e064e064e064d064d01ea,0x654065406530653065301f001f001ef01ef01ef01ee01ee01ee03df03df03de,0x1f103e003e003e003e003e004c704c704c70656065606560655065506550654,0x65906580080007f007f007f007e007e007e007d0657065701f101f101f101f1,0x3e403e4065d03e303e203e2065c065c065b065b065a00830082008206590659,0x9700960661009506600094065f0092009201f701f701f501f5065e01f301f3,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x66300be00be00be00bd00bd00bd0662066200bb00ba00ba00b900b800b700b6,0x66706670667066606660666066606650665066400bf00bf00bf00bf00bf00be,0x4cd04cc04cc04cb04cb066904ca04c904c904c904c804c804c8066806680668,0x1f803e603e603e503e503e504d204d204d104d004cf04cf04ce04ce04cd04cd,0x4d404d404d304d306700670066f066f066e066e066d066c066b066b066a01f8,0x674067306720672067104dc04db04da04da04d904d904d804d804d704d604d5,0x5a405a405a305a204e005a104de05a004dd0679067806770676067506740674,0x5a905a905a805a80682068206810680067f067e067d067c067b067b067a05a5,0x108010801090109010a010a010b010c010c068606850684068405ab05aa0683,0x4ef04ef04ef04ef04ef04ef04ef04ef04ef04ef04f001060106010701070108,0x4f10689068906880688068806870687068706870687068704ef04ef04ef04ef,0x693069206910690068f068f068e068d068d068c068b068b068a04f204f104f1,0x69e069e050205020501069d069c069b069a0699069806970696069506940693,0x6a906a906a806a806a706a706a606a506a406a306a306a206a206a106a0069f,0x6b306b306b2060706b106b006b006af06af06ae06ad06ac06ab06ab06aa06a9,0x6bd06bc06bb06bb06ba06b906b806b806b706b706b606b606b506b506b406b4,0x6c506c506c506c406c306c206c206c106c006c006bf06bf06bf06be06be06bd,0x6cc0537053705370536053605360535053506cb06ca06c906c906c806c706c6,0x6d306d206d206d206d206d106d006d006cf06ce06ce06ce06cd06cd06cd06cc,0x6da06d906d906d806d806d706d606d606d606d506d506d506d406d406d406d3,0x6e706e606e506e406e306e206e106e006df06de06dd06dd06dc06dc06db06da,0x6f706f606f506f406f306f206f106f006ef06ee06ed06ec06eb06ea06e906e8,0x56406fe056305610561055f055f06fd06fc06fb06fa06fa06f906f906f806f7,0x705070403a103a10703070304860702048504850701070105660700056506ff,0x70b070b070b070b070a070a0709070807080708070707070707070607060330,0x70e04300430042f042f042f042f056b056b056b070d070d070d070c070c070b,0x717071607150715071407140713071207110711071007100710070f070f070f,0x72107200720071f071e071e071d071c071c071b071a071a0719071807180717,0x72a072a07290729072807280727072607250725072407240723072207210721,0x5ff05ff073407330732073207310730072f072e072e072d072d072c072b072b]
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

def localPhase9 : Phase := ⟨64,64,120,12⟩
def refs9 : Array ℕ := #[0x5190519051805170517051606b006af06af06ae073807380737073707360735,0x743074307420742074107410740073f073e073d073c073b073a073a07390739,0x62006200620074c074b074b074a074907490748074707460746074506170744,0x75007500750062706270627062706270627074f074e074e074e074d074d0621,0x753075207510751062906290628062807500750075007500750075007500750,0x75a07590758075707570630062f062e062e0756075507550754075407530753,0x76107610760063d063c063b063a06390638075f075e075d075c075c075b075b,0x674064606450645064406440643076707670766076607650764076307620762,0x649064904e104e004e004de04de05a005a00679067806780676067606740674,0x66a066a076c076c076b076b076a076a076907690768064c064b064b064a064a,0x76d03de04c604c606520651065106500650064f064e064e064e064d064d066a,0x654065406530653065307710771077007700770076f076f076f076e076e076d,0x1f103e003e003e003e003e004c704c704c70656065606560655065506550654,0x776077507740773077307730772007e007e007d0657065701f101f101f101f1,0x3e403e4065d03e303e203e2065c065c065b065b065a065a0777077707760776,0x9700960661009506600094065f0092009201f701f701f501f5065e01f301f3,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0xb600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x77a077907790779077800bd00bd0662066200bb00ba00ba00b900b800b700b6,0x667066706670666066606660666066506650665077b077b077b077b077b0779,0x4cd04cc04cc04cb04cb066904ca04c904c904c904c804c804c8066806680668,0x66a07810781078007800780077f077f077e077d077c04cf04ce04ce04cd04cd,0x78204d404d304d306700670066f066f066e066e066d066c066b066b066a066a,0x674067306720672067106710789078807880787078707860786078507840783,0x78d078d078c078b03da078a03d903d8045004c304c206770676067506740674,0x793079307920792079107910790078f078e067e067d067c067b067b067a067a,0x3f103f102060206020702070208010c010c0686068506840684079607950794,0x687068706870687068706870687068704ef04ef04f004f004f003f003f003f1,0x79a079907990798079807980797079707970687068706870687068706870687,0x69307a307a207a107a007a0079f079e079e079d079c079c079b068a079a079a,0x7af07af07ae07ae07ad07ac07ab07aa07a907a807a707a607a507a406940693,0x735073507b907b907b807b807b707b607b507b407b407b307b307b207b107b0,0x7bd07bd07bc049f07bb0605060506040604060307ba07380737073707360735,0x7c807c707c607c507c407c307c207c207c107c107c007c007bf07bf07be07be,0x7d107d107d107d007cf07ce07ce07cd07cc07cb07ca07ca07ca07c907c907c8,0x7da07d907d907d907d807d807d807d707d707d607d507d407d406c907d307d2,0x7e007df07df07df07df07de07dd07dd06d007dc07dc07dc07db07db07db07da,0x7e707e607e607e507e507e407e307e307e307e207e207e207e107e107e107e0,0x7f407f307f207f107f007ef07ee07ed07ec07eb07ea07ea07e907e907e807e7,0x6f706f606f50801080007ff07fe07fd07fc07fb07fa07f907f807f707f607f5,0x56406fe056305610561055f055f06fd06fc06fb06fa06fa06f906f906f806f7,0x8050805032f032f08040804032e0803032d032d0802080202450700056506ff,0x80c080c080c080c080b080b080b080a080a0809080808080808080708070806,0x812081208120811081008100810080f080f080f080e080e080e080d080d080c,0x81a081908180818081708170816081507120712081408140814081308130813,0x7c8082308230822082108210820081f081f081e081d081d081c081b081b081a,0x82d082d082c082c082b082b082a082908280827082608260825082407c807c8,0x735073508370836083508350834083308320831083108300830082f082e082e]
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

def localPhase10 : Phase := ⟨64,64,132,12⟩
def refs10 : Array ℕ := #[0x21a021a021902180218040205ba05140514051306ac06ac06ab06ab06aa06a9,0x84208420841084108400840083f083e083d083c083b083a0839083908380838,0x84a084a084a0849084808480847084608460845084407460746074507450843,0x75007500750062806280628062806280628084d062a062a062a084c084c084b,0x85007520751075107510751084f084f084e084e084e084e084e084e084e084e,0x75a075907580757075708560855085408540853085208520851085108500850,0x7610761076008610860085f085e085d085c085b085a0859085808580857075b,0x674067306720672086708670866086508650864086408630862076307620762,0x868086800ee00ed00ed00eb00eb05a005a00679067806780676067606740674,0x66a066a076c076c076b076b076a076a0769076907680768086a086a08690869,0x76d076d086f086f086e086d086d086c086c086b045f045f045f064d064d066a,0x654065406530653065307710771077007700770076f076f076f076e076e076d,0x8710870087003e003e003e004c704c704c70656065606560655065506550654,0x776077507740773077307730772077207720873087208720871087108710871,0x3e403e4065d03e303e203e2065c065c065b065b065a065a0777077707760776,0x9700960661009506600094065f0092009201f701f701f501f5065e01f301f3,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0x87400b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a7,0x77a077907790779077807780778087a087a0879087808780877087608750874,0x667066706670666066606660666066506650665077b077b077b077b077b0779,0x87f087e087e087d087d087c087b04c904c904c904c804c804c8066806680668,0x66a07810781078007800780077f077f077e077d077c077c08800880087f087f,0x782078208850885088408840883088308820882088104540455066b066a066a,0x647064606450645088708870886078807880787078707860786078507840783,0x88b088b088a0889005a078a03d903d8045004c304c205870648088806470647,0x2ef02ef02f00792079107910790078f078e0890088f088e088d088d088c088c,0x4f104f104f204f202070207020802090209010d010e010f010f011108910113,0x7970797079707970797068706870687068706870688068806880689068904f1,0x895089408940893089308930892089208920797079707970797079707970797,0x89d089c089b089a089908990898089708970896079c079c079b079b08950895,0x8aa08aa08a908a908a808a708a608a508a408a308a208a108a0089f089e089d,0x5ff05ff0836083608b308b308b208b108b008af08af08ae08ae08ad08ac08ab,0x8b808b808b701c108b608b508b503b803b803b708b4060206010601060005ff,0x72108c208c108c108c008bf08be08be08bd08bd08bc08bc08bb08bb08ba08b9,0x8ca08ca08ca08c908c808c708c708c608c507cc08c408c408c408c308c30721,0x8d308d208d208d208d108d108d108d008d008cf08ce08cd08cd08cd08cc08cb,0x8da08d908d908d908d908d808d708d708d708d608d608d508d408d408d408d3,0x8e108e008e008df08df08de08dd08dd08dd08dc08dc08dc08db08db08db08da,0x8ef08ee08ed08ec08eb08ea08e908e808e708e608e508e408e308e308e208e1,0x6f706f606f50801080007ff07fe07fd07fc07fb07fa07f907f807f707f608f0,0x42908f204280426042608f108f1055e055d06fb06fa06fa06f906f906f806f7,0x8fc08fc08fb08fb08fa08f908f808f708f608f608f508f5018308f4024408f3,0x90209020902090209010901090109000900080a08ff08ff08ff08fe08fe08fd,0x908090809080907081108110811090609060906090509050905090409040903,0x9110910090f090f090e090e090d090c090c090c090b090a090a090909090909,0x6bd091b091b091a091909180917091609160915091409140913091209120911,0x9240924092309230922092209210920091f091f091e091e091d091c06bd06bd,0x6a906a9092d07b9092c092c092b092a09290928092809270927092609250925]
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

def localPhase11 : Phase := ⟨64,64,144,12⟩
def refs11 : Array ℕ := #[0x13501350134013301330132046d0400040003ff05b905b9051105110510050f,0x935093509340934093309330932083e083d083c09310930092f092f092e092e,0x93f093f093f093e093d093d093c093b093b093a093909380938093709370936,0x84e084e084e084f084f084f084f084f084f094007520752062a084c084c062c,0x850094409430943094309430942094209410941094109410941084e084e084e,0x94d094c094b094a094a09490948094709470946094508520851085108500850,0x955095509540953095209510950094f094e085b085a08590858085808570857,0x3e903e803e70672086708670866086508650864086408630862095709560956,0x868086800ee00ed00ed00eb00eb02d902d901fe037b037b01fc01fc03e903e9,0x1f801f8095b095b095a095a095909590958076907680768086a086a08690869,0x76d076d086f086f086e086d086d086c086c086b045f045f045f095c095c01f8,0x654065406530653065307710771077007700770076f076f076f076e076e076d,0x87108700870087008700870095f095f095f095e095e095e095d095d095d0654,0x776077507740773077307730772077207720873087208720871087108710871,0x3e403e4065d03e303e203e2065c065c065b065b065a065a0777077707760776,0x9700960661009506600094065f0092009201f701f701f501f5065e01f301f3,0xa600a500a400a300a200a100a0009f009e009d009c009b009a009900980097,0x874096b096a096909680967096609650964096309620961096000a900a800a7,0x77a077907790779077807780778087a087a0879087808780877087608750874,0x96c096c096c0666066606660666066506650665077b077b077b077b077b0779,0x87f087e087e087d087d087c087b096f096f096f096e096e096e096d096d096d,0x1ea09730973097209720972097109710970077d077c077c08800880087f087f,0x975097509740885088408840883088308820882088104540455045501ea01ea,0x1e3064606450645088708870886097b097b097a097a09790979097809770976,0x88b088b088a0889005a097d0059005800570056005501e501e4097c01e301e3,0x2ef02ef02f002f002f102f102f209840983098209810980097f097f097e088c,0x79a04f104f204f204f304f304f404f504f504f604f703f203f203f4098503f6,0x89208920892089208920797079707970797079707980798079807990799079a,0x988098709870986098609860892089208920892089208920892089208920892,0x99209910990098f098e098e098d098c098c098b098a098a0989098909880988,0x99f099f099e099e099d099c099b099a09990998099709960995099409930992,0x49b049b0733073309a809a809a709a609a509a409a409a309a309a209a109a0,0x9ad09ac09ab000709aa09a909a90005000501c0035c03b6049d049d049c049b,0x5f709b405750575043a09b309b209b209b109b109b009b009af09af09ae09ae,0x9bd09bd09bd09bc09bb09ba09ba09b909b809b809b709b709b609b509b505f7,0x9c609c509c509c509c409c409c409c309c309c209c109c009c009c009bf09be,0x9cd09cc09cb09cb09cb09ca09c909c909c909c809c808d609c709c709c709c6,0x9d509d409d409d309d309d209d109d009d009cf09cf09cf09ce09ce09ce09cd,0x8ef08ee08ed08ec08eb08ea08e908e808e708e608e508e509d709d709d609d5,0x558055709d806f406f307ff07fe07fd07fc07fb07fa07f907f807f707f608f0,0x9da09d901800242024202400240023f023e0424055b055b055a055a05590558,0x9e509e509e409e409e308fa09e209e109e009e009df09df09de09dd09dc09db,0x90309030903090309eb09eb09eb09ea09ea09ea09e909e909e809e709e709e6,0x9f109f109f109f009f009f009f009ef09ef09ef09ee09ee09ee09ed09ed09ec,0x9f909f809f709f709f609f609f509f409f409f409f3090b090b09f209f209f2,0x5c70a000a0005250524052409ff09fe09fe09fd09fc09fc09fb09fa09fa09f9,0xa090a090a080a080a070a070a060a050a040a040a030a030a020a0105c705c7,0x50f050f0a1206a80a110a110a100a0f0a0e0a0d0a0d0a0c0a0c0a0b0a0a0a0a]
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

def localPhase12 : Phase := ⟨64,64,156,12⟩
def refs12 : Array ℕ := #[0xa140a140a1301330133013202fa01300130012f038503850217021702160215,0xa1f0a1f0a1e0a1e0a1d0a1d0a1c0a1b0a1a0a190a180a170a160a160a150a15,0xa270a270a270a260a250a250a240a23093b093a09390a220a220a210a210a20,0x9410941094109420942094209420942094209400752075207520a280a280754,0xa2c0a2b0a2a0a2a0a2a0a2a0a29094209410941094109410941094109410941,0xa310a300a2f0a2e0a2e09490948094709470946094509450a2d0a2d0a2c0a2c,0x955095509540953095209510950094f094e0a360a350a340a330a330a320a32,0x3e903e803e703e70a3e0a3e0a3d0a3c0a3c0a3b0a3b0a3a0a390a380a370956,0xa410a410a400a3f0a3f00eb00eb02d902d901fe037b037b01fc01fc03e903e9,0x1f801f8095b095b095a095a09590959095809580a440a440a430a430a420a42,0x76d076d086f086f086e086d086d086c086c086b045f045f045f095c095c01f8,0xa490a490a480a480a480a470a470a460a460a460a45076f076f076e076e076d,0x87108700870087008700870095f095f095f095e095e095e095d095d095d0a49,0x776077507740773077307730772077207720873087208720871087108710871,0x3e403e4065d03e303e203e2065c065c065b065b065a065a0777077707760776,0x9700960661009506600094065f0092009201f701f701f501f5065e01f301f3,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a009d009c009b009a009900980097,0x874096b096a09690968096709660965096409630962096109600a550a540a53,0x77a077907790779077807780778087a087a0879087808780877087608750874,0x96c096c096c0a580a580a580a580a570a570a570a560a560a560a560a560779,0xa5b0a5a0a5a0a590a59087c087b096f096f096f096e096e096e096d096d096d,0x1ea097309730972097209720971097109700a5e0a5d0a5d0a5c0a5c0a5b0a5b,0x9750975097409740a620a620a610a610a600a600a5f028a028b028b006501ea,0x1e303d703d603d60a670a670a660a650a650a640a640a630a63097809770976,0xa710a710a700a6f0a6e0a6d0a6c0a6b0a6a0a690a6801e501e4097c01e301e3,0x4690469038003800381038103820a7402f30a7302f40a72097f097f097e097e,0x895079a068a068a068b068b068c068d068d068e068f0690069003f4098503f6,0xa750a7508920892089208920892089208920892089308930893089408940895,0xa780a770a770a760a760a760a750a750a750a750a750a750a750a750a750a75,0xa820a810a800a7f0a7e0a7e0a7d0a7c0a7c0a7b0a7a0a7a0a790a790a780a78,0xa8f0a8f0a8e0a8e0a8d0a8c0a8b0a8a0a890a880a870a860a850a840a830a82,0x3b503b5049a049a0a980a980a970a960a950a940a940a930a930a920a910a90,0xa9e09ad0a9d0a9c0a9b0a9a0a9a0a990a990004025f0003000201be01bd03b5,0x3ac0aa50255025502560aa40aa30aa30aa20aa20aa10aa10aa00aa00a9f0a9f,0xaad0aad0aad0aac0aab0aaa0aaa0aa90aa80aa80aa70aa709b70aa60aa603ac,0xab60ab50ab50ab50ab40ab40ab40ab30ab30ab20ab10ab00ab00ab00aaf0aae,0xabd0abc0abc09cc09cc0abb0aba0aba0aba0ab90ab90ab90ab80ab80ab70ab6,0x9d509d409d409d309d309d209d109d109d10abf0abf0abf0abe0abe0abe0abd,0x7f408ee08ed08ec08eb08ea08e908e808e708e608e508e509d709d709d609d5,0xac20ac1055605550554055306f106f006ef06ee06ed06ec06eb06ea0ac007f5,0xac50ac40ac3017e017e017c017c017b017a0179017801780177042204210ac2,0xad00ad00acf0acf0ace0ace0acd0acc0acb0acb0aca0aca0ac90ac80ac70ac6,0xad60ad60ad609ec0ad50ad50ad50ad40ad40ad40ad30ad309e90ad20ad20ad1,0xadb0adb0adb0ada0ada0ada0ada0ad90ad90ad90ad80ad80ad80ad70ad70ad6,0xae30ae20ae10ae10ae00ae00adf0ade0ade0ade0add0add0add0adc0adc0adc,0x4730aea0aea021f040904090ae90ae80ae80ae70ae60ae60ae50ae40ae40ae3,0xaf30af30af20af20af10af10af00aef0aee0aee0aed0aed0aec0aeb04730473,0x21502150afc050e0afb0afb0afa0af90af80af70af70af60af60af50af40af4]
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

def localPhase13 : Phase := ⟨64,64,168,12⟩
def refs13 : Array ℕ := #[0xb030b030b020b010b010b000aff0afe0afe0afd02f902f9012c012c012b0215,0xb0c0b0c0b0b0b0b0a1d0a1d0a1c0b0a0b090b080b070b060b050b050b040b04,0xb140b140b140b130b120a250a240a230a230b110b100b0f0b0f0b0e0b0e0b0d,0xb170b170b170942094209420942094209420b160944094409440b150b150851,0xb180a2b0a2a0a2a0a2a0a2a0a290a290b170b170b170b170b170b170b170b17,0xa310a300a2f0a2e0a2e0b1e0b1d0b1c0b1c0b1b0b1a0b1a0b190b190b180b18,0xb280b280b270b260b250b240b230b220b210b200b1f0a340a330a330a320a32,0xe403e803e703e70a3e0a3e0a3d0a3c0a3c0a3b0a3b0a3a0a390a380a370a37,0xa410a410a400a3f0a3f0b2a0b2a0b290b2900e802d802d800e600e600e400e4,0x1f801f8095b095b095a095a09590959095809580a440a440a430a430a420a42,0xb2e0b2e0b2d0b2d0b2c0b2b0b2b086c086c086b045f045f045f095c095c01f8,0xa490a490a480a480a480a470a470a460a460a460a450a450a450b2f0b2f0b2e,0x87108700870087008700870095f095f095f095e095e095e095d095d095d0a49,0x776077507740773077307730772077207720873087208720871087108710871,0x3e403e4065d03e303e203e2065c065c065b065b065a065a0777077707760776,0xe400e300e20b310b300094065f0092009201f701f701f501f5065e01f301f3,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0x874096b096a09690968096709660965096409630962096109600a550a540a53,0xb3b0b3a0b3a0b3a0b390b390b390b380b380b370b3608780877087608750874,0xb3c096c096c0a580a580a580a580a570a570a570a560a560a560a560a560b3a,0xa5b0a5a0a5a0a590a590b410b400b3f0b3f0b3f0b3e0b3e0b3e0b3d0b3d0b3d,0x650b470b470b460b460b460b450b450b440b430b420a5d0a5c0a5c0a5b0a5b,0xb4c0b4c0b4b0b4b0b4a0b4a0b490b490b480a600a5f028a028b028b00650065,0x520051005000500b510b510b500a650a650a640a640a630a630b4f0b4e0b4d,0xb570b570b5602f70b5501240b540b530a6a0a690a68005400530b5200520052,0x5b005b005b105b105b205b205b30b5a05b40a7302f40a720b590b590b580b58,0x8950895079b079b079c079c079d079e079e079f07a007a107a106920b5b04f9,0xb5c0b5c0a750a750a750a750a750a750a750a75098609860986098708940895,0xb5f0b5e0b5e0b5d0b5d0b5d0b5c0b5c0b5c0b5c0b5c0b5c0b5c0b5c0b5c0b5c,0xb690b680b670b660b650b650b640b630b630b620b610b610b600b600b5f0b5f,0xb770b770b760b750b740b730b720b710b700b6f0b6e0b6d0b6c0b6b0b6a0b69,0x35b035b0b800b800b7f0b7e0b7d0b7c0b7c0b7b0b7b0b7a0b790b78,0xb8a0b8a0b890b880b870b860b860b850b850b840b830b820b81000200010000,0x34c0b9101ab01ab01ac0b900b8f0b8f0b8e0b8e0b8d0b8d0b8c0b8c0b8b0b8b,0xb990b990b990b980b970b960b960b950b940b940b930b930b930b920b92034c,0xba20ba10ba10ba10ba00ba00ba00b9f0b9f0b9e0b9d0b9c0b9c0b9c0b9b0b9a,0xabd0abc0abc0abc0abc0ba60ba50ba50ba50ba40ba40ba40ba30ba30ba30ba2,0x9d509d409d409d309d309d209d109d109d10abf0abf0abf0abe0abe0abe0abd,0x6e706e607f207f107f007ef07ee07ed07ec07eb08e408e408e309d709d609d5,0x23d023c023b023a02390420041f041e041d054f054e0ba90ba80ba706e906e8,0xbb40bb30bb20bb10bb00baf0baf0bae0bad0bac0bab0bab0baa01770176023d,0xbbf0bbf0bbe0bbe0bbd0bbd0bbc0bbb0bba0bba0bb90bb90bb80bb70bb60bb5,0xbc50bc50bc50ad60bc40bc40bc40bc30bc30bc30bc20bc20bc20bc10bc10bc0,0xbcb0bcb0bcb0bca0bca0bca0bca0bc90bc90bc80bc70bc70bc70bc60bc60bc5,0xbd40bd30bd20bd20bd10bd10bd00bcf0bcf0bcf0bce0bce0bce0bcd0bcc0bcc,0x3070bdb0bdb0141014001400bda0bd90bd90bd80bd70bd70bd60bd50bd50bd4,0xbe40be40be30be30be20be20be10be00bdf0bdf0bde0bde0bdd0bdc03070307,0x21502150bed03fe0bec0bec0beb0bea0be90be80be80be70be70be60be50be5]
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

def localPhase14 : Phase := ⟨64,32,180,12⟩
def refs14 : Array ℕ := #[0xbf60b030b020bf50bf40bf30bf30bf20bf20bf10bf00bf00bef0bef0bee012a,0xc010b0c0c000b0b0bff0bfe0bfd0bfc0bfb0bfa0bf90bf90bf80bf80bf70bf7,0x851085108510b1408530b120b1208550c060c060c050c050c040c030c020c01,0xc070c070c070c070b170b170b170b170b170a290a2a0a2a0a2a0a2b0a2b0850,0xc0b0c0a0c0a0c0a0c090c090c080c080c080c080c080c080c080c070c070c07,0xc120c110c110c100c100c100c0f0c0e0c0e0c0d0c0d0c0d0c0c0c0c0c0c0c0b,0xb280c1c0b260c1b0b240c1a0b220c190b200c180c170c160c150c140c130c12,0xe400e300e20b310b300b300c230c220c210c2000900c1f008e0c1e0c1d0c1d,0xa410a410a400a3f0a3f0b2a0b2a0b2900e900e802d800e700e600e600e400e4,0xd000d00c25095b095a095a09590959095809580a440a440a430a430a420c24,0xb2e0b2e0b2d0b2d0b2c0b2b0b2b0c280c280c2702c302c302c20c260c2600d0,0xa490a490a480a480a480a470a470a460a460a460a450a450a450b2f0b2f0b2e,0x8710c290870087008700870095f095f095f095f095e095e095e095d095d095d,0xc2b077407740773077307730772077207720873087308730c2a087108710871,0x8a03e403e303e303e2045b065c065c065b0c2c065a065a077707770c2b0c2b,0xe400e30b310b310c2f0c2f0c2e0c210c2d0090008f008e008e008d008c008b,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0xc360c350c340c330c320c310c300965096409630962096109600a550a540a53,0xb3a0b3a0b3a0b3a0b390b390c390b370b370b370b360c380c380c3702ea0c36,0xb3d0b3c0b3c0b3c0b3c0c3b0c3b0c3b0c3b0c3b0c3a0c3a0c3a0a560a560b3a,0xc3f0c3e0c3e0c3d0c3d0c3d0c3c0b400b3f0b3f0b3f0b3e0b3e0b3e0b3d0b3d,0xc430c420c420c410c410b460b450b450b440b430b420b420c400c400c3f0c3f,0xc480c480c470b4b0c460b4a0b490b490b480b480c450c450c440c440c430c43,0xc4f0bee0bef0bef0b510b510b500c4e0c4e0c4d0c4d0c4c0c4c0c4b0c4a0c49,0xc580c580c570c560c550b540b540c540c540c530c520c520c510c500c4f0c4f,0xc610c610c600c600c5f0c5f0c5e0c5e0c5d0c5c0c5b0c5b0c5a0c5a0c590c59,0x98909890c690c690c680c680c680c670c670c660c650c640c640c630c630c62,0xc6a0c6a0b5c0b5c0b5c0b5c0b5c0b5c0b5c0b5c0a760a760a760a7709870988,0xc6d0c6c0c6c0c6b0c6b0c6b0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a,0xc770c760c750c740c730c730c720c710c710c700c6f0c6f0c6e0c6e0c6d0c6d,0xc840c830c820c820c810c800c7f0c7f0c7e0c7d0c7c0c7b0c7a0c790c780c77,0xc900c900c8f0c8f0c8e0c8e0c8d0c8c0c8b0c8a0c890c880c880c870c860c85,0xc9b0c9b0c9a0c990b880c980c980c970c960c950c940c940c930c930c920c91,0xca40ca40ca30ca30ca20ca20ca10ca10ca00ca00c9f0c9e0c9d0c9d0c9c0c9c,0xcae0cae0cae0cad0cac0cac0cab0caa0caa0ca90ca80ca80ca70ca60ca60ca5,0xcb80cb70cb70cb70cb60cb60cb60cb50cb50cb40cb30cb20cb10cb10cb00caf,0xcbe0cbd0cbd0cbd0cbd0cbc0cbb0cbb0cbb0cba0cba0cba0cb90cb90cb90cb8,0xcc30cc20cc20cc10cc10cc10cc00cc00cc00cbf0cbf0cbf0cbe0cbe0cbe0cbe,0x549054905480548054706e30cc706e10cc60cc60cc50cc50cc40cc40cc30cc3,0x17501740173017201710170016f016e0238041c041b054d054c054b054a054a,0xcd10cd10cd00ccf0bb10cce0ccd0ccc0ccb0cca0cc90cc90cc80cc80c920c91,0xcdb0cdb0cda0cda0cd90cd80cd70cd70cd60cd60cd50cd40cd30cd30cd20cd2,0xce30ce30ce30ce30ce20ce10ce10ce00ce00cdf0cde0cde0cde0cdd0cdc0cdb,0xce60ce60ce60ce60ce60ce50ce50ce50ce50ce50ce40ce40ce40ce40ce40ce3,0xcf00cef0cee0ced0ced0cec0ceb0cea0cea0cea0ce90ce90ce90ce80ce70ce7,0xcf90cf80cf80cf70cf70cf70cf60cf60cf50cf40cf40cf30cf20cf10cf10cf1,0xd020d020d010d000cff0cff0cfe0cfe0cfd0cfc0304030403050cfb0cfa0cfa,0x12a012a0d0b0d0b0d0a0d090d080d070d070d060d060d050d050d040d030d03]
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

def localPhase15 : Phase := ⟨64,32,192,6⟩
def refs15 : Array ℕ := #[0xd120d110d100d0f0d0e0d0d0d0d0d0c0d0c02800b510b510bef0bef0bee0c4f,0xc010d1d0d1c0d1b0d1a0d190d180d170d160d150d140d140d130bf80bf70bf7,0xa2d0a2d0a2d0d2309460d220d2209480d210d210d200d200d1f0d1e0c020c01,0xc080c080c080c080d260d260d260d260d260d250d240d240a2a0a2b0a2b0a2c,0xd2a0d290d290d290d280d280d270c080c080c080c080c080c080c080c080c08,0xc120c110c110c100c100c100c0f0c0f0c0f0d2c0d2c0d2c0d2b0d2b0d2b0d2a,0xd2f008a0d2e008900880087008602ac008402ab02aa0d2d0c150c140c130c12,0xe400e300e20b310b300b300c230c220c210c2000900c1f008e0d30008c008c,0xd370d370d360d350d350d340d340d330d320d31009b00e700e600e600e400e4,0xd000d00c250c250d3e0d3e0d3d0d3d0d3c0d3c0d3b0d3b0d3a0d3a0d390d38,0xb2e0b2e0b2d0b2d0b2c0b2b0b2b0c280c280c2702c302c302c20c260c2600d0,0xa490a490a480a480a480a470a470a460a460a460a450a450a450b2f0b2f0b2e,0x8710c290870087008700870095f095f095f095f095e095e095e095d095d095d,0xc2b077407740773077307730772077207720873087308730c2a087108710871,0x3e403e403e303e303e2045b065c065c065b0c2c065a065a077707770c2b0c2b,0xe400e30b310b310c2f0c2f0c2e0c210c2d0090008f01f501f501f401f30375,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0xc360c350c340c330c320c310c300d410d400d3f0962096109600a550a540a53,0xb3a0b3a0b3a0b3a0b390b390c390b370b370b370b360c380c380c3702ea0c36,0xb3d0b3c0b3c0b3c0b3c0c3b0c3b0c3b0c3b0c3b0c3a0c3a0c3a0c3a0c3a0b3a,0xc3f0c3e0c3e0c3d0c3d0c3d0c3c0c3c0d420d420b3f0b3e0b3e0b3e0b3d0b3d,0xc430c420c420c410c410c410d430d430b440b430b420b420c400c400c3f0c3f,0xc480c480c470c470d470d460d450d450d440b480c450c450c440c440c430c43,0xc4f0bee0bef0bef0bf00bf00d4a0d490d490d480c4d0c4c0c4c0c4b0c4a0c49,0xc580c580c570c560c550d4c0d4c0d4b0d4b02f80d090c520c510c500c4f0c4f,0xc610c610c600c600c5f0c5f0c5e0c5e0c5d0c5d0d4e0d4e0d4d0c5a0c590c59,0xa790a790d530d530c680c680c680c670c670c660d520d510d510d500d500d4f,0xc6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0b5c0b5c0a760a760a760a770a770a78,0xc6d0c6c0c6c0c6b0c6b0c6b0d540d540d540d540d540d540c6a0c6a0c6a0c6a,0xd5c0d5b0d5a0d590d580c730c720c710c710c700d570d570d560d560d550d55,0xc840c830c820c820c810c810d600d600d5f0d5e0d5d0c7b0c7a0c790c780d5c,0xc910c910d660d660c8e0c8e0c8d0c8c0c8b0d650d640d630d630d620d610c85,0xd6b0c9b0c9a0c990c990d6a0d6a0d690d680d670c940c940c930c930c920c91,0xd700d700d6f0d6f0d6e0ca20ca10ca10ca00ca00c9f0c9f0d6d0d6d0d6c0d6c,0xd760cae0cae0cad0cac0cac0d750d740d740d730d720d720ca70ca60ca60d71,0xcb80cb70cb70cb70cb60cb60cb60cb50cb50cb40cb30cb30d790d790d780d77,0xd7b0d7a0d7a0d7a0d7a0cbc0cbb0cbb0cbb0cba0cba0cba0cb90cb90cb90cb8,0xd810d800d800d7f0d7f0d7f0d7e0d7e0d7e0d7d0d7c0d7c0d7b0d7b0d7b0d7b,0x4190419041804180d850547054605e70d840d840d830d830d820d820d810d81,0xc900d8b0d660d8a0d890d880d870d86016d016c016b016a02340233041a041a,0xd970d970d960d950d940d930d920d910d900d8f0d8e0d8e0d8d0d8d0d8c0c90,0xda10da00d9f0d9f0d9e0d9d0d9c0d9c0d9b0d9b0d9a0cd50d990d990d980d98,0xda80da80da80da80da70da70ce20da60da60da50da40da40da40da30da20da1,0xdab0dab0dab0dab0dab0daa0daa0daa0daa0daa0da90da90da90da90da90da8,0xdb30db20cef0db10db10db00daf0dae0dae0dae0dad0dad0dad0dac0ce80ce8,0xdbc0dbb0dbb0dba0dba0dba0db90db90db80db70db70db60db50db40db40db4,0xdc60dc60dc50dc40dc30dc30dc20dc20dc10cfc0dc00dc00dbf0dbe0dbd0dbd,0xc4f0c4f0c500c500dcd0c520dcc0dcb0dcb0dca0dca0dc90dc90dc80dc70dc7]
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

def localPhase16 : Phase := ⟨64,32,198,6⟩
def refs16 : Array ℕ := #[0xdd00dcf0dce0d0f0d0e0d0d0d0d0d0c0d0c02800b510b510050005000510052,0xdd50dd40dd30dd20d1a0d190d180d170d160d150d140d140d130d130dd10dd1,0xb190b190a2d0d2309460d220d2209480d210d210d200d200d1f0d1e0dd60dd5,0xc080c080c080c080d260d260d260d260d260d250d240d240d240dd70dd70b18,0xd2a0d290d290d290d280d280d270d270d270d270d270d270d270c080c080c08,0xdd90dd80c110c100c100c100c0f0c0f0c0f0d2c0d2c0d2c0d2b0d2b0d2b0d2a,0xd2f008a0d2e008900880087008602ac008402ab02aa0d2d02a80ddb0dda0dd9,0x9700e300e20b310b300b300c230c220c210c2000900c1f008e0d30008c008c,0xd370d370d360d350d350d340d340d330d320d31009b0ddc0099009900970097,0xd000d00c250c250d3e0d3e0d3d0d3d0d3c0d3c0d3b0d3b0d3a0d3a0d390d38,0xb2e0b2e0b2d0b2d0b2c0b2b0b2b0c280c280c2702c302c302c20c260c2600d0,0xa490a490a480a480a480a470a470a460a460a460a450a450a450b2f0b2f0b2e,0x8710c290870087008700870095f095f095f095f095e095e095e095d095d095d,0xc2b077407740773077307730772077207720873087308730c2a087108710871,0x8a03e403e303e303e2045b065c065c065b0c2c065a065a077707770c2b0c2b,0xe400e30b310b310c2f0c2f0c2e0c210c2d0090008f008e008e008d008c008b,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0xc360c350c340c330c320c310c300d410d400d3f0de20de10de00ddf0dde0ddd,0xff00ff00ff00ff02ed0b390c390b370b370b370b360c380c380c3702ea0c36,0xb3d0b3c0b3c0b3c0b3c0c3b0c3b0c3b0c3b0c3b0c3a0c3a0c3a0c3a0c3a00ff,0xc3f0c3e0c3e0c3d0c3d0c3d0c3c0c3c0d420d420d420de40de40de40de30de3,0xc430c420c420c410c410c410d430d430de80de70de60de60de50de50c3f0c3f,0xc480c480c470c470d470d460d450d450d440d440deb0deb0dea0dea0de90c43,0x12a0bee0bef0bef0bf00bf00d4a0d490d490d480d480def0def0dee0ded0dec,0xdf10df10df00c560c550d4c0d4c0d4b0d4b02f80d090d0901290d0b012a012a,0xdf50df50df40df40df30df30c5e0c5e0c5d0c5d0d4e0d4e0d4d0d4d0df20df2,0xa790a790d530d530df80df80df80df70df70df60d520d510d510d500d500d4f,0xd540d540c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0b5d0b5d0b5d0b5e0a770a78,0xd550dfa0dfa0df90df90df90d540d540d540d540d540d540d540d540d540d54,0xdff0d5b0d5a0d590d580d580dfe0dfd0dfd0dfc0dfb0d570d560d560d550d55,0xe040e030165016501640c810d600d600d5f0d5e0d5d0e0203240e010e000dff,0xc910c910d660d660d890d890e080e070d860e060d640d630d630d620d610e05,0xd6b0d6b0e0e0e0d0e0d0e0c0e0c0d690d680d670e0b0e0b0e0a0e0a0e090175,0xe120e120d6f0d6f0d6e0d6e0e110e110e100e100e0f0c9f0d6d0d6d0d6c0d6c,0xd760d760d760e180e170e170e160d740d740d730d720d720e150e140e140e13,0xcb80cb70cb70cb70cb60cb60cb60cb50cb50cb40cb30cb30d790d790d780d77,0xd7b0d7a0d7a0d7a0d7a0e190ba20ba20ba20ba10ba10cba0cb90cb90cb90cb8,0xd810e1d0e1d0e1c0e1c0e1c0e1b0d7e0d7e0d7d0d7d0d7d0e1a0e1a0e1a0e1a,0x1660166041804180d850d850e1e05450544054405430d830d820d820d810d81,0xc900d8b0c8f0e210c8e0e200e1f0c8b016d016c016b016a0169016801670167,0xe270d970d960d950d940d930d920e260e250e240e230e230e220d8d0d8c0c90,0xda10da10e2d0e2d0e2c0e2b0e2a0d9c0d9b0d9b0d9a0d9a0e290e290e280e28,0xda80da80da80da80da70da70da70e2e0e2e026e026d026d0da40da30da20da1,0xe300e300e300e300dab0daa0daa0daa0daa0daa0e2f0e2f0e2f0e2f0e2f0022,0xdb30db20db20e340e340e330e320e310dae0dae0dad0dad0dad0dac0dac0dac,0xdbc0dbb0dbb0dba0dba0dba0e380e380e370e360e360e350db50db40db40db4,0xe3e0dc60dc50dc40dc30dc30dc20dc20dc10e3d0e3c0e3c0e3b0e3a0e390dbd,0x5200520c500c500dcd0c520dcc0dcb0dcb0dca0dca0e410e410e400e3f0e3f]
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

def localPhase17 : Phase := ⟨96,32,180,12⟩
def refs17 : Array ℕ := #[0xbf60bf6027e0bf50bf50bf30bf30e430bf20bf10e420e420bef0bef0bee012a,0x75b0b0d06360c0006370bff0e480e480e470e470e460e460e450e450e440e44,0x85008500850085108520852085308540855085508560757075707590759075b,0xc070c070c070c070c070c070c070c070b170b170e4a0e4a0e4a0a2a0a2a0e49,0xc0c0c0a0c0a0c0a0c0a0c090c080c080c080c080c080c080c080c070c070c07,0xc130e4d0e4d0e4c0e4c0c100e4b0b1c0c0e0b1a0c0d0c0d0b180c0c0c0c0c0c,0xb280b280b260b260b240b240b220b220b200b200c170c170c150c150e4e0c13,0xe400e300e200e20b300b300e4f0c220c220c200c200c1f0c1f0a380a370a37,0xe530e530e520e510e510b2a0e5000e900e900e800e700e700e600e600e400e4,0x2c602c60e5a01f90e590e590e580e580e570e570e560e560e550e550e540e54,0xe620e620e610e610e600e5f0e5f0e5e0e5e0e5e0e5d0e5c0e5c0e5b02c502c6,0x95f095f095e095e095e095d095d0a490a490a490e640e640e630e630e630e62,0xe6a0e690e690e690e680e680e670e670e670e660e660e660e650e650e65095f,0xe700e6f0e6f0e6e0e6e0e6e0e6d0e6d0e6d0e6c0e6c0e6c0e6b0e6b0e6a0e6a,0x8a045d03e3045c045b045b0e750e750c2c0e740e730e730e720e710e700e70,0xe400e30b310b310c2f0c2f0c2e0c210c2d0090008f008e02af008d008b008b,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0xc350c350c330c330c320c310c300965096409630962096109600a550a540a53,0xe790e790e790e790e780e780e780e770e770e770c380e760e7602ea02ea0c35,0xb3f0b3f0b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3d0e7c0e7b0e7b0e7a0e7a0e79,0xe830e820e820e810e810e800e7f0e7e0e7e0e7e0e7d0e7d0b400b400b400b3f,0xe8d0e8c0e8b0e8a0e8900670e880e870e870e860e860e860e850e850e840e84,0xe990e980e970e960e950e950e940e930e920e920e910e900e8f0e8f0e8e0e8d,0xc4f0bee0bef0bef0b510b510b500d0c0d0c0e9d0e9d0e9c0e9c0e9b0e9a0e9a,0xea00ea00e9f03840c5601240b540b530c540c530e9e0c520c510c500c4f0c4f,0xeac0c620eab0eaa0ea90ea80ea70ea60ea50ea40ea30ea30ea20ea20ea10ea1,0x988098809890989098a08960896089808980c6707a10c650c6507a30ead0eac,0xc6a0c6a0b5c0b5c0b5c0b5c0b5c0b5c0b5c0b5c0a760a760a760a7709870988,0xc6d0c6c0c6c0c6b0c6b0c6b0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a,0xc770c760c750c740c730c730c720c710c710c700c6f0c6f0c6e0c6e0c6d0c6d,0xc840c840eb60eb60eb50eb40eb30c7f0eb20c7e0eb10c7c0eb00c7a0eaf0eae,0xc900c900c8f0c8f0c8e0c8e0eb90c8c0c8c0c8a0c8a0eb80eb80eb70c860c86,0xebe0ebe0ebd0c990ebc0ebb0ebb0c960c960c950c940eba0c930c930c920c91,0xec90ec80ec70ec70ec60ec50ec40ec40ec30ec30ec20ec10ec00ec00ebf0ebf,0xed20ed20ed10ed10ed00ecf0ece0ecd0ecc0ecc0ecb0ecb0ecb0eca0eca0ec9,0xcbb0cba0cba0cba0cb90cb90cb90cb80cb80cb70ed60ed50ed50ed50ed40ed3,0xabd0abc0abc0ba60ba60ba60ba50ba50ba40ba40ba40ba40ba30ba30ba30cbb,0x8e20ed908e008df08df08df0ed80ed80ed80ed70ed70ed70abd0abd0abd0abd,0x54905ea054805e9054706e206e10edc0edb0edb07ea07ea0eda07e908e208e2,0x17501740173017201710170016f016e0238041c041b054d054c054b054a05eb,0xcd10cd10cd00ccf0bb10cce0ccd0ccc0ccb0cca0cc90cc90cc80cc80c920c91,0xee00ee00cda0edf0cd80cd80ede0ede0cd60edd0cd50cd40cd30cd30cd20cd2,0xee70ee70ee70ee60ee50ee40ee40ee30ee30ee30ee20ee20ee20cdc0ee10ee0,0xeea0eea0ee90ee90ee90ce70ce70ce70ce70ce70ee80ee80ee80ee80ee80ee7,0xef10ef00eef0eef0eee0eee0eed0eec0eec0eeb0eeb0eeb0ceb0ceb0bcd0eea,0xefa0ef90ef90ef80ef70ef70ef60ef50ef50ef40ef30ef30ef20ef20ef20ef1,0xf030f030f020f020f010f010f000eff0efe0efe0efd0efd0efc0efb0efa0efa,0x12a012a0d0b01290d090d090d080d070d4b0f050f050be70be70be60f040f04]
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

def localPhase18 : Phase := ⟨96,32,192,6⟩
def refs18 : Array ℕ := #[0xd120d1203690d0f0d0f0d0d0d0d004c0d0c0280004e004e0bef0bef0bee0c4f,0x75b0c01075c0d1c075e0d1a06380638063a063a063c063c063e0e450e440e44,0xa2c0a2c0a2c0a2d0945094509460947094809480949094a094a094c0759075b,0xc080c080c080c080c080c080c080c080d260d260c0a0c0a0e4a0a2a0a2a0f06,0xd2b0d290d290d290d290d280d270c080c080c080c080c080c080c080c080c08,0xc130e4d0e4d0e4c0e4c0c100e4b0e4b0c0f0f080d2c0d2c0f070d2b0d2b0d2b,0xd2f0d2f0d2e0d2e00880088008600860084008402aa02aa0c150c150e4e0c13,0xe400e300e200e20b300b300e4f0c220c220c200c200c1f0c1f0f0a0f090f09,0xf0e0f0e0f0d0f0c0f0c0d340f0b0d320d320d310ddc00e700e600e600e400e4,0x2c602c60e5a00d10f140f140f130f130f120f120f110f110f100f100f0f0f0f,0xe620e620e610e610e600e5f0e5f0e5e0e5e0e5e0e5d0e5c0e5c0e5b02c502c6,0x95f095f095e095e095e095d095d0a490a490a490e640e640e630e630e630e62,0xe6a0e690e690e690e680e680e670e670e670e660e660e660e650e650e65095f,0xe700e6f0e6f0e6e0e6e0e6e0e6d0e6d0e6d0e6c0e6c0e6c0e6b0e6b0e6a0e6a,0x3e4045d03e3045c045b045b0e750e750c2c0e740e730e730e720e710e700e70,0xe400e30b310b310c2f0c2f0c2e0c210c2d0090008f01f5037601f403750375,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0xc350c350c330c330c320c310c300d410d400d3f0962096109600a550a540a53,0xe790e790e790e790e780e780e780e770e770e770c380e760e7602ea02ea0c35,0xb3f0b3f0b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3d0e7c0e7b0e7b0e7b0e7b0e79,0xe830e820e820e810e810e800e7f0f150f150f150e7d0e7d0b400b400b400b3f,0xe8d0e8c0e8b0e8a0e890e890f170f160e870e860e860e860e850e850e840e84,0xe990e980e970e970f1b0f1b0f1a0f190f180e920e910e900e8f0e8f0e8e0e8d,0xc4f0bee0bef0bef0bf00bf00d4a0bf20bf20f1c0e9d0e9c0e9c0e9b0e9a0e9a,0xea00ea00e9f03840c5602140d4c01260d4b02f801280c520c510c500c4f0c4f,0xeac0c620eab0eaa0ea90ea80ea70ea60ea50ea50f1e0f1e0f1d0ea20ea10ea1,0xa780a780a790a79098a08960896089808980c67089a0d520d52089c0f200f1f,0xc6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0b5c0b5c0a760a760a760a770a770a78,0xc6d0c6c0c6c0c6b0c6b0c6b0d540d540d540d540d540d540c6a0c6a0c6a0c6a,0xd5c0d5b0d5a0d590d580c730c720c710c710c700d570d570d560d560d550d55,0xc840c840eb60eb60eb50eb50f230d600f220d5f0f210c7c0eb00c7a0eaf0c78,0xc910c910d660d660c8e0c8e0eb90c8c0c8c0d650d650f250f250f240d610c86,0xf280ebe0ebd0c990f270f260f260d680d680d670c940eba0c930c930c920c91,0xf2e0f2d0f2c0f2c0f2b0ec50ec40ec40ec30ec30ec20ec20f2a0f2a0f290f29,0xf320ed20ed10ed10ed00ecf0ecf0f310f300f300f2f0f2f0ecb0eca0eca0f2e,0xcbb0cba0cba0cba0cb90cb90cb90cb80cb80cb70ed60f350f350f350f340f33,0x9cd09cc09cc0abb0abb0ba60ba50ba50ba40ba40ba40ba40ba30ba30ba30cbb,0x6db0f3a07e60f390f390f390f380f380f380f370f360f3609cd09cd09cd09cd,0x4190483041804820d8505e805e706e006df06df06dd06dd0f3b06dc06db06db,0xc900d8b0d660d8a0d890d880d870d86016d016c016b016a02340233041a0484,0xd970d970d960d950d940d930d920d910d900d8f0d8e0d8e0d8d0d8d0d8c0c90,0xf400f3f0d9f0f3e0d9d0d9d0f3d0f3d0d9b0f3c0d9a0cd50d990d990d980d98,0xf480f480f480f470f460f450f440f430f430f430f420f420f420da20f410f40,0xcea0cea0ce90ce90ce90ce80ce80ce80ce80ce80f490f490f490f490f490f48,0xf500f4f0f4e0f4e0f4d0f4d0f4c0f4b0f4b0f4a0f4a0f4a0daf0daf0ceb0cea,0xf590f580f580f570f560f560f550f540f540f530f520f520f510f510f510f50,0xf620f620f610f610f600f600f5f0f5e0f5d0efe0f5c0f5c0f5b0f5a0f590f59,0xc4f0c4f0c500c510c520c520dcc0dcb0c540f660f660f650f650f640f630f63]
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

def localPhase19 : Phase := ⟨96,32,198,6⟩
def refs19 : Array ℕ := #[0xdd00dd006410d0f0d0f0d0d0d0d004c0d0c0280004e004e0050005000510052,0x8570dd508580dd3075e0d1a06380638063a063a063c063c063e063e0f670f67,0xb180b180a2c0a2d0945094509460947094809480949094a094a094c094c0857,0xc080c080c080c080c080c080c080c080d260d260c0a0c0a0c0a0d240d240c0c,0xd2b0d290d290d290d290d280d270d270d270d270d270d270d270c080c080c08,0xdda0f680e4d0e4c0e4c0c100e4b0e4b0c0f0f080d2c0d2c0f070d2b0d2b0d2b,0xd2f0d2f0d2e0d2e00880088008600860084008402aa02aa02a802a802a70dda,0x9700e300e200e20b300b300e4f0c220c220c200c200c1f0c1f0f0a0f090f09,0xf0e0f0e0f0d0f0c0f0c0d340f0b0d320d320d310ddc0ddc0099009900970097,0x2c602c60e5a00d10f140f140f130f130f120f120f110f110f100f100f0f0f0f,0xe620e620e610e610e600e5f0e5f0e5e0e5e0e5e0e5d0e5c0e5c0e5b02c502c6,0x95f095f095e095e095e095d095d0a490a490a490e640e640e630e630e630e62,0xe6a0e690e690e690e680e680e670e670e670e660e660e660e650e650e65095f,0xe700e6f0e6f0e6e0e6e0e6e0e6d0e6d0e6d0e6c0e6c0e6c0e6b0e6b0e6a0e6a,0x8a045d03e3045c045b045b0e750e750c2c0e740e730e730e720e710e700e70,0xe400e30b310b310c2f0c2f0c2e0c210c2d0090008f008e02af008d008b008b,0xa520a510a500a4f0a4e0a4d0a4c0a4b0a4a0b350b3402d80b3300e60b3200e4,0xc350c350c330c330c320c310c300d410d400d3f0de20de10de00ddf0dde0ddd,0xf6a0f6a0f6a0f6a0f690e780e780e770e770e770c380e760e7602ea02ea0c35,0xb3f0b3f0b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3d0e7c0e7b0e7b0e7b0e7b0f6a,0xe830e820e820e810e810e800e7f0f150f150f150f6b0f6b0c3c0c3c0c3c0d42,0xe8d0e8c0e8b0e8a0e890e890f170f160f160f6d0f6d0f6d0f6c0f6c0e840e84,0xe990e980e970e970f1b0f1b0f1a0f190f180f180f710f700f6f0f6f0f6e0e8d,0x12a0bee0bef0bef0bf00bf00d4a0bf20bf20f1c0f1c0f740f740f730f720f72,0xf760f760f7503840c5602140d4c01260d4b02f801280d0901290d0b012a012a,0xf1f0d4f0f7b0f7a0f790f780ea70ea60ea50ea50f1e0f1e0f1d0f1d0f770f77,0xa780a780a790a790a7a098b098b098d098d0df7089a0d520d52089c0f200f1f,0xd540d540c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0b5d0b5d0b5d0b5e0a770a78,0xd550dfa0dfa0df90df90df90d540d540d540d540d540d540d540d540d540d54,0xdff0d5b0d5a0d590d580d580dfe0dfd0dfd0dfc0dfb0d570d560d560d550d55,0xe040e040f7e0f7e0f7d0eb50f230d600f220d5f0f210d5d0f7c032403230e00,0xc910c910d660d660d890d890f7f0e070e070e060d650f250f250f240d610d61,0xf280f280f830e0d0f820f810f810d680d680d670e0b0f800e0a0e0a0e090175,0xf890f880f2c0f2c0f2b0f870f860f860f850f850f840ec20f2a0f2a0f290f29,0xf320f320f8d0f8d0f8c0f8b0f8b0f310f300f300f2f0f2f0f2f0f8a0f8a0f89,0xcbb0cba0cba0cba0cb90cb90cb90cb80cb80cb70ed60f350f350f350f340f33,0x9cd09cc09cc0abb0abb0abb0aba0aba0ab90ab90ab90ba40ba30ba30ba30cbb,0x6db0f9006d907e507e507e50f8f0f380f380f370f370f370f8e0f8e0f8e0f8e,0x166032b041804820d850f91054505e605e505e505e406dd0f3b06dc06db06db,0xc900d8b0c8f0e210c8e0e200e1f0c8b016d016c016b016a016901680167032c,0xe270d970d960d950d940d930d920e260e250e240e230e230e220d8d0d8c0c90,0xf400f400e2d0f930e2b0e2b0f920f3d0d9b0f3c0d9a0d9a0e290e290e280e28,0xf480f480f480f470f460f450f45001e001e001e026c026c0f420da20f410f40,0xdae0dae0dad0dad0ce90ce80ce80ce80ce80ce80f950f950f950f950f950f94,0xf500f4f0f990f990f980f980f970f960f4b0f4a0f4a0f4a0daf0daf0daf0dae,0xf590f580f580f570f560f560f9d0f9c0f9c0f9b0f9a0f9a0f510f510f510f50,0xfa20f620f610f610f600f600f5f0f5e0f5d0f5d0fa10fa10fa00f9f0f9e0f59,0x5200520c500c510c520c520dcc0dcb0c540f660f660fa50fa50fa40fa30fa3]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((132:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((90:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((84:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((84:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
            91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((108:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          by_cases hcut4 : φ ≤ ((96:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
              91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
              91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((120:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hφ hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
              91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hφ hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
              91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((180:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((156:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((156:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((144:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((156:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((156:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((168:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((156:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((192:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((198:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
              91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((198:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((192:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
            91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((198:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
              91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((198:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase19.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase19,localGrid] using And.intro hR2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase19 localHeights19
              91371 checked19 mass19 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
