import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
  | 0 => #[0x3f0700,0x400700,0x90008400701,0xf000f410702,0x150014410703,0x1c001a420804,0x21001e430805,0x260022440806,0x2c0026440807,0x310029450808,0x35002d460809,0x37002f460909,0x3c003247090a,0x40003548090b,0x45003749090c,0x4a003a4a090d,0x4e003c4b090e,0x5500414c0a0f,0x5900434c0a10,0x5900434d0a10,0x5e00454e0a11,0x6200474f0a12,0x620047500a12,0x670048500a13,0x69004c510b13,0x6e004e510b14,0x6e004e520b14,0x73004f520b15,0x73004f530b15,0x770050540b16,0x7a0055540c16,0x7a0055550c16,0x7e0056550c17,0x81005a550d17,0x81005a540d17,0x7c0059540d16,0x7e005c540e16,0x7e005c530e16,0x79005b530e15,0x79005b520e15,0x79005b510e15,0x740059510e14,0x740059500e14,0x6f0056500e13,0x6f00564f0e13,0x7100594f0f13,0x6c00574f0f12,0x6c00574e0f12,0x6700544d0f11,0x6200514c0f10,0x6200514b0f10,0x5d004e4b0f0f,0x5d004e4a0f0f,0x58004b4a0f0e,0x58004b490f0e,0x520047490f0d,0x54004949100d,0x4e004548100c,0x49004147100b,0x43003d46100a,0x3e0038451009,0x380034441008,0x32002f441007,0x2c002a431006]
  | 1 => #[0x260024421005,0x270025421105,0x20001f421104,0x20001f411104,0x1a0019411103,0x120012411102,0xa000a401101,0x401100,0x3f1100,0x3f1101,0x3e1101,0x3e1102,0x3e1202,0x3e1203,0x1400123e1204,0x700063d1204,0x1700153d1205,0x20001e3d1206,0x2800253d1207,0x30002c3d1208,0x3600323d1209,0x3d00373d120a,0x44003d3d130b,0x4a00423d130c,0x4d00443e130c,0x5200493e130d,0x58004d3e130e,0x5e00513e130f,0x6000533f130f,0x6500573f1310,0x6d005c401311,0x720060401312,0x720060411312,0x790065411413,0x790065421413,0x7e0068421414,0x7e0068431414,0x84006b441415,0x84006b451415,0x8a006e451416,0x8a006e461416,0x8a006e471416,0x8f0071471417,0x8f0071481417,0x8f0071491417,0x910073491517,0x9100734a1517,0x9100734b1517,0x9100734c1517,0x9100734d1517,0x8b00704e1516,0x85006d4e1515,0x85006d4f1515,0x80006a4f1514,0x80006a4e1514,0x81006c4e1614,0x7b00694e1613,0x7600654e1612,0x7000614e1611,0x7000614d1611,0x6a005d4d1610,0x6500594d160f,0x6500594c160f,0x5f00554c160e]
  | 2 => #[0x5900514b160d,0x54004c4b160c,0x54004c4a160c,0x4e00474a160b,0x48004349160a,0x42003e481609,0x3c0038471608,0x360033461607,0x2f002d461606,0x2f002d451606,0x290027451605,0x290027441605,0x220021441704,0x220021431704,0x1b001b431703,0x140013421702,0xb000b411701,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1701,0x3d1702,0x3c1702,0x3b1703,0x3b1704,0x3a1704,0x3a1705,0x391705,0x391706,0x381706,0x371707,0x170014371708,0xe000b361708,0x1f001b361709,0x190015351709,0x26002135170a,0x21001c34170a,0x2c002734170b,0x28002333170b,0x32002c33170c,0x2f002832170c,0x38003132170d,0x3e003631170e,0x46003d31170f,0x44003a30170f,0x4c0041301710,0x540047301711,0x5100452f1711,0x59004b2f1712,0x6000512f1713,0x6700562f1714,0x6e005b2f1715,0x7500602f1716,0x770061301716,0x7e0066301717,0x7f0067311717,0x810068321717,0x820069331717,0x84006b341717,0x85006c351717,0x86006d361717,0x88006e371717,0x82006a371716]
  | 3 => #[0x83006c381716,0x84006d391716,0x7e0069391715,0x80006a3a1715,0x81006c3b1715,0x7b00683b1714,0x7d00693c1714,0x7700653c1713,0x7800663d1713,0x7400643e1712,0x7000613f1711,0x6a005d3f1710,0x6c005f401710,0x66005b40170f,0x60005640170e,0x60005641170e,0x5a005241170d,0x59005141160d,0x54004c41160c,0x4e004741160b,0x48004342160a,0x42003e421609,0x3c0038421608,0x360033421607,0x2f002d421606,0x2f002d411606,0x290027411605,0x220021411604,0x1b001a411603,0x130013411602,0x130013401602,0xb000b401601,0x401600,0x3f1600,0x3e1601,0x3d1602,0x3d1603,0x3c1604,0x3c1504,0x3b1505,0xc000a3a1506,0x140012391507,0x1b0018381508,0x22001e371509,0x28002336150a,0x2e002835150b,0x33002c34150c,0x30002933150c,0x39003133150d,0x36002e32150d,0x3e003532150e,0x3b003331150e,0x44003a31150f,0x41003730150f,0x49003e301510,0x47003b2f1510,0x4400392e1510,0x4c003f2e1511,0x4a003d2d1511,0x5000412d1412,0x4e003f2c1412,0x5500452c1413,0x5300432b1413,0x5b00492b1414]
  | 4 => #[0x5900472a1414,0x60004c2a1415,0x5e004b291415,0x660050291416,0x64004e281416,0x6b0053281417,0x690051281317,0x5f0049281216,0x61004b291216,0x5a0046291215,0x5c00472a1215,0x5500422a1214,0x5700442b1214,0x5200412c1213,0x5200402d1113,0x4a003b2d1112,0x4d003d2e1112,0x4500372e1111,0x4800392f1111,0x420036301110,0x450038311110,0x3d003231110f,0x40003532110f,0x38002e32110e,0x3b003133110e,0x33002a33110d,0x36002d34110d,0x2f002835100c,0x2a002436100b,0x25002037100a,0x20001b381009,0x1b0017391008,0x1600123a1007,0x3a1006,0x10000e3b1006,0x3b1005,0xa00083c1005,0x3c0f04,0x3d0f04,0x3d0f03,0x3d0f02,0x3e0f02,0x3e0f01,0x3f0f01,0x3f0f00,0x400f00,0xa000a400f01,0x120011400f02,0x120011400e02,0x190018400e03,0x1f001e410e04,0x250023410e05,0x2b0028410e06,0x31002d410e07,0x370032410e08,0x3c0036410e09,0x3c0036400e09,0x400039400d0a,0x46003d400d0b,0x4b0040400d0c,0x48003e3f0d0c,0x4e00413f0d0d,0x5300453f0d0e,0x5100433e0d0e]
  | 5 => #[0x5600463e0d0f,0x5900463e0c10,0x5700453d0c10,0x5c00473d0c11,0x5a00463c0c11,0x6000493c0c12,0x5e00473b0c12,0x63004a3b0c13,0x6100483a0c13,0x650049390c14,0x620046390b14,0x650047380b15,0x640045370b15,0x620044360b15,0x670046360b16,0x650045350b16,0x640044340b16,0x660042340a17,0x640041330a17,0x62003f320a17,0x60003e310a17,0x5f003d300a17,0x5b0038300917,0x5900372f0917,0x5700352e0917,0x5100332e0916,0x4f00312d0916,0x4b002c2d0816,0x4400292d0815,0x3e00252d0814,0x32001c2d0713,0x2900162d0712,0x2d00192e0712,0x2500142e0711,0x1f00102f0710,0x1a000d30070f,0x11000630060f,0x30060e,0x6000131060e,0x31060d,0x32060d,0x32060c,0x33060c,0x33060b,0x34060b,0x34060a,0x35060a,0x350509,0x360509,0x360508,0x370508,0x370507,0x380506,0x390506,0x390505,0x3a0505,0x3a0504,0x3b0404,0x3b0403,0x3c0402,0x3d0402,0x3d0401,0x3e0401,0x3e0400]
  | 6 => #[0x3f0400,0x400300,0x70007410301,0xd000c420302,0x12000f430303,0x170012430304,0x170012440304,0x1b0015440305,0x1b0015450305,0x1f0017450306,0x1f0017460306,0x200012460207,0x240012470208,0x270012470209,0x270012480209,0x2b001248020a,0x2b001249020a,0x2e001349020b,0x2900094a010c,0x2b00094a010d,0x2b00094b010d,0x2d00094b010e,0x2f00094b010f,0x2f00094c010f,0x3100094c0110,0x4c0011,0x4d0012,0x4d0013,0x4d0014,0x4d0015,0x4c0015,0x4c0016,0x4b0016,0x4b0017,0x4a0017,0x490017,0x3a0009490117,0x3a0009480117,0x3a0009470117,0x3a0009460117,0x3a0009450117,0x4b0013450217,0x490013440216,0x490013430216,0x470013420215,0x51001c420315,0x51001c410315,0x4e001c410314,0x4e001c400314,0x4a001b3f0313,0x47001b3f0312,0x44001b3e0312,0x4700233e0411,0x4500223d0411,0x4100213d0410,0x3d00213d040f,0x3a001f3c040f,0x36001e3c040e,0x3500223c050d,0x3000203c050c,0x2b001d3c050b,0x25001a3c050a,0x1f00163c0509,0x1b00143c0608]
  | 7 => #[0x12000d3c0607,0x3c0606,0x3c0605,0x3d0605,0x3d0604,0x3d0603,0x3e0602,0x3e0702,0x3e0701,0x400800,0x90009400801,0x10000f410802,0x160015410803,0x270023440906,0x2d0027440907,0x32002b450908,0x47003a490a0c,0x4b003d4a0a0d,0x50003f4b0a0e,0x6000494e0b11,0x65004a4f0b12,0x65004a500b12,0x69004c500b13,0x750053530c15,0x83005e550e17,0x83005e540e17,0x7b005e510f15,0x76005c510f14,0x76005c500f14,0x710059500f13,0x6300534b1010,0x5e00504b100f,0x5e00504a100f,0x59004c4a100e,0x59004c49100e,0x390035441108,0x330030441107,0x2d002a431106,0x3f1200,0x3f1201,0x3e1201,0x30002d3d1308,0x3700333d1309,0x3e00383d130a,0x6700593f1410,0x6e005e401411,0x730062401412,0x730062411412,0x8b0070471516,0x910073471517,0x910073481517,0x8700704e1615,0x8700704f1615,0x81006c4f1614,0x3c0039471708,0x360033461707,0x30002e461706,0x30002e451706,0x290028451705,0x290028441705,0x6a005d401610,0x65005940160f,0x5f005540160e,0x5f005541160e]
  | 8 => #[0x3e1501,0x3d1502,0x3d1503,0x3f003530140f,0x48003c301410,0x4500392f1410,0x4200372e1410,0x4a003e2e1411,0x48003b2d1411,0x63004d291316,0x62004c281316,0x67004e281217,0x5a00452a1115,0x5200402a1114,0x5500422b1114,0x4f003e2c1113,0x3b003031100f,0x3e003332100f,0x36002c32100e,0x39002f33100e,0x31002833100d,0x34002b34100d,0x190015390f08,0x1400113a0f07,0x3a0f06,0xe000c3b0f06,0x3b0f05,0x800063c0f05,0x3f0e00,0x400e00,0xa000a400e01,0x2b0027410d06,0x30002c410d07,0x360031410d08,0x3b0035410d09,0x3b0035400d09,0x4c003f3f0c0d,0x5100423f0c0e,0x4f00413e0c0e,0x5400443e0c0f,0x5c00443b0b12,0x6100463b0b13,0x5f00453a0b13,0x5f0040360a15,0x640042360a16,0x620041350a16,0x610040340a16,0x5d0039310917,0x5300302e0817,0x4d002e2e0816,0x4000242d0715,0x3900202d0714,0x1e000d2e0611,0x18000a2f0610,0x32050c,0x33050c,0x33050b,0x34050b,0x34050a,0x35050a,0x370407,0x380406,0x390406,0x390405]
  | 9 => #[0x3a0405,0x3a0404,0x3d0302,0x3d0301,0x3e0301,0x3e0300,0x3f0300,0x15000f430204,0x15000f440204,0x190010440205,0x190010450205,0x1d0011450206,0x1d0011460206,0x210009470109,0x210009480109,0x24000948010a,0x24000949010a,0x26000949010b,0x4b000e,0x4b000f,0x4c000f,0x4c0010,0x3a00094b0117,0x3a00094a0117,0x4b0013470217,0x4b0013460217,0x53001c440316,0x53001c430316,0x5000243f0413,0x4c00233f0412,0x4a00233e0412,0x4500283d0510,0x4100273d050f,0x3e00253c050f,0x3a00243c050e,0x2e00213c060b,0x28001e3c060a,0x2200193c0609,0x3c0705,0x500033d0705,0x3d0704,0x3d0703,0x3f0800,0x10000f410902,0x160015410903,0x1c001a420904,0x22001f430905,0x380030460a09,0x3d0034470a0a,0x420037480a0b,0x5700444c0b0f,0x5b00474c0b10,0x5b00474d0b10,0x6b0050510c13,0x700052510c14,0x700052520c14,0x750053520c15,0x7c0059550d16,0x810060530f16,0x7b005e530f15,0x7b005e520f15,0x6e00594e1012,0x6800564d1011,0x6300534c1010]
  | 10 => #[0x4a004247110b,0x44003e46110a,0x3f0039451109,0x1a0019411203,0x130012411202,0xa000a401201,0x401200,0x900073d1304,0x1700163d1305,0x21001f3d1306,0x2900263d1307,0x59004f3e140e,0x5f00533e140f,0x6100553f140f,0x85006d451515,0x8b0070451516,0x8b0070461516,0x8d00734e1616,0x4f00484a170b,0x49004349170a,0x43003e481709,0x7300623e1612,0x6f00603f1611,0x69005c3f1610,0xb000b401501,0x401500,0x3f1500,0x2e002733140c,0x37002f33140d,0x34002c32140d,0x3d003432140e,0x3a003131140e,0x42003831140f,0x5e004a2a1315,0x5c0048291315,0x5f0048291116,0x580043291115,0x4b003a2e1012,0x4300352e1011,0x4600372f1011,0x400034301010,0x430036311010,0x290022360f0b,0x24001e370f0a,0x1f001a380f09,0x3d0e03,0x3d0e02,0x3e0e02,0x3e0e01,0x3f0e01,0x180017400d03,0x1f001d410d04,0x250022410d05,0x3f0037400c0a,0x44003b400c0b,0x49003e400c0c,0x47003c3f0c0c,0x5700433e0b10,0x5500423d0b10,0x5a00443d0b11,0x5800433c0b11,0x5d00453c0b12,0x5f0042390a14,0x630042380a15]
  | 11 => #[0x610041370a15,0x62003d340917,0x60003c330917,0x5f003b320917,0x570033300817,0x5500322f0817,0x4600272d0716,0x2c00162d0613,0x2300102d0612,0x2700142e0612,0x30050f,0x30050e,0x31050e,0x31050d,0x32050d,0x34040a,0x35040a,0x350409,0x360409,0x360408,0x370408,0x390305,0x3a0305,0x3a0304,0x3b0304,0x3b0303,0x3c0302,0x400200,0x70006410201,0xc000a420202,0x10000d430203,0x150009450105,0x190009450106,0x190009460106,0x1c0009460107,0x1f0009470108,0x49000b,0x4a000c,0x4a000d,0x4b000d,0x3900094c0116,0x3900094b0116,0x4b0013490217,0x4b0013480217,0x56001c460317,0x56001c450317,0x580024420415,0x580024410415,0x550024410414,0x550024400414,0x51002b3f0512,0x4f002a3e0512,0x4b002a3e0511,0x4900293d0511,0x3d00293c060e,0x3800273c060d,0x3300243c060c,0x24001c3c0709,0x1d00173c0708,0x1500103c0707,0x700043c0706,0x3e0802,0x3e0801,0x3f0900]
  | 12 => #[0x400900,0x90009400901,0x230020430a05,0x280025440a06,0x2e0029440a07,0x33002d450a08,0x48003c490b0c,0x4d003f4a0b0d,0x5200424b0b0e,0x62004c4e0c11,0x67004e4f0c12,0x67004e500c12,0x6b0050500c13,0x770057530d15,0x860062540f17,0x810060540f16,0x78005e511014,0x78005e501014,0x73005c501013,0x73005c4f1013,0x6e00594f1012,0x5a004e4a110e,0x5a004e49110e,0x55004a49110d,0x4f004648110c,0x2e002b431206,0x270025421205,0x21001f421204,0x21001f411204,0x3e1302,0x300033e1303,0x1400133e1304,0x4e00463e140c,0x53004a3e140d,0x85006d441515,0x9200764d1617,0x820068341617,0x83006a351617,0x85006b361617,0x86006c371617,0x800068371616,0x82006a381616,0x83006b391616,0x7d0067391615,0x7e00683a1615,0x80006a3b1615,0x7a00663b1614,0x7b00673c1614,0x7500633c1613,0x7700653d1613,0x47004242150a,0x41003d421509,0x3b0038421508,0x350032421507,0x2f002d421506,0x2f002d411506,0x290027411505,0x220021411504,0x1b001a411503,0x130013411502,0x130013401502,0x3c1404,0x3b1405,0xa00083a1406]
  | 13 => #[0x130010391407,0x1a0017381408,0x20001c371409,0x26002136140a,0x2c002635140b,0x32002b34140c,0x3e003330130f,0x46003a301310,0x4300382f1310,0x4100352e1310,0x49003b2e1311,0x4600392d1311,0x4e003f2d1312,0x4c003d2c1312,0x5300432c1313,0x5100412b1313,0x5900472b1314,0x5700452a1314,0x64004b281117,0x5d0046281116,0x550040291015,0x5700422a1015,0x50003d2a1014,0x52003f2b1014,0x4d003c2c1013,0x50003e2d1013,0x4800382d1012,0x3e0031300f10,0x410034310f10,0x39002e310f0f,0x3c0030320f0f,0x34002a320f0e,0x38002d330f0e,0x2f0026330f0d,0x330029340f0d,0x2e0026350f0c,0x270020360e0b,0x22001c370e0a,0x1d0018380e09,0x180014390e08,0x12000f3a0e07,0x3a0e06,0xc000a3b0e06,0x3b0e05,0x500033c0e05,0x3c0e04,0x3d0e04,0x3d0d02,0x3e0d02,0x3e0d01,0x3f0d01,0x3f0d00,0x400d00,0xa000a400d01,0x110011400d02,0x180017400c03,0x1e001c410c04,0x240022410c05,0x2a0027410c06,0x2f002b410c07,0x35002f410c08,0x3a0033410c09,0x3a0033400c09,0x3e0036400b0a]
  | 14 => #[0x430039400b0b,0x48003c400b0c,0x46003a3f0b0c,0x4b003d3f0b0d,0x5000403f0b0e,0x4d003e3e0b0e,0x5200413e0b0f,0x5500403e0a10,0x53003f3d0a10,0x5800413d0a11,0x56003f3c0a11,0x5b00423c0a12,0x5900403b0a12,0x5e00423b0a13,0x5c00413a0a13,0x5c003d390914,0x5f003e380915,0x5e003d370915,0x5c003c360915,0x61003d360916,0x5f003c350916,0x590036340816,0x5e0038340817,0x5d0037330817,0x5b0035320817,0x590034310817,0x52002d300717,0x50002c2f0717,0x4e002b2e0717,0x4800282e0716,0x4000212d0616,0x3a001e2d0615,0x2c00142d0514,0x24000f2d0513,0x1a00092d0512,0x20000d2e0512,0x1400062e0511,0xb00022f0510,0x2f0410,0x30040f,0x30040e,0x31040e,0x31040d,0x32040d,0x32040c,0x33030c,0x33030b,0x34030b,0x34030a,0x35030a,0x350309,0x360309,0x360308,0x370308,0x370307,0x380306,0x390306,0x390205,0x3a0205,0x3a0204,0x3b0204,0x3b0203,0x3c0202,0x3d0202]
  | 15 => #[0x3d0201,0x3e0201,0x3e0100,0x3f0100,0x400100,0x60005410101,0xa0007420102,0xe0009430103,0x120009430104,0x120009440104,0x440005,0x450005,0x450006,0x460006,0x460007,0x470008,0x470009,0x480009,0x48000a,0x49000a,0x3700094d0114,0x3800094d0115,0x3800094c0115,0x4b00134b0217,0x4b00134a0217,0x56001c480317,0x56001c470317,0x5b0024440416,0x5b0024430416,0x5a002c410514,0x5a002c400514,0x55002b3f0513,0x49002e3d0610,0x44002c3d060f,0x42002b3c060f,0x3600283c070c,0x3000253c070b,0x2b00213c070a,0x3c0805,0x900073d0805,0x3d0804,0x3d0803,0x3f0a00,0x400a00,0x90009400a01,0x100010410a02,0x170016410a03,0x1d001b420a04,0x230021430b05,0x290026440b06,0x2f002a440b07,0x34002e450b08,0x390032460b09,0x3e0036470b0a,0x430039480b0b,0x49003e490c0c,0x4e00414a0c0d,0x5300444b0c0e,0x5800474c0c0f,0x5d00494c0c10,0x5d00494d0c10,0x64004f4e0d11,0x6900514f0d12,0x690051500d12]
  | 16 => #[0x6e0053500d13,0x6e0053510d13,0x720055510d14,0x720055520d14,0x770057520d15,0x7e005c550e16,0x860062550f17,0x880065541017,0x830063541016,0x830063531016,0x7d0061531015,0x7d0061521015,0x7d0061511015,0x74005e4f1113,0x6f005b4f1112,0x6f005b4e1112,0x6a00584d1111,0x6500554c1110,0x6500554b1110,0x5f00524b110f,0x5f00524a110f,0x56004c49120d,0x50004848120c,0x4b004347120b,0x45003f46120a,0x3f003a451209,0x3a0035441208,0x340030441207,0x1a0019411303,0x130012411302,0xb000a401301,0x401300,0x3f1300,0x3f1301,0x3e1301,0x22001f3d1406,0x2a00273d1407,0x31002d3d1408,0x3800333d1409,0x3f00393d140a,0x45003e3d140b,0x4b00433d140c,0x6f0060401511,0x750063401512,0x750063411512,0x7a0067411513,0x7a0067421513,0x80006a421514,0x80006a431514,0x920076491617,0x9200764a1617,0x9200764b1617,0x9200764c1617,0x6000564c170e,0x5a00524b170d,0x54004d4b170c,0x54004d4a170c,0x7c0063301617,0x7d0065311617,0x7f0066321617,0x800067331617,0x69005c401510,0x64005840150f,0x5e005440150e]
  | 17 => #[0x5e005441150e,0x59004f41150d,0x53004b41150c,0x4d004641150b,0x130013401402,0xb000b401401,0x401400,0x3f1400,0x3e1401,0x3d1402,0x3d1403,0x1f001b371309,0x25002036130a,0x2b002535130b,0x30002934130c,0x2d002633130c,0x36002e33130d,0x33002b32130d,0x3b003232130e,0x38002f31130e,0x41003631130f,0x4c003d2d1212,0x4a003b2c1212,0x4f003f2b1213,0x620048281017,0x5b0043281016,0x5d0045291016,0x55003f2a0f15,0x4e003a2a0f14,0x50003c2b0f14,0x4b00392c0f13,0x4d003b2d0f13,0x4600352d0f12,0x4800382e0f12,0x4100322e0f11,0x4300342f0f11,0x3c002f300e10,0x3f0031310e10,0x37002b310e0f,0x3a002e320e0f,0x320027320e0e,0x36002b330e0e,0x2d0024330e0d,0x310027340e0d,0x2c0024350e0c,0x1b0016380d09,0x160012390d08,0x10000d3a0d07,0x3a0d06,0xa00073b0d06,0x3b0d05,0x3c0d05,0x3c0d04,0x3d0d04,0x3d0d03,0x3d0c02,0x3e0c02,0x3e0c01,0x3f0c01,0x3f0c00,0x400c00,0xa0009400c01,0x110011400c02,0x170016400b03]
  | 18 => #[0x1e001c410b04,0x230021410b05,0x290026410b06,0x2f002a410b07,0x34002e410b08,0x390032410b09,0x390032400b09,0x3d0034400a0a,0x420037400a0b,0x47003a400a0c,0x4400383f0a0c,0x49003b3f0a0d,0x4e003d3f0a0e,0x4c003b3e0a0e,0x51003e3e0a0f,0x53003d3e0910,0x51003b3d0910,0x56003d3d0911,0x54003c3c0911,0x59003e3c0912,0x57003c3b0912,0x5b003e3b0913,0x59003d3a0913,0x590039390814,0x5c0039380815,0x5a0038370815,0x580037360815,0x5d0038360816,0x570032350716,0x550031340716,0x5a0032340717,0x580031330717,0x560030320717,0x54002f310717,0x4d0027300617,0x4b00262f0617,0x4800252e0617,0x42001e2e0517,0x3c001c2e0516,0x39001a2d0516,0x3300172d0515,0x23000c2d0414,0x1900072d0413,0x800012d0412,0x1400052e0412,0x2e0311,0x2f0310,0x30030f,0x30030e,0x31030e,0x31030d,0x32030d,0x32030c,0x33020c,0x33020b,0x34020b,0x34020a,0x35020a,0x350209,0x360209,0x360208,0x370208,0x370107,0x380106]
  | 19 => #[0x390106,0x390105,0x3a0105,0x3a0104,0x3b0104,0x3b0103,0x3c0102,0x3d0102,0x3d0101,0x3e0001,0x3e0000,0x3f0000,0x400000,0x410001,0x420002,0x430003,0x430004,0x440004,0x3300094c0111,0x3400094d0112,0x3500094d0113,0x4500134d0214,0x4700134d0215,0x4700134c0215,0x4900134c0216,0x53001c4c0316,0x53001c4b0316,0x56001c4b0317,0x56001c4a0317,0x56001c490317,0x5e0024480417,0x5e0024470417,0x5e0024460417,0x5e0024450417,0x64002c450517,0x61002c440516,0x61002c430516,0x5e002c420515,0x5e002c410515,0x5f0033410614,0x5f0033400614,0x5900323f0613,0x5500313f0612,0x5300313e0612,0x5200353e0711,0x5000343d0711,0x4c00333d0710,0x4700313d070f,0x45002f3c070f,0x40002d3c070e,0x3b002b3c070d,0x38002b3c080c,0x3300273c080b,0x2d00233c080a,0x26001f3c0809,0x1f00193c0808,0x1700123c0807,0xe000b3c0906,0x3c0905,0xc00093d0905,0x3d0904,0x3d0903,0x3e0902,0x3e0901]
  | 20 => #[0x90008410701,0x150014420703,0x1c001a430804,0x21001e440805,0x260022450806,0x2c0026450807,0x310029460808,0x37002f470909,0x3c003248090a,0x40003549090b,0x4500374a090c,0x4a003a4b090d,0x4e003c4c090e,0x5500414d0a0f,0x5900434e0a10,0x5e00454f0a11,0x670048510a13,0x73004f540b15,0x81005a530d17,0x7c0059530d16,0x7e005c520e16,0x79005b500e15,0x7400594f0e14,0x6f00564e0e13,0x7100594e0f13,0x6c00574d0f12,0x6c00574c0f12,0x6700544c0f11,0x6700544b0f11,0x6200514a0f10,0x5d004e490f0f,0x58004b480f0e,0x520047480f0d,0x54004947100d,0x4e004547100c,0x4e004546100c,0x49004146100b,0x43003d45100a,0x3e0038441009,0x380034431008,0x32002f431007,0x2c002a421006,0x120012401102,0x200023f1102,0x1d001b3e1205,0x2500233e1206,0x2c00293e1207,0x33002f3e1208,0x3a00353e1209,0x40003a3e120a,0x42003c3f120a,0x4900423f130b,0x4f00473f130c,0x55004b3f130d,0x57004d40130d,0x5c005140130e,0x62005540130f,0x62005541130f,0x670059411310,0x670059421310,0x6d005c421311,0x720060431312,0x790065441413,0x790065451413]
  | 21 => #[0x7e0068451414,0x7e0068461414,0x84006b461415,0x84006b471415,0x84006b481415,0x8a006e481416,0x8a006e491416,0x8a006e4a1416,0x8f00714a1417,0x8f00714b1417,0x8f00714c1417,0x9100734e1517,0x9100734f1517,0x8b0070501516,0x85006d501515,0x80006a501514,0x81006c501614,0x7b0069501613,0x7b00694f1613,0x7600654f1612,0x7000614f1611,0x6a005d4e1610,0x5f00554d160e,0x5900514c160d,0x36002f34170c,0x3b003433170d,0x41003832170e,0x49003f32170f,0x4e0043311710,0x560049311711,0x5d004f311712,0x640054311713,0x6b0059311714,0x72005e311715,0x7a0064321716,0x7c0065331716,0x89006f381717,0x8b0071391717,0x8c00723a1717,0x86006e3a1716,0x87006f3b1716,0x8900703c1716,0x83006d3c1715,0x84006e3d1715,0x85006f3e1715,0x80006c3e1714,0x81006d3f1714,0x7b00693f1713,0x7d006a401713,0x770067401712,0x770067411712,0x710063411711,0x6c005f411710,0x6c005f421710,0x66005b42170f,0x60005642170e,0x5a005243170d,0x59005143160d,0x54004c43160c,0x4e004743160b,0x48004343160a,0x42003e431609,0x3c0038431608,0x360033431607]
  | 22 => #[0x290027421605,0x220021421604,0x3c1603,0x3b1504,0x3a1505,0x391506,0x90006381507,0x140011371508,0x1c0018361509,0x23001e35150a,0x2a002434150b,0x32002b31150d,0x38003030150e,0x3e00342f150f,0x5e00492b1215,0x5900462c1214,0x5400432d1213,0x5400422e1113,0x4f003f2f1112,0x4a003c301111,0x48003b321110,0x43003733110f,0x3e003434110e,0x39003035110d,0x33002b36100c,0x2e002837100b,0x2a002438100a,0x250020391009,0x21001d3a1008,0x1c00193b1007,0x1800163c1006,0x1f001e400e04,0x250023400e05,0x2b0028400e06,0x31002d400e07,0x370032400e08,0x33002f3f0e08,0x3900333f0e09,0x3e00363f0d0a,0x43003a3f0d0b,0x4000383e0d0b,0x46003c3e0d0c,0x49003d3d0d0d,0x4e00413d0d0e,0x5200423c0d0f,0x5300413b0c10,0x5600433a0c11,0x5a0044390c12,0x5d0045380c13,0x5b0044370c13,0x610047370c14,0x5d0042360b14,0x600043350b15,0x5e0041340b15,0x620043330b16,0x600041320b16,0x5d003c2f0a17,0x5b003a2e0a17,0x5900392d0a17,0x5500342d0917,0x5300332c0917,0x4a002e2b0916,0x4600292b0816,0x3f00252b0815]
  | 23 => #[0x3800212b0814,0x3b00232c0814,0x2e00192c0713,0x2500132c0712,0x2000102d0711,0x19000c2e0710,0x1200072f070f,0x240012460208,0x2e001348020b,0x29000949010c,0x2b000949010d,0x2d00094a010e,0x2f00094a010f,0x3100094b0110,0x4b0011,0x4b0012,0x4b0013,0x4b0014,0x4b0015,0x4a0015,0x4a0016,0x490016,0x480017,0x470017,0x3a0009440117,0x3a0009430117,0x3a0009420117,0x4b0013420217,0x490013410216,0x490013400216,0x4600133f0215,0x4f001b3f0315,0x4d001b3e0315,0x4a001b3e0314,0x48001b3d0314,0x45001b3d0313,0x43001a3c0313,0x40001a3c0312,0x3d00193b0312,0x4000203b0411,0x3c001f3b0410,0x34001c3a040f,0x2f001a3a040e,0x2e001d3a050d,0x29001a3a050c,0x2200163a050b,0x1b00113a050a,0x11000a3a0509,0x1900113b0509,0x14000d3b0608,0x3b0607,0x3b0606,0x3c0604,0x3d0602,0x90009410801,0x160015420803,0x270023450906,0x2d0027450907,0x32002b460908,0x47003a4a0a0c,0x4b003d4b0a0d,0x50003f4c0a0e,0x6000494f0b11,0x750053540c15]
  | 24 => #[0x83005e530e17,0x7b005e500f15,0x76005c4f0f14,0x6300534a1010,0x5e005049100f,0x59004c48100e,0x54004948100d,0x390035431108,0x330030431107,0x2d002a421106,0x300033f1202,0x3400303e1308,0x3a00363e1309,0x41003b3e130a,0x43003d3f130a,0x68005a421410,0x6e005e421411,0x730062431412,0x8b00704a1516,0x870070501615,0x6a005d421610,0x65005942160f,0x5f005542160e,0x3c1503,0x3d00322f140f,0x5c00472b1115,0x5700432c1114,0x41003533100f,0x3c003234100e,0x38002f35100d,0x1f001b3a0f08,0x1b00183b0f07,0x1700153c0f06,0x2b0027400d06,0x30002c400d07,0x360031400d08,0x32002d3f0d08,0x3800323f0d09,0x47003b3d0c0d,0x4d003f3d0c0e,0x5000403c0c0f,0x580041390b12,0x5b0042380b13,0x590040370b13,0x5e0043370b14,0x5b003d340a15,0x5f003e330a16,0x5d003d320a16,0x4e002d2c0817,0x3a001f2b0715,0x32001b2b0714,0x36001e2c0714,0x1700092d0611,0xf00052e0610,0x2f060f,0x26000948010b,0x4a000e,0x4a000f,0x4b0010,0x4b0013440217,0x4b0013430217,0x53001c410316,0x53001c400316,0x4c00233d0413]
  | 25 => #[0x4a00223c0413,0x4600223c0412,0x4400213b0412,0x4000253b0510,0x3900223a050f,0x3400203a050e,0x26001a3a060b,0x1f00153a060a,0x16000e3a0609,0x1d00143b0609,0x3c0704,0x3d0702,0x160015420903,0x1c001a430904,0x22001f440905,0x380030470a09,0x3d0034480a0a,0x420037490a0b,0x5700444d0b0f,0x5b00474e0b10,0x810060520f16,0x6e00594d1012,0x6e00594c1012,0x6800564c1011,0x6800564b1011,0x4a004246110b,0x44003e45110a,0x3f0039441109,0x130012401202,0x1e001c3e1305,0x2600233e1306,0x2d002a3e1307,0x5d005240140e,0x63005640140f,0x63005641140f,0x68005a411410,0x85006d471515,0x85006d481515,0x8b0070481516,0x8b0070491516,0x8d0073501616,0x760065401612,0x760065411612,0x700061411611,0x6a005d411610,0x31002931140d,0x37002e30140e,0x4d003d2f1012,0x480039301011,0x460038321010,0x2d0026370f0b,0x280022380f0a,0x24001f390f09,0x1f001d400d04,0x250022400d05,0x3d00353f0c0a,0x4200383f0c0b,0x3f00363e0c0b,0x45003a3e0c0c,0x51003e3b0b10,0x5400403a0b11,0x5a003e360a14,0x5d003f350a15,0x51002f2d0817]
  | 26 => #[0x4100232b0716,0x2800132c0613,0x1d000d2c0612,0x2f050f,0x1f0009460108,0x49000c,0x49000d,0x3900094a0116,0x390009490116,0x56001c430317,0x56001c420317,0x5600243f0415,0x5400233e0415,0x5100233e0414,0x4f00233d0414,0x4b00283c0512,0x4900273b0512,0x4400263b0511,0x3700253a060e,0x3200223a060d,0x2c001e3a060c,0x1f00183b0709,0x1700113b0708,0xa00063b0707,0x3b0706,0x90009410901,0x230020440a05,0x280025450a06,0x2e0029450a07,0x33002d460a08,0x48003c4a0b0c,0x4d003f4b0b0d,0x5200424c0b0e,0x62004c4f0c11,0x770057540d15,0x860062530f17,0x78005e4f1014,0x73005c4e1013,0x5a004e48110e,0x55004a48110d,0x55004a47110d,0x4f004647110c,0x4f004646110c,0x2e002b421206,0x5000483f140c,0x56004c3f140d,0x58004e40140d,0x9200764f1617,0x88006d381617,0x89006e391617,0x8a006f3a1617,0x84006c3a1616,0x86006d3b1616,0x87006e3c1616,0x81006b3c1615,0x83006c3d1615,0x84006d3e1615,0x7e006a3e1614,0x80006b3f1614,0x7a00673f1613,0x7b0069401613,0x47004243150a,0x41003d431509,0x3b0038431508]
  | 27 => #[0x350032431507,0x290027421505,0x220021421504,0x3b1404,0x3a1405,0x391406,0x50003381407,0x12000f371408,0x1b0017361409,0x22001d35140a,0x28002234140b,0x3b00312f130f,0x5a00442b1015,0x5500412c1014,0x5200402e1013,0x440036320f10,0x3f0033330f0f,0x3b0030340f0e,0x36002d350f0d,0x310029360f0c,0x2b0024370e0b,0x270021380e0a,0x22001d390e09,0x1e001a3a0e08,0x1a00173b0e07,0x1600143c0e06,0x1e001c400c04,0x240022400c05,0x2a0027400c06,0x2f002b400c07,0x35002f400c08,0x31002c3f0c08,0x3700313f0c09,0x3b00333f0b0a,0x4100373f0b0b,0x3e00343e0b0b,0x4300383e0b0c,0x4600393d0b0d,0x4b003c3d0b0e,0x4e003d3c0b0f,0x4f003b3b0a10,0x52003c3a0a11,0x55003d390a12,0x58003e380a13,0x56003d370a13,0x5c003f370a14,0x570039360914,0x5a003a350915,0x580039340915,0x5b003a330916,0x590038320916,0x550033320816,0x4c00292d0717,0x4900282c0717,0x3b001d2b0616,0x3400192b0615,0x24000e2b0514,0x2800112c0514,0x1f000c2c0513,0x1200052c0512,0x800012d0511,0x2e0510,0x2e0410,0x2f040f]
  | 28 => #[0x460008,0x48000b,0x3700094b0114,0x3800094b0115,0x3800094a0115,0x56001c440317,0x5b0024410416,0x5b0024400416,0x57002b3e0514,0x55002a3d0514,0x51002a3d0513,0x4f00293c0513,0x44002b3b0610,0x3d00273a060f,0x2f00223a070c,0x29001e3a070b,0x2200193a070a,0x1900123a0709,0x3c0804,0x3d0802,0x90009410a01,0x170016420a03,0x1d001b430a04,0x230021440b05,0x290026450b06,0x2f002a450b07,0x34002e460b08,0x390032470b09,0x3e0036480b0a,0x430039490b0b,0x49003e4a0c0c,0x4e00414b0c0d,0x5300444c0c0e,0x5800474d0c0f,0x5d00494e0c10,0x64004f4f0d11,0x79005b540e15,0x880065531017,0x830063521016,0x7d0061501015,0x74005e4e1113,0x6f005b4d1112,0x6f005b4c1112,0x6a00584c1111,0x6a00584b1111,0x6500554a1110,0x5f005249110f,0x56004c47120d,0x50004847120c,0x50004846120c,0x4b004346120b,0x45003f45120a,0x3f003a441209,0x3a0035431208,0x340030431207,0x130012401302,0x400043f1302,0x2600243e1406,0x2e002b3e1407,0x3500313e1408,0x3b00363e1409,0x41003c3e140a,0x44003e3f140a,0x4a00433f140b]
  | 29 => #[0x6f0060421511,0x750063431512,0x7a0067441513,0x7a0067451513,0x80006a451514,0x80006a461514,0x85006d461515,0x9200764e1617,0x5a00524c170d,0x69005c421510,0x64005842150f,0x5e005442150e,0x59004f43150d,0x53004b43150c,0x4d004643150b,0x130013411402,0x3c1403,0x190015361309,0x20001b35130a,0x27002134130b,0x2f002731130d,0x35002c30130e,0x5700412b0f15,0x52003e2c0f14,0x50003d2e0f13,0x4b003a2f0f12,0x460037300f11,0x420034320e10,0x3d0031330e0f,0x39002e340e0e,0x34002a350e0d,0x300027360e0c,0x21001b390d09,0x1d00183a0d08,0x1900153b0d07,0x1500123c0d06,0x1e001c400b04,0x230021400b05,0x290026400b06,0x2f002a400b07,0x34002e400b08,0x30002b3f0b08,0x36002f3f0b09,0x3a00313f0a0a,0x3f00353f0a0b,0x3c00323e0a0b,0x4200353e0a0c,0x4400363d0a0d,0x4900393d0a0e,0x4c003a3c0a0f,0x4d00383b0910,0x5000393a0911,0x520039390912,0x55003a380913,0x530039370913,0x550036370814,0x530035360814,0x560035350815,0x540034340815,0x570035330816,0x51002e320716,0x4600232d0617,0x4300222c0617,0x3d001b2c0517]
  | 30 => #[0x3300162b0516,0x2c00132b0515,0x1800062b0414,0x1e00092c0414,0x1100042c0413,0x2c0412,0x2d0311,0x2e0310,0x2f030f,0x3300094b0111,0x3400094b0112,0x3500094b0113,0x4500134b0214,0x4700134b0215,0x4700134a0215,0x4900134a0216,0x490013490216,0x53001c490316,0x5e0024440417,0x5e0024430417,0x5e0024420417,0x64002c420517,0x61002c410516,0x61002c400516,0x5c002c3f0515,0x5a002b3e0515,0x5b00323e0614,0x5900313d0614,0x5500303d0613,0x5300303c0613,0x4f002f3c0612,0x4d002d3b0612,0x4c00313b0711,0x4700303b0710,0x40002c3a070f,0x3a00293a070e,0x3500263a070d,0x3200253a080c,0x2b00213a080b,0x24001c3a080a,0x1c00153a0809,0x22001a3b0809,0x1900143b0808,0xe000a3b0807,0x3b0906,0x3c0904,0x3d0902,0x3f0b00,0x400b00,0x90009400b01,0x110010410b02,0x170016410b03,0x1e001c420b04,0x240022430c05,0x2a0027430c06,0x2a0027440c06,0x2f002b440c07,0x35002f450c08,0x3a0033460c09,0x3f0037460c0a,0x3f0037470c0a,0x44003b470c0b,0x44003b480c0b,0x4b0040480d0c]
  | 31 => #[0x4b0040490d0c,0x500043490d0d,0x5000434a0d0d,0x5500474a0d0e,0x5500474b0d0e,0x5a00494b0d0f,0x5f004c4c0d10,0x5f004c4d0d10,0x64004f4d0d11,0x6500514e0e11,0x6a00544e0e12,0x6a00544f0e12,0x880065521017,0x840066521116,0x840066511116,0x7f0064511115,0x7f0064501115,0x7f00644f1115,0x7a00614f1114,0x7a00614e1114,0x74005e4d1113,0x71005e4c1212,0x6b005a4b1211,0x6600574b1210,0x6600574a1210,0x61005349120f,0x5b005048120e,0x56004c48120d,0x4b004345120b,0x46004045130a,0x40003b441309,0x3a0036431308,0x340031431307,0x2e002c421306,0x280026421305,0x280026411305,0x210020411304,0x3f1401,0x3e1402,0x500043e1403,0x1500143e1404,0xa00093d1404,0x1800163d1405,0x46003f3d150b,0x4c00453d150c,0x4e00473e150c,0x54004c3e150d,0x5a00503e150e,0x6000543e150f,0x6200563f150f,0x68005a3f1510,0x85006d431515,0x870070451615,0x8d0073451616,0x8d0073461616,0x8d0073471616,0x920076471617,0x920076481617,0x8d00734d1616,0x7d006a4e1713,0x7700674d1712,0x7100634d1711,0x6c005f4d1710,0x6c005f4c1710]
  | 32 => #[0x66005b4c170f,0x6000564b170e,0x5a00524a170d,0x4f004849170b,0x49004348170a,0x43003e471709,0x3c0039461708,0x35002e31170d,0x4a003f2f1710,0x5700492e1712,0x5e004f2e1713,0x6600542e1714,0x6400522e1614,0x6b00572e1615,0x6d00592f1615,0x74005e2f1616,0x75005f301616,0x7a00653c1514,0x7400613c1513,0x7600633d1513,0x7100613e1512,0x6d005e3f1511,0x41003c421409,0x3b0037421408,0x350032421407,0x2f002c421406,0x2f002c411406,0x280026411405,0x210020411404,0x1a001a411403,0x3d1302,0x3c1303,0x3c1304,0x3b1304,0x3a1305,0x391306,0x381307,0x190015381308,0x10000d371308,0x22001c33130b,0x27002032120c,0x31002932120d,0x2d002531120d,0x37002d31120e,0x33002a30120e,0x3c003130120f,0x39002f2f120f,0x4200352f1210,0x3f00332e1210,0x4700392e1211,0x4400372d1211,0x5f0045280f17,0x580040280f16,0x5a0042290f16,0x53003d290f15,0x52003c2a0e15,0x4b00372a0e14,0x4d00392b0e14,0x4600342b0e13,0x4800362c0e13,0x4100302c0e12,0x4300332d0e12,0x3e002f2e0e11,0x4100322f0e11]
  | 33 => #[0x39002c2f0e10,0x350028310d0f,0x300025320d0e,0x2b0021330d0d,0x2f0025340d0d,0x26001d340d0c,0x2a0021350d0c,0x200019350d0b,0x25001e360d0b,0x20001a370d0a,0x190014380c09,0x14000f390c08,0xe000a3a0c07,0x3a0c06,0x700043b0c06,0x3b0c05,0x3c0c05,0x3c0c04,0x3d0c04,0x3d0c03,0x3d0b02,0x3e0b02,0x3e0b01,0x3f0b01,0x110010400b02,0x170016400a03,0x1d001b400a04,0x230020400a05,0x280025400a06,0x2e0029400a07,0x33002d400a08,0x2f00293f0a08,0x35002d3f0a09,0x39002f3f090a,0x3b00303e090b,0x4000333e090c,0x4200343d090d,0x4700363d090e,0x4500343c090e,0x4a00373c090f,0x4800333c080f,0x4a00343b0810,0x4d00343a0811,0x500035390812,0x520036380813,0x4f0031380713,0x4d002f370713,0x520031370714,0x4f0030360714,0x520030350715,0x50002f340715,0x53002f330716,0x4c0028320616,0x4a0027310616,0x4f0029310617,0x4400202f0517,0x3f001d2d0517,0x3a001a2b0517,0x3100122b0417,0x2a000f2b0416,0x22000b2b0415,0x1d00082a0415,0x1100032b0315,0x2b0314]
  | 34 => #[0x2b0313,0x2c0313,0x2c0312,0x2d0312,0x2d0211,0x2e0211,0x2e0210,0x2f0210,0x2f020f,0x30020f,0x30020e,0x31020e,0x31010d,0x32010d,0x32010c,0x33010c,0x33010b,0x34010b,0x34010a,0x35010a,0x350109,0x360109,0x360108,0x370008,0x370007,0x380006,0x390006,0x390005,0x3a0005,0x3a0004,0x3b0004,0x3b0003,0x3c0002,0x3d0002,0x3d0001,0x400001,0x410002,0x420003,0x450007,0x47000a,0x3c00134a0210,0x3e00134a0211,0x3e00134b0211,0x4100134b0212,0x4300134b0213,0x4c001c4b0313,0x4e001c4b0314,0x4e001c4a0314,0x51001c4a0315,0x5b0024490416,0x64002c460517,0x64002c440517,0x64002c430517,0x690033420617,0x660033410616,0x660033400616,0x6100333f0615,0x6500393f0715,0x6300393e0715,0x5f00383e0714,0x5d00373d0714,0x5900363d0713,0x5700353c0713,0x5300343c0712]
  | 35 => #[0x4f00363b0811,0x4300303a080f,0x3d002d3a080e,0x3800293a080d,0x3a002c3a090d,0x3400283a090c,0x2e00243a090b,0x27001e3a090a,0x1f00183a0909,0x1c00163b0908,0x13000f3b0a07,0x3b0a06,0x3c0a05,0x3c0a04,0x3d0a03,0x3d0a02,0x3e0a01,0x110011410c02,0x180017410c03,0x1e001c420c04,0x250022430d05,0x2b0027430d06,0x2b0027440d06,0x30002c440d07,0x360031450d08,0x3b0035460d09,0x400039460d0a,0x400039470d0a,0x46003d470d0b,0x46003d480d0b,0x4c0042480e0c,0x4c0042490e0c,0x510045490e0d,0x5100454a0e0d,0x5600494a0e0e,0x5600494b0e0e,0x5b004c4b0e0f,0x60004f4c0e10,0x60004f4d0e10,0x6500514d0e11,0x8a0068541117,0x8a0068531117,0x8a0068521117,0x810066511215,0x810066501215,0x8100664f1215,0x7b00644f1214,0x7b00644e1214,0x7600614e1213,0x7600614d1213,0x71005e4d1212,0x6700594a1310,0x62005549130f,0x5c005148130e,0x57004d48130d,0x57004d47130d,0x51004947130c,0x51004946130c,0x4b004446130b,0x4b004445130b,0x280026421405,0x1900173d1505,0x2200203d1506,0x2a00273d1507]
  | 36 => #[0x32002e3d1508,0x3900343d1509,0x3f003a3d150a,0x7b0069411613,0x7b0069421613,0x81006c421614,0x81006c431614,0x870070431615,0x870070441615,0x8e00754e1716,0x8800724e1715,0x82006e4e1714,0x48003d2f1610,0x5000432f1611,0x5800492f1612,0x5500472e1612,0x5d004d2e1613,0x85006a371517,0x7e0066371516,0x800067381516,0x810069391516,0x7b0065391515,0x7d00663a1515,0x7e00673b1515,0x7800643b1514,0x5d005241140e,0x58004e41140d,0x52004a41140c,0x4c004541140b,0x47004142140a,0x391206,0x381207,0x170014381208,0xe000b371208,0x170013361209,0x1e001935120a,0x25001f34120b,0x20001a33120b,0x2b002433120c,0x37002c2f110f,0x4000332f1110,0x3d00312e1110,0x4200352d1111,0x4800382c1112,0x4d003c2b1113,0x5c0041280e17,0x55003d280e16,0x57003e290e16,0x50003a290e15,0x4b00362b0d14,0x4300302b0d13,0x4600332c0d13,0x3e002d2c0d12,0x4100302d0d12,0x3c002c2e0d11,0x3f002f2f0d11,0x3700292f0d10,0x3a002c300d10,0x320025310c0f,0x2d0022320c0e,0x28001e330c0d,0x2c0022340c0d,0x23001b340c0c,0x28001f350c0c]
  | 37 => #[0x1e0016350c0b,0x23001b360c0b,0x1e0018370c0a,0x160011380b09,0x11000d390b08,0xb00073a0b07,0x3a0b06,0x3b0b06,0x3b0b05,0x3c0b05,0x3c0b04,0x3d0b04,0x3d0b03,0x3e0a02,0x3f0a01,0x100010400a02,0x160015400903,0x1c001a400904,0x22001f400905,0x270023400906,0x2d0027400907,0x32002b400908,0x2e00283f0908,0x33002c3f0909,0x32002a3f0809,0x37002d3f080a,0x39002d3e080b,0x3e00303e080c,0x4000303d080d,0x4500333d080e,0x4a00303a0711,0x4c0030390712,0x4b002b380613,0x49002a370613,0x4d002b370614,0x4b002a360614,0x4e002a350615,0x4b0029340615,0x460023340515,0x480023330516,0x460022320516,0x440021310516,0x490022310517,0x470021300517,0x3c00192f0417,0x3a00172e0417,0x3700162d0417,0x3400142c0417,0x28000c2c0317,0x25000a2b0317,0x1c00072b0316,0x2a0315,0x2b0215,0x2b0214,0x2b0213,0x2c0213,0x2c0112,0x2d0112,0x2d0111,0x2e0111,0x2e0110,0x2f0110,0x2f010f,0x30010f]
  | 38 => #[0x30010e,0x31000e,0x31000d,0x32000d,0x32000c,0x33000c,0x33000b,0x34000b,0x34000a,0x35000a,0x350009,0x360009,0x360008,0x150009440105,0x1c0009450107,0x2b001247020a,0x31001349020c,0x34001349020d,0x3700134a020e,0x3c001b4a030e,0x40001b4a030f,0x43001b4a0310,0x46001b4a0311,0x46001b4b0311,0x49001c4b0312,0x5200244b0413,0x5500244b0414,0x5500244a0414,0x5800244a0415,0x5e002c4a0515,0x61002c490516,0x64002c480517,0x64002c470517,0x690033460617,0x690033450617,0x690033440617,0x6e003a430717,0x6e003a420717,0x6a003a410716,0x6a003a400716,0x68003f3f0815,0x67003e3e0815,0x62003e3e0814,0x61003d3d0814,0x5c003c3d0813,0x5a003b3c0813,0x5600393c0812,0x52003a3b0911,0x4500333a090f,0x4000303a090e,0x3c002f3a0a0d,0x36002b3a0a0c,0x3000263a0a0b,0x2900213a0a0a,0x21001a3a0a09,0x1d00183b0a08,0x1500113b0b07,0x110011410d02,0x180017410d03,0x1f001d420d04,0x250023430e05,0x2b0028430e06,0x2b0028440e06,0x31002d440e07]
  | 39 => #[0x370032450e08,0x3c0036460e09,0x41003a460e0a,0x41003a470e0a,0x47003e470e0b,0x47003e480e0b,0x5200474a0f0d,0x58004b4b0f0e,0x6200514d0f10,0x6700544e0f11,0x840066531116,0x8c006b531217,0x8c006b521217,0x860069521216,0x860069511216,0x7d00664f1314,0x7d00664e1314,0x7700634e1313,0x7700634d1313,0x7200604d1312,0x7200604c1312,0x6d005c4b1311,0x6700594b1310,0x58004e47140d,0x52004a47140c,0x52004a46140c,0x4c004546140b,0x4c004545140b,0x47004145140a,0x41003c441409,0x3b0037431408,0x350032431407,0x3f1501,0x3e1502,0x600053e1503,0x1500143e1504,0xb000a3d1504,0x4f00483e160c,0x55004d3e160d,0x5b00513e160e,0x6100563e160f,0x6300583f160f,0x700061401611,0x9400784b1717,0x9400784c1717,0x9400784d1717,0x8e00754d1716,0x1f001b34160a,0x2b002534160b,0x27002133160b,0x31002b33160c,0x2d002732160c,0x37002f32160d,0x34002c31160d,0x3d003431160e,0x42003930160f,0x4b003f301610,0x7d0064321517,0x7f0065331517,0x800066341517,0x820067351517,0x830068361517,0x7300603c1413,0x7400613d1413]
  | 40 => #[0x70005f3e1412,0x6c005d3f1411,0x68005a401410,0x46004042130a,0x40003b421309,0x3a0036421308,0x340031421307,0x2e002c411306,0x3d1202,0x3c1203,0x3c1204,0x3b1204,0x3a1205,0x150011361109,0x1d001735110a,0x23001d34110b,0x1e001833110b,0x29002233110c,0x25001e32110c,0x2f002732110d,0x2b002331110d,0x35002b31110e,0x31002830110e,0x3a002f30110f,0x3b002e2e1010,0x4000322d1011,0x4600362c1012,0x4b00392b1013,0x520039280d16,0x54003b290d16,0x4d0036290d15,0x4f00382a0d15,0x4800332a0d14,0x4800322b0c14,0x40002d2b0c13,0x43002f2c0c13,0x3b002a2c0c12,0x3e002c2d0c12,0x3900292e0c11,0x3c002c2f0c11,0x3400262f0c10,0x370029300c10,0x300022310b0f,0x2b001f320b0e,0x26001b330b0d,0x2a001f340b0d,0x200018340b0c,0x25001c350b0c,0x1b0013350b0b,0x200019360b0b,0x1c0015370b0a,0x14000e380a09,0xe0009390a08,0x600033a0a07,0x3a0a06,0x3b0a05,0x3d0a04,0x3f0901,0x10000f400902,0x10000f400802,0x160015400803,0x1c001a400804,0x21001e400805,0x260022400806]
  | 41 => #[0x2c0026400807,0x310029400808,0x2b00243f0708,0x3000273f0709,0x35002a3f070a,0x37002a3e070b,0x3c002d3e070c,0x3e002d3d070d,0x43002f3d070e,0x46002b3a0611,0x48002b390612,0x440025390512,0x460025380513,0x440024370513,0x480025370514,0x460024360514,0x480024350515,0x3f001c340415,0x42001c330416,0x3f001b320416,0x3d001a310416,0x41001b310417,0x3f001a300417,0x350012300317,0x3200112f0317,0x2f000f2e0317,0x2c000e2d0317,0x1500032c0217,0xd00012b0217,0x2b0216,0x2b0116,0x2b0115,0x2a0115,0x2b0114,0x2b0113,0x2c0013,0x2c0012,0x2d0012,0x2d0011,0x2e0011,0x2e0010,0x2f0010,0x2f000f,0x30000f,0x30000e,0x3e0101,0x60005400101,0xa0007410102,0x10000d420203,0x200012450207,0x270019460308,0x2b001a470309,0x2f001a47030a,0x2f001a48030a,0x32001b48030b,0x36001b49030c,0x39001b49030d,0x4100234a040e,0x4400234a040f,0x4800234a0410,0x4b00244a0411,0x4b00244b0411,0x4f00244b0412,0x53002b4b0512]
  | 42 => #[0x57002c4b0513,0x5a002c4b0514,0x5a002c4a0514,0x6200334a0615,0x660033490616,0x690033480617,0x6e003a470717,0x6e003a460717,0x6e003a450717,0x6e003a440717,0x720041430817,0x720041420817,0x6e0040410816,0x6e0040400816,0x6b00453f0915,0x6a00443e0915,0x6500433e0914,0x6400423d0914,0x5f00403d0913,0x5d003f3c0913,0x54003e3b0a11,0x4700363a0a0f,0x4200333a0a0e,0x3e00323a0b0d,0x38002d3a0b0c,0x3100283a0b0b,0x2a00233a0b0a,0x22001c3a0b09,0x1f001a3b0b08,0x1700133b0c07,0x120011410e02,0x190018410e03,0x1f001e420e04,0x32002e440f07,0x370033450f08,0x3d0037460f09,0x42003b460f0a,0x42003b470f0a,0x480040470f0b,0x480040480f0b,0x4d0043480f0c,0x4d0043490f0c,0x5400494a100d,0x59004c4b100e,0x6300534d1010,0x6800564e1011,0x74005e501113,0x7a0061501114,0x7a0061511114,0x7f0064521115,0x8c006b541217,0x8d006e521317,0x88006c521316,0x88006c511316,0x820069511315,0x820069501315,0x8200694f1315,0x7300624c1412,0x6e005e4b1411,0x68005a4b1410,0x68005a4a1410,0x63005649140f,0x5d005248140e,0x58004e48140d]
  | 43 => #[0x2300213d1606,0x2b00283d1607,0x32002f3d1608,0x3a00353d1609,0x40003b3d160a,0x4700403d160b,0x4d00463d160c,0x8e0075471716,0x940078471717,0x940078481717,0x940078491717,0x9400784a1717,0x3b1604,0x3a1604,0x3a1605,0x391605,0x391606,0x381606,0x371607,0x160012371608,0xb0008361608,0x1d001a361609,0x170013351609,0x24002035160a,0x72005b2f1516,0x74005d301516,0x7a0061301517,0x7c0062311517,0x7e0065381416,0x800066391416,0x7a0063391415,0x7b00643a1415,0x7d00653b1415,0x7700623b1414,0x7800633c1414,0x670059401310,0x5c005141130e,0x57004d41130d,0x51004941130c,0x4b004441130b,0x2e002b411206,0x270025411205,0x3d1102,0x3c1103,0x3c1104,0x3b1104,0x3a1105,0x391106,0x381107,0x150012381108,0xb0008371108,0x21001b34100b,0x1c001533100b,0x27002033100c,0x23001b32100c,0x2d002532100d,0x29002131100d,0x33002931100e,0x2f002630100e,0x38002d30100f,0x35002a2f100f,0x3e00312f1010,0x4300332c0f12,0x4800372b0f13]
  | 44 => #[0x59003d280d17,0x4f0035280c16,0x510037290c16,0x4a0033290c15,0x4c00352a0c15,0x4500302a0c14,0x44002e2b0b14,0x3d00292b0b13,0x3f002b2c0b13,0x3800262c0b12,0x3b00292d0b12,0x3600262e0b11,0x3900282f0b11,0x3100222f0b10,0x340025300b10,0x2c001f310a0f,0x28001c320a0e,0x220018330a0d,0x27001c340a0d,0x1d0014340a0c,0x220019350a0c,0x170010350a0b,0x1e0016360a0b,0x190012370a0a,0x10000a380909,0x90005390908,0x3a0907,0x3a0906,0x3b0905,0x3f0801,0xf000f400702,0x150014400703,0x1b0019400704,0x20001d400705,0x250021400706,0x2a0024400707,0x2f0027400708,0x2a00213f0608,0x2f00243f0609,0x3300273f060a,0x3500273e060b,0x3900293e060c,0x3800243d050d,0x3d00263d050e,0x4200253a0511,0x3f001e390412,0x41001e380413,0x3e001d370413,0x42001e370414,0x40001d360414,0x42001d350415,0x3a0016350315,0x370014340315,0x390014330316,0x360013320316,0x330012310316,0x380013310317,0x28000a300217,0x2400082f0217,0x2000072e0217,0x1b00052d0217,0x2d0117,0x2c0117,0x2b0117]
  | 45 => #[0x2b0016,0x2b0015,0x2a0015,0x2b0014,0x2b0013,0x370108,0x3e0200,0x3f0200,0x70006400201,0xd000c410302,0x12000f420303,0x230018450307,0x2a001e460408,0x2e0020470409,0x32002147040a,0x32002148040a,0x36002248040b,0x3a002249040c,0x41002949050d,0x44002a4a050e,0x48002a4a050f,0x4c002b4a0510,0x50002b4a0511,0x50002b4b0511,0x5700324b0612,0x5b00324b0613,0x5f00334b0614,0x5f00334a0614,0x66003a4a0715,0x6a003a490716,0x6e003a480717,0x720041470817,0x720041460817,0x720041450817,0x720041440817,0x750047440917,0x750047430917,0x750047420917,0x710046410916,0x710046400916,0x74004b400a16,0x6e004a3f0a15,0x6d00493e0a15,0x6800473e0a14,0x6600463d0a14,0x6200453d0a13,0x6000443c0a13,0x5600413b0b11,0x4900393a0b0f,0x4400363a0b0e,0x4000343a0c0d,0x3a00303a0c0c,0x33002b3a0c0b,0x2c00253a0c0a,0x24001e3a0c09,0x21001c3b0c08,0x120011410f02,0x190018410f03,0x20001e420f04,0x260024430f05,0x2c0029430f06,0x2c0029440f06,0x380034451008,0x3e0038461009]
  | 46 => #[0x43003d47100a,0x49004148100b,0x4e004549100c,0x6500554d1110,0x6a00584e1111,0x7b0064511214,0x810066521215,0x860069531216,0x8d006e541317,0x8d006e531317,0x84006b511415,0x84006b501415,0x84006b4f1415,0x7e00684f1414,0x7e00684e1414,0x7900654e1413,0x7900654d1413,0x7300624d1412,0x5e005448150e,0x59004f48150d,0x59004f47150d,0x53004b47150c,0x53004b46150c,0x4d004646150b,0x4d004645150b,0x47004245150a,0x41003d441509,0x3f1601,0x3e1602,0x700063e1603,0x1600153e1604,0xc000b3d1604,0x1900183d1605,0x82006e421714,0x82006e431714,0x880072431715,0x880072441715,0x880072451715,0x8e0075451716,0x8e0075461716,0x130013421602,0xb000b411601,0x3e1600,0x3d1601,0x3c1602,0x3b1603,0x5400462e1512,0x5b004b2e1513,0x6200502e1514,0x6900552e1515,0x6b00572f1515,0x7d0062331417,0x7e0064341417,0x800065351417,0x810066361417,0x830067371417,0x7d0064371416,0x7700613c1314,0x71005e3c1313,0x73005f3d1313,0x6f005d3e1312,0x6b005b3f1311,0x56004c41120d,0x50004841120c]
  | 47 => #[0x4b004341120b,0x45003f42120a,0x3f003a421209,0x3a0035421208,0x340030421207,0x3b1004,0x3a1005,0x391006,0x381007,0x140010381008,0x70004371008,0x13000e361009,0x1b001535100a,0x200019320f0c,0x2b0022320f0d,0x27001e310f0d,0x310027310f0e,0x2d0023300f0e,0x36002b300f0f,0x3300272f0f0f,0x3b002e2f0f10,0x38002c2e0f10,0x3e002f2d0f11,0x560039280c17,0x4b0031280b16,0x4e0033290b16,0x46002f290b15,0x4900312a0b15,0x42002c2a0b14,0x41002a2b0a14,0x3900252b0a13,0x3c00272c0a13,0x3400222c0a12,0x3700252d0a12,0x3200222e0a11,0x3600252f0a11,0x2d001f2f0a10,0x310022300a10,0x29001b31090f,0x24001832090e,0x1f001433090d,0x24001934090d,0x19001034090c,0x1f001635090c,0x13000c35090b,0x1b001236090b,0x15000f37090a,0x11000a37080a,0xb0006380809,0x390808,0x3a0807,0x3a0806,0x3b0806,0x3b0805,0x3f0701,0x80008400601,0xf000e400602,0x150013400603,0x1a0017400604,0x1f001b400605,0x24001f400606,0x23001d400506,0x270020400507,0x2c0022400508]
  | 48 => #[0x28001f3f0508,0x2d00213f0509,0x3100233f050a,0x3200233e050b,0x3700243e050c,0x35001f3d040d,0x3900203d040e,0x3700173a0311,0x380017390312,0x3a0017380313,0x370016370313,0x3b0017370314,0x380016360314,0x2f000d350215,0x2c000c340215,0x2d000c330216,0x2a000b320216,0x260009310216,0x120001310117,0x90000300117,0x2f0117,0x2e0117,0x2d0017,0x2c0017,0x2b0017,0x31010e,0x370207,0x380206,0x390206,0x70007400301,0x80007410401,0xe000d410402,0xe000d420402,0x130011420403,0x180015430404,0x1d0018440405,0x21001a450406,0x23001d450506,0x270020450507,0x2c0022460508,0x300024470509,0x34002647050a,0x34002648050a,0x39002748050b,0x3d002849050c,0x43002e49060d,0x47002f4a060e,0x4b00304a060f,0x4f00314a0610,0x5600374a0711,0x5600374b0711,0x5a00384b0712,0x5e00394b0713,0x6200394b0714,0x6200394a0714,0x6a00404a0815,0x6e0040490816,0x720041480817,0x750047480917,0x750047470917,0x750047460917,0x750047450917,0x79004c440a17,0x79004c430a17]
  | 49 => #[0x79004c420a17,0x74004b410a16,0x770050400b16,0x71004e3f0b15,0x6f004d3e0b15,0x6b004c3e0b14,0x69004b3d0b14,0x6400493d0b13,0x6200473c0b13,0x5800443b0c11,0x4b003c3a0c0f,0x4600383a0c0e,0x4100363a0d0d,0x3b00323a0d0c,0x35002c3a0d0b,0x2d00273a0d0a,0x2600203a0d09,0x22001d3b0d08,0x401000,0xa000a401001,0x120012411002,0x190018411003,0x20001f421004,0x260024431005,0x2c002a441006,0x3f0039461109,0x44003e47110a,0x4a004248110b,0x4f004649110c,0x55004a4a110d,0x5a004e4b110e,0x5f00524c110f,0x6600574d1210,0x6b005a4e1211,0x71005e4f1212,0x71005e501212,0x760061501213,0x760061511213,0x7b0064521214,0x810066531215,0x88006c541316,0x88006c551316,0x8d006e551317,0x8f0071551417,0x8f0071541417,0x8a006e541416,0x8a006e531416,0x84006b531415,0x84006b521415,0x7e0068511414,0x7e0068501414,0x790065501413,0x7900654f1413,0x7a00674f1513,0x7500634f1512,0x7500634e1512,0x6f00604d1511,0x69005c4c1510,0x69005c4b1510,0x6400584b150f,0x6400584a150f,0x5e00544a150e,0x5e005449150e,0x59004f49150d]
  | 50 => #[0x53004b48150c,0x4d004647150b,0x47004246150a,0x41003d451509,0x3b0038441508,0x350032441507,0x2f002d431606,0x6400593f170f,0x710063401711,0x7d006a411713,0x7d006a421713,0x8800724f1715,0x82006e4f1714,0x7700674e1712,0x7100634e1711,0x66005b4d170f,0x220021441604,0x220021431604,0x1b001a431603,0x510044301511,0x4e00422f1511,0x5600482f1512,0x5d004d2f1513,0x6400522f1514,0x72005a301416,0x78005f301417,0x7a0060311417,0x7b0061321417,0x810065371317,0x7b0061371316,0x7c0063381316,0x7e0064391316,0x780060391315,0x7a00623a1315,0x7b00633b1315,0x7500603b1314,0x6d005b3e1212,0x6a00593f1211,0x6400553f1210,0x660057401210,0x61005340120f,0x5b005040120e,0x5b005041120e,0x44003e42110a,0x3f0039421109,0x390035421108,0x330030421107,0x2d002a411106,0x270025411105,0x3f1000,0x3e1001,0x3d1002,0x3d1003,0x3c1004,0x80005390f07,0x11000e380f08,0x180014370f09,0x1f0019360f0a,0x24001e350f0b,0x2a0022340f0c,0x23001b330e0c,0x290020320e0d,0x2f0024310e0e,0x340028300e0f]
  | 51 => #[0x3600292e0e10,0x3b002d2d0e11,0x520035280b17,0x47002d280a16,0x4a002f290a16,0x43002a290a15,0x45002c2a0a15,0x3e00282a0a14,0x3d00262b0914,0x3800232c0913,0x3b00262d0913,0x3300202d0912,0x3700232e0912,0x2e001e2e0911,0x3200212f0911,0x2e001e300910,0x2d001d310810,0x25001731080f,0x29001a32080f,0x20001332080e,0x25001833080e,0x1a001033080d,0x20001534080d,0x1c001235080c,0x17000e36080b,0x12000a36070b,0xb000537070a,0x380709,0x390708,0x3a0707,0x3a0706,0x3b0705,0x3e0601,0x3f0601,0x3f0600,0x3f0500,0x400500,0x80008400501,0xe000d400502,0x140012400503,0x190016410504,0x1e001a410505,0x23001d410506,0x21001a410406,0x26001c410407,0x2a001e410408,0x2e0020410409,0x2e0020400409,0x32002140040a,0x36002240040b,0x32001b40030b,0x36001b40030c,0x33001a3f030c,0x36001a3f030d,0x3a001b3f030e,0x37001a3e030e,0x3b001a3e030f,0x3e001b3e0310,0x3b001a3d0310,0x3700123d0211,0x3400113c0211,0x3800123c0212,0x3500113b0212,0x3800113b0213]
  | 52 => #[0x3600113a0213,0x360010390214,0x270007390114,0x270007380115,0x230006370115,0x200005360115,0x230006360116,0x200005350116,0x340016,0x340017,0x330017,0x320017,0x310017,0x300017,0x2f0017,0x2e0017,0x2e0016,0x2d0016,0x2d0015,0x2d0014,0x2d0113,0x2e0112,0x31020d,0x32020d,0x32020c,0x80008410501,0xe000d420502,0x140012430503,0x190016430504,0x190016440504,0x1e001a440505,0x1e001a450505,0x24001f460606,0x290022460607,0x2e0025470608,0x320027470609,0x320027480609,0x37002948060a,0x37002949060a,0x3b002b49060b,0x3d002f49070b,0x4100314a070c,0x4600334a070d,0x4600334b070d,0x4a00344b070e,0x4e00354b070f,0x4e00354c070f,0x5200374c0710,0x59003d4c0811,0x5d003e4d0812,0x62003e4d0813,0x66003f4d0814,0x6900454d0914,0x6d00454d0915,0x6d00454c0915,0x7100464c0916,0x7100464b0916,0x79004c4b0a17,0x79004c4a0a17,0x79004c490a17,0x79004c480a17,0x7c0051470b17,0x7c0051460b17,0x7c0051450b17]
  | 53 => #[0x770050440b16,0x770050430b16,0x7a0055430c16,0x750053420c15,0x750053410c15,0x700052410c14,0x700052400c14,0x6a004f3f0c13,0x6700503f0d12,0x65004e3e0d12,0x60004c3e0d11,0x5e004a3d0d11,0x5900473d0d10,0x5400443d0d0f,0x4c003f3c0d0e,0x48003d3c0e0d,0x4200393c0e0c,0x3c00343c0e0b,0x36002f3c0e0a,0x2f002a3c0e09,0x2800233c0e08,0x20001c3c0e07,0x1400123d0f05,0x270025431105,0x2d002a441106,0x390035451108,0x45003f47120a,0x4b004348120b,0x50004849120c,0x56004c4a120d,0x5b00504b120e,0x6100534c120f,0x6600574c1210,0x6d005c4e1311,0x7200604f1312,0x720060501312,0x770063501313,0x770063511313,0x7d0066511314,0x7d0066521314,0x820069521315,0x820069531315,0x8a006e551416,0x910073541517,0x8b0070541516,0x8b0070531516,0x85006d531515,0x85006d521515,0x85006d511515,0x80006a511514,0x7a0067501513,0x5f00554a160e,0x5f005549160e,0x59005149160d,0x54004c48160c,0x4e004747160b,0x48004346160a,0x42003e451609,0x3c0038441608,0x360033441607,0x3e1702,0x800073e1703,0x1600153e1704,0xd000c3d1704]
  | 54 => #[0x1a00183d1705,0x2300213d1706,0x2c00293d1707,0x3300303d1708,0x3a00363d1709,0x41003c3d170a,0x4800413d170b,0x4e00473d170c,0x5000493e170c,0x56004e3e170d,0x5c00533e170e,0x6200573e170f,0x2c002532150c,0x7000592f1416,0x7e0062351317,0x800063361317,0x71005d3d1213,0x55004a41110d,0x4f004641110c,0x4a004241110b,0x260024411005,0x20001f411004,0x120012401002,0x1d0017360e0a,0x22001b350e0b,0x280020340e0c,0x3300262e0d10,0x39002a2d0d11,0x4e0031280a17,0x3e0026290915,0x4100282a0915,0x3a00232a0914,0x32001f2e0812,0x2a00192e0811,0x2e001c2f0811,0x290019300810,0x20001333070e,0x15000b33070d,0x1c001034070d,0x17000d35070c,0x390608,0x3a0607,0x3a0606,0x3b0605,0x3e0501,0x3f0501,0x130011400403,0x180015410404,0x1d0018410405,0x270019410308,0x2b001a410309,0x2b001a400309,0x2f001a40030a,0x3100123e020e,0x3400123e020f,0x3700123e0210,0x3400123d0210,0x2700083b0112,0x2a00083b0113,0x2700083a0113,0x370015,0x360015,0x360016,0x350016]
  | 55 => #[0x2d0116,0x2d0115,0x2d0114,0x2d0214,0x2d0213,0x2d0212,0x2e0212,0x34040b,0x3b0504,0x3b0503,0x3c0502,0x3d0502,0x3d0501,0x3e0600,0x400600,0x80008410601,0xf000e420602,0x150013430603,0x1a0017430604,0x1a0017440604,0x20001d440705,0x20001d450705,0x250021450706,0x250021460706,0x2a0024460707,0x2f0027470708,0x34002a470709,0x34002a480709,0x38002d48070a,0x38002d49070a,0x3f003249080b,0x4300344a080c,0x4800364a080d,0x4800364b080d,0x4c00384b080e,0x51003a4b080f,0x51003a4c080f,0x55003b4c0810,0x57003f4c0910,0x5c00414c0911,0x6000424d0912,0x6400444d0913,0x6b00494d0a14,0x70004a4d0a15,0x70004a4c0a15,0x74004b4c0a16,0x74004b4b0a16,0x7c00514b0b17,0x7c00514a0b17,0x7c0051490b17,0x7c0051480b17,0x7e0056470c17,0x7e0056460c17,0x7e0056450c17,0x7a0055440c16,0x7c0059430d16,0x770057420d15,0x770057410d15,0x720055410d14,0x720055400d14,0x6c00523f0d13,0x6900533f0e12,0x6700513e0e12,0x62004e3e0e11]
  | 56 => #[0x60004d3d0e11,0x5b004a3d0e10,0x5500463d0e0f,0x5300453c0e0f,0x4e00413c0e0e,0x49003f3c0f0d,0x43003a3c0f0c,0x3d00363c0f0b,0x3700303c0f0a,0x30002b3c0f09,0x2900253c0f08,0x21001e3c0f07,0x1500133d1005,0x200013d1004,0x3e1002,0x3a0035451208,0x3f003a461209,0x6200554c130f,0x6700594c1310,0x6700594d1310,0x910073551517,0x6a005d4c1610,0x6a005d4b1610,0x6500594b160f,0x6500594a160f,0x3f1701,0x150011351509,0x1e001934150a,0x25001f33150b,0x6300502f1414,0x6900552f1415,0x7b0060331317,0x7d0061341317,0x7900613b1215,0x74005d3b1214,0x75005f3c1214,0x70005b3c1213,0x650055401110,0x5f005240110f,0x5a004e40110e,0x5a004e41110e,0x380034421008,0x32002f421007,0x2c002a411006,0x10000390e07,0xf000b380e08,0x160011370e09,0x2c0021310d0e,0x310025300d0f,0x430028280916,0x45002a290916,0x33001e2c0813,0x3700212d0813,0x2f001c2d0812,0x240014300710,0x290018310710,0x20001231070f,0x25001632070f,0x1a000e32070e,0x9000336060b,0x37060a,0x380609,0x3c0505,0x3c0504]
  | 57 => #[0x3d0504,0x3d0503,0x3e0502,0x400400,0x80007400401,0xe000d400402,0x1b0015410305,0x1f0017410306,0x230018410307,0x2e001340020b,0x31001340020c,0x2e00123f020c,0x3100123f020d,0x3400123f020e,0x2c00093e0110,0x2900093d0110,0x2b00093d0111,0x2800083c0111,0x2a00083c0112,0x390014,0x380015,0x2e0116,0x2d0215,0x2d0313,0x2e0312,0x33040c,0x33040b,0x3b0604,0x3b0603,0x3c0602,0x3d0601,0xf000f420702,0x150014430703,0x1b0019430704,0x1b0019440704,0x310029470808,0x35002d470809,0x35002d480809,0x3a002f48080a,0x3a002f49080a,0x53003e4b090f,0x53003e4c090f,0x6200474d0a12,0x6700484d0a13,0x73004f4c0b15,0x7700504c0b16,0x7700504b0b16,0x7e0056490c17,0x7e0056480c17,0x81005a450d17,0x7c0059440d16,0x740059410e14,0x740059400e14,0x6e00553f0e13,0x5c004c3d0f10,0x5700493d0f0f,0x5500473c0f0f,0x4f00433c0f0e,0x31002c3c1009,0x2a00263c1008,0x22001f3c1007,0xa000a411001,0x190018421003,0x20001f431004]
  | 58 => #[0x260024441005,0x2c002a451006,0x32002f451007,0x380034461008,0x3f0039471109,0x44003e48110a,0x4a004249110b,0x4f00464a110c,0x55004a4b110d,0x5a004e4c110e,0x5f00524d110f,0x6600574e1210,0x6b005a4f1211,0x810066541215,0x8f0071531417,0x8a006e521416,0x7a00674e1513,0x7500634d1512,0x7500634c1512,0x6f00604c1511,0x6f00604b1511,0x69005c4a1510,0x64005849150f,0x600063f1602,0x1f001e3e1605,0x2700253e1606,0x2f002c3e1607,0x3600323e1608,0x3c00383e1609,0x43003e3e160a,0x4500403f160a,0x4c00453f160b,0x51004a3f160c,0x57004f3f160d,0x59005140160d,0x66005b41170f,0x710063421711,0x770067431712,0x7d006a441713,0x7d006a451713,0x82006e451714,0x82006e461714,0x880072461715,0x880072471715,0x880072481715,0x8e0075481716,0x8e0075491716,0x8e00754a1716,0x9400784e1717,0x9400784f1717,0x8e0075501716,0x880072501715,0x82006e501714,0x7d006a501713,0x7d006a4f1713,0x7700674f1712,0x7100634f1711,0x6c005f4e1710,0x6000564d170e,0x34002e34160c,0x3a003233160d,0x46003c32150f,0x4c0040311510,0x530046311511]
  | 59 => #[0x5a004b311512,0x610051311513,0x680055311514,0x6f005a311515,0x770060321516,0x75005d321416,0x77005f331416,0x840068381417,0x860069391417,0x8500683a1317,0x7f00653a1316,0x8100663b1316,0x8200673c1316,0x7d00643c1315,0x7e00653d1315,0x8000673e1315,0x7a00633e1314,0x7b00653f1314,0x7600623f1313,0x770063401313,0x71005e401212,0x71005e411212,0x6b005a411211,0x660057411210,0x660057421210,0x61005342120f,0x5b005042120e,0x56004c43120d,0x50004843120c,0x4b004343120b,0x45003f43120a,0x44003e43110a,0x3f0039431109,0x3c1003,0x390f06,0x380f07,0x370f08,0x10000c360f09,0x180013350f0a,0x1f0019340f0b,0x25001e330f0c,0x24001c310e0d,0x2b0020300e0e,0x3000252f0e0f,0x48002e2b0a15,0x43002c2c0a14,0x3f00282c0914,0x3e00282e0913,0x3a00262f0912,0x350023300911,0x310021310910,0x350024320910,0x310020320810,0x2d001e33080f,0x29001b34080e,0x25001935080d,0x21001736080c,0x1d001437080b,0x19001037070b,0x15000e38070a,0x11000b390709,0xe00083a0708,0x190016400504,0x1e001a400505]
  | 60 => #[0x21001a400406,0x26001c400407,0x2a001e400408,0x26001b3f0408,0x2a001d3f0409,0x2e001f3f040a,0x3300203f040b,0x2b00183e030b,0x2f00193e030c,0x3000183d030d,0x3400193d030e,0x3500183c030f,0x3600183b0310,0x2f000f3a0211,0x2f000f390212,0x30000f380213,0x2d000e370213,0x31000e370214,0x1c0004360114,0x1c0004350115,0x170003340115,0x170003330116,0x110001320116,0x320016,0x2c0014,0x2c0113,0x24001f450606,0x2e0025460608,0x3b002b48060b,0x41003149070c,0x46003349070d,0x4a00344a070e,0x4e00354a070f,0x5200374b0710,0x59003d4b0811,0x5d003e4b0812,0x62003e4b0813,0x66003f4b0814,0x6900454b0914,0x6d00454b0915,0x6d00454a0915,0x7100464a0916,0x710046490916,0x79004c470a17,0x79004c460a17,0x79004c450a17,0x7c0051440b17,0x7c0051430b17,0x7c0051420b17,0x770050410b16,0x7a0055400c16,0x7300523f0c15,0x7200513e0c15,0x6d004f3e0c14,0x6b004e3d0c14,0x66004c3d0c13,0x65004b3c0c13,0x62004c3c0d12,0x60004a3b0d12,0x5a00473b0d11,0x5500443b0d10,0x4d003e3a0d0f,0x47003b3a0d0e,0x4300383a0e0d]
  | 61 => #[0x3d00333a0e0c,0x36002e3a0e0b,0x2f00283a0e0a,0x2700223a0e09,0x2b00263b0e09,0x23001f3b0e08,0x1a0019421103,0x20001f431104,0x270025441105,0x2d002a451106,0x330030451107,0x390035461108,0x45003f48120a,0x4b004349120b,0x5000484a120c,0x56004c4b120d,0x5b00504c120e,0x6100534d120f,0x820069541315,0x8b0070521516,0x59005147160d,0x54004c47160c,0x54004c46160c,0x4e004746160b,0x48004345160a,0x42003e441609,0x3d00393e1709,0x44003e3e170a,0x4600413f170a,0x4c00463f170b,0x52004b3f170c,0x5800503f170d,0x5a005240170d,0x371507,0x5f004e311413,0x660053311414,0x6d0058311415,0x820066381317,0x840067391317,0x7b00623c1215,0x7c00633d1215,0x7e00643e1215,0x7800613e1214,0x7a00623f1214,0x74005f3f1213,0x760061401213,0x650055421110,0x5f005242110f,0x5a004e42110e,0x55004a43110d,0x4f004643110c,0x4a004243110b,0x3c0f03,0x3b0f04,0x3a0f05,0x390e06,0x380e07,0x370e08,0xc0008360e09,0x160010350e0a,0x1d0016340e0b,0x28001e300d0e,0x2e00222f0d0f,0x44002a2b0915]
  | 62 => #[0x3a00232e0813,0x3600212f0812,0x31001f300811,0x2d001b320710,0x29001933070f,0x25001734070e,0x21001535070d,0x1d001336070c,0x15000b37060b,0x10000938060a,0xc0006390609,0x700033a0608,0x3c0506,0x180015400404,0x1b0015400305,0x1f0017400306,0x230018400307,0x270019400308,0x2300163f0308,0x2700183f0309,0x2b00193f030a,0x2f001a3f030b,0x2600113e020b,0x2a00113e020c,0x2a00103d020d,0x2e00113d020e,0x2e00103c020f,0x2100073b0110,0x2100073a0111,0x200006390112,0x200006380113,0x1c0005370113,0x370014,0x360014,0x350015,0x340015,0x330016,0x2c0214,0x2c0212,0x3e0500,0x2f0027460708,0x3d002f48070b,0x43003449080c,0x48003649080d,0x4c00384a080e,0x51003a4a080f,0x55003b4b0810,0x57003f4b0910,0x5c00414b0911,0x6000424b0912,0x6400444b0913,0x6b00494b0a14,0x70004a4b0a15,0x70004a4a0a15,0x74004b4a0a16,0x74004b490a16,0x7e0056440c17,0x7e0056430c17,0x7e0056420c17,0x7a0055410c16,0x7c0059400d16,0x7600563f0d15,0x7400553e0d15,0x6f00533e0d14]
  | 63 => #[0x6e00523d0d14,0x6900503d0d13,0x67004e3c0d13,0x63004e3c0e12,0x62004d3b0e12,0x5c004a3b0e11,0x5700463b0e10,0x4f00413a0e0f,0x49003d3a0e0e,0x3e00353a0f0c,0x3700303a0f0b,0x30002a3a0f0a,0x2800233a0f09,0x2c00273b0f09,0x2500203b0f08]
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
  k < 4047 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4032 : ∀ i : Fin 15, validPacked (4032+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4047) : validPacked i := by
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
  have hh := validCert_4032 ⟨i-4032,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,32,78,6⟩
def refs0 : Array ℕ := #[0x9000900080007000700060006000500050004000300030002000200010000,0x1300120011001100100010000f000f000e000e000d000d000c000c000b000a,0x1c001c001c001b001a001a0019001800170017001600150015001400140013,0x20002000200020002000200020002000200020001f001e001d001d001d001c,0x26002500250024002300230022002200210021002100210021002100210021,0x3100300030002f002f002e002d002c002b002a002900290028002700270027,0x3c003c003b003b003a003a0039003900380037003600350034003300320031,0x480047004600460045004500440043004200410040003f003f003e003d003d,0x53005300520051005100500050004f004e004d004c004b004a004900480048,0x5d005d005c005b005a005a0059005900580057005600560055005500540054,0x6600650065006500640064006300620062006100600060005f005e005e005d,0x6f006e006e006e006d006c006c006b006b006a006900690068006800670066,0x730072007200720072007200710071007100710071007000700070006f006f,0x7c007b007a0079007900790078007800780077007600750074007300730073,0x85008500840084008300830082008100800080007f007f007e007d007c007c,0x92009100900090008f008f008e008d008c008b008a00890088008700860086,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0xae00ae00ad00ac00ab00ab00aa00aa00a900a800a700a600a500a400a300a2,0xb400b400b400b400b300b300b300b200b200b200b100b100b100b000af00ae,0xba00b900b900b900b800b800b800b800b700b700b600b600b600b500b500b4,0xc200c100c000c000c000bf00be00bd00bd00bc00bc00bc00bb00bb00bb00ba,0xcb00ca00ca00c900c900c900c800c800c700c600c600c500c400c400c300c3,0xd500d500d400d400d300d300d200d200d100d000cf00ce00cd00cd00cc00cb,0xe100e000df00df00de00dd00dc00db00db00da00da00d900d800d700d600d6,0xea00ea00e900e800e800e700e700e600e500e400e300e300e200e200e100e1,0xf700f600f500f400f300f200f100f000ef00ee00ed00ed00ec00ec00eb00eb,0x1020102010101010100010000ff00fe00fe00fd00fc00fc00fb00fa00f900f8,0x106010601060106010601060106010601050105010401040104010301030102,0x109010801080107010701070106010601060106010601060106010601060106,0x1130112011101100110010f010e010d010d010c010c010b010a010a01090109,0x11e011e011d011d011c011c011b011b011a0119011801170116011501140113,0x12c012c012b012a0129012801270126012501240123012201210120011f011f,0x1360136013501340134013301330132013201310130012f012e012e012d012c,0x142014101400140013f013e013d013d013c013b013a013a0139013901380137,0x14c014c014b014b014a014a0149014801480147014601460145014401430142,0x1550154015401540153015301520152015201510150014f014f014e014e014d,0x15c015b015b015a015a01590158015801580158015701570157015601550155,0x1620161016101600160015f015e015e015e015d015d015d015c015c015c015c,0x170016f016e016d016c016b016a016901680167016601650164016301620162,0x180017f017e017d017c017b017a017901780177017601750174017301720171,0x18c018c018b018a018901880187018601850184018301830182018201810180,0x198019801970196019501950194019301920192019101910190018f018e018d,0x19e019e019d019d019c019c019c019b019b019b019a019a019a019901990198,0x1a501a401a401a301a201a201a201a101a101a101a001a0019f019f019f019e,0x1ac01ab01ab01ab01aa01aa01a901a901a801a701a701a601a601a601a501a5,0x1b601b501b401b301b301b201b101b101b101b001b001af01ae01ae01ad01ac,0x1be01be01bd01bd01bc01bc01bb01bb01ba01ba01b901b901b801b701b601b6,0x1c801c801c701c601c501c401c401c301c201c101c101c001bf01bf]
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

def localPhase1 : Phase := ⟨128,32,84,6⟩
def refs1 : Array ℕ := #[0x1cf01cf01ce01cd01cd000600060005000501cc01cb01cb01ca01ca01c90000,0x1300120011001101d201d201d101d101d001d0000d000d000c000c000b000b,0x1d701d7001c001b001a001a0019001801d601d601d501d401d401d300140013,0x21002100210021002100210020002000200020001f001e001e001e001e01d7,0x260025002500240024002401d901d901d801d8002100210021002100210021,0x3100300030002f002f002e002d002d01dd01dc01db01db01da002700270027,0x3c003c003b003b003a003a003900390038003801e201e101e001df01de0031,0x1e6004700460046004500450044004300420041004101e501e501e401e301e3,0x1e901e900520051005100500050004f004e004d004c004c01e801e701e601e6,0x5d005d005c005b005a005a00590059005800570056005601eb01eb01ea01ea,0x6600650065006500640064006300620062006101ef01ef01ee01ed01ed01ec,0x6f006e006e006e006d006d006d01f201f201f101f000690068006800670066,0x730072007200720072007200710071007100710071007000700070006f006f,0x7c007b007a0079007900790078007800780077007701f501f401f301f301f3,0x85008500840084008300830082008100800080007f007f007e007d007c007c,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f60086,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0xae00ae00ad00ac00ab00ab00aa00aa00a900a800a700a600a500a400a300a2,0xb400b400b400b400b300b300b300b200b200b200b100b100b100b000af00ae,0xba00b900b900b900b800b800b800b800b700b700b600b600b600b500b500b4,0xc200c100c000c000c000bf00be00bd00bd00bc00bc00bc00bb00bb00bb00ba,0xcb00ca00ca00c900c900c900c800c800c700c600c600c500c400c400c300c3,0xd500d500d400d400d300d300d200d200d100d101ff01fe01fd01fd01fc00cb,0xe100e000df00df00de00dd00dc00db00db00da00da00d900d800d700d600d6,0xea00ea00e900e800e800e700e700e600e60202020102010200020000e100e1,0x2050204020300f400f300f200f100f000ef00ee00ed00ed00ec00ec00eb00eb,0x1020102010101010100010000ff00fe00fe00fd00fc00fc00fb020802070206,0x106010601060106010601060106010601060106020a020a020a020901030102,0x10901080108010701070107020b020b020b020b020b020b0106010601060106,0x1130112011101100110010f010e020f020f020e020e020d020c010a01090109,0x11e011e011d011d011c011c011b011b02150214021302120211021001140113,0x21c012c012b012a01290128012701260125021b021a0219021802170216011f,0x22102210220021f01340133013301320132013101300130021e021e021d021c,0x1420141022702270226022502240224013c013b013a013a0139013902230222,0x14c014c014b014b014a014a014a022a022a0229022802280145014401430142,0x156022f022f022f015301530152015201520151022e022d022d022c022c022b,0x15c015b015b015b015b02310230023002300158015701570157015601560156,0x2350234023401600160015f015e015e015e023302330233023202320232015c,0x170016f023b023a023902380237023601680167016601650164016402350235,0x2460245024402430242017b017a017902410240023f023e023d023c01720171,0x18c018c018b024c024b024a0249024802470184018301830182018201810246,0x255025502540253025201950194019301920192025102510250024f024e024d,0x19e019e019d019d019c019c019c019b019b019b019a019a019a019901990255,0x1a501a401a401a40257025702570256025601a101a001a0019f019f019f019e,0x1ad025b025b025b025a01aa01a901a901a90259025902580258025801a501a5,0x1b601b501b4025e025e025d025c025c025c01b001b001af01ae01ae01ad01ad,0x2650265026402640263026301bb01bb01ba01ba0262026202610260025f025f,0x1c801c801c701c70269026802680267026601c101c101c001bf01bf]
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

def localPhase2 : Phase := ⟨128,32,90,6⟩
def refs2 : Array ℕ := #[0x1cf01cf01ce01cd01cd026e026e026d026d026c026b01cb01ca01ca01c9026a,0x27402730272027201d201d201d101d101d001d00271027102700270026f026f,0x1d701d701d70278027702770276027501d601d601d501d401d401d301d30274,0x2100210021002100210021002100210021002102790023001e001e001e01d7,0x27b027a027a00240024002401d901d901d801d801d801d801d801d801d801d8,0x27f027e027e027d027d002e002d002d01dd01dc01db01db01da027c027c027c,0x28202820281028102800280003900390038003801e201e101e001df01de027f,0x1e6028602850285028402840283004300420041004101e501e501e401e301e3,0x1e901e9028a02890289028802880287004e004d004c004c01e801e701e601e6,0x1ec01ec028d028c028b028b00590059005800570056005601eb01eb01ea01ea,0x28e00650065006500640064006300620062006101ef01ef01ee01ed01ed01ec,0x6f006e006e006e006d006d006d01f201f201f101f001f002900290028f028e,0x1f30291029102910291029100710071007100710071007000700070006f006f,0x7c007b007a0079007900790078007800780077007701f501f401f301f301f3,0x294029402930293029200830082008100800080007f007f007e007d007c007c,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f601f6,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0xae00ae00ad00ac00ab00ab00aa00aa00a900a800a700a600a500a400a300a2,0xb400b400b400b400b300b300b300b200b200b200b100b100b100b000af00ae,0xba00b900b900b900b800b800b800b800b700b700b600b600b600b500b500b4,0xc200c100c000c000c000bf00be00bd00bd00bc00bc00bc00bb00bb00bb00ba,0x297029602960295029500c900c800c800c700c600c600c500c400c400c300c3,0xd500d500d400d400d300d300d200d200d100d101ff01fe01fd01fd01fc0297,0x29a02990298029800de00dd00dc00db00db00da00da00d900d800d700d600d6,0xea00ea00e900e800e800e700e700e600e602020201020102000200029a029a,0x2050204020302a0029f029e029d029c029b00ee00ed00ed00ec00ec00eb00eb,0x2a202a202a102a10100010000ff00fe00fe00fd00fc00fc00fb020802070206,0x20b020b01060106010601060106010601060106020a020a020a0209020902a2,0x2a402a302a3010701070107020b020b020b020b020b020b020b020b020b020b,0x2a802a702a602a50110010f010e020f020f020e020e020d020c020c02a402a4,0x2ac02ac02ab02ab02aa011c011b011b02150214021302120211021002a902a8,0x21c021c02b102b002af02ae02ad01260125021b021a02190218021702160216,0x22102210220021f021f02b402b402b302b302b201300130021e021e021d021c,0x2ba02b902270227022602250224022402b802b702b602b602b502b502230222,0x2c002c002bf02bf02be02be014a022a022a02290228022802bd02bc02bb02ba,0x156022f022f022f02c302c302c202c202c202c1022e022d022d022c022c022b,0x23202c602c602c602c60231023002300230023002c502c502c502c402c40156,0x2350234023402c902c902c802c702c702c70233023302330232023202320232,0x2d202d102d002cf023902380237023602ce02cd02cc02cb02ca02ca02350235,0x246024502440243024202da02d902d802d702d602d5023e023d023c02d402d3,0x2e302e302e202e102e002df02490248024702de02dd02dd02dc02dc02db0246,0x2550255025402530252025202e702e602e502e502e402510250024f024e024d,0x19e019e019d019d019c019c019c019b019b019b019a019a019a019901990255,0x2eb02ea02ea02ea02570257025702560256025602e902e902e802e802e8019e,0x1ad025b025b025b025a025a02ed02ed02ed02ec02ec02580258025802eb02eb,0x25f02f502f402f302f302f2025c025c025c02f102f102f002ef02ef02ee01ad,0x2f90265026402640263026302f802f802f702f702f602f602610260025f025f,0x26a026a02fe02fe02fd01c70269026802680267026602fc02fc02fb02fa02fa]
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

def localPhase3 : Phase := ⟨128,32,96,12⟩
def refs3 : Array ℕ := #[0x30503050304030303030302026e026d026d026c026b026b03010301030002ff,0x2740273027202720308030803070307030603060271027102700270026f026f,0x30d030d01d702780277027702760275030c030c030b030a030a030901d30274,0x1d801d801d801d801d801d8002100210021002102790023002300230023030d,0x27b027a027a030f030f030f030e01d901d801d801d801d801d801d801d801d8,0x27f027e027e027d027d03140313031303120311031001db01da027c027c027c,0x2820282028102810280028003180318031703170316031501e001df01de027f,0x1e6028602850285028402840283031c031b031a031a0319031901e401e301e3,0x1e901e9028a02890289028802880287031f031e031d004c01e801e701e601e6,0x1ec01ec028d028c028b028b03210321032000570056005601eb01eb01ea01ea,0x28e03220322006500640064006300620062006101ef01ef01ee01ed01ed01ec,0x6f006e006e006e006d006d006d01f201f201f101f001f002900290028f028e,0x1f30291029102910291029103230323032300710071007000700070006f006f,0x7c007b007a0079007900790078007800780077007701f501f401f301f301f3,0x85008500840084008300830082008100800080007f007f007e007d007c007c,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f60086,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0xae00ae00ad00ac00ab00ab00aa00aa00a900a800a700a600a500a400a300a2,0xb400b400b400b400b300b300b300b200b200b200b100b100b100b000af00ae,0xba00b900b900b900b800b800b800b800b700b700b600b600b600b500b500b4,0x32b032a0329032903290328032703260326032503250325032400bb00bb00ba,0x29702960296029502950295033103310330032f032f032e032d032d032c032c,0x3330333033200d400d300d300d200d200d100d101ff01fe01fd01fd01fc0297,0x29a029902980298033c033b033a033903390338033803370336033503340334,0x34103410340033f033f033e033e033d033d02020201020102000200029a029a,0x3480347034602a0029f029e029d029c029b0345034403440343034303420342,0x10902a202a102a1035103510350034f034f034e034d034d034c034b034a0349,0x20b020b020b020b020b020b020b020b020b020b010701070107010801080109,0x2a402a302a3035303530353035203520352035203520352035203520352020b,0x35b02a702a602a502a5035a0359035803580357035703560355035503540354,0x366036603650365036402aa03630363036203610360035f035e035d035c035b,0x3730373037203710370036f02ad036e036d036c036b036a0369036803670367,0x37c037c037b037a037a03790379037803780377037603760375037503740373,0x38803870386038603850384038303830382038103800380037f037f037e037d,0x391039103900390038f038f02be038e038e038d038c038c038b038a03890388,0x39a039903990399039803980397039703970396039503940394039303930392,0x39f039e039e039e039e039d039c039c039c039c039b039b039b039a039a039a,0x3a503a403a403a303a303a203a103a103a103a003a003a0039f039f039f039f,0x3b303b203b103b003af03ae03ad03ac03ab03aa03a903a803a703a703a603a6,0x3c303c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b503b4,0x3cf03cf03ce03cd03cc03cb03ca03c903c803c703c603c603c503c503c403c3,0x2550255025402530252025202e702e602e502e502e402e403d303d203d103d0,0x3d603d603d503d503d4019c019c019b019b019b019a019a019a019901990255,0x3d902ea02ea02ea03d803d803d803d703d703d702e902e902e802e802e803d6,0x2ee03dc03dc03dc03db025a02ed02ed02ed02ec02ec03da03da03da03d903d9,0x25f02f502f402f302f302f203df03df03df03de03de03dd02ef02ef02ee02ee,0x2f902f903e503e503e403e403e302f802f702f702f602f603e203e103e003e0,0x2ff026a02fe02fe02fd02fd03e903e803e803e703e602fc02fc02fb02fa02fa]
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

def localPhase4 : Phase := ⟨128,32,108,12⟩
def refs4 : Array ℕ := #[0x3f303f303f203f103f103f0030203ef03ef03ee03ed03ed03ec03ec03eb03ea,0x3fc03fb03fa03fa03f903f903f803f803f703f703f603f603f503f503f403f4,0x260026030d040404030403040204010400040003ff03fe03fe03fd030903fc,0x4060406040601d801d801d801d801d801d801d8040500240024002400240026,0x40a040904090408040804080407030e04060406040604060406040604060406,0x41104100410040f040f040e040d040d0312031103100310040c040b040b040b,0x419041904180418041704170416041604150317031603150414041304120411,0x420041f041e041e041d041d041c031c031b031a031a03190319041b041a041a,0x4250425042404230423028802880287031f031e031d031d0422042104200420,0x1ec01ec028d028c028b028b0321032103200429042804280427042704260426,0x28e03220322032204300430042f042e042e042d042c042c042b042a042a01ec,0x4330432043204320431006d006d01f201f201f101f001f002900290028f028e,0x1f3029102910291029102910323032303230323032304340434043404330433,0x7c007b007a0079007900790078007800780077007701f501f401f301f301f3,0x2940294029302930292029204380437043604360435007f007e007d007c007c,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f601f6,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0xae00ae00ad00ac00ab00ab00aa00aa00a900a800a700a600a500a400a300a2,0xb400b400b400b400b300b300b300b200b200b200b100b100b100b000af00ae,0x43c043b043b043b043a043a043a043a043900b700b600b600b600b500b500b4,0x32b032a0329032903290328032703260326032503250325032403240324043c,0x29702960296029502950295033103310330032f032f032e032d032d032c032c,0x3330333033203320443044304420442044104410440043f043e043e043d0297,0x4470446044504450444033b033a033903390338033803370336033503340334,0x34103410340033f033f033e033e033d033d044a044904490448044804470447,0x3480347034604540453045204510450044f044e044d044d044c044c044b0342,0x1090109010a010a010b010b010c04570457010d045604560455034b034a0349,0x352035203520352035203520352035203520352035301070107010801080109,0x354045a045a0459045904590458045804580458045804580352035203520352,0x46404630462046104610460045f045e045e045d045d045c045b035503540354,0x46d046d0365036503640364046c046c046b046a046904680467046604650464,0x47b047b047a0479047804770476047504740473047204710470046f046e046e,0x48404840483048204820481048104800480047f047e047e047d047d047c047b,0x490048f048e048e048d048c048b048b048a0489048804880487048704860485,0x499049904980498049704970497049604960495049404940493049204910490,0x4a204a104a104a104a004a0049f049f049f049e049d049c049c049b049b049a,0x4a804a704a704a704a704a604a504a504a404a404a304a304a304a204a204a2,0x4ae04ad04ad04ac04ac04ab04aa04aa04aa04a904a904a904a804a804a804a8,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af04af04ae04ae,0x4cb04ca04c904c804c704c604c504c404c304c204c104c004bf04be04bd04bc,0x3cf03cf03ce03cd03cc03cb03ca04d104d004cf04ce04ce04cd04cd04cc04cb,0x1980255025402530252025202e702e602e502e502e402e403d303d203d103d0,0x4d704d704d604d604d504d503d404d404d404d404d304d304d304d204d20198,0x4de04dd04dd04dd04dc04dc04dc04db04db04db04da04da04d904d804d804d7,0x4e504e404e404e404e304e304e204e204e104e004e004df04df04df04de04de,0x4ee04ed04ec04eb04eb04ea04e904e904e904e804e804e704e604e604e504e5,0x4f604f604f504f504f404f404f303e304f204f204f104f104f004ef04ee04ee,0x3ea03ea04ff04ff04fe04fe04fd04fc04fc04fb04fa04f904f904f804f704f7]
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

def localPhase5 : Phase := ⟨160,32,78,6⟩
def refs5 : Array ℕ := #[0x506050605050504000705030006050200050501000300030500000200010000,0x50e0013050d0011050c0010050b000f050a000e0509000d0508000c0507000a,0x511001c001c001c001a001a001a001805100510001600160016050f050f050e,0x20002000200020002000200020002000200020001f001f001d001d001d0511,0x27051405140025051305130512002200220022002200220021002100210021,0x32051c051b051a0519051905180517002c05160516002a0515002800280028,0x526052605250525052405240523052205210520051f0036051e0034051d0032,0x48004700460046052a052a004400430043004100400529003f05280527003d,0x52f052f052e052d052d052c052c004e004e004d004c052b0049004900480048,0x53a053a05390538053705370536053505340534053305330532053105300530,0x543054305430542054105400540053f053e053e053d053d053d053c053c053b,0x710071007100700070054a0549054905490548054705460546054505450544,0x54e054d054d054d054d054d054c054c054c054c054c054b054b054b054b054b,0x555007a05540553055305530552055105510550054f054f054e054e054e054e,0x85008500840084008300830081008105570557007f0556007d007d05550555,0x92009100900090008f008f008e008d008c008b008a00890088008700860086,0xa000a0009f009e009d009c009b009a00990098009700960095009400930092,0x55c055c055b055b055a055a0559055900a8055800a600a600a400a400a200a2,0x561056105610561056005600560055f055f055f055e055e055e055d055d055c,0xbd00bc00bc00bc00bb00bb00bb00ba00ba00ba056305620562056205620561,0x56a0569056805680567056705660565056505640564056400be00be00be00bd,0x574057305730572057105710570056f056f056e056d056d056c056b056b056b,0x57d057d057c057c057b057b057a057a05790578057705770576057605750575,0xe100e000df00df00dd00dd00dc00db05810580058000d800d8057f057e057e,0x58700ea058605850585058400e7058300e5058200e300e300e200e200e100e1,0xf800f7058d00f5058c00f3058b00f100ef00ef058a058a05890589058800eb,0x1020102010101010100010000ff00fe00fe00fd00fc00fc00fb00fa00f900f8,0x106010601060106010601060106010601050105010401040104010301030102,0x109010801080107010701070106010601060106010601060106010601060106,0x11405930593059205920110059105900590058f058f058f058e058e010a010a,0x59b059b059a059a059905990598059805970597059605960595059505940594,0x12c012c012b012a0129012901270126012601240124059e0122059d059c059c,0x5a405a305a205a105a105a005a0059f059f01310130012f012e012e012d012c,0x5ad05ad05ac05ac05ab05ab05aa05aa05a905a905a805a705a605a605a505a5,0x5b505b505b405b405b305b305b205b105b005b005af05af05af05ae05ae05ad,0x5b905b905b805b805b80155015501550154015405b705b705b705b605b605b5,0x5bf05be05be05bd05bd05bd05bc05bc05bc05bc05bc05bb05bb05bb05ba05b9,0x5c5016105c4015f015f05c305c205c205c205c105c005c005bf05bf05bf05bf,0x170016f016e016d016c016b016a01690168016701660165016405c6016205c5,0x180017f017e017d017c017b017a017901780177017601750174017301720171,0x18c05c7018b0189018901880187018601850184018301830182018201810180,0x5cd05cd05cc05cc05cb05cb019305ca05c905c9019105c8018f018f018d018d,0x5d305d305d305d205d105d105d105d005d005d005cf05cf05cf05ce05ce05cd,0x1a701a701a705d705d705d705d605d605d605d605d505d505d505d505d405d3,0x5de05dd05dd05dc05dc05dc05db05db05da05d905d905d805d805d801a801a8,0x5e805e705e705e605e505e505e405e305e305e205e205e105e005e005df05de,0x5f005ef05ee05ee05ed05ed05ec05ec05eb05eb05ea05ea05e905e905e805e8,0x1c801c801c705f501c501c405f401c201c205f305f305f205f105f1]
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

def localPhase6 : Phase := ⟨160,32,84,6⟩
def refs6 : Array ℕ := #[0x5fa05fa05f905f801cd050300060502000505f701cb01cb05f601ca01c90000,0x50e0013050d001105fd01d205fc01d105fb01d00509000d0508000c0507000b,0x5ff01d7001c001c001a001a001a00180018001801d501d501d505fe050f050e,0x21002100210021002100210020002000200020001f001f001e001e001e05ff,0x2705140514002500250025060001d901d901d9002200220021002100210021,0x32051c051b051a0519051905180518002d0602060201dc0601002800280028,0x526052605250525052405240523052205210606060501e2060401e006030032,0x1e6004700460046052a052a00440043004300410041060901e50608060701e3,0x60b060b052e052d052d052c052c004e004e004d004c060a01e701e701e601e6,0x53a053a0539053805370537053605350534053405330533060e060d060c060c,0x543054305430542054105400540053f053e053e06110611061106100610060f,0x7100710071007000700070006f006f006f006e061205460546054505450544,0x54e054d054d054d054d054d054c054c054c054c054c054b054b054b054b054b,0x555007a05540553055305530552055105510550055005500613061306130613,0x85008500840084008300830081008105570557007f0556007d007d05550555,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f60086,0xa000a0009f009e009d009c009b009a00990098009700960095009400930092,0x55c055c055b055b055a055a0559055900a8055800a600a600a400a400a200a2,0x561056105610561056005600560055f055f055f055e055e055e055d055d055c,0xbd00bc00bc00bc00bb00bb00bb00ba00ba00ba056305620562056205620561,0x56a0569056805680567056705660565056505640564056400be00be00be00bd,0x574057305730572057105710570056f056f056e056d056d056c056b056b056b,0x57d057d057c057c057b057b057a057a05790579061606160615061506140575,0xe100e000df00df00dd00dd00dc00db05810580058000d800d8057f057e057e,0x58700ea058605850585058400e7058300e60617020102010200020000e100e1,0x2060205061800f5058c00f3058b00f100ef00ef058a058a05890589058800eb,0x1020102010101010100010000ff00fe00fe00fd00fc00fc00fb020802070206,0x106010601060106010601060106010601060106020a020a020a020901030102,0x10901080108010701070107020b020b020b020b020b020b0106010601060106,0x114059305930592059201100591010e010e061a061a061a0619058e010a010a,0x59b059b059a059a0599059905980598061d061d061c061c061b061b05940594,0x21c012c012b012a01290129012701260126021b021b06200219061f061e059c,0x62406230622062105a105a005a0059f059f013101300130021e021e021d021c,0x5ad05ad06280628062706270626062605a905a905a805a705a605a606250625,0x5b505b505b405b405b305b3062c062b062a062a0629062905af05ae05ae05ad,0x15801580157015705b801550155015501540154062f062f062f062e062e062d,0x5bf05be05be05be05be05be06300630063005bc05bc05bb05bb05bb05bb0158,0x63502340634015f015f05c305c205c205c206330632063206310631063105bf,0x170016f023b023a023902380237023601680167016601650164063602350635,0x2460245024402430242017b017a017902410240023f023e023d023c01720171,0x18c05c7018b024b024b024a0249024802470184018301830182018201810246,0x63a063a06390639063805cb019305ca05c905c902510637024f024f024d024d,0x5d305d305d305d205d105d105d105d005d005d005cf05cf05cf05ce05ce063a,0x1a701a701a701a601a601a601a501a501a505d605d505d505d505d505d405d3,0x5df063e063e063d063d05dc05db05db05db063c063c063b063b063b01a801a8,0x5e805e705e70642064106410640063f063f05e205e205e105e005e005df05df,0x6490648064706470646064605ec05ec05eb05eb064506450644064406430643,0x1c801c801c7064b02690268064a0266026605f305f305f205f105f1]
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

def localPhase7 : Phase := ⟨160,32,90,6⟩
def refs7 : Array ℕ := #[0x5fa05fa05f905f801cd064e026e064d026d064c026b01cb05f601ca01c9026a,0x65302740652027205fd01d205fc01d105fb01d00651027106500270064f026f,0x5ff01d701d701d702770277027702750018001801d501d501d505fe05fe0653,0x2100210021002100210021002100210021002102790279001e001e001e05ff,0x27c06540654002500250025060001d901d901d901d901d901d801d801d801d8,0x1de0658065706560655051905180518002d0602060201dc060101da01da01da,0x65b065b065a065a065906590523052205210606060501e2060401e0060301de,0x1e6028602850285065c065c02830043004300410041060901e50608060701e3,0x60b060b065f065e065e065d065d031f004e004d004c060a01e701e701e601e6,0x66306630662066106600660053605350534053405330533060e060d060c060c,0x664054305430542054105400540053f053e053e06110611061106100610060f,0x7100710071007000700070006f006f006f006e061206670667066606660665,0x61306680668066806680668054c054c054c054c054c054b054b054b054b054b,0x555007a05540553055305530552055105510550055005500613061306130613,0x294029402930293029200830081008105570557007f0556007d007d05550555,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f601f6,0xa000a0009f009e009d009c009b009a00990098009700960095009400930092,0x55c055c055b055b055a055a0559055900a8055800a600a600a400a400a200a2,0x561056105610561056005600560055f055f055f055e055e055e055d055d055c,0xbd00bc00bc00bc00bb00bb00bb00ba00ba00ba056305620562056205620561,0x56a0569056805680567056705660565056505640564056400be00be00be00bd,0x66c066b066b066a066905710570056f056f056e056d056d056c056b056b056b,0x57d057d057c057c057b057b057a057a05790579061606160615061506140614,0x29a02990298029800dd00dd00dc00db05810580058000d800d8057f057e057e,0x58700ea058605850585058400e7058300e606170201020102000200029a029a,0x206020506180203066e029f066d029d029b00ef058a058a05890589058800eb,0x2a202a202a102a10100010000ff00fe00fe00fd00fc00fc00fb020802070206,0x20b020b01060106010601060106010601060106020a020a020a0209020902a2,0x2a402a302a3010701070107020b020b020b020b020b020b020b020b020b020b,0x2a906700670066f059201100591010e010e061a061a061a06190619020c020c,0x6740674067306730672059905980598061d061d061c061c061b061b06710671,0x21c021c02b102b002af02af02ad01260126021b021b06200219061f061e061e,0x6240623062206210621067606760675067502b201300130021e021e021d021c,0x67b067b062806280627062706260626067a067a067906780677067706250625,0x62d062d067e067e067d067d062c062b062a062a062906290629067c067c067b,0x1580158015701570157015601560156022f022f062f062f062f062e062e062d,0x631068006800680068005be06300630063006300630067f067f067f067f0158,0x6350234063402c802c806820681068106810633063206320631063106310631,0x2d202d102d002cf023902380237023602ce02cd02cc02cb02ca068302350635,0x246024502440243024202da02d902d802d702d602d5023e023d023c02d402d3,0x2e3068402e202e002e002df02490248024702de02dd02dd02dc02dc02db0246,0x63a063a063906390638063802e606860685068502e40637024f024f024d024d,0x5d305d305d305d205d105d105d105d005d005d005cf05cf05cf05ce05ce063a,0x25902590259025801a601a601a501a501a501a50688068806880688068705d3,0x5df063e063e063d063d063d068a068a068a06890689063b063b063b01a901a9,0x643069106910690068f068f0640063f063f068e068e068d068c068c068b05df,0x695064806470647064606460694069406930693069206920644064406430643,0x26a026a02fe02fe02fd064b02690268064a0266026606980698069706960696]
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

def localPhase8 : Phase := ⟨160,32,96,12⟩
def refs8 : Array ℕ := #[0x69d069d069c069b0303069a026e064d026d064c026b026b06990301030002ff,0x65302740652027206a00308069f0307069e03060651027106500270064f026f,0x6a2030d01d701d7027702770277027502750275030b030b030b06a105fe0653,0x1d801d801d801d801d801d800210021002100210279027900230023002306a2,0x27c06540654027a027a027a06a301d901d901d901d901d901d801d801d801d8,0x1de0658065706560655065506a506a5031306a406a401dc060101da01da01da,0x65b065b065a065a0659065906aa06a906a806a706a60316060401e0060301de,0x1e6028602850285065c065c0283031c031c031a031a06ab03190608060701e3,0x60b060b065f065e065e065d065d031f031f031e031d060a01e701e701e601e6,0x6630663066206610660066006ae06ad06ac053405330533060e060d060c060c,0x664066406640542054105400540053f053e053e06110611061106100610060f,0x7100710071007000700070006f006f006f006e061206670667066606660665,0x6130668066806680668066806af06af06af054c054c054b054b054b054b054b,0x555007a05540553055305530552055105510550055005500613061306130613,0x85008500840084008300830081008105570557007f0556007d007d05550555,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f60086,0xa000a0009f009e009d009c009b009a00990098009700960095009400930092,0x55c055c055b055b055a055a0559055900a8055800a600a600a400a400a200a2,0x561056105610561056005600560055f055f055f055e055e055e055d055d055c,0xbd00bc00bc00bc00bb00bb00bb00ba00ba00ba056305620562056205620561,0x6b606b506b406b406b306b306b206b106b106b006b006b0032700be00be00bd,0x66c066b066b066a0669066906bc06bb06bb06ba06b906b906b806b706b706b7,0x6be06be06bd057c057b057b057a057a05790579061606160615061506140614,0x29a029902980298033b033b033a033906c206c106c10336033606c006bf06bf,0x6c7034106c606c506c506c4033e06c3033d06170201020102000200029a029a,0x349034806cb0203066e029f066d029d029b029b06ca06ca06c906c906c80342,0x10902a202a102a1035103510350034f034f034e034d034d034c034b034a0349,0x20b020b020b020b020b020b020b020b020b020b010701070107010801080109,0x2a402a302a3035303530353035203520352035203520352035203520352020b,0x35c06700670066f066f02a506ce0359035906cd06cd06cd06cc06cc03550355,0x6d606d606d506d506d4067206d306d306d206d206d106d106d006d006cf06cf,0x3730373037203710370037002ad036e036e036c036c06d9036a06d806d706d7,0x6df06de06dd06dc06dc06db06db06da06da0377037603760375037503740373,0x6e806e806e706e706e606e606e506e506e406e406e306e206e106e106e006e0,0x6f006f006ef06ef06ee06ee06ed06ec06eb06eb06ea06ea06ea06e906e906e8,0x39c023002c502c502c502c402c402c40399039906f306f206f206f106f106f0,0x6f706f606f606f606f6068006f506f506f506f506f506f406f406f406f4039c,0x6fd03a406fc03a203a206fb06fa06fa06fa06f906f806f806f706f706f706f7,0x3b303b203b103b003af03ae03ad03ac03ab03aa03a903a803a706ff03a606fe,0x3c303c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b503b4,0x3cf070003ce03cc03cc03cb03ca03c903c803c703c603c603c503c503c403c3,0x63a063a063906390638063802e606860685068502e4070103d203d203d003d0,0x704070407040703070205d105d105d005d005d005cf05cf05cf05ce05ce063a,0x2ec0259025902580258025802eb02eb02eb02eb068806880688068806870704,0x68b0707070707060706063d068a068a068a0689068907050705070502ed02ed,0x643069106910690068f068f070b070a070a070907090708068c068c068b068b,0x695071107100710070f070f070e06940693069306920692070d070d070c070c,0x2ff026a02fe02fe02fd071303e903e8071203e603e606980698069706960696]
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

def localPhase9 : Phase := ⟨160,32,108,12⟩
def refs9 : Array ℕ := #[0x71a071a0719071803f107170302071603ef071503ed03ed071403ec03eb03ea,0x72203fc072103fa072003f9071f03f8071e03f7071d03f6071c03f5071b03f4,0x7240026030d030d04030403040304010401040103ff03ff03ff072306a10722,0x4060406040601d801d801d801d801d801d801d8040504050024002400240724,0x40b072607260409040904090725030e030e030e030e030e0406040604060406,0x412072c072b072a0729072907280728031306a406a403110727040c040c040c,0x7340734073307330732073207310730072f06a706a60316072e0414072d0412,0x420041f041e041e07370737041c031c031c031a031a06ab031907360735041a,0x73b073b073a07390739065d065d031f031f031e031d07380421042104200420,0x6630663066206610660066006ae06ad06ac06ac073f073f073e073d073c073c,0x66406640664074607450744074407430742074207410741074107400740060f,0x32303230323043404340070006f006f006f006e061206670667066606660665,0x6130668066806680668066806af06af06af06af06af07470747074707470747,0x555007a05540553055305530552055105510550055005500613061306130613,0x29402940293029302920292043704370748074804350556007d007d05550555,0x92009100900090008f008f008e008d008c01fb01fa01f901f801f701f601f6,0xa000a0009f009e009d009c009b009a00990098009700960095009400930092,0x55c055c055b055b055a055a0559055900a8055800a600a600a400a400a200a2,0x561056105610561056005600560055f055f055f055e055e055e055d055d055c,0x326032503250325032403240324043c043c00ba056305620562056205620561,0x6b606b506b406b406b306b306b206b106b106b006b006b00327032703270326,0x66c066b066b066a0669066906bc06bb06bb06ba06b906b906b806b706b706b7,0x6be06be06bd06bd074e074e074d074d074c074c074b074b074a074a07490614,0x447044604450445074f033b033a033906c206c106c10336033606c006bf06bf,0x6c7034106c606c506c506c4033e06c3033d0750044904490448044804470447,0x349034806cb03460755045307540451044f044f075307530752075207510342,0x1090109010a010a010b010b010c04570457010d045604560455034b034a0349,0x352035203520352035203520352035203520352035301070107010801080109,0x354045a045a0459045904590458045804580458045804580352035203520352,0x465075a075a0759075904610758045f045f075707570757075606cc03550355,0x760076006d506d506d406d4075f075f075e075e075d075d075c075c075b075b,0x47b047b047a0479047804780476047504750473047307630471076207610761,0x76907680767076607660765076507640764047f047e047e047d047d047c047b,0x77207720771077107700770076f076f076e076e076d076c076b076b076a076a,0x77a077a07790779077807780777077607750775077407740774077307730772,0x4a4039c039b039b039b039a039a039a04a104a1077c077c077c077b077b077a,0x78107800780078007800780077f077f077e077e077e077d077d077d077d04a4,0x78704ad078604ab04ab07850784078407840783078207820781078107810781,0x4bb04ba04b904b804b704b604b504b404b304b204b104b004af078804ae0787,0x4cb04ca04c904c804c704c604c504c404c304c204c104c004bf04be04bd04bc,0x3cf070003ce03cc03cc03cb03ca04d104d004cf04ce04ce04cd04cd04cc04cb,0x5cd063a063906390638063802e606860685068502e4070103d203d203d003d0,0x78e078e078e078d078c078c0702078b078b078b078a078a078a0789078905cd,0x4e002ec02ec03da03da03da03d903d903d903d90791079107910790078f078e,0x798079707970796079607960795079507940793079307920792079204e104e1,0x7a107a007a0079f079e079e079d079c079c079b079b079a0799079907980798,0x7a907a807a707a707a607a607a5070e07a407a407a307a307a207a207a107a1,0x3ea03ea04ff04ff04fe07ae04fd04fc07ad04fa04fa07ac07ac07ab07aa07aa]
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

def localPhase10 : Phase := ⟨128,64,120,12⟩
def refs10 : Array ℕ := #[0x7b907b907b807b707b607b503f007b407b407b307b207b207b107b107b007af,0x7c607c607c507c507c407c307c207c107c007bf07be07bd07bc07bb07ba07ba,0x2700270028002800290029002a002b002b002c07cb07ca07ca07c907c807c7,0x40704070407030e030e030e030e030e06a306a3027a027a027a027a06540027,0x7cf07ce07ce07cd0726072607cc072507250725072507250725040704070407,0x7d707d607d607d507d5072907d40728072807d307d207d207d107d007d007d0,0x7de07de07dd073307dc073207310730072f07db07da07da07d907d907d807d8,0x447041f041e041e07370737041c07e407e407e307e207e107e107e007df07df,0x425042504240423042307ea07ea07e907e807e707e607e6044807e504470447,0x7f207f207f107f007ef07ef07ee07ee07ed07ec07eb04280427042704260426,0x7f40322032207f304300430042f042e042e042d042c042c042b042a042a07f2,0x4320432043204310431043107f907f907f907f807f707f707f607f607f507f4,0x1f30291029107fa07fa07fa0323032303230434043404340434043304330433,0x7fe07fd07fd07fc07fc07fc07fb0078007800770077007701f301f301f301f3,0x805029408040293080308030438043808020436080108010800080007ff07ff,0x92009100900090008f008f008e008d008c01fb01fb01f901f901f7080601f6,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0x80800ae00ad00ad00ab00ab080700aa00a900a800a700a600a500a400a300a2,0x80e080d080d080d080c080b080b080a080a080a080900b100b100b000b00808,0x43c043b043b043b043a043a043a0439043904390810080f080f080f080f080e,0x32b032a0329032903290328032703260326032503250325032403240324043c,0x7f20815081508140814081408130813081208110811032e032d032c032c032c,0x8160333033203320443044304420442044104410440043f043e043e043d07f2,0x4470446044504450444074f081d081c081c081b081b081a0819081808170817,0x82608250824082308230822082208210820081f081e04490448044804470447,0x830082f082e082d082c082b082a08290828044f082707530752075207510751,0x2a402a4020c020c020d020d020e04570457010d045604560455083208310830,0x45804580458045804580458045804580352035203530353035302a302a302a4,0x836083508350834083408340833083308330458045804580458045804580458,0x840083f083e083d083d083c083b083a083a0839083808380837045b08360836,0x84a084a08490849084808470846084508440843084208420841084104640464,0x7af07af08570856085508540853085208510850084f084e084d084c084b084b,0x85f085e085d085c085c085b085b085a085a08590858085807b107b107b007af,0x869086908680867086608650864086408630863086208620861086108600860,0x87208720871087108700870086f086e086d086c086b086b086b086a086a0869,0x4a504a504a5087704a304a304a204a204a20876087508740874087308730872,0x87c087b087b087b087b087b087a087a0879077f077f077f077f087808780878,0x88608850884088308820882088108800880087f087f087f087e087e087e087d,0x89508940893089208910890088f088e088d088c088b088a0889088808870886,0x4cb04ca04c908a208a108a0089f089e089d089c089b089a0899089808970896,0x700070008a603cc03cc03ca03ca04d004d008a504ce08a404cd08a304cc04cb,0x8a808a805cc05cc05cb05cb05ca05ca05c905c906370637024f08a703d003d0,0x8b008b008b008b008af08af08ae08ad08ad08ac08ab08ab08ab08aa08a908a8,0x4e208b208b208b204df04df04df04de04de04de08b108b108b10791079108b0,0x8b808b708b708b608b608b608b508b5079508b408b408b308b308b304e204e2,0x86908c008c008bf08bf08bf08be08bd08bd08bc08bc08bb08ba08ba08b908b8,0x8c808c808c708c708c608c608c508c508c408c308c208c208c108c108690869,0x7af07af08d008d008cf08cf08ce08cd08cd08cc08cc08cb08cb08ca08c908c9]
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

def localPhase11 : Phase := ⟨128,64,132,12⟩
def refs11 : Array ℕ := #[0x8d808d808d708d608d508d407b508d308d308d208d108d1047d047d047c047b,0x8e508e508e408e408e308e208e108e008df08de08dd08dc08db08da08d908d9,0x27c027c01da01da01db01db01dc01dd01dd002d002e07ca07ca07c908e708e6,0x40704070407040704070407040704070725072504090409040904090726027c,0x8eb07ce07ce07cd07cd07cd08ea08e908e908e908e908e908e908e808e808e8,0x7d707d607d607d507d508f208f108f008f008ef08ee08ee08ed08ec08ec08ec,0x7de07de07dd07dd08fb08fa08f908f808f708f608f508f508f408f408f307d8,0x44704460445044504440444081d081c081c081b08fc0819081907e007df07df,0x900090008ff08fe08fe08fd08fd07e907e807e707e607e6044807e504470447,0x7f207f207f107f007ef07ef07ee07ee07ed07ec07eb07eb0902090209010901,0x7f4090809080907090609060905090409040903066a066a0669042a042a07f2,0x4320432043204310431043107f907f907f907f807f707f707f607f607f507f4,0x90a0909090907fa07fa07fa0323032303230434043404340434043304330433,0x7fe07fd07fd07fc07fc07fc07fb07fb07fb090b090b090b090a090a090a090a,0x805029408040293080308030438043808020436080108010800080007ff07ff,0x92009100900090008f008f008e008d008c01fb01fb01f901f901f7080601f6,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0x90c00ae00ad00ad00ab00ab080700aa00a900a800a700a600a500a400a300a2,0x80e080d080d080d080c080c080c091009100910090f090e090e090d090d090c,0x43c043b043b043b043a043a043a0439043904390810080f080f080f080f080e,0x91509140913091309130912091103260326032503250325032403240324043c,0x7f2081508150814081408140813081308120811081109180917091609160916,0x8160816091d091d091c091c091b091b091a091a091906600661043e043d07f2,0x420041f041e041e0737041d041c081c081c081b081b081a0819081808170817,0x9210920091f091e091e0822082208210820081f081e081e0422042204200420,0x92909280927082d082c082b082a082908280926092509240923092309220922,0x354035403550355020d020d020e092c092c020f092b092b010f092a01110929,0x833083308330833083304580458045804580458045904590459045a045a0354,0x930092f092f092e092e092e092d092d092d0833083308330833083308330833,0x938093709360935093509340933093209320931083808380837083709300930,0x94309430942094209410940093f093e093d093c093b093b093a093a09390939,0x3ea03ea094e08d0094d08cf094c094b094a0949094809470946094509440944,0x956095509540953095309520952095109510950094f094f03ec03ec03eb03ea,0x7a107a104f004f004f1095d095c095c095b095b095a095a0959095909580957,0x96509650964096409630963096209610960086d095f095f095f095e095e07a1,0x96d096d096d096c08770877096b096b096b096a096909680968096709670966,0x87e0972097209720972097209710971097109700970096f096f096e096e096e,0x97c097b097a0979097809780977097609760975097509750974097409740973,0x98b098a0989098809870986098509840983098209810980097f097e097d097c,0x4cb04ca04c908a208a108a0089f089e089d089c089b089a089908980897098c,0x6840684098e02e002e0098d098d03c803c808a504ce08a404cd08a304cc04cb,0x99509950994099409930992099109910990099005c805c8018f098f024d024d,0x99c099c099c099c099b099b099a0999099908ad099809980998099709960995,0x9a209a109a109a109a009a009a0099f099f099f099e099e099e099e099e099d,0x8b909a709a709a609a609a609a509a509a509a409a409a309a309a309a209a2,0x77209af09af0493049309ae09ad09ac09ac09ab09ab09aa09a909a909a808b9,0x9b609b609b509b509b409b409b309b309b209b209b109b109b009b007720772,0x47b047b0856085608540854094c094a094a094909490947094709b809b709b7]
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

def localPhase12 : Phase := ⟨128,64,144,12⟩
def refs12 : Array ℕ := #[0x9c009c009bf09be09bd09bc08d409bb09bb09ba09b909b90375037503740373,0x3100310033003309c7003509c608e008df08de09c509c409c309c209c109c1,0x40b040b040c040c0310031003110312031203130314002f002f09c9003009c8,0x8e808e808e808e808e808e808e808e808e908e909ca09ca040904090726040b,0x8eb09ce09ce09cd09cd09cd09cc09cb09cb09cb09cb09cb09cb08e808e808e8,0x9d609d509d509d409d409d309d209d109d109d009cf08ee08ed08ec08ec08ec,0x9dd09dd09dc09dc09db09da09d909d809d708f608f508f508f408f408f308f3,0x29a02990298044504440444081d081c081c081b08fc0819081909df09de09de,0x900090008ff08fe08fe08fd08fd09e409e309e209e109e1020009e0029a029a,0x297029709e909e809e709e709e609e609e507ec07eb07eb0902090209010901,0x7f4090809080907090609060905090409040903066a066a066909ea09ea0297,0x4320432043204310431043107f907f907f907f807f707f707f607f607f507f4,0x90a0909090909ee09ee09ee09ed09ed09ed09ec09ec09ec09ec09eb09eb0433,0x7fe07fd07fd07fc07fc07fc07fb07fb07fb090b090b090b090a090a090a090a,0x805029408040293080308030438043808020436080108010800080007ff07ff,0x92009100900090008f008f008e008d008c01fb01fb01f901f901f7080601f6,0xa100a0009f009e009d009c009b009a00990098009700960095009400930092,0x90c09f809f709f709f609f609f509f409f309f209f109f009ef00a400a300a2,0x80e080d080d080d080c080c080c091009100910090f090e090e090d090d090c,0x9fa09f909f9043b043a043a043a0439043904390810080f080f080f080f080e,0x91509140913091309130912091109fd09fd09fc09fc09fc09fb09fb09fb09fa,0x1ec0a010a010a000a000a0009ff09ff09fe0811081109180917091609160916,0xa040a040a03091d091c091c091b091b091a091a09190660066106610a0201ec,0x1e6041f041e041e0737041d041c07e407e407e307e30a0707e10a060a050a05,0x9210920091f091e091e0a0c0a0c0a0b0a0a0a090a080a0801e801e801e601e6,0x929092809270a170a160a150a140a130a120a110a100a0f0a0e0a0e0a0d0922,0x8360354035503550356035603570a1b0a1b03580a1a0a1a035a0a1902a60a18,0x92d092d092d092d092d08330833083308330833083408340834083508350836,0xa1e0a1d0a1d0a1c0a1c0a1c092d092d092d092d092d092d092d092d092d092d,0xa280a270a260a250a250a240a230a220a220a210a200a200a1f0a1f0a1e0a1e,0xa330a330a320a320a310a300a2f0a2e0a2d0a2c0a2b0a2b0a2a0a2a0a290a29,0x2ff02ff0a3904ff04fe07ae08ce0a3808cd08cc0a3708cb0a360a350a340a34,0xa420a410a400a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3a03010301030002ff,0x70c070c03e203e202f60a480a470a470a460a460a450a450a440a440a430a43,0x96609660a500a500a4f0a4f0a4e0a4d0a4c0a4c0a4b0a4b0a4a0a490a49070c,0xa590a590a590a580a580a580a570a560a560a550a540a530a530a520a520a51,0xa5f0a5e0a5d0a5d0a5d0a5d0a5c0a5c0a5c0a5b0a5b097009700a5a0a5a0a5a,0xa680a670a660a650a640a640a630a620a620a610a610a610a5f0a5f0a5f0a60,0x98b098a0989098809870986098509840983098209810a6c0a6b0a6a0a690a68,0x3c303c20a6d04c804c708a0089f089e089d089c089b089a089908980897098c,0xa7205c70a71024b024b02490249024702470a7003c60a6f03c50a6e03c403c3,0xa7b0a7b0a7a0a7a0a7909930a780a780a770a770a760a760a750a740a730a73,0x99d099d099d099d0a820a820a810a800a800a800a7f0a7f0a7e0a7d0a7c0a7b,0xa880a870a870a870a860a860a860a850a850a850a840a840a840a840a840a83,0xa8e0a8d0a8d0a8c0a8c0a8c0a8b0a8b0a8b0a8a0a8a0a890a890a890a880a88,0x6e80a940a94038b038b038b0a930a920a920a910a910a900a8f0a8f0a8e0a8e,0xa9b0a9b0a9a0a9a0a990a990a980a980a970a970a960a960a950a9506e806e8,0x3730373047904790477047708530851085108500850084e084e0a9d0a9c0a9c]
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

def localPhase13 : Phase := ⟨128,64,156,12⟩
def refs13 : Array ℕ := #[0xaa20aa20aa109be09bd09bc09bc0aa00aa00a9f0a9e0a9e021e021e021d021c,0x27f027f01df01df0aab01e10aaa00370aa90aa80aa70aa60aa50aa40aa30aa3,0xab10ab107cf07cf0ab00ab00aaf0aae031203130314027d027d0aad027e0aac,0xab20ab20ab20ab20ab20ab20ab20ab209cb08e909ca09ca09ca09ca07cd0ab1,0xab60ab50ab50ab40ab40ab40ab309cb09cb09cb09cb09cb09cb0ab20ab20ab2,0xabb0aba0aba0ab90ab909d309d209d109d109d009cf09cf0ab80ab70ab70ab7,0x9dd09dd09dc09dc09db09da09d909d809d70abf0abe0abe0abd0abd0abc0abc,0x29a029902980298033c033c033a03390339033806c10336033606c006bf09de,0xac20ac20ac10ac00ac008fd08fd09e409e309e209e109e1020009e0029a029a,0x297029709e909e809e709e709e609e609e50ac60ac50ac50ac40ac40ac30ac3,0x7f4090809080907090609060905090409040903066a066a066909ea09ea0297,0xacb0acb0acb0aca0aca0aca0ac90ac90ac90ac80ac707f707f607f607f507f4,0x90a0909090909ee09ee09ee09ed09ed09ed09ec09ec09ec09ec09eb09eb09eb,0x7fe07fd07fd07fc07fc07fc07fb07fb07fb090b090b090b090a090a090a090a,0x805029408040293080308030438043808020436080108010800080007ff07ff,0x92009100900090008f008f008e008d008c01fb01fb01f901f901f7080601f6,0xad40ad30ad20ad10ad00acf0ace0acd0acc0098009700960095009400930092,0x90c09f809f709f709f609f609f509f409f309f209f109f009ef0ad70ad60ad5,0x80e080d080d080d080c080c080c091009100910090f090e090e090d090d090c,0x9fa09f909f909f90adb0adb0adb0ada0ada0ada0ad90ad80ad80ad80ad8080e,0xade0add0adc0adc0adc0912091109fd09fd09fc09fc09fc09fb09fb09fb09fa,0x1ec0a010a010a000a000a0009ff09ff09fe0ae20ae20ae10ae00adf0adf0adf,0xa040a040a030a030ae70ae70ae60ae60ae50ae50ae40537053805380ae301ec,0x1e6028602850285065c02840283031c031c0ae90ae90ae806ab0a060a050a05,0xaf20af10af00aef0aef0aee0aee0aed0aec0aeb0aea0a0801e801e801e601e6,0xa180afd0afc0afb0afa0af90af80af70af60af50af40af30a0e0a0e0a0d0a0d,0x9300836045b045b045c045c045d0aff0aff045e0afe0afe04600a1902a60a18,0xb000b00092d092d092d092d092d092d092d092d092e092e092e092f092f0930,0xb030b020b020b010b010b010b000b000b000b000b000b000b000b000b000b00,0xb0d0b0c0b0b0b0a0b0a0b090b080b070b070b060b050b050b040b040b030b03,0xb180b180b170b170b160b150b140b130b120b110b100b100b0f0b0f0b0e0b0e,0x26a026a0b1d02fe02fd071303e904fc07ad04fa0b1c07ac0b1b0b1a0b190b19,0xb250b240b230b220b220b210b210b200b200b1f0b1e0b1e000201ca01c9026a,0x64306430261026102620b2b0b2a0b2a0b290b290b280b280b270b270b260b26,0xb340b340b330b320b310b310b300b2f0b2e0b2e0b2d0b2d0a4b0b2c0b2c0643,0xb3b0b3b0b3b0b3a0b3a0b3a0b390a570a570b380b370b360b360b350b350b34,0xb410b400b400a5e0a5e0a5e0b3f0b3f0b3f0b3e0b3e0b3e0b3e0b3d0b3c0b3c,0xa680a670a660a650a640a640a630b440b440b430b430b430b410b410b410b42,0x895098a0989098809870986098509840983098209810a6c0a6b0a6a0a690a68,0xb470b4603c103c003bf03be04c504c404c304c204c104c004bf04be0b450896,0xb4c0a720b4b0189018901870187018501850b4a01830b4901820b4802db0b47,0xb550b550b540b540b530b530b520b520b510b510b500b500b4f0b4e0b4d0b4d,0xb5c0b5c0b5c0a830b5b0b5b0b5a0b590b590b590b580b580a7f0b570b560b55,0xb610b600b600b600b5f0b5f0b5f0b5e0b5e0b5e0b5d0b5d0b5d0b5d0b5d0b5c,0xb690b680b670b660b660b660b650b650b650b640b640b630b630b620b610b61,0x67b0b6f0b6f02bd02bd02bd0b6e0b6d0b6d0b6c0b6c0b6b0b6a0b6a0b690b69,0xb760b760b750b750b740b740b730b730b720b720b710b710b700b70067b067b,0x21c021c03710371036f036f047604740474047304730471047107620b770b77]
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

def localPhase14 : Phase := ⟨128,64,168,12⟩
def refs14 : Array ℕ := #[0xb7e0b7e003e0b7d0b7c0b7b0b7b0b7a0b7a0b790b780b78012e012e012d021c,0x4110411041304130aab01e10aaa00380b8200390b81003a0b80003b0b7f0b7f,0xb860b8608eb08eb0b850ab00aaf0aae0aae040d040e040f040f0b8404100b83,0xb880b880b880ab20ab20ab20ab20ab209cb09cb0b870b870b870b8709cd0b86,0xb8a0ab50ab50ab40ab40ab40ab30b890b890b890b890b890b890b880b880b88,0xabb0aba0aba0ab90ab90b910b900b8f0b8f0b8e0b8d0b8d0b8c0b8b0b8b0b8b,0xb9a0b9a0b990b990b980b970b960b950b940b930b920abe0abd0abd0abc0abc,0xe1029902980298033c033c033a03390339033806c10336033606c006bf06bf,0xac20ac20ac10ac00ac00ba00ba00b9f0b9e0b9d0b9c0b9c00e20b9b00e100e1,0x297029709e909e809e709e709e609e609e50ac60ac50ac50ac40ac40ac30ac3,0xba50ba40ba40ba30ba20ba20ba1090409040903066a066a066909ea09ea0297,0xacb0acb0acb0aca0aca0aca0ac90ac90ac90ac80ac70ac70ba70ba70ba60ba5,0x90a0909090909ee09ee09ee09ed09ed09ed09ec09ec09ec09ec09eb09eb09eb,0x7fe07fd07fd07fc07fc07fc07fb07fb07fb090b090b090b090a090a090a090a,0x805029408040293080308030438043808020436080108010800080007ff07ff,0xe100e00ba90ba90ba8008f008e008d008c01fb01fb01f901f901f7080601f6,0xad40ad30ad20ad10ad00acf0ace0acd0acc0bad0bac00e30bab00e20baa00e1,0x90c09f809f709f709f609f609f509f409f309f209f109f009ef0ad70ad60ad5,0xbb20bb10bb10bb10bb00bb00bb00baf0baf0baf0bae090e090e090d090d090c,0xbb309f909f909f90adb0adb0adb0ada0ada0ada0ad90ad80ad80ad80ad80bb2,0xade0add0adc0adc0adc0bb80bb70bb60bb60bb50bb50bb50bb40bb40bb40bb3,0x5d0bbd0bbd0bbc0bbc0bbc0bbb0bbb0bba0bb90bb90ae10ae00adf0adf0adf,0xbc20bc20bc10bc10bc00bc00bbf0bbf0bbe0ae50ae40537053805380ae3005d,0x48004700460046052a00450044031c031c0ae90ae90ae806ab0bc40bc30bc3,0xbca0bc90bc80bc70bc70bc60bc60bc50aec0aeb0aea0aea004a004a00480048,0xbd50bd40bd30bd20bd10bd00bcf0bce0bcd0af50af40af30bcc0bcc0bcb0bcb,0x930093008370837083808380839083a083a083b083c083c083d0bd604620bd5,0xbd70bd70b000b000b000b000b000b000b000b000a1c0a1c0a1c0a1d092f0930,0xbda0bd90bd90bd80bd80bd80bd70bd70bd70bd70bd70bd70bd70bd70bd70bd7,0xbe40be30be20be10be10be00bdf0bde0bde0bdd0bdc0bdc0bdb0bdb0bda0bda,0xbf00bf00bef0bee0bed0bec0beb0bea0be90be80be70be70be60be60be50be5,0xbf601c801c7064b02690268064a03e60bf50bf40bf30bf20bf10bf1,0xc000bff0bfe0bfd0bfc0bfb0bfb0bfa0bfa0bf90bf80bf80bf7000200010000,0x5e805e801b801b801b90c060c050c050c040c040c030c030c020c020c010c01,0xc0e0c0e0c0d0b330c0c0c0c0c0b0c0a0c090c090c080c080c080c070c0705e8,0xc150c150c150c140c140c140c130c130c130c120c110c100c100c0f0c0f0c0e,0xb410b400b400b400b400b400c180c180c180c170c170c170c170c160c160b3d,0xa680a670a660a650a640a640a630b440b440b430b430b430b410b410b410b42,0x4bb04ba0893089208910890088f088e088d088c0c190980097f0a6a0a690a68,0x246024502440243024202da02d902d802d703ba03b90c1c0c1b0c1a04bd04bc,0xc270c270c260c250c240c230c230c220c220c210c200c1f0c1e0c1d01810246,0xc300c300c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2c0c2b0c2b0c2a0c290c280c28,0xc370c370c370b5c0c360c360c350c340c340c340c330c330c330c320c310c30,0xc3d0c3c0c3c0c3c0c3b0c3b0c3b0c3a0c3a0c390c380c380c380c380c380c37,0xc430c420b680c410c410c410c400c400c400c3f0c3f0c3e0c3e0c3e0c3d0c3d,0x5ad0c490c490145014501450c480c470c470c460c460c450c440c440c430c43,0xc500c500c4f0c4f0c4e0c4e0c4d0c4d0c4c0c4c0c4b0c4b0c4a0c4a05ad05ad,0x21c021c02b002b002ae02ae02ad036d036d036c036c036a036a06d80c510c51]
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

def localPhase15 : Phase := ⟨128,32,180,12⟩
def refs15 : Array ℕ := #[0xb7e0b7e003e0c580c580c570c570c560c560c550c540c540c530c530c52012c,0xc6004110c5f0c5f0c5e0c5e0c5d0c5d0c5c0c5c0c5b0c5b0c5a0c5a0c590c59,0xc670c670c670b860c660c660b850c650c640c640c630c620c620c610c610c60,0xc6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c690c680c680c680c680c67,0xc6f0c6e0c6e0c6d0c6d0c6d0c6c0c6c0c6b0c6b0c6b0c6b0c6b0c6a0c6a0c6a,0xc790c780c780c770c770c760c750c740c730c720c710c710b8a0c700c700c70,0xc830c830c820c820c810c810c800c800c7f0c7f0c7e0c7d0c7c0c7b0c7a0c79,0xe100e000df00df00dd00dd00dc00db0581058005800c860c860c850c840c84,0xac20ac20ac10ac00ac00ba00ba00b9f0b9e0b9d0b9c0b9c00e20b9b00e100e1,0xcb00cb0c8709e809e709e709e609e609e50ac60ac50ac50ac40ac40ac30ac3,0xba50ba40ba40ba40ba20ba20ba10c8a0c8a0c890572057205710c880c8800cb,0x9eb0acb0acb0acb0aca0aca0aca0ac90ac90ac80ac70ac70ba70ba70ba60ba5,0x90a0909090909090909090909ed09ed09ed09ed09ed09ec09ec09ec09eb09eb,0x7fe07fd0c8e0c8d0c8d0c8d07fb07fb07fb090b090b0c8c0c8b090a090a090a,0x850294029302930292029204380437043604360435043508000c8f07fe07fe,0xe100e00ba90ba90ba80ba80c920c910c90008b008a00890088008700860086,0xad40ad30ad20ad10ad00acf0ace0acd0acc0bad0bac00e30bab00e20baa00e1,0xf600f600f500f400f300f300f109f409f309f209f109f009ef0ad70ad60ad5,0xbb20bb20bb20bb20c970c970c970c960c960c960c950c950c950c940c9300f6,0xbb30c9b0c9b0c9b0c9a0c9a0c9a0c9a0c990c990c980c980c980ad80ad80bb2,0xca00c9f0c9e0c9e0c9e0c9d0c9c0bb60bb60bb50bb50bb50bb40bb40bb40bb3,0xca60ca50ca50ca40ca40bbc0bbb0bbb0bba0bb90bb90ca30ca20ca20ca10ca1,0xcac0cac0cab0bc10bc00bc00bbf0bbf0bbe0bbe0caa0ca90ca80ca80ca70ca6,0xcb10c520c530c53052a00450044004300430cb00cb00caf06090cae0cad0cad,0xcb70cb70cb602180218012301230cb50cb50cb40cb30cb30cb20cb20cb10cb1,0x84004640cbf04660cbe04680cbd046a0cbc0cbb0cba0cba0cb90cb90cb80cb8,0xa1e0a1e0a1f0a1f0a200a200931093209320933083c083c083d0cc1083e0cc0,0xcc20cc20bd70bd70bd70bd70bd70bd70bd70bd70b010b010b010b020a1d0a1e,0xcc50cc40cc40cc30cc30cc30cc20cc20cc20cc20cc20cc20cc20cc20cc20cc2,0xccf0cce0ccd0ccc0ccc0ccb0cca0cc90cc90cc80bdd0cc70cc60cc60cc50cc5,0xcdb0cdb0cda0cda0cd90cd80cd70cd70cd60cd50cd40cd30cd20cd10cd00ccf,0xce20ce20ce10ce001c605f501c501c405f402660cdf06980cde0cdd0cdc0cdc,0xced0ced0cec0ceb0cea0ce90ce90ce80ce80ce70ce60ce60ce50ce50ce40ce3,0xcfa0cf90cf80cf80cf70cf60cf50cf50cf40cf30cf20cf10cf00cf00cef0cee,0xd040d040d030d030d020d020d010d000d000cff0cfe0cfe0cfd0cfc0cfb0cfa,0xd0d0d0c0d0c0d0c0d0b0d0b0d0a0d0a0d0a0d090d080d070d070d060d060d05,0xd120d110d110d110d110d100d0f0d0f0d0f0d0f0d0e0d0e0d0e0d0d0d0d0d0d,0x97d097b097b0d150d1509790d140d140d140d130d130d130d120d120d120d12,0x3b303b203b103b003af04b604b50d180d170d16088b088a08890889097d097d,0x180017f017e017d017c017b017a0179024102d602d503b803b703b603b503b4,0xd220d220d210d200c250d1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d190ce40ce3,0xd2f0d2f0d2e0d2d0d2c0d2c0d2b0d2a0d290d290d280d270d260d250d240d23,0xd360d360d350d350d340d330d330d320d320d320d310d310d310d300d300d2f,0xd3c0d3b0d3b0d3b0d3a0d3a0d3a0d390d390d390d380d380d370d370d370d36,0xd430d420d410d410d400d400d3f0d3f0d3f0d3e0d3e0d3d0d3d0d3d0d3c0d3c,0xd4c0d4b0d4a0d490d490d480d470d470d470d460d460d450d440d440d430d43,0xd530d530d520d520d510d510d500d500d4f0d4f0d4e0d4e05ac0d4d0d4c0d4c,0x12c012c012a012a012901290127012601260d56021b06d906d90d550d540d54]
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

def localPhase16 : Phase := ⟨128,32,192,6⟩
def refs16 : Array ℕ := #[0xd590d5901e40d580d580d570d57004200420044004500450c530c530c520cb1,0xc600d600d5f0d5f0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b0d5a0c5a0c590c59,0xd690d690d690d680d670d670d660d650d640d640d630d620d620d610c610c60,0xc6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0d6a0c6d0c680c680c680d69,0xd6e0d6d0d6d0d6c0d6c0d6c0d6b0c6c0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b,0xc790c780c780c770c770c760c750c750d72054f0d710d710d700d6f0d6f0d6f,0xd790d790d780d780d770d770d760d760d750d750d740d730c7c0c7b0c7a0c79,0xe100e000df00df00dd00dd00dc00db0581058005800c860c860d7b0d7a0d7a,0xd830d830d820d810d810d800d800d7f0d7e0d7d0d7c0b9c00e20b9b00e100e1,0xcb00cb0c870d8b0d8a0d8a0d890d890d880d870d860d860d850d850d840d84,0xba50ba40ba40ba40ba20ba20ba10c8a0c8a0c890572057205710c880c8800cb,0x9eb0acb0acb0acb0aca0aca0aca0ac90ac90ac80ac70ac70ba70ba70ba60ba5,0x90a0909090909090909090909ed09ed09ed09ed09ed09ec09ec09ec09eb09eb,0x7fe07fd0c8e0c8d0c8d0c8d07fb07fb07fb090b090b0c8c0c8b090a090a090a,0x2940294029302930292029204380437043604360435043508000c8f07fe07fe,0xe100e00ba90ba90ba80ba80c920c910c90008b008a01f901f801f701f601f6,0xad40ad30ad20ad10ad00acf0ace0acd0acc0bad0bac00e30bab00e20baa00e1,0xf600f600f500f400f300f300f100f10d8c00ef09f109f009ef0ad70ad60ad5,0xbb20bb20bb20bb20c970c970c970c960c960c960c950c950c950c940c9300f6,0xbb30c9b0c9b0c9b0c9a0c9a0c9a0c9a0c990c990c980c980c980d8d0d8d0bb2,0xca00c9f0c9e0c9e0c9e0c9d0c9c0d8f0d8f0d8e0bb50bb50bb40bb40bb40bb3,0xca60ca50ca50ca40ca40ca40d900d900bba0bb90bb90ca30ca20ca20ca10ca1,0xcac0cac0cab0cab0d930d930d920d920d910bbe0caa0ca90ca80ca80ca70ca6,0xcb10c520c530c530d960c540c550d950d950d940cb00caf06090cae0cad0cad,0xcb70cb70cb602180218021a021a01250125012701280cb30cb20cb20cb10cb1,0x84004640cbf04660cbe04680cbd046a0cbc0d990d980d980d970cb90cb80cb8,0xb030b030b040b040a200a2009310932093209330934093409350d9b09360d9a,0xcc20cc20cc20cc20cc20cc20cc20cc20bd70bd70b010b010b010b020b020b03,0xcc50cc40cc40cc30cc30cc30d9c0d9c0d9c0d9c0d9c0d9c0cc20cc20cc20cc2,0xda30da20da10da00da00ccb0cca0cc90cc90cc80cc80d9f0d9e0d9e0d9d0d9d,0xcdb0cdb0cda0cda0cd90cd90da70da70da60da50da40cd30cd20cd10cd00da3,0xce30ce30dad0dac01c605f501c501c405f401c20dab05f30daa0da90da80cdc,0xdb10ced0cec0ceb0ceb0db00db00daf0daf0dae0ce60ce60ce50ce50ce40ce3,0xdb80db70db60db60db50cf60cf50cf50cf40cf30cf20cf20db40db40db30db2,0xdbc0d040d030d030d020d020d020dbb0dbb0dba0db90db90cfd0cfc0cfb0db8,0xd0d0d0c0d0c0d0c0d0b0d0b0d0a0d0a0d0a0d090d080dbf0dbf0dbe0dbe0dbd,0xdc10dc00dc00dc00dc00d100d0f0d0f0d0f0d0f0d0e0d0e0d0e0d0d0d0d0d0d,0x4ae088508850dc60dc60dc50dc40dc40dc40dc30dc20dc20dc10dc10dc10dc1,0x2d202d102d002cf0dc703ae03ad04b404b304b204b104b004af04af04ae04ae,0xce20dcd0dac0dcc0dcb0dca0dc90dc80178017701760175023d023c02d402d3,0xdd90dd90dd80dd70dd60dd50dd40dd30dd20dd10dd00dd00dcf0dcf0dce0ce2,0xde60de50de40de30de20de20de10de00ddf0ddf0dde0d280ddd0ddc0ddb0dda,0xdec0dec0deb0deb0dea0dea0d340de90de90de90de80de80de80de70de70de6,0xdf20df10df10df10df00df00df00def0def0def0dee0dee0ded0ded0ded0dec,0xdf80df70d420d420df60df60df50df50df50df40df40df30df30df30df20df2,0xe010e000dff0dfe0dfe0dfd0dfc0dfc0dfc0dfb0dfb0dfa0df90df90df80df8,0xe090e090e080e080e070e070e060e060e050d4f0e040e040e030e020e010e01,0xcb10cb10cb20cb20e0e0e0e0cb40e0d0e0d0e0c0124062006200e0b0e0a0e0a]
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

def localPhase17 : Phase := ⟨128,32,198,6⟩
def refs17 : Array ℕ := #[0xe0f0e0f041b0d580d580d570d57004200420044004500450046004600470048,0xe130e120e110e110d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b0d5a0d5a0e100e10,0xc6f0c6f0d690d680d670d670d660d650d640d640d630d620d620d610d610e13,0xc6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0d6a0c6d0c6d0c6d0c6d0c6f,0xd6e0d6d0d6d0d6c0d6c0d6c0d6b0d6b0e140e140e140e140e140c6b0c6b0c6b,0xe15007b0c780c770c770c760c750c750d72054f0d710d710d700d6f0d6f0d6f,0xd790d790d780d780d770d770d760d760d750d750d740d730e180e170e160e15,0x9200e000df00df00dd00dd00dc00db0581058005800c860c860d7b0d7a0d7a,0xd830d830d820d810d810d800d800d7f0d7e0d7d0d7c0d7c00940e1900920092,0xcb00cb0c870d8b0d8a0d8a0d890d890d880d870d860d860d850d850d840d84,0xba50ba40ba40ba40ba20ba20ba10c8a0c8a0c890572057205710c880c8800cb,0x9eb0acb0acb0acb0aca0aca0aca0ac90ac90ac80ac70ac70ba70ba70ba60ba5,0x90a0909090909090909090909ed09ed09ed09ed09ed09ec09ec09ec09eb09eb,0x7fe07fd0c8e0c8d0c8d0c8d07fb07fb07fb090b090b0c8c0c8b090a090a090a,0x850294029302930292029204380437043604360435043508000c8f07fe07fe,0xe100e00ba90ba90ba80ba80c920c910c90008b008a00890088008700860086,0xad40ad30ad20ad10ad00acf0ace0acd0acc0bad0bac00e30bab00e20baa00e1,0xf600f600f500f400f300f300f100f10d8c00ef0e1c058a0e1b05890e1a0588,0xe1e0e1e0e1e0e1e0e1d0c970c970c960c960c960c950c950c950c940c9300f6,0xbb30c9b0c9b0c9b0c9a0c9a0c9a0c9a0c990c990c980c980c980d8d0d8d0e1e,0xca00c9f0c9e0c9e0c9e0c9d0c9c0d8f0d8f0d8e0d8e0d8e0e200e200e200e1f,0xca60ca50ca50ca40ca40ca40d900d900e240e230e230e220e210e210ca10ca1,0xcac0cac0cab0cab0d930d930d920d920d910d910e280e270e260e260e250ca6,0x12c0c520c530c530d960c540c550d950d950d940d940e2b05290e2a0e290e29,0xe2d0e2d0e2c02180218021a021a01250125012701280128012a012a012c012c,0x93809390e3008410e2f08420cbd046a0cbc0d990d980d980d970d970e2e0e2e,0xb030b030b040b040b050b050a210a220a220a230934093409350d9b09360d9a,0xd9c0d9c0cc20cc20cc20cc20cc20cc20cc20cc20bd80bd80bd80bd90b020b03,0xd9d0e320e320e310e310e310d9c0d9c0d9c0d9c0d9c0d9c0d9c0d9c0d9c0d9c,0xe360da20da10da00da00e350e340e330e3305c005c00d9f0d9e0d9e0d9d0d9d,0xe3d0e3d0e3c0e3c0e3b0cd90da70da70da60da50da40e3a0e390e380e370e36,0xce30ce30dad0dac0e420dcb0e410e400e3f0e3e0dab05f30daa0da90da80da8,0xdb10db10e480e470e470e460e460daf0daf0dae0e450e450e440e440e430180,0xe4f0e4e0db60db60db50e4d0e4c0e4c0e4b0e4a0e490cf20db40db40db30db2,0xdbc0dbc0e540e540e530e530e530dbb0dbb0dba0db90db90e520e510e500e4f,0xd0d0d0c0d0c0d0c0d0b0d0b0d0a0d0a0d0a0d090d080dbf0dbf0dbe0dbe0dbd,0xdc10dc00dc00dc00dc00e550c150c150c150c150c140d0e0d0e0d0d0d0d0d0d,0x4ae04ad04ad0e580e5808830e570dc40dc40dc30dc30dc30e560e560e560e56,0x170016f02d002cf0dc70e5a0e5903ac03ab03aa03a904b004af04af04ae04ae,0xce20dcd0ce00e5e05f50e5d0e5c0e5b01780177017601750174017301720171,0xe630dd90dd80dd70dd60dd50dd40e620e610e600e5f0e5f05000dcf0dce0ce2,0xde60de60e690e6800100010050b0de00ddf0ddf0dde0dde0e670e660e650e64,0xdec0dec0deb0deb0dea0dea0dea0e6b0e6b0e6b0e6a0e6a0de80de70de70de6,0xe700e6f0e6f0e6f0df00df00df00def0def0def0e6e0e6e0e6d0e6d0e6d0e6c,0xdf80df70df70df70e720e720e710e710df50df40df40df30df30df30e700e70,0xe010e000dff0dfe0dfe0dfd0e750e750e750e740e740e730df90df90df80df8,0xe7a0e090e080e080e070e070e060e060e050e050e790e790e780e770e760e01,0x4800480cb20cb20e0e0e0e0cb40e0d0e0d0e0c0124059e059e0e7c0e7b0e7b]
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

def localPhase18 : Phase := ⟨160,32,180,12⟩
def refs18 : Array ℕ := #[0xe830e830e820e810c580e800c570e7f0c560e7e0c540c540e7d0c530c52012c,0xe8b0b830e8a0c5f0e890c5e0e880c5d0e870c5c0e860c5b0e850c5a0e840c59,0xe8d0c670c670c670c660c660c660c650c650c650c630c630c630e8c0e8c0e8b,0xc6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c6a0c690c690c680c680c680e8d,0xc700e8f0e8f0c6e0c6e0c6e0e8e0c6c0c6c0c6c0c6c0c6c0c6b0c6a0c6a0c6a,0xc7a0e940e930e920e910e910e900b8f0c740b8d0b8d0c720b8b0b8a0b8a0b8a,0xb9a0b9a0b990b990b970b970b960b950b940b930b920c7e0e960c7c0e950c7a,0xe100e000df00df00de00de00dc00db00db0580058000d80c8606c006bf0c84,0xe9b0e9b0e9a0e990e990e980e980b9e0b9e0b9d0b9c0e970b9b0b9b00e100e1,0x57405740ea301fd01fe01fe0ea20ea10ea00ea00e9f0e9f0e9e0e9d0e9c0e9c,0xeab0eab0eab0eaa0ea90ea80ea80ea70ea60ea60ea50ea50ea50ea40ea40575,0x9ed09ed09ed09ec09ec09ec09eb09eb09eb0acb0eaf0eae0eae0ead0ead0eac,0xeb30eb20eb20eb20eb20eb20eb10eb10eb10eb10eb10eb00eb00eb00eb00eb0,0xeb90c8e0eb80eb70eb70eb70eb60eb50eb50eb40eb40eb40eb30eb30eb30eb3,0x8502940293029302920292043704370748074804350eba0c8f0c8f0eb90eb9,0xe100e00ba90ba90ba80ba80c920c910c90008b008a00890088008700860086,0xad30ad30ad20ad10ad00acf0ace0acd0acc0bad0bac00e30bab00e20baa00e1,0xebe0ebe0ebd0ebd00f200f200f00ebc09f20ebb09f009f00ad70ad70ad50ad5,0xec30ec30ec30ec30ec20ec20ec20ec10ec10ec10ec00ec00ec00ebf0ebf0ebe,0xbb60bb50bb50bb50bb40bb40bb40bb30bb30bb30ec60ec50ec50ec40ec40ec3,0xecd0ecc0ecb0ecb0eca0eca0ec90ec80ec80ec70ec70ec70bb70bb70bb70bb6,0xed70ed60ed60ed50ed4005f0ed30ed20ed20ed10ed00ed00ecf0ece0ece0ece,0xee00ee00edf0ede0edd0edd0edc0edc0edb0edb0eda0eda0ed90ed90ed80ed8,0xcb10c520c530c53004500450044004300420041004106090609060806070607,0xee40cb70ee30ee20ee20bc601230bc50cb50ee10cb30cb30cb20cb20cb10cb1,0xcc008400eeb0cbf0eea0cbe0ee90cbd0cbc0ee80ee70ee70ee60ee60ee50cb8,0xa1e0a1e0a1f0a1f0a200a200931093209320933083c083c083d0cc1083e0cc0,0xcc20cc20bd70bd70bd70bd70bd70bd70bd70bd70b010b010b010b020a1d0a1e,0xcc50cc40cc40cc30cc30cc30cc20cc20cc20cc20cc20cc20cc20cc20cc20cc2,0xef20ef10ef10ef00ef00ccc0eef0cca0cca0eee0eed0eed0eec0eec0cc60cc6,0xefc0efc0efb0efb0efa0ef90ef80ef80ef70ef70ef60ef60ef50ef50ef40ef3,0xce20ce20ce10ce001c601c601c501c401c40266026602fc069806970efd0efd,0xf030f020f010f000bfd0eff0eff0efe0efe0ce70ce60ce60ce50ce50ce40ce3,0xf0c0f0c0f0b0f0b0f0a0f0a0f090f090f080f080f070f060f050f050f040f04,0xf140f140f130f130f120f120f110f100f0f0f0f0f0e0f0e0f0e0f0d0f0d0f0c,0xd0f0d0f0d0e0d0e0d0e0d0d0d0d0d0d0d0c0d0c0f170f160f160f150f150f14,0xb410b400b400b400b400b400c170c170c170c170c170c160c160c160c160d0f,0x97c097b097a0979097909780f190f190f190f180b430b430b410b410b410b41,0x3b303b203b103b003af04b604b50d180d170d16088b088a08890888097d097c,0x180017f017e017d017c017b017a0179024102d602d503b803b703b603b503b4,0xd220f1b0d210f1a0c250d1f0d1e0d1d0d1c0d1b0d1a0d1a0d190d190ce40ce3,0xf210f210f200f200f1f0f1f0d2a0f1e0f1d0f1d0d280f1c0d250d250d230d23,0xf280f280f280f270f260f250f250f240f240f240f230f230f230f220f220f21,0xf2c0f2c0f2c0f2b0f2b0f2b0d3c0d3c0d3c0d3c0f2a0f2a0f2a0f2a0f290f28,0xf330f320c420f310f310f310f300f300f300f2f0f2f0f2e0f2e0f2e0f2d0f2d,0xf3c0f3b0f3b0f3a0f390f390f380f370f370f360f360f350f340f340f330f33,0xf440f430f420f420f410f410f400f400f3f0f3f0f3e0f3e0f3d0f3d0f3c0f3c,0x12c012c012a012a01290128012701260125021b021b036a036a06d80f450f45]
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

def localPhase19 : Phase := ⟨160,32,192,12⟩
def refs19 : Array ℕ := #[0xf4b0f4b0f4a0f490d580f480d570f4700420f46004500450e7d0c530c520cb1,0xe8b0c600f510d5f0f500d5e0f4f0d5d0f4e0d5c0f4d0d5b0f4c0c5a0e840c59,0xf520d690d690d690d670d670d670d650d650d650d630c630c630e8c0e8c0e8b,0xc6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6b0c6a0c690c690c680c680c680f52,0xd6f0f530f530c6e0c6e0c6e0e8e0c6c0c6c0c6c0c6c0c6c0c6b0c6b0c6b0c6b,0xc7a0e940e930e920e910e910e900e900c7500750075054f054e0d700d700d70,0xf590f590f580f580f570f570f560f550f540b930b920c7e0e960c7c0e950c7a,0xe100e000df00df00de00de00dc00db00db0580058000d80c86057f057e0d7a,0xe9b0e9b0e9a0e990e990e980e980b9e0b9e0b9d0b9c0e970b9b0b9b00e100e1,0x57405740ea300cd00ce00ce0f600f5f0f5e0f5e0f5d0f5d0f5c0f5b0f5a0e9c,0xeab0eab0eab0eaa0ea90ea80ea80ea70ea60ea60ea50ea50ea50ea40ea40575,0x9ed09ed09ed09ec09ec09ec09eb09eb09eb0acb0eaf0eae0eae0ead0ead0eac,0xeb30eb20eb20eb20eb20eb20eb10eb10eb10eb10eb10eb00eb00eb00eb00eb0,0xeb90c8e0eb80eb70eb70eb70eb60eb50eb50eb40eb40eb40eb30eb30eb30eb3,0x85008500840084008300830081008105570557007f0556007d0c8f0eb90eb9,0xe100e00ba90ba90ba80ba80c920c910c90008b008a00890088008700860086,0x58705870f610ad10ad00acf0ace0acd0acc0bad0bac00e30bab00e20baa00e1,0xebe0ebe0ebd0ebd00f200f200f000f000ef00ee058a058a0589058905880588,0xf640f640f640f640f630f630f630f620f620ec10ec00ec00ec00ebf0ebf0ebe,0xd8f0d8e0d8e0bb50bb40bb40bb40bb30bb30bb30ec60ec50ec50ec50ec50f64,0xf670ecc0ecb0ecb0eca0eca0ec90f660f660f650f650f650c9c0c9c0c9c0d8f,0xed70ed60ed60ed50ed40ed40f6d0f6c0f6c0f6b0f6a0f6a0f690f680f680f68,0xee00ee00edf0edf0f730f730f720f720f710f710f700f700f6f0f6f0f6e0ed8,0x12c0c520c530c530c540c540c550d950c560040004005290529052805270527,0xf790e2d0f780f770f770f76021a0f7501250f7401280128012a012a012c012c,0xd9a09380f7e0e300f7d0e2f0ee90cbd0cbc0cbc0f7c0f7c0f7b0f7b0f7a0e2e,0xb030b030b040b040b050b050a210a220a220a230934093409350d9b09360d9a,0xd9c0d9c0cc20cc20cc20cc20cc20cc20cc20cc20bd80bd80bd80bd90b020b03,0xd9d0e320e320e310e310e310d9c0d9c0d9c0d9c0d9c0d9c0d9c0d9c0d9c0d9c,0xe370f820f820f810f810da00f800e340e3405c105c10eee0f7f0f7f0d9e0d9e,0xf8a0f8a0f890f890f880efa0f870f870f860f860f850f850f840f840f830f83,0xce30ce30dad0dac0e420e420e410e400e400e3e0e3e0f8c05f305f20f8b0f8b,0xf920f910f900f8f0f8f0f8e0f8e0f8d0f8d0dae0e450e450e440e440e430180,0xf9b0f9b0f9a0f9a0f990f990f980f980f970f970f960f950f940f940f930f93,0xfa30fa30fa20fa20fa10fa10fa00f9f0f9e0f9e0f9d0f9d0f9d0f9c0f9c0f9b,0xd0f0d0f0d0e0d0e0d0e0d0d0d0d0d0d0d0c0d0c0f170f170f170fa40fa40fa3,0xa5f0a5e0a5e0a5e0a5e0b400c170c170c170c170c170c160c160c160c160d0f,0x787088508840dc50dc50fa60977097709770fa50a610a610a5f0a5f0a5f0a5f,0x2d202d102d002cf0dc703ae03ad04b404b304b204b104b004af078804ae0787,0xce30fa70dac0dcc0dcb0dca0dc90dc80178017701760175023d023c02d402d3,0xdd90fa80dd80dd60dd60dd50dd40dd30dd20dd10dd00dd00dcf0dcf0dce0ce2,0xfaf0fae0fad0fad0fac0fac0de00fab0faa0faa0dde0fa90ddc0ddc0dda0dda,0xfb50fb50fb50fb40fb30fb30f260fb20fb20fb20fb10fb10fb10fb00fb00faf,0xd3e0d3e0d3e0d3d0d3d0d3d0df20df20df20df20fb70fb70fb70fb70fb60fb5,0xfbd0fbc0f320fbb0fbb0fbb0fba0fba0fba0fb90fb90fb80fb80fb80d3f0d3f,0xfc60fc50fc50fc40fc30fc30fc20fc10fc10fc00fc00fbf0fbe0fbe0fbd0fbd,0xfcd0fcc0fcb0fcb0fca0fca0fc90f400f3f0f3f0fc80fc80fc70fc70fc60fc6,0xcb10cb10cb20cb20e0e0cb30cb40e0d0cb50124012402190219061f0fce0fce]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((120:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((160:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((90:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((84:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((108:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
              91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
              91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((90:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((84:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((90:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((90:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((108:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
              91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
              91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((180:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((144:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((132:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((156:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((156:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((156:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((168:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((156:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
              91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase14,localGrid] using And.intro hφ hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
              91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((160:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((192:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
            91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((198:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((198:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((192:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
            91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase19.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase19,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase19 localHeights19
            91371 checked19 mass19 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
