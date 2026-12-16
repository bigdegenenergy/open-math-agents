import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
  | 0 => #[0x3f1000,0x401000,0xa000a401001,0xa000a411001,0x120012411002,0x120011420f02,0x190018420f03,0x20001e430f04,0x260024440f05,0x2c0029450f06,0x32002e460f07,0x370033460f08,0x370033470f08,0x3d0037470f09,0x3d0037480f09,0x42003b480f0a,0x41003a490e0a,0x47003e490e0b,0x47003e4a0e0b,0x4c00424a0e0c,0x4c00424b0e0c,0x5100454b0e0d,0x5100454c0e0d,0x5600494c0e0e,0x5600494d0e0e,0x5b004c4d0e0f,0x60004f4e0e10,0x5f004c4f0d10,0x64004f4f0d11,0x64004f500d11,0x690051500d12,0x690051510d12,0x6e0053510d13,0x6e0053520d13,0x720055520d14,0x720055530d14,0x750053530c15,0x750053540c15,0x7a0055540c16,0x7e0056550c17,0x7c0051550b17,0x7c0051540b17,0x79004c530a17,0x79004c520a17,0x74004b520a16,0x74004b510a16,0x70004a500a15,0x6d0045500915,0x6d00454f0915,0x6900454e0914,0x6900454d0914,0x6400444d0913,0x6400444c0913,0x6000424c0912,0x5d003e4b0812,0x59003d4a0811,0x55003b490810,0x51003a48080f,0x4c003847080e,0x4a003447070e,0x46003346070d,0x41003146070c,0x41003145070c,0x3d002f45070b]
  | 1 => #[0x3d002f44070b,0x38002d44070a,0x34002a430709,0x2f0027430708,0x2e0025420608,0x290022420607,0x24001f420606,0x24001f410606,0x1f001b410605,0x1a0017410604,0x1a0017400604,0x150013400603,0xf000e400602,0x80008400501,0x400500,0x3f0500,0x3f0501,0x3f0502,0x500043f0403,0xf000c3f0404,0x1600123f0405,0x1c00153f0406,0x2100183f0407,0x26001b3f0408,0x2300163f0308,0x2700183f0309,0x2b001a400309,0x2f001a40030a,0x32001b40030b,0x36001b41030c,0x39001b41030d,0x39001b42030d,0x3c001b42030e,0x37001342020e,0x39001342020f,0x39001343020f,0x3c0013430210,0x3c0013440210,0x3e0013440211,0x3e0013450211,0x410013450212,0x340009450112,0x340009460112,0x350009460113,0x350009470113,0x370009470114,0x370009480114,0x380009490115,0x4a0015,0x4b0016,0x4c0016,0x4c0017,0x4d0017,0x4e0017,0x4f0017,0x500017,0x510017,0x510016,0x390009510116,0x380009520115,0x380009510115,0x370009510114,0x450013510214,0x430013510213]
  | 2 => #[0x430013500213,0x410013500212,0x3e00134f0211,0x43001b4f0310,0x43001b4e0310,0x40001b4e030f,0x40001b4d030f,0x3c001b4d030e,0x39001b4c030d,0x36001b4b030c,0x32001b4a030b,0x3600224a040b,0x32002149040a,0x2e0020480409,0x2a001e470408,0x26001c460407,0x21001a460406,0x23001d450506,0x1e001a450505,0x1e001a440505,0x190016440504,0x190016430504,0x140012430503,0xe000d420502,0x80008410501,0x400600,0x3f0600,0x3e0600,0x3e0601,0x3d0601,0x3d0602,0x3c0602,0x3b0603,0x3b0604,0x3a0604,0x3a0705,0x390705,0x390706,0x380706,0x380707,0x380708,0x370708,0x370709,0x360709,0x36070a,0x35070b,0xd000635080b,0x1c001235080c,0x14000c34080c,0x20001534080d,0x29001b34080e,0x25001833080e,0x2d001e33080f,0x340023330810,0x380027330910,0x3e002b330911,0x45002f330912,0x4b0032330913,0x500035330914,0x540039330a14,0x59003c330a15,0x5b003d340a15,0x610040340a16,0x620041350a16]
  | 3 => #[0x6c0048360b17,0x6e0049370b17,0x70004a380b17,0x71004b390b17,0x73004c3a0b17,0x7600513a0c17,0x7700523b0c17,0x7900533c0c17,0x7a00533d0c17,0x7500523d0c16,0x7700533e0c16,0x7b00583f0d16,0x7600563f0d15,0x770057400d15,0x770057410d15,0x720055410d14,0x6e0053420d13,0x6a0054430e12,0x650051430e11,0x60004f440e10,0x5b004c440e0f,0x560049440e0e,0x510045440e0d,0x520047440f0d,0x4d0043440f0c,0x480040440f0b,0x42003b440f0a,0x3d0037440f09,0x370033440f08,0x32002e430f07,0x2c0029430f06,0x260024431005,0x260024421005,0x20001f421004,0x190018421003,0x3e1001,0x3d1001,0x3d1102,0x3c1102,0x3c1103,0x3b1104,0x3a1105,0x391106,0x381106,0x381107,0xb0008371108,0x150011361109,0xa0006351109,0x1d001735110a,0x18001334120a,0x25001f34120b,0x20001a33120b,0x2b002433120c,0x27002032120c,0x31002932120d,0x2d002531120d,0x37002d31120e,0x33002a30120e,0x3c003130120f,0x39002f2f120f,0x4200352f1210,0x3f00332e1210,0x4700392e1211,0x4600392d1311]
  | 4 => #[0x4e003f2d1312,0x4c003d2c1312,0x5300432c1313,0x5100412b1313,0x5900472b1314,0x5700452a1314,0x5e004a2a1315,0x5c0048291315,0x63004d291316,0x62004c281316,0x64004e281416,0x6b0053281417,0x6d0055291417,0x6f0057291517,0x680052291516,0x6900542a1516,0x6b00552b1516,0x6400502b1515,0x6600522c1515,0x6800542d1515,0x60004f2d1514,0x6200502e1514,0x5d004d2f1513,0x580049301512,0x5a004b311512,0x550048321511,0x500044331510,0x520046341510,0x4b004134150f,0x4e004335150f,0x48003f35160e,0x4a004136160e,0x43003b36160d,0x45003d37160d,0x3e003737160c,0x41003a38160c,0x39003338160b,0x3c003639160b,0x34002f39160a,0x3700323a160a,0x30002b3a1609,0x2b00283b1608,0x2700243c1607,0x1d001b3c1606,0x1900183d1605,0xc000b3d1604,0x1600153e1604,0x700063e1603,0x3e1602,0x3f1601,0x3f1600,0x401600,0xb000b401601,0x130013401602,0x140013401702,0x1b001b401703,0x1d001c3f1704,0x2500233f1705,0x2c002a3f1706,0x3300303f1707,0x3600333e1708,0x3d00393e1709,0x44003e3e170a,0x41003c3d170a]
  | 5 => #[0x4800413d170b,0x4c00453c170c,0x52004a3c170d,0x5000483b170d,0x56004d3b170e,0x5b00503a170f,0x5f0053391710,0x5d0051381710,0x640056381711,0x680059371712,0x660058361712,0x6d005c361713,0x6b005b351713,0x70005e341714,0x6e005c331714,0x750061331715,0x730060321715,0x72005e311715,0x790063311716,0x770061301716,0x7500602f1716,0x7c00642f1717,0x7b00632e1717,0x7900622d1717,0x7700602c1717,0x76005f2b1717,0x74005d2a1717,0x6d00582a1716,0x6600532a1715,0x5e004d2a1714,0x60004f2b1714,0x5800492b1713,0x5a004b2c1713,0x5300452c1712,0x5500472d1712,0x4d00412d1711,0x4f00432e1711,0x47003c2e1710,0x4a003f2f1710,0x4100382f170f,0x44003a30170f,0x3b003330170e,0x3e003631170e,0x35002e31170d,0x38003132170d,0x2f002832170c,0x32002c33170c,0x28002333170b,0x2c002734170b,0x21001c34170a,0x26002135170a,0x190015351709,0x1f001b361709,0xe000b361708,0x170014371708,0x371707,0x381706,0x391706,0x391605,0x3a1605,0x3a1604,0x3b1604,0x3b1603,0x3c1602]
  | 6 => #[0x3d1602,0x3d1601,0x3e1601,0x3e1600,0xb000b411601,0x130013411602,0x130013421602,0x1b001a421603,0x220021431604,0x290027441605,0x2f002d451606,0x360033451607,0x3c0038461608,0x42003e461609,0x42003e471609,0x48004347160a,0x4e004748160b,0x53004b48150c,0x59004f48150d,0x59004f49150d,0x5e005449150e,0x64005849150f,0x69005c491510,0x6f0060491511,0x750063491512,0x7a0067491513,0x80006a491514,0x80006a481514,0x85006d481515,0x85006d471515,0x8a006e471416,0x8a006e461416,0x8f0071461417,0x8f0071451417,0x8f0071441417,0x8f0071431417,0x8f0071421417,0x8f0071411417,0x8f0071401417,0x8d006e401317,0x8c006d3f1317,0x8500693e1316,0x8400683d1316,0x7e00653d1315,0x7d00643c1315,0x7b00633b1315,0x7500603b1314,0x74005e3a1314,0x6e005b3a1313,0x6c00593a1213,0x650053391212,0x5f004f391211,0x59004b391210,0x50004438120f,0x4a003f38120e,0x43003a38120d,0x42003938110d,0x3b003338110c,0x3e003639110c,0x37003039110b,0x2f002939110a,0x260022391109,0x22001e3a1108,0x1700143a1107]
  | 7 => #[0x3a1106,0x11000f3b1106,0x3b1105,0x3b1005,0x3c1004,0x3c1003,0x3d1002,0x3f0f00,0x400f00,0xa000a400f01,0xa000a410f01,0x120011410f02,0x31002d460e07,0x370032460e08,0x370032470e08,0x3c0036470e09,0x3c0036480e09,0x41003a480e0a,0x5500474c0d0e,0x5500474d0d0e,0x5a00494d0d0f,0x5f004c4e0d10,0x6b0050510c13,0x6b0050520c13,0x700052520c14,0x700052530c14,0x770050540b16,0x79004c540a17,0x710046520916,0x710046510916,0x66003f4e0814,0x66003f4d0814,0x62003e4d0813,0x62003e4c0813,0x5d003e4c0812,0x520037490710,0x4e003548070f,0x3b002b44060b,0x37002944060a,0x320027430609,0x2e0025430608,0x1e001a410505,0x190016410504,0x190016400504,0x140012400503,0xe000d400502,0x3f0400,0x3f0401,0x3f0402,0x14000f3f0305,0x1900123f0306,0x1e00143f0307,0x2e001340020b,0x31001341020c,0x34001341020d,0x34001342020d,0x310009430110,0x310009440110,0x330009440111,0x330009450111,0x470014,0x480014,0x490015,0x3a0009510117]
  | 8 => #[0x470013510215,0x4c001c500313,0x49001c500312,0x46001b4f0311,0x4100234d040e,0x3d00234c040d,0x3a00224b040c,0x300024480509,0x2c0022470508,0x270020460507,0x23001d460506,0x1a0017430604,0x150013430603,0xf000e420602,0x80008410601,0x3d0701,0x3d0702,0x3c0702,0x3b0703,0x3b0704,0x3a0704,0x370808,0x370809,0x360809,0x36080a,0x24001934090d,0x2c001f34090e,0x28001c33090e,0x31002233090f,0x480033330a12,0x4e0036330a13,0x5e0041340b15,0x640044340b16,0x650045350b16,0x73004f380c17,0x740050390c17,0x7b00573c0d17,0x7d00583d0d17,0x7800563d0d16,0x7900573e0d16,0x740059410e14,0x6f0056420e13,0x620051440f10,0x5d004e440f0f,0x58004b440f0e,0x3e0038441009,0x380034441008,0x32002f431007,0x2c002a431006,0x401100,0x3f1100,0x3e1101,0x3d1101,0x381207,0xe000b371208,0x170013361209,0xe000a351209,0x1e001935120a,0x3e003330130f,0x3b00312f130f,0x4300382f1310,0x4100352e1310,0x49003b2e1311,0x5e004b291415]
  | 9 => #[0x660050291416,0x6d0056281517,0x57004a321611,0x520046331610,0x540048341610,0x4d004234160f,0x4f004435160f,0x3f1700,0x401700,0xb000b401701,0x1d001a361609,0xb0008361608,0x160012371608,0x371607,0x381606,0x391606,0x41003d461509,0x41003d471509,0x47004247150a,0x4d004648150b,0x7e0068481414,0x84006b481415,0x84006b471415,0x8d006e421317,0x8d006e411317,0x7b00623c1215,0x7900613b1215,0x74005d3b1214,0x72005c3a1214,0x570049391110,0x4f004338110f,0x49003e38110e,0x21001d3a1008,0x1600123a1007,0x3a1006,0x10000e3b1006,0x1f001e430e04,0x250023440e05,0x2b0028450e06,0x46003d490d0b,0x46003d4a0d0b,0x4b00404a0d0c,0x4b00404b0d0c,0x5000434b0d0d,0x5000434c0d0d,0x5d00494f0c10,0x62004c4f0c11,0x62004c500c11,0x67004e500c12,0x67004e510c12,0x73004f530b15,0x73004f540b15,0x79004c550a17,0x750047530917,0x750047520917,0x6a0040500815,0x6a00404f0815,0x5e00394c0713,0x5a00384c0712,0x5a00384b0712,0x5600374a0711,0x47002f47060e,0x43002e46060d,0x3f002d46060c]
  | 10 => #[0x3f002d45060c,0x3b002b45060b,0x2c0022430508,0x2c0022420508,0x270020420507,0x23001d420506,0x23001d410506,0xe000d400402,0x80007400401,0x400400,0x3f0301,0x3f0302,0x3f0303,0xd000a3f0304,0x1f00103f0208,0x2300113f0209,0x270012400209,0x2b001240020a,0x2b000941010d,0x2b000942010d,0x2d000942010e,0x2f000942010f,0x2f000943010f,0x450012,0x460012,0x460013,0x470013,0x3a00094f0117,0x3a0009500117,0x490013510216,0x470013520215,0x51001c510315,0x4e001c510314,0x4c001c510313,0x4800234f0410,0x4800234e0410,0x4400234e040f,0x4400234d040f,0x3d00284b050c,0x3900274a050b,0x34002649050a,0x290022460607,0x24001f460606,0x24001f450606,0x1f001b450605,0x1f001b440605,0x1a0017440604,0x90008410701,0x400700,0x3f0700,0x3e0700,0x3e0701,0x3a0805,0x390805,0x390806,0x380806,0x380807,0x380808,0xb000636090a,0x13000c35090b,0x1f001635090c,0x19001034090c,0x3b002a330a10,0x41002f330a11]
  | 11 => #[0x57003d330b14,0x5c0040330b15,0x6f004d360c17,0x71004e370c17,0x7800553a0d17,0x7a00563b0d17,0x7d005b3f0e16,0x78005a3f0e15,0x79005b400e15,0x79005b410e15,0x6c0057430f12,0x670054430f11,0x4e004544100c,0x49004144100b,0x43003d44100a,0x20001f421104,0x1a0019421103,0x120012411102,0xa000a411101,0xa000a401101,0x3b1204,0x3a1205,0x391206,0x381206,0x2d002633130c,0x29002232130c,0x33002b32130d,0x2f002731130d,0x38002f31130e,0x35002c30130e,0x5300432b1413,0x5b00492b1414,0x5900472a1414,0x60004c2a1415,0x5f004f2f1613,0x5a004b301612,0x5c004d311612,0x800073e1703,0x3e1702,0x3f1701,0x31002b33160c,0x27002133160b,0x2b002534160b,0x1f001b34160a,0x24002035160a,0x170013351609,0x290027441505,0x2f002d451506,0x350032451507,0x3b0038461508,0x730062491412,0x790065491413,0x7e0068491414,0x8d006e441317,0x8d006e431317,0x8300673e1216,0x8200663d1216,0x7c00633d1215,0x630051391112,0x5d004d391111,0x35002e39100b,0x2e002839100a,0x250020391009,0x3c0f03]
  | 12 => #[0x3d0f02,0x3e0f01,0x400e00,0xa000a400e01,0xa000a410e01,0x120011410e02,0x120011420e02,0x190018420e03,0x360031460d08,0x360031470d08,0x3b0035470d09,0x3b0035480d09,0x400039480d0a,0x400039490d0a,0x5300444c0c0e,0x5300444d0c0e,0x5800474d0c0f,0x5d00494e0c10,0x69004c510b13,0x69004c520b13,0x6e004e520b14,0x6e004e530b14,0x74004b540a16,0x750047540917,0x720041520817,0x6e0040520816,0x6e0040510816,0x66003a4f0715,0x6200394e0714,0x6200394d0714,0x5e00394d0713,0x4f0031490610,0x4b003048060f,0x39002745050b,0x39002744050b,0x34002644050a,0x300024430509,0x21001a410406,0x1d0018410405,0x180015410404,0x180015400404,0x130011400403,0x70007400301,0x400300,0x3f0300,0x11000b3f0205,0x16000d3f0206,0x1b000f3f0207,0x24000940010a,0x26000940010b,0x29000941010c,0x43000f,0x430010,0x440010,0x440011,0x450011,0x3a00094e0117,0x4b0013510217,0x53001c510316,0x51001c520315,0x520024500413,0x4f0024500412,0x4b00244f0411,0x48002a4e050f]
  | 13 => #[0x48002a4d050f,0x44002a4d050e,0x4100294c050d,0x37002949060a,0x320027480609,0x2e0025470608,0x1b0019440704,0x1b0019430704,0x150014430703,0xf000f420702,0x3d0801,0x3d0802,0x3c0802,0x3b0803,0x3b0804,0x3a0804,0x380907,0x380908,0x370908,0x370909,0x360909,0x27001c340a0d,0x2f0023340a0e,0x2c001f330a0e,0x340025330a0f,0x4b0036330b12,0x51003a330b13,0x610045340c15,0x670048340c16,0x680049350c16,0x750053380d17,0x770054390d17,0x7e005a3c0e17,0x7f005b3d0e17,0x7a00593d0e16,0x7b005a3e0e16,0x76005c410f14,0x710059420f13,0x5e005044100f,0x59004c44100e,0x54004944100d,0x330030431107,0x2d002a431106,0x270025431105,0x270025421105,0x3f1200,0x3e1201,0x3d1201,0x3d1202,0x3c1202,0x3c1203,0x190015361309,0x11000d351309,0x20001b35130a,0x1a001534130a,0x27002134130b,0x22001c33130b,0x48003b2d1411,0x5000412d1412,0x4e003f2c1412,0x5500452c1413,0x6800542c1615,0x6900562d1615,0x6200512d1614]
  | 14 => #[0x6400522e1614,0x1e001c3c1706,0x1a00183d1705,0xd000c3d1704,0x1600153e1704,0x42003930160f,0x3a003130160e,0x3d003431160e,0x34002c31160d,0x37002f32160d,0x2d002732160c,0x130013411502,0x130013421502,0x1b001a421503,0x220021431504,0x68005a491410,0x6e005e491411,0x88006c461316,0x8d006e461317,0x8d006e451317,0x8c006b401217,0x8a006a3f1217,0x72005b3b1114,0x70005a3a1114,0x6b00563a1113,0x47003c38100e,0x40003738100d,0x39003138100c,0x3c003439100c,0x3a0f06,0xe000c3b0f06,0x3b0f05,0x3c0f04,0x3f0e00,0xa000a400d01,0xa000a410d01,0x110011410d02,0x110011420d02,0x180017420d03,0x1f001d430d04,0x250022440d05,0x2b0027450d06,0x30002c460d07,0x35002f460c08,0x35002f470c08,0x3a0033470c09,0x3a0033480c09,0x3f0037480c0a,0x3f0037490c0a,0x44003b490c0b,0x44003b4a0c0b,0x49003e4a0c0c,0x49003e4b0c0c,0x4e00414b0c0d,0x4e00414c0c0d,0x5200424c0b0e,0x5200424d0b0e,0x5700444d0b0f,0x5b00474e0b10,0x5b00474f0b10,0x6000494f0b11,0x600049500b11,0x65004a500b12,0x65004a510b12]
  | 15 => #[0x670048510a13,0x670048520a13,0x6b0049520a14,0x6b0049530a14,0x70004a530a15,0x70004a540a15,0x710046540916,0x750047550917,0x720041540817,0x720041530817,0x6e003a530717,0x6e003a520717,0x6a003a520716,0x6a003a510716,0x66003a500715,0x6200334f0615,0x5f00334e0614,0x5f00334d0614,0x5b00324d0613,0x5b00324c0613,0x5700324c0612,0x5700324b0612,0x53002b4b0512,0x50002b4a0511,0x4c002b490510,0x48002a48050f,0x44002a47050e,0x41002946050d,0x3a002246040c,0x3a002245040c,0x36002245040b,0x36002244040b,0x32002144040a,0x2e0020430409,0x2a001e430408,0x270019420308,0x230018420307,0x1f0017420306,0x1f0017410306,0x1b0015410305,0x170012410304,0x170012400304,0x12000f400303,0xd000c400302,0x70006400201,0x400200,0x3f0200,0x3f0201,0x3f0202,0x3f0103,0x3f0104,0xb00053f0105,0x1100073f0106,0x1500083f0107,0x1900083f0108,0x1c00093f0109,0x400009,0x40000a,0x40000b,0x41000c,0x41000d,0x42000d,0x42000e,0x42000f]
  | 16 => #[0x3900094b0116,0x3900094c0116,0x3a00094c0117,0x3a00094d0117,0x4b00134f0217,0x4b0013500217,0x56001c510317,0x580024510415,0x550024510414,0x520024510413,0x53002b500512,0x50002b4f0511,0x4c002b4f0510,0x4c002b4e0510,0x3f002d4b060c,0x3b002b4a060b,0x2f0027470708,0x2a0024460707,0x250021460706,0x250021450706,0x20001d450705,0x20001d440705,0x90009410801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3b0904,0x3a0904,0x3a0905,0x390905,0x390906,0x380906,0x11000a360a0a,0x170010350a0b,0x220019350a0c,0x1d0014340a0c,0x3e002e330b10,0x440032330b11,0x590041330c14,0x5f0044330c15,0x720051360d17,0x740052370d17,0x7b00583a0e17,0x7c00593b0e17,0x7b005e400f15,0x7b005e410f15,0x680056431011,0x630053441010,0x44003e44110a,0x3f0039441109,0x390035441108,0x130012411202,0xa000a411201,0xa000a401201,0x401200,0x381307,0x10000d371308,0x4200372e1410,0x4a003e2e1411,0x660051281516,0x6600532b1615,0x6b00562a1616,0x6400512a1615]
  | 17 => #[0x5c004b2a1614,0x5e004d2b1614,0x5700472b1613,0x5900492c1613,0x5100432c1612,0x5300452d1612,0x4b003f2d1611,0x4e00412e1611,0x46003b2e1610,0x48003d2f1610,0x4000362f160f,0x391505,0x3a1505,0x3a1504,0x3b1504,0x3b1503,0x3c1502,0x3d1502,0x3d1501,0x3e1501,0x3e1500,0x3f1500,0x401500,0xb000b411501,0x3b0037461408,0x41003c461409,0x41003c471409,0x47004147140a,0x4c004548140b,0x52004a48140c,0x58004e48140d,0x58004e49140d,0x5d005249140e,0x63005649140f,0x720060491312,0x770063491313,0x7d0066491314,0x7d0066481314,0x820069481315,0x820069471315,0x88006c471316,0x8c006b451217,0x8c006b441217,0x8c006b431217,0x8c006b421217,0x8c006b411217,0x8800673f1117,0x8200643e1116,0x8000633d1116,0x7b00603d1115,0x79005f3c1115,0x78005e3b1115,0x6900543a1013,0x62004f391012,0x5c004b391011,0x560047391010,0x4e004138100f,0x3f0035380f0d,0x380030380f0c,0x3b0032390f0c,0x34002d390f0b,0x2c0026390f0a,0x24001f390f09,0x1f001b3a0f08]
  | 18 => #[0x1400113a0f07,0x3a0e06,0xc000a3b0e06,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e02,0x3e0e01,0x42003b490f0a,0x5b004c4e0e0f,0x60004f4f0e10,0x7e0056540c17,0x7c0051530b17,0x7c0051520b17,0x79004c510a17,0x74004b500a16,0x74004b4f0a16,0x70004a4f0a15,0x6d00454e0915,0x6d00454d0915,0x6900454c0914,0x6400444b0913,0x6400444a0913,0x6000424a0912,0x5d003e490812,0x59003d490811,0x59003d480811,0x55003b480810,0x55003b470810,0x51003a46080f,0x4c003846080e,0x4a003445070e,0x46003345070d,0x46003344070d,0x41003144070c,0x3d002f43070b,0x38002d43070a,0x38002d42070a,0x34002a420709,0x2f0027420708,0x2e0025410608,0x290022410607,0x1f001b400605,0x1d0018400405,0x21001a400406,0x26001c400407,0x2a001e400408,0x270019400308,0x2b001a410309,0x2f001a41030a,0x32001b42030b,0x36001b42030c,0x36001b43030c,0x39001b43030d,0x3c001b44030e,0x37001344020e,0x39001344020f,0x39001345020f,0x3c0013450210,0x3c0013460210,0x3e0013460211,0x3e0013470211,0x410013470212,0x340009470112]
  | 19 => #[0x340009480112,0x350009480113,0x350009490113,0x3700094a0114,0x3800094b0115,0x3800094c0115,0x4c0015,0x4d0015,0x4d0016,0x4e0016,0x520017,0x530017,0x530016,0x390009530116,0x380009530115,0x370009520114,0x450013520214,0x410013510212,0x3e0013500211,0xe000d410502,0x3c0603,0x390707,0xb000537070a,0x12000a36070b,0x17000e36080b,0x21001736080c,0x25001935080d,0x2d001f35080e,0x34002435080f,0x3b0028350810,0x3e002c350910,0x44002f350911,0x4a0033350912,0x4f0035350913,0x550038350914,0x58003c350a14,0x5a003e360a14,0x5f0040360a15,0x610041370a15,0x660043370a16,0x680044380a16,0x74004d3b0b17,0x76004e3c0b17,0x77004f3d0b17,0x7c00543e0c17,0x7d00553f0c17,0x7e0056400c17,0x7a0055400c16,0x7a0055410c16,0x7c0059420d16,0x770057420d15,0x770057430d15,0x720055440d14,0x6e0053440d13,0x6e0053450d13,0x6a0054450e12,0x650051450e11,0x60004f460e10,0x5b004c460e0f,0x560049460e0e,0x510045460e0d,0x520047460f0d,0x4d0043460f0c,0x480040460f0b]
  | 20 => #[0x480040450f0b,0x42003b450f0a,0x3d0037450f09,0x370033450f08,0x32002e440f07,0x2c0029440f06,0x20001f431004,0x120012421002,0x3e1000,0x3a1104,0x391105,0x371107,0x361108,0x6e00562a1417,0x7000592a1517,0x6d00572c1516,0x6900552e1515,0x6400522f1514,0x660054301514,0x5f004f301513,0x610051311513,0x5c004d321512,0x5e004f331512,0x57004a331511,0x59004c341511,0x550048351510,0x50004536150f,0x4c004337160e,0x48004038160d,0x43003c39160c,0x3f00393a160b,0x3b00353b160a,0x33002f3b1609,0x3600323c1609,0x2f002b3c1608,0x2b00283d1607,0x2300213d1606,0x1f001e3e1605,0x600063f1602,0x700063f1702,0x1400133f1703,0x20001e3e1705,0x2800263e1706,0x2f002d3e1707,0x3300303d1708,0x3a00363d1709,0x3700333c1709,0x3e00393c170a,0x42003c3b170b,0x4900423b170c,0x4700403a170c,0x4e00453a170d,0x4b004339170d,0x52004939170e,0x57004c38170f,0x5b004f371710,0x59004e361710,0x600053361711,0x5e0051351711,0x650056351712,0x630054341712,0x680058331713,0x6d005b321714,0x6b0059311714]
  | 21 => #[0x70005d301715,0x6e005b2f1715,0x74005e2e1716,0x72005d2d1716,0x73005c291717,0x71005a281717,0x690055281716,0x6b0057291716,0x640051291715,0x290027431605,0x2f002d441606,0x3c0038451608,0x48004346160a,0x4e004747160b,0x53004b47150c,0x59004f47150d,0x5e005447150e,0x64005847150f,0x64005848150f,0x69005c481510,0x69005c471510,0x6f0060471511,0x750063471512,0x7a0067471513,0x80006a461514,0x85006d461515,0x85006d451515,0x8a006e441416,0x8a006e431416,0x8e00703f1417,0x8d006f3e1417,0x8b006e3d1417,0x89006b3d1317,0x88006a3c1317,0x8100663b1316,0x7f00653a1316,0x7a00623a1315,0x780060391315,0x77005f381315,0x71005c381314,0x6b0058381313,0x670054371213,0x610050371212,0x5b004c371211,0x550047371210,0x520045361210,0x4e004237120f,0x47003d37120e,0x40003837120d,0x3f003637110d,0x38003037110c,0x30002937110b,0x2b002538110a,0x22001d381109,0x1c0019391108,0xe000b391107,0x3b1004,0x3c1002,0x5a00494e0d0f,0x710046500916,0x7100464f0916,0x66003f4c0814,0x62003e4b0813,0x62003e4a0813]
  | 22 => #[0x5d003e4a0812,0x520037480710,0x520037470710,0x4e003546070f,0x4a003446070e,0x3b002b43060b,0x37002943060a,0x37002942060a,0x320027420609,0x1e001a400505,0x1b0015400305,0x1f0017400306,0x230018400307,0x2e001342020b,0x31001342020c,0x31001343020c,0x34001343020d,0x310009450110,0x310009460110,0x330009460111,0x330009470111,0x4a0014,0x4b0015,0x3a0009520117,0x3a0009530117,0x470013530215,0x49001c510312,0x46001b500311,0xf000e410602,0x80008400601,0x3c0703,0x11000a37080a,0x28001d35090d,0x30002335090e,0x37002735090f,0x4d0036350a12,0x520039350a13,0x640045370b15,0x690048370b16,0x6b0049380b16,0x8000593f0d17,0x81005a400d17,0x7c0059400d16,0x7c0059410d16,0x740059440e14,0x6f0056440e13,0x6f0056450e13,0x620051460f10,0x5d004e460f0f,0x58004b460f0e,0x3e0038451009,0x380034451008,0x32002f441007,0x2c002a441006,0x3e1100,0x371207,0x361208,0x5b004d341611,0x56004a351610,0x51004736160f,0x47004246150a,0x4d004647150b,0x7e0068461414,0x84006b461415]
  | 23 => #[0x84006b451415,0x8b006c3e1317,0x76005e391215,0x75005d381215,0x6f0059381214,0x690056381213,0x510043361110,0x4d004137110f,0x46003b37110e,0x1b0017391008,0xb0008391007,0x3a1005,0x750047510917,0x6a00404e0815,0x6a00404d0815,0x5e00394a0713,0x5a00384a0712,0x5a0038490712,0x560037490711,0x560037480711,0x47002f45060e,0x43002e45060d,0x43002e44060d,0x3f002d44060c,0x2c0022410508,0x270020410507,0x240012400208,0x270012410209,0x2b001241020a,0x2b000943010d,0x2d000944010e,0x2f000944010f,0x2f000945010f,0x470012,0x480012,0x480013,0x490013,0x490013530216,0x4e001c520314,0x90008400701,0x390807,0x15000f37090a,0x1b001236090b,0x24001a36090c,0x40002f350a10,0x470033350a11,0x5b0040350b14,0x5d0042360b14,0x620044360b15,0x7e00583e0d17,0x7e005c420e16,0x79005b420e15,0x79005b430e15,0x6c0057450f12,0x670054450f11,0x4e004546100c,0x49004146100b,0x49004145100b,0x43003d45100a,0x120012421102,0x3a1204,0x391205,0x630052311613,0x5e004f321612]
  | 24 => #[0x600051331612,0x59004c331611,0x2f002d441506,0x3b0038451508,0x730062471412,0x790065471413,0x7e00623a1216,0x78005f3a1215,0x60004e371112,0x59004a371111,0x530045371110,0x2e002837100b,0x2a002438100a,0x20001b381009,0x3c0f02,0x3d0f01,0x3e0f00,0x5800474e0c0f,0x720041510817,0x6e0040500816,0x6e00404f0816,0x66003a4d0715,0x6200394c0714,0x5e00394b0713,0x4f0031480610,0x4f0031470610,0x4b003046060f,0x47002f46060e,0x39002743050b,0x34002643050a,0x34002642050a,0x300024420509,0x190010400205,0x1d0011400206,0x200012400207,0x24000941010a,0x26000942010b,0x29000942010c,0x29000943010c,0x45000f,0x450010,0x460010,0x460011,0x470011,0x4b0013520217,0x4b0013530217,0x53001c530316,0x51001c530315,0x4f0024510412,0x4b0024500411,0xf000f410702,0x3c0803,0x390907,0x2b0020350a0d,0x330026350a0e,0x3a002b350a0f,0x4f003a350b12,0x55003d350b13,0x660049370c15,0x6c004c370c16,0x6d004d380c16,0x82005d3f0e17,0x83005e400e17,0x7e005c400e16]
  | 25 => #[0x7e005c410e16,0x76005c440f14,0x710059440f13,0x710059450f13,0x5e005046100f,0x59004c46100e,0x54004946100d,0x330030441107,0x2d002a441106,0x20001f431104,0x3e1200,0x6b00572e1615,0x6600542f1614,0x680056301614,0x610051301613,0x2300213d1706,0x290027431505,0x68005a471410,0x68005a481410,0x6e005e471411,0x88006c431316,0x8800683d1217,0x8600673c1217,0x7f00643b1216,0x6d0057381114,0x670053381113,0x660052371113,0x45003a37100e,0x3e003437100d,0x36002e37100c,0x3a0f05,0x3b0f04,0x5700444e0b0f,0x6e003a510717,0x6a003a500716,0x6a003a4f0716,0x66003a4e0715,0x6200334d0615,0x5f00334c0614,0x5b00324b0613,0x5b00324a0613,0x5700324a0612,0x570032490612,0x53002b490512,0x50002b490511,0x50002b480511,0x4c002b480510,0x4c002b470510,0x48002a46050f,0x44002a46050e,0x44002a45050e,0x41002945050d,0x41002944050d,0x3a002244040c,0x36002243040b,0x32002143040a,0x32002142040a,0x2e0020420409,0x2a001e420408,0x270019410308,0x230018410307,0x150009400105,0x190009400106,0x1c0009400107]
  | 26 => #[0x1f0009400108,0x210009410109,0x410009,0x41000a,0x42000b,0x42000c,0x43000c,0x43000d,0x44000e,0x44000f,0x3900094e0116,0x56001c530317,0x580024520415,0x550024520414,0x50002b500511,0x90009400801,0x190012370a0a,0x1e0016360a0b,0x27001d360a0c,0x430032350b10,0x490036350b11,0x5d0044350c14,0x5f0045360c14,0x650048360c15,0x81005c3e0e17,0x7b005e430f15,0x680056451011,0x630053461010,0x44003e45110a,0x3f0039451109,0x390035451108,0x371307,0x361308,0x680053281616,0x690055291616,0x62004f291615,0xb000b401501,0x3b0037451408,0x47004146140a,0x4c004547140b,0x52004a47140c,0x58004e47140d,0x5d005247140e,0x63005647140f,0x63005648140f,0x720060471312,0x770063471313,0x7d0066461314,0x820069461315,0x820069451315,0x88006c441316,0x8900693e1217,0x8400643c1117,0x7d00613b1116,0x7c00603a1116,0x76005d3a1115,0x75005b391115,0x73005a381115,0x64004f371013,0x5e004c371012,0x580048371011,0x520043371010,0x4f0041361010,0x4b003f37100f]
  | 27 => #[0x3c0032370f0d,0x35002c370f0c,0x2d0026370f0b,0x280022380f0a,0x1f001a380f09,0x190015390f08,0x80005390f07,0x3a0e05,0x3b0e04,0x3c0e02,0x3d0e01,0x3e0e00,0x3f0d00,0x400d00,0xa0009400c01,0xa0009410c01,0x110011410c02,0x110011420c02,0x180017420c03,0x1e001c430c04,0x240022440c05,0x2a0027450c06,0x2f002b460c07,0x34002e460b08,0x34002e470b08,0x390032470b09,0x390032480b09,0x3e0036480b0a,0x3e0036490b0a,0x430039490b0b,0x4300394a0b0b,0x48003c4a0b0c,0x48003c4b0b0c,0x4d003f4b0b0d,0x4d003f4c0b0d,0x50003f4c0a0e,0x50003f4d0a0e,0x5500414d0a0f,0x5900434e0a10,0x5900434f0a10,0x5e00454f0a11,0x5e0045500a11,0x620047500a12,0x620047510a12,0x640044510913,0x640044520913,0x690045520914,0x690045530914,0x6d0045530915,0x6d0045540915,0x6e0040540816,0x720041550817,0x6e003a550717,0x6e003a540717,0x690033530617,0x690033520617,0x660033520616,0x660033510616,0x620033500615,0x5e002c500515,0x5e002c4f0515,0x5a002c4e0514,0x5a002c4d0514,0x57002c4d0513]
  | 28 => #[0x57002c4c0513,0x53002b4c0512,0x4f00244b0412,0x4b00244a0411,0x480023490410,0x44002348040f,0x41002347040e,0x3c001b47030e,0x39001b46030d,0x36001b46030c,0x36001b45030c,0x32001b45030b,0x32001b44030b,0x2f001a44030a,0x2b001a430309,0x270019430308,0x240012420208,0x200012420207,0x1d0011420206,0x1d0011410206,0x190010410205,0x15000f410204,0x15000f400204,0x10000d400203,0xa0007400102,0x60005400101,0x400100,0x3f0100,0x3f0101,0x3f0102,0x3f0002,0x3f0003,0x3f0004,0x3f0005,0x3f0006,0x3f0007,0x3f0008,0x3f0009,0x3800094a0115,0x4900134b0216,0x4900134c0216,0x4b00134c0217,0x4b00134d0217,0x4b00134e0217,0x56001c4e0317,0x56001c4f0317,0x56001c500317,0x5e0024510417,0x5b0024510416,0x5e002c510515,0x5a002c510514,0x57002c510513,0x57002c500513,0x570032500612,0x5300324f0611,0x4f00314f0610,0x4f00314e0610,0x4b00304e060f,0x4b00304d060f,0x47002f4d060e,0x4a00344d070e,0x4600334c070d,0x4100314b070c,0x3d002f4a070b]
  | 29 => #[0x38002d49070a,0x34002a480709,0x310029470808,0x2c0026460807,0x260022460806,0x260022450806,0x21001e450805,0x21001e440805,0x1c001a440804,0x1c001a430804,0x160015430803,0x10000f420802,0x10000f420902,0x90009410901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0901,0x3d0902,0x3c0902,0x3b0a03,0x3b0a04,0x3a0a04,0x3a0a05,0x390a05,0x390a06,0x380a06,0x380a07,0x380a08,0x370a08,0x70003370a09,0x360a09,0x14000e360b0a,0x1b0013350b0b,0x25001c350b0c,0x200018340b0c,0x2a001f340b0d,0x320026340b0e,0x2f0023330b0e,0x360028330b0f,0x400031330c10,0x470035330c11,0x4d0039330c12,0x53003d330c13,0x5c0044330d14,0x620047330d15,0x640049340d15,0x69004c340d16,0x6b004d350d16,0x750054360e17,0x760055370e17,0x780056380e17,0x790057390e17,0x7f005d3b0f17,0x80005e3c0f17,0x81005f3d0f17,0x7c005d3d0f16,0x7e005e3e0f16,0x7f005f3f0f16,0x7a005d3f0f15,0x7d0061401015,0x7d0061411015,0x78005e411014]
  | 30 => #[0x73005c421013,0x6e0059431012,0x650055441110,0x5f005244110f,0x5a004e44110e,0x55004a44110d,0x4f004644110c,0x4a004244110b,0x3f003a441209,0x3a0035441208,0x340030431207,0x2e002b431206,0x270025431205,0x270025421205,0x21001f421204,0x1a0019421203,0x3f1300,0x3e1301,0x3d1301,0x3d1302,0x3c1302,0x3c1303,0x3b1304,0x3a1305,0x391306,0x381306,0x1c001734140a,0x28002234140b,0x23001e33140b,0x2e002733140c,0x2a002432140c,0x34002c32140d,0x31002931140d,0x3a003131140e,0x37002e30140e,0x3f003530140f,0x3d00322f140f,0x4500392f1410,0x5d004b2b1514,0x5b00492a1514,0x62004f2a1515,0x60004d291515,0x6f0058281617,0x71005a291617,0x6d00582b1616,0x3800333a170a,0x30002c3a1709,0x2c00283b1708,0x2700253c1707,0x76005e2c1617,0x74005d2b1617,0x72005b2a1617,0x30002933150c,0x25001f33150b,0x2a002434150b,0x1e001934150a,0x23001e35150a,0x150011351509,0x1c0018361509,0x80005361508,0x140011371508,0x371507,0x381506,0x391506]
  | 31 => #[0xb000b411401,0x130013411402,0x130013421402,0x1a001a421403,0x210020431404,0x280026441405,0x2f002c451406,0x350032451407,0x57004d49130d,0x5c005149130e,0x62005549130f,0x670059491310,0x6d005c491311,0x7b0064481214,0x810066481215,0x810066471215,0x860069471216,0x860069461216,0x8c006b461217,0x8a0068431117,0x8a0068421117,0x8a0068411117,0x8a0068401117,0x8000613e1016,0x7e00603d1016,0x79005e3d1015,0x77005c3c1015,0x76005b3b1015,0x7000583b1014,0x6f00573a1014,0x60004c390f12,0x5a0049390f11,0x540045390f10,0x4c003f380f0f,0x46003a380f0e,0x3d0033380e0d,0x37002e380e0c,0x3a0031390e0c,0x33002b390e0b,0x2b0025390e0a,0x22001d390e09,0x1e001a3a0e08,0x12000f3a0e07,0x3b0d05,0x3c0d04,0x3c0d03,0x3d0d02,0x3e0d01,0x5500414e0a0f,0x690033510617,0x660033500616,0x6600334f0616,0x5e002c4e0515,0x5e002c4d0515,0x5a002c4c0514,0x57002c4b0513,0x57002c4a0513,0x53002b4a0512,0x4f0024490412,0x4b0024490411,0x4b0024480411,0x480023480410,0x480023470410,0x44002346040f]
  | 32 => #[0x41002346040e,0x3c001b45030e,0x39001b45030d,0x39001b44030d,0x36001b44030c,0x32001b43030b,0x2f001a43030a,0x2f001a42030a,0x2b001a420309,0x240012410208,0x200012410207,0x400005,0x400006,0x400007,0x400008,0x3800094d0115,0x3900094d0116,0x4900134d0216,0x4900134e0216,0x56001c520317,0x5e0024530417,0x5b0024530416,0x580024530415,0x5e002c530515,0x5e002c520515,0x5a002c520514,0x53002b510512,0x530032500611,0x10000f410902,0x90009400901,0x3c0a03,0x390a07,0x1c0015370b0a,0x200019360b0b,0x2a0020360b0c,0x2e0023350b0d,0x350029350b0e,0x3c002e350b0f,0x450035350c10,0x4c0039350c11,0x52003d350c12,0x570041350c13,0x600047350d14,0x620049360d14,0x67004b360d15,0x69004d370d15,0x6e004f370d16,0x700050380d16,0x8300603e0f17,0x8400613f0f17,0x860062400f17,0x810060400f16,0x810060410f16,0x810060420f16,0x7b005e420f15,0x7d0061431015,0x78005e441014,0x73005c441013,0x73005c451013,0x6e0059451012,0x650055461110,0x5f005246110f,0x5a004e46110e,0x55004a46110d]
  | 33 => #[0x4f004646110c,0x4a004246110b,0x4a004245110b,0x3f003a451209,0x3a0035451208,0x340030441207,0x2e002b441206,0x21001f431204,0x130012421202,0x3e1300,0x3a1304,0x391305,0x6f00592c1616,0x3b00363b170a,0x3400303b1709,0x30002c3c1708,0x2c00293d1707,0x280026431405,0x2f002c441406,0x57004d47130d,0x5c005147130e,0x62005547130f,0x62005548130f,0x670059481310,0x670059471310,0x6d005c471311,0x7b0064461214,0x810066461215,0x810066451215,0x860069441216,0x860069431216,0x8700663e1117,0x8600653d1117,0x7a005d3a1016,0x74005a3a1015,0x730059391015,0x710057381015,0x6b0054381014,0x660051381013,0x5c0049370f12,0x560045370f11,0x500041370f10,0x4e003f360f10,0x4a003d370f0f,0x430038370f0e,0x3b0030370e0d,0x33002b370e0c,0x2b0024370e0b,0x270021380e0a,0x1d0018380e09,0x180014390e08,0x10000390e07,0x3b0d04,0x3c0d02,0x3d0d01,0x3e0d00,0x3f0c00,0x400c00,0x90009400b01,0x90009410b01,0x110010410b02,0x110010420b02,0x170016420b03,0x1e001c420b04]
  | 34 => #[0x1e001c430b04,0x230021430b05,0x230021440b05,0x290026440b06,0x290026450b06,0x2f002a450b07,0x33002d460a08,0x380030470a09,0x3d0034480a0a,0x420037490a0b,0x47003a4a0a0c,0x4b003d4a0a0d,0x4b003d4b0a0d,0x4e003c4b090e,0x4e003c4c090e,0x53003e4c090f,0x53003e4d090f,0x57003f4d0910,0x57003f4e0910,0x5c00414e0911,0x5c00414f0911,0x6000424f0912,0x5d003e500812,0x62003e500813,0x62003e510813,0x66003f510814,0x6a0040520815,0x66003a520715,0x6a003a530716,0x64002c510517,0x64002c500517,0x61002c500516,0x61002c4f0516,0x61002c4e0516,0x5800244e0415,0x5800244d0415,0x5800244c0415,0x5500244c0414,0x5500244b0414,0x5200244b0413,0x5200244a0413,0x4c001c4a0313,0x49001c4a0312,0x49001c490312,0x46001b480311,0x43001b480310,0x43001b470310,0x40001b46030f,0x3c001b46030e,0x37001345020e,0x34001345020d,0x34001344020d,0x31001344020c,0x2e001343020b,0x2b001243020a,0x2b001242020a,0x210009420109,0x1f0009420108,0x1f0009410108,0x1c0009410107,0x190009410106,0x120009400104,0x400003,0x400002]
  | 35 => #[0x400001,0x400000,0x3f0000,0x3f0001,0x430013460213,0x430013470213,0x450013470214,0x450013480214,0x470013480215,0x470013490215,0x51001c490315,0x51001c4a0315,0x53001c4a0316,0x53001c4b0316,0x53001c4c0316,0x56001c4c0317,0x56001c4d0317,0x5e00244e0417,0x5e00244f0417,0x5e0024500417,0x61002c510516,0x620033510615,0x5f0033500614,0x5b0032500613,0x5e00394f0713,0x5a00384f0712,0x5600374e0711,0x5200374e0710,0x5200374d0710,0x4e00354d070f,0x4a00344c070e,0x4c00384c080e,0x4800364b080d,0x4300344a080c,0x3f00324a080b,0x3f003249080b,0x3a002f49080a,0x3a002f48080a,0x35002d480809,0x37002f470909,0x32002b470908,0x32002b460908,0x2d0027460907,0x270023450906,0x22001f440905,0x1c001a430904,0x160015420903,0x100010420a02,0x100010410a02,0x90009410a01,0x90009400a01,0x400a00,0x3f0a00,0x3e0a00,0x3e0a01,0x3d0a01,0x3d0a02,0x3c0a02,0x3b0b03,0x3b0b04,0x3a0b04,0x3a0b05,0x390b05,0x390b06]
  | 36 => #[0x380b06,0x380b07,0x370b08,0x360b09,0x180011360c0a,0xf0009350c0a,0x1e0016350c0b,0x23001b340c0c,0x2c0022340c0d,0x310025330c0e,0x39002b330c0f,0x420033330d10,0x470036320d11,0x4d003b320d12,0x54003f320d13,0x560040330d13,0x5e0047330e14,0x64004b330e15,0x66004c340e15,0x6c004f340e16,0x6d0050350e16,0x730053350e17,0x770058360f17,0x790059370f17,0x7a005a380f17,0x7c005b390f17,0x7d005c3a0f17,0x8100603b1017,0x8200613c1017,0x8400623d1017,0x8100623f1016,0x7c00603f1015,0x7a0061411114,0x74005e421113,0x6f005b421112,0x6f005b431112,0x6a0058431111,0x650055431110,0x61005344120f,0x5b005044120e,0x56004c44120d,0x50004844120c,0x4b004344120b,0x45003f44120a,0x3a0035431208,0x280026431305,0x280026421305,0x210020421304,0x1a0019421303,0x130012411302,0xb000a411301,0xb000a401301,0x401300,0x3b1303,0x3b1404,0x3a1404,0x3a1405,0x391405,0x391406,0x381406,0x371407,0x12000f371408,0x10000361408,0x1b0017361409]
  | 37 => #[0x13000f351409,0x22001d35140a,0x3e00342f150f,0x47003b2f1510,0x4400392e1510,0x4c003f2e1511,0x4a003d2d1511,0x5200432d1512,0x4f00412c1512,0x5700472c1513,0x5500452b1513,0x5d004d2e1613,0x540048311611,0x4f0044321610,0x530048331710,0x4e004434170f,0x49004035170e,0x4b004236170e,0x44003c36170d,0x3f003837170c,0x42003b38170c,0x3a003438170b,0x3d003739170b,0x35003039170a,0x660056321713,0x6d005a2e1715,0x70005b2d1616,0x41003730150f,0x38003030150e,0x3b003331150e,0x32002b31150d,0x36002e32150d,0x2c002532150c,0x3b1403,0x3c1402,0x3d1402,0x3d1401,0x3e1401,0x3e1400,0x3f1400,0x401400,0xb000b401401,0x210020421404,0x340031451307,0x3a0036451308,0x40003b451309,0x40003b461309,0x46004046130a,0x4b004446130b,0x4b004447130b,0x51004947130c,0x660057471210,0x6b005a471211,0x71005e471212,0x760061471213,0x840066441116,0x840066431116,0x8600643f1017,0x8500633e1017,0x7b005e3b1016,0x7200573a0f15,0x710056390f15,0x6f0054380f15,0x690051380f14]
  | 38 => #[0x64004e380f13,0x62004d370f13,0x5a0047370e12,0x540043370e11,0x4c003d360e10,0x450038360e0f,0x3f0033360e0e,0x290022370d0b,0x25001f380d0a,0x1b0016380d09,0x160012390d08,0x390d07,0x3a0d06,0x3a0d05,0x3b0c05,0x3b0c04,0x3c0c04,0x3c0c03,0x3c0c02,0x3d0c02,0x3d0c01,0x3e0c01,0x3e0c00,0x3f0b00,0x400b00,0x170016420a03,0x1d001b420a04,0x1d001b430a04,0x230020430a05,0x230020440a05,0x280025440a06,0x280025450a06,0x2e0029450a07,0x3c003248090a,0x40003549090b,0x4500374a090c,0x4a003a4a090d,0x4c00384b080e,0x51003a4c080f,0x51003a4d080f,0x55003b4d0810,0x55003b4e0810,0x59003d4e0811,0x59003d4f0811,0x5a0038500712,0x5e0039500713,0x5e0039510713,0x620039510714,0x620033520615,0x660033530616,0x64002c530517,0x64002c520517,0x5b0024500416,0x5b00244f0416,0x53001c4f0316,0x53001c4e0316,0x51001c4e0315,0x51001c4d0315,0x51001c4c0315,0x4e001c4c0314,0x4e001c4b0314,0x4c001c4b0313,0x4300134a0213,0x4100134a0212]
  | 39 => #[0x410013490212,0x3e0013480211,0x3c0013480210,0x3c0013470210,0x2f000946010f,0x2d000946010e,0x2d000945010e,0x2b000945010d,0x2b000944010d,0x29000944010c,0x26000943010b,0x24000943010a,0x42000a,0x420009,0x420008,0x410008,0x410007,0x410006,0x400004,0x210009400109,0x49001c450312,0x49001c460312,0x4c001c460313,0x4c001c470313,0x4e001c470314,0x4e001c480314,0x51001c480315,0x580024490415,0x5800244a0415,0x5b00244a0416,0x5b00244b0416,0x5b00244c0416,0x5e00244c0417,0x5e00244d0417,0x64002c4d0517,0x64002c4e0517,0x64002c4f0517,0x690033500617,0x66003a510715,0x620039500714,0x62003e4f0813,0x5d003e4f0812,0x4a003a4b090d,0x4000354a090b,0x3c003249090a,0x380030480a09,0x33002d470a08,0x2e0029460a07,0x3e0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3c0b02,0x3b0c03,0x3a0c04,0x3a0c05,0x390c05,0x390c06,0x380c06,0x380c07,0x370c08,0x360c09,0x1a0014360d0a,0x13000d350d0a]
  | 40 => #[0x200019350d0b,0x26001d340d0c,0x2f0025340d0d,0x330028330d0e,0x3b002e330d0f,0x440036330e10,0x490039320e11,0x50003d320e12,0x560042320e13,0x580043330e13,0x66004e330f15,0x68004f340f15,0x6e0052340f16,0x700054350f16,0x760056350f17,0x79005b361017,0x7b005c371017,0x7c005d381017,0x7e005e391017,0x7f005f3a1017,0x8300653f1116,0x7e00633f1115,0x7f0064401115,0x7f0064411115,0x760061421213,0x71005e421212,0x71005e431212,0x6b005a431211,0x660057431210,0x660057441210,0x51004944130c,0x4b004444130b,0x46004044130a,0x40003b441309,0x3a0036441308,0x3a0036431308,0x340031431307,0x2e002c431306,0x6400532d1714,0x6600542e1714,0x5e004f2e1713,0x6000512f1713,0x5b004d301712,0x5d004f311712,0x560049311711,0x58004b321711,0x510045321710,0x660056331613,0x640054321613,0x6b0059321614,0x690057311614,0x6f005b301615,0x6d00592f1615,0x72005c2e1616,0x130012421302,0x210020431304,0x280026441305,0x2e002c441306,0x45003f46120a,0x4b004346120b,0x4b004347120b,0x50004847120c,0x56004c47120d,0x5b005047120e]
  | 41 => #[0x61005347120f,0x6f005b471112,0x74005e471113,0x7a0061461114,0x7f0064461115,0x7f0064451115,0x830063431016,0x880065431017,0x880065421017,0x880065411017,0x880065401017,0x79005b3b0f16,0x78005a3a0f16,0x7000543a0e15,0x6e0053390e15,0x6d0051380e15,0x67004f380e14,0x62004b380e13,0x60004a370e13,0x520040370d11,0x4a003a360d10,0x430036360d0f,0x3d0031360d0e,0x39002e370d0d,0x320029370d0c,0x280020370c0b,0x23001d380c0a,0x190014380c09,0x14000f390c08,0x390c07,0x3a0c06,0x3b0b05,0x3c0b04,0x3c0b03,0x1c001a420904,0x22001f430905,0x270023440906,0x2c0026450807,0x310029460808,0x35002d470809,0x4100314a070c,0x4600334a070d,0x4600334b070d,0x4a00344b070e,0x4e00354c070f,0x5600374f0711,0x5700324f0612,0x5b0032510613,0x5f0033510614,0x61002c520516,0x61002c530516,0x5e0024520417,0x53001c500316,0x4900134f0216,0x4700134e0215,0x4700134d0215,0x4700134c0215,0x4500134c0214,0x3700094b0114,0x3500094b0113,0x3500094a0113,0x3400094a0112,0x340009490112,0x330009480111]
  | 42 => #[0x310009480110,0x310009470110,0x470010,0x46000f,0x46000e,0x45000e,0x45000d,0x44000d,0x44000c,0x43000b,0x43000a,0x40001b42030f,0x40001b43030f,0x43001b430310,0x43001b440310,0x46001b440311,0x4f0024450412,0x4f0024460412,0x520024460413,0x520024470413,0x550024470414,0x550024480414,0x5e002c480515,0x5e002c490515,0x5e002c4a0515,0x61002c4a0516,0x61002c4b0516,0x61002c4c0516,0x64002c4c0517,0x6900334d0617,0x6900334e0617,0x6900334f0617,0x6e003a4f0717,0x6e003a500717,0x6a0040510815,0x66003f500814,0x640044500913,0x6400444f0913,0x4200374a0a0b,0x3d0034490a0a,0x2f002a460b07,0x3b0d03,0x3a0d04,0x390d05,0x390d06,0x380d06,0x380d07,0x370d08,0x70003360d09,0x1d0017360e0a,0x160010350e0a,0x22001b350e0b,0x280020340e0c,0x310027340e0d,0x36002b330e0e,0x3d0031330e0f,0x4b003b320f11,0x520040320f12,0x580044320f13,0x5a0046330f13,0x60004a330f14,0x690051331015,0x6a0052341015,0x700055341016]
  | 43 => #[0x720057351016,0x78005a351017,0x7e0060381117,0x800061391117,0x8100623a1117,0x8300633b1117,0x8500683f1216,0x7f00653f1215,0x810066401215,0x810066411215,0x7b0064411214,0x6d005c431311,0x670059431310,0x670059441310,0x62005544130f,0x5c005144130e,0x57004d44130d,0x41003c441409,0x3b0037441408,0x3b0037431408,0x350032431407,0x2f002c431406,0x280026421405,0x6700552b1715,0x6900562c1715,0x51004839160e,0x55004b38160f,0x5a004e371610,0x58004c361610,0x5f0051361611,0x5d004f351611,0x630054351612,0x610053341612,0x270025441205,0x340030451207,0x3f003a461209,0x55004a47110d,0x5a004e47110e,0x5f005247110f,0x650055471110,0x6a0058471111,0x73005c471013,0x78005e461014,0x7d0061461015,0x7d0061451015,0x830063441016,0x860062420f17,0x860062410f17,0x7700573b0e16,0x7500563a0e16,0x6c004f390d15,0x6b004e380d15,0x65004b380d14,0x600049380d13,0x5e0047370d13,0x580044370d12,0x50003d370c11,0x480037360c10,0x410033360c0f,0x3b002e360c0e,0x37002c370c0d,0x300026370c0c,0x25001d370b0b,0x21001a380b0a]
  | 44 => #[0x160011380b09,0x11000d390b08,0x390b07,0x3a0b06,0x3b0a05,0x3c0a04,0x10000f410802,0x160015420803,0x2f0027460708,0x34002a470709,0x38002d48070a,0x3d002f49070b,0x43002e4b060d,0x43002e4c060d,0x47002f4c060e,0x57002c520513,0x5a002c530514,0x580024540415,0x5b0024540416,0x53001c540316,0x56001c550317,0x56001c540317,0x4b0013540217,0x390009520116,0x380009500115,0x3800094f0115,0x3700094e0114,0x4e0014,0x4d0014,0x4d0013,0x4c0013,0x4c0012,0x4b0012,0x4a0011,0x490010,0x48000f,0x47000e,0x46000d,0x46000c,0x45000c,0x45000b,0x44000b,0x44000a,0x430009,0x430008,0x420007,0x420006,0x410005,0x120009410104,0xe0009400103,0x3f0203,0xa00063f0204,0x3a002241040c,0x3d002341040d,0x3d002342040d,0x41002342040e,0x44002342040f,0x44002343040f,0x480023430410,0x4c002b440510,0x50002b440511,0x50002b450511,0x53002b450512,0x53002b460512]
  | 45 => #[0x57002c460513,0x57002c470513,0x5a002c470514,0x5a002c480514,0x620033490615,0x6200334a0615,0x6600334b0616,0x6600334c0616,0x6a003a4c0716,0x6e003a4c0717,0x6e003a4d0717,0x6e003a4e0717,0x720041500817,0x6d0045520915,0x6d0045510915,0x690045510914,0x6b0049510a14,0x670048500a13,0x2a0027460c06,0x240022450c05,0x1e001c440c04,0x180017430c03,0x3b0e03,0x3a0e04,0x390e05,0x390e06,0x380e06,0x380e07,0xf000b380e08,0x370e08,0x160011370e09,0xc0008360e09,0x24001e350f0b,0x2e0026350f0c,0x2a0022340f0c,0x330029340f0d,0x3b0030340f0e,0x38002d330f0e,0x3f0033330f0f,0x460038330f10,0x4f0040331011,0x560044331012,0x5c0049331013,0x62004d331014,0x6c0055341115,0x720058341116,0x74005a351116,0x7c005e361117,0x7d005f371117,0x820064391217,0x8300653a1217,0x8500663b1217,0x820069401315,0x820069411315,0x7d0066411314,0x770063421313,0x720060431312,0x63005644140f,0x5d005244140e,0x58004e44140d,0x52004a44140c,0x4c004544140b,0x47004144140a,0x3c1503]
  | 46 => #[0x90006381507,0x6f005a2b1716,0x6b00582d1715,0x55004a341710,0x50004635170f,0x46003f37170d,0x3600323e1608,0x3c00383e1609,0x43003e3e160a,0x40003b3d160a,0x4700403d160b,0x4b00433c160c,0x5100493c160d,0x4f00473b160d,0x55004c3b160e,0x59004f3a160f,0x5e0052391610,0x5c0050381610,0x620055381611,0x670058371612,0x650056361612,0x6c005b361613,0x6a0059351613,0x6f005c341614,0x6d005a331614,0x74005f331615,0x72005d321615,0x70005c311615,0x770060311616,0x75005f301616,0x74005e2f1616,0x7a00622f1617,0x7900612e1617,0x75005d2d1517,0x74005c2c1517,0x72005a2b1517,0x2e002b451206,0x330030451107,0x390035461108,0x3f0039461109,0x3f0039471109,0x44003e47110a,0x4a004248110b,0x4f004648110c,0x55004a48110d,0x55004a49110d,0x5a004e49110e,0x5e005049100f,0x630053491010,0x680056491011,0x6e0059491012,0x73005c491013,0x78005e491014,0x76005c480f14,0x7b005e480f15,0x7b005e470f15,0x810060470f16,0x810060460f16,0x860062460f17,0x83005e450e17,0x83005e440e17,0x83005e430e17,0x83005e420e17,0x83005e410e17]
  | 47 => #[0x7300543d0d15,0x7100533c0d15,0x6f004f3c0c15,0x6d004e3b0c15,0x68004c3b0c14,0x66004b3a0c14,0x6100483a0c13,0x5a0044390c12,0x540041390c11,0x52003e390b11,0x4d003b390b10,0x450035380b0f,0x3e0031380b0e,0x38002c380b0d,0x310027380b0c,0x35002a390b0c,0x2c0023390a0b,0x24001d390a0a,0x1b0015390a09,0x1700123a0a08,0x600033a0a07,0x3a0a06,0x3b0a06,0x3b0905,0x3c0904,0x3c0903,0x390009500116,0x3900094f0116,0x3800094e0115,0x3700094c0114,0x4c0014,0x4b0013,0x4a0013,0x4a0012,0x490012,0x490011,0x480011,0x480010,0x3a002243040c,0x3d002343040d,0x41002344040e,0x44002344040f,0x44002345040f,0x480023450410,0x4c002b460510,0x50002b460511,0x50002b470511,0x53002b470512,0x53002b480512,0x57002c480513,0x57002c490513,0x5a002c4a0514,0x6200334b0615,0x6200334c0615,0x6600334d0616,0x6600334e0616,0x6a003a4e0716,0x6e0040530816,0x710046530916,0x22001c370e0a,0x270020360e0b,0x290022360f0b,0x310029360f0c,0x36002d350f0d]
  | 48 => #[0x3e0033350f0e,0x450038350f0f,0x4b003d350f10,0x540044351011,0x5a0048351012,0x60004c351013,0x660050351014,0x680051361014,0x6e0055361015,0x710059371115,0x77005c371116,0x79005d381116,0x860069401216,0x860069411216,0x860069421216,0x810066421215,0x820069431315,0x7d0066441314,0x770063441313,0x770063451313,0x720060451312,0x6d005c451311,0x670059461310,0x62005546130f,0x63005646140f,0x5d005246140e,0x58004e46140d,0x52004a46140c,0x4c004546140b,0x4c004545140b,0x47004145140a,0x41003c451409,0x350032441407,0x70005b2c1716,0x6700562f1714,0x690058301714,0x620053301713,0x640054311713,0x5f0051321712,0x610053331712,0x5a004d331711,0x5c004f341711,0x57004c351710,0x52004836170f,0x4d004437170e,0x49004138170d,0x44003d39170c,0x40003a3a170b,0x32002f3d1608,0x3a00353d1609,0x3d00383c160a,0x42003b3b160b,0x4800413b160c,0x46003f3a160c,0x4d00443a160d,0x4a004239160d,0x44003e46110a,0x4a004247110b,0x4f004647110c,0x5e005047100f,0x5e005048100f,0x630053481010,0x630053471010,0x680056471011]
  | 49 => #[0x6e0059471012,0x76005c460f14,0x7b005e460f15,0x7b005e450f15,0x810060440f16,0x810060430f16,0x860062430f17,0x7500543b0d16,0x7300533a0d16,0x6e00513a0d15,0x6a004c390c15,0x68004a380c15,0x630048380c14,0x5d0045380c13,0x5b0044370c13,0x560041370c12,0x4e003a370b11,0x480037370b10,0x460035360b10,0x420033370b0f,0x3c002e370b0e,0x350029370b0d,0x2e0024370b0c,0x23001b370a0b,0x1f0018380a0a,0x14000e380a09,0xe0009390a08,0x150014420703,0x2e0025460608,0x320027470609,0x37002948060a,0x39002749050b,0x3d00284a050c,0x4100294b050d,0x44002a4c050e,0x520024520413,0x4e001c530314,0x51001c540315,0x490013540216,0x4b0013550217,0x3a0009540117,0x520016,0x500015,0x4f0015,0x26000944010b,0x24000944010a,0x210009430109,0x1f0009430108,0x1c0009420107,0x190009420106,0x150009410105,0xc000a400202,0x2a001d3f0409,0x2e0020400409,0x32002140040a,0x39002740050b,0x3d002841050c,0x41002941050d,0x41002942050d,0x44002a42050e,0x48002a42050f,0x48002a43050f,0x4c002b430510,0x4f0031440610]
  | 50 => #[0x530032440611,0x530032450611,0x570032450612,0x570032460612,0x5b0032460613,0x5b0032470613,0x620039470714,0x620039480714,0x66003a490715,0x66003a4a0715,0x6a003a4b0716,0x6e00404c0816,0x7200414c0817,0x7200414d0817,0x7200414e0817,0x7200414f0817,0x7500474f0917,0x750047500917,0x70004a520a15,0x70004a510a15,0x6e004e510b14,0x69004c500b13,0x2b0027460d06,0x250022450d05,0x1f001d440d04,0x180017430d03,0x390f05,0x390f06,0x380f06,0x380f07,0x11000e380f08,0x370f08,0x180014370f09,0x10000c360f09,0x1f0019360f0a,0x26002035100b,0x2f002835100c,0x2c002434100c,0x34002b34100d,0x3c003234100e,0x39002f33100e,0x41003533100f,0x48003b331010,0x580047331112,0x5e004b331113,0x64004f331114,0x6b0053331115,0x76005c351216,0x7e0061361217,0x7f0062371217,0x810063381217,0x8700693b1317,0x87006b3f1316,0x8100683f1315,0x790065421413,0x730062431412,0x6e005e431411,0x68005a441410,0x47004244150a,0x41003d441509,0x3b0038441508,0x350032431507,0x2f002d431506,0x290027421505]
  | 51 => #[0x220021421504,0xb0009381607,0x1b001a401603,0x1d001c3f1604,0x2400233f1605,0x2c00293f1606,0x3200303f1607,0x70005b321515,0x6f005a311515,0x75005e311516,0x74005d301516,0x72005b2f1516,0x7900602f1517,0x77005e2e1517,0x6700512a1416,0x3b1203,0x270025441105,0x2d002a451106,0x3e0038461009,0x3e0038471009,0x43003d47100a,0x49004148100b,0x4e004548100c,0x54004948100d,0x54004949100d,0x59004c49100e,0x620051490f10,0x670054490f11,0x6c0057490f12,0x710059490f13,0x76005c490f14,0x740059480e14,0x79005b480e15,0x79005b470e15,0x7e005c470e16,0x7e005c460e16,0x83005e460e17,0x81005a440d17,0x81005a430d17,0x81005a420d17,0x81005a410d17,0x7000503d0c15,0x6c004b3c0b15,0x6b004a3b0b15,0x6600483b0b14,0x6400473a0b14,0x5f00453a0b13,0x580041390b12,0x50003b390a11,0x4a0038390a10,0x420032380a0f,0x3c002e380a0e,0x36002a380a0d,0x2f0025380a0c,0x330028390a0c,0x2a002039090b,0x22001a39090a,0x180012390909,0x15000f3a0908,0x3a0907,0x3a0906,0x3b0906,0x3b0805,0x3c0804]
  | 52 => #[0x500016,0x4f0016,0x4e0015,0x24000942010a,0x2e0020410409,0x32002141040a,0x39002742050b,0x3d002842050c,0x3d002843050c,0x41002943050d,0x44002a44050e,0x48002a44050f,0x48002a45050f,0x4c002b450510,0x4f0031460610,0x530032460611,0x530032470611,0x570032470612,0x570032480612,0x5b0032480613,0x5b0032490613,0x6200394a0714,0x66003a4b0715,0x66003a4c0715,0x6a003a4d0716,0x6e00404e0816,0x74004b530a16,0x24001e370f0a,0x2a002436100b,0x33002b36100c,0x38002f35100d,0x3f003535100e,0x46003a35100f,0x4d003f351010,0x5c004a351112,0x62004f351113,0x680052351114,0x6a0054361114,0x700057361115,0x7b0060381216,0x88006c401316,0x88006c411316,0x88006c421316,0x820069421315,0x790065441413,0x790065451413,0x730062451412,0x6e005e451411,0x68005a461410,0x47004245150a,0x41003d451509,0x350032441507,0x1400133f1603,0x2700253e1606,0x2f002c3e1607,0x6d0058301515,0x6b00572f1515,0x70005a2e1516,0x6f00582d1516,0x43003d46100a,0x49004147100b,0x4e004547100c,0x54004947100d,0x59004c47100e]
  | 53 => #[0x620051470f10,0x620051480f10,0x670054470f11,0x6c0057470f12,0x710059470f13,0x740059460e14,0x79005b460e15,0x79005b450e15,0x7e005c440e16,0x7e005c430e16,0x7200503b0c16,0x71004f3a0c16,0x6b004d3a0c15,0x670048390b15,0x650047380b15,0x600044380b14,0x5b0042380b13,0x590040370b13,0x53003d370b12,0x4b0037370a11,0x460034370a10,0x430031360a10,0x400030370a0f,0x39002c370a0e,0x330027370a0d,0x2b0021370a0c,0x20001837090b,0x1c001538090a,0x10000a380909,0x90005390908]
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
  k < 3422 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3392 : ∀ i : Fin 30, validPacked (3392+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3422) : validPacked i := by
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
  have hh := validCert_3392 ⟨i-3392,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨192,32,576,6⟩
def refs0 : Array ℕ := #[0xc000b000a0009000900080008000700070006000500040003000200010000,0x1a001a00190019001800170016001500140013001200110010000f000e000d,0x25002400240024002300220022002100210020001f001e001e001d001c001b,0x29002900290028002800280028002800270027002600260026002600260025,0x2e002d002d002d002c002c002b002b002a002a002a002a0029002900290029,0x380037003700360036003500340033003300320031003100300030002f002f,0x420042004100410040003f003e003d003c003c003b003a0039003900380038,0x4f004e004d004d004c004c004b004a00490048004800470046004500440043,0x580057005600550055005400540053005300520051005100500050004f004f,0x6400640063006200610060005f005e005d005d005c005c005b005b005a0059,0x70006f006f006f006e006e006d006c006b006b006a00690068006700660065,0x76007600760076007500750075007400740073007200720071007100710070,0x7b007a007a007a007a00790078007800780078007800780077007700770077,0x83008200820081008100810080007f007f007e007d007d007c007c007c007c,0x8d008d008c008c008b008a0089008900880088008700870086008500840084,0x9a009900980098009700970096009500940093009200910090008f008e008e,0xa900a800a700a600a500a400a300a200a100a0009f009e009d009c009b009a,0xb600b500b400b400b300b200b100b100b000af00ae00ad00ac00ac00ab00aa,0xbd00bd00bc00bc00bb00bb00ba00b900b900b900b800b800b800b700b700b6,0xc300c200c200c200c100c100c100c000c000c000bf00bf00bf00be00be00bd,0xcc00cb00ca00ca00ca00c900c800c700c700c600c600c600c500c500c400c3,0xd300d200d200d100d100d100d000d000d000cf00cf00cf00ce00cd00cd00cc,0xdb00db00da00da00d900d900d800d800d700d600d500d500d400d400d300d3,0x1000200030004000400e200e100e100e000df00de00de00dd00dc00dc,0xed00ed00ec00eb00ea00e900e900e800e800e700e600e500e400e300000000,0xfd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee,0x10701070106010601050105010401030103010201010101010000ff00fe00fd,0x10b010b010b010b010b010b010b010b010b010b010a010a0109010801080107,0x1110110010f010f010e010e010d010c010b010b010b010b010b010b010b010b,0x11a011901190118011801170116011601160115011501140113011201120111,0x128012801270126012501240123012201210120011f011e011d011c011b011a,0x13201320131013101300130012f012e012d012c012c012b012b012a01290129,0x13c013c013b013a013a01390139013801380137013601350134013401330132,0x14601460145014501440144014301420141014101400140013f013e013d013d,0x15001500150014f014e014d014d014c014c014b014a01490149014801480147,0x158015801580157015701570157015601560155015401540153015301520151,0x15c015b015b015b015b015b015a015a015a015a015a015a0159015901590158,0x165016401630162016101610160015f015f015e015d015d015c015c015c015c,0x1740173017201710170016f016e016d016c016b016a01690168016701660165,0x1320183018201810180017f017e017d017c017b017a01790178017701760175,0x18c018c018b018a018a01890189018801880187018601850184018401330132,0x19601960195019501940194019301920191019101900190018f018f018e018d,0x19c019c019c019c019b019a019a019901990199019801980198019701970196,0x1a401a301a301a201a201a201a101a101a101a0019f019f019e019e019e019d,0x1ab01aa01aa01a901a901a901a801a801a801a701a601a501a501a501a401a4,0x1b401b301b301b201b201b201b101b101b001af01ae01ae01ad01ac01ac01ac,0x1bd01bd01bc01bc01bb01bb01ba01b901b801b701b601b601b501b501b401b4,0xe300e301c601c601c501c401c401c301c201c101c001bf01be01be]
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

def localPhase1 : Phase := ⟨192,32,582,6⟩
def refs1 : Array ℕ := #[0x1ce01cd01cc0009000900080008000700070006000501cb01ca01c901c801c7,0x1d501d501d401d401d301d2001600150014001300120011001001d101d001cf,0x2500240024002401d901d801d801d701d701d6001f001e001e001d001c001b,0x1db01db0029002800280028002800280028002801da01da01da01da00260025,0x2f01dd01dd01dd01dc01dc002b002b002a002a002a002a01db01db01db01db,0x1e3003700370036003601e201e101e001e001df01de003100300030002f002f,0x1e701e701e601e601e5003f003e003d003c003c003b003b01e401e401e301e3,0x4f004e004d004d01ed01ed01ec01eb01ea01e90048004700460045004401e8,0x58005801f301f201f201f101f100530053005201f001f001ef01ef01ee01ee,0x1f801f8006300620061006101f701f601f501f501f4005c005b005b005a0059,0x7001fe01fe01fe01fd01fd01fc006c006b006b006a0069006901fb01fa01f9,0x76007600760076007500750075007400740073007200720071007100710070,0x7b007a007a007a007a007a01ff01ff01ff01ff01ff00780077007700770077,0x83020302030202020202020201007f007f007e007e007e0200020002000200,0x2070207008c008c008b008b0206020602050205020400870086008500840084,0x9a0099020e020e020d020d020c020b0094009300920091020a020902080208,0x21500a800a700a600a500a400a302140213021202110210020f009c009b009a,0xb600b6021c021c021b021a021900b100b000af00ae00ae0218021802170216,0xbd00bd00bc00bc00bb00bb00bb021e021e021e021d021d00b800b700b700b6,0x22302220222022200c100c100c100c000c000c002210221022102200220021f,0xcc00cb02270227022702260225022400c700c600c600c600c500c500c50223,0xd300d200d200d100d100d102290229022902280228022800ce00cd00cd00cc,0x22d00db00da00da00d900d900d800d800d700d7022c022c022b022b022a00d3,0x2320231000200030004000400e200e100e100e000df02300230022f022e022e,0x2360236023500eb00ea00e900e900e800e800e700e600e50234023302320232,0x23d023c023b023a00f900f800f700f600f500f400f300f200f1023902380237,0x23f023f0106010601050105010401030103010201010101010000ff023e023d,0x10b010b010b010b010b010b010b010b010b010b010a010a010a02400240023f,0x1110110010f010f010e010e010d010d02410241024102410241010b010b010b,0x243024201190118011801170116011601160115011501140113011201120111,0x128012801270126012501240123012201210120011f011e0246024502440243,0x24701320131013101300130012f012e012d012c012c012b012b012a01290129,0x13c013c013b013a013a01390139013801380137013601360249024902480247,0x14601460145014501440144014301420141014101400140013f013e013d013d,0x15001500150014f014e014d014d014c014c014b014a01490149014801480147,0x158015801580157015701570157015601560155015401540153015301520151,0x15c015b015b015b015b015b015a015a015a015a015a015a0159015901590158,0x165016401630162016101610160015f015f015e015d015d015c015c015c015c,0x24a0173017201710170016f016e016d016c016b016a01690168016701660165,0x1320183018201810180017f017e017d017c017b017a024f024e024d024c024b,0x18c018c018b018a018a01890189018801880187018601850184018401330132,0x196019601950195019401940193019201910191025302530252025202510250,0x2550255025502550254019a019a019901990199019801980198019701970196,0x1a401a301a301a201a201a201a101a101a101a0019f019f019e019e019e0256,0x1ab01aa01aa01a901a901a901a801a801a801a701a702580258025802570257,0x1b401b301b301b201b201b201b101b101b1025c025b025b025a025901ac01ac,0x1bd01bd01bc01bc01bb01bb01ba01b901b801b8025f025f025e025e025d01b4,0x1c7000000e300e301c601c601c501c401c401c301c302630262026102600260]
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

def localPhase2 : Phase := ⟨192,32,588,6⟩
def refs2 : Array ℕ := #[0x1ce01cd01cc0266026602650265026402640006000501cb01ca01c901c801c7,0x1d501d501d401d401d301d2026c026b026a026902680267001001d101d001cf,0x27302720272027201d901d801d801d701d701d6027102700270026f026e026d,0x1db01db01db027402740274027402740028002801da01da01da01da01da0273,0x27701dd01dd01dd01dc01dc02760276027502750275027501db01db01db01db,0x1e3027c027c027b027b027a027901e001e001df01de01de0278027802770277,0x1e701e701e601e601e502810280027f027e027e027d003b01e401e401e301e3,0x1ee0289028802880287028701ec01eb01ea01e901e902860285028402830282,0x28e005801f301f201f201f101f1028d028d028c028b028b028a01ef01ee01ee,0x1f801f802960295029402940293029201f501f501f401f4029102910290028f,0x7001fe01fe01fe01fd01fd01fc029a0299029902980297029701fb01fa01f9,0x29b007600760076007500750075007400740073007200720071007100710070,0x29e029d029d029d029d029d01ff01ff01ff01ff01ff01ff029c029c029c029c,0x2a202030203020202020202020102a102a102a002a002a0029f020002000200,0x207020702a802a802a702a702a602a6020502050204020402a502a402a302a3,0x2b102b002af020e020d020d020c020b02ae02ad02ac02ab02aa02a902080208,0x21502b902b802b702b602b502b402140213021202110210020f02b302b202b1,0x2be02be021c021c021b021a0219021902bd02bc02bb02bb02ba021802170216,0x21f021f02c102c102c002c000bb021e021e021e021d021d021d02bf02bf02be,0x22302220222022202c302c302c302c202c202c202210221022102200220021f,0x2c702c6022702270227022602250224022402c502c502c502c402c400c50223,0x22a02cb02cb02ca02ca00d102290229022902280228022802c902c802c802c7,0x22d022d02ce02ce02cd02cd02cc00d800d700d7022c022c022b022b022a022a,0x232023102d302d202d102d102d002cf00e100e000df02300230022f022e022e,0x2360236023502d702d602d502d502d402d400e700e600e50234023302320232,0x23d023c023b023a02dd02dc02db02da02d902d800f300f200f1023902380237,0x23f023f02e102e102e002e002df02de0103010201010101010000ff023e023d,0x24102410241010b010b010b010b010b010b010b010a010a010a02400240023f,0x1110110010f010f010e010e010d010d02410241024102410241024102410241,0x2430242024202e402e402e302e202e201160115011501140113011201120111,0x128012801270126012501240123012201210120011f011e0246024502440243,0x247024702e702e702e602e602e5012e012d012c012c012b012b012a01290129,0x13c013c013b013a013a01390139013801380137013601360249024902480247,0x14601460145014501440144014301420141014101400140013f013e013d013d,0x15001500150014f014e014d014d014c014c014b014a01490149014801480147,0x158015801580157015701570157015601560155015401540153015301520151,0x15c015b015b015b015b015b015a015a015a015a015a015a0159015901590158,0x165016401630162016101610160015f015f015e015d015d015c015c015c015c,0x24a02ed02ec02eb02ea02e902e8016d016c016b016a01690168016701660165,0x1320183018201810180017f017e017d017c017b017a024f024e024d024c024b,0x2f102f102f002ef02ef02ee0189018801880187018601850184018401330132,0x196019601950195019401940193019201910191025302530252025202510250,0x255025502550255025402f402f402f302f302f302f201980198019701970196,0x25702f602f602f502f502f501a101a101a101a0019f019f019e019e019e0256,0x2f902f802f802f701a901a901a801a801a801a701a702580258025802570257,0x25d02fb02fb02fa02fa01b201b101b101b1025c025b025b025a025902590259,0x2fe02fe02fd02fd02fc02fc01ba01b901b801b8025f025f025e025e025d025d,0x1c701c7030103010300030002ff01c401c401c301c302630262026102600260]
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

def localPhase3 : Phase := ⟨192,32,594,6⟩
def refs3 : Array ℕ := #[0x309030801cc02660266026502650264026403070306030503040303030201c7,0x311031103100310030f030e026c026b026a026902680267030d030c030b030a,0x273027202720272031503140314031303130312027102700270026f026e026d,0x317031701db0274027402740274027402740274031603160316031601da0273,0x277031a031a031a031903190318027602750275027502750317031703170317,0x31f027c027c027b027b027a0279031e031e031d031c031c031b027802770277,0x324032403230323032203210280027f027e027e027d027d03200320031f031f,0x32c032b032a0288028702870329032803270326032603250285028402830282,0x28e028e032f032e032e032d032d028d028d028c028b028b028a028a032c032c,0x33403340333029502940294029302920332033203310331033003300290028f,0x7001fe01fe01fe01fd01fd01fc029a02990299029802970297033703360335,0x29b029b029b029b033803380338007400740073007200720071007100710070,0x33b033a033a029d029d029d033903390339033903390339029c029c029c029c,0x2a2033e033e033d033d033d033c02a102a102a002a002a0029f029f029f029f,0x34403440343034302a702a702a602a603420342034103410340033f02a302a3,0x2b102b002af02af0349034903480347034602ad02ac02ab02aa02a903450345,0x3520351035002b702b602b502b4034f034e034d034c034b034a02b302b202b1,0x2be02be03580358035703560355035502bd02bc02bb02bb02ba02ba03540353,0x21f021f02c102c102c002c002c0035a035a035a03590359021d02bf02bf02be,0x35f035e035e035e02c302c302c302c202c202c2035d035d035d035c035c035b,0x2c702c6036303630363036203610360022402c502c502c502c402c402c4035f,0x22a02cb02cb02ca02ca02ca03650365036503640364022802c902c802c802c7,0x22d022d02ce02ce02cd02cd02cc02cc03680368036703670366022b022a022a,0x232023102d302d202d102d102d002cf02cf036c036b036a036a0369022e022e,0x2360236023502d702d602d502d502d402d4037203710370036f036e036d0232,0x23d023c023b023a02dd02dc02db02da02d902d8037803770376037503740373,0x23f023f02e102e102e002e002df02de02de037c037b037b037a0379023e023d,0x24102410241024102410241024102410241010b010a010a010a02400240023f,0x1110110010f010f010e010e010d010d02410241024102410241024102410241,0x2430242024202e402e402e302e202e202e203800380037f037e037d01120111,0x128012801270126012501240123012201210120011f011e0246024502440243,0x247024702e702e702e602e602e5038403830382038203810381012a01290129,0x13c013c013b013a013a01390139013801380137013601360249024902480247,0x14601460145014501440144014301420141014101400140013f013e013d013d,0x15001500150014f014e014d014d014c014c014b014a01490149014801480147,0x158015801580157015701570157015601560155015401540153015301520151,0x15c015b015b015b015b015b015a015a015a015a015a015a0159015901590158,0x165016401630162016101610160015f015f015e015d015d015c015c015c015c,0x24a02ed02ec02eb02ea02e902e8038a03890388038703860385016701660165,0x1320183018201810180017f017e017d017c017b017a024f024e024d024c024b,0x2f102f102f002ef02ef02ee02ee038e038e038d038c038b0184018401330132,0x38f019601950195019401940193019201910191025302530252025202510250,0x255025502550255025402f402f402f302f302f302f202f202f203900390038f,0x25702f602f602f502f502f5039303930393039203910391019e019e019e0256,0x2f902f802f802f702f702f7039503950395039401a702580258025802570257,0x25d02fb02fb02fa02fa02fa03980398039803970396025b025a025902590259,0x2fe02fe02fd02fd02fc02fc039c039b039a039a03990399025e025e025d025d,0x1c701c7030103010300030002ff03a003a0039f039f039e039d026102600260]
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

def localPhase4 : Phase := ⟨192,32,600,12⟩
def refs4 : Array ℕ := #[0x3ac03ab03aa03a903a903a803a803a703a703a603a503a403a303a2030203a1,0x3ba03ba03b903b903b803b703b603b503b403b303b203b103b003af03ae03ad,0x3c503c403c403c403c303c203c203c103c103c003bf03be03be03bd03bc03bb,0x3c803c803c803c703c703c703c703c703c703c703c603c603c603c6031603c5,0x3ce03cd03cd03cd03cc03cc03cb03cb03ca03c903c903c903c803c803c803c8,0x3d803d703d703d603d503d403d303d203d203d103d003d003cf031b03ce03ce,0x3e103e103e003e003df03de03dd03dc03db03db03da03da03d903d903d803d8,0x3ee03ed03ec032a03eb03eb03ea03e903e803e703e703e603e503e403e303e2,0x3f603f603f503f403f403f303f303f203f203f103f003f003ef03ef03ee03ee,0x3340334033303ff03fe03fe03fd03fc03fb03fb03fa03fa03f903f903f803f7,0x7001fe01fe01fe01fd01fd01fc029a02990299029802970297033703360335,0x4040404029b029b033803380338040304030402040104010400007100710070,0x33b033a033a033a033a033a0406040604060339033903390405040504050405,0x40c040b040b040a033d033d033c040904090408040804080407029f029f029f,0x344034403430343040f040f040e040e03420342034103410340033f040d040d,0x4180417041602af034903490348034703460415041404130412041104100345,0x352035103500420041f041e041d041c041b034d034c034b034a041a04190418,0x425042503580358035703560355035504240423042204220421042103540353,0x35b035b042804280427042702c0035a035a035a035903590359042604260425,0x35f035e035e035e042a042a042a042904290429035d035d035d035c035c035b,0x2c702c60363036303630362036103600360042c042c042c042b042b02c4035f,0x430042f042f02ca02ca02ca036503650365036403640364042e042d042d02c7,0x43204320431043102cd02cd02cc02cc03680368036703670366036604300430,0x36d043704360435043402d102d002cf02cf036c036b036a036a036904330433,0x4390439043802d702d602d502d502d402d4037203710370036f036e036d036d,0x43a023c023b023a02dd02dc02db02da02d902d8037803770376037503740373,0x23f023f02e102e102e002e002df02de02de037c037b037b037a0379043b043a,0x241024102410241024102410241024102410241043c010a010a02400240023f,0x43d0110010f010f010e010e010d010d02410241024102410241024102410241,0x2430242024202e402e402e302e202e202e203800380037f037e037d037d043d,0x128012801270126012501240123012201210120011f011e0246024502440243,0x247024702e702e702e602e602e5012e012d012c012c012b012b012a01290129,0x13c013c013b013a013a01390139013801380137013601360249024902480247,0x14601460145014501440144014301420141014101400140013f013e013d013d,0x15001500150014f014e014d014d014c014c014b014a01490149014801480147,0x158015801580157015701570157015601560155015401540153015301520151,0x43f043e043e043e043e015b015a015a015a015a015a015a0159015901590158,0x44804470446044504440444044304420442044104400440043f043f043f043f,0x24a02ed02ec02eb02ea02e902e8038a03890388038703860385044a04490448,0x45504540453045204510450044f044e044d044c044b024f024e024d024c024b,0x45802f102f002ef02ef02ee02ee038e038e038d038c038b0457045704560455,0x38f038f0461046104600460045f045e045d045d045c045c045b045b045a0459,0x466046604660466046504640464046304630463046202f202f203900390038f,0x46c046b046b046a046a046a0469046904690392039103910468046804680467,0x47104700470046f046f046f046e0395039503940394046d046d046d046c046c,0x477047604760475047504750474047403980397039603960473047204720472,0x47e047e047d047d047c047c047b047a0479039a039903990478047804770477,0x3a103a1048704870486048604850484048404830483048204810480047f047f]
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

def localPhase5 : Phase := ⟨224,32,576,6⟩
def refs5 : Array ℕ := #[0xc000b000a0009000900080008000700070006000500040003000200010000,0x48a001a048900190018001700160016001400140012001200100488000e000e,0x24002400240024002300220022002100200020001f001f001e001d001c001b,0x48c048c048c048c0029002900290029048b048b002600260026002600260024,0x49104900490048f048f048f048e048e048e002b002b002b048d048c048c048c,0x49b049a04990498049804970496049504950494049404940493049304920492,0x4a604a604a504a404a304a304a204a204a104a0049f049e049d049d049c049c,0x4f004e004d004d004c004c004b004a004a04aa04aa0047004704a904a804a7,0x4af04ae04ad04ac04ac04ab04ab0053005300520051005100500050004f004f,0x4ba04ba04b904b804b704b604b504b504b404b304b204b204b104b104b004b0,0x4c604c504c404c404c304c304c304c204c204c104c004bf04be04bd04bc04bb,0x7800780078007800770077007700760076007604c904c904c904c804c804c7,0x4ce04cd04cd04cd04cd04cc04cb04cb04cb04ca04ca04ca04ca04ca04ca0078,0x83008204d20081008104d1007f007f007f04d004cf04cf007b007b007b04ce,0x8d008d008c008c008b008a0089008900880088008700870085008500840083,0x9a0099004d009804d300970096009500940093009200910090008f008e008e,0xa800a804d500a500a500a300a300a100a104d4009f009e009d009c009b009a,0x4de04dd04dc04dc04db04db04da04da04d904d904d804d704d604d600aa00aa,0x4e504e504e504e504e404e304e204e104e104e104e004e004e004df04df04de,0x4ea04e904e904e900c400c400c400c300c300c304e804e804e804e704e704e6,0x4f204f104f004f004f004ef04ee04ed04ed04ed04ec04ec04ec00c804eb04ea,0x4f904f804f804f704f704f704f604f504f504f404f404f404f304f304f304f2,0x502050205010501050004ff04fe04fe04fd04fc04fb04fb04fa04fa04f904f9,0x1000200030004050700e200e1050600df00df05050505050400dc0503,0x50c00ed050b00eb00ea050a00e9050900e800e700e600e500e400e305080000,0xfd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee,0x10701070106010601050105010401030103010201010101010000ff00fe00fd,0x10b010b010b010b010b010b010b010b010b010b010a010a0109010801080107,0x113050f050f050f01100110050e050d050d010c010c010c010c010c010b010b,0x11b051805170516051505150514051405130512051105110510051005100113,0x5210520051f0127051e051e051d051d051c051c051b051b051a051a05190519,0x13201320131013105260526012f012e012e0525012c05240524052305220522,0x52c052c052b052a052a05290139013801380528052705260131013101320132,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054005400151053f053f053e053d053d053d053c053c053b053a05390538,0x15a015a015a015a015901590159015801580158054305430543054205420541,0x54805470547054605460546054505450545054505440544054405440544015a,0x165016401630162016101610160015f015f015e015d015d015c015c05480548,0x1740173017201710170016f016e016d016c016b016a01690168016701660165,0x1320183018201810180017f017e017d017c017b017a01790178017701760175,0x54b054b018b054a054a01890549018801880187018601850184013401330132,0x55405530552055105500550054f054f054e054e054d054d054c054c018d018d,0x55a055a05590559055805580558055705570557055605560556055505550553,0x55d01a601a601a501a501a501a401a401a401a3055c055c055b055b055b055a,0x564056305630563056205620561056105610560055f055e055e055e055d055d,0x56c056b056b056a056a056a0569056905680567056705670566056505650565,0x575057505740574057305730572057205710570056f056f056e056e056d056c,0x50800e300e401c6057901c501c4057801c300e901c001c0057705760576]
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

def localPhase6 : Phase := ⟨224,32,582,6⟩
def refs6 : Array ℕ := #[0x1ce01cd01cc0009000900080008000700070006000501cb01ca01c901c801c7,0x1b01d5057a01d401d301d20016001600140014001200120010001001d001d0,0x2400240024002401d901d801d801d701d601d6001f001f001e001d001c001b,0x2a002a048c048c00290029002900290029002901da01da01da01da00260024,0x30057c057c057b057b057b048e048e048e002b002b002b002b002a002a002a,0x581049a0499049804980580057f057e057e057d057d04940493049304920492,0x588058805870586058504a304a204a204a104a0049f05840583058305820582,0x4f004e004d004d01ed01ed01ec01eb01eb058904aa0047004704a904a80044,0x4af04af058c058b058b058a058a00530053005201f001f001ef01ef01ee01ee,0x591059104b904b804b704b705900590058f058e058d04b204b104b104b004b0,0x4c604c60596059605950595059504c204c204c104c004bf04bf059405930592,0x7800780078007800770077007700760076007604c904c904c904c804c804c7,0x4ce04cd04cd04cd04cd04cd0598059805980597059704ca04ca04ca04ca0078,0x830203059b02020202059a02a1007f007f04d004d004d0029e029e029e0599,0x2070207008c008c008b008b0206020602050205020400870085008500840083,0x9a0099059d020e059c020d020c020b0094009300920091020a020902080208,0x2b900a804d500a500a500a300a302130213059e02110210020f009c009b009a,0x4de04de05a205a205a105a105a004da04d904d904d804d8059f059f02160216,0x4e504e504e504e504e404e304e305a405a405a405a305a304e004df04df04de,0xc700c600c600c600c400c400c400c300c300c305a705a705a705a605a605a5,0x4f204f105ab05ab05ab05aa05a905a804ed04ed04ec04ec04ec00c800c800c7,0x4f904f804f804f704f704f705ae05ad05ad05ac05ac05ac04f304f304f304f2,0x5b2050205010501050004ff04fe04fe04fd04fd05b105b105b005b005af04f9,0x2320231000200030004050700e200e1050600df00df05b505b505b4022e05b3,0x5b8023605b700eb00ea050a00e9050900e800e700e600e50234023305b60232,0x23d023c023b023a00f900f800f700f600f500f400f300f200f1023902380237,0x23f023f0106010601050105010401030103010201010101010000ff023e023d,0x10b010b010b010b010b010b010b010b010b010b010a010a010a02400240023f,0x113050f050f050f01100110050e050e050e010d010d010d010d010c010b010b,0x24405b905170516051505150514051405130512051105110510051005100113,0x5210520051f0127051e051e051d051d051c051c051b051b05bb05bb05ba05ba,0x24701320131013105260526012f012e012e0525012c05240524052305220522,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054005400151053f053f053e053d053d053d053c053c053b053a05390538,0x15a015a015a015a015901590159015801580158054305430543054205420541,0x54805470547054605460546054505450545054505440544054405440544015a,0x165016401630162016101610160015f015f015e015d015d015c015c05480548,0x24a0173017201710170016f016e016d016c016b016a01690168016701660165,0x1320183018201810180017f017e017d017c017b017a024f024e024d024c024b,0x54b054b018b054a054a01890549018801880187018601850184013401330132,0x55405530552055105500550054f054f054e054e05bd05bd05bc05bc02500250,0x5c005c005bf05bf05be05580558055705570557055605560556055505550553,0x55d01a601a601a501a501a501a401a401a401a3055c055c055b055b055b05c0,0x564056305630563056205620561056105610560056005c105c105c101a801a8,0x56c056b056b056a056a056a0569056905c505c405c405c405c305c205650565,0x57505750574057405730573057205720571057105c805c805c705c705c6056c,0x1c7050800e300e401c6057901c501c4057801c305cb0262026205ca05c905c9]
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

def localPhase7 : Phase := ⟨224,32,588,6⟩
def refs7 : Array ℕ := #[0x1ce01cd01cc0266026602650265026402640006000501cb01ca01c901c801c7,0x1b01d5057a01d401d301d2026c026c026a026a026802680010001001d001d0,0x27202720272027201d901d801d801d701d601d6027102710270026f026e026d,0x2a002a002a002a01db01db01db01db0029002901da01da01da01da01da0272,0x278057c057c057b057b057b05cc05cc05cc027602760276002b002a002a002a,0x58105d305d205d105d105d005cf057e057e057d057d057d05ce05ce05cd05cd,0x5880588058705860585058505d705d705d605d505d405840583058305820582,0x1ee0289028802880287028701ec01eb01eb058905890286028605d905d80283,0x5da04af058c058b058b058a058a028d028d028c028b028b028a01ef01ee01ee,0x591059105e005df05de05de05dd05dd058f058e058d058d05dc05dc05db05db,0x4c604c60596059605950595059505e405e405e305e205e105e1059405930592,0x1ff00780078007800770077007700760076007604c904c904c904c804c804c7,0x59905e505e505e505e505e505980598059805970597059705970597059701ff,0x2a20203059b02020202059a02a102a102a105e605e605e6033b029e029e0599,0x207020702a802a802a702a702a602a6020502050204020402a402a402a302a2,0x2b102b005e7020e059c020d020c020b02ae02ad02ac02ab02aa02a902080208,0x2b902b905e802b602b602b402b402130213059e02110210020f02b302b202b1,0x5ec05ec05a205a205a105a105a005a005eb05eb05ea05ea05e9059f02160216,0x5f005f005f005f005ef05ee04e305a405a405a405a305a305a305ed05ed05ec,0xc700c600c600c600c500c500c502230223022305a705a705a705a605a605a5,0x5f305f205ab05ab05ab05aa05a905a805a805a805f105f105f1022500c800c7,0x5af05f605f605f505f504f705ae05ad05ad05ac05ac05ac05f405f405f405f3,0x5b205b205fa05fa05f905f805f704fe04fd04fd05b105b105b005b005af05af,0x232023102d302d202d105fb02d002cf050600df00df05b505b505b4022e05b3,0x5b8023605b702d702d605fd02d505fc02d400e700e600e50234023305b60232,0x23d023c023b023a02dd02dc02db02da02d902d800f300f200f1023902380237,0x23f023f02e102e102e002e002df02de0103010201010101010000ff023e023d,0x24102410241010b010b010b010b010b010b010b010a010a010a02400240023f,0x113050f050f050f01100110050e050e050e010d010d010d010d010d02410241,0x24405b90601060005ff05ff05fe05fe05130512051105110510051005100113,0x5210520051f0127051e051e051d051d051c051c051b051b05bb05bb05ba05ba,0x247024702e702e70527052702e5012e012e0525012c05240524052305220522,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054005400151053f053f053e053d053d053d053c053c053b053a05390538,0x15a015a015a015a015901590159015801580158054305430543054205420541,0x54805470547054605460546054505450545054505440544054405440544015a,0x165016401630162016101610160015f015f015e015d015d015c015c05480548,0x24a02ed02ec02eb02ea02e902e8016d016c016b016a01690168016701660165,0x1320183018201810180017f017e017d017c017b017a024f024e024d024c024b,0x603060302f00602060202ee0549018801880187018601850184013401330132,0x55405530552055105500550054f054f054e054e05bd05bd05bc05bc02500250,0x5c005c005bf05bf05be05be05be060506050605060405560556055505550553,0x1a801a701a702580258025801a401a401a401a3055c055c055b055b055b05c0,0x607060606060606056205620561056105610560056005c105c105c101a801a8,0x60a0609060906080608056a0569056905c505c405c405c405c305c205c205c2,0x60d060d060c060c060b060b057205720571057105c805c805c705c705c6060a,0x1c706100301060f0300060e02ff01c4057801c305cb0262026205ca05c905c9]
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

def localPhase8 : Phase := ⟨224,32,594,6⟩
def refs8 : Array ℕ := #[0x309030801cc02660266026502650264026403070306030503040303030201c7,0x26d031106110310030f030e026c026c026a026a02680268030d030d030b030b,0x272027202720272031503140314031303120312027102710270026f026e026d,0x2750275002a002a01db01db01db01db01db01db031603160316031601da0272,0x27806140614061306130613061205cc05cc0276027602760276027502750275,0x61805d305d205d105d105d005cf06170617061606160616061505ce05cd05cd,0x61f061f061e061d061c061c05d705d705d605d505d4061b061a061a06190619,0x32c032b032a02880287028703290328032804ab04ab0325028605d905d80283,0x5da05da06220621062106200620028d028d028c028b028b028a028a032c032c,0x6280628062705df05de05de05dd05dd06260625062406240623062305db05db,0x4c604c60596059605950595059505e405e405e305e205e105e1062b062a0629,0x1ff01ff01ff01ff029c029c029c00760076007604c904c904c904c804c804c7,0x62f062e062e05e505e505e5062d062d062d062c062c062c05970597059701ff,0x2a2033e0631033d033d0630040902a102a105e605e605e6033b033b033b062f,0x34403440343034302a702a702a602a60342034203410341033f033f02a302a2,0x2b102b005e702af0632034903480347034602ad02ac02ab02aa02a903450345,0x3510351063402b602b602b402b4034e034e0633034c034b034a02b302b202b1,0x5ec05ec06370637063606360635063505eb05eb05ea05ea05e905e903530353,0x5f005f005f005f005ef05ee05ee0639063906390638063805a305ed05ed05ec,0x22402c502c502c500c500c500c5022302230223063c063c063c063b063b063a,0x5f305f2064006400640063f063e063d05a805a805f105f105f1022502250224,0x5af05f605f605f505f505f50643064206420641064105ac05f405f405f405f3,0x5b205b205fa05fa05f905f805f705f70646064606450645064405b005af05af,0x232023102d302d202d105fb02d002cf0649036b036b064806480647022e05b3,0x5b8023605b702d702d605fd02d505fc02d4037203710370036f036e064a0232,0x23d023c023b023a02dd02dc02db02da02d902d8037803770376037503740373,0x23f023f02e102e102e002e002df02de02de037c037b037b037a0379023e023d,0x24102410241024102410241024102410241010b010a010a010a02400240023f,0x113050f050f050f01100110050e050e050e010d010d010d010d010d02410241,0x24405b90601060005ff05ff05fe05fe064e064d064c064c064b064b05100113,0x5210520051f0127051e051e051d051d051c051c051b051b05bb05bb05ba05ba,0x247024702e702e70527052702e50384038405290382064f064f052305220522,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054005400151053f053f053e053d053d053d053c053c053b053a05390538,0x15a015a015a015a015901590159015801580158054305430543054205420541,0x54805470547054605460546054505450545054505440544054405440544015a,0x165016401630162016101610160015f015f015e015d015d015c015c05480548,0x24a02ed02ec02eb02ea02e902e8038a03890388038703860385016701660165,0x1320183018201810180017f017e017d017c017b017a024f024e024d024c024b,0x603060302f00602060202ee0650038e038e038d038c038b0184013401330132,0x65105530552055105500550054f054f054e054e05bd05bd05bc05bc02500250,0x5c005c005bf05bf05be05be05be060506050605060406040604065306530652,0x1a801a701a702580258025802570257025702f606540654055b055b055b05c0,0x607060606060606065706570656065606560655056005c105c105c101a801a8,0x60a06090609060806080608065a065a06590658065805c405c305c205c205c2,0x60d060d060c060c060b060b065d065d065c065c065b065b05c705c705c6060a,0x1c706100301060f0300060e02ff03a0065f039f065e039d039d05ca05c905c9]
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

def localPhase9 : Phase := ⟨224,32,600,12⟩
def refs9 : Array ℕ := #[0x3ac03ab03aa03a903a903a803a803a703a703a603a503a403a303a2030203a1,0x3bb03ba066003b903b803b703b603b603b403b403b203b203b003b003ae03ae,0x3c403c403c403c403c303c203c203c103c003c003bf03bf03be03bd03bc03bb,0x3c903c903c9027503170317031703170317031703c603c603c603c6031603c4,0x31b06630663066206620662066106610661031803180318031803c903c903c9,0x66e066d066c066b066a06690668066706670666066606660665061506640664,0x6790679067806770676067606750675067406730672067106700670066f066f,0x3ee03ed03ec032a03eb03eb03ea03e903e9058a058a03e603e6067c067b067a,0x6800680067f067e067e067d067d03f203f203f103f003f003ef03ef03ee03ee,0x628062806270689068806880687068706860685068406840683068306820681,0x4c604c60596059605950595059505e405e405e305e205e105e1062b062a0629,0x339033901ff01ff029c029c029c029b029b029b068a068a068a04c804c804c7,0x62f062e062e062e062e062e068b068b068b062c062c062c062c062c062c0339,0x40c040b068e040a033d0630040904090409068d068d068d068c033b033b062f,0x344034403430343040f040f040e040e0342034203410341033f033f040d040c,0x4180417068f02af063203490348034703460415041404130412041104100345,0x35103510634041f041f041d041d041b041b0633034c034b034a041a04190418,0x693069306370637063606360635063506920692069106910690069003530353,0x6970697069706970696069505ee063906390639063806380638069406940693,0x22402c502c502c502c402c402c4035f035f035f063c063c063c063b063b063a,0x5f305f2064006400640063f063e063d063d063d069806980698036102250224,0x69b069a069a05f505f505f506430642064206410641064106990699069905f3,0x69d069d069c069c05f905f805f705f7064606460645064506440644069b069b,0x36d043704360435043405fb02d002cf0649036b036b0648064806470433069e,0x6a00439069f02d702d605fd02d505fc02d4037203710370036f036e064a036d,0x43a023c023b023a02dd02dc02db02da02d902d8037803770376037503740373,0x23f023f02e102e102e002e002df02de02de037c037b037b037a0379043b043a,0x241024102410241024102410241024102410241043c010a010a02400240023f,0x37e050f050f050f01100110050e050e050e010d010d010d010d010d02410241,0x24405b90601060005ff05ff05fe05fe064e064d064c064c064b064b064b037e,0x5210520051f0127051e051e051d051d051c051c051b051b05bb05bb05ba05ba,0x247024702e702e70527052702e5012e012e0525012c05240524052305220522,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054005400151053f053f053e053d053d053d053c053c053b053a05390538,0x15a015a015a015a015901590159015801580158054305430543054205420541,0x6a306a206a206a106a10546054505450545054505440544054405440544015a,0x44804470446044504440444044304420442044104400440043f043f06a306a3,0x24a02ed02ec02eb02ea02e902e8038a03890388038703860385044a04490448,0x45504540453045204510450044f044e044d044c044b024f024e024d024c024b,0x6a5060302f00602060202ee0650038e038e038d038c038b045706a404560455,0x651065206ac06ab06aa06aa06a906a906a806a806a706a706a606a604590459,0x6b106b106b006b006af06af06af06ae06ae06ae06ad06040604065306530652,0x39503940394046d046d046d046c046c046c02f60654065406b206b206b206b1,0x6b706b606b606b606b506b506b4065606560655065506b306b306b303950395,0x6bd06bc06bc06bb06bb06bb06ba06ba065906580658065806b906b806b806b8,0x6c406c406c306c306c206c206c106c106c0065c065b065b06bf06bf06be06bd,0x3a106cb048706ca048606c90485048406c8048306c70481048106c606c506c5]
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

def localPhase10 : Phase := ⟨192,32,612,12⟩
def refs10 : Array ℕ := #[0x6d806d706d606d506d506d406d406d306d306d206d106d006cf06ce06cd06cc,0x6e606e606e506e506e406e306e206e106e006df06de06dd06dc06db06da06d9,0x6f106f006f006f006ef06ee06ee06ed06ed06ec06eb06ea06ea06e906e806e7,0x6f506f506f506f406f406f306f306f306f306f306f206f206f206f206f206f1,0x6fa06f906f906f906f806f806f706f706f603ca03ca03ca06f506f506f506f5,0x70407030703070203d60701070006ff06ff06fe06fd06fd06fc06fc06fb06fb,0x70e070e070d070d070c070b070a070907080708070707060705070507040704,0x71b071a0719071907180718071707160715071407140713071207110710070f,0x72407240723072207220721072107200720071f071e071d071c071c071b071b,0x3340334033303ff03fe03fe03fd03fc03fb03fb03fa03fa03f903f903f80725,0x726006f006f006f006e006e006d006c006b0299029802970297033703360335,0x72d072d072d072d072c072b072b072a072a0729072807280727072704000726,0x68c07300730073007300730072f072f072f040604060406072e072e072e072e,0x737073607360735040a040a0734073307330732073207320731073107310731,0x741074107400740073f073f073e073e073d073d073c073b073a073907380738,0x74f074e074d074d074c074b074a074907480747074607450744074307420410,0x75e075d075c075b075a0759075807570756075507540753075207510750074f,0x76907690768076807670766076507650764076307620762076107610760075f,0x76f076f076e076e076d076d0427076c076c076c076b076b076b076a076a0769,0x77507740774077407730773077307720772077207710771077107700770076f,0x77c077b077a077a077a077907780777077707760776042c042b042b042b0775,0x430042f042f078107810781078007800780077f077f077f077e077d077d077c,0x788043204310431078707870786078607850785078407840783078307820782,0x36d04370436043504340434078f078e078e078d078c078b078b078a07890789,0x43904390438079907980797079707960796079507940793079207910790036d,0x43a07a507a407a307a207a107a0079f079e079d079c079b079a037503740373,0x7a907a907a807a807a707a707a602de02de037c037b037b037a0379043b043a,0x241024102410241024102410241024102410241043c043c043c010e010e07a9,0x43d07ac043e043e06a206a207ab07ab07aa07aa07aa07aa07aa024102410241,0x2430242024202e402e402e302e202e202e203800380037f037e037d037d043d,0x7ae07ae07ad0126012501240123012201210120011f011e0246024502440243,0x247024702e702e702e602e602e503840383038203820381038107b007af07af,0x13c013c013b013a013a01390139013801380137013601360249024902480247,0x14601460145014501440144014301420141014101400140013f013e013d013d,0x15001500150014f014e014d014d014c014c014b014a01490149014801480147,0x7b1015801580157015701570157015601560155015401540153015301520151,0x43f043e043e043e043e043e07b307b307b307b307b307b307b207b207b207b1,0x44804470446044504440444044304420442044104400440043f043f043f043f,0x7ba07b907b807b707b607b507b4038a03890388038703860385044a04490448,0x45504540453045204510450044f044e044d044c044b07bf07be07bd07bc07bb,0x458045807c707c607c607c507c507c407c407c307c207c107c0045704560455,0x7cb07cb07ca07ca07c907c907c8045e045d045d045c045c045b045b045a0459,0x7ce07ce07ce07ce07cd0464046404630463046304620462046207cc07cc07cb,0x7d407d307d3046a046a046a04690469046907d207d107d107d007d007d007cf,0x7d907d807d807d7046f046f046e046e046e07d607d607d507d507d507d407d4,0x7e007df07df07de07de047504740474047407dd07dc07dc07db07da07da07da,0x7e807e807e707e707e607e607e507e407e3047907e207e207e107e107e007e0,0x6cc06cc07ef07ef07ee07ee07ed07ec07ec07eb04830482048107ea07e907e9]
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

def localPhase11 : Phase := ⟨224,32,612,12⟩
def refs11 : Array ℕ := #[0x6d806d706d606d506d506d406d406d306d306d206d106d006cf06ce06cd06cc,0x6e706e607f006e506e406e306e206e206e006e006de06de06dc06dc06da06da,0x6f006f006f006f006ef06ee06ee06ed06ec06ec06eb06eb06ea06e906e806e7,0x3ca03ca03ca03ca06f503c803c803c803c803c806f206f206f206f206f206f0,0x3cf07f307f307f207f207f207f107f107f103cb03cb03cb03cb03ca03ca03ca,0x7fd07fc07fb07fa066b07f907f807f707f707f607f607f607f507f507f407f4,0x8080808080708060805080508040804080308020801080007ff07ff07fe07fe,0x71b071a07190719071807180717071607160620062007130713080a080903e3,0x80e080e080d080c080c080b080b07200720071f071e071d071c071c071b071b,0x628062806270689068806880687068706860685068406840683068306820682,0x4c504c504c404c404c304c304c304c204c205e305e205e105e1062b062a0629,0x406040604060406072e0405040504040404040408120812081208110810080f,0x816081508150815081508150814081408140813081308130813081308130406,0x7370736081b0735040a081a0733073307330819081908190818081808180817,0x741074107400740073f073f073e073e073d073d073c073b0739073907380737,0x74f074e081d074d081c074b074a074907480747074607450744074307420410,0x75d075d081f075a075a0758075807560756081e07540753075207510750074f,0x8260826082508250824082408230823082208220821082108200820075f075f,0x82c082c082c082c082b082a0695082908290829082808280828082708270826,0x360042c042c042c042b042b042b077507750775082f082f082f082e082e082d,0x836083508340834083408330832083108310831083006980698036103610360,0x69b069a069a083b083b083b083a083908390838083808380837083708370836,0x843069d069c069c0842084108400840083f083f083e083e083d083d083c083c,0x36d04370436043504340848078f078e0847078c078c08460846084507890844,0x6a00439069f07990798084b0797084a0796079507940793079207910849036d,0x43a07a507a407a307a207a107a0079f079e079d079c079b079a037503740373,0x7a907a907a807a807a707a707a602de02de037c037b037b037a0379043b043a,0x241024102410241024102410241024102410241043c043c043c010e010e07a9,0x37e084c084c084c07ac07ac07b307b307b307ab07ab07ab07ab010d02410241,0x24405b90601060005ff05ff05fe05fe064e064d064c064c064b064b064b037e,0x52e084e084d0127051e051e051d051d051c051c051b051b05bb05bb05ba05ba,0x247024702e702e70527052702e50384038405290382064f064f0850084f084f,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054005400151053f053f053e053d053d053d053c053c053b053a05390538,0x7b3015a015a015a015901590159015801580158054305430543054205420541,0x6a306a206a206a106a106a107aa07aa07aa07aa07ab07ab07ab07ab07ab07b3,0x44804470446044504440444044304420442044104400440043f043f06a306a3,0x7ba07b907b807b707b607b507b4038a03890388038703860385044a04490448,0x45504540453045204510450044f044e044d044c044b07bf07be07bd07bc07bb,0x6a506a507c70852085207c5085107c407c407c307c207c107c006a404560455,0x85808570856085508540854085306a906a806a806a706a706a606a604590459,0x85c085c085b085b085a06af06af06ae06ae06ae06ad06ad06ad085908590857,0x46e07d607d6046d046d046d046c046c046c046b085e085e085d085d085d085c,0x86208610861086106b506b506b406b406b408600860085f085f085f046e046e,0x869086808680867086706bb06ba06ba08660865086508650864086308630863,0x871087108700870086f086f086e086e086d06c0086c086c086b086b086a0869,0x6cc087707ef087607ee087507ed07ec087407eb06c704810481087308720872]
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

def localPhase12 : Phase := ⟨192,64,624,12⟩
def refs12 : Array ℕ := #[0x8860886088508840883088208810880087f087e087d087c087b087a08790878,0x89108910890088f088e088d088c088b088a088a088908890888088808870887,0x89b089a089a089a089908990899089808970897089608950895089408930892,0x6f706f706f706f706f603ca03ca03ca03ca03ca089c089c03cc03cc03cc089b,0x7f408a108a008a008a0089f089e089e089d089d089d089d07f106f706f706f7,0x8ad08ac08ac08ab08ab08aa08a908a808a708a608a508a508a408a308a308a2,0x8b808b808b708b608b508b508b408b408b308b208b108b008af08af08ae08ae,0x8c208c108c008c008bf08bf08be08bd08bd067d067d08bc08bc08bb08ba08b9,0x72407240723072207220721072107200720071f071e071e08c308c308c208c2,0x1f801f802960295029403fe03fc03fc03fb03fb03fa03fa03f903f903f80725,0x8ca08c908c908c808c708c708c608c508c408c4006a0069006901fa01fa01f9,0x8d208d208d108d108d108d008d008d008d008cf08ce08cd08cd08cd08cc08cb,0x73108d408d408d408d408d4089d089e089e089e089e089e08d308d308d208d2,0x8db08da08da08d908d908d908d808d708d708d608d608d606fa06fa08d508d5,0x8e708e608e508e408e308e208e108e108e008e008df08de08dd08dd08dc08db,0x8f408f308f208f108f008ef08ee08ed08ed08ec08ec08eb08eb08ea08e908e8,0x90209020901090008ff08fe08fd08fc08fb08fa08f908f808f708f608f508f4,0x90b090b090a090a090909090908090809070907090609060905090409030903,0x91209110911091109100910076d090f090e090e090d090d090d090c090c090b,0x919091809180918091709170916077207720915091409140914091309130912,0x91f091e07d707d707d807d8091d091c091c091c091b0776091a091a091a0919,0x92509240924092309230922092109210921092009200920077e077d077d091f,0x7880788092b092b092a092a0929092909280928092709270926078307820782,0x790093409330932093109310930092f092f092e092d078b078b078a092c0789,0x93e093d093c093b093a09390938093709360935079407930792079108490790,0x9440943094207a307a207a107a0079f079e079d079c079b079a09410940093f,0x7a907a907a807a807a707a707a6094a094a0949094809480947094609450944,0x7aa07aa07aa07aa07aa07aa07aa07aa07aa0241043c043c043c010e010e07a9,0x43f043e043e06a206a206a107aa07aa07aa07aa07aa07aa07aa07aa07aa07aa,0x94d0242094c02e402e302e302e202e2094b0380037f037f037d037d043d043d,0x7ae07ae0957095709560955095409530952095209510950094f094f094e0243,0x247024702e702e702e602e602e503840383038203820381038107b007af07af,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0x541054105400540053f053f053e0958053d053d053c053c053b053a05390538,0x7ab07ab07b307b307b307b307b207b207b207b1084c095a095a054205420959,0x6a306a206a206a106a106a107aa07aa07aa07aa07aa07aa07aa07ab07ab07ab,0x94409450946044504440444044304420442044104400440043f043f06a306a3,0x7ba07b907b807b707b607b507b40960095f095e095d095c095b094209430944,0x96709660965096409630962096109360937044c044b07bf07be07bd07bc07bb,0x96c096c096b0852085207c5085107c4096a07c307c207c107c0096909680967,0x97308580855085508540854085308530972097209710970096f096f096e096d,0x85c085c085c085b085a085a085a097609760976097509750975097409740973,0x46e07d607d607d507d507d507d407d407d407d309780978097709770977085c,0x97c08610861097b097b097b091c091c091c091d091d091d097a097a09790979,0x98409830983098209820867098109810980097f097f097f097e097d097d097d,0x98909890988098809870987086e086e086d086d098609860985098509840984,0x8780996099509940993099209910990098f098e098d098c098c098b098a098a]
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

def localPhase13 : Phase := ⟨192,64,636,12⟩
def refs13 : Array ℕ := #[0x8e908e909a0099f099e099d099c099b099a099908ef08f008f108f209980997,0x9a809a809a709a608df09a508e009a409a309a309a209a209a109a108e708e7,0x9b0089b089b089b09af09af09af09ae09ad09ad09ac08d908d909ab09aa09a9,0x9b309b309b309b309b209b209b209b206f606f609b109b106f806f806f809b0,0x9b809b709b609b509b509b408d308d3072f072f072f072f089d09b309b309b3,0x9c209c109c109c009c009bf09be08a909bd09bc09bb09bb09ba09b909b909b8,0x9cd09cd09cc09cb09ca09ca09c909c909c809c709c609c509c409c409c309c3,0x8c208c108c008c008bf08bf08be09d209d2080b080b09d109d109d009cf09ce,0x3f607240723072207220721072107200720071f071e071e08c308c308c208c2,0x64006400630062006100610292029203320332033103310330033009d303f7,0x9db08ca08ca09da09d909d909d809d709d609d609d509d409d4006600660065,0x9e409e409e309e309e309e209e209e209e109e009df09de09de09de09dd09dc,0x9e603cd03cd06f906f906f907f109e509e509e509e509e5089e089e09e409e4,0x9a909aa09aa09e909e909e909e809ad09ad09e709e709e703ce03ce09e609e6,0x88709ed09a109ec09a209eb09a309a309ea09ea088e088e089009a709a809a9,0x9970998087a087b087c087d0999099b099b099d099d099f099f09ef088609ee,0x9fc09fc09fb09fa09f909f809f709f6098f09f509f409f309f209f109f00997,0xa050a050a040a040a030a030a020a020a010a010a000a0009ff09fe09fd09fd,0xa0b0a0a0a0a09110910091009100a090a080a080a070a070a070a060a060a05,0xa120a110a110a110a100a100a0f091609160a0e0a0d0a0d0a0d0a0c0a0c0a0b,0xa150a14046f046f04700470086006b4091c091c091b091b0a130a130a130a12,0xa1c0a1b0a1b0a1a0a1a0a190a180a180a180920092009200a170a160a160a15,0xa210a210a200a200a1f0a1f0a1e09290928092809270927092609260a1d0a1d,0x9670968096907c007c109310930092f092f092e092d0a250a250a240a230a22,0x93e093d093c093b093a09390938093709360961096209630964096509660967,0x94409430942095b095c095d095e095f096007b407b507b607b707b807b9093f,0x6a306a3043f043f044007a707a6094a094a0949094809480947094609450944,0x7aa07aa07aa07aa07aa07aa07aa07aa07aa07aa06a106a106a106a206a206a3,0x43f043e043e06a206a206a107aa07aa07aa07aa07aa07aa07aa07aa07aa07aa,0xa2e0a2d0a2c0a2b0a2a0a2a0a290a290a280a270a26037f037d037d043d043d,0x7ae07ae0957095709560955095409530952095209510950094f094f094e094e,0x247024702e702e702e602e602e503840383038203820381038107b007af07af,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0x53705370536053605350535053405330532053105300530052f052f052e052d,0xa340a340a330a330a320a320a310a300a2f053d053c053c053b053a05390538,0x7ab07ab07b307b307b307b307b207b207b207b1084c095a095a0a350a35064b,0x6a306a206a206a106a106a107aa07aa07aa07aa07aa07aa07aa07ab07ab07ab,0x944094509460947094809480949094a094a07a607a707a707a807a807a906a3,0x93f09400941079a079b07b507b40960095f095e095d095c095b094209430944,0x9670966096509640963096209610936093709380939093a093b093c093d093e,0x96c096c096b0a390a390a38092d0a37092f09300a3609310932093309340967,0x97309730a400a400a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3a096f096e096d,0xa450a450a450a440a430a430a430a420a420a420a4109750975097409740973,0x9790a4a0a4a0a490a490a490a480a480a480a470a460a460977097709770a45,0xa4d0a4c0a4c0a4b0a4b0a4b0777077707770778077807780830097a09790979,0xa540a5309830982098209820a520a520a510a500a500a500a4f0a4e0a4e0a4e,0xa5b0a5b0a5a0a5a0a590a590a580a580a570a570a560a560a550a550a540a54,0x99709f009f109f209f309f40a610a6008fb0a5f09f70a5e0a5e0a5d0a5c0a5c]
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

def localPhase14 : Phase := ⟨192,64,648,12⟩
def refs14 : Array ℕ := #[0xa660a660a6508eb0a6408ec0a6308ed0a6208ee074c081c074d081d08f308f4,0x8dc08dc08dd0a6c08de0a6b0a6a0a690a6808e108e308e308e508e50a670a67,0x8180818081808180a700a700a700a6f08d708d707350a6e0a6e0a6d08da08db,0xa730a730a730a73081408140814081409b209b20a720a720a710a710a710818,0xa7608120a7509b609b60a74072e072e04060406040604060406081308130a73,0xa800a7f0a7f0a7e0a7e0a7d0a7c0a7c0a7b0a7a0a790a790a780a770a770a76,0x9cd09cd09cc0a8a0a890a890a880a880a870a860a850a840a830a830a820a81,0x8c208c108c008c008bf08bf08be09d209d2080b080b09d109d109d009cf09ce,0x28e028e03f503f403f403f303f303f203f203f1071d071d071c08c308c208c2,0xa8d0a8d0a8c0a8b00600060005e005e005d01f501f401f4029102910290028f,0xa970a970a970a960a950a950a940a930a920a920a910a900a900a8f0a8f0a8e,0xa9f0a9f0a9e0a9e0a9e0a9d0a9d0a9d09e20a9c0a9b0a9a0a9a0a9a0a990a98,0xaa2031a031a03cd03cd03cd06610aa10aa10aa10aa10aa10aa10aa10aa00a9f,0x892089308930895089508950aa50aa40aa40aa30aa30aa3027702770aa20aa2,0x6d906da08880aa708890aa6088a088a088c088c06e306e306e506e508910892,0x878087906ce06cf06d006d1087e0880088008820882088408840aa806d706d8,0xaaf0aaf0aae0aad0aac0aab098d0aaa08740aa9099209930994099509960878,0xa050a050ab70ab70ab60ab60ab50ab50ab40ab40ab30ab30ab20ab10ab00ab0,0xabe0abd0abd0a0a0abc0abc0abc0abb0aba0aba0ab90ab90ab90ab80ab80a05,0xac30ac20ac20ac20a100a100a0f0a0f0a0f0ac10ac00ac00ac00abf0abf0abe,0xac70ac602f702f702f80470086006b406b406b40ac50ac50ac40ac40ac40ac3,0xacc0acb0acb0a1a0a1a0a190a180a180a180aca0aca0aca0ac90ac80ac80ac7,0xad10a210a200a200a1f0a1f0a1e0a1e0ad00ad00acf0acf0ace0ace0acd0acd,0x9670968096907c007c107c107c3096a096a0ad608510ad50ad50ad40ad30ad2,0x7bb07bc07bd07be07bf044b044c044d044e044f045009630964096509660967,0x44809430942095b095c095d095e095f096007b407b507b607b707b807b907ba,0x6a306a3043f043f044004400441044204420443044404440445044604470448,0x7aa07aa07aa07aa07aa07aa07aa07aa07aa07aa06a106a106a106a206a206a3,0x15c015b015b054705470546054507aa07aa07aa07aa07aa07aa07aa07aa07aa,0xa2e0a2d0a2c0a2b0a2a0a2a0a290a290a280a270a260a260ad80ad80ad70ad7,0x7ae07ae0957095709560955095409530952095209510950094f094f094e094e,0x247024702e702e702e602e602e503840383038203820381038107b007af07af,0x52c052c052b052a052a052901390138013805280527052702e702e702470247,0xadb0adb0ada0ada0ad90535053405330532053105300530052f052f052e052d,0xa340a340a330a330a320a320a310a300a2f0a2f0ae00ae00adf0ade0add0adc,0x7ab07ab07b307b307b307b307b207b207b207b1084c095a095a0a350a35064b,0x7a9010e010e043c043c043c0241024102410241024107aa07aa07ab07ab07ab,0x43a094509460947094809480949094a094a07a607a707a707a807a807a907a9,0x93f09400941079a079b079c079d079e079f07a007a107a207a307a407a5043a,0x7900849079107920793079409350796084a0797084b093a093b093c093d093e,0x84408440ae2084608460ae1078c0847078e09300a3609310932093309340790,0xae70ae70ae60ae60ae50ae50ae40a3e0a3d0a3d0a3c0a3b0a3a0a3a0ae30843,0xaec0aec0aec0aeb0aea0aea0aea0ae90a420a420a410a410a410ae80ae80ae7,0x831083208320aef0aef0aef0aee0aee0aee0a470a460a460aed0aed0aed0aec,0xa4d0af10af10af00af00af00360036003600361036103610698083008310831,0xaf90af80a530af70af70af70af60af60af50af40af40af40af30af20a4e0a4e,0xb000b000aff0aff0afe0afe0afd0afd0afc0afc0afb0afb0afa0afa0af90af9,0x8f408f508f608f708f808f9081e0b0507560b0408fd0b030b030b020b010b01]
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

def localPhase15 : Phase := ⟨192,32,660,12⟩
def refs15 : Array ℕ := #[0x4100b0804110413041307470747074907490b07074b0b060416068f0417074f,0x7380738073a073a073b0b0e0b0d0b0c040e0a68073f0b0b07400b0a07410b09,0xb110816081608160b10081908190b0f0b0f0733081a040a040a068e040b040c,0xb150b150b150b140b140b140b140b140b140b140b130b120b120b120b120b11,0xb18007a007a007a0b170b17062c062c062d062d062d062d0b160b160b160b15,0xb220b210b210b200b200b1f0b1e0b1d0b1d0b1c0b1b0b1a0b190b190b180b18,0xb2b0b2b0b2a0b2a0b290b280b270b260b250b250b240b240b230b230b220b22,0x71b071a07190719071807180b3108bd0b300b2f0b2f09d10b2e0b2d09ce0b2c,0x58005801f301f201f2032d032d0b330b330b3203f003f003ef03ef071b071b,0xb3a0b3a0b390b380b370b370b360b350b34005d005c005c005b005b005a0059,0xb450b440b440b440b430b430b420b410b400b400b3f0b3e0b3e0b3d0b3c0b3b,0xaa00aa00aa00aa00b4b0b4b0b4b0b4a0b4a0b490b480b470b460b460b460b45,0xb4d01dd01dd01dd01dd031a0612061206120612061206120b4c0b4c0b4c0aa1,0x6e706e806e806ea06ea06ea0b5103c003c00b500b4f0b4f0b4e0b4e0b4e0b4e,0x3ae03ae06dc06dc06de06de06e006e006e206e203b803b803b9066006e606e6,0x6cc06cd03a303a303a503a50b5506d30b5406d40b5306d50b5206d603ac03ac,0xb5d0b5c0b5b0b5a0b590b5806c70b5706c80b56087507ee087607ef087706cc,0xb670b670b660b660b650b640b630b630b620b610b600ab30ab10ab10b5f0b5e,0xabe0abe0abd0abd0b6b0b6b0b6b0b6a0b6a0b6a0b690b690b690b680b680b67,0xb710ac20ac20ac20b700b700b700b6f0b6f0b6f0b6e0b6e0b6e0b6d0b6d0b6c,0xac70ac602f702f702f702f80655065606560b730b730b730b720b720b720b71,0xacd0acb0acb0b780b780b780b770b770b770b760b760b760b750b740b740ac7,0xad10ad10b7e0b7e0b7d0b7d0b7c0b7c0b7b0b7b0b7a0b7a0b790ace0acd0acd,0x455045606a40457038b038b038d096a096a0ad608510ad50ad50ad40ad20ad2,0x7bc07bc0b8007be07bf044c044c044e044e0b7f045004510452045304550455,0x4480449044a03850386038703880389038a02e802e902ea02eb07b807b907ba,0x6a306a3043f043f044004400441044204420443044404440445044604470448,0x5450545054507aa07aa07aa07aa07aa07aa07aa06a106a106a106a206a206a3,0xad70b81015b015b054705470544054405450545054505450545054505450545,0x94e0a2d0a2d0a2b0a2b0a2a0a290a290a290a270a270a260b820ad80ad80ad7,0x7ae07ae07ad095709560955095409530b850952095109500b84094f0b83094e,0x247024702e702e702e602e602e503840383038203820381038107b007af07af,0xb86013c013b013a013a01390139013801380137013601360249024902480247,0xb900b900b8f0b8f0b8e0b8e0b8d0b8c0b8b0b8b0b8a0b8a0b890b880b870b87,0xb9a0b9a0b9a0b990b980b970b970b960b960b950b940b930b930b920b920b91,0xba20ba20ba20ba10ba10ba10ba10ba00ba00b9f0b9e0b9e0b9d0b9d0b9c0b9b,0x7a8010f010f010f010f010f050e050e050e050e050e050e0ba30ba30ba30ba2,0x43a043b0379037a037b037b037c02de02de02df02e002e002e107a807a807a8,0x3730374037503760377037802d8079e079f07a007a107a207a307a407a5043a,0x36d064a036e036f0370079409350796084a0797084b07980799069f043906a0,0xba60ba60ba50ba40ba40ae10ae108470847078f08480434043504350437036d,0xbb00bb00baf0baf0bae0bae0bad0bac0bab0bab0baa0baa0ba90ba90ba80ba7,0xbb60bb60bb60bb60bb50bb40bb40bb30bb30bb30bb20bb20bb20bb10bb10bb0,0xbbe0bbd0bbd0bbc0bbc0bbc0bbb0bbb0bbb0bba0bb90bb90bb80bb80bb80bb7,0xbc00226022602270227022705a805a805a805a9063e0bbf0bbf0bbf0bbe0bbe,0xbca0bc90bc80bc70bc70bc70bc60bc60bc60bc50bc40bc40bc30bc20bc10bc1,0xbd20bd20bd10bd10bd00bd00bcf0bce0bcd0bcd0bcc0bcc0bcb0bcb0bca0bca,0x74f074f07510751075307530bd90bd80bd80bd70b040bd60bd50bd40bd30bd3]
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

def localPhase16 : Phase := ⟨224,32,660,12⟩
def refs16 : Array ℕ := #[0x4100b0804110413041307470747074907490b07074b0b060416068f0417074f,0x73707380739073a073b0b0e0b0d0b0d040e073e073f073f0740074007410741,0x8160816081608160b10081908190b0f07330733081a081a040a068e040b040c,0x68b068b068b068b0b150b150b150b150b150b150b130b120b120b120b120816,0xb190bdb0bdb0bda0bda0bda033903390339062c062c062c062c062d062d068b,0xbe50be40be30be20be20be10be00bdf0bdf0bde0bde0bdd080f080f0bdc0bdc,0x9cd09cd09cc0a8a0a890a890a880a880a870a860a850a840a830a830a820a82,0x71b071a07190719071807180b3108bd08bd080b080b09d109d109d009cf09ce,0x4af04af058c058b058b062006200b330b330b3203f003f003ef03ef071b071b,0xbeb0beb0bea0be90be80be80be70be70be604b304b204b204b104b104b004b0,0xbf50bf50bf40bf40bf30bf30bf30bf20bf20bf10bf00bef0bef0bee0bed0bec,0x6610661066106610aa10aa10aa10aa00aa00aa00bf80bf70bf70bf60bf60665,0x6f00bfa0bfa0bfa0bfa0bf903c903c903c90318031803180318031803180661,0x6e706e806e906ea06ea06eb03c003c003c003c206ee06ee0b4d0b4d0b4d06f0,0x3ae03ae06dc06dc06de06de06e006e006e206e203b803b80660066006e606e7,0x6cc06cd03a203a303a403a50b5506d30b5406d40b5306d50b5206d603ac03ac,0xb5c0b5c08730b590b5906c706c706c806c80485087507ee087607ef087706cc,0xc020c020c010c010c000c000bff0bff0bfe0bfe0bfd0bfc0bfb0bfb0b5e0b5e,0xc080c080c080c080c070c060c060c050c050c050c040c040c040c030c030c02,0x6560ac50ac50ac50ac40ac40ac40ac30ac30ac30c0b0c0b0c0b0c0a0c0a0c09,0xc0f0c0e0c0d0c0d0c0d0c0c039403950395039506b306b306b3065506550656,0xc160c150c150c140c140c140c130c120c120c110c110c110c100c100c100c0f,0xc1f0c1f0c1e0c1e0c1d0c1c0c1b0c1b0c1a0c1a0c190c190c180c170c160c16,0x455045606a40457038b038c038d096a07c408510851085208520c200ad206a5,0x7bb07bc07bd07be07bf044b044c044d044e0b7f045004510452045304540455,0x4480449044a03850386038703880389038a02e802e902ea02eb07b807b907ba,0x6a306a3043f043f044004400441044204420443044404440445044604470448,0x5450545054507aa07aa07aa07aa07aa07aa07aa06a106a106a106a206a206a3,0xb820c210c210c210b810b81015a015a015a0544054405440544054405450545,0xb830c290c280c270c260c260c250c250c240c230c220c220959095909590b82,0x52e084e084d07ad0c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2c0c2b0c2b0c2a0c2a,0x247024702e702e70527052702e50384038405290382064f064f0850084f084f,0xc30052c052b052a052a052901390138013805280527052702e702e702470247,0xadb0adb0ada0ada0ad90ad90c370c360c350c340c330c330c320c3205210c31,0xa340a330a330b9b0a320a320a310a2f0a2f0a2f0ae00ae00adf0ade0add0adc,0x50e050e050e050e0ba30ba30ba307b107b107b1095a095a095a0a350a350a34,0x7a9010e010e043c043c043c0241024102410241010d010d010d010d010d050e,0x43a043b0379037a037b037b037c02de02de02df02e002e002e107a807a907a9,0x3730374037503760377037802d8079e079f07a007a107a207a307a407a5043a,0x36d064a036e036f0370079409350796084a0797084b07980799069f043906a0,0x69e069e0ba5084608460ae1078c08470847078f08480434043504360437036d,0xc3e0c3d0c3c0c3b0ae50ae50ae40ae40c3a0c3a0c390c390c380c380ba70ba7,0xc430c430c420c420c410aea0aea0ae90ae90ae90c400c400c400c3f0c3f0c3d,0x63d063e063e0bbf0bbf0bbf0bbe0bbe0bbe0c460c450c450c440c440c440c43,0xc490c480c480c480c470c4702240224022402250361069806980698063d063d,0xc510c500af80c4f0c4f0c4f0c4e0c4e0c4d0c4c0c4c0c4c0c4b0c4a0af20af2,0xc590c590c580c580c570c570c560c560c550c550c540c540c530c530c520c51,0x74f075007510752075307540bd90bd8041b0bd707580bd50bd5081f0c5a0c5a]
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

def localPhase17 : Phase := ⟨192,32,672,12⟩
def refs17 : Array ℕ := #[0x3450c5c02a902ab02ab04150415034703470c5b0349063202af05e702b002b1,0x40d040d0340034003410c6203420c6102a60c6002a70c5f03430c5e03440c5d,0xc65062f062f062f0c6405e605e60c630c6304090630033d033d0631033e02a2,0xc680c680b160c670c670c670c670c670c670c670c660b130b130b130b130c65,0xc6a0079007900790c690c6904ca059705980598059805980c680c680c680c68,0xb220b210b210b200b200b1f0b1e0b1d0b1d0b1c0b1b0b1b0c6b0c6b0c6a0c6a,0xc6e0c6e0c6d0c6d0c6c0b280b270b260b250b250b240b240b230b230b220b22,0x32c03ed03ec03ec0c730c7307170716071507140c7208bc0c710c7008b90c6f,0x57005700560055005501f101f1028d028d028c028b028b028a028a032c032c,0xc7e0c7e0c7d0c7c0c7b0c7b0c7a0c790c780c780c770c770c760c760c750c74,0xc890c880c880c880c870c870c860c850c840c840c830c820c820c810c800c7f,0xc900c8f0c8f0c8f0c8e0c8e0c8e0c8d0c8d0c8c0c8b0b480c8a0c8a0c8a0c89,0xc92002d002d002d002d002d05cc05cc05cc05cc05cc05cc0c910c910c910c91,0x3bb03bc03bc03be03be03be0c95031203120c940b500b500c930c930c930c93,0x30b030b03b003b003b203b203b403b403b603b6030f030f0310061103ba03ba,0x3a1030203040304030603060c9903a70c9803a80c9703a90c9603aa03090309,0xc9f0c9e0c9d0c9c0c9b0c9a065e0b5706c80b5606c9048606ca048706cb03a1,0xcaa0caa0ca90ca90ca80ca70ca60ca60ca50ca40ca30b600ca20ca20ca10ca0,0xb6c0b6c0cae0cae0cad0cad0cad0cac0cac0cac0cab0cab0b690b680b680caa,0xb710cb20cb20cb20cb10cb10cb10cb00cb00cb00caf0caf0caf0b6d0b6d0b6c,0xcb50cb401a901a901a901aa0560056105610cb30cb30b730b720b720b720b71,0xcb90cb80cb80cb70cb70cb70cb60cb60cb60b760b760b760b750b740b740cb5,0xcbb0cbb0cba0b7e0b7d0b7d0b7c0b7c0b7b0b7b0b7a0b7a0b790b790cb90cb9,0x455045606a40457038b038b038d0cc00cc00cbf06500cbe0cbe0cbd0cbc0cbc,0x24c024c0cc1024e024f017b017b017d017d0b7f045004510452045304550455,0x4480449044a03850386038703880389038a02e802e902ea02eb02ec02ed024a,0x6a306a3043f043f044004400441044204420443044404440445044604470448,0x5450545054505450545054505450545054505450546054605460547054706a3,0xad70b81015b015b054705470544054405450545054505450545054505450545,0x94e0a2d0a2d0a2b0a2b0a2a0a290a290a290a270a270a260b820ad80ad80ad7,0x7ae07ae07ad095709560955095409530b850952095109500b84094f0b83094e,0x247024702e702e702e602e602e503840383038203820381038107b007af07af,0xb860b860cc60cc50cc50cc40cc40cc30cc30cc2013501350134024902480247,0xb900b900b8f0b8f0b8e0b8e0b8d0b8c0b8b0b8b0b8a0b8a0b890b880b870b87,0xcc70cc70cc70b990b980b970b970b960b960b950b940b930b930b920b920b91,0xba20ba20ba20ba10ba10ba10ba10ccd0ccd0ccc0ccb0ccb0cca0cca0cc90cc8,0x2e10cce0cce0cce0cce0cce050d050d050d050e050e050e0ba30ba30ba30ba2,0x23d023e00ff037a037b037b037c02de02de02df02e002e002e102e102e102e1,0x2370374037503760377037802d802d902da02db02dc02dd023a023b023c023d,0x36d064a036e036f037003710ccf02d405fc02d505fd02d602d705b7023605b8,0xba60ba60ba50cd10cd10cd00cd00649064902d005fb02d102d202d20231036d,0xcda0bb00baf0baf0cd90cd90cd80cd70cd60cd60cd50cd50cd40cd40cd30cd2,0xce00ce00ce00ce00cdf0cde0cde0cdd0cdd0cdd0cdc0cdc0cdc0cdb0cdb0cda,0xce70ce60ce60ce50ce50ce50bbb0bbb0bbb0ce40ce30ce30ce20ce20ce20ce1,0xce900c900c900ca00ca00ca04ed04ed04ed04ee05a90ce80ce80ce80ce70ce7,0xcf10cf00bc90cef0cef0cef0cee0cee0cee0ced0cec0cec0ceb0cea0bc20bc2,0xcf90cf90cf80cf80cf70cf70cf60cf50cf40cf40cf30cf30cf20cf20cf10cf1,0x2b10418041a041a034b034b06330cff0cff0cfe0cfe0cfd0cfc0cfb0cfa0cfa]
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

def localPhase18 : Phase := ⟨224,32,672,12⟩
def refs18 : Array ℕ := #[0x3450c5c02a902ab02ab04150415034703470c5b0349063202af05e702b002b1,0x40c040d033f034003410c620342034202a602a602a702a70343034303440344,0x62f062f062f062f0c6405e605e60c630409040906300630033d0631033e02a2,0x5980598062d062d0b160b160b160b160b160b160c660b130b130b130b13062f,0xc6b0d010d010d000d000d00007801ff01ff0597059705970597059805980598,0xbe50be40be30be20be20be10be00bdf0bdf0bde0bde0bde04c704c70d020d02,0x8b808b80d0309cb09ca0a890a880a880a870a860a850a840a830a830a820a82,0x32c03ed03ec03ec0c730c730717071607160620067d08bc08bc08bb08ba08b9,0x4ae04ae04ad04ac04ac058a058a028d028d028c028b028b028a028a032c032c,0xd0d0d0d0d0c0d0b0d0a0d0a0d090d090d080d070d060d060d050d050d040d04,0xd170d170d160d160d150d150d150d140d140d130d120d110d110d100d0f0d0e,0x5cc0612061206120b4c0b4c0b4c0c8f0c8f0c8f0d190bf80bf80d180d180615,0x3c40d1a0d1a0d1a0d1a0d1a02750275027502760276027602760276027605cc,0x3bb03bc03bd03be03be03bf031203120312031403c203c20c920c920c9203c4,0x30b030b03b003b003b203b203b403b403b603b6030f030f0611061103ba03bb,0x3a1030203030304030503060c9903a70c9803a80c9703a90c9603aa03090309,0xc9e0c9e06c60c9b0c9b065e065e06c806c8048506c9048606ca048706cb03a1,0xd210d210d200d200d1f0d1f0d1e0d1e0d1d0d1d0d1c0bfd0d1b0d1b0ca00ca0,0xd260d260d260d260d250d240d240d230d230d230d220d220c040c030c030d21,0x6560b730b730b730b720b720b720b710b710b710d270d270d270c0a0c0a0c09,0xd2b0d2a0d290d290d290d2801a701a801a801a805c106b306b3065506550656,0xd300d2f0d2f0d2e0d2e0d2e0d2d0d2c0d2c0c110c110c110c100c100c100d2b,0xd320d320d310c1e0c1d0c1c0c1b0c1b0c1a0c1a0c190c190c180c180d300d30,0x455045606a40457038b038c038d0cc0038e06500650060206020d330cbc0603,0x24b024c024d024e024f017a017b017c017d0b7f045004510452045304540455,0x4480449044a03850386038703880389038a02e802e902ea02eb02ec02ed024a,0x6a306a3043f043f044004400441044204420443044404440445044604470448,0x5450545054505450545054505450545054505450546054605460547054706a3,0xb820c210c210c210b810b81015a015a015a0544054405440544054405450545,0xb830c290c280c270c260c260c250c250c240c230c220c220959095909590b82,0x52e084e084d07ad0c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2c0c2b0c2b0c2a0c2a,0x247024702e702e70527052702e50384038405290382064f064f0850084f084f,0xc300c300d360d350d3505250cc40cc30cc30d3405260526013102e702470247,0xadb0adb0ada0ada0ad90ad90c370c360c350c340c330c330c320c3205210c31,0xd380d370d370b9b0a320a320a310a2f0a2f0a2f0ae00ae00adf0ade0add0adc,0x50e050e050e050e0ba30ba30ba30ba20ba20ba20d3a0d3a0d3a0d390d390d38,0x23f02400240010a010a010a010b010b010b0241010d010d010d010d010d050e,0x23d023e00ff037a037b037b037c02de02de02df02e002e002e102e1023f023f,0x2370374037503760377037802d802d902da02db02dc02dd023a023b023c023d,0x36d064a036e036f037003710ccf02d405fc02d505fd02d602d705b7023605b8,0x69e069e0ba5064806480cd0036b0649064902d005fb02d102d202d30231036d,0xd400c3d0c3c0c3b0d3f0d3f0d3e0d3e0d3d0d3d0d3c0d3c0d3b0d3b0cd20cd2,0xd470d470d460d460d450c410c410d440d440d440d430d430d430d420d420d41,0x5a805a905a90ce80ce80ce80bbe0bbe0bbe0bbd0d490d490d480d480d480d47,0xd4c0d4b0d4b0d4b0d4a0d4a00c700c700c700c8022505f105f105f105a805a8,0xd540d530c500d520d520d520d510d510d500d4f0d4f0d4f0d4e0d4d0c4a0c4a,0xd5c0d5c0d5b0d5b0d5a0d5a0d590d590d580d580d570d570d560d560d550d54,0x2b10419041a034a034b034c06330cff034e0cfe02b40cfc0cfc06340d5d0d5d]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
    by_cases hcut1 : φ ≤ ((224:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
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
    · have hR1 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
  · have hR0 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((648:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((624:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((612:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((224:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((636:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((636:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((636:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((660:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((660:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((660:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          by_cases hcut4 : φ ≤ ((224:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
              91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((684:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((224:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
            91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
            91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
