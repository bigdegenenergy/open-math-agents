import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1100,0x401100,0xd000d401101,0x170017401102,0x210020401003,0x290028401004,0x320030401005,0x3a0038401006,0x430040401007,0x50004c411008,0x570053411009,0x5f005941100a,0x690062420f0b,0x700068420f0c,0x77006d420f0d,0x7a0071430f0d,0x810076430f0e,0x88007b430f0f,0x8b007e440f0f,0x910082440f10,0x9b008a450f11,0xa1008e450f12,0x9f008b450e12,0xa80092460e13,0xaf0095460e14,0xb10097470e14,0xb7009b470e15,0xba009d480e15,0xc000a0480e16,0xc800a4490e17,0xd100a94a0e18,0xce00a34a0d18,0xd600a64b0d19,0xde00a94c0d1a,0xe600ab4d0d1b,0xe800ac4e0d1b,0xee00ad4e0d1c,0xed00a54f0c1c,0xf200a64f0c1d,0xf400a6500c1d,0xfa00a6500c1e,0xfc00a7510c1e,0xfd00a7520c1e,0x10300a7520c1f,0xff009d520b1f,0x101009d530b1f,0x102009d540b1f,0xfe0091540a1f,0x1000093550a1f,0xf90091540a1e,0xfb0093550a1e,0xf5009054091e,0xf0009054091d,0xeb009054091c,0xea008c53091c,0xe5008c53091b,0xe1008c53081b,0xda008852081a,0xd50088520819,0xd30084510819,0xcf0084510818,0xcc0081500818,0xc80081500817,0xc40081500717]
  | 1 => #[0xbd007c4f0716,0xb9007c4f0715,0xb600784e0715,0xb200784e0714,0xaf00744d0714,0xab00744d0713,0xa3006f4c0712,0x9c006c4b0711,0x99006a4b0611,0x9200654a0610,0x8d00654a060f,0x8a006049060f,0x86006049060e,0x81006049060d,0x7e005e48060d,0x79005e48060c,0x76005c47060c,0x71005c47060b,0x67005046050a,0x5e004d450509,0x59004c450508,0x550048440508,0x500047440507,0x4c0045440506,0x46003f430506,0x41003d430505,0x360033420504,0x350031420404,0x270025410403,0x220021410402,0xa000a400401,0x400400,0x3f0400,0x3e0401,0x3e0301,0x3e0302,0x3d0303,0x3d0304,0x3c0305,0x3c0306,0x3b0307,0x3b0308,0x3b0309,0x3a0209,0x3a020a,0x3a020b,0x3a020c,0x3a020d,0x39020d,0x39020e,0x39020f,0x390110,0x390111,0x390112,0xe0001390113,0x1e0004390114,0x290007390115,0x390015,0x3a0016,0x3a0017,0x3a0018,0x3b0018,0x3b0019,0x3b001a]
  | 2 => #[0x3c001a,0x3c001b,0x3d001b,0x3d001c,0x3e001c,0x3e001d,0x3f001d,0x40001e,0x20002041001e,0x20002041001f,0x2d002d42001f,0x37003743001f,0x40004044001f,0x48004845001f,0x4f004f46001f,0x55005547001f,0x55005547001e,0x5b005b48001e,0x60006049001e,0x60006049001d,0x81006049011d,0x8200654a011d,0x8200654a011c,0x8100654a011b,0x82006a4b011b,0x9e006a4b021a,0x9b006a4b0219,0x99006a4b0218,0x96006a4b0217,0x94006a4b0216,0x9e006a4b0316,0x9b006a4b0315,0x98006a4b0314,0x9100654a0313,0x8e00654a0312,0x8a00654a0311,0x870060490311,0x830060490310,0x880060490410,0x84006049040f,0x7d005b48040e,0x79005b48040d,0x71005547040c,0x6d005547040b,0x65004f46040a,0x62004f460509,0x55004b450507,0x3d003a430504,0x31002f420503,0x320030420603,0x230022410602,0x200020410601,0x400600,0x3f0600,0x3e0600,0x3e0601,0x3d0602,0x3d0702,0x3c0703,0x3c0704,0x3b0705,0x3a0706,0x390707,0x390708]
  | 3 => #[0x380709,0x37070a,0x37080a,0x36080b,0x36080c,0x35080c,0x35080d,0x34080e,0x33080f,0x320810,0x320911,0x310912,0x300913,0x120006300914,0x2f0914,0x1c000d2f0915,0x30001c2e0a16,0x42002a2e0a17,0x47002e2d0a18,0x5500382d0a19,0x6200412d0a1a,0x6d00492d0a1b,0x7300502d0b1b,0x6d004b2c0b1b,0x7800532c0b1c,0x87005e2d0b1d,0x82005a2c0b1d,0x96006a2d0c1e,0x9b006e2e0c1e,0xa400732e0c1f,0xa800772f0c1f,0xac007d2f0d1f,0xb00080300d1f,0xb40083310d1f,0xb80086320d1f,0xbc0089330d1f,0xb7008a330e1e,0xbb008d340e1e,0xbf0090350e1e,0xb7008c350e1d,0xbb008f360e1d,0xbe0091370e1d,0xb6008d370e1c,0xba0090380e1c,0xbd0095380f1c,0xb50090380f1b,0xb90094390f1b,0xb500923a0f1a,0xb100913b0f19,0xaa008c3b0f18,0xae008f3c0f18,0xa6008a3c0f17,0xac00923d1017,0xa5008d3d1016,0xa2008b3e1015,0x9a00863e1014,0x9e008a3f1014,0x9700853f1013,0x90007f3f1012,0x8d007e401011,0x8f0080401111,0x88007b401110,0x80007540110f,0x7c007341110e]
  | 4 => #[0x75006d41110d,0x6e006741110c,0x67006041110b,0x5f005a41110a,0x60005b41120a,0x590055411209,0x51004e411208,0x4a0047411207,0x420040411206,0x3b0039411205,0x330032411204,0x210021401203,0x180017401202,0xd000d401201,0x401300,0x3f1300,0x3f1301,0x3e1302,0x3d1303,0x3d1304,0x3c1305,0x3c1306,0x3b1307,0x3b1408,0x3a1408,0x3a1409,0x39140a,0x38140b,0x25001f38140c,0x2a002337140d,0x2f002836140e,0x40003836140f,0x35002d35140f,0x45003c351410,0x3d0035341510,0x4d0043341511,0x520047331512,0x58004c321513,0x5e0050311514,0x640055301515,0x6a005a2f1516,0x70005f2e1517,0x7900662d1618,0x80006b2c1619,0x8600702b161a,0x8d00752a161b,0x98007e2a161c,0x93007a29161c,0x9f008329161d,0xa1008629171d,0xa8008b28171e,0xb3009328171f,0xb6009628181f,0xab008e28181e,0xa4008929181d,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x95007e2a191b,0x9900832b191b,0x8e00792b191a,0x93007e2c191a,0x8c00792d1919,0x8600742e1918]
  | 5 => #[0x80006f2f1917,0x79006a301916,0x750068311a15,0x6f0063321a14,0x69005e331a13,0x64005a341a12,0x5e0055351a11,0x510049351a10,0x590051361a10,0x4c0044361a0f,0x54004d371a0f,0x460040371a0e,0x370031371a0d,0x42003c381a0d,0x31002d381a0c,0x3d0038391a0c,0x2d0029391a0b,0x2900253a1a0a,0x2a00273a1b0a,0x2700243b1b09,0x12000d3b1b08,0xc00083c1b07,0x400033c1b06,0x3d1b05,0x3d1b04,0x3e1b04,0x3e1b03,0x3e1b02,0x3f1b01,0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x240023401b03,0x2d002d401b04,0x370036401b05,0x40003e401b06,0x40003f401c06,0x490047401c07,0x52004f401c08,0x5a0057401c09,0x63005f401c0a,0x6b0067401c0b,0x73006e401c0c,0x7c0076401c0d,0x7f00783f1c0e,0x87007f3f1c0f,0x8f00873f1c10,0x8a00823e1c10,0x9300893e1c11,0x9b00903e1c12,0x97008c3d1c12,0x9f00933d1c13,0xa8009b3d1c14,0xac009e3c1c15,0xb500a53c1c16,0xb100a13b1c16,0xba00a83b1c17,0xb700a63a1d17,0xc000ad3a1d18,0xbc00aa391d18,0xc500b1391d19,0xca00b5381d1a,0xc700b1371d1a]
  | 6 => #[0xd000b8371d1b,0xcd00b5361d1b,0xd600bc361d1c,0xd200b9351d1c,0xdb00c0351d1d,0xd800bd341d1d,0xd500ba331d1d,0xde00c1331d1e,0xdb00be321d1e,0xd800bb311d1e,0xe100c2311d1f,0xde00bf301d1f,0xdb00bc2f1d1f,0xd700b92e1d1f,0xd400b62d1d1f,0xd100b32c1d1f,0xc600ab2c1d1e,0xc300a82b1d1e,0xba00a22b1e1d,0xaf00992b1e1c,0xa400902b1e1b,0x9d008b2c1e1a,0x9200812c1e19,0x8600762c1e18,0x8b007b2d1e18,0x7f00702d1e17,0x78006b2e1e16,0x6b005f2e1e15,0x7100652f1e15,0x6300582f1e14,0x6a005f301e14,0x5c0052301e13,0x55004c311e12,0x4e0046321e11,0x460035321e10,0x430032331e0f,0x400030341e0e,0x3c002d351e0d,0x38002a351e0c,0x38002a361e0c,0x340027361e0b,0x2f0024371e0a,0x2a0020381e09,0x24001b391e08,0x1e0016391e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e02,0x3e1e01,0x3e1e00,0x3f1e00,0x401e00,0x200020411e01,0x270027411e02,0x370037421e03,0x3e003d421e04,0x4b004a431e05,0x580056441e06,0x5f005d441e07,0x6a0067451e08,0x71006e451e09,0x7b0078461e0a]
  | 7 => #[0x82007e461e0b,0x8d0088471e0c,0x94008e471e0d,0x9b0094471e0e,0x9e0097481e0e,0xa5009d481e0f,0xac00a3481e10,0xb500ab491e11,0xbc00b1491e12,0xc400b7491e13,0xcb00bd491e14,0xd400c54a1e15,0xd100c1491d15,0xda00c94a1d16,0xe200ce4a1d17,0xe900d44a1d18,0xe700d2491d18,0xee00d7491d19,0xf600dd491d1a,0xfd00e2491d1b,0x10300e5481d1c,0x10b00ea481d1d,0x10900e9471d1d,0x11100ee471d1e,0x10f00ec461d1e,0x10d00eb451d1e,0x11500f0451d1f,0x11300ee441d1f,0x11200ed431d1f,0x11000ec421d1f,0x10e00ea411d1f,0x10c00e9401d1f,0x10a00e63f1d1f,0xff00df3e1d1e,0xfd00dc3e1c1e,0xfa00da3d1c1e,0xf200d43d1c1d,0xef00d13c1c1d,0xec00cf3b1c1d,0xe400c93b1c1c,0xd800bf3a1c1b,0xd000b93a1c1a,0xcc00b6391c1a,0xc400af391c19,0xb700a4381c18,0xae009d381c17,0xa50095381c16,0x9c008e381c15,0x920086381c14,0x910084381b14,0x87007c381b13,0x7d0073381b12,0x73006a381b11,0x680060381b10,0x5d0056381b0f,0x51004a381b0e,0x43003e381b0d,0x4c0047391b0d,0x3f003a391b0c,0x2e002a391b0b,0x1e0015391b0a,0x1800123a1b09,0x12000d3a1b08,0xc00083b1b07]
  | 8 => #[0x400033b1b06,0x3c1b05,0x3c1b04,0x3d1a03,0x3d1a02,0x3e1a01,0x3f1a00,0x401a00,0xe000e401a01,0x260026411a02,0x360036421a03,0x3d003c421a04,0x4a0049431a05,0x510050431a06,0x560055441a06,0x5d005b441a07,0x680066451a08,0x680065451908,0x72006f461909,0x79007546190a,0x7c007847190a,0x83007e47190b,0x8d008748190c,0x93008d48190d,0x96008f49190d,0x9d009549190e,0xa6009d4a190f,0xaf00a54b1910,0xb600aa4b1911,0xb800ad4c1911,0xbf00b24c1912,0xc800b94d1913,0xd100c04e1914,0xcf00be4e1814,0xd600c34e1815,0xd800c54f1815,0xdf00c94f1816,0xe700d0501817,0xee00d4501818,0xf000d6511818,0xf700da511819,0xf800db521819,0xff00df52181a,0x10800e553181b,0x10e00e853181c,0x10d00e553171c,0x11300e853171d,0x11500ea54171d,0x11c00ed54171e,0x12300f054171f,0x11f00ea53161f,0x11d00e952161f,0x11c00e851161f,0x11300e450161e,0x11100e050151e,0x11000df4f151e,0x10900dc4f151d,0x10700db4e151d,0x10600da4d151d,0xff00d64d151c,0xfd00d54c151c,0xf600d14c151b,0xf200cc4b141b,0xec00c94b141a]
  | 9 => #[0xea00c74a141a,0xe300c34a1419,0xe100c2491419,0xda00be491418,0xd800bc481418,0xd100b8481417,0xcf00b6471417,0xc800b1471416,0xc600af461416,0xbf00aa461415,0xbe00a8461315,0xb400a1451314,0xae009c451313,0xab009a441313,0xa40095441312,0x9a008d431311,0x930087431310,0x89007f42130f,0x82007942130e,0x7b007342130d,0x76006e41120d,0x6f006841120c,0x68006241120b,0x5c005740120a,0x540050401209,0x4c0049401208,0x440041401207,0x3c003a401206,0x330032401205,0x1600153f1204,0x1600153f1104,0x3f1103,0x3f1102,0x3f1101,0x3f0e00,0x400e00,0xc000c400e01,0x170016400e02,0x20001f400e03,0x290027400e04,0x31002f400e05,0x380036400d06,0x40003d400d07,0x4e0049410d08,0x55004f410d09,0x5c0055410d0a,0x67005f420d0b,0x6d0064420d0c,0x740069420d0d,0x76006b430c0d,0x7d006f430c0e,0x830074430c0f,0x860077440c0f,0x8d007b440c10,0x960081450c11,0x9c0085450c12,0xa5008a460c13,0xab008d460c14,0xab008a470b14,0xb1008d470b15,0xb3008e480b15,0xb90090480b16,0xc10093490b17,0xc900964a0b18]
  | 10 => #[0xce008f4b0a19,0xd500904c0a1a,0xdd00904d0a1b,0xdf00914e0a1b,0xe400914e0a1c,0xe600914f0a1c,0xeb00914f0a1d,0xe700854f091d,0xe9008550091d,0xee008550091e,0xf0008551091e,0xf2008852091e,0xf6008852091f,0xf1008852081f,0xf3008c53081f,0xf5009054081f,0xef009054071f,0xf1009355071f,0xeb009054071e,0xec009355071e,0xe4009054061e,0xe1009054061d,0xdd009054061c,0xdb008c53061c,0xd7008c53061b,0xd0008c53051b,0xcb008852051a,0xc70088520519,0xc50084510519,0xc10084510518,0xbf0081500518,0xbb0081500517,0xb50081500417,0xaf007c4f0416,0xac007c4f0415,0xa900784e0415,0xa500784e0414,0xa300744d0414,0x9f00744d0413,0x99006f4c0412,0x93006f4c0312,0x8d006a4b0311,0x8700654a0310,0x8300654a030f,0x80006049030f,0x7c006049030e,0x79006049030d,0x75005b48030d,0x71005b48030c,0x6e005547030c,0x6a005547030b,0x5f004f46020a,0x570048450209,0x530048450208,0x4e0040440208,0x4b0040440207,0x470040440206,0x410037430206,0x3e0037430205,0x32002d420204,0x31002d420104,0x230020410103,0x200020410102,0x80007400101]
  | 11 => #[0x400100,0x3f0100,0x3e0101,0x3e0001,0x3e0002,0x3d0003,0x3d0004,0x3c0005,0x3c0006,0x3b0007,0x3b0008,0x3b0009,0x3a0009,0x3a000a,0x3a000b,0x3a000c,0x3a000d,0x39000d,0x39000e,0x39000f,0x390010,0x390011,0x390012,0x390013,0x390014,0x7100113f011d,0x76001140011e,0x78002041011e,0x79002041011f,0x7b002d42011f,0x99002d42021f,0x9b003743021f,0x9d004044021f,0x9e004845021f,0xa0004f46021f,0xb2004f46031f,0xb4005547031f,0xb1005547031e,0xb3005b48031e,0xb4006049031e,0xb1006049031d,0xbd006049041d,0xbf00654a041d,0xbb00654a041c,0xb700654a041b,0xb9006a4b041b,0xbd006a4b051a,0xb8006a4b0519,0xb4006a4b0518,0xb0006a4b0517,0xab006a4b0516,0xb0006a4b0616,0xab006a4b0615,0xa7006a4b0614,0xa000654a0613,0x9b00654a0612,0x9600654a0611,0x96006b490711,0x92006b490710,0x8d006a49070f,0x85006848070e,0x80006748070d,0x78006447070c,0x73006247070b]
  | 12 => #[0x6a005d46070a,0x66005d460809,0x620059450809,0x5d0056450808,0x580053450807,0x53004e440807,0x4e004a440806,0x440041430805,0x3f003d430804,0x320031420803,0x330032420903,0x240023410902,0x200020410901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0902,0x3d0a02,0x3c0a03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x370b0a,0x360b0b,0x360b0c,0x350b0c,0x350b0d,0x340b0e,0x330b0f,0x320b10,0x320c11,0x310c12,0x17000b300c13,0x320022300c14,0x2200142f0c14,0x3800262f0c15,0x3f002b2e0c16,0x54003e2e0d17,0x5900412d0d18,0x66004b2d0d19,0x7200542d0d1a,0x7d005c2d0d1b,0x7700572c0d1b,0x8600652c0e1c,0x9500702d0e1d,0x91006c2c0e1d,0x9f00762d0e1e,0xa3007c2d0f1e,0xa7007f2e0f1e,0xb100852e0f1f,0xb500882f0f1f,0xb8008b300f1f,0xc0009431101f,0xc3009732101f,0xc7009933101f,0xbe009433101e,0xc2009734101e,0xc9009f35111e,0xc0009a35111d]
  | 13 => #[0xc4009d36111d,0xc700a037111d,0xbf009b37111c,0xc3009e38111c,0xbb009938111b,0xbf009c39111b,0xbd009e3a121a,0xb8009c3b1219,0xb100963b1218,0xb4009a3c1218,0xad00943c1217,0xb100983d1217,0xa900933d1216,0xa500913e1215,0x9f008e3e1314,0xa400923f1314,0x9c008c3f1313,0x9500863f1312,0x920084401311,0x8a007f401310,0x83007840130f,0x7f007641130e,0x77006f41130d,0x71006a41140c,0x69006441140b,0x62005d41140a,0x5a0056411409,0x530050411408,0x4b0049411407,0x430041411406,0x3c003a411405,0x340033411404,0x220021401403,0x220022401503,0x180018401502,0xd000d401501,0x401500,0x3f1500,0x3f1501,0x3e1502,0x3d1503,0x3d1504,0x3c1605,0x3c1606,0x3b1607,0x3b1608,0x3a1608,0x3a1609,0x39160a,0xa000638160b,0x2a002538160c,0x2f002937160d,0x34002d36160e,0x44003d36160f,0x3c003535170f,0x4c0043351710,0x42003a341710,0x510048341711,0x57004c331712,0x5d0051321713,0x630056311714,0x69005b301715,0x6f00602f1716,0x7500652e1717]
  | 14 => #[0x7e006c2d1818,0x8500712c1819,0x8b00762b181a,0x92007b2a181b,0x9e00852a181c,0x99008029181c,0xae009128191e,0xb8009a28191f,0xbb009d281a1f,0xb00094281a1e,0xa90090291a1d,0x9e0086291a1c,0xa2008b2a1a1c,0x9700812a1a1b,0x9c00862b1a1b,0x93007f2b1b1a,0x9700832c1b1a,0x91007e2d1b19,0x8a00792e1b18,0x8400742f1b17,0x7d006f301b16,0x77006a311b15,0x710065321b14,0x6b0060331b13,0x65005c341b12,0x600057351b11,0x53004b351b10,0x5a0053361b10,0x4d0046361b0f,0x55004e371b0f,0x480042371b0e,0x3a0035371c0d,0x44003f381c0d,0x350030381c0c,0x40003b391c0c,0x30002c391c0b,0x2c00283a1c0a,0x2800263b1c09,0x1900123b1c08,0x12000d3c1c07,0xa00073c1c06,0x100013d1c05,0x3d1c04,0x3e1c04,0x3e1c03,0x3e1c02,0x3f1c01,0x3f1c00,0x401c00,0xe000e401c01,0x190019401c02,0x240023401c03,0x2e002d401c04,0x370036401d05,0x41003f401d06,0x4a0048401d07,0x520050401d08,0x5b0058401d09,0x630060401d0a,0x6c0068401d0b,0x74006f401d0c,0x7c0077401d0d,0x7f00793f1d0e,0x8800803f1d0f]
  | 15 => #[0x9000883f1d10,0x8b00833e1d10,0x94008a3e1d11,0x9c00923e1d12,0x98008d3d1d12,0xa000953d1d13,0xa9009c3d1d14,0xad009f3c1d15,0xb600a63c1d16,0xb200a33b1d16,0xbb00aa3b1d17,0xda00bf341e1d,0xd700bc331e1d,0xe000c4331e1e,0xdd00c1321e1e,0xda00be311e1e,0xe300c5311e1f,0xe000c2301e1f,0xdd00bf2f1e1f,0xd900bc2e1e1f,0xd600b92d1e1f,0xd300b62c1e1f,0xc800ae2c1e1e,0xc500aa2b1e1e,0x270027411d02,0x370036421d03,0x3e003d421d04,0x4b004a431d05,0x570056441d06,0x5e005c441d07,0x690067451d08,0x70006d451d09,0x7b0077461d0a,0x82007d461d0b,0x8c0087471d0c,0x93008d471d0d,0x9a0093471d0e,0x9d0096481d0e,0xa4009c481d0f,0xab00a2481d10,0xb400aa491d11,0xbb00b0491d12,0xc300b6491d13,0xca00bc491d14,0xd300c34a1d15,0x10200e3481c1c,0x10900e8481c1d,0x10700e6471c1d,0x10f00eb471c1e,0x10d00ea461c1e,0x10c00e8451c1e,0x11300ed451c1f,0x11200ec441c1f,0x11000ea431c1f,0x10e00e9421c1f,0x10c00e7411c1f,0x10b00e6401c1f,0x10800e43f1c1f,0x10600e13f1b1f,0xfb00d93e1b1e,0xf900d73d1b1e,0xf000d13d1b1d,0xee00cf3c1b1d,0xeb00cc3b1b1d]
  | 16 => #[0xe200c63b1b1c,0xd700bd3a1b1b,0xce00b73a1b1a,0xcb00b4391b1a,0xc200ad391b19,0xb600a2381b18,0xad009b381b17,0xab0099381a17,0xa20092381a16,0x99008a381a15,0x8f0082381a14,0x86007a381a13,0x7c0071381a12,0x720068381a11,0x67005f381a10,0x5c0054381a0f,0x4f0049381a0e,0x4b0045391a0d,0x2b002739190b,0x10000c39190a,0xa00073a1909,0x400033a1908,0x3b1907,0x3b1906,0x3c1905,0x3c1904,0x3d1903,0x3d1902,0x3e1901,0x3f1900,0x401900,0x401800,0xe000e401801,0x260026411802,0x360036421803,0x3d003c421804,0x4a0049431805,0x51004f431806,0x560054441806,0x5c005a441807,0x670065451808,0x72006e461809,0x78007446180a,0x7c007847180a,0x82007d47180b,0x8c008648180c,0x8b008548170c,0x92008b48170d,0x95008e49170d,0x9b009349170e,0xa5009b4a170f,0xae00a24b1710,0xb400a74b1711,0xb600aa4c1711,0xbd00af4c1712,0xc600b64d1713,0xce00bc4e1714,0xd500c14e1715,0xd600c14f1615,0xdc00c54f1616,0xe500cb501617,0xeb00cf501618,0xed00d1511618,0xf400d5511619]
  | 17 => #[0xf500d6521619,0xfc00da52161a,0x10400df53161b,0x10b00e253161c,0x10900de53151c,0x11000e153151d,0x11100e254151d,0x11800e554151e,0x11e00e754151f,0x11c00e254141f,0x11b00e153141f,0x11900e052141f,0x11500da51131f,0x10d00d750131e,0x10b00d64f131e,0x10500d44f131d,0x10300d24e131d,0x10100d14d131d,0xfb00ce4d131c,0xf900ca4d121c,0xf700c94c121c,0xf000c64c121b,0xee00c54b121b,0xe800c24b121a,0xe600c04a121a,0xdf00bd4a1219,0xdd00bb491219,0xd700b7491218,0xd500b6481218,0xce00b2481217,0xca00ad471117,0xc300a9471116,0xc100a7461116,0xba00a3461115,0xb1009c451114,0xab0098451113,0xa80095441113,0xa10091441112,0x980089431111,0x900082431010,0x86007a42100f,0x7f007442100e,0x78006f42100d,0x74006b41100d,0x6d006541100c,0x66005f41100b,0x5a005440100a,0x51004d400f09,0x4a0046400f08,0x42003f400f07,0x3a0037400f06,0x320030400f05,0x1400133f0f04,0x3f0f03,0x3f0f02,0x3f0f01,0x3f0e01,0x41003f411006,0x490046411007,0x5c0058421009,0x63005d42100a,0x6d0066430f0b,0x74006b430f0c,0x7e0074440f0d]
  | 18 => #[0x840079440f0e,0x8e0081450f0f,0x940085450f10,0x970088460f10,0x9d008c460f11,0xa40091460f12,0xa50090470e12,0xab0094470e13,0xb40099480e14,0xbc009f490e15,0xc200a2490e16,0xc500a34a0e16,0xcb00a64a0e17,0xcd00a84b0e17,0xd300aa4b0e18,0xd300a64c0d18,0xd800a84c0d19,0xdb00a94d0d19,0xe000aa4d0d1a,0xe200ab4e0d1a,0xea00ad4f0d1b,0xf000ae4f0d1c,0xf200ae500d1c,0xef00a6500c1c,0xf600a7510c1d,0xff00a7530c1e,0x10400a7530c1f,0x104009d550b1f,0xf7009355091e,0xc2007c4f0717,0xa8006f4c0713,0xa1006c4b0712,0x6d005946060b,0x62004e45050a,0x3a0036420505,0x3e0303,0x3d0305,0x3c0307,0x3c0308,0x3b0209,0x3b020a,0x3b020b,0x3b020c,0x3b020d,0x3a020e,0xa00013a020f,0x3a0110,0x3a0111,0x2a00093b0112,0x32000b3b0113,0x39000c3b0114,0x3f000d3b0115,0x3b0015,0x3b0016,0x3c0016,0x3c0017,0x3c0018,0x3d0018,0x3d0019,0x3e001a,0x3e001b,0x3f001b,0x3f001c,0x40001c]
  | 19 => #[0x40001d,0x20002041001d,0x2d002d42001d,0x2d002d42001e,0x37003743001e,0x5b005b48001f,0x60006049001f,0x6500654a001f,0x6500654a001e,0x6a006a4b001e,0x6a006a4b001d,0x83006a4b011d,0x83006f4c011d,0x83006f4c011c,0x83006f4c011b,0xa0006f4c021a,0x9f00744d0219,0x9d006f4c0219,0x9b006f4c0218,0x99006f4c0217,0x96006f4c0216,0xa1006f4c0316,0x9e006f4c0315,0x9a006f4c0314,0x94006a4b0313,0x91006a4b0312,0x8b00654a0410,0x80006049040e,0x75005b48040c,0x480042440505,0x310913,0x2e001b300915,0x3c00272f0a16,0x4b00332f0a17,0x58003c2f0a18,0x5000352e0a18,0x5d003f2e0a19,0x6900472e0a1a,0x73004e2e0a1b,0x7900552e0b1b,0x83005c2e0b1c,0x8c00622e0b1d,0x9f00722f0c1e,0xa30075300c1e,0xac007a300c1f,0xb0007d310c1f,0xbf008b340d1f,0xc3008e350d1f,0xc20093360e1e,0xc60095370e1e,0xc20094380e1d,0xc50097390e1d,0xc100963a0e1c,0xc4009b3a0f1c,0xc000993b0f1b,0xc4009c3c0f1b,0xbc00983c0f1a,0xc0009b3d0f1a,0xb900973d0f19,0xb500963e0f18,0xae00913e0f17,0xb400983f1017,0xad00943f1016,0xaa0092401015]
  | 20 => #[0xa3008e401014,0x9e008b411013,0x970086411012,0x900081411011,0x920083411111,0x8b007e411110,0x87007b42110f,0x80007642110e,0x79007042110d,0x72006a42110c,0x6b006542110b,0x64005f42110a,0x65006042120a,0x5e0059421209,0x570053421208,0x50004d421207,0x2c002c411203,0x3e1301,0x3c1304,0x3b1306,0x391409,0x38140a,0x7000437140c,0x15000f36140d,0x1e001735140e,0x26001f34140f,0x3b0032341410,0x310029331510,0x44003a331511,0x4a003f321512,0x500044311513,0x560049301514,0x5d004e2f1515,0x6300532e1516,0x6a00592d1517,0x7300612c1618,0xaf009229181e,0xab00902a191d,0xa4008c2b191c,0x9e00872c191b,0x9800822d191a,0x91007e2e1919,0x8b00792f1918,0x90007e301918,0x850074301917,0x8a0079311917,0x7f0070311916,0x7b006d321a15,0x750069331a14,0x700064341a13,0x6a0060351a12,0x65005c361a11,0x600058371a10,0x4700423a1a0c,0x3a00353a1a0b,0x3600333b1a0a,0x3800343b1b0a,0x2500233c1b08,0xe000c3d1b06,0x3f1b02,0x5300503f1c09,0x5c00583f1c0a,0x6500613f1c0b,0x6e00693f1c0c]
  | 21 => #[0x7600703f1c0d,0x70006b3e1c0d,0x7900733e1c0e,0x82007a3e1c0f,0x86007d3d1c10,0x8e00853d1c11,0x8900803c1c11,0x9200883c1c12,0x97008b3b1c13,0x9f00923b1c14,0xa400963a1c15,0xad009d3a1c16,0xa90099391c16,0xb200a1391c17,0xaf009f381d17,0xb900a6381d18,0xb500a3371d18,0xbe00aa371d19,0xc300ae361d1a,0xc000ab351d1a,0xc900b2351d1b,0xc600af341d1b,0xcb00b3331d1c,0xd100b7321d1d,0xce00b4311d1d,0xd400b8301d1e,0xd100b52f1d1e,0xcd00b02b1d1f,0xc900ad2a1d1f,0xbf00a42a1d1e,0xb6009e2a1e1d,0xab00952a1e1c,0xa0008c2a1e1b,0x9900862b1e1a,0x8d007c2b1e19,0x2f002e411e03,0x530051431e06,0x660063441e08,0x780074451e0a,0x890084461e0c,0xa2009a471e0f,0xa900a0471e10,0xb300a9481e11,0xba00af481e12,0xc100b5481e13,0xc900bb481e14,0xd000c1481e15,0xcf00bf481d15,0xd600c5481d16,0xde00cb481d17,0xe500d0481d18,0xec00d6481d19,0xea00d4471d19,0xf200d9471d1a,0xfa00df471d1b,0xf800dd461d1b,0xff00e2461d1c,0x10500e6451d1d,0x10400e4441d1d,0x10b00e9441d1e,0x10a00e8431d1e,0x10700e43e1d1f,0x10400e23d1d1f,0x10200df3c1d1f]
  | 22 => #[0xf900da3c1d1e,0xf500d43b1c1e,0xf200d23a1c1e,0xe900cc3a1c1d,0xe600c9391c1d,0xde00c3391c1c,0xda00c0381c1c,0xd200b9381c1b,0xce00b6371c1b,0xc500af371c1a,0xbc00a8371c19,0xaf009d361c18,0xa60095361c17,0x9c008d361c16,0x930085361c15,0x89007c361c14,0x87007a361b14,0x7d0071361b13,0x720068361b12,0x67005e361b11,0x62005a371b10,0x380033371b0d,0x33002e381b0c,0x220019381b0b,0x180012391b09,0xc00083a1b07,0x3b1b05,0x3c1a03,0x440043431a04,0x620060451a07,0xa000984a190e,0xa900a04b190f,0xc100b44d1912,0x10600e352181b,0x10d00e752181c,0x10b00e452171c,0x11a00ec53171e,0x11f00ed52171f,0x11a00e750161f,0x11900e64f161f,0x11200e34f161e,0x10e00de4e151e,0x10c00dd4d151e,0x10400d84c151d,0xfb00d34b151c,0xf900d24a151c,0xf200ce4a151b,0xef00c949141b,0xe800c649141a,0xe600c448141a,0xdf00c0481419,0xdd00be471419,0xd600ba471418,0xd400b8461418,0xcd00b4461417,0xc400ad451416,0xba00a6441415,0xb900a4441315,0xb2009f441314,0xaf009d431314,0xa80097431313,0x9f0090421312,0x98008a421311,0x900085421310]
  | 23 => #[0x8d0082411310,0x86007c41130f,0x74006c40130d,0x73006a40120d,0x6b006440120c,0x63005d40120b,0x54004f3f120a,0x4c00483f1209,0x4300403f1208,0x3900373f1207,0x2f002d3f1206,0x2400233f1205,0x40003d410d06,0x470043410d07,0x5a0054420d09,0x60005a420d0a,0x6b0063430d0b,0x710068430d0c,0x78006d430d0d,0x7a006e440c0d,0x800072440c0e,0x8a007a450c0f,0x90007d450c10,0x930080460c10,0x990084460c11,0x9f0087460c12,0xa10089470c12,0xa7008c470c13,0xb00091480c14,0xae008c480b14,0xb60090490b15,0xbc0092490b16,0xbe00934a0b16,0xc400954a0b17,0xc600964b0b17,0xcb00974b0b18,0xcd00984c0b18,0xd0008f4c0a19,0xd200904d0a19,0xd800904d0a1a,0xda00914e0a1a,0xe100914f0a1b,0xe80091500a1c,0xed0091500a1d,0xeb008551091d,0xf3008c53091e,0xf8008c53091f,0xf6009355081f,0xe6009355061e,0xb3007c4f0417,0x9d006f4c0413,0x66004f46030b,0x5a004845020a,0x36002d420205,0x3e0003,0x3d0005,0x3c0007,0x3c0008,0x3b000a,0x3b000b,0x3b000c,0x3b000d,0x3a000e,0x3a000f]
  | 24 => #[0x3a0010,0x3a0011,0x3b0012,0x3b0013,0x3b0014,0x76002041011d,0x78002d42011d,0x79002d42011e,0x7b003743011e,0x7d004044011f,0x7f004845011f,0xa2005547021f,0xa3005b48021f,0xb6005b48031f,0xb7006049031f,0xb900654a031f,0xb600654a031e,0xb8006a4b031e,0xb5006a4b031d,0xc0006a4b041d,0xc2006f4c041d,0xbf006f4c041c,0xbb006f4c041b,0xbf006f4c051a,0xbd00744d0519,0xbb006f4c0519,0xb6006f4c0518,0xb2006f4c0517,0xae006f4c0516,0xb2006f4c0616,0xae006f4c0615,0xa9006f4c0614,0xa2006a4b0613,0x9e006a4b0612,0x99006c4a0711,0x94006b4a0710,0x88006a49070e,0x7b006648070c,0x4a0047440805,0x2b001c310c13,0x430030300c15,0x4900342f0c16,0x5b00452f0d17,0x68004e2f0d18,0x6100482e0d18,0x6d00512e0d19,0x78005a2e0d1a,0x8200612e0d1b,0x90006d2e0e1c,0x9a00742e0e1d,0xa8007d2f0e1e,0xac00832f0f1e,0xb00086300f1e,0xbc008e310f1f,0xc00091320f1f,0xc30094330f1f,0xca009c34101f,0xce009f35101f,0xc9009d36101e,0xcc00a037101e,0xcf00a537111e,0xcb00a338111d,0xce00a539111d,0xca00a43a111c]
  | 25 => #[0xc600a23b111b,0xc900a53c111b,0xc400a43c121a,0xc700a73d121a,0xc000a23d1219,0xbc00a03e1218,0xb4009b3e1217,0xb8009f3f1217,0xb1009a3f1216,0xad0098401215,0xa80095401314,0xa30092411313,0x9c008d411312,0x950087411311,0x75006e42140c,0x6d006842140b,0x66006242140a,0x5f005b421409,0x580055421408,0x51004e421407,0x2d002c411403,0x2d002c411503,0x3e1501,0x3c1504,0x3b1606,0x391609,0x38160a,0x15001037160c,0x1d001836160d,0x25001f35160e,0x3a003235160f,0x30002934170f,0x37002f331710,0x48003f331711,0x4f0044321712,0x55004a311713,0x5c004f301714,0x6200542f1715,0x6900592e1716,0x6f005f2d1717,0x7900672c1818,0xb40098291a1e,0xad00932a1a1d,0xa7008f2b1a1c,0xa0008a2c1a1b,0x9c00882d1b1a,0x9500832e1b19,0x8f007e2f1b18,0x940082301b18,0x890079301b17,0x8e007e311b17,0x830074311b16,0x7d006f321b15,0x77006b331b14,0x710066341b13,0x6c0062351b12,0x4e0048391c0d,0x4a00453a1c0c,0x3c00383a1c0b,0x3900353b1c0a,0x2600243c1c08,0xf000e3d1c06,0x3f1c02,0x5300513f1d09]
  | 26 => #[0x5d00593f1d0a,0x6600613f1d0b,0x6e00693f1d0c,0x7700713f1d0d,0x71006c3e1d0d,0x7a00743e1d0e,0x83007b3e1d0f,0x86007e3d1d10,0x8f00863d1d11,0x8a00813c1d11,0x9300893c1d12,0x98008c3b1d13,0xa100943b1d14,0xa500983a1d15,0xae009f3a1d16,0xaa009b391d16,0xb300a3391d17,0xd300b9321e1d,0xd000b6311e1d,0xd600bb301e1e,0xd300b72f1e1e,0xcf00b32b1e1f,0xcc00af2a1e1f,0xc100a72a1e1e,0x2e002e411d03,0x520051431d06,0x650063441d08,0x770074451d0a,0x890084461d0c,0xa10099471d0f,0xa8009f471d10,0xb200a8481d11,0xb900ae481d12,0xc000b4481d13,0xc800b9481d14,0xfe00e0461c1c,0x10400e3451c1d,0x10200e2441c1d,0x10a00e7441c1e,0x10800e5431c1e,0x10500e13e1c1f,0x10300df3d1c1f,0x10000dd3c1c1f,0xfe00da3c1b1f,0xf600d43c1b1e,0xf300d23b1b1e,0xf000cf3a1b1e,0xe800c93a1b1d,0xe400c7391b1d,0xdc00c0391b1c,0xd900be381b1c,0xd000b7381b1b,0xcd00b4371b1b,0xc400ad371b1a,0xbb00a6371b19,0xae009b361b18,0xa40093361b17,0xa30091361a17,0x990089361a16,0x8f0081361a15,0x860079361a14,0x7b0070361a13,0x700066361a12,0x17001338190b]
  | 27 => #[0xa0007391909,0x3a1907,0x3b1905,0x3c1903,0x430043431804,0x61005f451807,0x9e00964a170e,0xa7009d4b170f,0xbf00b14d1712,0x10300dd52161b,0x10900e052161c,0x10700dd52151c,0x11600e453151e,0x11b00e552151f,0x11800df51141f,0x11600de50141f,0x11400d950131f,0x11200d84f131f,0x10a00d54e131e,0x10800d44d131e,0x10000d04c131d,0xf700cc4b131c,0xf500c84b121c,0xf300c64a121c,0xed00c34a121b,0xeb00c249121b,0xe400be49121a,0xe200bd48121a,0xdb00b9481219,0xd900b8471219,0xd200b4471218,0xd000b2461218,0xca00ae461217,0xc800ab461117,0xbf00a5451116,0xb6009e441115,0xaf009a441114,0xac0098431114,0xa50093431113,0x9c008b421112,0x950086421111,0x8d007f421010,0x89007c411010,0x82007641100f,0x7b007141100e,0x70006740100d,0x69006140100c,0x61005b40100b,0x52004d3f100a,0x4900443f0f09,0x40003c3f0f08,0x3700343f0f07,0x2d002b3f0f06,0x2200203f0f05,0x3f0c00,0x400b00,0xc000c400b01,0x160015400b02,0x1f001e400b03,0x270026400b04,0x2f002d400b05,0x370034400b06,0x3d0039400a07,0x4b0045410a08]
  | 28 => #[0x51004b410a09,0x580050410a0a,0x630059420a0b,0x69005e420a0c,0x700062420a0d,0x730066430a0d,0x79006a430a0e,0x7e006943090f,0x81006c44090f,0x87006f440910,0x900074450911,0x950077450912,0x9e007a460913,0xa3007c460914,0xa30075470814,0xa90076470815,0xb00077480816,0xb80078490817,0xbd0078490818,0xc000794a0818,0xc3006c4b0719,0xc8006c4b071a,0xca006f4c071a,0xce006f4c071b,0xd000744d071b,0xd700784e071c,0xde007c4f071d,0xd8007c4f061d,0xd9008150061d,0xde008150061e,0xdf008451061e,0xe3008451061f,0xdd008852051f,0xdf008c53051f,0xd5008c53041f,0xd6009054041f,0xd2008c53041e,0xc5008c53031e,0xc2008c53031d,0xbe008852031c,0xbc008852031b,0xab008852021b,0xa8008451021a,0xa50081500219,0xa1007c4f0218,0x9f007c4f0217,0x83007c4f0117,0x8200784e0116,0x8100744d0115,0x8000744d0114,0x7e006f4c0114,0x7d006f4c0113,0x7a006a4b0112,0x6a006a4b0012,0x6500654a0011,0x600060490010,0x60006049000f,0x5b005b48000f,0x5b005b48000e,0x5b005b48000d,0x55005547000d,0x55005547000c,0x4f004f46000c,0x4f004f46000b]
  | 29 => #[0x4f004f46000a,0x48004845000a,0x480048450009,0x400040440008,0x370037430007,0x370037430006,0x2d002d420005,0x2d002d420004,0x200020410003,0x200020410002,0x400001,0x400000,0x3f0000,0x430017390215,0x52001c3a0216,0x58001d3a0217,0x5e001e3a0218,0x64001f3b0218,0x6900203b0219,0x77002f3b0319,0x7c002f3b031a,0x8100303c031a,0x8600303c031b,0x8a00313d031b,0x8f00313d031c,0x9300323e031c,0x9700323e031d,0x9b00323f031d,0xa600413f041d,0xae004140041e,0xb0004141041e,0xb4004141041f,0xb7004142041f,0xc0005042051f,0xc2005043051f,0xc4005044051f,0xc6005045051f,0xc8005046051f,0xd0005e46061f,0xd2005e47061f,0xcd005e47061e,0xcf005e48061e,0xd7006c49071e,0xd2006c49071d,0xd4006c4a071d,0xcf006c4a071c,0xca006c4a071b,0xcc00794b081a,0xc700794b0819,0xc200794b0818,0xbd00794b0817,0xb800794b0816,0xbb00844b0916,0xb300824a0915,0xae00814a0914,0xa800804a0913,0xa3007f4a0912,0x9b007c490911,0x9d0082490a11,0x980080490a10,0x90007b480a0f,0x8a0078480a0e,0x850075480a0d,0x7c006f470a0c]
  | 30 => #[0x77006c470a0b,0x730068460a0b,0x6e0065460a0a,0x6a0063460b09,0x65005f450b09,0x60005b450b08,0x560052440b07,0x50004d440b06,0x450043430b05,0x390037420b04,0x330033420b03,0x340033420c03,0x250024410c02,0x200020410c01,0x400c00,0x3e0c00,0x3e0c01,0x3d0c02,0x3c0c03,0x3c0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d09,0x370d0a,0x360d0b,0x360e0c,0x350e0c,0x350e0d,0x340e0e,0x330e0f,0x320e10,0x15000c320e11,0x200015310e12,0x2f0022300f13,0x420032300f14,0x3700282f0f14,0x4800372f0f15,0x3e002e2e0f15,0x4f003c2e0f16,0x5500412d0f17,0x62004c2d0f18,0x73005a2d1019,0x6c00552c1019,0x78005e2c101a,0x8400672c101b,0x8e006f2c101c,0x9c007b2c111d,0xa600822c111e,0xaa00852d111e,0xb4008c2d111f,0xb8008f2e111f,0xbb00942e121f,0xbf00972f121f,0xc3009a30121f,0xc6009d31121f,0xca00a032121f,0xcd00a432131f,0xd000a733131f,0xc700a233131e,0xcb00a534131e,0xce00a735131e,0xc600a235131d]
  | 31 => #[0xc900a536131d,0xcd00a837131d,0xc500a337131c,0xc800a638131c,0xca00a938141c,0xc200a438141b,0xc600a739141b,0xc100a43a141a,0xbd00a23b1419,0xb5009c3b1418,0xb800a03c1418,0xb1009a3c1417,0xb4009e3d1417,0xae009a3d1516,0xaa00983e1515,0xa300923e1514,0xa700963f1514,0x9f00903f1513,0x97008a3f1512,0x940088401511,0x8d0082401510,0x85007b40150f,0x86007d40160f,0x82007a41160e,0x7a007341160d,0x73006d41160c,0x6b006641160b,0x63005f41160a,0x5c0058411609,0x540051411608,0x4c004a411607,0x440043411606,0x3c003b411605,0x350034411704,0x230022401703,0x190018401702,0xe000d401701,0x401700,0x3f1700,0x3e1701,0x3e1702,0x3d1703,0x3d1704,0x3c1704,0x3c1805,0x3b1806,0x3a1807,0x3a1808,0x30002391809,0xb000839180a,0x8000638180a,0x14001038180b,0x1c001737180c,0x24001e36180d,0x16000f35180d,0x2b002535180e,0x33002b34180f,0x3a0032331810,0x3c0034331910,0x43003b321911,0x530049321912,0x4b0041311912,0x5a004f311913,0x520047301913]
  | 32 => #[0x600054301914,0x59004d2f1914,0x6700592f1915,0x6e005f2e1916,0x7a006a2e1917,0x7400642d1917,0x81006f2d1918,0x7b006a2c1918,0x8700742c1919,0x90007c2b1a1a,0xbd00a0281b1f,0xb30097281b1e,0xac0092291b1d,0xa3008c291c1c,0xa700902a1c1c,0x9c00872a1c1b,0x9500812b1c1a,0x9900862c1c1a,0x8e007c2c1c19,0x9300812d1c19,0x8700772d1c18,0x8c007b2e1c18,0x8000712e1c17,0x8600762f1c17,0x7a006c2f1c16,0x7f0071301c16,0x730066301c15,0x79006c311c15,0x6d0061311c14,0x730067321c14,0x66005c321c13,0x6d0062331c13,0x600057331c12,0x67005d341c12,0x5a0052341c11,0x54004d351c10,0x4f0048361c0f,0x50004a361d0f,0x4b0045371d0e,0x3c0036371d0d,0x460041381d0d,0x360032381d0c,0x41003d391d0c,0x31002d391d0b,0x2d002a3a1d0a,0x25001b3a1d09,0x1f00173b1d08,0x1800123c1d07,0x11000c3c1d06,0x700053d1d05,0x3d1d04,0x3e1d03,0x3e1d02,0x3f1d01,0x3f1d00,0x401d00,0xe000e401d01,0x1a0019401d02,0x240024401d03,0x2e002d401d04,0x84007c3e1e0f,0x87007f3d1e10,0x9000873d1e11,0x8c00833c1e11]
  | 33 => #[0x94008a3c1e12,0x99008e3b1e13,0xa200963b1e14,0xa700993a1e15,0xb000a13a1e16,0xac009d391e16,0xb500a4391e17,0xb100a1381e17,0xba00a8381e18,0xb600a5371e18,0xbf00ac371e19,0xbc00a9361e19,0xc500b0361e1a,0xc100ad351e1a,0xcb00b4351e1b,0xc700b1341e1b,0xcd00b5331e1c,0xca00b2321e1c,0xcf00b42e1e1e,0xbd00a3291e1e,0xb2009b291e1d,0xa70091291e1c,0x4c0044321d11,0x400033321d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026351d0c,0x330026361d0c,0x2e0022361d0b,0x2a001f371d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d02,0x3e1d01,0x3e1d00,0x200020411d01,0x450044421d05,0x6c0069441d09,0x7e007a451d0b,0x880083461c0c,0x8f0089461c0d,0x990092471c0e,0xa00098471c0f,0xa7009e471c10,0xaf00a4471c11,0xb800ac481c12,0xbf00b2481c13,0xc700b8481c14,0xce00be481c15,0xd500c3481c16,0xdc00c9481c17,0xe400ce481c18,0xe900d2471c19,0xf100d7471c1a,0xf800dc471c1b,0xf600db461c1b,0xf500d8461b1b,0xfc00de461b1c]
  | 34 => #[0xfb00dc451b1c,0x10200e1451b1d,0x10000df441b1d,0x10800e4441b1e,0x10600e3431b1e,0x10c00e6421b1f,0x10b00e5411b1f,0x10900e3401b1f,0x10400df3e1b1f,0x10200dc3e1a1f,0xff00d93d1a1f,0xfc00d73c1a1f,0xf400d23c1a1e,0xf100cf3b1a1e,0xee00cd3a1a1e,0xe600c73a1a1d,0xe300c4391a1d,0xd700bb381a1c,0xcc00b238191b,0xc900af37191b,0xc000a837191a,0xb700a2371919,0xb3009e361919,0xaa0097361918,0xa1008f361917,0x980087361916,0x8e007f361915,0x840077361914,0x7a006e361913,0x6d0062361812,0x620058361811,0x56004d361810,0x5d0055371810,0x51004937180f,0x43003d37180e,0x33002d37180d,0x3f003938180d,0x2e002938180c,0x3a1707,0x3b1706,0x3b1705,0x3c1703,0x3d1702,0x260026411602,0x360035421603,0x3c003b421604,0x490048431605,0x50004e431606,0x550053441606,0x5c0059441607,0x660063451608,0x6d0069451609,0x77007346160a,0x81007c47160b,0x88008147160c,0x8a008348150c,0x90008948150d,0x9a009149150e,0xa0009649150f,0xa300984a150f,0xa9009d4a1510,0xb200a44b1511,0xb800a94b1512,0xbb00ab4c1512]
  | 35 => #[0xc100b04c1513,0xc300b24d1513,0xca00b74d1514,0xc900b44d1414,0xd100bb4e1415,0xd700bf4e1416,0xd900c04f1416,0xe000c44f1417,0xe600c84f1418,0xe800c9501418,0xef00cd501419,0xf700d251141a,0xf500ce51131a,0xfb00d151131b,0x10200d351131c,0x10400d552131c,0x10a00d752131d,0x11000d952131e,0x10e00d452121e,0x11400d652121f,0x11300d551121f,0x11100d450121f,0x10f00ce50111f,0x10d00cd4f111f,0x10500cb4e111e,0x10300ca4d111e,0x10100c44d101e,0xf900c14c101d,0xf700c04b101d,0xf000be4b101c,0xef00bd4a101c,0xe800ba4a101b,0xe600b949101b,0xe000b649101a,0xdb00b0480f1a,0xd500ad480f19,0xd300ac470f19,0xcc00a9470f18,0xca00a7460f18,0xc400a4460f17,0xc200a2450f17,0xbb009e450f16,0xb20098440f15,0xb00095440e15,0xaa0091440e14,0xa7008f430e14,0xa0008b430e13,0x970084420e12,0x90007f420e11,0x8a007a420e10,0x860077410e10,0x7f0072410e0f,0x77006b410d0e,0x6c0062400d0d,0x65005c400d0c,0x5e0056400d0b,0x570050400d0a,0x4f00493f0d0a,0x4700423f0d09,0x3e003a3f0d08,0x3500323f0d07,0x2a00283f0c06,0x1f001d3f0c05,0x11000f3f0c04]
  | 36 => #[0x3f0c03,0x3f0c02,0x3f0c01,0x400800,0xb000b400801,0x140014400802,0x1d001c400803,0x250023400804,0x2d002a400805,0x340030400806,0x3a0034400707,0x470040410708,0x4d0044410709,0x53004941070a,0x5e005142070b,0x64005442070c,0x6a005742070d,0x6e005a43070d,0x73005d43070e,0x76005843060f,0x7a005a44060f,0x7f005b440610,0x87005d450611,0x8d005d450612,0x95005e460613,0x9a005e460614,0x980055470514,0x9d0055470515,0xa4005b480516,0xab0060490517,0xaf0060490518,0xb200654a0518,0xb2006a4b0419,0xb5006a4b041a,0xb7006f4c041a,0xbd00744d041b,0xc300784e041c,0xb800784e031c,0xbc007c4f031d,0xbe008150031d,0xc0008150031e,0xc2008451031e,0xc4008451031f,0xb0008852021f,0xb1008c53021f,0x8c008c53011f,0x90009054011f,0x8c008c53011e,0x8c008c53001e,0x8c008c53001d,0x88008852001c,0x88008852001b,0x84008451001a,0x810081500019,0x7c007c4f0018,0x7c007c4f0017,0x7800784e0016,0x7400744d0015,0x7400744d0014,0x6f006f4c0014,0x6f006f4c0013,0x3e0201,0x3e0202,0x3d0203]
  | 37 => #[0x3d0204,0x3c0205,0x3c0206,0x3b0207,0x3a0309,0x3a030a,0x3a030b,0x3a030c,0x39030d,0x39030e,0x39030f,0x2c0017390410,0x38001f390411,0x420025390412,0x4b0029390413,0x53002d390414,0x5b0030390415,0x62003b390515,0x7000423a0516,0x7700443a0517,0x7d00463a0518,0x8200483b0518,0x8800493b0519,0x8f00553b0619,0x9500563b061a,0x9a00583c061a,0xa000593c061b,0xa3005a3d061b,0xa9005b3d061c,0xad005c3e061c,0xb3005c3e061d,0xb900693e071d,0xbc00693f071d,0xc5006a40071e,0xc7006b41071e,0xcd006b41071f,0xcf006b42071f,0xd4007842081f,0xd6007843081f,0xd8007844081f,0xda007845081f,0xdc007946081f,0xe1008446091f,0xe3008547091f,0xde008447091e,0xe0008548091e,0xe60090490a1e,0xe00090490a1d,0xe200904a0a1d,0xdd00904a0a1c,0xd7008f4a0a1b,0xd700994b0b1a,0xd100984b0b19,0xc000944b0b16,0xc2009b4b0c16,0xba00974a0c15,0xb500954a0c14,0xaf00924a0c13,0xa900904a0c12,0xa1008b490c11,0x9b0088490c10,0x9d008b490d10,0x940085480d0f,0x8e0081480d0e]
  | 38 => #[0x89007d480d0d,0x800076470d0c,0x7a0072470d0b,0x77006e460d0b,0x71006a460d0a,0x6b0065460d09,0x670061450d09,0x62005e450e08,0x580054440e07,0x52004f440e06,0x470045430e05,0x3a0039420e04,0x340033420e03,0x250025410e02,0x200020410e01,0x400f00,0x3f0f00,0x3e0f00,0x3e0f01,0x3d0f02,0x3c0f03,0x3c0f04,0x3b0f05,0x3a0f06,0x3a1006,0x391007,0x391008,0x381009,0x37100a,0x36100b,0x36100c,0x35100c,0x35100d,0x34100e,0x34110e,0x33110f,0x321110,0x2a001f321111,0x310026311112,0x39002c301113,0x4a003b301114,0x4000322f1114,0x5400442f1215,0x4b003c2e1215,0x5a00492e1216,0x61004e2d1217,0x6e00592d1218,0x7a00622d1219,0x74005d2c1219,0x7f00672c121a,0x8b006f2c121b,0x8e00732c131b,0x99007b2c131c,0xa300832c131d,0xad008b2c131e,0xb1008e2d131e,0xb400922d141e,0xbe00992d141f,0xc1009c2e141f,0xc5009f2f141f,0xc900a230141f,0xcc00a531141f,0xcf00a931151f,0xd200ac32151f]
  | 39 => #[0xd600af33151f,0xcd00a933151e,0xd000ac34151e,0xd400af35151e,0xcb00a935151d,0xce00ac36151d,0xd100b036161d,0xd400b337161d,0xcc00ad37161c,0xcf00b038161c,0xc700aa38161b,0xca00ad39161b,0xc500aa3a161a,0xc100a83b1619,0xb800a23b1618,0xbc00a53c1618,0xb4009f3c1617,0xb900a53d1717,0xb1009f3d1716,0xad009c3e1715,0xa500963e1714,0xa9009a3f1714,0xa200943f1713,0x9a008d3f1712,0x97008b401711,0x8f0085401710,0x87007e40170f,0x88007f40180f,0x84007c41180e,0x7c007541180d,0x74006f41180c,0x6d006841180b,0x65006141180a,0x5d0059411809,0x550052411808,0x4d004b411807,0x450043411806,0x3d003c411805,0x350034411804,0x230022401803,0x230023401903,0x190019401902,0xe000e401901,0x3e1902,0x3d1904,0x12000c391a09,0x170010391a0a,0x170010381a0a,0x1c0016381a0b,0x22001d371a0c,0x290024361a0d,0x24001a351a0d,0x30002a351a0e,0x370030341a0f,0x3e0037331a10,0x46003d321a11,0x55004b321a12,0x4d0043311a12,0x5c0051311a13,0x540049301a13,0x620056301a14,0x5b004f2f1a14,0x6b005e2f1b15,0x7200642e1b16]
  | 40 => #[0x7e006f2e1b17,0x7900692d1b17,0x8500742d1b18,0x80006f2c1b18,0x8c00792c1b19,0x9900842a1b1b,0xa5008d2a1b1c,0xa00089291b1c,0xb5009a281c1e,0xc000a3281c1f,0xae0095291c1d,0xb00098291d1d,0xa5008f291d1c,0xa900932a1d1c,0x9e00892a1d1b,0x9700842b1d1a,0x9b00882c1d1a,0x90007e2c1d19,0x9500832d1d19,0x8900792d1d18,0x8e007e2e1d18,0x8200732e1d17,0x8700782f1d17,0x7c006e2f1d16,0x810073301d16,0x750069301d15,0x7b006e311d15,0x6f0063311d14,0x750069321d14,0x68005e321d13,0x6e0064331d13,0x620059331d12,0x69005f341d12,0x5c0053341d11,0x56004e351d10,0x200013d1e04,0x3e1e03,0x3e1e02,0x3f1e01,0xe000e401e01,0x1a0019401e02,0x240024401e03,0x2e002d401e04,0x380037401e05,0x410040401e06,0x4a0048401e07,0x530050401e08,0x5400513f1e09,0x5d005a3f1e0a,0x6600623f1e0b,0x6f006a3f1e0c,0x7800723f1e0d,0x72006c3e1e0d,0x7b00753e1e0e,0xbb00a1291d1e,0xa2008d2b1d1b,0x8b007a2b1d19,0x8400742c1d18,0x7d006e2d1d17,0x7600682e1d16,0x69005d2e1d15,0x6f00632f1d15,0x6100562f1d14,0x68005d301d14]
  | 41 => #[0x5a0050301d13,0x53004a311d12,0x12000d391c07,0xa00073a1c06,0x100013b1c05,0x3c1c04,0x3c1c03,0x3d1c02,0x3e1c01,0x3e1c00,0x200020411c01,0x270026411c02,0x2e002e411c03,0x370036421c03,0x3e003d421c04,0x450044421c05,0x4b004a431c05,0x520050431c06,0x5e005c441c07,0x650062441c08,0x6c0069441c09,0x70006d451c09,0x770073451c0a,0x7e0079451c0b,0x81007c461b0b,0x880082461b0c,0x8f0088461b0d,0x990091471b0e,0xa00097471b0f,0xa7009d471b10,0xae00a3471b11,0xb700ab481b12,0xbe00b1481b13,0xc500b7481b14,0xcd00bc481b15,0xd400c2481b16,0xdb00c7481b17,0xe200cc481b18,0xe800d0471b19,0xe600ce471a19,0xee00d3471a1a,0xf500d8471a1b,0xf300d6461a1b,0xfb00db461a1c,0xf900d9451a1c,0x10100de451a1d,0xff00dd441a1d,0x10600e1441a1e,0x10500e0431a1e,0x10300dd43191e,0x10900e042191f,0x10700df41191f,0x10500dd40191f,0x10200db3f191f,0x10000d93e191f,0xfd00d63d191f,0xfa00d43c191f,0xf200cf3c191e,0xed00c93b181e,0xea00c73a181e,0xe200c13a181d,0xdf00be39181d,0xd300b638181c,0xcb00b038181b]
  | 42 => #[0xc700ac37181b,0xbe00a637181a,0xb5009f371819,0xb4009d371719,0xb00099361719,0xa70092361718,0x9d008b361717,0x940083361716,0x8a007b361715,0x810073361714,0x76006a361713,0x6c0060361712,0x5e0054361611,0x520049361610,0x5a0051371610,0x4e004537160f,0x40003937160e,0x3b003538160d,0x3a1507,0x3b1506,0x3b1505,0x3c1503,0x3d1502,0x401400,0xd000d401401,0x260025411402,0x350035421403,0x3c003b421404,0x490047431405,0x4f004d431406,0x540052441406,0x5b0058441407,0x660062451408,0x6c0068451409,0x75007046130a,0x7f007947130b,0x85007e47130c,0x89008148130c,0x8f008648130d,0x98008e49130e,0x9e009349130f,0xa100954a130f,0xa7009a4a1310,0xb000a14b1311,0xb600a64b1312,0xb700a64c1212,0xbd00aa4c1213,0xc000ac4d1213,0xc600b04d1214,0xce00b54e1215,0xd400b94e1216,0xd600bb4f1216,0xdd00be4f1217,0xe300c14f1218,0xe500c3501218,0xeb00c6501219,0xe900c2501119,0xf100c551111a,0xf700c851111b,0xfe00ca51111c,0xff00cb52111c,0x10500cd52111d,0x10300c752101d,0x10900c852101e]
  | 43 => #[0x10f00c952101f,0x10c00c2520f1f,0x10b00c1510f1f,0x10900c1500f1f,0x10700c04f0f1f,0x10400b84f0e1f,0xfd00b74e0e1e,0xfb00b64d0e1e,0xf300b44c0e1d,0xee00ac4b0d1d,0xe800ab4b0d1c,0xe600aa4a0d1c,0xe000a84a0d1b,0xde00a7490d1b,0xd800a6490d1a,0xd600a4480d1a,0xd000a2480d19,0xce00a1470d19,0xc50099470c18,0xc30098460c18,0xbd0095460c17,0xbb0094450c17,0xb40091450c16,0xac008c440c15,0xa50089440c14,0xa30087430c14,0x9c0083430c13,0x9a007f430b13,0x910079420b12,0x8b0076420b11,0x840072420b10,0x81006f410b10,0x7a006a410b0f,0x740066410b0e,0x69005d400b0d,0x68005b400a0d,0x610056400a0c,0x5a0051400a0b,0x53004b400a0a,0x4b00433f0a0a,0x43003d3f0a09,0x3a00363f0a08,0x32002e3f0a07,0x2800253f0a06,0x1c001a3f0905,0xc000a3f0904,0x3f0903,0x3f0902,0x3f0901,0x400500,0xa000a400501,0x130012400502,0x1b0019400503,0x220020400504,0x290025400505,0x30002b400506,0x34002c400407,0x420036410408,0x470038410409,0x4d003a41040a,0x57003e42040b,0x5c003f42040c,0x61004042040d,0x62003743030d]
  | 44 => #[0x66003743030e,0x6b003743030f,0x6e004044030f,0x730040440310,0x7a0048450311,0x7f0048450312,0x86004f460313,0x8a004f460314,0x840055470214,0x870055470215,0x8c005b480216,0x920060490217,0x950060490218,0x9700654a0218,0x81006a4b0119,0x81006a4b011a,0x82006f4c011a,0x8300744d011b,0x8400784e011c,0x7800784e001c,0x7c007c4f001d,0x81008150001d,0x81008150001e,0x84008451001e,0x84008451001f,0x88008852001f,0x8c008c53001f,0x90009054001f,0x89006a4b0212,0x8300654a0211,0x7d0060490210,0x7a006049020f,0x77005b48020f,0x73005b48020e,0x70005b48020d,0x6d005547020d,0x69005547020c,0x6a004f46030c,0x62004f46030a,0x5e004845030a,0x5a0048450309,0x510040440308,0x470037430307,0x430037430306,0x38002f420305,0x34002e420304,0x3e0501,0x3e0502,0x3d0503,0x3d0504,0x3c0505,0x3c0506,0x3b0507,0x3b0608,0x3b0609,0x3a0609,0x3a060a,0x3a060b,0x800023a060c,0x39060d,0x21001339060e,0x28001b39070e,0x36002639070f,0x41002f390710]
  | 45 => #[0x4c0037390711,0x55003d390712,0x5e0043390713,0x660048390714,0x6e004c390715,0x730053390815,0x80005b3a0816,0x87005f3a0817,0x8e00623a0818,0x9300653b0818,0x9900683b0819,0x9e00703b0919,0xa500723b091a,0xa900753c091a,0xaf00773c091b,0xb300793d091b,0xb9007b3d091c,0xbd007c3e091c,0xc3007e3e091d,0xc800873e0a1d,0xcb00883f0a1d,0xd4008b400a1e,0xd6008c410a1e,0xdc008c410a1f,0xde008d420a1f,0xe20096420b1f,0xe40097430b1f,0xe60098440b1f,0xe80099450b1f,0xea0099460b1f,0xee00a2460c1f,0xf000a3470c1f,0xea00a2470c1e,0xec00a3480c1e,0xed00a3490c1e,0xe700a2490c1d,0xeb00aa490d1d,0xed00ab4a0d1d,0xdc00a84b0d1a,0xd900ac4b0e19,0xc700a54b0e16,0xbf00a04a0e15,0xb9009d4a0e14,0xba00a14a0f14,0xb4009d4a0f13,0xae009a4a0f12,0xa60094490f11,0xa00090490f10,0x970089480f0f,0x910085480f0e,0x8c008248100d,0x83007a47100c,0x7d007647100b,0x79007246100b,0x73006d46100a,0x6d0068461009,0x690064451009,0x63005f451008,0x590056441007,0x530050441006,0x480046431105,0x3b003a421104,0x350034421103,0x250025411102]
  | 46 => #[0x200020411101,0x3e1100,0x3e1201,0x3d1202,0x3c1203,0x3c1204,0x3b1205,0x3a1206,0x391207,0x391208,0x381209,0x37120a,0x37130a,0x36130b,0x36130c,0x35130c,0x35130d,0x34130e,0x33130f,0x16000e321310,0x320028321311,0x39002e311312,0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x5200442e1415,0x6100502e1416,0x6700552d1417,0x7400602d1418,0x80006a2d1419,0x7a00652c1419,0x7d00682c1519,0x8900722c151a,0x94007b2c151b,0x9e00832c151c,0xa9008b2c151d,0xb600962c161e,0xba00992d161e,0xc300a02d161f,0xc700a42e161f,0xcb00a72f161f,0xce00aa30161f,0xd100ad30171f,0xd400b031171f,0xd700b332171f,0xdb00b633171f,0xd200b033171e,0xd500b334171e,0xd800b635171e,0xd000b035171d,0xd300b336171d,0xd500b636181d,0xd800b937181d,0xd000b337181c,0xce00b339181b,0xc900b03a181a,0xc400ad3b1819,0xbc00a63b1818,0xc000aa3c1818,0xb700a43c1817,0xbb00a73d1817,0xb400a33d1916,0xb000a03e1915]
  | 47 => #[0xa8009a3e1914,0xac009d3f1914,0xa400973f1913,0x9c00903f1912,0x99008e401911,0x910087401910,0x89008140190f,0x85007d41190e,0x7d007641190d,0x75006f41190c,0x6d006841190b,0x6e0069411a0b,0x660062411a0a,0x5e005b411a09,0x560053411a08,0x4e004c411a07,0x460044411a06,0x3e003d411a05,0x360035411a04,0x230023401a03,0x190019401a02,0x3e1b01,0x3d1b03,0x1e0015381b0a,0x27001f371b0c,0x2b0026361b0d,0x2b001f351b0d,0x32002c351b0e,0x390033341b0f,0x410039331b10,0x48003f321b11,0x590050321c12,0x510048311c12,0x600055311c13,0x58004e301c13,0x66005b301c14,0x5f00542f1c14,0x6d00612f1c15,0x7400662e1c16,0x7b006c2d1c17,0x8200722c1c18,0xb7009d281d1e,0xc200a6281d1f,0x8400762e1e17,0x89007b2f1e17,0x7d00702f1e16,0x830075301e16,0x77006b301e15,0x7c0070311e15,0x700065311e14,0x76006b321e14,0x6a0060321e13,0x700066331e13,0x63005a331e12,0x6a0061341e12,0x5d0055341e11,0x570050351e10,0x52004b361e0f,0x4c0046371e0e,0x3d0038371e0d,0x470042381e0d,0x380033381e0c,0x42003e391e0c,0x34002f391e0b]
  | 48 => #[0x2f002b3a1e0a,0x2a00203a1e09,0x24001b3b1e08,0x1e00163c1e07,0x1600113c1e06,0xd000a3d1e05,0xcd00b22e1d1e,0x67005a2e1c15,0x4a0042321c11,0x3b0031321c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x2d0021351c0c,0x2d0021361c0c,0x28001e361c0b,0x24001a371c0a,0x1f0016381c09,0x180012381b09,0x12000d391b08,0xc0008391b07,0x400033a1b06,0x3c1b03,0x3d1b02,0x3e1b00,0x200020411b01,0x270026411b02,0x2e002e411b03,0x370036421b03,0x3d003d421b04,0x450044421b05,0x4b004a431b05,0x520050431b06,0x5e005b441b07,0x640061441a08,0x6b0068441a09,0x6f006c451a09,0x760072451a0a,0x7d0078451a0b,0x80007b461a0b,0x870081461a0c,0x8e0087461a0d,0x980090471a0e,0x9f0096471a0f,0xa6009c471a10,0xad00a2471a11,0xb600aa481a12,0xbd00af481a13,0xbc00ae481913,0xc300b3481914,0xca00b9481915,0xd100be481916,0xd900c3481917,0xe000c8481918,0xe500cb471919,0xec00d047191a,0xf400d547191b,0xf200d446191b,0xf900d846191c,0xf700d646181c,0xf600d445181c,0xfd00d845181d,0xfb00d744181d,0x10300db44181e]
  | 49 => #[0x10100da43181e,0x10700dd42181f,0x10500db41181f,0x10100d640171f,0xfe00d43f171f,0xfc00d23e171f,0xf900d03d171f,0xf600cd3c171f,0xee00c93c171e,0xeb00c63b171e,0xe900c33b161e,0xe600c03a161e,0xde00bb3a161d,0xdb00b839161d,0xc300a737161b,0xba00a037161a,0xb2009a371619,0xb00097371519,0xac0094361519,0xa3008d361518,0x9a0086361517,0x90007e361516,0x870076361515,0x7d006e361514,0x730065361513,0x66005a361412,0x5b0050361411,0x4e0045361410,0x56004d371410,0x4a004137140f,0x3b003437140e,0x37003138140d,0x39130a,0x391309,0x3a1308,0x3a1307,0x3b1305,0x3c1303,0x3d1302,0x3f1200,0x401200,0x260025411202,0x350034421203,0x3b003a421204,0x480047431205,0x4e004c431206,0x540052441206,0x590056441107,0x640060451108,0x6a0065451109,0x74006e46110a,0x7e007747110b,0x84007c47110c,0x87007f48110c,0x8d008448110d,0x96008b49110e,0x9b008e49100f,0x9e00904a100f,0xa400954a1010,0xac009b4b1011,0xb2009f4b1012,0xb500a14c1012,0xbb00a54c1013,0xbd00a74d1013]
  | 50 => #[0xc300aa4d1014,0xcb00af4e1015,0xc900ac4e0f15,0xcf00ae4e0f16,0xd100b04f0f16,0xd700b24f0f17,0xdd00b54f0f18,0xdf00b6500f18,0xe500b8500f19,0xed00bb510f1a,0xeb00b5510e1a,0xf000b6510e1b,0xf600b7510e1c,0xf800b8520e1c,0xfe00b8520e1d,0x10400b9520e1e,0x10100b1520d1e,0x10600b1520d1f,0x10500b1510d1f,0x10100a7510c1f,0xff00a7500c1f,0xfe00a64f0c1f,0xf600a64e0c1e,0xf3009c4e0b1e,0xf1009c4d0b1e,0xea009b4c0b1d,0xe8009b4b0b1d,0xe2009a4b0b1c,0xde00904b0a1c,0xd5008f490a1b,0xcf008e490a1a,0xcd008d480a1a,0xc8008d480a19,0xc5008c470a19,0xc0008b470a18,0xbd008a460a18,0xba0081460918,0xb40080460917,0xb2007f450917,0xac007e450916,0xa4007b440915,0x9e0079440914,0x9b0077430914,0x950075430913,0x92006e430813,0x8a006a420812,0x840068420811,0x7e0065420810,0x7a0062410810,0x74005f41080f,0x6e005c41080e,0x64005440080d,0x61005040070d,0x5b004c40070c,0x54004840070b,0x4e004440070a,0x45003b3f070a,0x3e00363f0709,0x36002f3f0708,0x2d00283f0707,0x2400203f0706,0x1700143f0605,0x3f0604,0x3f0603]
  | 51 => #[0x3f0602,0x3f0601,0x3f0300,0x400200,0x90008400201,0x10000f400202,0x170014400203,0x1d0018400204,0x23001b400205,0x29001d400206,0x290011400107,0x360020410108,0x3a0020410109,0x3e002041010a,0x48002d42010b,0x4b002d42010c,0x4f002d42010d,0x37003743000d,0x37003743000e,0x37003743000f,0x40004044000f,0x400040440010,0x480048450011,0x480048450012,0x4f004f460013,0x4f004f460014,0x550055470014,0x550055470015,0x5b005b480016,0x600060490017,0x600060490018,0x6500654a0018,0x6a006a4b0019,0x6a006a4b001a,0x6f006f4c001a,0x6f006f4c001b,0x7400744d001b,0xb0008c53021e,0xaf008c53021d,0xac008852021c,0xb8008451031a,0xb30081500319,0xae007c4f0318,0xab007c4f0317,0xad00784e0416,0xa700744d0415,0xa0006f4c0414,0x96006a4b0412,0x9a006a4b0512,0x9300654a0511,0x8c0060490510,0x87006049050f,0x84005b48050f,0x80005b48050e,0x7b005b48050d,0x78005547050d,0x73005547050c,0x72005a46060c,0x69005846060a,0x64005545060a,0x600053450609,0x56004c440608,0x4c0045430607,0x470041430606]
  | 52 => #[0x3c0039420705,0x370035420704,0x290027410703,0x230023410702,0xb000b400701,0x400700,0x3f0700,0x3e0701,0x3e0801,0x3e0802,0x3d0803,0x3d0804,0x3c0805,0x3c0806,0x3b0807,0x3b0908,0x3b0909,0x3a0909,0x3a090a,0x3a090b,0x23001a3a090c,0x22001939090d,0x32002739090e,0x36002b390a0e,0x430035390a0f,0x4e003e390a10,0x580046390a11,0x61004d390a12,0x6a0053390a13,0x720059390a14,0x7a005f390a15,0x7e0064390b15,0x8b006d3a0b16,0x9200723a0b17,0x9a00763a0b18,0x9e00793b0b18,0xa5007d3b0b19,0xa900823b0c19,0xb000863b0c1a,0xb400893c0c1a,0xbb008c3c0c1b,0xbe008f3d0c1b,0xc500923d0c1c,0xc900943e0c1c,0xcf00963e0c1d,0xd200983f0c1d,0xd6009f3f0d1d,0xe000a3400d1e,0xe200a4410d1e,0xe800a6410d1f,0xea00a7420d1f,0xec00a8430d1f,0xef00af430e1f,0xf100b0440e1f,0xf300b1450e1f,0xf500b2460e1f,0xf700b3470e1f,0xfa00b9470f1f,0xf300b8470f1e,0xf500b9480f1e,0xf700ba490f1e,0xf000b8490f1d,0xf200b94a0f1d,0xec00b74a0f1c]
  | 53 => #[0xe400b94b101a,0xdd00b64b1019,0xd700b34b1018,0xd900b74b1118,0xd300b44b1117,0xcc00b04b1116,0xc400ab4a1115,0xbd00a74a1114,0xb700a34a1113,0xb1009f4a1112,0xb200a14a1212,0xaa009a491211,0xa30096491210,0x9a008f48120f,0x94008a48120e,0x8e008548120d,0x85007d47120c,0x7e007847120b,0x7b007546120b,0x75006f46120a,0x6f006b461309,0x6b0067451309,0x650062451308,0x5a0058441307,0x540052441306,0x480047431305,0x3c003b421304,0x350035421303,0x260025411302,0x200020411301,0x3f1400,0x3e1400,0x3e1401,0x3d1402,0x3c1403,0x3c1404,0x3b1405,0x3a1406,0x391407,0x391508,0x381509,0x37150a,0x36150b,0x36150c,0x35150c,0x35150d,0x34150e,0x15000e33150f,0x210019321510,0x3c0032321611,0x430038311612,0x4a003e301613,0x59004c301614,0x5100442f1614,0x6000512f1615,0x58004a2e1615,0x6600572e1616,0x6d005c2d1617,0x8800732d1719,0x82006e2c1719,0x8e00782c171a,0x9900812c171b,0xa4008a2c171c,0xae00922c171d]
  | 54 => #[0xbb009d2c181e,0xbf00a02d181e,0xc900a72d181f,0xcc00ab2e181f,0xd000ae2f181f,0xd300b130181f,0xd600b431181f,0xd900b731191f,0xdc00ba32191f,0xdf00bd33191f,0xd600b633191e,0xd900b934191e,0xdd00bc35191e,0xd400b635191d,0xd700b936191d,0xda00bc37191d,0xd200b537191c,0xd500b838191c,0xd200b8391a1b,0xcc00b43a1a1a,0xc700b13b1a19,0xbf00ab3b1a18,0xc300ae3c1a18,0xba00a83c1a17,0xbe00ab3d1a17,0xb600a53d1a16,0xb100a23e1a15,0xa9009b3e1a14,0xad009f3f1a14,0xa500983f1a13,0x9d00923f1a12,0x9e00933f1b12,0x9b0091401b11,0x93008a401b10,0x8b0083401b0f,0x86007f411b0e,0x7e0078411b0d,0x760071411b0c,0x6f006a411b0b,0x670063411b0a,0x5f005b411b09,0x570054411b08,0x4e004c411b07,0x460045411b06,0x3e003d411b05,0x360035411b04,0x3d1c03,0x100013c1c05,0xa00073b1c06,0x12000d3a1c07,0x1900123a1c08,0x1f0016391c09,0x24001a391c0a,0x24001a381c0a,0x28001e381c0b,0x2d0022371c0c,0x310028361c0d,0x34002f351c0e,0x3b0035341c0f,0x43003b331c10,0x45003d331d10,0x5b0052321d12,0x610057311d13,0xc400a9281e1f]
  | 55 => #[0xb900a0281e1e,0x9700852d1e19,0x9000802e1e18,0xba00a7361d19,0xc800b0321d1c,0xce00b02c1c1f,0xcb00ad2b1c1f,0xc700aa2a1c1f,0xbd00a22a1c1e,0xb9009e291c1e,0xa0008b2b1c1b,0x8700752b1b19,0x6500582e1b15,0x5d00522f1b14,0x640059301b14,0x56004c301b13,0x4f0046311b12,0x35002e321b10,0x320026331b0f,0x2e0021341b0e,0x200017351a0c,0x200017361a0c,0x1c0014361a0b,0x170010371a0a,0x12000c381a09,0xc0008391a08,0x50003391a07,0x3a1a06,0x3b1a05,0x3c1a04,0x3e1a00,0x200020411901,0x260026411902,0x2e002d411903,0x360036421903,0x3d003c421904,0x440043421905,0x4a0049431905,0x51004f431906,0x5d005b441907,0x640061441908,0x6b0067441909,0x6f006b451909,0x75007145190a,0x7c007745190b,0x80007b46190b,0x86008146190c,0x86008046180c,0x8d008646180d,0x96008e47180e,0x9d009447180f,0xa4009a471810,0xab009f471811,0xb400a7481812,0xbb00ac481813,0xc200b2481814,0xc900b7481815,0xd000bc481816,0xcf00ba481716,0xd600bf481717,0xdd00c4481718,0xe200c7471719,0xe900cb47171a,0xf000d047171b]
  | 56 => #[0xee00ce46171b,0xf600d346171c,0xf200ce45161c,0xf900d245161d,0xf700d144161d,0xff00d544161e,0xfd00d343161e,0x10300d642161f,0x10100d441161f,0xfd00cf40151f,0xfa00cd3f151f,0xf700cb3e151f,0xf400c83d151f,0xf100c63c151f,0xea00c23c151e,0xe400bb3b141e,0xe100b93a141e,0xd900b43a141d,0xd600b139141d,0xbc009d37131b,0xb4009737131a,0xab0091371319,0xa7008e361319,0x9e0087361318,0x950080361317,0x8c0079361316,0x830071361315,0x81006e361215,0x770067361214,0x6d005e361213,0x620055361212,0x56004b361211,0x4a0040361210,0x520048371210,0x46003d37120f,0x37002f37120e,0x24001d37120d,0x30002938110d,0x1b001538110c,0x38110b,0x39110a,0x391109,0x3a1108,0x3a1107,0x3b1106,0x3b1105,0x3b1005,0x3c1004,0x3c1003,0x3d1003,0x3d1002,0x3e1001,0x3f1000,0x401000,0xd000d401001,0x250025410f02,0x340034420f03,0x3a0039420f04,0x470045430f05,0x4d004b430f06,0x520050440f06,0x580055440f07,0x63005f450f08,0x690064450f09]
  | 57 => #[0x72006b460e0a,0x7b0073470e0b,0x810077470e0c,0x84007b480e0c,0x8a007f480e0d,0x930086490e0e,0x98008a490e0f,0x9b008c4a0e0f,0xa100904a0e10,0xa900964b0e11,0xa800934b0d11,0xae00964b0d12,0xb000984c0d12,0xb6009b4c0d13,0xb8009c4d0d13,0xbe009f4d0d14,0xc600a34e0d15,0xcb00a54e0d16,0xcd00a64f0d16,0xd300a84f0d17,0xd100a14f0c17,0xd600a24f0c18,0xd800a3500c18,0xde00a4500c19,0xe500a5510c1a,0xeb00a6510c1b,0xf000a6510c1c,0xef009c520b1c,0xf4009d520b1d,0xfa009d520b1e,0xf60091520a1e,0xfb0091520a1f,0xf90091510a1f,0xf5008551091f,0xf3008550091f,0xf100854f091f,0xeb00854e091e,0xe600794e081e,0xe400794d081e,0xdd00794c081d,0xdb00794b081d,0xd600794b081c,0xd1006c4b071c,0xc8006c49071b,0xc3006c49071a,0xc1006c48071a,0xbc006c480719,0xba006c470719,0xb5006c470718,0xb2006b460718,0xae005e460618,0xa9005e460617,0xa6005e450617,0xa1005e450616,0x99005d440615,0x94005d440614,0x91005c430614,0x8c005c430613,0x88004f430513,0x7f004e420512,0x7a004e420511,0x75004d420510,0x71004c410510,0x6b004b41050f]
  | 58 => #[0x66004941050e,0x5c004440050d,0x58003c40040d,0x52003a40040c,0x4d003840040b,0x47003640040a,0x3d002e3f040a,0x36002a3f0409,0x2e00253f0408,0x26001f3f0407,0x1900133f0306,0xc00083f0305,0x3f0304,0x3f0303,0x3f0302,0x3f0301,0x400002,0x400003,0x400004,0x400005,0x400006,0x400007,0x200020410008,0x200020410009,0x20002041000a,0x2d002d42000b,0x2d002d42000c,0x2d002d42000d,0xa700784e021c,0xaa007c4f021d,0xab008150021d,0xad008150021e,0xae008451021e,0xc5008852031f,0xc7008c53031f,0xdb008c53051e,0xd8008c53051d,0xd2008852051c,0xd9008852061c,0xd5008852061b,0xcf008451061a,0xc90081500619,0xc2007c4f0618,0xc7007c4f0718,0xbb00784e0716,0xb400744d0715,0xad006f4c0714,0xa300784b0812,0x9c00764a0811,0x940074490810,0x8f007349080f,0x8c007148080f,0x87006f48080e,0x82006d48080d,0x7e006b47080d,0x79006947080c,0x77006946090c,0x72006646090b,0x6d006346090a,0x69005f45090a,0x63005b450909,0x590053440908,0x4f004a430907,0x490046430906]
  | 59 => #[0x3e003c420a05,0x380037420a04,0x2a0029410a03,0x240024410a02,0xc000c400a01,0x400a00,0x3f0a00,0x3e0a01,0x3e0b01,0x3e0b02,0x3d0b03,0x3d0b04,0x3c0b05,0x3c0b06,0x3b0b07,0x3b0c08,0x3b0c09,0x3a0c09,0x3a0c0a,0x1c00153a0c0b,0x2e00263a0c0c,0x2f0026390c0d,0x3d0033390c0e,0x49003d390c0f,0x560049390d10,0x600051390d11,0x6a0059390d12,0x730060390d13,0x7b0066390d14,0x84006c390d15,0x9100763a0d16,0x93007a3a0e16,0x9b007f3a0e17,0xa300843a0e18,0xa700883b0e18,0xaf008c3b0e19,0xb600913b0e1a,0xba00943c0e1a,0xc100973c0e1b,0xc7009f3d0f1b,0xcf00a33d0f1c,0xd200a53e0f1c,0xd900a83e0f1d,0xdc00ab3f0f1d,0xe600af400f1e,0xe900b540101e,0xeb00b641101e,0xf200b941101f,0xf400ba42101f,0xf500bb43101f,0xf700bd44101f,0xfc00c345111f,0xfe00c446111f,0xff00c547111f,0xf900c347111e,0xfa00c448111e,0xfd00c948121e,0xff00ca49121e,0xf800c849121d,0xfa00c94a121d,0xea00c54b131a,0xe300c24b1319,0xdd00be4b1318,0xd600ba4b1317]
  | 60 => #[0xd000b64b1316,0xc700b04a1315,0xc000ac4a1314,0xc200ae4a1414,0xbb00aa4a1413,0xb500a54a1412,0xac009e491411,0xa50099491410,0x9c009248140f,0x96008d48140e,0x90008748140d,0x86007f47140c,0x87008047150c,0x81007b47150b,0x7d007746150b,0x77007246150a,0x70006c461509,0x6c0069451509,0x660063451508,0x5b0059441507,0x550053441506,0x490048431505,0x3c003b421504,0x360035421503,0x200020411601,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x3b1605,0x3a1606,0x3a1706,0x391707,0x391708,0x381709,0x37170a,0x5000336170b,0xa000636170c,0xa000635170c,0xe000935170d,0x12000c34170e,0x1f001833170f,0x290022321710,0x410038321811,0x48003e311812,0x4f0044301813,0x5e0052301814,0x56004a2f1814,0x6500572f1815,0x5e00502e1815,0x6b005c2e1816,0x7200622d1817,0x8a00762d1819,0xa900902c191c,0xb300982c191d,0xbd00a02c191e,0xc100a32d191e,0xcd00ae2d1a1f,0xd100b12e1a1f,0xd400b42f1a1f,0xd800b7301a1f]
  | 61 => #[0xdb00ba311a1f,0xde00bd321a1f,0xe100c0331a1f,0xd800b9331a1e,0xdb00bc341a1e,0xde00bf341b1e,0xe100c2351b1e,0xd800bb351b1d,0xdb00be361b1d,0xde00c1371b1d,0xd500bb371b1c,0xd300ba391b1b,0xc900b33b1b19,0xc100ad3b1b18,0xc400b03c1b18,0xbc00aa3c1b17,0xbf00ad3d1b17,0xb700a73d1b16,0xb400a53e1c15,0xac009e3e1c14,0xb000a23f1c14,0xa8009b3f1c13,0xa000953f1c12,0x9c0092401c11,0x94008b401c10,0x8c0084401c0f,0x870080411c0e,0x7f0079411c0d,0x770072411c0c,0x6f006b411c0b,0x670064411c0a,0x5f005c411c09,0x570055411c08,0x4f004d411c07,0x470045411c06,0x3e003d411c05,0x360035411c04,0x3d1d03,0x700053c1d05,0x11000c3b1d06,0x1800123a1d07,0x1f00173a1d08,0x25001b391d09,0x2a001f391d0a,0x2a001f381d0a,0x2e0022381d0b,0x330026371d0c,0x36002a361d0d,0x3a0031351d0e,0x3d0037341d0f,0xb300a1371c18,0xb900a5361c19,0xc200ac361c1a,0xbe00a9351c1a,0xc700b0351c1b,0xc400ac341c1b,0xca00b0331c1c,0xc600ad321c1c,0xd000b4321c1d,0xcc00b1311c1d,0xd200b5301c1e,0xcf00b22f1c1e,0xcb00af2e1c1e,0xd500b72e1c1f]
  | 62 => #[0xd200b32d1c1f,0xd000b12d1b1f,0xcc00ad2c1b1f,0xc900aa2b1b1f,0xc500a72a1b1f,0xba009f2a1b1e,0xb7009b291b1e,0x8400722b1a19,0x8a00772c1a19,0x7d006c2c1a18,0x8300722d1a18,0x7700672d1a17,0x7000612e1a16,0x6200552e1a15,0x69005c2f1a15,0x300028321910,0x27002033190f,0x21001734190e,0x1d001435190d,0x19001235190c,0x19001236190c,0x15000e36190b,0x10000b37190a,0xa0007381909,0x40003391908,0x391807,0x3a1806,0x3b1805,0x3c1804,0x3c1803,0x3d1802,0x3e1801,0x3e1800,0x3f1800,0x200020411801,0x2e002d411803,0x360035421703,0x3d003c421704,0x440042421705,0x4a0048431705,0x50004f431706,0x5c005a441707,0x630060441708,0x690066441709,0x6d006a451709,0x74007045170a,0x7b007645170b,0x7e007946170b,0x85007f46170c,0x8c008546170d,0x95008c47160e,0x9b009247160f,0xa20097471610,0xa9009c471611,0xb200a4481612,0xb900a9481613,0xc000ae481614,0xc700b3481615,0xcd00b8481616,0xcc00b6481516,0xd300ba481517,0xda00bf481518,0xdf00c1471519,0xe600c647151a]
  | 63 => #[0xed00ca47151b,0xeb00c846151b,0xf200cc46151c,0xf000c946141c,0xee00c745141c,0xf500cb45141d,0xf300c944141d,0xfa00cd44141e,0xf900cc43141e,0xfe00ce42141f,0xfc00c942131f,0xfa00c841131f,0xf800c740131f,0xf500c53f131f,0xf200c23e131f,0xef00c03d131f,0xed00bc3d121f,0xea00ba3c121f,0xe200b63c121e,0xdf00b33b121e,0xdc00b13a121e,0xd400ac3a121d,0xd100aa39121d,0xc600a238121c,0xb7009637111b,0xaf009037111a,0xa7008a371119,0xa20087361119,0x9a0080361118,0x8e0076361017,0x850070361016,0x7c0068361015,0x720061361014,0x680058361013,0x5d004f361012,0x4f0042360f11,0x420037360f10,0x4b0040370f10,0x3e0034370f0f,0x2e0026370f0e,0x160010370f0d,0x2a0023380f0d,0x11000b380f0c,0x380f0b,0x390e0a,0x390e09,0x3a0e08,0x3a0e07,0x3b0e06,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e03,0x3d0d02,0x3e0d01,0x3f0d00,0x400d00,0xc000c400d01,0x250024410d02,0x340033420d03,0x3a0038420d04,0x390038420c04,0x460044430c05,0x4b0048430c06]
  | 64 => #[0x51004e440c06,0x560053440c07,0x61005c450c08,0x660060450c09,0x700068460c0a,0x790070470c0b,0x7f0074470c0c,0x810075480b0c,0x860078480b0d,0x8f007e490b0e,0x940081490b0f,0x9700844a0b0f,0x9c00864a0b10,0xa5008b4b0b11,0xaa008d4b0b12,0xab00894c0a12,0xb0008b4c0a13,0xb2008c4d0a13,0xb8008d4d0a14,0xbf008f4e0a15,0xc4008f4e0a16,0xc600904f0a16,0xcc00904f0a17,0xd100904f0a18,0xd00085500918,0xd50085500919,0xdc008551091a,0xe1008551091b,0xe6008551091c,0xe3008852081c,0xe8008852081d,0xed008852081e,0xe7008852071e,0xec008852071f,0xea008451071f,0xe2008150061f,0xe0007c4f061f,0xda00784e061e,0xd300784e051e,0xd100744d051e,0xcb006f4c051d,0xc9006a4b051d,0xc5006a4b051c,0xbd006a4b041c,0xb5006049041b,0xb1006049041a,0xaf005b48041a,0xab005b480419,0xa80055470419,0x9c0055470318,0x99004f460318,0x96004f460317,0x930048450317,0x8f0048450316,0x880040440315,0x840040440314,0x810037430314,0x7c0037430313,0x740037430213,0x6c002d420212,0x68002d420211,0x64002d420210,0x600022410210,0x5c002241020f]
  | 65 => #[0x57002241020e,0x4d002140020d,0x44001140010d,0x40001140010c,0x3b001140010b,0x37001140010a,0x2a000f3f010a,0x24000e3f0109,0x1d000c3f0108,0x1500093f0107,0x3f0006,0x3f0005,0x3f0004,0x3f0003,0x3f0002,0x3f0001]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 4176 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4160 : ∀ i : Fin 16, validPacked (4160+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4176) : validPacked i := by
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
  have hh := validCert_4160 ⟨i-4160,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,36,800,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x17001700160015001400130013001200110010000f000e000d000d000c000b,0x210021002100200020001f001f001e001d001d001c001c001b001a00190018,0x2a002a00290029002900280027002700260026002500240024002300220022,0x2f002f002f002f002f002e002e002e002e002d002d002d002d002d002c002b,0x3600360035003500340034003400340033003100310031003200310030002f,0x42004100400040003f003e003d003c003b003b003a00390039003900380037,0x50004f004e004d004c004b004a004900480047004600460045004500440043,0x5e005d005d005c005b005a0059005800570056005500540053005200520051,0x690068006800670066006600650064006400630062006100600060005f005f,0x7500740074007300730072007100710070006f006e006d006d006c006b006a,0x7e007e007e007d007c007b007b007b007a007a007900780077007700760075,0x8700870087008600860085008500850084008300830082008100810080007f,0x8e008e008d008d008d008c008c008b008b008b008a008a008a008900880088,0x9600960095009400940093009200920091009100910090008f008f008f008e,0x9e009d009c009c009b009b009a009a009a0099009900980098009700960096,0xa900a800a800a700a600a500a400a300a200a200a100a100a000a0009f009f,0xb100b000af005900590057005600ae0054005300ad00ac00ab00ab00aa00aa,0xbd00bd00bc00bc00bb00ba00b900b800b700b600b500b500b400b400b300b2,0xca00c900c800c800c700c700c600c500c400c300c200c100c000c000bf00be,0xd300d200d200d100d100d000d000cf00cf00ce00cd00cc00cc00cb00cb00ca,0xdb00d900d900da00d900d800d800d800d800d700d600d500d400d400d300d3,0xe100e000e000e000df00de00de00de00dd00dd00dd00dc00db00db00db00db,0xe800e800e800e700e600e500e500e500e400e300e300e200e200e100e100e1,0xf400f300f200f100f000f000ef00ef00ef00ee00ee00ed00ec00eb00ea00e9,0xfe00fe00fd00fd00fc00fb00fa00fa00f900f800f700f600f600f500f500f4,0x10a0109010801080107010701060105010401030102010201010100010000ff,0x114011301130112011101110110010f010f010f010e010d010d010c010b010b,0x120011f011e011d011d011c011c011b011a011a011901180117011601150115,0x12a012901290128012801270127012601260125012501240124012301220121,0x13101300130012f012e012e012d012d012d012c012c012c012b012b012a012a,0x134013301330133013301330133013301330132013201320132013201320131,0x136013501350135013501350135013401340134013401340134013401340134,0x13f013f013e013e013d013d013c013b013b013a013901390138013701370136,0x14801470146014501450144014401430143014201420141014101400140013f,0x15601560155015401540153015201510150014f014e014d014c014b014a0149,0x16101610160015f015f015e015d015d015d015c015b015b015a015901580157,0x16d016c016c016b016a016a0169016901680167016601660165016401630162,0x179017801770176017601750175017401730172017101710170016f016e016e,0x184018301830182018101800180017f017e017e017d017d017c017b017a0179,0x18c018c018c018b018b018b018a018901890188018801870186018601850185,0x1910191019101900190018f018f018f018e018e018e018e018d018d018d018c,0x196019601950195019401940194019301930193019301920192019201920191,0x1a101a001a0019f019f019e019d019c019b019a019a01990199019801970196,0x1ac01ab01aa01aa01a901a901a801a701a601a501a401a401a301a301a201a1,0x1b701b601b501b501b401b401b301b201b101b101b001af01ae01ae01ad01ad,0x1c101c101c001c001bf01be01be01bd01bc01bc01bb01ba01ba01b901b801b8,0x1cc01cb01ca01ca01c901c901c801c801c701c701c601c601c501c401c301c2,0x1d401d401d301d301d301d201d201d101d101d101d001cf01ce01ce01cd01cd,0x1db01db01db01da01d901d901d801d801d801d701d601d601d601d501d401d4,0x1e201e101e001e001e001df01df01de01de01de01dd01dd01dd01dc01dc01dc,0x1ea01e901e801e801e801e701e701e701e601e501e501e501e401e301e301e2,0x1f301f201f101f001ef01ef01ee01ee01ed01ed01ed01ec01ec01eb01eb01eb,0x1fd01fd01fc01fb01fb01fa01f901f801f701f701f601f501f501f401f401f3,0x20702070206020602050205020402030203020202010201020001ff01ff01fe,0x21502140213021202110210020f020e020d020c020b020b020a020902090208,0x2210220021f021f021e021e021d021c021b021a021a02190218021702160216,0x22b022b022a022a022a02290228022802270226022502250224022402230222,0x2310231023002300230023002300230022f022f022e022e022d022d022d022c,0x234023402340233023302330233023302320232023202320232023202320231,0x23e023d023d023c023b023b023a023902390238023702370237023602360235,0x24b024b024a024902480247024602450244024402430242024102400240023f,0x1040256025502550254025302520251025102500250024f024e024e024d024c,0x26102610260025f025e025d025c025b025b025a0259025902580257]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768 : ∀ i : Fin 32, refOK localPhase0 refs0 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800 : ∀ i : Fin 32, refOK localPhase0 refs0 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832 : ∀ i : Fin 32, refOK localPhase0 refs0 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864 : ∀ i : Fin 32, refOK localPhase0 refs0 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896 : ∀ i : Fin 32, refOK localPhase0 refs0 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928 : ∀ i : Fin 32, refOK localPhase0 refs0 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960 : ∀ i : Fin 32, refOK localPhase0 refs0 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992 : ∀ i : Fin 32, refOK localPhase0 refs0 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked0_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,36,832,32⟩
def refs1 : Array ℕ := #[0x26d026c026b026b026a02690269026802670267026602650264026402630262,0x27802780277027702760275027502740273027202710270026f026f026e026d,0x2810281028102800280027f027f027f027e027e027d027d027c027b027a0279,0x28b028b028a028a028a02890288028802870286028502840284028302820282,0x2900290029002900290028f028f028f028f028e028e028e028e028e028d028c,0x297029702960296029502950295029502940292029202920293029202910290,0x2a302a202a102a102a0029f029e029d029c029c029b029a029a029a02990298,0x2b102b002af02ae02ad02ac02ab02aa02a902a902a802a702a602a602a502a4,0x2bf02be02be02bd02bc02bb02ba02b902b802b702b602b502b402b302b302b2,0x2ca02c902c902c802c702c702c602c502c502c402c302c202c102c102c002c0,0x2d602d502d502d402d402d302d202d202d102d002cf02ce02ce02cd02cc02cb,0x7e007e007e007d007c007b007b007b007a007a0079007902d802d802d702d6,0x2da02da02da02d902d90085008500850084008300830082008100810080007f,0x2e302e202e102e102e102e002e002df02df02df02de02dd02dd02dc02db02db,0x2eb02eb02ea02e902e902e802e702e702e602e602e602e502e402e402e402e3,0x2f302f202f102f102f002f002ef02ef02ef02ee02ee02ed02ed02ec02eb02eb,0x2fd02fc02fc02fb02fa02fa02f902f802f702f702f602f602f502f502f402f4,0x30a0309030803070307030603050304030303020301030002ff02ff02fe02fe,0x31603160315031503140313031203110310030f030e030e030d030d030c030b,0x32303220321032103200320031f031e031d031c031b031a0319031903180317,0x32c032b032b032a032a03290329032803280327032603250325032403240323,0x33303310331033203310330033003300330032f032e032e032d032d032c032c,0x339033803380338033703370337033703360336033603350334033303330333,0x34003400340033f033e033d033d033d033c033b033b033a033a033903390339,0x34b034a03490348034703470346034603460345034503440343034303420341,0x35403540353035303520352035103510350034f034e034d034d034c034c034b,0x35f035e035d035d035c035c035b035a03590359035803580357035603560355,0x36a036903690368036703670366036503650365036403630363036203610360,0x376037503740373037303720372037103700370036f036e036d036c036b036b,0x380037f037f037e037e037d037d037c037c037b037b037a037a037903780377,0x136013601360385038403840383038303830382038203820381038103800380,0x387038703870387038703870387038703870386038603860386038603860136,0x38a038903890389038903890389038803880388038803870387038703870387,0x39203920391039103900390038f038e038e038d038c038c038b038a038a038a,0x39b039a03990398039803970397039603960395039503940394039303930392,0x3a803a803a703a603a603a503a403a403a303a203a103a0039f039e039d039c,0x3b303b303b203b103b103b003af03af03af03ae03ad03ad03ac03ab03aa03a9,0x3be03bd03bd03bc03bb03bb03ba03ba03b903b803b703b703b603b603b503b4,0x3ca03c903c803c703c703c603c603c503c403c303c203c203c103c003bf03bf,0x184018301830182018101800180017f017e017e017d017d017c017b017a03ca,0x3d203d203d203d103d103d103d003cf03cf03ce03ce03cd03cc03cc03cb0185,0x3d703d703d703d603d603d503d503d503d403d403d403d403d303d303d303d2,0x1960196019501950194019401940193019301930193019201920192019203d7,0x1a101a001a0019f019f019e019d019c019b019a019a01990199019801970196,0x1ac01ab01aa01aa01a901a901a801a701a601a501a401a401a301a301a201a1,0x3d801b601b501b501b401b401b301b201b101b101b001af01ae01ae01ad01ad,0x3e203e203e103e103e003df03df03de03dd03dd03dc03db03db03da03d903d9,0x1cc03ec03eb03eb03ea03ea03e903e903e803e803e703e703e603e503e403e3,0x3ed01d401d301d301d301d201d201d101d101d101d001cf01ce01ce01cd01cd,0x3f403f403f403f303f203f203f103f103f103f003ef03ef03ef03ee03ed03ed,0x3fb03fb03fa03f903f903f803f803f703f703f703f603f603f603f503f503f5,0x403040204010401040104000400040003ff03fe03fe03fe03fd03fc03fc03fb,0x40c040b040a040a040904090408040804070406040604050405040404040404,0x4140414041304120412014f0411014d04100410040f040e040e040d040d040c,0x41f041e041d041d041c041c041b041a041a0419041804180417041604160415,0x42c042b042a0429042804280427042604250424042304230422042104210420,0x438043804370437043604360435043404330432043204310430042f042e042d,0x44204420441044104410440043f043f043e043d043c043c043b043b043a0439,0x449044804470447044704470447044704460446044504450444044404440443,0x44c044c044c044b044b044b044b044b044a044a044a044a044a044a044a0449,0x45604550455045404530452045104500450044f044e044e044e044d044d044d,0x4620462046104610460045f045e045d045c045c045b045a0459045804580457,0xb046d046c046c046b046a0469046804680467046704660465046504640463,0x2620262047804770476047504740474047304720472047104700470046f046e]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768 : ∀ i : Fin 32, refOK localPhase1 refs1 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800 : ∀ i : Fin 32, refOK localPhase1 refs1 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832 : ∀ i : Fin 32, refOK localPhase1 refs1 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864 : ∀ i : Fin 32, refOK localPhase1 refs1 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896 : ∀ i : Fin 32, refOK localPhase1 refs1 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928 : ∀ i : Fin 32, refOK localPhase1 refs1 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960 : ∀ i : Fin 32, refOK localPhase1 refs1 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992 : ∀ i : Fin 32, refOK localPhase1 refs1 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked1_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨36,37,800,32⟩
def refs2 : Array ℕ := #[0x47c047b00090009047a04790479000600050005000400030002000200010000,0x487048704860485048404830482048100120480047f000f047e047e047d047c,0x4930493049204910490048f048f048e048d048c048b048a0489048904880488,0x49904990499002a002a002a0498049804980027049704960495049404940023,0x300030003000300030049b049b049b049b002e002e002e002e002e002e049a,0x360036003500350034003400340034049c0032003200320032003200300030,0x42004200400040049d003e003d003d003b003b003b00390039003900380037,0x500050004e004e004c004b004b004902f80047049f0046049e049e00440044,0x5e005d005d005c005b005a04a200580058005600550055005304a1005204a0,0x4a604a504a50067006604a40065006404a300630062006100600060005f005f,0x4b004af04af04ae04ae04ad04ac04ac04ab04ab04aa04a904a904a804a7006a,0x4ba04ba04ba04b904b804b704b704b704b604b504b404b304b204b204b104b0,0x4c404c304c304c204c104c104c104c004bf04bf04be04bd04bd04bc04bb04bb,0x4c504c504c5008f008f008f008e008e008e008d008d008d008c008c04c404c4,0x4cd04cd04cc04cb04cb04ca04c904c904c904c804c804c804c704c604c604c6,0x4d504d404d304d304d204d204d004d104d004cf04cf04ce04ce04ce04cd04cd,0xa904db04db00a704da02aa00a300a304d904d904d804d804d704d704d604d6,0xb100b000af005904dd0057005600ae005400ad00ad00ac00ab00ab04dc04dc,0xbd00bd00bc00bc00bb00ba00b900b800b700b600b500b500b400b400b300b2,0xca00c900c800c800c700c700c600c500c400c300c200c100c000c000bf00be,0x4e404e304e204e104e104e004e000cf04df00cd00cd00cc04de00cb00cb00ca,0x4ea04e904e904e904e904e804e804e804e804e704e704e604e504e504e404e4,0xe300e300e200e200e204ed04ed04ed04ec04ec04ec04eb04ea04ea04ea04ea,0x4f304f204f204f204f104f104f004f004f004ef04ef04ef04ee04ee04ee00e3,0x4fd04fc04fb04fb04fa04fa04f904f804f804f704f604f604f504f404f404f3,0x506050605050505050405030502050205010500050004ff04ff04fe04fe04fd,0x10a010901080108050f050f050e050d050c050b050a050a0509050805080507,0x114051201130112011101110511010f010f010f010e010d010d010c05100510,0x519012005180517051705160516011b0515011a051401180118011605130513,0x12a052201290521052105200520051f051f051e051e051d051d051c051b051a,0x13101300130012f012e012e012d012d012d012c012c012c012b012b05230523,0x134013301330133013301330133013301330132013201320132013201320131,0x136052401350135013501350135013401340134013401340134013401340134,0x52a052a0529052905280528052805270527013b052605260139052505250136,0x53401480533053205320531053105300530052f052f052e052e052d052c052b,0x53a053a01550539053901530538053705360535014f0411014d0410040f014a,0x16101610160015f015f015e015d015d015d015c053b015b015a015901590157,0x54205410540053f053e053e053d053d053c0167016601660165016401630162,0x54d054c054b054a054a05490549054805470547054605450544054405430543,0x557055605560556055505550554055305520552055105510550054f054e01ed,0x18e018e018e018e018d018d018d055a055a055a055905590558055805570557,0x55d055d055d055d055d055c055c055b055b055b055b055b018f018f018f018f,0x196056205610561019405600560055f055f055f055f055e055e055e055e055d,0x1a101a001a0019f019f019e019d019c019b019a019a01990199019801970196,0x1ac01ab01aa01aa01a901a901a801a701a601a501a401a401a301a301a201a1,0x1b701b601b501b501b401b401b301b201b101b101b001af01ae01ae01ad01ad,0x567056701c001c0056601be01be056501bc01bc056401ba01ba01b901b80563,0x56f056e056d056d056c056c056b056b056a056a05690569056801c301c301c2,0x578057805770576057605750575057405730573057205720571057105700570,0x1de01de01dd01dd057c057c057c057c057b057b057a05790579057905780578,0x5810580057f057f057e057e057d057d057d057d01e001e001df01df01df01de,0x589058905880587058705860586058505840584058405830583058205810581,0x59205910590058f058e058e058d058d058c058c058c058b058b058a058a058a,0x598059801fc05970597059601f80595039e039e039d05940594059305930592,0x2070207020602060205020502040203059b02020201059a02000599059901fe,0x21502140213021202110210059d020e020e020c059c020b020a020902090208,0x2210220021f021f05a0021e021d021c021b059f021a059e0218021802160216,0x5a105a1022a022a022a02280228022802270226022502250224022402230222,0x5a505a505a405a405a405a405a405a4022e022e022e022e022d022d05a305a2,0x5a705a705a605a605a605a602340234023402340233023302330233023305a5,0x5af05ae05ae05ad05ac05ac05ab05ab05ab023a05aa05aa05a905a905a905a8,0x5bb05ba05b905b805b705b705b605b605b505b405b405b305b205b105b005b0,0x25705c505c405c405c305c2035505c105c105c005bf05be05bd05bd05bc05bc,0x26102610260025f025e025d05cb05ca05ca05c905c805c805c705c6]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768 : ∀ i : Fin 32, refOK localPhase2 refs2 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800 : ∀ i : Fin 32, refOK localPhase2 refs2 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832 : ∀ i : Fin 32, refOK localPhase2 refs2 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864 : ∀ i : Fin 32, refOK localPhase2 refs2 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896 : ∀ i : Fin 32, refOK localPhase2 refs2 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928 : ∀ i : Fin 32, refOK localPhase2 refs2 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960 : ∀ i : Fin 32, refOK localPhase2 refs2 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992 : ∀ i : Fin 32, refOK localPhase2 refs2 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked2_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨36,37,832,32⟩
def refs3 : Array ℕ := #[0x5cf05ce026b026b05cd05cc05cc026802670267026602650264026402630262,0x5db05db05da05d905d805d705d605d5027405d405d305d205d105d105d005cf,0x5e805e805e705e605e505e405e405e305e205e105e005df05de05de05dd05dc,0x5ed05ed05ed028b028b028b05ec05ec05ec05eb05ea05ea028505e905e90283,0x291029102910291029105ef05ef05ef05ef028f028f028f028f028f028f05ee,0x297029702960296029502950295029505f00293029302930293029302910291,0x2a302a302a102a105f1029f029e029e029c029c029c029a029a029a02990298,0x2b102b102af02af02ad02ac02ac02aa00a302a904d902a705f205f202a502a5,0x2bf02be02be02bd02bc02bb05f502b902b902b702b602b602b405f402b305f3,0x5f905f805f802c802c705f702c602c505f602c402c302c202c102c102c002c0,0x602060106010600060005ff05fe05fe05fd05fd05fc05fb05fb05fa02cb02cb,0x4ba04ba04ba04b904b804b704b704b704b604b504b404b40604060406030602,0x608060706070606060504c104c104c004bf04bf04be04bd04bd04bc04bb04bb,0x60d060c060c060b060b060b02e202e202e202e102e1060a0609060906080608,0x61506150614061306130612061106110611061006100610060f060e060e060e,0x61d061c061b061b061a061a0618061906180617061706160616061606150615,0x2fd0624062402fb06230623062202f80621062106200620061f061f061e061e,0x30a0309030803070626030603050304030303010301030002ff02ff06250625,0x31603160315031503140313031203110310030f030e030e030d030d030c030b,0x32303220321032103200320031f031e031d031c031b031a0319031903180317,0x62d062c062b062a062a06290629032806280326032603250627032403240323,0x63206310631063106310630063006300630062f062f062f062e062e062d062d,0x33b063706360636063606350635063503380338033806340633063206320632,0x63e063d063d063d063c063b063a063a063a063906390639063806380638033b,0x64706460645064506440644064306420642064106400640063f063f063f063e,0x251025105c005c0064d064d064c064c064b064a064a06490649064806480647,0x35f035e035d035d065306530652065106500650064f064f064e025302530252,0x36a065703690368036703670656036503650365036403630363036206550654,0x65f065e065d065c065c065b065b0371065a03700659036e036e036c06580658,0x3800667037f0666066606650665066406640663066306620662066106600378,0x136013601360385038403840383038303830382038203820381038106680668,0x387038703870387038703870387038703870386038603860386038603860136,0x38a066903890389038903890389038803880388038803870387038703870387,0x66f066f066e066e066d066d066d066c066c038e066b066b038c066a066a038a,0x594039b05930677067706760676067506750674067406730673067206710670,0x67d067d03a7067c067c03a5067b067b067a067903a2067803a001f701f6039d,0x3b303b303b203b103b103b003af03af03af03ae067e03ad03ac03ab03ab03a9,0x6850684068306820681068106800680067f03b803b703b703b603b603b503b4,0x690068f068e068d068d068c068c068b068a068a068906880687068706860686,0x557055605560556055505550554055305520552055105510550054f054e054e,0x3d403d403d403d403d303d303d3069406940694069306930692069206910557,0x6970697069706970697069606960695069506950695069503d503d503d503d5,0x196056205610561019405600560055f055f055f055f055e055e055e055e0697,0x1a101a001a0019f019f019e019d019c019b019a019a01990199019801970196,0x1ac01ab01aa01aa01a901a901a801a701a601a501a401a401a301a301a201a1,0x3d801b601b501b501b401b401b301b201b101b101b001af01ae01ae01ad01ad,0x69c069c03e103e1069b03df03df069a03dd03dd069903db03db03da03d90698,0x56f056f06a206a206a106a106a006a0069f069f069e069e069d03e403e403e3,0x6a3057805770576057605750575057405730573057205720571057105700570,0x3f703f703f603f606a706a706a706a706a606a606a506a406a406a406a306a3,0x6ad06ac06ab06aa06a906a906a806a806a806a803f903f903f803f803f803f7,0x6b506b506b406b306b306b206b206b106b006b006b006af06af06ae06ad06ad,0x6be06bd06bc06bc06bb06bb06ba06ba06b906b806b806b706b706b606b606b6,0x6c006c0041306bf06bf014e014d014c014b014b014a053405340533053306be,0x41f041e041d041d041c041c041b041a06c30419041806c2041706c106c10415,0x42c042b042a04290428042806c504260426042406c404230422042104210420,0x43804380437043706c8043604350434043306c7043206c604300430042e042d,0x6c906c9044104410441043f043f043f043e043d043c043c043b043b043a0439,0x44b06cd06cc06cc06cc06cc06cc06cc04450445044504450444044406cb06ca,0x6d106d106d006cf06cf06cf06ce06ce06ce06ce044b044b044b044b044b044b,0x6d906d806d806d706d606d506d406d406d4045106d306d306d206d206d2044e,0x6e506e406e306e306e206e206e106e006df06de06de06dd06dc06db06da06da,0x46e06ef06ee06ee06ed06ed06ec06eb06eb06ea06e906e806e706e706e606e6,0x262026204780477047604750474047406f506f406f406f306f206f206f106f0]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768 : ∀ i : Fin 32, refOK localPhase3 refs3 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800 : ∀ i : Fin 32, refOK localPhase3 refs3 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832 : ∀ i : Fin 32, refOK localPhase3 refs3 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864 : ∀ i : Fin 32, refOK localPhase3 refs3 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896 : ∀ i : Fin 32, refOK localPhase3 refs3 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928 : ∀ i : Fin 32, refOK localPhase3 refs3 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960 : ∀ i : Fin 32, refOK localPhase3 refs3 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992 : ∀ i : Fin 32, refOK localPhase3 refs3 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked3_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨0,73,864,32⟩
def refs4 : Array ℕ := #[0x701070006ff06ff06fe06fd06fd06fc06fb06fb06fa06f906f806f806f706f6,0x70c070c070b070b070a07090709070807070706070507040703070307020701,0x71607160715071407140713071307120711071107100710070f070f070e070d,0x71e071e071e071d071d071d071c071b071b071a071907190719071807180717,0x72307220722072207220721072107210721072107210720072007200720071f,0x727072707270727072607260726072607250725072507240724072407230722,0x7300730072f072f072e072d072c072c072b072b072b072a072a072a07290728,0x73e073d073c073b073a07390738073707360736073507340733073307320731,0x74a07490749074807470747074607450745074407430743074207410740073f,0x2ca02c902c902c802c702c702c602c502c502c402c302c3074c074c074b074b,0x75007400740073007302d302d202d202d102d102cf02ce02ce02cd02cc02cb,0x7530752075207510750074f074f074f074e074e074d00780077007700760075,0x75d075d075d075c075c075b075a075a07590758075807570756075607550754,0x766076507640764076407630763076207620762076107600760075f075e075e,0x76d076d076c076b076b076b076a076907690769076907680767076707660766,0x77407730772077207710771077007700770076f076f076e076e076e076d076d,0x77e077d077d077c077b077b077a077907780778077707770776077607750775,0x78b078a078907880788078707860786078507840783078207810780077f077f,0x79507950794079407930792079107910790078f06f606f6078e078e078d078c,0x7a107a0079f079f079e079e079d079c079b079a079907990798079807970796,0x7ab07aa07aa07a907a907a807a807a707a607a507a407a307a307a207a207a1,0x7b107b007b007b007b007af07af07af07af07ae07ae07ae07ad07ad07ac07ac,0x7b707b707b707b607b607b607b607b507b507b407b307b207b207b207b207b2,0x7c007c007c007bf07be07bd07bd07bd07bc07bb07ba07b907b907b807b807b8,0x7cc07cb07ca07c907c807c807c707c707c707c607c607c507c407c307c207c1,0x7d607d507d407d407d307d307d207d207d107d007cf07ce07ce07cd07cd07cc,0x7e107e007df07df07de07de07dd07dc07db07db07da07da07d907d807d807d7,0x7ec07eb07ea07e907e807e807e707e607e607e607e507e407e407e307e207e2,0x7f807f807f707f607f507f407f407f307f207f107f007ef07ef07ee07ed07ed,0x8060805080408030803080208020801080007ff07fe07fd07fc07fb07fa07f9,0x38a038a038a038b038c038c038d038d038d08090809013c0808080808070807,0x80a080a080a080a080a080a080a03880388038903890389038903890389038a,0x80c080b080b080b080b080b080b080a080a080a080a080a080a080a080a080a,0x814081408130812081108100810080f080f080f080e080e080d080c080c080c,0x8230823082208210820081f081e081d081c081b081a08190818081708160815,0x8300830082f082e082e082d082c082c082b082a082908280827082608250824,0x83a083a08390838083808370836083608360835083408340833083208320831,0x6850684068306820681068106800680067f03b803b703b703b603b603b5083b,0x846084508440843084308420842084108400840083f083e083d083d083c0686,0x691085108500850084f084f084e084d084c084c084b084a0849084808470847,0x3d503d403d403d403d303d303d3085206940694069306930692069206920691,0x853085308530853069706960696069606960696069506950695069503d503d5,0x196056205610561019405600560055f055f0855085508540854085408540853,0x85601a001a0019f019f019e019d019c019b019a019a01990199019801970196,0x8610860085f085f085e085e085d085c085b085a085908590858085808570856,0x3d8086908370837083608360868086708660866086508640863086308620862,0x86d069c03e1086c069b03df086b069a03dd03dd069903db086a03da03d90698,0x876087608750875087408740873087308720872087108710870086f086f086e,0x87f087f087e087d087c087b087b087a087a087a087908790878087808770877,0x88608860885088508840884088408840883088308820881088108810880087f,0x88d088c088b088b088a088a088908890889088803fa03fa0887088708870886,0x8940894089308920892089108910891089008900890088f088f088e088d088d,0x89d089c089b089b089a089a0899089908980898089808970897089608950895,0x7f007f007f107f307f308a508a408a308a208a208a108a0089f089e089e089d,0x7e507e507e607e607e707e708aa07e908a907eb08a808a808a708a608a607ef,0x8b508b408b408b308b208b208b108b008af08ae08ad08ad08ac08ab08ab07e4,0x8c308c208c108c008bf08be08bd08bd08bc08bb08ba08b908b808b808b708b6,0x8cd08cd08cc08cb08cb08ca08ca08ca08c908c808c708c708c608c508c408c4,0x8d308d308d208d208d208d108d108d108d008d008d008d008cf08cf08cf08ce,0x8d708d708d708d708d608d608d608d508d408d408d408d408d408d408d308d3,0x8e008e008df08de08dd08dd08dc08db08db08db08da08d908d908d808d808d8,0x8ed08ec08eb08ea08e908e908e808e708e608e608e508e408e308e208e208e1,0x8f808f708f608f608f508f508f408f308f308f208f108f008ef08ef08ee08ee,0x6f606f6090209020901090008ff08ff08fe08fd08fd08fc08fb08fb08fa08f9]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768 : ∀ i : Fin 32, refOK localPhase4 refs4 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800 : ∀ i : Fin 32, refOK localPhase4 refs4 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832 : ∀ i : Fin 32, refOK localPhase4 refs4 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864 : ∀ i : Fin 32, refOK localPhase4 refs4 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896 : ∀ i : Fin 32, refOK localPhase4 refs4 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928 : ∀ i : Fin 32, refOK localPhase4 refs4 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960 : ∀ i : Fin 32, refOK localPhase4 refs4 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992 : ∀ i : Fin 32, refOK localPhase4 refs4 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked4_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨0,73,896,32⟩
def refs5 : Array ℕ := #[0x90d090c090b090b090a0909090909080907090709060905090409040903030e,0x91809180917091709160915091509140913091209110910090f090f090e090d,0x9220922092109200920091f091f091e091d091d091c091c091b091b091a0919,0x929092909290928092809280927092609260926092509240924092309230616,0x92e092d092d092d092d092c092c092c092c092c092c092b092b092b092b092a,0x9320932093209320931093109310931093009300930092f092f092f092e092d,0x939093909380938093709370936093609350935093509340934093409330933,0x73e073d073c073b073a0739073807370736073607350735093c093c093b093a,0x2bf02be02be02bd02bc0747074607450745074407430743074207410740073f,0x69094309430942094109410940093f093f093e093d02c202c102c102c002c0,0x94d094c094c094b094b094a094909490948094809470946094609450944006a,0x95709560956095509540953095309530952095209510950094f094f094e094d,0x96109610961096009600960095f095e095d095c095c095b095a095a09590958,0x96a096909680968096809670967096609660966096509640964096309620962,0x97109710970096f096f096f096e096d096d096d096d096c096b096b096a096a,0x976097505e205e205e305e30974097409740973097309720972097209710971,0x980097f097f097e097d097c097b097b097a097a097909790978097809770977,0x98c098c098b098a098a09890988098809870986098509840983098209810981,0x99809970996099609950994099309930992099109900990098f0263098e098d,0x9a509a409a309a309a209a109a0099f099e099d099c099c099b099b099a0999,0x9af09ae09ae09ad09ad09ac09ac09ab09aa09a909a809a709a709a609a609a5,0x9b609b509b509b509b509b409b409b409b409b309b309b209b109b109b009b0,0x9bc09bc09bc09bb09bb09bb09bb09ba09ba09ba09b909b809b809b709b709b7,0x9c609c509c509c409c309c209c209c209c109c009bf09bf09bf09be09be09bd,0x9d109d009cf09ce09cd09cd09cc09cc09cc09cb09cb09ca09c909c909c809c7,0x9db09da09d909d909d809d809d709d709d609d509d409d309d309d209d209d1,0x9e609e509e409e409e309e309e209e109e009e009df09df09de09dd09dd09dc,0x418041909ec041a09eb09eb041c041d041d041d041e09ea09ea09e909e809e7,0x9f509f509f409f309f209f109f109f009ef09ee09ed0415041506c104170417,0xa020a010a0009ff09ff09fe09fe09fd09fc09fb09fa09f909f809f709f609f6,0x80c080c080c0a070a060a060a050a050a05038f038f038f0a040a040a030a03,0xa090a090a090a090a090a090a090a090a090a080a080a080a08080b080b080c,0xa0a0a080a080a080a080a080a080a090a090a090a090a090a090a090a090a09,0xa130a130a120a110a100a0f0a0f0a0e0a0e0a0e0a0d0a0d0a0c0a0b0a0b0a0a,0xa220a220a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a170a160a150a14,0x8300830082f082e082e082d082c082c082b082a082908280827082608250825,0xa290a290a280a270a2701b501b401b401b40a260a250a250a240a230a230831,0xa350a340a330a320a310a310a300a300a2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a,0x846084508440843084308420842084108400840083f083e083d083d083c083c,0x691085108500850084f084f084e084d084c084c084b084a0849084808470847,0x3d503d403d403d403d303d303d3085206940694069306930692069206920691,0xa36085308530853069706960696069606960696069506950695069503d503d5,0xa110a380a0f0a0f0a370a0e0a0e0a0d0a0d0a0c0a0c0a0b0a0b0a0b0a0b0a36,0x8560a410a410a400a400a3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a0a130a390a11,0xa420860085f085f085e085e085d085c085b085a085908590858085808570856,0xa4b0a4a03b003b003af03af0a490a480a470a470a460a450a440a440a430a43,0xa590a590a580a570a560a550a540a530a520a520a510a500a4f0a4e0a4d0a4c,0xa620a620a610a610a600a600a5f0a5f0a5e0a5e0a5d0a5d0a5c0a5b0a5b0a5a,0xa6b0a6b0a6a0a6a0a690a680a680a670a670a660a650a650a640a640a630a63,0xa730a730a720a720a710a700a700a700a6f0a6f0a6e0a6d0a6d0a6d0a6c0a6b,0xa7a0a790a780a780a770a770a760a760a760a760a750a750a740a740a740a73,0xa810a810a800a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7d0a7c0a7c0a7b0a7a0a7a,0xa8b0a8a0a890a890a880a880a870a870a860a860a860a850a850a840a830a82,0x659065903700371037103720a9103730a900a900a8f0a8e0a8d0a8c0a8c0a8b,0xa97036403650365065606560a9603680a9506570a940a940a930a920a92036e,0xaa30aa20aa20aa10aa00aa00a9f0a9e0a9d0a9c0a9b0a9b0a9a0a990a990a98,0xab00ab00aaf0aae0aad0aac0aab0aab0aaa0aa90aa80aa70aa60aa60aa50aa4,0xaba0aba0ab90ab90ab90ab80ab80ab70ab60ab50ab40ab40ab30ab20ab10ab1,0xac00ac00abf0abf0abf0abf0abf0abf0abe0abe0abe0abd0abc0abc0abc0abb,0xac50ac50ac50ac40ac30ac30ac30ac30ac20ac20ac20ac20ac20ac20ac10ac0,0xacd0acd0acc0acb0aca0aca0ac90ac80ac80ac80ac70ac70ac70ac60ac60ac6,0xad90ad80ad70ad70ad60ad60ad50ad40ad30ad30ad20ad10ad00acf0acf0ace,0xae60ae50ae40ae40ae30ae20ae10ae00ae00adf0ade0add0adc0adc0adb0ada,0x30e030e0af00af00aef0aee0aed0aed0aec0aeb0aeb0aea0ae90ae90ae80ae7]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768 : ∀ i : Fin 32, refOK localPhase5 refs5 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800 : ∀ i : Fin 32, refOK localPhase5 refs5 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832 : ∀ i : Fin 32, refOK localPhase5 refs5 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864 : ∀ i : Fin 32, refOK localPhase5 refs5 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896 : ∀ i : Fin 32, refOK localPhase5 refs5 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928 : ∀ i : Fin 32, refOK localPhase5 refs5 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960 : ∀ i : Fin 32, refOK localPhase5 refs5 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992 : ∀ i : Fin 32, refOK localPhase5 refs5 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked5_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨0,73,928,32⟩
def refs6 : Array ℕ := #[0xafb0afa0af90af90af80af70af70af60af50af50af40af30af20af20af100b5,0xb060b060b050b050b040b030b030b020b010b000aff0afe0afd0afd0afc0afb,0xb100b100b0f0b0e0b0e0b0d0b0d0b0c0b0b0b0b0b0a0b0a0b090b090b080b07,0xb170b170b170b160b160b160b150b140b140b140b130b120b120b110b1104ce,0xb1b0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b190b190b190b190b18,0x93209320932093209310931093109310930093009300930093009300b1b0b1a,0x7300730072f072f072e09370936093609350935093509340934093409330933,0xb250b240b230b220b210b200b1f0b1e0b1d0b1d0b1c07340733073307320731,0x5e005d005d005c005b0b2d0b2c0b2b0b2b0b2a0b290b290b280b270b2605f3,0xb350b340b340b330b320b320b310b300b300b2f0b2e006100600060005f005f,0xb410b400b400b3f0b3f0b3e0b3d0b3c0b3b0b3b0b3a0b390b390b380b370b36,0xb4b0b4a0b4a0b490b480b470b470b470b460b460b450b440b430b430b420b41,0xb550b550b550b540b540b540b530b520b510b500b500b4f0b4e0b4e0b4d0b4c,0xb5e0b5d0b5c0b5c0b5c0b5b0b5b0b5a0b5a0b5a0b590b580b580b570b560b56,0xacb0acb0b650b640b640b630b620b610b610b610b610b600b5f0b5f0b5e0b5e,0xb680b68048d048d048e048e0b670b670b670b660b660acc0acc0acc0acb0acb,0xb720b710b710b700b6f0b6f0b6e0b6e0b6d0b6d0b6c0b6c0b6b0b6a0b690b69,0xb7e0b7e0b7d0b7c0b7c0b7b0b7a0b7a0b790b780b770b760b750b740b730b73,0xb870b870b860b860b850b840b830b830b820b8100000000000100010b800b7f,0xb940b930b920b920b910b910b900b8f0b8e0b8d0b8c0b8b0b8a0b8a0b890b88,0xb9e0b9d0b9d0b9c0b9c0b9b0b9b0b9a0b990b980b970b960b960b950b950b94,0xba50ba40ba40ba40ba40ba30ba30ba30ba30ba20ba20ba20ba10ba10ba00b9f,0xbab0baa0baa0ba90ba90ba90ba90ba80ba80ba80ba70ba60ba60ba60ba60ba6,0xbb40bb30bb30bb20bb10bb00bb00bb00baf0bae0bad0bad0bad0bac0bac0bac,0xbbd0bbc0bbb0bba0bb90bb90bb80bb80bb80bb70bb70a7f0a7e0a7e0bb60bb5,0xbc60bc60bc50bc50bc40bc40bc30bc30bc20bc10bc00bbf0bbf0bbe0bbe0bbd,0xbd20bd10bd00bd00bcf0bcf0bce0bcd0bcc0bcc0bcb0bca0bc90bc80bc80bc7,0x201020201580bd6015b015b0bd50206020602060207020802080bd40bd30bd3,0xbdc0bdc0bdb0bda0bd90bd80bd805970bd701fc059801fe01fe059902000200,0x8140be708160be60be60be50be50be40be30be20be10be00bdf0bde0bdd0bdd,0xa0a0a0a0a0a080d080e080e080f080f080f081008100810081208120be80be8,0xbea0bea0bea0bea0bea0bea0bea0bea0bea0be90be90be90be90be90be90a0a,0xa0b0be90be90be90be90be90be90bea0bea0bea0bea0bea0bea0bea0bea0bea,0xa130a130a120a110a100a0f0a0f0a0e0a0e0a0e0a0d0a0d0a0c0a0b0a0b0a0b,0xbf80bf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0a14,0xc040c040c030c020c020c010c000c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf9,0xa290a290a280a270a2701b501b401b401b40a260a250a250a240a230a230c05,0xa350a340a330a320a310a310a300a300a2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a,0x846084508440843084308420842084108400840083f083e083d083d083c083c,0x557085108500850084f084f084e084d084c084c084b084a0849084808470847,0x18f018e018e018e018d018d018d0c06055a055a055905590558055805580557,0xa360a360a360a36055d055c055c055c055c055c055b055b055b055b018f018f,0x8120a380a0f0a0f0a370a0e0a0e0a0d0a0d0a0c0a0c0a0b0a0b0a0b0a0b0a36,0xc080be00be00be20be20be30be40be50c070be60be60be70be708140be80812,0xc140c130c120c110c100c100c0f0c0e0c0d0c0c0c0b0c0b0c0a0c0a0c090c08,0xc1a0c19015e015e015d015d0c180bd50c170c170c160202059a059a0c150c15,0xc280c280c270c260c250c240c230c22020f0c210c200c1f0c1e0c1d0c1c0c1b,0xc320c320c310c310c300c2f0c2e0c2e0c2d0c2d0c2c0c2c0c2b0c2a0c2a0c29,0xc3b0c3a0c390c390c380c370c370c360c360c360c350c350c340c340c330c33,0xc420c420c410c410c400c400c400c400c3f0c3f0c3e0c3d0c3d0c3d0c3c0c3b,0xc490c480c470c470c460c460c450c450c450c450c440c440c430c430c430c42,0xc4f0c4f0c4e09ca09ca09c909c909c90c4d0c4d0c4d0c4c0c4c0c4b0c4a0c49,0xc590c580c570c570c560c560c550c550c540c540c540c530c530c520c510c50,0xc610c610c60011b011b011c0c5f011d0c5e0c5e0c5d0c5c0c5b0c5a0c5a0c59,0xc680c680c670c670b8205110c6601120c6505120c640c6405130c630c630c62,0xc730c720c720c710c700c700c6f0c6e0c6d0c6c0c6b0c6b0c6a0c690c69010d,0xc800c800c7f0c7e0c7d0c7c0c7b0c7b0c7a0c790c780c770c760c760c750c74,0xc8b0c8b0c8a0c890c890c880c880c880c870c860c850c850c840c830c820c81,0xc910c910c900c900c900c900c900c8f0c8e0c8e0c8e0c8e0c8d0c8d0c8d0c8c,0xc950c950c950c950c940c940c940c940c930c930c930c920c920c920c910c91,0xc9d0c9d097209710c9c0c9b0c9a0c990c990c990c980c980c980c970c970c96,0xcaa0ca90ca80ca80ca70ca70ca60ca50ca40ca30ca20ca10ca00c9f0c9f0c9e,0xcb70cb60cb50cb50cb40cb30cb20cb10cb10cb00caf0cae0cad0cad0cac0cab,0xb500b50cc10cc10cc00cbf0cbe0cbe0cbd0cbc0cbc0cbb0cba0cba0cb90cb8]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨0,73,960,32⟩
def refs7 : Array ℕ := #[0xccd0ccc0ccb0ccb0cca0cc90cc90cc80cc70cc70cc60cc50cc40cc40cc30cc2,0xcd80cd80cd70cd70cd60cd50cd50cd40cd30cd20cd10cd00ccf0ccf0cce0ccd,0xce20ce20ce10ce00ce00cdf0cdf0cde0cdd0cdd0cdc0cdc0cdb0cdb0cda0cd9,0xb170b170b170b160b160b160b150b140b140b140b130b130b130ce40ce40ce3,0x92e092d092d092d092d0b1a0b1a0b1a0b1a0b1a0b1a0b190b190b190b190b18,0x7270ce70ce70ce70ce60ce60ce60ce60ce50ce50ce5092f092f092f092e092d,0xced0ced0cec0cec05f10ceb0cea0cea0ce90ce90ce90ce80ce80ce807280728,0xcf90cf80cf70cf60cf50cf40cf30cf20cf10cf10cf00cef05f205f20cee02a5,0xd040d030d030d020d010d010d000cff0cff0cfe0cfd0cfd0cfc0cfb0cfa04a0,0xd0f0d0e0d0e0d0d0d0c0d0c0d0b0d0a0d0a0d090d080d070d060d060d050d05,0xd1b0d1a0d1a0d190d190d180d170d160d150d150d140d130d130d120d110d10,0xd250d240d240d230d220d210d210d210d200d200d1f0d1e0d1d0d1d0d1c0d1b,0xd2f0d2f0d2f0d2e0d2e0d2d0d2c0d2c0d2b0d2a0d2a0d290d280d280d270d26,0xd370d370d360d360d360d350d350d340d340d330d320d320d320d310d300d30,0x8de0d3f0d3e0d3d0d3d0d3d0d3c0d3b0d3b0d3b0d3b0d3a0d390d380d370d37,0xd450d450d440d440d430d420d410d410d410d400d4008df08df08df08de08de,0xd4f0d4e0d4e0d4d0d4c0d4c0d4b0d4b0d4a0d490d480d480d470d470d460d46,0xd5b0d5b0d5a0d590d590d580d570d570d560d550d540d530d520d510d500d50,0xd650d650d640d640d630d620d610d610d600d5f0d5e0d5e0a97010e0d5d0d5c,0xd710d700d6f0d6f0d6e0d6e0d6d0d6c0d6b0d6a0d690d690d680d680d670d66,0xd7a012a012a0d790d790d780d780d770d760d750d740d730d730d720d720d71,0xd800d7f0d7f0d7f0d7f0d7e0d7e0d7e0d7e0d7d0d7d0d7d0d7c0d7c0d7b0d7b,0xd850d850d850d840d840d840d840d830d830d830d820d810d810d810d810d81,0xd8e0d8e0d8e0d8d0d8c0d8b0d8b0d8b0d8a0d890d880d880d880d870d870d86,0xd980d970d960d950d940d940d930d930d930d920d9208920d910d910d900d8f,0xda20da20da10da10da00da00d9f0d9e0d9d0d9c0d9b0d9a0d9a0d990d990d98,0xdad0dac0dab0dab0daa0daa0da90da80da70da70da60da60da50da40da40da3,0xdaf0a4503aa0dae03ad03ad0a4803af03af03af03b003b103b1016001610161,0xdba0dba0db90c0c0db80db70db70db60db50db40db30db20db20db10db00db0,0xa130a3a0a150a3b0a3b0a3d0a3d0a3e0a3f0a400dbe0a410dbd08560dbc0dbb,0xa0b0a0b0a0b0a0c0a0d0a0d0a0e0a0e0a0e0a0f0a0f0a0f0a110a110a390a39,0xbea0bea0bea0bea0bea0bea0bea0bea0bea0be90be90be90be90be90be90a0b,0x8540dc00dc00dc00dc00dc00dc00dbf0dbf0dbf0dbf0dbf0dbf0dbf0dbf0bea,0x19801980dc10196019505610561056005600560055f055f0855085408540854,0xbf80bf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0dc2,0xc040c040c030c020c020c010c000c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf9,0xa290a290a280a270a2701b501b401b401b40a260a250a250a240a230a230c05,0x6850a340a330a320a310a310a300a300a2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a,0x690068f068e068d068d068c068c068b068a068a068906880687068706860686,0x5570dc4055605560555055505540553055205520dc305510550054f054e054e,0xdc5018e018e018e018d018d018d0c06055a055a055905590558055805580557,0xdc90dc90dc90dc90dc80dc70dc70dc70dc70dc70dc60dc60dc60dc60dc50dc5,0xa040dcb038f08100dca080f080f080e080e080d080d0a0a0a0a0a0a0a0a0dc9,0xbde0dd00dd00dcf0dcf0dce0dcd09fe0dcc09ff09ff0a010a010a020a030a04,0xdda0dd90dd80dd80dd70dd70dd60dd50dd40bda0dd30dd30dd20dd20dd10bde,0xde00ddf041e041e041d02060dde020502040204059b0ddd0ddc0ddc0ddb0ddb,0xdef0dee0ded0dec0deb0dea0de90de80de70de70de60de50de40de30de20de1,0xdf80df80df70df70df60df60df50df50df40df40df30df30df20df10df10df0,0xe010e010e000e000dff0dfe0dfe0dfd0dfd0dfd0dfc0dfc0dfb0dfb0dfa0df9,0xe080e080e070e070e060e060e060e060e050e050e040e030e030e030e020e01,0xe0f0e0e0e0d0e0d0e0c0e0c0e0b0e0b0e0b0e0b0e0a0e0a0e090e090e090e08,0xe140e140e1307c507c507c407c407c40e120e120e120e110e110e100e0f0e0f,0xe1e0e1d0e1c0e1c0e1b0e1a0e190e190e180e180e180e170e170e160e150e15,0xe290e290e280e270e270e260e250e240e230e230e220e210e200e1f0e1f0e1e,0xe350e350e340e340e330e330e320e310e300e2f0e2e0e2d0e2c0e2b0e2b0e2a,0xe410e400e400e3f0e3e0e3e0e3d0e3c0e3b0e3a0e390e390e380e370e370e36,0xe4f0e4f0e4e0e4d0e4c0e4b0e4a0e490e480e470e460e450e440e440e430e42,0xe590e590e580e580e580e570e570e570e560e550e540e530e520e510e500e50,0xe5f0e5f0e5e0e5e0e5e0e5d0e5d0e5d0e5c0e5c0e5c0e5c0e5b0e5b0e5b0e5a,0xe630e630e630e630e620e620e620e620e610e600e600e600e600e600e5f0e5f,0xe6b0e6b076e076d0e6a0e690e680e670e670e670e660e660e660e650e650e64,0xe780e770e760e760e750e750e740e730e720e710e700e6f0e6e0e6d0e6d0e6c,0xe850e840e830e830e820e810e800e7f0e7f0e7e0e7d0e7c0e7b0e7b0e7a0e79,0xcc20cc20e8f0e8f0e8e0e8d0e8c0e8c0e8b0e8a0e8a0e890e880e880e870e86]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨0,73,992,32⟩
def refs8 : Array ℕ := #[0xe980e970e960e960e950e940e940e930e920e920e910e90074a074a074b074c,0xcd80cd80cd70cd70cd60cd50cd50cd40cd30cd20cd10e9b0e9a0e9a0e990e98,0xb100b100b0f0b0e0b0e0cdf0cdf0cde0cdd0cdd0cdc0cdc0cdb0cdb0cda0cd9,0x9290ea00ea00e9f0e9f0e9f0e9e0e9d0e9d0e9d0e9c0b120b120b110b1104ce,0x72307220722072207220ea20ea20ea20ea20ea20ea20ea10ea10ea10ea1092a,0xea60ea50ea50ea50ea40ea40ea40ea40ea30ea30ea307240724072407230722,0xead0ead0eac0eac049d049d0eab0eaa0ea90ea90ea90ea80ea80ea80ea70ea7,0xeb80eb70eb60eb50eb40eb30eb20eb10eb00eb00eaf049f049e049e0eae0044,0xec40ec30ec30ec20ec10ec10ec00ebf0ebf0ebe0ebd0ebd0ebc0ebb0eba0eb9,0xecf0ece0ece0ecd0ecc0ecc0ecb0eca0eca0ec90ec80ec70ec60ec60ec50ec5,0xeda0ed90ed90ed80ed80ed70ed60ed60ed50ed50ed40ed30ed30ed20ed10ed0,0xee30ee30ee30ee20ee10ee00ee00ee00edf0ede0edd0edd0edc0edc0edb0eda,0xeed0eec0eec0eeb0eeb0eeb0eea0eea0ee90ee80ee80ee704f70ee60ee50ee4,0xef40ef40ef30ef30ef30ef20ef20ef10ef10ef10ef00ef00ef00eef0eee0eee,0x6d706d70efb0efa0efa0efa0ef90ef80ef80ef70ef70ef60ef50ef50ef40ef4,0xf000f000eff0eff0efe0efe0efd0efd0efd0efc0efc06d806d806d806d706d7,0xf0a0f090f090f080f070f070f060f060f050f050f040f040f030f020f010f01,0x8ac0f170f160f150f150f140f130f130f120f110f100f0f0f0e0f0d0f0c0f0b,0xf220f210f200f200f1f0f1e0f1d0f1d0f1c0f1b0f1a0f1a0f190f190f1808ab,0xf2e0f2d0f2c0f2c0f2b0f2b0f2a0f290f280f270f260f260f250f250f240f23,0xf37038003800f360f360f350f350f340f330f320f310f300f300f2f0f2f0f2e,0xf3a0f390f390f390f390f380f380f380f38052705270527013d013d08080381,0xf3f0f3f0f3f0f3e0f3e0f3e0f3e0f3d0f3d0f3d0f3c0f3b0f3b0f3b0f3b0f3b,0xf480f480f480f470f460f450f450f440f430f420f410f410f410f400f400f40,0xf500f4f0f4e0f4d0f4c0f4c0402040204020f4b0f4b06b306b206b20f4a0f49,0xf590f590f580f580f570f570f560f560f550f540f530f520f520f510f510f50,0xf640f630f620f620f610f610f600f5f0f5e0f5e0f5d0f5d0f5c0f5b0f5b0f5a,0xf66086408320f650834083408670836083608360837083808380839083a03b3,0xf710f710f70085a0f6f0f6e0f6e0f6d0f6c0f6b0f6a0f690f690f680f670f67,0xa130a3a0a150a3b0a3b0a3d0a3d0a3e0a3f0a400dbe0a410dbd08560dbc0dbc,0x854085408540855055f055f0560056005600561056105610196019601970a39,0xdbf0dbf0dbf0dbf0dbf0dbf0dbf0dbf0dbf0dc00dc00dc00dc00dc00dc00854,0x8540dc00dc00dc00dc00dc00dc00dbf0dbf0dbf0dbf0dbf0dbf0dbf0dbf0dbf,0x19801980dc10196019505610561056005600560055f055f0855085408540854,0xbf80bf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0dc2,0x8300c040c030c020c020c010c000c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf9,0x83a083a08390838083808370836083608360835083408340833083208320831,0x6850684068306820681068106800680067f03b803b703b703b603b603b5083b,0x54d068f068e068d068d068c068c068b068a068a068906880687068706860686,0xf7a0f790f780f780f770f770f760f750f740f740f73058a0f7201ec01ed01ed,0xf820f810f810f800f7f0f7f0f7f0f7e0f7d0f7d0f7c0f7c0f7b0f7b0f7b0f7a,0xf860f860f860f860f850f840f840f840f840f840f830f830f830f830f820f82,0xf880f8708090809038e038d038d038c038c0a070a07080c080c080c080c0f86,0x7fb07fd07fd07ff07ff09fc09fd0f8e0f8d0f8c0f8c0f8b0f8b0f8a0f890f88,0xf990f980f970f970f960f960f950f940f930f920f910f910f900f900f8f07fb,0x4210fa2041f041f0fa10fa10fa00f9f0f9e0f9e0f9d0f9c0f9b0f9b0f9a0f9a,0xfb00fb00faf0fae0fad0fac0fab0faa0fa90fa90fa80fa70fa60fa50fa40fa3,0xfb90fb90fb80fb80fb70fb70fb60fb60fb50fb50fb40fb40fb30fb20fb20fb1,0xfc30fc20fc10fc10fc00fbf0fbf0fbe0fbe0fbe0fbd0fbd0fbc0fbc0fbb0fba,0xfcb0fcb0fca0fc90fc80fc80fc80fc80fc70fc70fc60fc50fc50fc50fc40fc3,0xfd30fd20fd10fd10fd00fcf0fce0fce0fce0fce0fcd0fcd0fcc0fcc0fcc0fcb,0xfd90fd90fd803440344034303430fd70fd60fd60fd60fd50fd50fd40fd30fd3,0xfe20fe10fe00fe00fdf0fdf0fde0fde0fdd0fdd0fdd0fdc0fdc0fdb0fda0fda,0xfed0fed0fec0feb0feb0fea0fe90fe80fe70fe70fe60fe50fe40fe30fe30fe2,0xff80ff80ff70ff70ff60ff60ff50ff40ff30ff20ff10ff10ff00fef0fef0fee,0x100510041004100310021002100110000fff0ffe0ffd0ffc0ffb0ffa0ffa0ff9,0x1012101210111010100f100e100d100d100c100b100a10091008100810071006,0x101b101b101a101a101a10191019101910181017101610161015101410131013,0x10211021102010201020101f101f101f101e101e101e101e101d101d101d101c,0x10241024102410241023102310231023071f1022102210221022102210211021,0x102c102c02ec02eb102b102a1029102810281028102710271027102610261025,0x103810371036103610351035103410331032103210311030102f102e102e102d,0x1045104410431043104210411040103f103f103e103d103c103b103b103a1039,0x74c074c104f104f104e104d104c104c104b104a104a10491048104810471046]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_768 : ∀ i : Fin 32, refOK localPhase8 refs8 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_800 : ∀ i : Fin 32, refOK localPhase8 refs8 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_832 : ∀ i : Fin 32, refOK localPhase8 refs8 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_864 : ∀ i : Fin 32, refOK localPhase8 refs8 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_896 : ∀ i : Fin 32, refOK localPhase8 refs8 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_928 : ∀ i : Fin 32, refOK localPhase8 refs8 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_960 : ∀ i : Fin 32, refOK localPhase8 refs8 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_992 : ∀ i : Fin 32, refOK localPhase8 refs8 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 1024) : refOK localPhase8 refs8 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked8_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked8_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked8_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked8_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked8_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked8_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked8_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked8_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c3]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((864:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((864:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((832:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((864:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((832:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((864:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((864:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((928:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((864:ℝ)*(Real.pi/1024)) ((928:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((896:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((864:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((928:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((928:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((960:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((928:ℝ)*(Real.pi/1024)) ((960:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((960:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((992:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((960:ℝ)*(Real.pi/1024)) ((992:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((992:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
            244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
