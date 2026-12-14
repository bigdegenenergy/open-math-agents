import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  | 0 => #[0x3f1b00,0x401b00,0x110011401b01,0x1e001d401b02,0x290028401b03,0x340033411a03,0x3d003b411a04,0x460043411a05,0x550051421a06,0x62005d431a07,0x6a0064431a08,0x76006f441a09,0x7e0075441a0a,0x89007e451a0b,0x910084451a0c,0x940087461a0c,0x9f0090471a0d,0xa60095471a0e,0xaf009b48190f,0xb900a2491910,0xc000a6491911,0xc200a84a1911,0xcc00ae4b1912,0xd500b44c1913,0xdc00b74c1914,0xdf00b94d1914,0xe800be4e1915,0xf100c24f1916,0xf700c54f1917,0xfa00c6501917,0x10100c6511818,0x10900c9521819,0x10b00ca531819,0x11400cc54181a,0x11d00ce55181b,0x12500cf56181c,0x12700d057181c,0x12b00cb57171d,0x12d00cb58171d,0x12f00cc59171d,0x13500cc59171e,0x13700cc5a171e,0x13f00cc5b171f,0x14100cc5c171f,0x13e00c65c161f,0x13800c65c161e,0x13500bf5c151e,0x13400bf5b151e,0x12d00bf5b151d,0x12c00bf5a151d,0x12500bf5a151c,0x12100b859141c,0x11b00b859141b,0x11900b758141b,0x11300b758141a,0x11100b757141a,0x10b00b7571419,0x10900b7561419,0x10100b6551418,0xf900b5541417,0xf700af541317,0xef00ae531316,0xe900ad531315,0xe700ac521315]
  | 1 => #[0xde00aa511314,0xd600a8501313,0xce00a54f1312,0xc500a14e1311,0xc1009b4d1211,0xbb009a4d1210,0xb200954c120f,0xaf00934b120f,0xa900904b120e,0xa0008b4a120d,0x97008549120c,0x8d007e48120b,0x87007948110a,0x83007547110a,0x78006d461109,0x720069461108,0x670060451107,0x5c0057441106,0x4f004c431105,0x490046431104,0x3b0039421103,0x310030411103,0x2a0029411002,0xf000f401001,0x401000,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3d1003,0x3c0f03,0x3c0f04,0x3c0f05,0x3b0f06,0x3a0f07,0x3a0f08,0x900043a0f09,0x27001d3a0f0a,0x390e0a,0x26001b390e0b,0x370029390e0c,0x440034390e0d,0x480035380e0e,0x53003e380e0f,0x5e0046380e10,0x650048380d11,0x6e004e380d12,0x7c0058390d13,0x85005c390d14,0x8d0060390d15,0x91005e390c16,0x9c00643a0c17,0xa400663a0c18,0xa800693b0c18,0xae006a3b0c19,0xae00663c0b19,0xb400673c0b1a,0xbe00693d0b1b,0xc4006a3d0b1c,0xc7006b3e0b1c,0xcb006c3f0b1c,0xd0006d3f0b1d,0xcb00643f0a1d,0xce0065400a1d]
  | 2 => #[0xd60066410a1e,0xd80066420a1e,0xda0066430a1e,0xe00066430a1f,0xdc005d44091f,0xde005d45091f,0xe0005d46091f,0xe2005f47091f,0xe4006648091f,0xdd006648081f,0xdf006c49081f,0xe100724a081f,0xe300784b081f,0xd700784b071e,0xd9007d4c071e,0xdb00824d071e,0xd800824d071d,0xda00874e071d,0xce00874e061c,0xcb00874e061b,0xcd008c4f061b,0xca008c4f061a,0xc6008c4f0619,0xbf008c4f0519,0xbc008c4f0518,0xb9008c4f0517,0xb6008c4f0516,0xab008c4f0415,0xa900874e0415,0xa600874e0414,0xa300874e0413,0x9e00824d0412,0x9b00824d0411,0x98007d4c0411,0x8f007d4c0310,0x8c007d4c030f,0x8900784b030f,0x8700784b030e,0x8000724a030d,0x7e00724a030c,0x7800724a020c,0x72006c49020b,0x6b006648020a,0x65005f470209,0x62005f470208,0x5b0058460207,0x580058460206,0x520050450206,0x480048440105,0x480048440104,0x3e003e430103,0x330033420103,0x330033420102,0x240024410101,0x400100,0x3f0100,0x3f0000,0x3e0000,0x3d0001,0x3c0002,0x3c0003,0x3b0003,0x3a0004,0x390005]
  | 3 => #[0x380006,0x370007,0x360008,0x350009,0x35000a,0x34000a,0x33000b,0x32000c,0x31000d,0x30000e,0x30000f,0x2f000f,0x2e0010,0x2e0011,0x2d0011,0x2c0012,0x2b0013,0x2b0014,0x2a0014,0x290015,0x280016,0x280017,0x270017,0x270018,0x260018,0x260019,0x250019,0x25011a,0x25011b,0x25011c,0x24011c,0x24011d,0x24021d,0x24021e,0x25021e,0x25021f,0x26031f,0x27031f,0x2e000728041f,0x39000b29041f,0x42000e2a041f,0x4a00122b041f,0x5a001b2c051e,0x60001e2d051e,0x6600212e051e,0x6400212f051d,0x75002d30061d,0x73002d31061c,0x78003032061c,0x75003033061b,0x73003034061a,0x7c003934071a,0x7a0039350719,0x7e003b360719,0x7c003c370718,0x7a003d380717,0x7f003f390717,0x79003d390716,0x770042390815,0x7c00453a0815,0x7b00463b0814,0x7900473c0813,0x7200453c0812,0x75004c3d0911]
  | 4 => #[0x6e00493d0910,0x6c004b3e090f,0x6500483e090e,0x6400493f090d,0x5d00463f090c,0x60004a3f0a0c,0x5900463f0a0b,0x590048400a0a,0x510043400a09,0x4a003f400a08,0x43003a400a07,0x3b0034400a06,0x34002f400b05,0x2b0028400b04,0x220020400b03,0x190018400b02,0xe000e400b01,0x400b00,0x3f0b00,0x3f0c00,0x3e0c01,0x3e0c02,0x3e0c03,0x3d0c03,0x3d0c04,0x3c0c05,0x3c0d06,0x3b0d06,0x3b0d07,0x3a0d08,0x3a0d09,0x390d0a,0x380d0a,0x380d0b,0xa0003370d0c,0x15000b370e0c,0x1d0010360e0d,0x230015350e0e,0x370025350e0f,0x2a0019340e0f,0x31001d330e10,0x42002b330e11,0x370022320e11,0x3d0026310e12,0x380022300f12,0x49002f300f13,0x4f00322f0f14,0x46002b2e0f14,0x4d002f2d0f15,0x5400332c0f16,0x5b00372b0f17,0x6600402a1018,0x60003b291018,0x6d0044291019,0x67003f281019,0x600039271019,0x6e004327101a,0x67003d26101a,0x6f004125101b,0x7b004b24111c,0x76004723111c,0x82004f23111d,0x7d004a22111d,0x77004621111d]
  | 5 => #[0x84004e21111e,0x7f004a20111e,0x85005020121e,0x91005820121f,0x96005d20131f,0x8a005520131e,0x8f005b20141e,0x94005f21141e,0x87005621141d,0x8c005b22141d,0x7f005222141c,0x85005623141c,0x78004d23141b,0x7c005223151b,0x74004d24151a,0x6c0048251519,0x72004d261519,0x640042261518,0x6a0048271518,0x5b003d271517,0x620043281517,0x56003b281616,0x4d0034291615,0x43002d2a1614,0x4c00352b1614,0x3800242b1613,0x2c001a2c1612,0x3900262d1612,0x1c000e2d1611,0x2d001d2e1611,0x2000122f1610,0x7000130160f,0x29001c31170f,0x31170e,0x32170d,0x33170c,0x34170c,0x34170b,0x35170a,0x36170a,0x371709,0x371708,0x381707,0x391706,0x3a1706,0x3a1705,0x3b1804,0x3c1803,0x3d1802,0x3e1801,0x3e1800,0x3f1800,0x401800,0x100010401801,0x2b002b411802,0x330032411803,0x3d003c421903,0x450043421904,0x4c0049421905,0x540050421906,0x5a0056431906,0x62005d431907,0x6a0063431908,0x710069431909]
  | 6 => #[0x7d007444190a,0x85007944190b,0x8c007f44190c,0x94008544190d,0x9b008a44190e,0xa40091441a0f,0xab0096441a10,0xb3009b441a11,0xba00a0441a12,0xb7009d431a12,0xbf00a2431a13,0xc700a6431a14,0xce00ab431a15,0xcc00a9421a15,0xd300ad421a16,0xdb00b1421a17,0xd900af411a17,0xe200b6411b18,0xe800b8401b19,0xe500b63f1b19,0xed00ba3f1b1a,0xf200bc3e1b1b,0xf800bd3d1b1c,0xf500bb3c1b1c,0xfd00bf3c1b1d,0xfb00bd3b1b1d,0xf800bb3a1b1d,0xfe00bd391b1e,0xfd00be381c1e,0xfa00bc371c1e,0x10300c0371c1f,0x10100be361c1f,0xfe00bc351c1f,0xfb00ba341c1f,0xf800b8331c1f,0xf500b6321c1f,0xf200b4311c1f,0xef00b1301c1f,0xed00af2f1c1f,0xe300aa2f1c1e,0xe000a72e1c1e,0xdd00a52d1c1e,0xd500a22d1d1d,0xc800992c1d1c,0xbd00932c1d1b,0xb3008b2c1d1a,0xa800842c1d19,0x9d007c2c1d18,0x9100732c1d17,0x8500692c1d16,0x7d00642d1d15,0x7000592d1d14,0x6800532e1d13,0x5900472e1d12,0x5000402f1d11,0x470038301d10,0x320025301d0f,0x3e0031311d0f,0x25001a311d0e,0x12000a321d0d,0x321d0c,0x331d0c,0x341d0b,0x341e0a]
  | 7 => #[0x351e0a,0x351e09,0x361e08,0x371e07,0x381e06,0x391e05,0x3a1e04,0x3b1e03,0x3c1e03,0x3c1e02,0x3d1e01,0x3e1e00,0x3f1e00,0x401e00,0x240024411e01,0x370036421e02,0x3e003d421e03,0x460045431e03,0x540052441e04,0x60005e451e05,0x670064451e06,0x6c0068461e06,0x770073471e07,0x7e0078471e08,0x890082481e09,0x94008b491e0a,0x9e00944a1e0b,0xa8009c4b1e0c,0xb200a34c1e0d,0xbb00ab4d1e0e,0xc200b04d1e0f,0xc500b24e1e0f,0xcc00b64e1e10,0xd500bd4f1e11,0xd800bf501e11,0xde00c3501e12,0xe100c5511e12,0xe800c9511e13,0xee00cd511e14,0xf100cf521e14,0xf800d2521e15,0xfa00d4531e15,0x10100d7531e16,0x10800da531e17,0x10a00dc541e17,0x11100df541e18,0x11a00e3551e19,0x12100e5551e1a,0x12800e7551e1b,0x12a00e8561e1b,0x12f00e9551e1c,0x13100ea561e1c,0x13900ec561e1d,0x13700eb551e1d,0x13e00ed551e1e,0x13c00e9551d1e,0x14200e9541d1f,0x14000e9531d1f,0x13e00e8521d1f,0x13d00e7511d1f,0x13b00e6501d1f,0x13900e54f1d1f,0x13000e24e1d1e,0x12e00e14d1d1e]
  | 8 => #[0x12c00e04c1d1e,0x12200dd4b1d1d,0x12000db4a1d1d,0x11700d7491d1c,0x11500d6481d1c,0x10d00d3481d1b,0x10b00d1471d1b,0x10300ce471d1a,0x10100cd461d1a,0xf900c9461d19,0xf700c7451d19,0xeb00bf441c18,0xe100b9431c17,0xd700b2421c16,0xcf00ae421c15,0xc400a6411c14,0xb9009f401c13,0xb10099401c12,0xa500903f1c11,0x9d008a3f1c10,0x9400833f1c0f,0x90007f3e1c0f,0x8700783e1c0e,0x7e00713e1c0d,0x7400693e1c0c,0x6b00613e1c0b,0x6100593e1c0a,0x56004f3e1b09,0x42003c3d1b08,0x40003b3e1b07,0x3300303e1b06,0x2400213e1b05,0xb00093e1b04,0x3e1b03,0x3e1b02,0x3f1b01,0x3f1900,0x401900,0x110010401901,0x1d001d401902,0x290027401903,0x340033411903,0x3c003a411904,0x450042411905,0x690062431808,0x75006d441809,0x7c007344180a,0x88007c45180b,0x8f008145180c,0x92008546180c,0x9d008d47180d,0xa4009147180e,0xae009948180f,0xb800a0491810,0xbd00a1491711,0xc000a44a1711,0xc900a94b1712,0xd200af4c1713,0xd900b14c1714,0xdc00b34d1714,0xe400b84e1715,0xed00bb4f1716,0xf400bd4f1717,0xf600bf501717]
  | 9 => #[0xff00c2511718,0x10500bf521619,0x10700c0531619,0x11000c254161a,0x11800c355161b,0x12000c456161c,0x12200c457161c,0x12900c557161d,0x12b00c558161d,0x12800be58151d,0x12a00bf59151d,0x13000bf59151e,0x13200bf5a151e,0x13a00bf5b151f,0x13700bc5b141f,0x13900bf5c141f,0x13500bf5c131f,0x12f00bf5c131e,0x12e00bc5b131e,0x12800bc5b131d,0x12300b85a121d,0x11d00b85a121c,0x11c00b559121c,0x11600b559121b,0x11400b158121b,0x10e00b158121a,0x10c00ad57121a,0x10600ad571219,0x10400ad571119,0x10200a9561119,0xfa00a5551118,0xf300a1541117,0xeb00a1531116,0xe500a1531115,0xe300a0521115,0xdb009f511114,0xd10098501013,0xc900964f1012,0xc000944e1011,0xbe00934d1011,0xb800924d1010,0xb0008e4c100f,0xad008c4b100f,0xa7008a4b100e,0x9d00834a0f0d,0x94007e490f0c,0x8a0078480f0b,0x850075480f0a,0x810072470f0a,0x77006a460f09,0x710067460f08,0x66005e450f07,0x5a0054440e06,0x4e004a430e05,0x480045430e04,0x3a0038420e03,0x30002e410e03,0x290028410e02,0xf000e400e01,0x400e00,0x3f0d00,0x3e0d00,0x3e0d01,0x3d0d02]
  | 10 => #[0x3d0d03,0x3c0d03,0x3c0d04,0x3c0d05,0x3b0c06,0x3a0c07,0x3a0c08,0x3a0c09,0x1b00113a0c0a,0x390c0a,0x16000c390b0b,0x2c001d390b0c,0x3a0028390b0d,0x3d0029380b0e,0x490032380b0f,0x540039380b10,0x5e003f380b11,0x5a003a380a11,0x630040380a12,0x710049390a13,0x79004c390a14,0x810050390a15,0x880052390a16,0x8f00503a0917,0x9600523a0918,0x9a00543b0918,0xa000553b0919,0xa400573c0919,0xaa00583c091a,0xa500503c081a,0xae00513d081b,0xb300523d081c,0xb700523e081c,0xba00533f081c,0xbf00533f081d,0xb8004a3f071d,0xbb004a40071d,0xc2004a41071e,0xc4004a42071e,0xc7004a43071e,0xcb004a43071f,0xc4004844061f,0xc6005045061f,0xc8005846061f,0xca005f47061f,0xcc006648061f,0xc2006648051f,0xc4006c49051f,0xc500724a051f,0xc700784b051f,0xb800784b041e,0xba007d4c041e,0xbb00824d041e,0xb900824d041d,0xbb00874e041d,0xa900874e031c,0xa800874e031b,0xa9008c4f031b,0xa8008c4f031a,0x90008c4f021a,0x90008c4f0219,0x8f008c4f0218,0x8f008c4f0217,0x8f008c4f0216]
  | 11 => #[0x8c008c4f0115,0x8700874e0115,0x8700874e0114,0x8700874e0113,0x8200824d0112,0x8200824d0111,0x7d007d4c0011,0x7d007d4c0010,0x7d007d4c000f,0x7800784b000f,0x7800784b000e,0x7200724a000d,0x7200724a000c,0x6c006c49000b,0x66006648000a,0x5f005f470009,0x5f005f470008,0x580058460007,0x580058460006,0x500050450006,0x480048440005,0x480048440004,0x3e003e430003,0x330033420003,0x330033420002,0x240024410001,0x400000,0x32010c,0x31010d,0x30010e,0x30010f,0x2f010f,0x2e0110,0x2e0111,0x2d0211,0x2c0212,0x2b0213,0x2b0214,0x2a0214,0x290215,0x280216,0x280317,0x270317,0x270318,0x260318,0x260319,0x250419,0x25041a,0x25041b,0x25041c,0x24041c,0x24041d,0x24051d,0x24051e,0x25051e,0x30000a25061e,0x41001125061f,0x49001526061f,0x51001827061f,0x66002528071f,0x6c002929071f,0x71002c2a071f,0x76002e2b071f,0x7d00362c081e]
  | 12 => #[0x8200392d081e,0x86003c2e081e,0x83003b2f081d,0x8f004630091d,0x8c004631091c,0x90004832091c,0x8d004833091b,0x8a004834091a,0x90004f340a1a,0x8d004f350a19,0x910052360a19,0x8e0052370a18,0x8b0052380a17,0x900055390a17,0x850055390b15,0x8a00593a0b15,0x8700593b0b14,0x8500593c0b13,0x7d00563c0b12,0x7b00573d0b11,0x7700583d0c10,0x7500583e0c0f,0x6d00543e0c0e,0x6c00553f0c0d,0x6400513f0c0c,0x5e004e3f0d0b,0x5e0050400d0a,0x56004a400d09,0x4e0045400d08,0x46003f400d07,0x3e0038400d06,0x360031400d05,0x2d002b400e04,0x240022400e03,0x1a0019400e02,0x3f0e00,0x3e0f01,0x3e0f02,0x3e0f03,0x3d0f03,0x3d0f04,0x3c0f06,0x3b0f07,0x3a1008,0x11000a3a1009,0x16000e39100a,0x38100a,0x1b001238100b,0x21001637100c,0x28001a36100d,0x2e001f35100e,0x43003135110f,0x38002734110f,0x3f002c331110,0x4e0038331111,0x450030321111,0x4b0034311112,0x42002c301112,0x520038301113,0x58003c2f1114,0x5000352e1114,0x5700392d1115,0x5b003e2d1215,0x6200422c1216]
  | 13 => #[0x6900462b1217,0x70004a2a1218,0x6a0045291218,0x76004e291219,0x710049281219,0x6b0044271219,0x7c005227131a,0x77004d26131a,0x7e005225131b,0x85005624131c,0x80005123131c,0x8c005923131d,0x87005522131d,0x9b006220141f,0x9f006720151f,0xa4006c20161f,0x98006520161e,0x9c006821161e,0x90006021161d,0x95006422161d,0x88005c22161c,0x91006423171c,0x84005b23171b,0x7c005624171a,0x740051251719,0x7a0056261719,0x6c004b261718,0x720051271718,0x630045271717,0x6a004b281717,0x5a003f281716,0x510038291715,0x55003c291815,0x4c00352a1814,0x54003d2b1814,0x41002d2b1813,0x3600242c1812,0x41002e2d1812,0x29001a2d1811,0x3700262e1811,0x2b001c2f1810,0x1c001030180f,0x2e002031180f,0x31180e,0x32190d,0x33190c,0x34190c,0x34190b,0x35190a,0x36190a,0x371909,0x371908,0x381907,0x391906,0x3a1906,0x3a1905,0x3b1904,0x3c1903,0x3d1a02,0x3e1a01,0x3e1a00,0x3f1a00,0x401a00,0x110010401a01]
  | 14 => #[0x2c002b411a02,0x3d003c421a03,0x450043421a04,0x4d004a421a05,0x5b0057431a06,0x6b0065431b08,0x73006b431b09,0x7f0076441b0a,0x86007c441b0b,0x8e0082441b0c,0x950087441b0d,0x9d008d441b0e,0xa50092441b0f,0xac0098441b10,0xb4009d441b11,0xbc00a2441b12,0xb9009f431b12,0xc000a4431b13,0xc800a9431b14,0xca00ab431c14,0xd100b0431c15,0xdf00b7421c17,0xdc00b5411c17,0xe400b9411c18,0xea00bb401c19,0xe700b93f1c19,0xef00bd3f1c1a,0xf400bf3e1c1b,0xfa00c13d1c1c,0xf700bf3c1c1c,0x10000c23c1c1d,0xfd00c03b1c1d,0xfa00be3a1c1d,0x10000c0391c1e,0x10000c2381d1e,0xfd00c0371d1e,0x10600c4371d1f,0x10300c2361d1f,0x10000c0351d1f,0xfe00be341d1f,0xfb00bc331d1f,0xf800b9321d1f,0xf500b7311d1f,0xf200b5301d1f,0xef00b32f1d1f,0xe600ad2f1d1e,0xe300ab2e1d1e,0xdf00a82d1d1e,0xaa00872c1e19,0x9f007e2c1e18,0x9300762c1e17,0x87006c2c1e16,0x8000672d1e15,0x72005c2d1e14,0x6a00562e1e13,0x5b00492e1e12,0x5300422f1e11,0x4a003b301e10,0x350029301e0f,0x400033311e0f,0x28001e311e0e,0x18000f321e0d,0x321e0c,0x331e0c]
  | 15 => #[0x341e0b,0xf800d1531d15,0xff00d5531d16,0x10600d7531d17,0x10800d9541d17,0x10f00dc541d18,0x11800df551d19,0x11f00e2551d1a,0x12600e4551d1b,0x12800e5561d1b,0x12e00e5551d1c,0x12f00e6561d1c,0x13700e8561d1d,0x13500e7551d1d,0x13a00e3511c1f,0x13900e2501c1f,0x13700e14f1c1f,0x12d00de4e1c1e,0x12c00dd4d1c1e,0x12a00dc4c1c1e,0x12000d94b1c1d,0x11e00d84a1c1d,0x11500d4491c1c,0x11300d2481c1c,0x10b00d0481c1b,0x10900ce471c1b,0x10100cb471c1a,0xff00c9461c1a,0xf800c6461c19,0xf500c4451c19,0xea00bc441b18,0xdf00b6431b17,0xd500b0421b16,0xcd00ab421b15,0xc300a4411b14,0xb8009d401b13,0xb00097401b12,0xa4008e3f1b11,0x9b00883f1b10,0x9300823f1b0f,0x8e007d3e1b0f,0x8600773e1b0e,0x7b006e3e1a0d,0x7200673e1a0c,0x69005f3e1a0b,0x5f00573e1a0a,0x55004e3e1a09,0x41003b3d1a08,0x3f003a3e1a07,0x32002f3e1a06,0x2300203e1a05,0x900073e1a04,0x3e1a03,0x3e1902,0x3f1901,0x3f1700,0x401700,0x100010401701,0x1d001c401702,0x280027401703,0x330032411703,0x3c003a411704,0x440041411705,0x53004f421706]
  | 16 => #[0x61005b431707,0x680061431708,0x74006c441709,0x7b007044160a,0x86007945160b,0x8d007e45160c,0x91008246160c,0x9b008a47160d,0xa2008e47160e,0xac009548160f,0xb5009b491610,0xbc009f491611,0xbf00a14a1611,0xc600a44b1512,0xcf00a84c1513,0xd600ab4c1514,0xd800ad4d1514,0xe100b04e1515,0xea00b34f1516,0xf000b54f1517,0xf200b6501517,0xf900b3511418,0x10100b4521419,0x10300b5531419,0x10b00b654141a,0x11300b755141b,0x11b00b756141c,0x11b00b057131c,0x12100b057131d,0x12200b158131d,0x12400b559131d,0x12a00b559131e,0x12c00b85a131e,0x13000bc5b121f,0x13200bf5c121f,0x12f00bf5c111f,0x12900bf5c111e,0x12400bc5b101e,0x11f00bc5b101d,0x11d00b85a101d,0x11700b85a101c,0x11500b559101c,0x11000b559101b,0x10b00b1580f1b,0x10600b1580f1a,0x10400ad570f1a,0xff00ad570f19,0xfc00a9560f19,0xf500a5550f18,0xee00a1540f17,0xeb00a1540e17,0xe4009d530e16,0xde009d530e15,0xdc0099520e15,0xd40095510e14,0xcd0090500e13,0xc5008c4f0e12,0xbb00874e0d11,0xb800824d0d11,0xb300824d0d10,0xab007f4c0d0f,0xa8007e4b0d0f,0xa2007e4b0d0e,0x9a007b4a0d0d]
  | 17 => #[0x910077490d0c,0x87006f480c0b,0x81006d480c0a,0x7d006a470c0a,0x740064460c09,0x6e0062460c08,0x64005a450c07,0x590052440c06,0x580050440b06,0x4c0047430b05,0x470043430b04,0x390037420b03,0x2f002d410b03,0x280027410b02,0x3f0a00,0x3e0a00,0x3e0a01,0x3d0a02,0x3d0a03,0x3c0a03,0x3c0a04,0x3c0a05,0x3b0a06,0x3b0906,0x3a0907,0x3a0908,0x3a0909,0x3a090a,0x39090a,0x39090b,0x21001239090c,0x19000b39080c,0x2c001939080d,0x2d001838080e,0x3a002238080f,0x460029380810,0x50002f380811,0x4a0028380711,0x53002d380712,0x630036390713,0x6a0039390714,0x72003b390715,0x7d00393a0617,0x83003a3a0618,0x88003c3b0618,0x8d003c3b0619,0x92003d3c0619,0x97003e3c061a,0x8e00343c051a,0x9700353d051b,0x9c00353d051c,0x9f00363e051c,0xa200363f051c,0xa600363f051d,0x9b002c3f041d,0x9e002c40041d,0xa4002c41041e,0xa6003342041e,0xa8003e43041e,0xab003e43041f,0x9d004844031f,0x9f005045031f,0xa1005846031f,0x8b005f47021f]
  | 18 => #[0x8d006648021f,0x8d006c49021f,0x8e00724a021f,0x8f00784b021f,0x7800784b011e,0x7d007d4c011e,0x8200824d011e,0x8200824d011d,0x8700874e001d,0x8700874e001c,0x8700874e001b,0x8c008c4f001b,0x8c008c4f001a,0x8c008c4f0019,0x8c008c4f0018,0x8c008c4f0017,0x8c008c4f0016,0x8c008c4f0015,0x8700874e0015,0x8700874e0014,0x8700874e0013,0x8200824d0012,0x8200824d0011,0x3f0200,0x3e0200,0x3d0201,0x3c0202,0x3c0203,0x3b0203,0x3a0204,0x390205,0x380206,0x380306,0x370307,0x360308,0x350309,0x35030a,0x34030a,0x33040b,0x32040c,0x31040d,0x30040e,0x30040f,0x2f040f,0x2e0410,0x2e0411,0x2d0511,0x2c0512,0x2b0513,0x2b0514,0x2a0514,0x290515,0x290615,0x280616,0x280617,0x270617,0x270618,0x260618,0x260619,0x250719,0x25071a,0x25071b,0x19000325071c,0x24071c]
  | 19 => #[0x25000724071d,0x3a001124081d,0x4b001924081e,0x53001e25081e,0x5e002625091e,0x6a002c25091f,0x70003026091f,0x75003327091f,0x83003e280a1f,0x880041290a1f,0x8d00442a0a1f,0x9100472b0a1f,0x94004d2c0b1e,0x9800502d0b1e,0x9c00532e0b1e,0x9800522f0b1d,0x9c0055300b1d,0x9e005b310c1c,0xa2005d320c1c,0x9e005d330c1b,0x9a005c340c1a,0x9b0062350d19,0x9f0065360d19,0x9b0064370d18,0x980064380d17,0x9c0067390d17,0x940064390d16,0x9400683a0e15,0x9100683b0e14,0x8e00683c0e13,0x8600643c0e12,0x8400643d0e11,0x7c005f3d0e10,0x7b00633e0f0f,0x74005e3e0f0e,0x71005e3f0f0d,0x6a00593f0f0c,0x6200533f0f0b,0x600054400f0a,0x5a0050401009,0x520049401008,0x490043401007,0x41003c401006,0x380034401005,0x2f002c401004,0x250023401003,0x1b001a401102,0xf000f401101,0x401100,0x3f1100,0x3e1101,0x3e1102,0x3e1103,0x3d1103,0x3d1104,0x3c1205,0x3c1206,0x3b1206,0x3b1207,0x3a1208,0x1a00133a1209,0x1f001639120a,0x38120a,0x24001a38120b]
  | 20 => #[0x2d002237130c,0x33002636130d,0x39002b35130e,0x49003835130f,0x40002f34130f,0x460033331310,0x55003f331311,0x4c0038321311,0x53003c311312,0x4e0038301412,0x5d0044301413,0x6300482f1414,0x5c00422e1414,0x6300472d1415,0x6a004b2c1416,0x71004f2b1417,0x7800532a1418,0x72004e291418,0x83005c291519,0x7d0057281519,0x780052271519,0x84005b27151a,0x7f005726151a,0x87005b25151b,0x8e005f24151c,0x89005b23151c,0x99006823161d,0xa8007120171f,0x9c006920171e,0xa0006e20181e,0xa4007121181e,0x98006921181d,0x9d006d22181d,0x90006422181c,0x95006823181c,0x88006023181b,0x8c006423191b,0x84005e24191a,0x7c0059251919,0x81005e261919,0x730053261918,0x790058271918,0x6b004d271917,0x710053281917,0x620047281916,0x590040291915,0x4f00392a1914,0x5700402b1914,0x4900352b1a13,0x3e002d2c1a12,0x4800362d1a12,0x3200232d1a11,0x3e002e2e1a11,0x3300252f1a10,0x26001a301a0f,0x350027311a0f,0x15000b311a0e,0x321a0d,0x331a0c,0x341a0c,0x341a0b,0x351a0a,0x361a0a,0x371b09]
  | 21 => #[0x371b08,0x381b07,0x391b06,0x3a1b06,0x3a1b05,0x3b1b04,0x3c1b03,0x3d1b02,0x3e1b01,0x3e1b00,0x2c002b411b02,0x340033411b03,0x3e003c421c03,0x450044421c04,0x4e004b421c05,0x560052421c06,0x5c0058431c06,0x63005f431c07,0x6b0065431c08,0x73006c431c09,0x7f0077441c0a,0x87007d441c0b,0x8f0083441c0c,0x960089441c0d,0x9e008e441c0e,0xa60094441c0f,0xae0099441c10,0xb5009f441c11,0xbd00a4441c12,0xba00a1431c12,0xc200a6431c13,0xcb00ad431d14,0xd300b2431d15,0xd000b0421d15,0xd800b5421d16,0xe000b9421d17,0xde00b7411d17,0xe600bc411d18,0xec00be401d19,0xe900bc3f1d19,0xf100c03f1d1a,0xf700c23e1d1b,0xfc00c43d1d1c,0xf900c23c1d1c,0x10200c63c1d1d,0xff00c43b1d1d,0xfc00c23a1d1d,0x10200c4391d1e,0xfa00bd321e1f,0xf800bb311e1f,0xf500b8301e1f,0xf200b62f1e1f,0xe800b12f1e1e,0xe500ae2e1e1e,0xe200ac2d1e1e,0xd800a62d1e1d,0xca009c2c1e1c,0xc000962c1e1b,0xb5008e2c1e1a,0x60005d451d05,0x670063451d06,0x6c0068461d06,0x770072471d07,0x7e0078471d08]
  | 22 => #[0x890081481d09,0x93008a491d0a,0x9d00934a1d0b,0xa7009b4b1d0c,0xb100a24c1d0d,0xbb00aa4d1d0e,0xc100ae4d1d0f,0xc400b14e1d0f,0xcb00b54e1d10,0xd400bb4f1d11,0xd700be501d11,0xdd00c1501d12,0xe000c3511d12,0xe600c7511d13,0xed00cb511d14,0xef00cc521d14,0xf600d0521d15,0x12600e1561c1b,0x12c00e1551c1c,0x12d00e2561c1c,0x13500e4561c1d,0x13300e3551c1d,0x13a00e4551c1e,0x14000e5541c1f,0x13e00e4531c1f,0x13c00e3521c1f,0x13800de511b1f,0x13600dd501b1f,0x13400dc4f1b1f,0x12b00da4e1b1e,0x12900d94d1b1e,0x12700d84c1b1e,0x11e00d54b1b1d,0x11c00d44a1b1d,0x11300d0491b1c,0x11100cf481b1c,0x10900cc481b1b,0x10500c7471a1b,0xfd00c4471a1a,0xfb00c3461a1a,0xf400c0461a19,0xf200be451a19,0xe800b9441a18,0xde00b3431a17,0xc100a2411a14,0xb50098401913,0xad0093401912,0xa1008a3f1911,0x9900843f1910,0x90007e3f190f,0x8c007a3e190f,0x8300733e190e,0x7a006c3e190d,0x7100653e190c,0x68005e3e190b,0x5e00563e190a,0x53004c3e1809,0x3f00393d1808,0x3d00383e1807,0x30002d3e1806,0x21001e3e1805,0x200003e1804,0x3e1803,0x3e1802]
  | 23 => #[0x3f1801,0x3f1600,0x401500,0x100010401501,0x1c001b401502,0x270026401503,0x330031411503,0x3b0039411504,0x430040411505,0x52004e421506,0x60005a431507,0x66005f431408,0x720069441409,0x79006e44140a,0x84007745140b,0x8b007b45140c,0x8f007f46140c,0x99008647140d,0x9f008a47140e,0xa9009148140f,0xb10094491310,0xb70097491311,0xba00994a1311,0xc3009d4b1312,0xcc00a14c1313,0xd200a34c1314,0xd500a54d1314,0xdd00a84e1315,0xe400a54f1216,0xea00a54f1217,0xec00a6501217,0xf400a7511218,0xfc00a8521219,0xfe00a8531219,0x10600a954121a,0x10400a154111a,0x10b00a555111b,0x11300a956111c,0x11500ad57111c,0x11b00ad57111d,0x11c00b158111d,0x11e00b559111d,0x12400b559111e,0x12000b559101e,0x12200b85a101e,0x12900bc5b101f,0x12b00bf5c101f,0x12700bf5c0f1f,0x12300bf5c0e1f,0x11e00bf5c0e1e,0x11c00bc5b0e1e,0x11700bc5b0e1d,0x11300bc5b0d1d,0x11100b85a0d1d,0x10d00b85a0d1c,0x10b00b5590d1c,0x10600b5590d1b,0x10400b1580d1b,0xff00b1580d1a,0xfd00ad570d1a,0xf500ad570c19,0xf300a9560c19,0xec00a5550c18,0xe500a1540c17]
  | 24 => #[0xdb009d530b16,0xd6009d530b15,0xd40099520b15,0xcd0095510b14,0xc60090500b13,0xbe008c4f0b12,0xb700874e0b11,0xb100824d0a11,0xad00824d0a10,0xa5007d4c0a0f,0xa200784b0a0f,0x9d00784b0a0e,0x9500724a0a0d,0x8c006c490a0c,0x840066480a0b,0x7d006648090a,0x79005f47090a,0x70005a460909,0x6b0059460908,0x610054450907,0x56004d440906,0x4b0044430905,0x450040430804,0x380035420803,0x2d002b410803,0x280026410802,0xd000d400801,0x400800,0x3f0800,0x3f0700,0x3e0700,0x3e0701,0x3d0702,0x3d0703,0x3c0703,0x3c0704,0x3c0705,0x3b0706,0x3b0606,0x3a0607,0x3a0608,0x3a0609,0x3a060a,0x39060a,0x39060b,0x39060c,0x39050c,0x8000139050d,0x38050e,0x20000b38050f,0x2f0013380510,0x3b0019380511,0x300011380411,0x3a0015380412,0x4c001e390413,0x530020390414,0x5a0022390415,0x610023390416,0x60001d3a0317,0x66001d3a0318,0x6b001f3b0318,0x6f001f3b0319,0x6400153c0219,0x6700153c021a]
  | 25 => #[0x6e00163d021b,0x7100163d021c,0x7500163e021c,0x7800163f021c,0x7a00163f021d,0x5d000b3f011d,0x5f000b40011d,0x61002441011e,0x63003342011e,0x64003e43011e,0x3e003e43001f,0x48004844001f,0x50005045001f,0x58005846001f,0x5f005f47001f,0x66006648001f,0x6c006c49001f,0x7200724a001f,0x7800784b001f,0x7800784b001e,0x7d007d4c001e,0x8200824d001e,0x8200824d001d,0x86007d4c0211,0x85007d4c0210,0x83007d4c020f,0x8000784b020f,0x7f00784b020e,0x7900724a020d,0x70006648030a,0x69005f470309,0x66005f470308,0x5d0058460307,0x5b0058460306,0x560050450406,0x4d0048440405,0x490048440404,0x3e003e430403,0x350033420403,0x330033420402,0x240024410401,0x400400,0x3f0400,0x3f0500,0x3e0500,0x3d0501,0x3c0502,0x3c0503,0x3b0503,0x3a0504,0x390605,0x380606,0x370607,0x360608,0x350609,0x35060a,0x34060a,0x33070b,0x32070c,0x31070d,0x30070e,0x30070f,0x2f070f,0x2e0710]
  | 26 => #[0x2e0711,0x2d0811,0x2c0812,0x2b0813,0x2b0814,0x2a0814,0x290815,0x290915,0x280916,0x280917,0x270917,0x270918,0x260918,0x260919,0x250a19,0x27000b250a1a,0x3e0017250a1b,0x4e0020250a1c,0x45001b240a1c,0x550023240a1d,0x5f002b240b1d,0x6b0032240b1e,0x710036250b1e,0x7c003c250b1f,0x890047260c1f,0x8d004a270c1f,0x92004d280c1f,0x980054280d1f,0x9d0057290d1f,0xa100592a0d1f,0xa5005c2b0d1f,0xa0005b2c0d1e,0xa600612c0e1e,0xa900642d0e1e,0xad00662e0e1e,0xa900652f0e1d,0xac0068300e1d,0xa80067310e1c,0xb0006f320f1c,0xac006e330f1b,0xa7006d340f1a,0xa3006d350f19,0xa7006f360f19,0xa60074371018,0xa20073381017,0xa60076391017,0x9e0072391016,0x96006e391015,0x9a00713a1015,0x9700703b1014,0x9600733c1113,0x8e006f3c1112,0x8a006e3d1111,0x8200693d1110,0x7f00683e110f,0x7700633e110e,0x7500633f110d,0x6d005d3f110c,0x6e005f3f120c,0x6600593f120b,0x64005940120a,0x5c0053401209,0x54004c401208,0x4b0045401207]
  | 27 => #[0x42003e401206,0x3a0037401305,0x30002e401304,0x260025401303,0x1c001b401302,0x10000f401301,0x401300,0x3f1300,0x3e1401,0x3e1402,0x3e1403,0x3d1403,0x3d1404,0x3c1405,0x3c1406,0x3b1406,0x3b1407,0x3a1408,0x2000193a1409,0x28001f39150a,0x11000a38150a,0x2d002438150b,0x33002837150c,0x39002c36150d,0x3f003135150e,0x4f003e35150f,0x46003634150f,0x4c003a331510,0x5d0049331611,0x560042321611,0x5c0047311612,0x550040301612,0x63004b301613,0x6a004f2f1614,0x63004a2e1614,0x6a004e2d1615,0x7100532c1616,0x7800572b1617,0x83005f2a1718,0x7d005b291718,0x8a0064291719,0x85005f281719,0x7f005b271719,0x8c006427171a,0x87005f26171a,0x8e006425171b,0x96006824171c,0x9d006c23171d,0x99006922171d,0xac007620181f,0xb0007a20191f,0xa4007220191e,0xac007a211a1e,0xa00071211a1d,0xa40075221a1d,0x97006d221a1c,0x9c0070231a1c,0x8f0067231a1b,0x870062241a1a,0x7f005d251a19,0x840061261a19,0x7a005b261b18,0x7f0060271b18,0x710054271b17]
  | 28 => #[0x77005a281b17,0x69004e281b16,0x600047291b15,0x5600402a1b14,0x5e00472b1b14,0x4c00392b1b13,0x4200302c1b12,0x4b00392d1b12,0x3600272d1b11,0x4100312e1b11,0x3700282f1b10,0x2b001e301b0f,0x38002b311b0f,0x1b0011311b0e,0x70002321c0d,0x331c0c,0x15000d341c0c,0x341c0b,0x351c0a,0x361c0a,0x371c09,0x371c08,0x381c07,0x391c06,0x3a1c06,0x3a1c05,0x3b1c04,0x3c1c03,0x3d1c02,0x3e1c01,0x3e1c00,0x3f1c00,0x401c00,0x110011401c01,0x2c002b411c02,0x350033411c03,0x3e003d421d03,0x460044421d04,0x4e004b421d05,0x560053421d06,0x5c0059431d06,0x64005f431d07,0x6c0066431d08,0x74006d431d09,0x800078441d0a,0x88007e441d0b,0x900084441d0c,0x97008a441d0d,0x9f0090441d0e,0xa70095441d0f,0xaf009b441d10,0xb600a0441d11,0xbe00a6441d12,0xbb00a3431d12,0xc300a8431d13,0xf300c33f1e1a,0xf900c53e1e1b,0xfe00c73d1e1c,0xfb00c53c1e1c,0x10400c93c1e1d,0x10100c73b1e1d,0xff00c53a1e1d,0x10500c7391e1e,0x10200c5381e1e]
  | 29 => #[0xff00c3371e1e,0x10800c7371e1f,0x10600c5361e1f,0x10300c3351e1f,0x10000c1341e1f,0xfd00bf331e1f,0x341d0a,0x351d0a,0x351d09,0x361d08,0x371d07,0x381d06,0x391d05,0x3a1d04,0x3b1d03,0x3c1d03,0x3c1d02,0x3d1d01,0x3e1d00,0x3f1d00,0x401d00,0x240024411d01,0x370036421d02,0x460045431d03,0x530051441d04,0xba00a84d1c0e,0xc000ad4d1c0f,0xc300af4e1c0f,0xca00b34e1c10,0xd300b94f1c11,0xd500bc501c11,0xdc00bf501c12,0xdf00c1511c12,0xe500c5511c13,0xec00c8511c14,0xee00ca521c14,0xf500cd521c15,0xf700cf531c15,0xfe00d2531c16,0x10500d4531c17,0x10700d6541c17,0x10e00d8541c18,0x11700dc551c19,0x11d00de551c1a,0x12500e0551c1b,0x12400dd561b1b,0x12a00dd551b1c,0x12b00de561b1c,0x13200df561b1d,0x13100de551b1d,0x13800e0551b1e,0x13d00e0541b1f,0x13c00df531b1f,0x13900da531a1f,0x13700da521a1f,0x13600d9511a1f,0x13400d8501a1f,0x13200d84f1a1f,0x12900d54e1a1e,0x12700d44d1a1e,0x12300cf4c191e,0x11a00cc4b191d,0x11800cb4a191d,0x10e00c849191c]
  | 30 => #[0x10c00c748191c,0x10500c448191b,0x10300c347191b,0xfb00c047191a,0xf900bf46191a,0xf200bc461919,0xf000ba451919,0xe400b2441818,0xda00ad431817,0xd000a7421816,0xc800a3421815,0xbe009d411814,0xb30096401813,0xac0091401812,0x9e00863f1711,0x9600803f1710,0x8e007b3f170f,0x8900763e170f,0x8000703e170e,0x7800693e170d,0x6f00623e170c,0x66005b3e170b,0x5c00533e170a,0x52004b3e1709,0x3e00383d1708,0x3b00363e1607,0x2f002b3e1606,0x1f001c3e1605,0x3e1604,0x3e1603,0x3e1602,0x3f1601,0x320031411303,0x3a0038411304,0x42003f411305,0x50004c421206,0x5e0057431207,0x65005d431208,0x700066441209,0x77006b44120a,0x82007345120b,0x89007845120c,0x8b007946110c,0x95008047110d,0x9b008347110e,0xa5008948110f,0xae008e491110,0xb40090491111,0xb700924a1111,0xc000964b1112,0xc800994c1113,0xcc00954c1014,0xcf00964d1014,0xd700974e1015,0xdf00984f1016,0xe500984f1017,0xe70099501017,0xef0099511018,0xf40099520f19,0xf6009d530f19,0xfe00a1540f1a,0x10500a5550f1b,0x10d00a9560f1c,0x10b00ad570e1c]
  | 31 => #[0x11000ad570e1d,0x11200b1580e1d,0x11400b5590e1d,0x11900b5590e1e,0x11b00b85a0e1e,0x11600b85a0d1e,0x11d00bc5b0d1f,0x11e00bf5c0d1f,0x11a00bf5c0c1f,0x11400bf5c0b1f,0x11000bf5c0b1e,0x10e00bc5b0b1e,0x10a00bc5b0b1d,0x10300b85a0a1d,0xff00b85a0a1c,0xfd00b5590a1c,0xf900b5590a1b,0xf700b1580a1b,0xf300b1580a1a,0xf100ad570a1a,0xed00ad570a19,0xe900ad570919,0xe700a9560919,0xe100a5550918,0xda00a1540917,0xd4009d530916,0xd0009d530915,0xc90099520815,0xc30095510814,0xbc0090500813,0xb6008c4f0812,0xaf00874e0811,0xa900824d0711,0xa500824d0710,0x9d007d4c070f,0x9a00784b070f,0x9600784b070e,0x8e00724a070d,0x87006c49070c,0x7e006648070b,0x78006648060a,0x74005f47060a,0x6b0058460609,0x670058460608,0x5d0050450607,0x530048440606,0x48003e430605,0x43003e430504,0x360033420503,0x2b0027410503,0x260024410502,0xc000b400501,0x400500,0x3e0400,0x3e0401,0x3d0402,0x3d0403,0x3c0403,0x3c0404,0x3c0405,0x3b0406,0x3b0306,0x3a0307,0x3a0308]
  | 32 => #[0x3a0309,0x3a030a,0x39030a,0x39020b,0x39020c,0x39020d,0x38020e,0x38020f,0x380210,0x380211,0x380111,0x380112,0x390113,0x130001390114,0x1f0003390115,0x390016,0x3a0017,0x3a0018,0x3b0018,0x3b0019,0x3c0019,0x3c001a,0x3d001b,0x3d001c,0x3e001c,0x3f001c,0x3f001d,0x40001d,0x24002441001e,0x33003342001e,0x3e003e43001e,0x9000874e021d,0x9000874e021c,0x9000874e021b,0x90008c4f021b,0xa7008c4f0319,0xa5008c4f0318,0xa4008c4f0317,0xae008c4f0416,0x9d007d4c0511,0x9a007d4c0510,0x97007d4c050f,0x9300784b050f,0x9000784b050e,0x8900724a050d,0x8500724a050c,0x8800724a060c,0x80006c49060b,0x70005f470609,0x6c005f470608,0x630058460607,0x5f0058460606,0x5a0050450706,0x500048440705,0x4b0048440704,0x40003e430703,0x370034420703,0x330033420702,0x240024410701,0x400700,0x3e0800,0x3d0801,0x3c0802,0x3c0803]
  | 33 => #[0x3b0803,0x3a0804,0x390905,0x380906,0x370907,0x360908,0x350909,0x35090a,0x34090a,0x330a0b,0x320a0c,0x310a0d,0x300a0e,0x300a0f,0x2f0a0f,0x2e0a10,0x2e0a11,0x2d0b11,0x2c0b12,0x2b0b13,0x2b0b14,0x2a0b14,0x290b15,0x280b16,0x23000b280c17,0x270c17,0x2f0012270c18,0x1e0008260c18,0x390017260c19,0x2c000f250c19,0x4b0024250d1a,0x5b002e250d1b,0x680037250d1c,0x620032240d1c,0x6f003a240d1d,0x760041240e1d,0x820048240e1e,0x87004b250e1e,0x910051250e1f,0x960054260e1f,0x9c005a260f1f,0xa0005d270f1f,0xa40060280f1f,0xa80063290f1f,0xad006929101f,0xb1006c2a101f,0xb5006e2b101f,0xaf006d2c101e,0xb300702d101e,0xbb00782e111e,0xb600762f111d,0xba007930111d,0xb5007731111c,0xb8007a32111c,0xb3007933111b,0xaf007834111a,0xb2007c34121a,0xad007b351219,0xb1007e361219,0xad007c371218,0xa8007b381217,0xac007e391217,0xa4007a391216,0x9e0079391315]
  | 34 => #[0xa2007c3a1315,0x9e007b3b1314,0x9a007a3c1313,0x9200753c1312,0x8e00743d1311,0x86006f3d1310,0x8400703e140f,0x7c006a3e140e,0x7900693f140d,0x7100633f140c,0x68005c3f140b,0x66005c40140a,0x5e0055401409,0x55004e401408,0x4e0048401507,0x440040401506,0x3b0038401505,0x31002f401504,0x3e1601,0x3d1603,0x3d1604,0x3c1605,0x3c1606,0x3b1606,0x3b1607,0x3a1708,0x2700213a1709,0x2c002439170a,0x1a001338170a,0x32002938170b,0x38002d37170c,0x3e003236170d,0x45003735170e,0x53004335170f,0x4b003c34170f,0x520040331710,0x60004c331711,0x580045321711,0x62004d311812,0x5b0046301812,0x680051301813,0x6f00562f1814,0x6900502e1814,0x7000552d1815,0x77005a2c1816,0x7f005f2b1817,0x8600632a1818,0x81005e291818,0x90006b291919,0x8b0067281919,0x860062271919,0x93006b27191a,0x8e006726191a,0x95006c25191b,0x9d007024191c,0x99006d23191c,0xa5007523191d,0xa0007122191d,0x9c006d21191d,0xa8007621191e,0xa80076201a1e,0xb3007e201a1f,0xb70082201b1f,0xab007a201b1e]
  | 35 => #[0xaf007e211b1e,0xa30075211b1d,0xa70079221b1d,0x9b0070221b1c,0x9f0074231b1c,0x93006b231b1b,0x96006f231c1b,0x8e0069241c1a,0x850064251c19,0x8a0068261c19,0x7d005e261c18,0x820063271c18,0x740058271c17,0x7a005d281c17,0x6c0051281c16,0x63004b291c15,0x5900442a1c14,0x61004a2b1c14,0x50003c2b1c13,0x4500342c1c12,0x4e003c2d1c12,0x3a002b2d1c11,0x4500342e1c11,0x3a002c2f1c10,0x2e0022301c0f,0x3b002e311c0f,0x200016311c0e,0x1a0012341d0c,0x361d0a,0x371d09,0x371d08,0x381d07,0x391d06,0x3a1d06,0x3a1d05,0x3b1d04,0x3d1d02,0x3e1d01,0x110011401d01,0x2c002b411d02,0x350034411d03,0x900085441e0c,0x98008b441e0d,0xa00091441e0e,0xa80097441e0f,0xb0009d441e10,0xb800a2441e11,0xbf00a7441e12,0xbd00a5431e12,0xc500aa431e13,0xcd00af431e14,0xd400b4431e15,0xd200b2421e15,0xda00b7421e16,0xe200bc421e17,0xe000ba411e17,0xe800be411e18,0xee00c1401e19,0xeb00bf3f1e19,0x3c1c02,0x3d1c01,0x240024411c01,0x360036421c02,0x460044431c03]
  | 36 => #[0x530051441c04,0x60005d451c05,0x660063451c06,0x6b0068461c06,0x770072471c07,0x7d0077471c08,0x880080481c09,0x920089491c0a,0x9d00924a1c0b,0xa6009a4b1c0c,0xb000a14c1c0d,0xb900a74d1b0e,0xbf00ab4d1b0f,0xc200ae4e1b0f,0xc900b24e1b10,0xd200b84f1b11,0xd400ba501b11,0xdb00bd501b12,0xdd00bf511b12,0xe400c3511b13,0xeb00c6511b14,0xed00c8521b14,0xf400ca521b15,0xf600cc531b15,0xfc00cf531b16,0x10300d1531b17,0x10500d3541b17,0x10c00d5541b18,0x11300d4551a19,0x11a00d6551a1a,0x12100d7551a1b,0x12300d8561a1b,0x12800d9551a1c,0x12900d9561a1c,0x13000da561a1d,0x12f00da551a1d,0x13600db551a1e,0x13300d655191e,0x13800d654191f,0x13700d553191f,0x13500d552191f,0x13300d451191f,0x13100cf51181f,0x12f00ce50181f,0x12d00cd4f181f,0x12400cc4e181e,0x12200cb4d181e,0x12000ca4c181e,0x11700c84b181d,0x11500c34b171d,0x11300c24a171d,0x10a00bf49171c,0x10800be48171c,0x10000bc48171b,0xfe00bb47171b,0xf700b947171a,0xf500b746171a,0xee00b5461719,0xeb00b3451719,0xe200af441718,0xd600a6431617,0xcc00a1421616,0xc5009d421615,0xba0097411614]
  | 37 => #[0xb00090401613,0xa8008c401612,0x9c00833f1611,0x93007c3f1510,0x8b00763f150f,0x8600723e150f,0x7e006c3e150e,0x7500663e150d,0x6c005f3e150c,0x6300583e150b,0x5a00503e150a,0x4f00473e1409,0x3a00343d1408,0x3900343e1407,0x2d00293e1406,0x1d001a3e1405,0x3e1404,0x3f1401,0x6f0069441a08,0x7b0073451a09,0x820079451a0a,0x86007d461a0a,0x8d0082461a0b,0x98008b471a0c,0xa20093481a0d,0xa90098481a0e,0xb2009d49190f,0xb500a04a190f,0xbc00a44a1910,0xc500aa4b1911,0xc800ad4c1911,0xcf00b04c1912,0xd100b34d1912,0xda00b84e1913,0xe100bb4e1914,0xe300bd4f1914,0xea00c04f1915,0xec00c1501915,0xf500c5511916,0xfc00c8511917,0xfe00c9521917,0x10300c7521818,0x10500c8531818,0x10d00cb541819,0x10f00cc551819,0x11600cd55181a,0x11800ce56181a,0x11e00cf56181b,0x12000cf57181b,0x12900d158181c,0x13100cc5a171d,0x13900cc5b171e,0x14000c65d161f,0x12400be59151c,0x10700b6551419,0xff00b5541418,0xf700b4531417,0xf500ae531317,0xed00ad521316,0xe400ab511315,0xdc00a9501314,0xd400a64f1313,0xcb00a34e1312,0xc3009f4d1311]
  | 38 => #[0xbe009a4c1211,0xb800974c1210,0xac00904a120f,0xa6008e4a120e,0x9d008849120d,0x94008248120c,0x8a007b47120b,0x7f007146110a,0x740069451109,0x6e0065451108,0x62005b441107,0x560051431106,0x42003f421104,0x3e1002,0x600023b0f08,0x25001d3b0f09,0x35002b3b0f0a,0x3300283b0e0a,0x4000333b0e0b,0x4200333a0e0c,0x4d003c3a0e0d,0x5800443a0e0e,0x62004b3a0e0f,0x6b00513a0e10,0x7600573b0d11,0x7f005c3b0d12,0x8600603b0d13,0x8e00633b0d14,0x9300673c0d14,0x9a006a3c0d15,0x9e00673c0c16,0xa8006b3d0c17,0xaf006d3d0c18,0xb3006f3e0c18,0xb900703e0c19,0xbd00713f0c19,0xb8006a3f0b19,0xbf006b3f0b1a,0xc2006c400b1a,0xc8006d400b1b,0xca006d410b1b,0xd0006e410b1c,0xd2006e420b1c,0xda006f430b1d,0xd50066430a1d,0xd70066440a1d,0xdf0066450a1e,0xe10067460a1e,0xe30067470a1e,0xe80067470a1f,0xe6006c49091f,0xe800724a091f,0xea00784b091f,0xe5007d4c081f,0xe700824d081f,0xe900874e081f,0xdd00874e071e,0xdf008c4f071e,0xe1009050071e,0xde009050071d,0xdf009551071d,0xd4009551061c,0xd1009551061b,0xce009551061a]
  | 39 => #[0xcb0095510619,0xc30095510519,0xc00095510518,0xbd0095510517,0xb80090500516,0xae0090500415,0xab0090500414,0xa9008c4f0414,0xa6008c4f0413,0xa3008c4f0412,0xa100874e0412,0x9e00874e0411,0x9200824d0310,0x8f00824d030f,0x8a007d4c030e,0x8400784b030d,0x8100784b030c,0x7600724a020b,0x70006c49020a,0x690066480209,0x2a0015,0x290016,0x290017,0x280018,0x270019,0x27011a,0x27011b,0x27011c,0x27011d,0x27021d,0x27021e,0x28021e,0x28021f,0xa000029031f,0x2200032a031f,0x2f00072b031f,0x5100142c041f,0x5800172d041f,0x5e001a2e041f,0x64001c2f041f,0x6b00242f051e,0x71002630051e,0x75002831051e,0x7a002a32051e,0x74002832051d,0x78002a33051d,0x83003433061d,0x88003534061d,0x86003635061c,0x8a003836061c,0x84003636061b,0x88003837061b,0x82003737061a,0x8e004138071a,0x880040380719,0x8c0042390719,0x9000443a0719,0x8a00423a0718,0x8f00443b0718,0x8900433b0717,0x8d00453c0717,0x8700443c0716,0x8b004d3d0815,0x84004b3d0814]
  | 40 => #[0x89004e3e0814,0x83004c3e0813,0x82004d3f0812,0x7f00533f0911,0x7e0054400910,0x77005240090f,0x71005040090e,0x6f005141090d,0x69004f41090c,0x6b0053410a0c,0x650050410a0b,0x5e004d410a0a,0x570049410a09,0x510045410a08,0x4a0041410a07,0x43003c410a06,0x3d0038410b05,0x360033410b04,0x3c0c04,0x3a0d06,0x3a0d07,0x390d08,0x390d09,0x370d0a,0x370d0b,0x360d0c,0x350e0c,0x340e0d,0x340e0e,0x160009330e0f,0x320e0f,0x210010320e10,0x2a0016310e11,0x150007300e11,0x2200102f0e12,0x2b00172f0f12,0x34001d2e0f13,0x3c00232d0f14,0x3000192c0f14,0x4400282c0f15,0x3a001f2b0f15,0x4300252a0f16,0x5300312a0f17,0x4b002a290f17,0x590035281018,0x590033261019,0x61003825101a,0x5a003224101a,0x68003d24101b,0x62003723101b,0x70004222111c,0x5e0041291616,0x55003b2a1615,0x55003c2c1614,0x43002e2c1613,0x4300302e1612,0x3a00292f1611,0x300021301610,0x25001731160f,0x37002932170f,0x1c001132170e,0x33170d,0x17000e35170c,0x35170b]
  | 41 => #[0x37170a,0x381709,0x381708,0x391707,0x3b1705,0x3c1804,0x3d1803,0x5c0057421907,0x64005e421908,0x6c0065421909,0x74006b42190a,0x7c007242190b,0x84007842190c,0x8c007e42190d,0x94008342190e,0x9d008b421a0f,0xa50090421a10,0xad0095421a11,0xb20098411a12,0xb9009d411a13,0xbe009f401a14,0xc600a4401a15,0xc300a13f1a15,0xcb00a63f1a16,0xd300aa3f1a17,0xd000a83e1a17,0xda00af3e1b18,0xd700ad3d1b18,0xdf00b13d1b19,0xdc00af3c1b19,0xe100b13b1b1a,0xe700b33a1b1b,0xec00b5391b1c,0xe900b2381b1c,0xf200b7381b1d,0xef00b4371b1d,0xec00b2361b1d,0xf200b4351b1e,0xf200b6341c1e,0xef00b3331c1e,0xea00ad2e1c1f,0xe600aa2d1c1f,0xe300a82c1c1f,0xd600a02b1c1e,0xd3009d2a1c1e,0xcb009a2a1d1d,0xc80097291d1d,0xbd0090291d1c,0xb20089291d1b,0xa70081291d1a,0x9b0078291d19,0x9400732a1d18,0x87006a2a1d17,0x7a005f2a1d16,0x72005a2b1d15,0x63004d2b1d14,0x6a00542c1d14,0x5a00472c1d13,0x51003f2d1d12,0x4800372e1d11,0x3d002f2f1d10,0x2200172f1d0f,0x70001301d0e,0x311d0d]
  | 42 => #[0x331d0b,0xb900a84c1e0e,0xd300bb4e1e11,0xdc00c14f1e12,0xe500c7501e13,0xf500d0511e15,0xff00d5521e16,0x10600d9521e17,0x10f00dd531e18,0x11600e0531e19,0x11d00e3531e1a,0x12400e5531e1b,0x12600e6541e1b,0x12e00e8541e1c,0x12c00e7531e1c,0x13300e9531e1d,0x13b00eb531e1e,0x13900ea521e1e,0x13700e6521d1e,0x13700e44e1d1f,0x13500e34d1d1f,0x13400e24c1d1f,0x13200e14b1d1f,0x12a00df4b1d1e,0x12800de4a1d1e,0x12600dd491d1e,0x11d00d9481d1d,0x11b00d8471d1d,0x11900d6461d1d,0x11100d3461d1c,0x10f00d2451d1c,0x10500cd441d1b,0xfb00c8431d1a,0xf000c2421d19,0xee00c0411d19,0xda00b3401c17,0xce00ab3f1c16,0xc600a63f1c15,0xbb009e3e1c14,0xb200983e1c13,0xaa00923e1c12,0xa6008e3d1c12,0x9d00883d1c11,0x9400813d1c10,0x8b007a3d1c0f,0x8600763c1c0f,0x7d006e3c1c0e,0x7300663c1c0d,0x68005e3c1c0c,0x5e00553c1c0b,0x52004b3c1c0a,0x45003e3c1b09,0x3700323c1b08,0x2600223c1b07,0x2400213d1b06,0x100003d1b05,0x3d1b04,0x3d1b03,0x6e0067441808,0x790071451809,0x80007745180a,0x84007b46180a,0x8b008046180b,0x96008847180c]
  | 43 => #[0xa0009048180d,0xa7009448180e,0xb1009c49180f,0xb4009e4a180f,0xba00a24a1810,0xc300a64b1711,0xc500a84c1711,0xcc00ab4c1712,0xce00ae4d1712,0xd700b24e1713,0xde00b54e1714,0xe000b74f1714,0xe700b94f1715,0xe900bb501715,0xf200be511716,0xf800c0511717,0xfa00c1521717,0x10100c3521718,0x10300c4531718,0x10900c1541619,0x10b00c2551619,0x11200c255161a,0x11400c356161a,0x11a00c456161b,0x11c00c457161b,0x12400c558161c,0x12c00c559161d,0x13b00bf5c151f,0x13a00c25d141f,0x12600b85a131d,0x10400a9561219,0x10000a5551119,0xf800a1541118,0xf000a1531117,0xe800a0521116,0xe000a0511115,0xd8009e501114,0xce00974f1013,0xc600954e1012,0xbb00914c1011,0xb500904c1010,0xaa008a4a100f,0xa400884a100e,0x990080490f0d,0x90007b480f0c,0x860075470f0b,0x7d006e460f0a,0x720066450f09,0x6c0062450f08,0x610059440f07,0x54004e430e06,0x40003d420e04,0x3e0d02,0x3d0d04,0x3c0c06,0x3b0c07,0x3b0c08,0x1a00123b0c09,0x2d00213b0c0a,0x3700293b0b0b,0x3800283a0b0c,0x4400313a0b0d,0x4f00393a0b0e,0x59003f3a0b0f]
  | 44 => #[0x6200453a0b10,0x70004e3b0b11,0x6d00493b0a11,0x75004d3b0a12,0x7c00503b0a13,0x8300533b0a14,0x8800563c0a14,0x8f00583c0a15,0x96005a3c0a16,0x9c00573d0917,0xa200573d0918,0xa600593e0918,0xac005a3e0919,0xaf005b3f0919,0xb5005b3f091a,0xb3005340081a,0xb8005340081b,0xba005341081b,0xc0005441081c,0xc2005442081c,0xc9005443081d,0xc2004a43071d,0xc4004a44071d,0xcb005045071e,0xcd005846071e,0xcf005f47071e,0xd3005f47071f,0xce006c49061f,0xd000724a061f,0xd200784b061f,0xc9007d4c051f,0xcb00824d051f,0xcc00874e051f,0xbd00874e041e,0xbe008c4f041e,0xc0009050041e,0xbe009050041d,0xc0009551041d,0xad009551031c,0xac009551031b,0xab009551031a,0x95009551021a,0x950095510219,0x950095510218,0x950095510217,0x900090500216,0x900090500115,0x900090500114,0x8c008c4f0114,0x8c008c4f0113,0x8c008c4f0112,0x8700874e0112,0x8700874e0111,0x8700874e0011,0x8200824d0010,0x8200824d000f,0x7d007d4c000e,0x7800784b000d,0x7800784b000c,0x7200724a000b,0x6c006c49000a,0x660066480009,0x2a0215,0x290216]
  | 45 => #[0x290317,0x280318,0x270319,0x270419,0x27041a,0x27041b,0x27041c,0x27041d,0x17000227051d,0x2f000927051e,0x3a000d28051e,0x4d001728061e,0x58001c28061f,0x5f001f29061f,0x6500222a061f,0x6b00252b061f,0x7b00312c071f,0x8000342d071f,0x8500362e071f,0x8900382f071f,0x8b003e2f081e,0x8f004030081e,0x93004331081e,0x97004532081e,0x90004332081d,0x95004533081d,0x9c004d33091d,0xa0004f34091d,0x9d004f35091c,0xa1005136091c,0x9a004f36091b,0x9e005137091b,0x97004f37091a,0xa10059380a1a,0x9a0057380a19,0x9e0059390a19,0xa2005b3a0a19,0x9b00593a0a18,0x9f005b3b0a18,0x98005a3b0a17,0x9c005c3c0a17,0x9700613d0b15,0x90005f3d0b14,0x9500623e0b14,0x8e00603e0b13,0x8c00603f0b12,0x85005e3f0b11,0x860064400c10,0x7f0061400c0f,0x78005d400c0e,0x76005e410c0d,0x6f005a410c0c,0x6a0059410d0b,0x630055410d0a,0x5c0050410d09,0x55004b410d08,0x4d0046410d07,0x460040410d06,0x3f003a410d05,0x380035410e04,0x3a0f06,0x391008,0x391009,0x37100a]
  | 46 => #[0x37100b,0x36100c,0x35100c,0x34100d,0x1d001034100e,0x2b001c33110f,0x18000c32110f,0x330021321110,0x3b0027311111,0x2e001c301111,0x3700222f1112,0x4000282e1113,0x48002e2d1114,0x3e00252c1114,0x4f00332c1115,0x4c00302b1215,0x5400362a1216,0x6300412a1217,0x5c003b291217,0x630040281218,0x64003f261219,0x71004925131a,0x6b004324131a,0x78004d24131b,0x73004823131b,0x7b004d22131c,0x82005121131d,0x620045291716,0x59003f2a1715,0x5d00432a1815,0x5c00442c1814,0x4b00362c1813,0x4b00372e1812,0x4200302f1811,0x380029301810,0x3a002c32180f,0x21001632180e,0x17000e33190d,0x20001735190c,0x35190b,0x37190a,0x381909,0x381908,0x391907,0x3b1905,0x3c1904,0x3d1903,0x5d0058421a07,0x660060421b08,0x6e0067421b09,0x76006d421b0a,0x7e0074421b0b,0x86007a421b0c,0x8e0080421b0d,0x960086421b0e,0x9e008c421b0f,0xa60092421b10,0xae0097421b11,0xb3009a411b12,0xbb009f411b13,0xc000a2401b14,0xc200a4401c14,0xca00a9401c15,0xd700b03f1c17]
  | 47 => #[0xd300ad3e1c17,0xdc00b23e1c18,0xd900af3d1c18,0xe100b43d1c19,0xde00b13c1c19,0xe300b43b1c1a,0xe900b63a1c1b,0xef00b8391c1c,0xec00b6381c1c,0xf400ba381c1d,0xf200b8371c1d,0xef00b6361c1d,0xf500b8351c1e,0xf400b9341d1e,0xf200b7331d1e,0xec00b02e1d1f,0xe900ae2d1d1f,0xe600ab2c1d1f,0xd900a32b1d1e,0xd600a02a1d1e,0x9e007b291e19,0x9600762a1e18,0x8a006d2a1e17,0x7d00622a1e16,0x75005c2b1e15,0x6600502b1e14,0x6c00562c1e14,0x5d00492c1e13,0x5400422d1e12,0x4a003a2e1e11,0x4000322f1e10,0x27001b2f1e0f,0x120009301e0e,0x311e0d,0x331e0b,0xfd00d3521d16,0x10400d6521d17,0x10d00da531d18,0x11400dd531d19,0x11b00df531d1a,0x12300e1531d1b,0x12400e2541d1b,0x12c00e4541d1c,0x12a00e3531d1c,0x13100e5531d1d,0x13900e7531d1e,0x13300df4d1c1f,0x13100de4c1c1f,0x13000dd4b1c1f,0x12800db4b1c1e,0x12600da4a1c1e,0x12400d9491c1e,0x11a00d5481c1d,0x11800d4471c1d,0x11600d3461c1d,0x10f00d0461c1c,0x10d00ce451c1c,0x10300ca441c1b,0xf900c4431c1a,0xef00bf421c19,0xec00bd411c19,0xd800b0401b17,0xcd00a93f1b16,0xc500a43f1b15]
  | 48 => #[0xb9009b3e1b14,0xb100963e1b13,0xa800903e1b12,0xa4008c3d1b12,0x9b00863d1b11,0x9300803d1b10,0x8a00793d1b0f,0x8500743c1b0f,0x7b006d3c1b0e,0x7000633c1a0d,0x66005b3c1a0c,0x5c00523c1a0b,0x5000483c1a0a,0x44003d3c1a09,0x3600313c1a08,0x2500213c1a07,0x2300203d1a06,0x3d1a05,0x3d1a04,0x3d1a03,0x3e1901,0x440042421704,0x4c0049421705,0x590055431706,0x6d0066441708,0x790070451709,0x7f007445160a,0x83007846160a,0x8a007d46160b,0x94008547160c,0x9e008d48160d,0xa5009148160e,0xaf009849160f,0xb2009a4a160f,0xb8009e4a1610,0xc100a44b1611,0xc400a64c1611,0xc900a64c1512,0xcc00a84d1512,0xd400ac4e1513,0xdb00ae4e1514,0xdd00b04f1514,0xe300b24f1515,0xe600b3501515,0xee00b6511516,0xf400b7511517,0xf700b8521517,0xfb00b4521418,0xfd00b5531418,0x10500b6541419,0x10d00b655141a,0x10f00b756141a,0x11500b756141b,0x11700b757141b,0x11d00b757141c,0x11f00b758141c,0x11c00b158131c,0x13400c25d121f,0x13000c25d111f,0x12700bc5b111e,0x10e00b158101b,0xfa00a5550f19,0xf300a1540f18,0xeb009d530f17]
  | 49 => #[0xe9009d530e17,0xe10099520e16,0xda0095510e15,0xd20090500e14,0xca008c4f0e13,0xc200894e0e12,0xb500804c0d11,0xb000804c0d10,0xa5007d4a0d0f,0x9f007c4a0d0e,0x960079490d0d,0x8d0075480d0c,0x83006c470c0b,0x790067460c0a,0x6f0060450c09,0x69005d450c08,0x5e0055440c07,0x52004b430b06,0x3f003b420b04,0x3e0a02,0x3d0a04,0x3c0a06,0x3c0906,0x3b0907,0x3b0908,0x3b0909,0x2100153b090a,0x3000213b090b,0x30001f3a090c,0x2b001a3a080c,0x3800233a080d,0x43002b3a080e,0x4d00303a080f,0x5600353a0810,0x65003e3b0811,0x6000383b0711,0x68003b3b0712,0x6f003d3b0713,0x75003f3b0714,0x7b00423c0714,0x8100433c0715,0x8b003e3d0617,0x90003e3d0618,0x94003f3e0618,0x99003f3e0619,0x9d00403f0619,0xa200403f061a,0x9d003640051a,0xa2003640051b,0xa4003641051b,0xa8003641051c,0xab003642051c,0xb1003e43051d,0xa5003e43041d,0xa8004844041d,0xad005045041e,0xaf005846041e,0xb1005f47041e,0xb3005f47041f,0xa4006648031f,0xa6006c49031f,0xa700724a031f,0x8f007d4c021f,0x9000824d021f]
  | 50 => #[0x9000874e021f,0x8700874e011e,0x8c008c4f011e,0x90009050011e,0x90009050011d,0x95009551001d,0x95009551001c,0x95009551001b,0x95009551001a,0x950095510019,0x950095510018,0x950095510017,0x900090500016,0x900090500015,0x900090500014,0x8c008c4f0014,0x8c008c4f0013,0x8c008c4f0012,0x8700874e0012,0x2a0515,0x290616,0x290617,0x280618,0x270619,0x270719,0x27071a,0x23000727071b,0x38001027071c,0x47001727071d,0x55002027081d,0x61002627081e,0x67002a28081e,0x71003228091e,0x7b003628091f,0x80003a29091f,0x85003c2a091f,0x89003f2b091f,0x9500492c0a1f,0x9a004c2d0a1f,0x9e004e2e0a1f,0xa200502f0a1f,0xa000552f0b1e,0xa40057300b1e,0xa8005a310b1e,0xac005c320b1e,0xa40059320b1d,0xa8005b330b1d,0xac005d340b1d,0xae0064350c1c,0xb10066360c1c,0xaa0064360c1b,0xae0066370c1b,0xa60064370c1a,0xaa0066380c1a,0xa7006a380d19,0xab006c390d19,0xaf006e3a0d19,0xa8006c3a0d18,0xab006f3b0d18,0xa4006c3b0d17,0xa8006f3c0d17,0xa1006c3c0d16,0x9e006c3d0d15,0xa100713d0e15]
  | 51 => #[0x9a006e3d0e14,0x9e00713e0e14,0x97006e3e0e13,0x94006f3f0e12,0x8d006b3f0e11,0x8b006c400e10,0x86006b400f0f,0x7e0067400f0e,0x7b0067410f0d,0x740062410f0c,0x6d005e410f0b,0x660059410f0a,0x5f0055411009,0x58004f411008,0x500049411007,0x480043411006,0x41003d411005,0x390036411004,0x31002f411003,0x3c1104,0x3a1206,0x3a1207,0x391208,0x391209,0x37120a,0x3000037120b,0x1b001136130c,0x35130c,0x6000134130d,0x2d001f34130e,0x34002533130f,0x26001832130f,0x3c002a321310,0x43002f311311,0x390026301311,0x41002c2f1312,0x4500302f1412,0x4d00362e1413,0x55003b2d1414,0x4d00342c1414,0x5c00402c1415,0x55003a2b1415,0x5d003f2a1416,0x6b004a2a1417,0x650044291417,0x6c0049281418,0x7a005225151a,0x81005724151b,0x84005722151c,0x69004d291916,0x6000472a1915,0x5f00472c1914,0x52003d2c1a13,0x51003e2e1a12,0x4800372f1a11,0x3f0030301a10,0x400032321a0f,0x2a001e321a0e,0x1c0013331a0d,0x24001b351a0c,0x351a0b,0x371a0a,0x381b09,0x381b08]
  | 52 => #[0x391b07,0x3b1b05,0x3c1b04,0x3d003c411c04,0x5e0059421c07,0x660061421c08,0x6f0068421c09,0x77006e421c0a,0x7f0075421c0b,0x87007b421c0c,0x8f0082421c0d,0x970088421c0e,0x9f008e421c0f,0xa70094421c10,0xaf0099421c11,0xb4009c411c12,0xbc00a1411c13,0xc300a6401d14,0xcb00ab401d15,0xc800a83f1d15,0xd000ad3f1d16,0xd800b23f1d17,0xd500b03e1d17,0xde00b53e1d18,0xda00b23d1d18,0xe300b73d1d19,0xe000b43c1d19,0xe500b73b1d1a,0xeb00b93a1d1b,0xf100bb391d1c,0xee00b9381d1c,0xf700bd381d1d,0xf400bb371d1d,0xf100b9361d1d,0xf700bb351d1e,0xef00b42e1e1f,0xec00b12d1e1f,0xe900af2c1e1f,0xdc00a62b1e1e,0xd800a42a1e1e,0xce009d2a1e1d,0xcb009a291e1d,0xc00093291e1c,0xb5008c291e1b,0xa90084291e1a,0xb800a74c1d0e,0xd200b94e1d11,0xdb00bf4f1d12,0xe400c5501d13,0xf400ce511d15,0x12300df541c1b,0x12a00e0541c1c,0x12800df531c1c,0x12f00e1531c1d,0x13600e3531c1e,0x13500e2521c1e,0x13500e04e1c1f,0x13100db4d1b1f,0x12f00da4c1b1f,0x12d00d94b1b1f,0x12600d74b1b1e,0x12400d64a1b1e,0x12200d5491b1e,0x11800d1481b1d]
  | 53 => #[0x11600d0471b1d,0x11400cf461b1d,0x10d00cc461b1c,0x10b00cb451b1c,0x10100c6441b1b,0xff00c3441a1b,0xf500be431a1a,0xeb00b9421a19,0xe800b7411a19,0xe100b3411a18,0xd600ad401a17,0xb700993e1a14,0xad00913e1913,0xa5008c3e1912,0xa100883d1912,0x9900823d1911,0x90007c3d1910,0x8700753d190f,0x8200713c190f,0x7900693c190e,0x6f00623c190d,0x6500593c190c,0x5a00503c190b,0x4f00473c190a,0x42003b3c1809,0x34002e3c1808,0x22001e3c1807,0x21001d3d1806,0x3d1805,0x3d1804,0x430041421504,0x4b0047421505,0x580054431506,0x6b0064441408,0x76006d451409,0x7d007245140a,0x81007646140a,0x88007a46140b,0x92008247140c,0x9c008948140d,0xa2008d48140e,0xac009349140f,0xaf00964a140f,0xb400964a1310,0xbd009b4b1311,0xc0009d4c1311,0xc6009f4c1312,0xc900a14d1312,0xd100a54e1313,0xd700a64e1314,0xda00a84f1314,0xe000a94f1315,0xe200aa501315,0xe800a6511216,0xee00a7511217,0xf000a7521217,0xf600a8521218,0xf800a8531218,0x10000a8541219,0x10200a9551219,0x10800a955121a,0x10800a956111a,0x10d00a956111b,0x10f00ad57111b]
  | 54 => #[0x11700b158111c,0x12000b85a111d,0x12600b85a111e,0x12900c25d0f1f,0x11600b85a0e1d,0xf100a5550c19,0xea00a1540c18,0xe3009d530c17,0xd90099520b16,0xd20095510b15,0xca0090500b14,0xc3008c4f0b13,0xbb00874e0b12,0xb400824d0b11,0xae007d4c0a11,0xaa007d4c0a10,0x9f00724a0a0f,0x9a00724a0a0e,0x91006c490a0d,0x890066480a0c,0x800063470a0b,0x75005b46090a,0x6b0057450909,0x660056450908,0x5b004f440907,0x500047430906,0x3d0038420804,0x3e0702,0x3d0704,0x3c0706,0x3c0606,0x3b0607,0x3b0608,0x3b0609,0x3b060a,0x2000103b060b,0x1d000d3a060c,0x1000043a050c,0x2400103a050d,0x3100173a050e,0x3b001d3a050f,0x4500213a0510,0x5500293b0511,0x4d00213b0411,0x5400233b0412,0x5a00243b0413,0x6000263b0414,0x6600283c0414,0x6c00283c0415,0x7100293c0416,0x7000203d0317,0x7400203d0318,0x7900213e0318,0x7c00213e0319,0x8000213f0319,0x7000163f0219,0x7300163f021a,0x77001640021a,0x79001640021b,0x7c002441021b,0x7d002441021c,0x80003342021c,0x83003e43021d,0x63003e43011d]
  | 55 => #[0x64004844011d,0x65005045011e,0x66005846011e,0x66005f47011e,0x7d007d4c001f,0x8200824d001f,0x8700874e001f,0x8700874e001e,0x8c008c4f001e,0x90009050001e,0x90009050001d,0x8a00874e0211,0x8700824d0210,0x8600824d020f,0x82007d4c020e,0x7d00784b020d,0x7b00784b020c,0x74006c49030a,0x6d0066480309,0x2a0815,0x290916,0x290917,0x280918,0x160003270919,0x2b000e270a19,0x400019270a1a,0x500023270a1b,0x5d002a270a1c,0x690031270a1d,0x710038270b1d,0x7c003e270b1e,0x810041280b1e,0x8b0046280b1f,0x960050290c1f,0x9b00532a0c1f,0x9f00552b0c1f,0xa9005f2c0d1f,0xad00612d0d1f,0xb000632e0d1f,0xb400662f0d1f,0xac00632f0d1e,0xb5006b300e1e,0xb8006d310e1e,0xbc0070320e1e,0xb4006d320e1d,0xb8006f330e1d,0xbb0071340e1d,0xb70071350e1c,0xbb0077350f1c,0xbf0079360f1c,0xb70076360f1b,0xba0078370f1b,0xb30075370f1a,0xb60078380f1a,0xaf0075380f19,0xb20077390f19,0xb6007a3a0f19,0xb2007c3a1018,0xb5007e3b1018,0xae007b3b1017,0xb2007e3c1017,0xaa007b3c1016,0xa7007a3d1015,0x9f00773d1014]
  | 56 => #[0xa3007a3e1014,0x9e007a3e1113,0x9b007a3f1112,0x9400763f1111,0x910075401110,0x89007140110f,0x82006d40110e,0x7e006c41110d,0x77006741110c,0x78006941120c,0x71006341120b,0x69005e41120a,0x610058411209,0x5a0052411208,0x52004c411207,0x4a0045411206,0x3c1404,0x3a1406,0x3a1407,0x391408,0x391409,0x37150a,0x1b001337150b,0x24001a36150c,0x4000035150c,0x1a000f34150d,0x34002634150e,0x3c002c33150f,0x2f002132150f,0x430032321510,0x4e003a311611,0x450032301611,0x4d00382f1612,0x54003e2e1613,0x5c00432d1614,0x6400482c1615,0x5d00422b1615,0x6500482a1616,0x7200522a1617,0x6c004d291617,0x780056281718,0x82005b25171a,0x89006024171b,0x8c006022171c,0x94006521171d,0x6f0054291b16,0x66004e2a1b15,0x65004e2c1b14,0x5500402c1b13,0x5400412e1b12,0x4b003a2f1b11,0x420033301b10,0x430035321b0f,0x2d0022321b0e,0x25001b331c0d,0x2a0021351c0c,0x351c0b,0x11000b371c0a,0x381c09,0x381c08,0x391c07,0x3b1c05,0x3c1c04,0x3d1c03]
  | 57 => #[0x3e003c411d04,0x5f005a421d07,0x670061421d08,0x6f0068421d09,0x78006f421d0a,0x800076421d0b,0x88007d421d0c,0x900083421d0d,0x980089421d0e,0xa0008f421d0f,0xa80095421d10,0xb0009b421d11,0xb6009e411d12,0xbe00a3411d13,0xe700ba3b1e1a,0xed00bc3a1e1b,0xf300be391e1c,0xf000bc381e1c,0xf900c1381e1d,0xf600bf371e1d,0xf300bc361e1d,0xfa00bf351e1e,0xf700bd341e1e,0xf400ba331e1e,0xb700a64c1c0e,0xd000b74e1c11,0xda00bd4f1c12,0xe300c3501c13,0xf300cb511c15,0xfc00d0521c16,0x10300d3521c17,0x10c00d7531c18,0x11300d9531c19,0x11a00dc531c1a,0x12100de531c1b,0x12100db541b1b,0x12800dc541b1c,0x12600db531b1c,0x12d00dd531b1d,0x13400de531b1e,0x13200dd521b1e,0x13a00df521b1f,0x13000d74e1a1f,0x12e00d64d1a1f,0x12d00d54c1a1f,0x12b00d44b1a1f,0x12300d24b1a1e,0x12100d14a1a1e,0x11f00d0491a1e,0x11d00cc49191e,0x11400c948191d,0x11200c847191d,0x11000c746191d,0x10800c446191c,0x10600c345191c,0xfc00bf44191b,0xf300ba43191a,0xe900b5421919,0xe600b4411919,0xdd00ad411818,0xd200a7401817,0xc700a03f1816,0xbf009c3f1815,0xb400943e1814]
  | 58 => #[0xac008f3e1813,0xa4008a3e1812,0x9f00863d1812,0x95007e3d1711,0x8d00783d1710,0x8400723d170f,0x7f006d3c170f,0x7600663c170e,0x6c005e3c170d,0x6200563c170c,0x58004d3c170b,0x4d00443c170a,0x4000393c1709,0x32002d3c1708,0x1f001a3c1607,0x1e001a3d1606,0x3d1605,0x420040421304,0x4a0046421305,0x570052431206,0x6a0061441208,0x75006b451209,0x7b006f45120a,0x80007346120a,0x86007746120b,0x90007e47120c,0x8f007c47110c,0x99008348110d,0x9f008648110e,0xa8008b49110f,0xab008d4a110f,0xb100904a1110,0xba00944b1111,0xbd00964c1111,0xc300974c1112,0xc500994d1112,0xce009b4e1113,0xd100974e1014,0xd400974f1014,0xda00984f1015,0xdc0098501015,0xe40099511016,0xea0099511017,0xec0099521017,0xf10099521018,0xf4009d531018,0xf800a1540f19,0x10000a5550f1a,0x10200a9560f1a,0x10700a9560f1b,0x10900ad570f1b,0x10e00ad570f1c,0x11000b1580f1c,0x10d00b1580e1c,0x11800bc5b0d1e,0x12000c25d0d1f,0x11b00c25d0c1f,0x10800b85a0b1d,0xeb00a9560a19,0xe500a5550919,0xde00a1540918,0xd8009d530917,0xd20099520916,0xcb0095510915]
  | 59 => #[0xc70095510815,0xc10090500814,0xba008c4f0813,0xb300874e0812,0xac00824d0811,0xa6007d4c0711,0xa1007d4c0710,0x9700724a070f,0x9300724a070e,0x8b006c49070d,0x83006648070c,0x7a005f47070b,0x6f005846060a,0x660050450609,0x620050450608,0x580048440607,0x4d003e430606,0x3a0033420504,0x3e0402,0x3d0404,0x3c0406,0x3c0306,0x3b0307,0x3b0308,0x3b0309,0x3b030a,0x3b020b,0x3a020c,0x3a020d,0x3a020e,0xd00013a020f,0x1e00063a0210,0x35000e3b0211,0x1b00033b0111,0x2300043b0112,0x2a00063b0113,0x3000073b0114,0x3900083c0114,0x3d00093c0115,0x3c0016,0x3d0017,0x3d0018,0x3e0018,0x3e0019,0x3f0019,0x3f001a,0x40001a,0x40001b,0x24002441001b,0x24002441001c,0x33003342001c,0x3e003e43001d,0x48004844001d,0x50005045001e,0x58005846001e,0x5f005f47001e,0x95009551021d,0x95009551021c,0x95009551021b,0xaa0095510319,0xa90095510318,0xa80095510317,0xb00090500416,0xa300874e0511]
  | 60 => #[0x9d00824d0510,0x9a00824d050f,0x93007d4c050e,0x8c00784b050d,0x8900784b050c,0x8400724a060b,0x7c006c49060a,0x740066480609,0x2a0b15,0x290b16,0x320015290c17,0x3b001a280c18,0x43001f270c19,0x5b0030270d1a,0x680038270d1b,0x740040270d1c,0x7f0046270d1d,0x86004c270e1d,0x900052270e1e,0x950055280e1e,0x9e005a280e1f,0xa3005d290e1f,0xac00662a0f1f,0xb000692b0f1f,0xb3006b2c0f1f,0xbc00732d101f,0xbf00762e101f,0xc300782f101f,0xba00752f101e,0xbe007730101e,0xc1007931101e,0xc9008132111e,0xc1007e32111d,0xc4008033111d,0xc8008234111d,0xc3008135111c,0xc6008436111c,0xbe008036111b,0xc2008337111b,0xba008037111a,0xc1008738121a,0xb90083381219,0xbc0086391219,0xc000883a1219,0xb800853a1218,0xbb00883b1218,0xb400843b1217,0xb700873c1217,0xb000833c1216,0xae00863d1315,0xa600823d1314,0xaa00853e1314,0xa300813e1313,0x9f00803f1312,0x97007c3f1311,0x94007b401310,0x8e007940140f,0x86007340140e,0x83007241140d,0x7b006c41140c,0x73006741140b,0x6b006141140a,0x63005b411409,0x5b0054411408]
  | 61 => #[0x54004e411507,0x4c0047411506,0x3c1604,0x3a1606,0x3a1607,0x391708,0x10000a391709,0x23001a37170b,0x2b002136170c,0x24001934170d,0x3a002d34170e,0x42003333170f,0x490038321710,0x51003e311711,0x480036301711,0x53003f2f1812,0x5b00452e1813,0x63004a2d1814,0x6a00502c1815,0x64004a2b1815,0x6c004f2a1816,0x79005a2a1817,0x730055291817,0x7b005a281818,0x89006325191a,0x91006824191b,0x94006922191c,0x720057291c16,0x6900512a1c15,0x6700512c1c14,0x5800442c1c13,0x5600442e1c12,0x4e003d2f1c11,0x450036301c10,0x450038321c0f,0x310025321c0e,0x28001e331d0d,0x2c0023351d0c,0x351d0b,0x15000f371d0a,0x381d09,0x381d08,0x391d07,0x3b1d05,0x3c1d04,0x3d1d03,0x89007e421e0c,0x910084421e0d,0x99008b421e0e,0xa10091421e0f,0xaa0097421e10,0xb2009d421e11,0xb700a0411e12,0xbf00a5411e13,0xc400a8401e14,0xcd00ad401e15,0xc900ab3f1e15,0xd200b03f1e16,0xda00b53f1e17,0xd700b23e1e17,0xdf00b73e1e18,0xdc00b53d1e18,0xe500ba3d1e19,0xe200b73c1e19]
  | 62 => #[0xb600a44c1b0e,0xcf00b54e1b11,0xd900bb4f1b12,0xe200c1501b13,0xf100c9511b15,0xfa00cd521b16,0x10100d0521b17,0x10a00d4531b18,0x10f00d2531a19,0x11600d4531a1a,0x11d00d5531a1b,0x11f00d6541a1b,0x12600d8541a1c,0x12400d7531a1c,0x12b00d8531a1d,0x13200d9531a1e,0x13000d453191e,0x12e00d452191e,0x13100d350191f,0x13000d34f191f,0x12e00d24e191f,0x12c00d14d191f,0x12900cc4d181f,0x12700cb4c181f,0x12600ca4b181f,0x11e00c94b181e,0x11c00c84a181e,0x11b00c749181e,0x11100c448181d,0x10f00c347181d,0x10d00bf47171d,0x10b00be46171d,0x10300bc46171c,0x10100ba45171c,0xf800b744171b,0xee00b343171a,0xe400ae421719,0xe200ad411719,0xdb00a9411718,0xce00a0401617,0xc3009a3f1616,0xbc00963f1615,0xb0008f3e1614,0xa8008a3e1613,0xa000853e1612,0x9c00813d1612,0x94007c3d1611,0x8a00733d1510,0x81006d3d150f,0x7c00693c150f,0x7300623c150e,0x69005b3c150d,0x5f00533c150c,0x55004a3c150b,0x4a00413c150a,0x3c00343c1409,0x2e00283c1408,0x1b00163c1407,0x1b00173d1406,0x3d1405,0x4f004a421006,0x5c0055431007,0x63005a431008,0x6e0063441009]
  | 63 => #[0x740066440f0a,0x7f006e450f0b,0x850071450f0c,0x890074460f0c,0x92007a470f0d,0x98007d470f0e,0xa20082480f0f,0xa90081490e10,0xaf0083490e11,0xb200844a0e11,0xba00864b0e12,0xc200884c0e13,0xc800884c0e14,0xcb00884d0e14,0xd200894e0e15,0xd000874e0d15,0xd8008c4f0d16,0xdd008c4f0d17,0xdf0090500d17,0xe70095510d18,0xee0099520d19,0xf0009d530d19,0xf400a1540c1a,0xfa00a5550c1b,0x10100a9560c1c,0x10300ad570c1c,0x10300ad570b1d,0x10500b1580b1d,0x10700b5590b1d,0x10b00b5590b1e,0x10d00b85a0b1e,0x10d00bc5b0a1f,0x10e00bf5c0a1f,0x10800bf5c091f,0x10400bf5c091e,0xfd00bf5c081e,0xfc00bc5b081e,0xf800bc5b081d,0xef00b85a071d,0xec00b85a071c,0xeb00b559071c,0xe800b559071b,0xe600b158071b,0xe300b158071a,0xe100ad57071a,0xde00ad570719,0xd700ad570619,0xd500a9560619,0xd000a5550618,0xcb00a1540617,0xc6009d530616,0xc2009d530615,0xba0099520515,0xb50095510514,0xaf0090500513,0xa9008c4f0512,0x9800824d0410,0x92007d4c040f,0x8f00784b040f,0x8c00784b040e,0x8500724a040d,0x7e006c49040c,0x77006648040b,0x6c005f47030a]
  | 64 => #[0x640058460309,0x610058460308,0x580050450307,0x4e0048440306,0x4c0048440206,0x42003e430205,0x3f003e430204,0x330033420203,0x280024410203,0x240024410202,0xa0009400201,0x400200,0x3e0100,0x3e0101,0x3d0102,0x3d0103,0x3c0103,0x3c0104,0x3c0105,0x3b0006,0x3a0007,0x3a0008,0x3a0009,0x3a000a,0x39000a,0x39000b,0x39000c,0x39000d,0x38000e,0x38000f,0x380010,0x380011,0x380012,0x390013,0x390014,0x390015,0x86003e43021f,0x88004844021f,0x89005045021f,0x8a005846021f,0xba00784b041f,0xc700874e051d,0xc500874e051c,0xc200874e051b,0xc4008c4f051b,0xc1008c4f051a,0xc3008c4f0618,0xc0008c4f0617,0xc2008c4f0716,0xbe008c4f0715,0xbb00874e0715,0xb700874e0714,0xb300874e0713,0xad00824d0712,0xa9007d4c0811,0xa5007d4c0810,0xa0007d4c080f,0x9d00784b080f,0x9900784b080e,0x9100724a080d,0x8c00724a080c,0x8e00724a090c,0x86006c49090b,0x74005f470909]
  | 65 => #[0x70005f470908,0x660058460907,0x620058460906,0x5d0054450a06,0x52004c440a05,0x4d0049440a04,0x41003f430a03,0x390036420a03,0x330033420a02,0x240024410a01,0x400a00,0x3e0b00,0x3d0b01,0x3c0b02,0x3c0b03,0x3b0b03,0x3a0b04,0x390b05,0x380b06,0x380c06,0x370c07,0x360c08,0x350c09,0x350c0a,0x340c0a,0x330c0b,0x320d0c,0x310d0d,0x300d0e,0x300d0f,0x2f0d0f,0x2e0d10,0x2e0d11,0x2d0d11,0x2c0e12,0x2b0e13,0x1000032b0e14,0x2a0e14,0x290e15,0x1e000a280e16,0x39001c280e17,0x36001a270f17,0x4a0028270f18,0x410021260f18,0x52002d260f19,0x4a0027250f19,0x5a0032250f1a,0x69003b250f1b,0x7b004a25101c,0x76004524101c,0x82004d24101d,0x8d005424101e,0x97005d25111e,0xa2006325111f,0xa6006626111f,0xaa006927111f,0xb3007128121f,0xb6007429121f,0xba00772a121f,0xbe00792b121f,0xbc007d2c131e,0xc0007f2d131e,0xc300822e131e,0xbe00802f131d]
  | 66 => #[0xc1008330131d,0xbc008131131c,0xc3008832141c,0xbe008733141b,0xb8008534141a,0xb30083351419,0xb70086361419,0xb20085371418,0xb00087381517,0xb4008a391517,0xab0085391516,0xa30080391515,0xa700833a1515,0xa300823b1514,0x9e00803c1513,0x96007b3c1512,0x8b00763d1610,0x8800743e160f,0x7f006e3e160e,0x7c006d3f160d,0x7300663f160c,0x6b005f3f160b,0x68005f40160a,0x610059401709,0x580052401708,0x4f004a401707,0x460042401706,0x3c0039401705,0x320030401704,0x3c1805,0x3c1806,0x3b1806,0x3b1807,0x900053a1808,0x2900233a1809,0x30002939190a,0x20001938190a,0x36002d38190b,0x3c003237190c,0x43003736190d,0x49003c35190e,0x58004835190f,0x50004134190f,0x570046331910,0x640051331911,0x5d004b321911,0x640050311912,0x5d0049301912,0x6b0054301913,0x74005c2f1a14,0x6f00562e1a14,0x76005c2d1a15,0x7d00602c1a16,0x8400652b1a17,0x8c006a2a1a18,0x870065291a18,0x93006f291a19,0x8e006a281a19,0x890066271a19,0x96006f271a1a,0x91006b261a1a,0x990070251a1b,0x9c0073251b1b,0xa40078241b1c]
  | 67 => #[0xab007d231b1d,0xba0086201c1f,0xae007e201c1e,0xb20082211c1e,0xa60079211c1d,0xaa007d221c1d,0x9e0074221c1c,0xa20078231c1c,0x990072231d1b,0x91006d241d1a,0x880067251d19,0x8d006c261d19,0x800061261d18,0x850066271d18,0x77005b271d17,0x7d0060281d17,0x6f0055281d16,0x66004e291d15,0x5c00472a1d14,0x53003f2b1d13,0x4900372c1d12,0x3e002e2d1d11,0x3b1e04,0x3d1e02,0x3e1e01,0x110011401e01,0x2c002c411e02,0x350034411e03,0x460044421e04,0x4e004c421e05,0x570053421e06,0x5c0059431e06,0x640060431e07,0x6c0067431e08,0x74006e431e09,0x810078441e0a,0x89007f441e0b,0x6e00572d1c14,0x6600512e1c13,0x321c0c,0x341c0a,0x351c09,0x361c08,0x371c07,0x381c06,0x391c05,0x3a1c04,0x3b1c03,0x3c1b02,0x3d1b01,0x240024411b01,0x360036421b02,0x3d003c421b03,0x450044431b03,0x530051441b04,0x5f005c451b05,0x660062451b06,0x6b0067461b06,0x760071471b07,0x7d0076471b08,0x870080481b09,0x910087491a0a,0x9b00904a1a0b,0xa500974b1a0c]
  | 68 => #[0xaf009f4c1a0d,0xb800a54d1a0e,0xbe00a94d1a0f,0xc100ac4e1a0f,0xc800b04e1a10,0xd100b64f1a11,0xd300b8501a11,0xda00bb501a12,0xdc00bd511a12,0xe300c0511a13,0xe800c0511914,0xea00c2521914,0xf100c5521915,0xf300c6531915,0xf900c8531916,0x10000ca531917,0x10200cc541917,0x10900cd541918,0x11100d0551919,0x11800d255191a,0x11f00d355191b,0x12300cf55181c,0x12c00d056181d,0x12a00cf55181d,0x13100d055181e,0x12e00ca55171e,0x13300ca54171f,0x13100ca53171f,0x13000ca52171f,0x12e00c951171f,0x12c00c850171f,0x12900c350161f,0x12800c24f161f,0x11f00c14e161e,0x11d00c04d161e,0x11b00bf4c161e,0x11200be4b161d,0x11000bd4a161d,0x10500b549151c,0x10200b448151c,0xfc00b348151b,0xf900b247151b,0xf200b047151a,0xf000af46151a,0xe900ac461519,0xe700ab451519,0xdb00a3441418,0xd2009f431417,0xc8009a421416,0xc10097421415,0xb70091411414,0xac008b401413,0xa50087401412,0xa30084401312,0x9000773f1310,0x8800723f130f,0x83006d3e130f,0x7b00683e130e,0x7200623e130d,0x6a005b3e130c,0x5f00533e120b,0x56004c3e120a,0x4d00443e1209,0x3800313d1208]
  | 69 => #[0x3700323e1207,0x2b00263e1206,0x1a00173e1205,0x3e1104,0x3f1101,0x4d0047420d06,0x5a0051430d07,0x600056430d08,0x6b005e440d09,0x720062440d0a,0x7c0069450d0b,0x800068450c0c,0x84006b460c0c,0x8e0070470c0d,0x930071470c0e,0x9c0074480c0f,0xa50076490c10,0xa8006f490b11,0xab00724a0b11,0xb300784b0b12,0xbb007d4c0b13,0xc0007d4c0b14,0xc300824d0b14,0xca00874e0b15,0xce008c4f0a16,0xd3008c4f0a17,0xd50090500a17,0xdc0095510a18,0xe30099520a19,0xe5009d530a19,0xeb00a1540a1a,0xe700a154091a,0xed00a555091b,0xf200a956091c,0xf400ad57091c,0xf800ad57091d,0xfa00b158091d,0xf300b158081d,0xf500b559081d,0xf800b559081e,0xfa00b85a081e,0xf600bc5b071f,0xf700bf5c071f,0xec00bf5c061f,0xeb00bf5c061e,0xde00bf5c051e,0xdc00bc5b051e,0xdb00bc5b051d,0xca00b85a041d,0xc900b85a041c,0xc800b559041c,0xc700b559041b,0xc600b158041b,0xc500b158041a,0xc400ad57041a,0xc200ad570419,0xb000ad570319,0xaf00a9560319,0xae00a5550318,0xac00a1540317,0x9d009d530216,0x9d009d530215,0x990099520215,0x950095510214]
  | 70 => #[0x900090500213,0x8d008c4f0212,0x8200824d0110,0x7d007d4c010f,0x7800784b010f,0x7800784b010e,0x7200724a010d,0x6c006c49010c,0x66006648000b,0x5f005f47000a,0x580058460009,0x580058460008,0x500050450007,0x480048440006,0x3e003e430005,0x3e003e430004,0x240024410003,0x240024410002,0x400001,0x3e0001,0x3d0002,0x3d0003,0x3c0004,0x3c0005,0x44000f390216,0x5000123a0217,0x5500133a0218,0x5b00143b0218,0x5f00143b0219,0x7800203c031a,0x8000213d031b,0x8300213d031c,0x8700213e031c,0x8a00213f031c,0xb8003e43051f,0xba004844051f,0xbc005045051f,0xbe005846051f,0xdb00784b071f,0xe100874e081d,0xdd00874e081c,0xd900874e081b,0xdb008c4f081b,0xd7008c4f081a,0xdc008c4f091a,0xd8008c4f0919,0xd3008c4f0918,0xcf008c4f0917,0xca008c4f0a15,0xc700874e0a15,0xc200874e0a14,0xbe00874e0a13,0xb600824d0a12,0xb1007d4c0b11,0xac007d4c0b10,0xa7007d4c0b0f,0xa400784b0b0f,0x9f00784b0b0e,0x9700724a0b0d,0x9200724a0b0c,0x89006d490b0b,0x780068470c09,0x730066470c08,0x69005f460c07]
  | 71 => #[0x64005c460c06,0x5e0057450c06,0x54004f440d05,0x4e004b440d04,0x420040430d03,0x3a0038420d03,0x340033420d02,0x240024410d01,0x400d00,0x3e0e00,0x3d0e01,0x3c0e02,0x3c0e03,0x3b0e03,0x3a0e04,0x390e05,0x380e06,0x370f07,0x360f08,0x350f09,0x350f0a,0x340f0a,0x330f0b,0x320f0c,0x310f0d,0x30100e,0x30100f,0x2f100f,0x2e1010,0x2e1011,0x2d1011,0x2c1012,0x2b1013,0x32001b2b1114,0x22000f2a1114,0x300019291115,0x3b0021281116,0x4e002f281117,0x450027271117,0x570034271118,0x4f002e261118,0x5f0039261119,0x5d0039251219,0x6c004325121a,0x79004d25121b,0x85005525121c,0x80005024121c,0x8c005824121d,0x91005d24131d,0x9c006424131e,0xa1006825131e,0xab006e25131f,0xaf007126131f,0xb4007626141f,0xb7007927141f,0xbb007c28141f,0xbf007e29141f,0xc200812a141f,0xc600862a151f,0xca00882b151f,0xc400862c151e,0xc700892d151e,0xcb008b2e151e,0xc500892f151d]
  | 72 => #[0xcb009030161d,0xc6008e31161c,0xc9009132161c,0xc4008f33161b,0xbe008d34161a,0xb9008b351619,0xbd008e361619,0xba008f371718,0xb5008d381717,0xb90090391717,0xb0008b391716,0xa70086391715,0xab00893a1715,0xa700873b1714,0xa200853c1713,0x9a00803c1712,0x8e007a3d1810,0x8a00783e180f,0x8200723e180e,0x7e00703f180d,0x7600693f180c,0x6d00623f180b,0x6a006140180a,0x62005a401809,0x590052401808,0x50004b401907,0x470043401906,0x3d003a401905,0x330031401904,0x3c1a05,0x3c1a06,0x3b1a06,0x900053b1a07,0x12000e3a1a08,0x2d00273a1a09,0x32002b391a0a,0x23001c381a0a,0x38002f381a0b,0x3e0034371a0c,0x450039361a0d,0x4d0040351b0e,0x5c004d351b0f,0x540046341b0f,0x5b004b331b10,0x680056331b11,0x620050321b11,0x690055311b12,0x62004f301b12,0x70005a301b13,0x77005f2f1b14,0x7100592e1b14,0x78005e2d1b15,0x8000642c1b16,0x8700682b1b17,0x8e006d2a1b18,0x8a0069291b18,0x990075291c19,0x940071281c19,0x8f006d271c19,0x9c0076271c1a,0x970072261c1a,0x9f0077251c1b,0xa7007c241c1c,0xae0080231c1d]
  | 73 => #[0xbe008a201d1f,0xb20082201d1e,0xb60085211d1e,0xa9007d211d1d,0xae0080221d1d,0xa10078221d1c,0xa6007b231d1c,0x680051291e15,0x5f004a2a1e14,0x5600422b1e13,0x4b003a2c1e12,0x4100312d1e11,0x1e0016341e0c,0x361e0a,0x371e09,0x371e08,0x381e07,0x391e06,0x3a1e06,0x3a1e05,0xd3009f2d1c1d,0xc500962c1c1c,0xbb008f2c1c1b,0xb000882c1c1a,0xa500812c1c19,0x9a00792c1c18,0x8f00702c1c17,0x8200662c1c16,0x7b00612d1c15,0x6b00542d1b14,0x63004e2e1b13,0x321b0d,0x321b0c,0x331b0c,0x341b0b,0x341b0a,0x351b0a,0x351b09,0x361b08,0x371a07,0x381a06,0x391a05,0x3a1a04,0x3b1a03,0x3c1a03,0x3c1a02,0x3d1a01,0x240024411a01,0x360036421a02,0x450044431903,0x520050441904,0x5f005c451905,0x650061451906,0x6a0066461906,0x750070471907,0x7c0075471908,0x86007e481909,0x91008649190a,0x9a008e4a190b,0xa400964b190c,0xae009d4c190d,0xb600a24d180e,0xbc00a64d180f,0xbf00a84e180f]
  | 74 => #[0xc500ac4e1810,0xce00b14f1811,0xd100b3501811,0xd700b6501812,0xda00b8511812,0xe000bb511813,0xe600bd511814,0xe900bf521814,0xef00c1521815,0xf000bf531715,0xf600c1531716,0xfc00c2531717,0xff00c4541717,0x10500c5541718,0x10d00c7551719,0x11400c855171a,0x11a00c955171b,0x11c00c956171b,0x12100c955171c,0x12700c456161d,0x12500c455161d,0x12c00c455161e,0x13100c454161f,0x12e00be54151f,0x12c00be53151f,0x12a00bd52151f,0x12800bd51151f,0x12500b651141f,0x12300b650141f,0x12200b64f141f,0x11900b54e141e,0x11700b44d141e,0x11500b44c141e,0x10d00b24b141d,0x10a00ac4b131d,0x10800ac4a131d,0xff00aa49131c,0xfd00a948131c,0xf600a848131b,0xf400a747131b,0xed00a647131a,0xeb00a546131a,0xe2009e461219,0xe0009d451219,0xd6009a441218,0xcd0096431217,0xc30092421216,0xbd008f421215,0xba008b421115,0xb00086411114,0xa60081401113,0x9f007d401112,0x8c00723f1110,0x84006d3f110f,0x7500613e100e,0x6d005b3e100d,0x6500553e100c,0x5c004f3e100b,0x5300483e100a,0x4a00403e1009,0x35002d3d1008,0x33002d3e0f07,0x2700223e0f06,0x1600123e0f05]
  | 75 => #[0x3e0f04,0x3f0f01,0x41003f421004,0x480044421005,0x550050431006,0x68005f441008,0x730068451009,0x78006a450f0a,0x830071460f0b,0x8c0078470f0c,0x96007d480f0d,0x9c0080480f0e,0xa50084490f0f,0xa800864a0f0f,0xac00834a0e10,0xb400864b0e11,0xb700874c0e11,0xbd00874c0e12,0xc000884d0e12,0xc800894e0e13,0xcd00894e0e14,0xd0008c4f0e14,0xd5008c4f0e15,0xd50090500d15,0xdc0095510d16,0xe10095510d17,0xe40099520d17,0xe90099520d18,0xeb009d530d18,0xf200a1540d19,0xf400a5550d19,0xf600a5550c1a,0xf800a9560c1a,0xfc00a9560c1b,0xfe00ad570c1b,0x10500b1580c1c,0x11000c25d0a1f,0x10900c25d091f,0xf700b85a081d,0xdc00a9560719,0xd300a5550619,0xce00a1540618,0xc9009d530617,0xc30099520616,0xbe0095510615,0xb80095510515,0xb20090500514,0xac008c4f0513,0xa700874e0512,0xa000824d0511,0x95007d4c0410,0x8c00724a040f,0x8800724a040e,0x81006c49040d,0x7a006648040c,0x72005f47040b,0x67005846030a,0x5f0050450309,0x5b0050450308,0x520048440307,0x45003e430206,0x360033420204,0x3e0102,0x3d0104]
  | 76 => #[0x3c0006,0x3b0007,0x3b0008,0x3b0009,0x3b000a,0x3b000b,0x3a000c,0x3a000d,0x3a000e,0x3a000f,0x3a0010,0x3b0011,0x3b0012,0x3b0013,0x3b0014,0x3c0014,0x3c0015,0xaa007d4c031f,0xab00824d031f,0xac00874e031f,0xbf00874e041f,0xcd009551051d,0xca009551051c,0xc8009551051b,0xc5009551051a,0xc80095510618,0xc40095510617,0xc40090500716,0xc00090500715,0xbc0090500714,0xba008c4f0714,0xb6008c4f0713,0xb2008c4f0712,0xaf00874e0712,0xab00874e0711,0xa800824d0810,0xa300824d080f,0x9c007d4c080e,0x9400784b080d,0x9000784b080c,0x8a00724a090b,0x81006c49090a,0x790066480909,0x23000d2a0e15,0x2f0015290e16,0x440024290e17,0x410023280f17,0x53002f280f18,0x5a0033270f19,0x68003d270f1a,0x750045270f1b,0x7a004b27101b,0x86005227101c,0x91005827101d,0x9b005e27101e,0xa0006427111e,0xa4006728111e,0xae006c28111f,0xb2006f29111f,0xb600712a111f,0xb900742b111f,0xc1007c2c121f,0xc5007e2d121f,0xc800812e121f]
  | 77 => #[0xcc00832f121f,0xc700842f131e,0xca008730131e,0xcd008931131e,0xd1008b32131e,0xc8008832131d,0xcb008a33131d,0xcf008c34131d,0xca008b35131c,0xcd009035141c,0xd0009236141c,0xc8008e36141b,0xcb009137141b,0xc3008d37141a,0xc7009038141a,0xbe008c381419,0xc2008e391419,0xc500913a1419,0xbd008d3a1418,0xc100903b1418,0xbb00903b1517,0xbf00923c1517,0xb7008e3c1516,0xb2008d3d1515,0xaa00883d1514,0xae008c3e1514,0xa600873e1513,0xa300863f1512,0x990082401610,0x91007d40160f,0x89007740160e,0x85007541160d,0x7d007041160c,0x75006a41160b,0x6d006341160a,0x66005e411709,0x5e0057411708,0x550050411707,0x4d0049411706,0x3a1806,0x3a1807,0x391808,0x14000f391809,0x28002037190b,0x30002636190c,0x2b002034190d,0x40003334190e,0x47003933190f,0x3d002f32190f,0x4f003e321910,0x560044311911,0x4e003c301911,0x5600422f1912,0x5e00482e1913,0x6800512d1a14,0x62004b2c1a14,0x7000562c1a15,0x6a00502b1a15,0x7200562a1a16,0x7f00612a1a17,0x7a005c291a17,0x820061281a18,0x8c0067251a1a,0x94006c241a1b]
  | 78 => #[0x74005a291d16,0x6c00542a1d15,0x48003a321d0f,0x330028321d0e,0x3c1e04,0x3d1e03,0x3e003c411e04,0x5f005b421e07,0x670062421e08,0x700069421e09,0x780070421e0a,0x810077421e0b,0x1d00122f1c0f,0x301c0e,0x311c0d,0x331c0b,0xb500a34c1a0e,0xce00b34e1a11,0xd700b94f1a12,0xe000be501a13,0xee00c3511915,0xf700c7521916,0x10700cc531918,0x10d00ce531919,0x11400d053191a,0x11b00d153191b,0x11b00cd54181b,0x12100ce54181c,0x12000cd53181c,0x12600ce53181d,0x12d00cf53181e,0x12b00ce52181e,0x12900c952171e,0x12a00c84f171f,0x12800c74e171f,0x12700c74d171f,0x12200c04c161f,0x12000c04b161f,0x11900bf4b161e,0x11700be4a161e,0x11500bd49161e,0x10c00bb48161d,0x10a00ba47161d,0x10800b946161d,0xfe00b246151c,0xfc00b145151c,0xf300ae44151b,0xe900aa43151a,0xe000a6421519,0xdd00a5411519,0xd4009e411418,0xca0099401417,0xbf00933f1416,0xb800903f1415,0xac00893e1414,0xa500843e1413,0x9d007f3e1412,0x9600793d1312,0x7e00693d130f,0x7800643c130f,0x6f005d3c130e,0x6600563c130d,0x5c004f3c130c,0x5000453c120b]
  | 79 => #[0x45003b3c120a,0x3900313c1209,0x2a00243c1208,0x1600113c1207,0x1700133d1206,0x3d1205,0x460042420d05,0x53004d430d06,0x65005b440d08,0x700063450d09,0x760066450d0a,0x7a006a460d0a,0x80006c460d0b,0x88006e470c0c,0x910072480c0d,0x970073480c0e,0xa00076490c0f,0xa300774a0c0f,0xa800774a0c10,0xae00784b0b11,0xb6007d4c0b12,0xb900824d0b12,0xc000874e0b13,0xc500874e0b14,0xc8008c4f0b14,0xcd008c4f0b15,0xcf0090500b15,0xd30095510a16,0xd70095510a17,0xda0099520a17,0xde0099520a18,0xe0009d530a18,0xe700a1540a19,0xe900a5550a19,0xed00a5550a1a,0xeb00a956091a,0xef00a956091b,0xf000ad57091b,0xf600b158091c,0xfc00b559091d,0xf900c25d071f,0xee00c25d061f,0xda00b85a051d,0xc100a9560419,0xaf00a5550319,0xad00a1540318,0xab009d530317,0x990099520216,0x950095510215,0x900090500214,0x8e008c4f0213,0x8b00874e0212,0x8800824d0211,0x7d007d4c0111,0x7d007d4c0110,0x7200724a010f,0x7200724a010e,0x6c006c49010d,0x66006648010c,0x5f005f47000b,0x58005846000a,0x500050450009,0x500050450008,0x480048440007]
  | 80 => #[0x3e003e430006,0x330033420004,0x3e0002,0x3d0004,0x5800143c0216,0x6100153d0217,0x6500163d0218,0x6900163e0218,0x6c00163e0219,0x87002140031a,0x8a002140031b,0x8d002441031b,0x90002441031c,0x92003342031c,0xc0005f47051f,0xd4007d4c061f,0xd600824d061f,0xd700874e061f,0xe100874e071f,0xe7009551081d,0xe3009551081c,0xdf009551081b,0xdb009551081a,0xe0009551091a,0xdc0095510919,0xd80095510918,0xd40095510917,0xd10090500a16,0xcc0090500a15,0xc70090500a14,0xc5008c4f0a14,0xc0008c4f0a13,0xbc008c4f0a12,0xb900874e0a12,0xb400874e0a11,0xaf00824d0b10,0xaa00824d0b0f,0xa2007d4c0b0e,0x9a00784b0b0d,0x9500784b0b0c,0x8d00724a0b0b,0x850070490c0a,0x7c006c480c09,0x3c00232a1115,0x460029291116,0x560036291117,0x5e003a281118,0x66003f271119,0x78004d27121a,0x84005527121b,0x8f005c27121c,0x9a006327121d,0x9f006827131d,0xa9006e27131e,0xad007128131e,0xb7007728131f,0xbb007929131f,0xc600842b141f,0xc900862c141f,0xcd00892d141f,0xd400902e151f,0xd700922f151f,0xce008e2f151e,0xd1009030151e]
  | 81 => #[0xd4009331151e,0xd8009532151e,0xcf009132151d,0xd2009333151d,0xd5009833161d,0xd8009a34161d,0xd3009835161c,0xd6009b36161c,0xce009736161b,0xd1009937161b,0xc9009537161a,0xcc009838161a,0xc40093381619,0xc70096391619,0xca00993a1619,0xc500983a1718,0xc8009b3b1718,0xc000963b1717,0xc300993c1717,0xbb00953c1716,0xb600933d1715,0xae008e3d1714,0xb200913e1714,0xaa008c3e1713,0xa6008b3f1712,0x9c0086401810,0x94008140180f,0x8c007b40180e,0x87007941180d,0x7f007241180c,0x77006c41180b,0x6f006641180a,0x67005f411809,0x5e0058411808,0x570052411907,0x4e004a411906,0x3c1a04,0x3a1a06,0x3a1a07,0x391a08,0x1b0015391a09,0x2b0023371a0b,0x330029361a0c,0x2e0023341a0d,0x440038341b0e,0x4c003e331b0f,0x530044321b10,0x5b0049311b11,0x530042301b11,0x5b00482f1b12,0x7300592c1b15,0x6d00542b1b15,0x7500592a1b16,0x8200642a1b17,0x7d005f291b17,0x850064281b18,0x92006e251c1a,0x9a0073241c1b,0x6f00572a1e15,0x4a003d321e0f,0x36002b321e0e,0x2b0021331e0d,0x2f0026351e0c,0x80003351e0b]
  | 82 => #[0x190013371e0a,0x40001381e09,0x381e08,0x391e07,0x3b1e05,0xc900972a1c1d,0xc50094291c1d,0xba008d291c1c,0xaf0085291c1b,0xa4007e291c1a,0x9100702a1c18,0x8500672a1c17,0x77005c2a1c16,0x6f00572b1c15,0x17000c2f1b0f,0x301b0e,0x311b0d,0x331b0b,0xb300a04c180e,0xcc00af4e1811,0xd500b44f1812,0xde00b9501813,0xed00c0511815,0xee00be521715,0xf400c0521716,0x10900c5531719,0x11000c653171a,0x11700c753171b,0x11900c854171b,0x11f00c954171c,0x11b00c253161c,0x12100c353161d,0x12800c453161e,0x12600c352161e,0x12d00c452161f,0x12600bd50151f,0x12500bc4f151f,0x12300bc4e151f,0x12100bb4d151f,0x11e00b54d141f,0x11c00b44c141f,0x11a00b44b141f,0x11300b34b141e,0x11100b34a141e,0x10f00b249141e,0x10700b048141d,0x10200aa47131d,0x10000a946131d,0xf900a846131c,0xf700a745131c,0xee00a444131b,0xe400a143131a,0xd80099421219,0xd60097411219,0xcf0095411218,0xc50091401217,0xbb008c3f1216,0xb300883f1215,0xb100843f1115,0xa6007e3e1114,0x9700763e1112,0x9200733d1112,0x7a00643d110f,0x75005f3c110f]
  | 83 => #[0x6a00563c100e,0x61004f3c100d,0x5700483c100c,0x4d00403c100b,0x4200373c100a,0x36002d3c1009,0x2600203c1008,0x900043c0f07,0xf000b3d0f06,0x3d0f05,0x4a0043420a06,0x57004c430a07,0x5d0050430a08,0x630053430a09,0x6d0059440a0a,0x77005e450a0b,0x7d0060450a0c,0x7f005c46090c,0x84005c46090d,0x8d005f47090e,0x92005f47090f,0x96006648090f,0x9e006c490910,0xa3006c490911,0xa600724a0911,0xa700724a0812,0xaa00784b0812,0xaf00784b0813,0xb6007d4c0814,0xb900824d0814,0xbd00824d0815,0xc000874e0815,0xbf00874e0716,0xc5008c4f0717,0xcc0090500718,0xce0095510718,0xd10095510719,0xd40099520719,0xd9009d53071a,0xd2009d53061a,0xd700a154061b,0xdb00a555061c,0xdd00a956061c,0xe000a956061d,0xe100ad57061d,0xd600ad57051d,0xd900b158051e,0xda00b559051e,0xca00b559041f,0xcb00b85a041f,0xb800b85a031f,0xbc00bc5b031f,0xb800b85a021f,0xb800b85a021e,0xb500b559021e,0xb500b559021d,0xb100b158011d,0xb100b158011c,0xad00ad57011c,0xad00ad57011b,0xa900a956011b,0xa900a956011a,0xa500a555011a,0xa500a5550019]
  | 84 => #[0xa100a1540019,0x9d009d530018,0x990099520017,0x950095510016,0x950095510015,0x7800784b0010,0x7200724a000f,0x6c006c49000e,0x6c006c49000d,0x66006648000c,0x3b0105,0x3b0206,0x3a0207,0x3a0208,0x3a0209,0x39020a,0x39030c,0x39030d,0x38030e,0x38030f,0x40000380310,0x6a002d390516,0x7600303a0517,0x7b00313a0518,0x8000323b0518,0x8500333b0519,0xa0003f3d061b,0xa800403e061c,0xd3005443081f,0xd5005444081f,0xd7005445081f,0xd9005846081f,0xee00724a0a1f,0xeb00784b0a1e,0xed007d4c0a1e,0xeb00824d0a1d,0xf000824d0b1d,0xed00874e0b1c,0xe800874e0b1b,0xe300874e0b1a,0xde00874e0b19,0xe200874e0c19,0xdd00874e0c18,0xd700874e0c17,0xd200874e0c16,0xcb00874e0d14,0xc800824d0d14,0xc300824d0d13,0xbd00824d0d12,0xb200864c0e10,0xa900844b0e0f,0xa100814a0e0e,0x9b007f4a0e0d,0x96007d4a0e0c,0x92007b490e0c,0x8d0079490e0b,0x840073480e0a,0x7b006e470f09,0x6b0063460f07,0x60005a450f06,0x550051440f05,0x480045430f04,0x430041430f03,0x3b0039421003]
  | 85 => #[0x240024411001,0x3d1001,0x3c1002,0x3c1103,0x3b1103,0x3a1104,0x391105,0x381106,0x371107,0x361108,0x351109,0x35110a,0x34110a,0x33120b,0x32120c,0x31120d,0x30120e,0x30120f,0x2f120f,0x2e1210,0xa00022e1211,0x2d1311,0x1200052c1312,0x2500132b1313,0x3e00272b1314,0x33001d2a1314,0x3e0025291315,0x48002c281316,0x590039281317,0x560038271417,0x660044271418,0x5f003e261418,0x6e0049261419,0x670043251419,0x70004824141a,0x7d005224141b,0x8a005b24141c,0x95006323151d,0x9a006724151d,0xa5006e24151e,0xa9007324161e,0xb8007c25161f,0xbc007f26161f,0xbf008227161f,0xc3008528161f,0xc6008829161f,0xca008c29171f,0xcd008f2a171f,0xd100912b171f,0xc7008c2b171e,0xca008f2c171e,0xce00922d171e,0xd100942e171e,0xc8008f2e171d,0xcb00922f171d,0xcf009430171d,0xcc009631181c,0xcf009932181c,0xc9009633181b,0xc4009434181a,0xbe0092351819,0xc20095361819,0xbc0093371818,0xb90093381917]
  | 86 => #[0xb40091391916,0xaf008f3a1915,0xa600893a1914,0xaa008c3b1914,0xa200873b1913,0x9d00843c1912,0x9400803e1910,0x89007a3f1a0e,0x8100733f1a0d,0x78006c3f1a0c,0x6f00653f1a0b,0x6c0063401a0a,0x63005c401a09,0x5a0054401a08,0x51004c401a07,0x480044401a06,0x3e003b401a05,0x340032401a04,0x290028401a03,0x3c1b05,0x3b1b06,0x3a1b07,0x391b08,0x280021381c0a,0x1f0017361c0b,0x37002e361c0c,0x340029341c0d,0x47003a341c0e,0x4e0040331c0f,0x4e003e311c10,0x560045301c11,0x5e004b2f1c12,0x5f004a2d1c13,0x7f0062291c17,0xb50085201e1e,0xb90089211e1e,0xad0080211e1d,0xb10084221e1d,0xa4007b221e1c,0xa8007f231e1c,0x9c0076231e1b,0x940070241e1a,0x8b006a251e19,0x90006f261e19,0x830064261e18,0x880069271e18,0x7a005e271e17,0x800063281e17,0x710058281e16,0x3500272e1e10,0x361e09,0x1e001e401e02,0xad0098411d11,0xe000a52b1c1f,0xd000992a1b1e,0xc600932a1b1d,0xc20090291b1d,0xb80089291b1c,0xad0082291b1b,0xa1007a291b1a,0x960072291b19,0x63004a2a1a15,0x5b00442b1a14,0x2400172e1a10]
  | 87 => #[0xd00052f1a0f,0x30190e,0x31190d,0x32190c,0x33190b,0x34190a,0x351909,0x361908,0x371907,0x381906,0x391905,0x3a1904,0x3b1903,0x3c1802,0x3d1801,0x240024411801,0x360035421802,0x3d003b421803,0x450043431803,0x520050441804,0x580055441705,0x640060451706,0x690065461706,0x70006a461707,0x7b0073471708,0x810078471709,0x8b008148170a,0x8f008449170a,0x95008949170b,0x9f00904a170c,0xa900974b170d,0xb2009e4c170e,0xb800a14c170f,0xba00a24d160f,0xc000a54d1610,0xc900aa4e1611,0xd200af4f1612,0xd800b14f1613,0xe100b5501614,0xe700b7501615,0xea00b9511615,0xf000ba511616,0xfd00b9521518,0x10300ba521519,0x10c00bc53151a,0x11200bc53151b,0x11000b653141b,0x11600b653141c,0x11c00b753141d,0x11a00b652141d,0x12100b652141e,0x11c00af51131e,0x12200b051131f,0x12000af50131f,0x11e00af4f131f,0x11900a84e121f,0x11700a84d121f,0x11500a74c121f,0x11400a74b121f,0x10b00a64a121e,0x108009f4a111e,0x106009f49111e,0x104009e48111e,0xfd009e48111d]
  | 88 => #[0xfb009d47111d,0xf9009c46111d,0xf3009c46111c,0xf1009b45111c,0xe5009344101b,0xdc009143101a,0xd3008e421019,0xc9008b411018,0xbd0082400f17,0xb3007e3f0f16,0xac007c3f0f15,0xa100763e0f14,0x9900733e0f13,0x92006f3e0f12,0x8b00683d0e12,0x6e00563c0e0f,0x6600503c0e0e,0x5d004a3c0e0d,0x5300433c0e0c,0x5100403c0d0c,0x4700393c0d0b,0x3c00303c0d0a,0x2f00263c0d09,0x1f00173c0d08,0x3c0d07,0x3d0d06,0x3d0c05,0x3f0900,0x170016400802,0x20001e400803,0x34002f410804,0x3a0034410805,0x47003d420706,0x530044430707,0x580045430708,0x5e0047430709,0x68004a44070a,0x72005045070b,0x77005045070c,0x78005846060c,0x7d005846060d,0x85005f47060e,0x89005f47060f,0x8d006648060f,0x94006c490610,0x99006c490611,0x9c00724a0611,0x9b00724a0512,0x9e00784b0512,0xa100784b0513,0xa8007d4c0514,0xaa00824d0514,0xae00824d0515,0xb000874e0515,0xab00874e0416,0xb0008c4f0417,0xb40090500418,0xb60095510418,0xb80095510419,0xba0099520419,0xbe009d53041a,0xad009d53031a,0xaf00a154031b,0xb000a555031c]
  | 89 => #[0xb000a956031c,0xa900a956021d,0xad00ad57021d,0xb100b158021e,0xb500b559011f,0xb800b85a011f,0xb800b85a001f,0xbc00bc5b001f,0xb800b85a001e,0xb500b559001e,0xb500b559001d,0xb100b158001d,0xb100b158001c,0xad00ad57001c,0xad00ad57001b,0xa900a956001b,0xa900a956001a,0xa500a555001a,0x7800784b0110,0x6c006c49010e,0x69005f47020b,0x62005846020a,0x5b0050450209,0x580050450208,0x4f0048440207,0x380033420304,0x340033420303,0x290024410303,0x250024410302,0xb000a400301,0x400300,0x3b0405,0x3b0506,0x3a0507,0x3a0508,0x3a0509,0x39050a,0x1b000a39060d,0x1a000938060e,0x2c001438060f,0x38001b380610,0x7e0045390816,0x8a00493a0817,0x90004b3a0818,0x95004c3b0818,0x9b004d3b0819,0xb4005a3d091b,0xbd005b3e091c,0xe5006f430b1f,0xe8006f440b1f,0xea006f450b1f,0xec006f460b1f,0xee0070470b1f,0xf50078480c1f,0xf70078490c1f,0xf900784a0c1f,0xfa00814b0d1e,0xfc00814c0d1e,0xf900824d0d1d,0xf900894e0e1c,0xf400894e0e1b,0xee00894e0e1a,0xe900894e0e19,0xec00914e0f19]
  | 90 => #[0xe600914e0f18,0xe000914e0f17,0xdb00914e0f16,0xd500904e0f15,0xcf00904e0f14,0xc900954d1013,0xc300944d1012,0xa5008b4a110e,0x9f00884a110d,0x9900864a110c,0x96008349110c,0x90008049110b,0x7d0071471109,0x6c0065461107,0x61005c451106,0x62005d451206,0x560053441205,0x4a0047431204,0x430042431203,0x3b003a421203,0x2a0029411202,0x240024411201,0x401200,0x3f1200,0x3e1300,0x3d1301,0x3c1302,0x3c1303,0x3b1303,0x3a1304,0x391305,0x381306,0x371407,0x361408,0x351409,0x35140a,0x34140a,0x33140b,0x32140c,0x31140d,0x30140e,0x30140f,0x2f150f,0x2e1510,0x2800182e1511,0x1100062d1511,0x2500152c1512,0x33001f2b1513,0x4800302b1514,0x3e00282a1514,0x48002f291515,0x660047281617,0x5f0041271617,0x6e004d271618,0x680047261618,0x760052261619,0x70004d251619,0x78005224161a,0x86005b24161b,0xa2007024171d,0xad007724171e,0xbc008125171f,0xbf008525181f,0xc3008826181f]
  | 91 => #[0xc6008b27181f,0xca008e28181f,0xcd009029181f,0xd400972a191f,0xd7009a2b191f,0xcd00942b191e,0xd100972c191e,0xd4009a2d191e,0xd7009c2e191e,0xce00972e191d,0xd1009a2f191d,0xd4009c30191d,0xce009a31191c,0xd2009c32191c,0xce009d331a1b,0xc9009b341a1a,0xc30098351a19,0xc6009b361a19,0xc10099371a18,0xbb0096381a17,0xb60094391a16,0xb100913a1a15,0xa8008b3a1a14,0xae00913b1b14,0xa5008b3b1b13,0xa000893c1b12,0x9700843e1b10,0x8a007b3f1b0e,0x8200743f1b0d,0x79006d3f1b0c,0x7000663f1b0b,0x6d0064401b0a,0x64005d401b09,0x5b0055401b08,0x52004e401c07,0x490045401c06,0x3f003c401c05,0x340033401c04,0x290028401c03,0x1e001d401c02,0x3e1c02,0x3c1c05,0x3b1c06,0x3a1c07,0x391c08,0x2a0023381d0a,0x22001a361d0b,0x390030361d0c,0x36002c341d0d,0x49003c341d0e,0x500042331d0f,0x500041311d10,0x580047301d11,0x60004d2f1d12,0x62004d2d1d13,0x820065291d17,0xc1008e201e1f,0x1e001d401d02,0xef00b2341b1e,0xec00b0331b1e,0xf500b4331b1f,0xf300b2321b1f,0xf000b0311b1f,0xed00ae301b1f]
  | 92 => #[0xea00ab2f1b1f,0xe700a92e1b1f,0xe400a72d1b1f,0xde00a02c1a1f,0xda009e2b1a1f,0xd000982b1a1e,0xcd00962a1a1e,0xc3008f2a1a1d,0xbf008c291a1d,0xb50086291a1c,0xa7007b29191b,0x9c007329191a,0x840062291918,0x770058291917,0x7c005d2a1917,0x6f00532a1916,0x17000b2e1810,0x2f180f,0x30180e,0x31180d,0x32180c,0x32170c,0x33170b,0x34170a,0x351709,0x361708,0x371707,0x381706,0x391705,0x3a1704,0x3b1703,0x3c1703,0x3c1702,0x3d1601,0x3e1600,0x401600,0x240024411601,0x360035421602,0x3c003b421603,0x440043431603,0x51004f441604,0x580055441605,0x64005f451606,0x690064461506,0x6f0069461507,0x790072471508,0x800076471509,0x8a007f48150a,0x8e008249150a,0x94008649150b,0x9d008d4a150c,0xa700944b150d,0xaf00984c140e,0xb5009b4c140f,0xb8009d4d140f,0xbe00a04d1410,0xc700a44e1411,0xcf00a84f1412,0xd500aa4f1413,0xde00ad501414,0xea00ac511316,0xf000ad511317,0xf300ad521317,0xf900ae521318]
  | 93 => #[0xff00ae521319,0x10400a853121a,0x10a00a853121b,0x11000a953121c,0x11600a953121d,0x11100a152111d,0x11700a152111e,0x11500a151111e,0x11b00a151111f,0x11900a150111f,0x116009950101f,0x11400994f101f,0x11200994e101f,0x11000994d101f,0x10e00994c101f,0x10a00914c0f1f,0x10800914b0f1f,0x10000914a0f1e,0xfe0090490f1e,0xfc0090480f1e,0xf60090480f1d,0xf00088470e1d,0xee0088460e1d,0xe80087460e1c,0xe60087450e1c,0xde0086440e1b,0xd50084430e1a,0xd1007d430d1a,0xc9007c420d19,0xc0007a410d18,0xb70077400d17,0xad00733f0d16,0xa3006c3f0c15,0x9800673e0c14,0x9100653e0c13,0x8a00623e0c12,0x86005f3d0c12,0x7400533d0b10,0x66004a3c0b0f,0x5e00463c0b0e,0x5500403c0b0d,0x4c003a3c0b0c,0x3f002f3c0a0b,0x3400273c0a0a,0x26001c3c0a09,0x13000b3c0a08,0x3c0a07,0x3d0a06,0x3d0a05,0x3d0904,0x3d0903,0x3e0903,0x3e0902,0x3e0901,0x3f0600,0x150013400502,0x1d001a400503,0x31002a410504,0x36002d410505,0x420033420406,0x4e003e430407,0x52003e430408,0x57003e430409,0x60004844040a]
  | 94 => #[0x69005045040b,0x6d005045040c,0x6d005846030c,0x71005846030d,0x78005f47030e,0x7b005f47030f,0x7f006648030f,0x85006c490310,0x7e006c490211,0x8100724a0211,0x8200724a0212,0x8500784b0212,0x8600784b0213,0x89007d4c0214,0x8b00824d0214,0x8c00824d0215,0x8d00874e0215,0x8700874e0116,0x8c008c4f0117,0x900090500118,0x950095510118,0x950095510119,0x990099520119,0x9d009d53001a,0xa100a154001b,0xa500a555001c,0xa900a956001c,0xa900a956001d,0xad00ad57001d,0xb100b158001e,0xb500b559001f,0xa500a5550219,0xa100a1540219,0x9d009d530218,0x990099520217,0x950095510216,0xa30090500315,0x9f008c4f0314,0x9b00874e0313,0x9900874e0312,0x9600824d0312,0x9200784b0410,0x85006c49040e,0x75005f47050b,0x6d005846050a,0x640050450509,0x600050450508,0x560048440507,0x520048440506,0x3b0035420604,0x370033420603,0x2c0029410603,0x270025410602,0xc000c400601,0x400600,0x3b0705,0x3b0806,0x3a0807,0x3a0808,0x3a0809,0x39080a,0x31001f39090d,0x33001e38090e,0x40002738090f]
  | 95 => #[0x4b002f380910,0x8d0058390b16,0x98005e3a0b17,0x9f00603a0b18,0xa300623b0b18,0xaa00643b0b19,0xb9006e3c0c1a,0xc300713d0c1b,0xcc00733e0c1c,0xd500743f0c1d,0xda007c3f0d1d,0xdd007d400d1d,0xe5007e410d1e,0xe7007e420d1e,0xea007f430d1e,0xf0007f430d1f,0xf60087440e1f,0xf80088450e1f,0xfa0088460e1f,0xfc0088470e1f,0xfe0089480e1f,0x1030090480f1f,0x1040091490f1f,0x10600914a0f1f,0x10200914b0f1e,0x10400914c0f1e,0x10800994c101e,0x10400994d101d,0x10000994e101c,0xfd00a04e111b,0xf700a04e111a,0xf1009f4e1119,0xeb009f4e1118,0xe5009e4e1117,0xe100a44e1216,0xdb00a34e1215,0xd500a14e1214,0xd300a04d1214,0xcd009f4d1213,0xc7009d4d1212,0xba009b4c1310,0xb100964b130f,0xa800904a130e,0xa2008d4a130d,0x9c008a4a130c,0x98008749130c,0x92008349130b,0x88007c48130a,0x85007a47140a,0x7f0075471409,0x74006d461408,0x6e0068461407,0x63005e451406,0x570054441405,0x4a0048431404,0x440042431403,0x3c003a421403,0x2b002a411402,0x240024411501,0x3f1500,0x3e1500,0x3d1501,0x3c1502,0x3c1503]
  | 96 => #[0x3b1503,0x3a1504,0x391605,0x381606,0x371607,0x361608,0x351609,0x35160a,0x34160a,0x33160b,0x32160c,0x31160d,0x30170e,0x14000a30170f,0x2f170f,0xb00032e1710,0x3200222e1711,0x2300142d1711,0x3100202c1712,0x3d00292b1713,0x5000392b1714,0x4700312a1714,0x6d004f281817,0x670049271817,0x760055271818,0x70004f261818,0x7d005a261819,0x780055251819,0x80005a24181a,0x8d006424181b,0x9a006c24181c,0xa9007824191d,0xb4008024191e,0xc3008925191f,0xc6008c26191f,0xca0090261a1f,0xcd0093271a1f,0xd10096281a1f,0xd40099291a1f,0xd7009b2a1a1f,0xd4009b2c1a1e,0xda00a12d1b1e,0xdd00a42e1b1e,0xd3009e2e1b1d,0xd700a12f1b1d,0xda00a4301b1d,0xd400a1311b1c,0xd700a3321b1c,0xd100a1331b1b,0xcb009e341b1a,0xc5009b351b19,0xc8009e361b19,0xc3009c371b18,0xbf009c381c17,0xba0099391c16,0xb500963a1c15,0xac00903a1c14,0xaf00943b1c14,0xa6008d3b1c13,0xa2008b3c1c12,0x9800863e1c10,0x8c007d3f1c0e,0x8300763f1c0d,0x7a006f3f1c0c]
  | 97 => #[0x7100673f1c0b,0x6e0065401c0a,0x65005e401c09,0x5c0056401c08,0x53004e401d07,0x490046401d06,0x3f003d401d05,0x350033401d04,0x2a0029401d03,0x3e1d02,0x3c1d05,0x3b1d06,0x3a1d07,0x391d08,0x6200502f1e12,0x6400502d1e13,0x850068291e17,0x3100242e1d10,0x361d09,0xac0096411c11,0xc800a7401b15,0xd500ad3f1b17,0xd200ab3e1b17,0xea00b1391a1c,0xe700af381a1c,0xf000b3381a1d,0xed00b1371a1d,0xea00ae361a1d,0xf000b1351a1e,0xed00ae341a1e,0xea00ac331a1e,0xf300b0331a1f,0xf000ae321a1f,0xed00ac311a1f,0xe700a630191f,0xe400a32f191f,0xe100a12e191f,0xde009f2d191f,0xdb009c2c191f,0xca00922a191e,0xc7008e2a181e,0xbd00882a181d,0xb9008529181d,0xaf007e29181c,0xa4007729181b,0x98007029181a,0x95006c29171a,0x700051291717,0x7600562a1717,0x68004b2a1716,0x4700322c1713,0x2e1610,0x2f160f,0x30160e,0x34150a,0x35150a,0x351509,0x361508,0x371507,0x381506,0x391505,0x3c1403,0x3c1402,0x3d1401]
  | 98 => #[0x3e1400,0x3f1400,0x401400,0x240024411401,0x350035421402,0x51004e441304,0x570053441305,0x62005e451306,0x680063461306,0x6e0067461307,0x780070471308,0x7e0074471309,0x8c007f49130a,0x9a00884a120c,0xa4008e4b120d,0xad00934c120e,0xb500974d120f,0xc4009d4e1211,0xca009c4f1112,0xd0009d4f1113,0xde009f501115,0xe600a0511116,0xec00a0511117,0xee00a1521117,0xf400a1521118,0xf70099521019,0xff009d53101a,0x104009d53101b,0x10a009d53101c,0x107009d530f1c,0x10c009d530f1d,0x10a0099520f1d,0x1100099520f1e,0x10a0095510e1e,0x1100095510e1f,0x10e0090500e1f,0x10c008c4f0e1f,0x107008c4f0d1f,0x10600874e0d1f,0x10400824d0d1f,0x10200814c0d1f,0x10000814b0d1f,0xf400784a0c1e,0xf20078490c1e,0xf00078480c1e,0xea0078480c1d,0xe80078470c1d,0xe3006f470b1d,0xe1006f460b1d,0xdc006f460b1c,0xd9006f450b1c,0xd2006f440b1b,0xc9006e430b1a,0xbd0065420a19,0xb40064410a18,0xac0063400a17,0xa200603f0a16,0x9c005f3f0a15,0x9800583f0915,0x8d00553e0914,0x8700533e0913,0x8100523e0912,0x7b004f3d0912,0x6a00443d0810]
  | 99 => #[0x5c003c3c080f,0x5400383c080e,0x4c00333c080d,0x42002e3c080c,0x3400223c070b,0x28001a3c070a,0x18000e3c0709,0x3c0708,0x3c0707,0x3d0706,0x3d0705,0x3d0604,0x3d0603,0x3e0603,0x3e0602,0x3e0601,0x400002,0x400003,0x240024410004,0x240024410005,0x330033420006,0x3e003e430007,0x3e003e430008,0x480048440009,0x48004844000a,0x50005045000b,0x50005045000c,0x58005846000c,0x5f005f47000d,0x5f005f47000e,0x66006648000f,0x6c006c490010,0x6c006c490011,0x7200724a0011,0x7800784b0012,0x7d007d4c0013,0x7d007d4c0014,0x8200824d0014,0x900090500017,0x990099520019,0x9d009d530019,0xa100a154001a,0xa500a555001b,0xbc00bc5b011f,0xbf00bf5c011f,0xbf00bf5c021f,0xbf00bf5c021e,0xbf00bf5c031e,0xbc00bc5b031e,0xbc00bc5b031d,0xce00ad570519,0xcc00a9560519,0xc800a5550518,0xc400a1540517,0xc00099520615,0xba0095510614,0xb40090500613,0xae008c4f0612,0x80006648080b,0x7c006648080a,0x78005f47080a,0x6e0058460809,0x6a0058460808,0x600050450807]
  | 100 => #[0x55004b440806,0x4a0043430805,0x450041430904,0x380036420903,0x2e002c410903,0x280027410902,0xd000d400901,0x400900,0x3b0b06,0x3a0b07,0x3a0b08,0x3a0b09,0x15000b3a0b0a,0x390b0a,0x300021390c0c,0x3e002c390c0d,0x41002d380c0e,0x4d0036380c0f,0x57003d380c10,0x610044380c11,0x6b004a380c12,0xa0006a3a0d17,0xab00723a0e18,0xaf00743b0e18,0xb600773b0e19,0xba00793c0e19,0xc1007b3c0e1a,0xcb007e3d0e1b,0xd500863d0f1c,0xd800873e0f1c,0xdb00883f0f1c,0xe2008a3f0f1d,0xe5008b400f1d,0xee008c410f1e,0xf4009442101e,0xf6009543101e,0xfc009543101f,0xfe009644101f,0x100009645101f,0x102009746101f,0x108009e47111f,0x10a009f48111f,0x10c009f49111f,0x10e00a04a111f,0x11000a04b111f,0x10a00a04b111e,0x10f00a74c121e,0x11100a74d121e,0x10b00a74d121d,0x10d00a74e121d,0x10600a74e121c,0x10300ad4e131b,0x10500ae4f131b,0xff00ad4f131a,0xf800ad4f1319,0xf200ac4f1318,0xec00ab4f1317,0xe800af4f1416,0xe200ad4f1415,0xdf00ac4e1415,0xd900aa4e1414,0xd300a84e1413,0xca00a54d1412,0xc400a24d1411]
  | 101 => #[0xc100a04c1411,0xbb009e4c1410,0xb3009b4b150f,0xad00974b150e,0xa400914a150d,0x5e0043281816,0xa1007425191c,0xb70084241a1e,0xbb0087251a1e,0xc6008e251a1f,0xd7009f2c1b1e,0xbd0099381b17,0xc1009c391b17,0xb80096391b16,0xaf0090391b15,0xb300943a1b15,0xaa00913c1c13,0x3e1c03,0x3d1c04,0xa00073c1c06,0x10000d3b1c07,0x1800133a1c08,0x30002a3a1c09,0x36002e391c0a,0x3c0033381c0b,0x420038371c0c,0x49003d361c0d,0x4f0043351c0e,0x5e004f351c0f,0x560048341c0f,0x5d004d331c10,0x6a0058331c11,0x640052321c11,0x6b0057311c12,0x650051301c12,0x72005c301c13,0x7900612f1c14,0x74005c2e1c14,0x8a006b2b1c17,0x8c006c291c18,0x8b0066241b1a,0x820060251b19,0x870065261b19,0x371a09,0x371a08,0x381a07,0x391a06,0x3a1a05,0x3b1a04,0x3e1900,0x2b002b411902,0x84007844180b,0x8b007e44180c,0x92008344180d,0x9a008844180e,0xa1008d44180f,0xa90092441810,0xb00097441811,0xb7009b441812,0xb50099431812,0xbc009d431813,0xc400a1431814,0xc900a3431715,0xc700a0421715]
  | 102 => #[0xce00a4421716,0xd600a8421717,0xd300a6411717,0xe000ab401719,0xdd00a93f1719,0xe400ac3f171a,0xe900ad3e171b,0xee00ae3d171c,0xeb00aa3d161c,0xe900a83c161c,0xf000ab3c161d,0xee00a93b161d,0xeb00a73a161d,0xf000a839161e,0xed00a638161e,0xea00a437161e,0xf200a737161f,0xec00a136151f,0xe9009f35151f,0xe6009d34151f,0xe3009b33151f,0xe0009932151f,0xdd009731151f,0xd6008f30141f,0xd3008d2f141f,0xca00892f141e,0xc700872e141e,0xc300842d141e,0xba007f2d141d,0xa900732c131c,0x9f006d2c131b,0x9500672c131a,0x8a00602c1319,0x7f00582c1318,0x7b00542c1218,0x6f004c2c1217,0x4c00322d1214,0x45002d2e1213,0x30001d2e1212,0x2a00172e1112,0x1d000e2f1111,0x70001301110,0x30110f,0x31110f,0x31110e,0x32110d,0x32110c,0x33110c,0x34110b,0x34100a,0x35100a,0x351009,0x361008,0x371007,0x381006,0x391005,0x3a1004,0x3b1003,0x3c0f02,0x3d0f01,0x3e0f00,0x3f0f00,0x400f00,0x240024410f01]
  | 103 => #[0x350034420f02,0x420040430e03,0x4f004c440e04,0x5a0056450e05,0x600059450e06,0x65005e460e06,0x6f0066470e07,0x74006a470e08,0x7e0070480e09,0x860074490d0a,0x8f00784a0d0b,0x98007c4b0d0c,0xa0007e4c0d0d,0xa900824d0d0e,0xae00824d0d0f,0xb100874e0d0f,0xb400874e0c10,0xbc008c4f0c11,0xbe0090500c11,0xc30090500c12,0xc60095510c12,0xcb0095510c13,0xd00095510c14,0xd20099520c14,0xd70099520c15,0xe0009d530b17,0xe200a1540b17,0xe600a1540b18,0xed00a5550b19,0xf200a5550a1b,0xf400a9560a1b,0xf600a5550a1c,0xf800a9560a1c,0xfc00a9560a1d,0xf600a956091d,0xf400a555091d,0xf800a555091e,0xf200a555081e,0xf300a154081f,0xf2009d53081f,0xf0009952081f,0xe8009952071f,0xe6009551071f,0xe4009050071f,0xe2008c4f071f,0xd400874e061e,0xd300824d061e,0xd1007d4c061e,0xcb00784b061d,0xc900724a061d,0xbb006c49051c,0xb9006648051c,0xb5006648051b,0xb3005f47051b,0xb0005f47051a,0xad005846051a,0xa00058460419,0x9e0050450419,0x980048440418,0x91003e430417,0x8a0033420416,0x7d0033420315,0x760024410314,0x6e0021400313]
  | 104 => #[0x6a0021400312,0x5500163f0211,0x5100163f0210,0x4d00163f020f,0x4500143e020f,0x4000143e020e,0x3a00133e020d,0x3400123e020c,0x1f00063e010b,0x1600043e010a,0x800003e0109,0x3d0108,0x3e0107,0x3e0106,0x3e0005,0x3e0004,0x3e0003,0x3f0001,0x330033420005,0x480048440008,0x50005045000a,0x58005846000b,0x5f005f47000c,0x66006648000d,0x66006648000e,0x6c006c49000f,0x7200724a0010,0x7800784b0011,0x7d007d4c0012,0x990099520018,0xb800b85a001d,0xbc00bc5b001e,0xc200c25d011f,0xc200c25d021f,0xb800b85a031d,0xcb00a5550519,0xc600a1540518,0xc2009d530517,0xb80090500614,0xb2008c4f0613,0xab00874e0612,0x7c005f47080b,0x73005846080a,0x6a0052450809,0x650051450808,0x5a004c440807,0x4f0045430806,0x3e0039420904,0x3c0b06,0x3b0b07,0x3b0b08,0x15000d3b0b09,0x29001e3b0b0a,0x3c002c3a0c0c,0x4800353a0c0d,0x52003d3a0c0e,0x5c00433a0c0f,0x6500493a0c10,0x7400533b0c11,0x7c00573b0c12,0xac00713d0d17,0xb600793d0e18,0xba007b3e0e18,0xc1007c3e0e19]
  | 105 => #[0xc4007e3f0e19,0xca00803f0e1a,0xce0081400e1a,0xd40082400e1b,0xd70083410e1b,0xe1008b410f1c,0xe3008c420f1c,0xec008d430f1d,0xee008e440f1d,0xf6008f450f1e,0xfc009646101e,0xfe009747101e,0x104009747101f,0x106009848101f,0x108009849101f,0x10a00984a101f,0x11200a04c111f,0x11400a04d111f,0x11600a14e111f,0x11000a14e111e,0x11200a14f111e,0x11500a84f121e,0x11700a850121e,0x11100a850121d,0x11200a851121d,0x10c00a851121c,0x10900af51131b,0x10300ae51131a,0xfd00ae511319,0xf600ad511318,0xea00b0501416,0xe400af501415,0xdb00ac4f1414,0xcd00a64e1412,0xb6009d4c150f,0xb0009a4c150e,0xa100904b150c,0x9700894a150b,0x84007a481509,0x650049291816,0x7e005d281918,0x9e007427191b,0xaa007b27191c,0xb5008227191d,0xc3008d271a1e,0xc60090281a1e,0xe100a32d1a1f,0xe400a52e1a1f,0xe700a72f1a1f,0xe000a62f1b1e,0xe300a9301b1e,0xe600ab311b1e,0xe900ae321b1e,0xe000a9321b1d,0xe300ab331b1d,0xe600ad341b1d,0xe000ab351b1c,0xe300ae361b1c,0xdb00a9361b1b,0xde00ab371b1b,0xd500a6371b1a,0xd800a9381b1a,0xcf00a4381b19,0xd200a7391b19]
  | 106 => #[0xd600a93a1b19,0xcd00a43a1b18,0xd000a73b1b18,0xc800a23b1b17,0xcb00a53c1b17,0xc300a03c1b16,0xbe009e3d1b15,0xb500983d1b14,0xad00963f1c12,0xa1008e401c10,0x990087401c0f,0x900081401c0e,0x8c007e411c0d,0x830078411c0c,0x7b0071411c0b,0x72006a411c0a,0x6a0063411c09,0x61005b411c08,0x580054411c07,0x4f004c411c06,0x460044411c05,0x20001a391c09,0x300027371c0b,0x560046321c10,0x5d004c311c11,0x75005c2c1c15,0x870068281c18,0x381a09,0x381a08,0x391a07,0x3b1a05,0x7c007042180b,0x83007642180c,0x8b007c42180d,0x93008242180e,0x9b008742180f,0xa2008c421810,0xaa0091421811,0xaf0093411812,0xb60098411813,0xbb009a401814,0xc1009c401715,0xbe00993f1715,0xc5009d3f1716,0xcd00a13f1717,0xca009f3e1717,0xd200a33e1718,0xcf00a03d1718,0xd600a43d1719,0xd300a13c1719,0xd800a33b171a,0xdd00a43a171b,0xe200a639171c,0xe000a239161c,0xdd009f38161c,0xe500a338161d,0xe200a137161d,0xdf009f36161d,0xe400a035161e,0xe1009e34161e,0xde009c33161e,0xe7009f33161f,0xda009430151f,0xd0008d2d151f]
  | 107 => #[0xbc007f2b141e,0xb9007c2a141e,0xaf00772a141d,0xab007329141d,0x9d006929131c,0x92006229131b,0x87005b29131a,0x7b0053291319,0x74004f2a1318,0x3900212b1214,0x43002a2c1214,0x2e00192c1213,0x2000102d1212,0x1500082d1112,0x2e1111,0x2f1110,0x2f110f,0x30110e,0x31110d,0x33110b,0xa6007f4c0d0e,0xb900874e0c11,0xc1008c4f0c12,0xc80090500c13,0xd40095510c15,0xdd0099520b17,0xe4009d530b18,0xe9009d530b19,0xe9009d530a1a,0xee009d530a1b,0xf000a1540a1b,0xf400a1540a1c,0xf2009d530a1c,0xf6009d530a1d,0xf1009d53091d,0xf5009d53091e,0xf3009952091e,0xec009952081e,0xee009551081f,0xec009050081f,0xea008c4f081f,0xdf00824d071f,0xdd007d4c071f,0xcd00724a061e,0xcb006c49061e,0xc5006648061d,0xc3005f47061d,0xc1005846061d,0xb4005846051c,0xb2005045051c,0xac004844051b,0xa6003e43051a,0x960033420419,0x93002c410419,0x8f002c410418,0x88002c400417,0x7f002c3f0416,0x7100213f0315,0x6800203e0314,0x6300203e0313,0x5f00203e0312,0x58001e3d0312,0x4700133d0211,0x4200133d0210]
  | 108 => #[0x3c00123d020f,0x32000e3c020f,0x2a000b3c020e,0x2000083c020d,0x1300033c020c,0x3c010b,0x3c010a,0x3c0109,0x3c0108,0x3c0107,0x3d0106,0x3d0005]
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
  k < 6924 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6560 : ∀ i : Fin 32, validPacked (6560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6592 : ∀ i : Fin 32, validPacked (6592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6624 : ∀ i : Fin 32, validPacked (6624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6656 : ∀ i : Fin 32, validPacked (6656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6688 : ∀ i : Fin 32, validPacked (6688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6720 : ∀ i : Fin 32, validPacked (6720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6752 : ∀ i : Fin 32, validPacked (6752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6784 : ∀ i : Fin 32, validPacked (6784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6816 : ∀ i : Fin 32, validPacked (6816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6848 : ∀ i : Fin 32, validPacked (6848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6880 : ∀ i : Fin 32, validPacked (6880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6912 : ∀ i : Fin 12, validPacked (6912+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6924) : validPacked i := by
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
  by_cases h6560 : i < 6592
  · have hh := validCert_6560 ⟨i-6560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6592 : i < 6624
  · have hh := validCert_6592 ⟨i-6592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6624 : i < 6656
  · have hh := validCert_6624 ⟨i-6624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6656 : i < 6688
  · have hh := validCert_6656 ⟨i-6656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6688 : i < 6720
  · have hh := validCert_6688 ⟨i-6688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6720 : i < 6752
  · have hh := validCert_6720 ⟨i-6720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6752 : i < 6784
  · have hh := validCert_6752 ⟨i-6752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6784 : i < 6816
  · have hh := validCert_6784 ⟨i-6784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6816 : i < 6848
  · have hh := validCert_6816 ⟨i-6816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6848 : i < 6880
  · have hh := validCert_6848 ⟨i-6848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6880 : i < 6912
  · have hh := validCert_6880 ⟨i-6880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_6912 ⟨i-6912,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨64,32,480,24⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000800070006000500040003000200010000,0x1a001a001900180017001600160015001400130012001200110010000f000e,0x2500240023002300220022002100210020001f001f001e001e001d001c001b,0x2c002c002c002b002a002a002a002a00290029002900280028002700260026,0x3000300030002f002e002e002e002d002c002c002c002c002c002c002c002c,0x3d003c003b003a003a00390038003800370036003500340033003200320031,0x4a004a004900480047004600450044004300420042004100400040003f003e,0x590058005700560055005400530052005100510050004f004e004d004c004b,0x6700660065006400630062006100610060005f005e005d005c005b005a0059,0x71007100700070006f006e006e006d006d006c006b006b006a006900680068,0x7d007c007b007a007900790078007800770076007600750074007300730072,0x87008600860086008500850084008300820081008100800080007f007f007e,0x9000900090008f008e008e008d008d008c008b008b008a008a008a00890088,0x9a009900990098009800970097009600950095009400930092009200920091,0xa800a700a600a500a400a300a200a100a0009f009f009e009d009d009c009b,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00aa00a9,0xc600c500c400c300c200c100c000c000bf00be00bd00bc00bb00ba00b900b8,0xd300d300d200d100d000cf00cf00ce00cd00cc00cb00ca00c900c800c700c7,0xdf00de00de00dd00dc00dc00db00db00da00d900d900d800d700d600d500d4,0xe600e500e500e500e400e400e400e300e200e200e200e200e100e000e000e0,0xee00ed00ed00ec00eb00eb00ea00ea00e900e900e800e800e700e700e700e6,0xf900f800f700f600f600f500f500f400f300f200f100f100f000f000ef00ee,0x10501040103010201010101010000ff00ff00fe00fe00fd00fc00fc00fb00fa,0x11201110110010f010e010e010d010c010b010b010a01090108010701070106,0x1210120011f011e011d011c011b011a01190118011701160115011401130112,0x1300130012f012e012d012c012b012a01290128012701260125012401230122,0x13d013c013b013b013a013a0139013801370136013501340133013201320131,0x143014301430143014301430143014301420141014101410140013f013e013e,0x148014801480147014601460145014501440144014401440144014401440144,0x15501540153015201510150014f014f014e014e014d014c014b014a014a0149,0x1640163016201610160015f015e015d015c015b015a01590158015701560156,0x173017201710170016f016f016e016d016c016b016a01690168016701660165,0x18101800180017f017e017d017c017b017a0179017801770176017501740173,0x18d018c018b018b018a01890188018701870186018501850184018301820182,0x1980197019601960195019501940194019301920192019101910190018f018e,0x1a201a101a101a001a001a0019f019e019d019c019c019b019b019a019a0199,0x1aa01aa01aa01a901a801a801a801a701a601a501a501a401a401a301a301a3,0x1b101b001b001af01af01ae01ae01ae01ad01ad01ac01ac01ab01ab01ab01aa,0x1bd01bc01bb01ba01b901b801b701b601b601b501b501b401b301b301b201b2,0x1cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf01be,0x1da01d901d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc,0x1e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01db,0x1f401f301f301f201f101f001ef01ef01ee01ee01ee01ed01ed01ec01eb01ea,0x1fa01fa01f901f901f901f801f801f801f701f601f601f601f601f501f401f4,0x20102010201020001ff01ff01fe01fe01fd01fd01fc01fc01fb01fb01fb01fa,0x20d020c020c020b020b020a020a020902080207020602050204020302030202,0x21802180217021602150214021302120212021102110210020f020f020e020e,0x2230222022102210220021f021e021e021d021c021b021a021a0219]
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

def localPhase1 : Phase := ⟨64,32,504,24⟩
def refs1 : Array ℕ := #[0x22f022e022e022d022c017d017b017b022b022a022902280227022602250224,0x23c023c023b023a023902380238023702360235023402340233023202310230,0x247024602450245024402440243024302420241024102400240023f023e023d,0x24f024f024f024f024e024d024d024d024c024c024c024b024b024a02490248,0x253025302530252025102510251025102500250024f024f024f024f024f024f,0x260025f025f025e025e025d025c025b025a0259025802570256025502550254,0x26d026d026c026b026a02690268026702660265026502640263026302620261,0x27c027b027a02790278027702760275027402740273027202710270026f026e,0x28a02890288028702860285028402840283028202810280027f027e027d027c,0x29502950294029402930292029202910290028f028e028e028d028c028b028b,0x2a202a102a0029f029e029e029d029c029b029a029a02990298029702970296,0x2ac02ab02ab02ab02aa02aa02a902a802a702a602a602a502a502a402a402a3,0x2b502b502b502b402b302b302b202b202b102b002b002af02af02af02ae02ad,0x2bf02be02be02bd02bd02bc02bc02bc02bb02ba02b902b802b702b702b702b6,0x2cc02cc02cb02ca02c902c802c702c602c502c402c402c302c202c202c102c0,0xb802da02d902d802d702d602d502d402d302d202d102d002cf02ce02ce02cd,0xc600c500c400c300c200c100c000c000bf00be00bd00bc00bb00ba00b900b8,0x2e702e702e602e502e402e302e302e202e102e002df02de02dd02dc02db02db,0x2f302f202f202f102f002f002ef02ef02ee02ed02ed02ec02eb02ea02e902e8,0x2fb02fa02fa02fa02f902f902f902f802f702f602f602f602f502f402f402f4,0x3030302030203010300030002ff02ff02fe02fe02fd02fd02fc02fc02fc02fb,0x296030d030c030b030b030a030a030903080307030603060305030503040303,0x3180318031703160315031503140313031303120312031103100310030f030e,0x323027b027a0322032103210320031f031e031e031d031c031b031a031a0319,0x32f032e032d032c032b032a0061032900600328032703260325032403230323,0x33e033d033c033b033a03390338033703360335033403330332033103300330,0x34b034a0349034903480348034703460345034403430342034103400340033f,0x34e034e034e034d034d034d034d034d014601460146014601470148034c034c,0x3520352035203510350035003500350034f034e034e034e034e034e034e034e,0x35e035d035c035b035a03590358035803570357035603560355035403540353,0x36e036d036c036b036a0369036803670366036503640363036203610360035f,0x37d037c037b037a03790379037803770376037503740373037203710370036f,0x388038703870386038500090384000803830382038100050380037f037e037d,0x20e03940393039203910390038f038e038e038d038c038c038b038a03890389,0x39e039d039c039c039b039b039a039a0399039803980397039703960395020d,0x3a803a703a703a603a603a603a503a403a303a203a203a103a103a003a0039f,0x1aa01aa01aa03af03ae03ae03ae03ad03ac03ab03ab03aa03aa03a903a903a9,0x3b303b203b203b103b103b003b001ae01ad01ad01ac01ac01ab01ab01ab01aa,0x3bf03be03bd03bc03bb03ba03b903b803b803b703b703b603b503b503b403b4,0x1cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf03c0,0x1da01d901d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc,0x3c101e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01db,0x3cc03cb03cb03ca03c903c803c703c703c603c603c603c503c503c403c303c2,0x1fa01fa01f901f901f901f801f801f801f701f701f701f701f703cd03cc03cc,0x3d403d403d403d303d203d203d103d103d003d003cf03cf03ce01fb01fb01fa,0x3e003df03df03de03de03dd03dd03dc03db03da03d903d803d703d603d603d5,0x3eb03eb03ea03e903e803e703e603e503e503e403e403e303e203e203e103e1,0x224022403f603f503f403f403f303f203f103f103f003ef03ee03ed03ed03ec]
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

def localPhase2 : Phase := ⟨64,32,528,24⟩
def refs2 : Array ℕ := #[0x4040403040304020401040003ff03ff03fe03fd03fc03fb03fa03f903f803f7,0x41104110410040f040e040d040d040c040b040a040904090408040704060405,0x41c041b041a041a041904190418041804170416041604150415041404130412,0x4220422042204220421042104210421042004200420041f041f041e041d041d,0x426042604260425042404240424042404230423042304230423042304230422,0x4330432043104300430042f042e042e042d042c042b042a0429042804280427,0x4400440043f043e043d043c043b043a04390438043804370436043604350434,0x11201110110044d044c044b044a044904480447044604450444044304420441,0x45d045c045b045a0459045804570456045504540453045204510450044f044e,0x4690469046804680467046604660465046404630462046204610460045f045e,0x475047404730472047104710470046f046e046d046d046c046b046a046a00f9,0x47f047e047e047e047d047d047c047b047a0479047904780478047704770476,0x487048704870486048504850484048404830482048204810481048104800480,0x490048f048f048e048e048d048d048d048c048c048b048a0489048904890488,0x2cc02cc02cb02ca02c902c802c702c604960495049504940493049304920491,0xb700b600b500b400b300b200b100b002d302d202d102d002cf02ce02ce02cd,0x4a604a504a404a304a204a104a0049f049e049d049c049b049a049904980497,0x4b404b304b204b104b004af04af04ae04ad04ac04ab04aa04a904a804a704a7,0x4c004bf04bf04be04bd04bd04bc04bc04bb04ba04ba04b904b804b704b604b5,0x4c804c704c704c704c604c604c604c504c404c304c304c304c204c104c104c1,0x4d004cf04cf04ce04cd04cd04cc04cc04cb04cb04ca04ca04c904c904c904c8,0x4da04d904d804d704d704d604d604d504d404d404d304d304d204d204d104d0,0x4e404e404e304e204e104e104e004df04df04de04de04dd04dc04dc04db0071,0x4f104f004ef04ee04ed04ed04ec04eb04ea04ea04e904e804e704e604e604e5,0x4ff04fe04fd04fc04fb04fa04f904f804f704f604f504f404f304f204f104f1,0x50d050d050c050b050a05090508050705060505050405030502050105000500,0x51a051905180518051705170516051505140513051205110510050f050f050e,0x51b051b051b051b051b034f034f034f03500350035003500351035203530353,0x51f051f051f051e051d051d051d051c051b051b051b051b051b051b051b051b,0x52c052b052a0529052805270526052605250525052405230522052105210520,0x53b053a0539053805370536053505340533053205310530052f052e052d052d,0x5490548054705460546054505440543054205410540053f053e053d053c,0x555055405540553055205510550054f054e054d054c054b054a000200010000,0x5610560055f0393055e055d055c055b055b055a055905590558055705560556,0x56c056b056a056a056905690568056805670566056605650565056405630562,0x3a803a703a703a603a603a603a503a403a303a203a2056f056f056e056e056d,0x5770577057705760575057505750574057305720572057105710570057003a9,0x3b303b203b203b103b103b003b003b0057a057a057905790578057805780577,0x3bf03be03bd03bc03bb03ba03b903b803b803b703b703b603b503b503b403b4,0x1cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf03c0,0x582058105810580057f057e057d057c057b01d201d101d001cf01ce01cd01cc,0x3c10590058f058e058d058c058b058a05890588058705860585058405830583,0x594059305930592059103c803c703c703c603c603c603c503c503c403c303c2,0x599059905980598059805970597059705960596059605960596059505940594,0x5a005a005a0059f059e059e059d059d059c059c059b059b059a03ce03ce0599,0x18e05ab05ab05aa05aa05a905a905a805a705a605a505a405a305a205a205a1,0x5b505b505b405b305b205b105b005af05af05ae05ae05ad05ac05ac018d018d,0x3f7017305c005bf05be05be05bd05bc05bb05bb05ba05b905b805b705b705b6]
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

def localPhase3 : Phase := ⟨64,32,552,24⟩
def refs3 : Array ℕ := #[0x5ce05cd05cd05cc05cb05ca05c905c905c805c705c605c505c405c305c205c1,0x5db05db05da05d905d805d705d705d605d505d405d305d305d205d105d005cf,0x5e705e605e505e505e405e405e305e205e105e005e005df05df05de05dd05dc,0x5ef05ef05ef05ee05ed05ed05ed05ed05ec05ec05ec05eb05ea05e905e805e8,0x5f405f305f305f205f105f105f105f105f005f005ef05ef05ef05ef05ef05ef,0x60005ff05ff05fe05fe05fd05fc05fc05fb05fa05f905f805f705f605f605f5,0x60d060d060c060b060a06090608060706060605060506040603060306020601,0x61c061b061a06190618061706160615061406140613061206110610060f060e,0x62c062b062a0629062806270626062506240623062206210620061f061e061d,0x638063806370637063606350635063406330632063106310630062f062e062d,0x64406430642064106400640063f063f063e063d063d063c063b063a063a0639,0x64e064d064d064d064c064c064b064a06490648064806470647064606460645,0x6560656065606550654065406530653065206510651065006500650064f064f,0x490048f048f048e048e048d048d048d048c048c048b048a0489048904890488,0xa800a8065c065b065a06590658065702c502c402c402c302c202c202c102c0,0x66a0669066806670666066506640663066206610660065f065e065d065d00a9,0x6790678067706760675067406730673067206710670066f066e066d066c066b,0x68706860685068406830682068206810680067f067e067d067c067b067a067a,0x69306920692069106900690068f068f068e068d068d068c068b068a06890688,0x69a069906990699069806980698069706960696069606960695069406940694,0x6a406a306a306a206a106a106a0069f069e069e069d069d069c069c069c069b,0x6ae06ad06ac06ab06ab06aa06aa06a906a806a806a706a706a606a606a506a4,0x6ba06b906b806b706b606b606b506b406b406b306b306b206b106b106b006af,0x6c706c606c506c406c306c306c206c106c006c006bf06be06bd06bc06bc06bb,0x6d506d406d306d206d106d006cf06ce06cd06cc06cb06ca06c906c806c706c7,0x6e306e306e206e106e006df06de06dd06dc06db06da06d906d806d706d606d6,0x6ef035506ee06ee06ed06ed06ec06eb06ea06e906e806e706e606e506e506e4,0x6f206f206f206f106f106f106f106f1051d051d051d051d051e051f052006f0,0x6f506f506f506f406f306f306f306f306f206f206f206f206f206f206f206f2,0x701070006ff06fe06fd06fc06fb06fb06fa06fa06f906f906f806f706f706f6,0x710070f070e070d070c070b070a070907080707070607050704070307020702,0x71f071e071d071c071b071b071a071907180717071607150714071307120711,0x72d072c072c072b072a0729072807270726072507240723072207210720071f,0x5610560055f055f073607350734073307330732073107310730072f072e072e,0x73b073a07390739073807380737056805670566056605650565056405630562,0x74507440744074307430743074207410740073f073f073e073e073d073d073c,0x577057705770576057505750575057405730572057205710571057005700570,0x3b303b203b203b103b103b003b003b0057a057a057905790578057805780577,0x1bd03be03bd03bc03bb03ba03b903b803b803b703b703b603b503b503b403b4,0x753075207510750074f074e074d074c074b074b074a074907480747074601be,0x582058105810580057f057e057d057c057b0758075707240756075507540753,0x76507640763076207610760075f075e075d075c075b075a0759058405830583,0x770076f076f076e076d076c076b076b076a076a076a07690769076807670766,0x776077607750774077407730773077307720772077207720772077107700770,0x77d077d077d077c077b077b077a077a07790779077807780777077707770776,0x789078807880787078707860786078507840783078207810780077f077f077e,0x79407940793079207910790078f078e078e078d078d078c078b078b078a078a,0x5c105c1079f079e079d079d079c079b079a079a079907980797079607960795]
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

def localPhase4 : Phase := ⟨64,32,576,24⟩
def refs4 : Array ℕ := #[0x7a807a707a707a607a507a407a307a307a207a107a006c306c406c506c606c7,0x7b507b507b407b307b207b107b107b007af07ae07ad07ad07ac07ab07aa07a9,0x7c007bf07be07be07bd07bd07bc07bc07bb07ba07ba07b907b907b807b707b6,0x7c707c707c707c707c607c607c607c607c507c407c407c307c307c207c107c1,0x7cc07cc07cc07cb07ca07ca07ca07ca07c907c807c807c807c807c807c807c8,0x7d907d807d807d707d707d607d507d407d307d207d107d007cf07ce07ce07cd,0x7e607e607e507e407e307e207e107e007df07de07de07dd07dc07dc07db07da,0x66b07f407f307f207f107f007ef07ee07ed07ed07ec07eb07ea07e907e807e7,0x80308020801080007ff07fe07fd07fc07fb07fa07f907f807f707f607f5066a,0x80e080e080d080d080c080b080b080a08090808080708070806080508040804,0x81a08190818081708160816081508150814081308130812081108100810080f,0x64e064d064d064d064c064c064b064a081e081d081d081c081c081b081b081a,0x4870487048704860485048504840484065206510651065006500650064f064f,0x82608250825082408240823082302bc02bb02bb08220821082008200820081f,0x82e082d082c082b082a08290828082700a0009f009f009e009d009d009c009b,0x61d083b083a083908380837083608350834083308320831083007e807e8082f,0x8490848084708460845084408430843084208410840083f083e083d083c061c,0x85608560855085408530852085208510850084f084e084d084c084b084a084a,0x862086108610860085f085f085e085e085d085c085c085b085a085908580857,0x86a086908690869086808680867086608650865086508650864086308630862,0x87308720872087108700870086f086f086e086e086d086d086c086b086b086a,0x87e087d087c087b087b087a087a087908780877087608760875087508740873,0x88908890888088708860886088508840884088308830882088108810880087f,0x5c105c205c305c405c505c508910890088f088f088e088d088c088b088b088a,0x89d089c089b089a0899089808970896089508940893079d079e089205c105c1,0x8ab08ab08aa08a908a808a708a608a508a408a308a208a108a0089f089e089e,0x8b808b708b608b608b508b508b408b308b208b108b008af08ae08ad08ad08ac,0x8bd08bd08bd08bd08bd08bd08bd08bd08bc08bc08bc08bc08bb08ba08b908b9,0x8c108c108c108c008bf08bf08bf08bf08be08be08be08be08be08bd08bd08bd,0x8ce08cd08cc08cb08ca08c908c808c808c708c708c608c508c408c308c308c2,0x8db01bd01bb08da08d908d808d708d608d508d408d308d208d108d008cf08cf,0x753075208e508e4074f074f08e308e208e108e008df08de08dd08dc074701be,0x72d072c072c072b072a07290728072707260725072408e808e708e607540753,0x8f408f308f208f208f108f008ef08ee08ee08ed08ec08ec08eb08ea08e9072e,0x73b073a07390739073807380737073708fa08f908f908f808f808f708f608f5,0x74507440744074307430743074207410740073f073f073e073e073d073d073c,0x577057705770576057505750575057405730572057205710571057005700570,0x1b101b001b001af01af01ae01ae01ae01ad057a057905790578057805780577,0x1bd01bc01bb01ba01b901b801b701b601b601b501b501b401b301b301b201b2,0x71f071e08fc08fb071b074e074d074c074b074b074a074907480747074601be,0x90809070907090609050904090309020901090008ff054c08fe08fd0720071f,0x9170916091509140913091209110910090f090e090d090c090b090a09090909,0x922092109210920091f091e091d091d091c091c091c091b091b091a09190918,0x928092809270927092709260926092609250925092509250924092309220922,0x93109300930092f092e092e092d092d092c092c092b092b092a092909290928,0x93d093c093c093b093b093a093a093909380937093609350934093309330932,0x94809480947094609450944094309420942094109410940093f093f093e093e,0x6c706c7095106c906ca06ca0950094f094e094e094d094c094b094a094a0949]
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

def localPhase5 : Phase := ⟨96,32,480,24⟩
def refs5 : Array ℕ := #[0x9560955095409530952000903840384038303820005054b0003000200010000,0x96509640963096209610960095f095e095d095c095b095a0959095809570957,0x270971097100240970096f096e096d096c096b096b096a0969096809670966,0x9740974002c002b002b002b002b002b09730973097309730029097209720027,0x3100310030002f002f002e002e002d002c002c002c09740974097409740974,0x97a097909780977097709760039003900370037003500350033097509750031,0x9850985098409830982004709810980097f097e097e097d097c097c097b097b,0x5900580057005600550054098c0052098b0051098a098909880987004d0986,0x99209910990098f098e032a03290329006003280327005d098d005b00590059,0x99d099d099c099b099a09990999099809980997099609960995099409930993,0x9ab09aa09aa09a909a809a709a609a509a409a309a209a109a0099f099f099e,0x9b409b309b309b209b20088008809b109b009af09af09ae09ae09ad09ad09ac,0x9bb09bb09bb09ba09b909b909b909b809b709b709b609b609b609b509b509b4,0x9c409c309c309c209c209c109c109c009bf09bf09be09be09bd09bd09bd09bc,0xa809d009cf09ce00a309cd09cc09cb09cb09ca09c909c809c709c609c509c5,0xb700b600b500b400b300b200b100b000af00ae00ad00ac09d300aa09d209d1,0xc600c500c400c300c200c100c000c000bf00be00bd00bc00bb00ba00b900b8,0xd309d400d200d100d000cf00cf00ce00cd00cc00cb00ca00c900c800c700c7,0x9dc09db09db09db09da09da09d909d909d809d809d809d709d700d509d609d5,0xe909e309e209e209e109e109e109e009df09df09df09de09de09dd09dd09dd,0x9ee09ed09ec09eb09ea09e909e909e809e709e609e609e509e509e409e400e9,0x9fd09fc09fb09fa09f909f809f709f609f509f409f309f209f109f009f009ef,0xa090a080a070a060a050a050a040a030a030a020a020a010a0009ff09fe09fe,0x11201110110010f010e044c0a110a100a0f0a0f0a0e0a0d0a0c0a0b0a0b0a0a,0xa180a1701200a160a150a140a13011b01190a12011701170115011401130112,0xa280a270a260a250a240a230a220a210a200a1f0a1e0a1d0a1c0a1b0a1a0a19,0x13e0a320a32013c0a310a300a2f0a2e0a2d0a2d01370a2c0a2c0a2b0a2a0a29,0x143014301430143014301430143014301420141014101410140013f013f013f,0x148014801480147014601460145014501440144014401440144014401440144,0xa3301540153015201510150014f014f014e014e014d014c014b014a014a0149,0xa3e01640a3d0a3c0a3b0a3a0a390a380a380a37015b0a360a3501580a340a34,0x1730172017101700a46016f0a450a44016c016c0a430a420a410a4001670a3f,0xa4b0a4a0a4a0a490a480a47017b017b017a022a022901770176017501740173,0xa560a550a540a540a530a520a520a510a510a500a4f0a4f0a4e0a4d0a4c0a4c,0xa620a610a600a600a5f0a5f0a5e0a5e0a5d0a5d0a5c0a5b0a5a0a590a580a57,0x1a601a501a501a401a401a301a301a20a670a660a660a650a650a640a630a63,0xa6d0a6d0a6d0a6c0a6c0a6b0a6b0a6b0a6a0a6a0a6a0a690a690a680a6801a6,0xa750a740a740a730a730a720a720a720a710a710a700a700a6f0a6f0a6f0a6e,0x1bc01bc0a7f0a7e01b80a7d0a7c0a7b0a7b0a7a0a7a0a790a780a770a760a76,0x1cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf0a80,0x1da01d901d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc,0x1e80a8501e601e60a8401e30a8301e10a8201e001de01de0a8101dc01db01db,0xa8f0a8e0a8e0a8d0a8c0a8b0a8a0a8a0a890a890a890a880a880a870a870a86,0x1fd01fd01fc01fc01fb01fb01fb01fa0a920a910a910a900a900a8f0a8f0a8f,0xa9b0a9b0a9a0a990a990a980a980a970a960a950a950a940a940a940a9301fd,0xaa40aa30aa3039703970aa20aa10aa10aa00aa00a9f0a9f0a9e0a9e0a9d0a9c,0xab00ab00aaf0aae0aad0aac0aab0aaa0aaa0aa90aa80aa70aa60aa60aa50aa5,0x548022202210ab90ab80ab70ab60ab60ab50ab40ab30ab20ab20ab1]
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

def localPhase6 : Phase := ⟨96,32,504,24⟩
def refs6 : Array ℕ := #[0xabe0abd0abc0abb0aba017d017c017c017a0179022902290227022602250224,0xacd0acc0acb0aca0ac90ac80ac70ac60ac50ac40ac30ac20ac10ac00abf0abf,0xada0ad90ad902460ad80ad70ad60ad50ad40ad30ad30ad20ad10ad00acf0ace,0xadc0adc024f024f024f0adb0adb0adb002f002f002f002f024c003100310ada,0xadd0add02530252025202510251025102500250024f0adc0adc0adc0adc0adc,0xae20ae10ae10ae00ae00adf025d0ade025a025a025802580256025602560254,0xaec0aec0aeb0aea0ae9026a0ae80ae702670ae60ae60ae50ae40ae40ae30ae3,0x27c027b027a0279027802770af302750af202740af10af00aef0aee02700aed,0xafb0afa0afa0af90af80af70af60af602830af5028002800af4027e027c027c,0xb070b070b060b050b040b030b030b020b010b000aff0aff0afe0afd0afc0afc,0xb140b130b130b120b110b100b0f0b0e0b0d0b0d0b0c0b0b0b0a0b090b090b08,0xb1d0b1c0b1c0b1b0b1b02ad02ad0b1a0b190b180b180b170b170b160b160b15,0xb240b240b240b230b220b220b220b210b200b200b1f0b1f0b1f0b1e0b1e0b1d,0xb2d0b2c0b2c0b2b0b2b0b2a0b2a0b2a0b290b280b270b270b260b260b260b25,0x2cc0b3a0b390b3802c80b370b360b350b340b330b320b310b300b2f0b2e0b2e,0xb802da02d902d802d702d602d502d402d302d202d102d00b3d02ce0b3c0b3b,0xc600c500c400c300c200c100c000c000bf00be00bd00bc00bb00ba00b900b8,0x2e70b3e02e602e502e402e302e302e202e102e002df02de02dd02dc02db02db,0xb470b460b460b460b450b450b440b440b430b420b420b410b4102e90b400b3f,0x2fe0b4f0b4e0b4e0b4d0b4d0b4d0b4c0b4b0b4a0b4a0b490b490b480b480b48,0xb5a0b590b580b570b560b550b550b540b530b520b520b510b510b500b5002fe,0xb080b680b670b660b650b640b630b620b610b600b5f0b5e0b5d0b5c0b5c0b5b,0xb730b730b720b710b700b700b6f0b6e0b6e0b6d0b6d0b6c0b6b0b6a0b690b69,0x323027b027a0322032102780b7b0b7a0b790b790b780b770b760b750b750b74,0xb800b7f032e0b7e0b7d00620b7c00610060005f032703270325032403230323,0xb8f0b8e0b8d0b8c0b8b0b8a0b8a0b890b880b870b860b850b840b830b820b81,0x34c0b990b99034a0b980b970b960b950b940b9403450b930b930b920b910b90,0x34e034e034e034d034d034d034d034d0146014601460146014701480b9a0b9a,0x3520352035203510350035003500350034f034e034e034e034e034e034e034e,0xb9b035d035c035b035a03590358035803570357035603560355035403540353,0xba6036e0ba50ba40ba3036a0ba20ba10ba10ba003650b9f0b9e03620b9d0b9c,0x37d037c037b037a0bae03790bad0bac037603760bab0baa0ba90ba803710ba7,0xbb30bb20bb20bb10bb00baf0008000803830006000500050380037f037e037d,0xaa50bbe0bbd0bbc0bbb0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb40bb4,0xbc90bc80bc70bc70bc60bc60bc50bc50bc40bc40bc30bc20bc10bc00bbf0aa4,0x3ac03ab03ab03aa03aa03a903a903a80bce0bcd0bcd0bcc0bcc0bcb0bca0bca,0xa6d0a6d0a6d0bd30bd30bd20bd20bd20bd10bd10bd10bd00bd00bcf0bcf03ac,0xbd70bd60bd60bd50bd50bd40bd40a720a710a710a700a700a6f0a6f0a6f0a6e,0x3be03be0be10be003ba0bdf0bde0bdd0bdd0bdc0bdc0bdb0bda0bd90bd80bd8,0x1cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf0be2,0x1da01d901d901d801d701d601d501d401d301d201d101d001cf01ce01cd01cc,0x5900a8501e601e60a8401e30a8301e10a8201e001de01de0a8101dc01db01db,0xbec0beb0beb0bea0be90be80be70be70be60be60be60be50be50be40be40be3,0x1fd01fd01fc01fc01fb01fb01fb01fa0a920a920a920bed0bed0bec0bec0bec,0xbf50bf50bf40bf30bf30bf20bf20bf10bf00bef0bef0bee0bee0a940a9301fd,0xbfe0bfd0bfd019101910bfc0bfb0bfb0bfa0bfa0bf90bf90bf80bf80bf70bf6,0xc0a0c0a0c090c080c070c060c050c040c040c030c020c010c000c000bff0bff,0x22402240c1403f503f40c130c120c110c100c100c0f0c0e0c0d0c0c0c0c0c0b]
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

def localPhase7 : Phase := ⟨96,32,528,24⟩
def refs7 : Array ℕ := #[0xc1c0c1b0c1a0c190c1804000c170c170c160c1503fc03fc03fa03f903f803f7,0xc2b0c2a0c290c280c270c260c250c240c230c220c210c200c1f0c1e0c1d0c1d,0x41e0c380c370c360c350c340c330c3209760c310c310c300c2f0c2e0c2d0c2c,0xc390c39042204220422042204220422025202520252025204200add0add041e,0x4270427042604250c3b0424042404240423042304230c3a0c3a0c3a0c3a0c39,0xc410c400c3f0c3e0c3e0c3d042f042f042d042d042b0c3c0429042904290427,0xc4b0c4b0c4a0c490c48043d0c470c46043a0c450c450c440c430c430c420c42,0x11201110110044d044c044b0c5204490c5104470c500c4f0c4e0c4d04430c4c,0xc5b0c5a0c5a0c590c580c570c560c5504550c54045204520c530450044e044e,0xc680c680c670c660c650c640c640c630c620c610c600c600c5f0c5e0c5d0c5c,0xc740c730c730c720c710c700c6f0c6e0c6d0c6d0c6c0c6b0c6a0c690c6909fd,0x4830c7d0c7d0c7c0c7c0c7b0c7b0c7a0c790c780c780c770c770c760c760c75,0xc840c840c840c830c820c820c820c810c800c800c7f0c7f0c7f0c7e0c7e0483,0xc8c0c8b0c8b0c8a0c8a0c890c890c890c880c880c870c870c860c860c860c85,0x2cc0b3a0b390b3802c80b370b360b350b350c920c910c900c8f0c8e0c8d0c8d,0xb700b600b500b400b300b200b100b002d302d202d102d00b3d02ce0b3c0b3b,0x4a604a504a404a304a204a104a0049f049e049d049c049b049a049904980497,0x4b40c9304b204b104b004af04af04ae04ad04ac04ab04aa04a904a804a704a7,0xc9c0c9b0c9b0c9b0c9a0c9a0c990c990c980c970c970c960c9604b60c950c94,0x4cb0ca40ca30ca30ca20ca20ca20ca10ca00c9f0c9f0c9e0c9e0c9d0c9d0c9d,0xcae0cae0cad0cac0cab0caa0caa0ca90ca80ca70ca70ca60ca60ca50ca504cb,0xcbd0cbc0cbb0cba0cb90cb80cb70cb60cb50cb40cb30cb20cb10cb00cb00caf,0xcc90cc90cc80cc70cc60cc60cc50cc40cc40cc30cc30cc20cc10cc00cbf0cbe,0x4f104f004ef04ee04ed0cd20cd10cd00ccf0ccf0cce0ccd0ccc0ccb0ccb0cca,0xcd90cd804fe0cd70cd60cd50cd404f904f70cd304f504f504f304f204f104f1,0xce90ce80ce70ce60ce50ce40ce30ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda,0x3530cf00cf00519014d0cef014e0cee0150015005140ced0ced0cec0ceb0cea,0x51b051b051b051b051b034f034f034f03500350035003500351035203520352,0x51f051f051f051e051d051d051d051c051b051b051b051b051b051b051b051b,0xcf1052b052a0529052805270526052605250525052405230522052105210520,0xcfb053b0cfa0cf90cf805370cf70cf60cf60cf505320cf40cf3052f0cf20cf2,0x549054805470ab905460d020d01054305430d000cff0cfe0cfd053e0cfc,0xd080d070d070d060d050d04054f054f054e0d030723054b054a000200010000,0xd130d120d110bbd0d100d0f0d0f0d0e0d0e0d0d0d0c0d0c0d0b0d0a0d090d09,0xd1f0d1e0d1d0d1d0d1c0d1c0d1b0d1b0d1a0d1a0d190d180d170d160d150d14,0x3ac03ab03ab03aa03aa03a903a903a80bce0bcd0bcd0d220d220d210d200d20,0xd280d280d280d270d270d260d260d260d250d250d250d240d240d230d2303ac,0xbd70bd60bd60bd50bd50bd40bd40bd40d2c0d2c0d2b0d2b0d2a0d2a0d2a0d29,0x3be03be0be10be003ba0bdf0bde0bdd0bdd0bdc0bdc0bdb0bda0bd90bd80bd8,0x1cc01cb01ca01c901c801c701c601c501c401c401c301c201c101c001bf0be2,0x582058105810580057f057e057d057c057b01d201d101d001cf01ce01cd01cc,0x5900d31058e058e0d30058b0d2f05890d2e0588058605860d2d058405830583,0xd350d340d340d330d320be80be70be70be60be60be60be50be50be40be40be3,0x3d003d003cf03cf03ce03ce03ce05990d370d370d370d360d360d350d350d35,0xd400d400d3f0d3e0d3e0d3d0d3d0d3c0d3b0d3a0d3a0d390d390bee0d3803d0,0xa570d4a0d4a0d490d490d480d470d470d460d460d450d440d430d430d420d41,0xd550d550d540d530d520d510d500d4f0d4f0d4e0d4d0d4c0d4b0d4b0a560a56,0x3f70173017105bf05be0a460d5d0d5c0d5b0d5b0d5a0d590d580d570d570d56]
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

def localPhase8 : Phase := ⟨96,32,552,24⟩
def refs8 : Array ℕ := #[0xd650d640d630d620d6105ca0d600d600d5f0d5e05c605c605c405c305c205c1,0xd740d730d720d710d700d6f0d6e0d6d0d6c0d6b0d6a0d690d680d670d660d66,0x5e90d800d8005e60d7f0d7e0d7d0d7c0d7b0d7a0d7a0d790d780d770d760d75,0xd830d8305ef05ee05ee05ee05ee05ee04250425042504250d820d810d8105e9,0x5f50d8405f305f205f205f105f105f105f005f005ef0d830d830d830d830d83,0xd880d870d870d860d860d8505fd05fd05fb05fb05f905f905f705f705f705f5,0xd930d930d920d910d90060a0d8f0d8e0d8d0d8c0d8c0d8b0d8a0d8a0d890d89,0x61c061b061a0619061806170d9a06150d9906140d980d970d960d9506100d94,0xda30da20da20da10da00d9f0d9e0d9d06240d9c062106210d9b061f061d061d,0xdb00db00daf0dae0dad0dac0dac0dab0daa0da90da80da80da70da60da50da4,0xdbe0dbd0dbd0dbc0dbb0dba0db90db80db70db60db50db40db30db20db20db1,0x6520651065106500650064f064f064e0dc30dc20dc20dc10dc10dc00dc00dbf,0xdca0dca0dca0dc90dc80dc80dc80dc70dc60dc60dc50dc50dc50dc40dc40652,0xc8c0c8b0c8b0c8a0c8a0c890c890c890c880c880c870c870c860c860c860c85,0xa80dd00dcf0dce06590dcd0dcc0dcb0b340b330b320b310b300b2f0b2e0b2e,0x66a0669066806670666066506640663066206610660065f0dd2065d0dd109d1,0x6790678067706760675067406730673067206710670066f066e066d066c066b,0x6870dd30685068406830682068206810680067f067e067d067c067b067a067a,0xddc0ddb0ddb0ddb0dda0dda0dd90dd90dd80dd70dd70dd60dd606890dd50dd4,0xde30de30de20de20de10de10de10de00ddf0ddf0ddf0dde0dde0ddd0ddd0ddd,0xded0ded0dec0deb0dea0de90de90de80de70de60de60de50de50de40de4069e,0xdfd0dfc0dfb0dfa0df90df80df70df60df50df40df30df20df10df00def0dee,0xe090e080e070e060e050e050e040e030e030e020e020e010e000dff0dfe0dfe,0x6c706c606c506c406c307a007a107a20e0f0e0f0e0e0e0d0e0c0e0b0e0b0e0a,0xe160e1506d40e140e130e120e1106cf06cd0e1006cb06cb06c906c806c706c7,0xe240e230a350e220e210e200e200e1f0e1e0e1d0e1c0e1b0e1a0e190e180e17,0x6f00e2b0e2b035503560e2a03570e290359035906ea0e280e280e270e260e25,0x6f206f206f206f106f106f106f106f1051d051d051d051d051e051f051f0e2c,0x6f506f506f506f406f306f306f306f306f206f206f206f206f206f206f206f2,0xe2d070006ff06fe06fd06fc06fb06fb06fa06fa06f906f906f806f706f706f6,0xe3707100e360e350e34070c0e330e320e320e3107070e300e2f07040e2e0e2e,0x71f071e071d071c0e3f071b0e3e0e3d071807180e3c0e3b0e3a0e3907130e38,0xe450e440e440e430e420e410727072707260e4008e80723072207210720071f,0xd130d120d110d110e4d0e4c0e4c0e4b0e4b0e4a0e490e490e480e470e460e46,0xe520e510e500e500e4f0e4f0e4e0d1b0d1a0d1a0d190d180d170d160d150d14,0x57305720572057105710570057007450e570e560e560e550e550e540e530e53,0xd280d280d280d270d270d260d260d260d250d250d250d240d240d230d230573,0xbd70bd60bd60bd50bd50bd40bd40bd40d2c0d2c0d2b0d2b0d2a0d2a0d2a0d29,0x1bc03be0be10be003ba0bdf0bde0bdd0bdd0bdc0bdc0bdb0bda0bd90bd80bd8,0x753075207510750074f074e074d074c074b074b074a07490748074707460a80,0x582058105810580057f057e057d057c057b0758075707240756075507540753,0x7640e5c076207620e5b075f0e5a075d0e59075c075a075a0e58058405830583,0xe660e650e650e640e630e620e610e610e600e600e600e5f0e5f0e5e0e5e0e5d,0x77907790778059b059a059a059a0e690e680e680e680e670e670e660e660e66,0xe730e730e720e710e700e6f0e6f0e6e0e6d0e6c0e6c0e6b0e6b0e6b0e6a0779,0xe7d0e7c0e7c0e7b0e7b0e7a0e790e790e780e780e770e770e760e760e750e74,0xe890e890e880e870e860e850e840e830e830e820e810e800e7f0e7f0e7e0e7e,0x5c105c10892079e079d089308940e900e8f0e8f0e8e0e8d0e8c0e8b0e8b0e8a]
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

def localPhase9 : Phase := ⟨96,32,576,24⟩
def refs9 : Array ℕ := #[0xe980e970e960e950e9407a40e930e930e920e9107a007a006c406c506c606c7,0xea80ea70ea60ea50ea40ea30ea20ea10ea00e9f0e9e0e9d0e9c0e9b0e9a0e99,0x7c20eb50eb40eb30eb20eb10eb00eaf0c3d0eae0eae0ead0eac0eab0eaa0ea9,0xeb70eb707c707c707c707c707c707c70eb605f205f205f207c40d840d8407c2,0xeb90eb907cc07cb07cb07ca07ca07ca07c907c807c80eb80eb80eb80eb80eb8,0xebe0ebd0ebd0ebc0ebc0ebb07d60eba07d307d307d107d107cf07cf07cf07cd,0xeca0eca0ec90ec80ec707e30ec60ec50ec40ec30ec30ec20ec10ec10ec00ebf,0x66b07f407f307f207f107f00ed107ee0ed007ed0ecf0ece0ecd0ecc07e90ecb,0xeda0ed90ed90ed80ed70ed60ed50ed407fb0ed307f807f80ed207f6066a066a,0xee60ee60ee50ee40ee30ee20ee20ee10ee00edf0ede0ede0edd0edc0edb0edb,0xef30ef20ef20ef10ef00eef0eee0eed0eec0eec0eeb0eea0ee90ee80ee80ee7,0x6520651065106500650064f064f064e0ef70ef60ef60ef50ef50ef40ef40ef3,0xc840c840c840c830c820c820c820c810dc60dc60dc50dc50dc50dc40dc40652,0xefe0efd0efd0efc0efc0efb0efb0b2a0b290b290efa0efa0ef90ef90ef90ef8,0x82e0f040f030f0208290f010f000eff09cb09ca09c909c809c709c609c509c5,0x61d083b083a0839083808370836083508340833083208310f0707e80f060f05,0x8490848084708460845084408430843084208410840083f083e083d083c061c,0x8560f080855085408530852085208510850084f084e084d084c084b084a084a,0xf100f0f0f0f0f0f0f0e0f0e0f0d0f0d0f0c0f0c0f0c0f0b0f0b08580f0a0f09,0xf170f170f160f16086b086b0f150f140f130f130f130f120f120f110f110f10,0xf210f210f200f1f0f1e0f1d0f1d0f1c0f1b0f1a0f1a0f190f190f180f180f17,0xf300f2f0f2e0f2d0f2c0f2b0f2a0f290f280f270f260f250f240f230f230f22,0xf3b0f3b0f3a0f390f380f380f370f360f360f350f350f340f330f320f310f31,0x5c105c205c305c405c505c605c705c80f410f410f400f3f0f3e0f3d0f3d0f3c,0xf470a40089c0f460f450f440f43089708950f4208930893079e089205c105c1,0xf530f520b9e0f510f500f4f0f4f0f4e0f4d0f4c0a3b0f4b0f4a0f490a3e0f48,0x8b90f5a0f5a08b705240f5905250f580527052708b20f570f570f560f550f54,0x8bd08bd08bd08bd08bd08bd08bd08bd08bc08bc08bc08bc08bb08ba08ba08ba,0x8c108c108c108c008bf08bf08bf08bf08be08be08be08be08be08bd08bd08bd,0xf5b08cd08cc08cb08ca08c908c808c808c708c708c608c508c408c308c308c2,0xf6508db0f640f630f6208d90f610f600f600f5f08d40f5e0f5d08d10f5c0f5c,0x753075208e508e40f6d074f0f6c0f6b08e108e10f6a0f690f680f6708dc0f66,0xe450e440e440e430e420e410727072707260e4008e808e808e708e607540753,0xf780f770f760f760f750f740f740f730f730f720f710f710f700f6f0f6e0e46,0xe520e510e500e500e4f0e4f0e4e0e4e0f7f0f7f0f7e0f7d0f7c0f7b0f7a0f79,0x57305720572057105710570057007450e570e560e560e550e550e540e530e53,0xd280d280d280d270d270d260d260d260d250d250d250d240d240d230d230573,0xa750a740a740a730a730a720a720a720a710d2c0d2b0d2b0d2a0d2a0d2a0d29,0x1bc01bc0a7f0a7e01b80a7d0a7c0a7b0a7b0a7a0a7a0a790a780a770a760a76,0x71f071e08fc08fb071b074e074d074c074b074b074a07490748074707460a80,0x90809070907090609050904090309020901090008ff054c08fe08fd0720071f,0x9160f84091409140f8309110f82090f0f81090e090c090c0f80090a09090909,0xf8e0f8d0f8d0f8c0f8b0f8a0f890f890f880f880f880f870f870f860f860f85,0xf930f930f920f9209290929092909280f910f910f910f900f8f0f8e0f8e0f8e,0xf9e0f9d0f9c0f9b0f9b0f9a0f9a0f990f980f970f970f960f960f950f940f93,0xfa80fa70fa70fa60fa60fa50fa40fa40fa30fa30fa20fa20fa10fa10fa00f9f,0xfb40fb40fb30fb20fb10fb00faf0fae0fae0fad0fac0fab0faa0faa0fa90fa9,0x6c706c706c806c906ca06cb06cc0fbb0fba0fba0fb90fb80fb70fb60fb60fb5]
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

def localPhase10 : Phase := ⟨64,32,600,24⟩
def refs10 : Array ℕ := #[0xfc10fc00fc00fbf0fbe0fbd0fbc0fbc0cd00cd10cd204ed04ee04ef04f004f1,0xfcf0fce0fcd0fcc0fcb0fca0fca0fc90fc80fc70fc60fc60fc50fc40fc30fc2,0xfda0fd90fd80fd80fd70fd70fd60fd60fd50fd40fd40fd30fd30fd20fd10fd0,0xfe00fe00fe00fe00fdf0fdf0fdf0fdf0fde0fde0fde0fdd0fdd0fdc0fdb0fdb,0xfe50fe50fe50fe40fe30fe30fe30fe20fe10fe10fe10fe10fe10fe10fe10fe0,0xff20ff10ff10ff00ff00fef0fee0fed0fec0feb0fea0fe90fe80fe70fe70fe6,0xffd0ffd0ffc0ffb0ffa0ff90ff800a00eff0ff70ff70ff60ff50ff50ff40ff3,0x497100b100a10091008100710061005100410031002100110000fff065d0ffe,0x10191018101710161015101410131013101210111010100f100e100d100c00b7,0x1023102310221022102110201020101f101f101e101d101d101c101b101a101a,0x81a08190818081708160816081508150814081308130812081108100810080f,0x47f102710271027102610261025102406490648064806470647064606460645,0x2b502b502b502b402b302b302b202b210280c7d0c7d0c7c0c7c0c7c0c7b0480,0x1030102f102f102e102e0096009600960095102d102c102b102a102a102a1029,0x103d103c103b103a103910381037103607e01035103510341033103310321031,0x44e104a1049104810471046104510441043104210411040103f060f060f103e,0x1059105810571056105510541053105210511050104f104e104d104c104b0112,0x106610661065106410631062106210611060105f105e105d105c105b105a105a,0x1072107110711070013a106f106e106e106d106c106c106b106a106910681067,0x1078107710771077107610761076107510741074107410741073107210721072,0x1080107f107f107e107d107d107c107c107b107b107a107a1079107910791078,0x108a108910881087108710861086108510841084108310831082108210811080,0x10941094109310921091109110900fae0fae108f108f108e108d108d108c108b,0x3f703f803f903fa03fb03fb109c109b109a109a109910981097109610961095,0x10a510a410a310a210a110a0109f109e109d0d5d0a4605be05bf0171017303f7,0x10b310b310b210b110b010af10ae10ad10ac10ab10aa10a910a810a710a610a6,0x10c008c410bf10bf10be10bd10bc10bb10ba10b910b810b710b610b510b510b4,0x10c110c110c108be08be08be08be08be08bf08bf08bf08bf08c008c108c208c2,0x10c410c410c410c310c210c210c210c210c110c110c110c110c110c110c110c1,0x10d010cf10ce10cd10cc10cb10ca10ca10c910c910c808c610c710c610c610c5,0x8db01bd01bb01ba01b901b80a7c0a7b10d50a7a10d410d30a7710d210d110d1,0x1cc01cb10d810d701c801c810d608e208e108e008df08de08dd08dc074701be,0x10e410e310e310e210e110e010df10de10dd10dc01d010db10da10d901cd01cc,0x8f408f308f208f208f108f008ef08ee08ee08ed08ec08ec08eb08ea08e908e9,0x73b073a07390739073807380737073708fa08f908f908f808f808f708f608f5,0x3a807440744074307430743074207410740073f073f073e073e073d073d073c,0x1aa01aa01aa03af03ae03ae03ae03ad03ac03ab03ab03aa03aa03a903a903a9,0x1b101b001b001af01af01ae01ae01ae01ad01ad01ac01ac01ab01ab01ab01aa,0x70f10e7070e08da08d908d80f610f600f600f5f0f5f10e610e501b301b201b2,0x54910f110f0054610ef10ee10ed10ec10ec10eb10ea10e9071210e80711,0x10fe10fd10fd10fc10fb10fa10f910f810f710f610f510f410f310f200010000,0x110d110c110b110a110911081107110611051104110311021101110010ff10ff,0x1116002300231115096f111411131113111211121112111111111110110f110e,0x111c111c111b111b111b111a111a111a11191118111811181118111711161116,0x1124112411241123112211221121112111201120111f111e111d111d111d111c,0x1130112f112f112e112e112d112d112c112b112a112911281127112611261125,0x113b113b113a11391138113711360f360f361135113411331132113211311131,0x4f104f1114404f304f404f411431142114111411140113f113e113d113d113c]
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

def localPhase11 : Phase := ⟨64,32,624,24⟩
def refs11 : Array ℕ := #[0x114a11491149114811471146114511450b7a0b7b027803210322027a027b0323,0x1157115711561155115411531153115211511150114f114f114e114d114c114b,0x116311621161116111601160115f115e115d115c115c115b115b115a11591158,0x116a116a116a116a116911691169116911681168116811671167116611651164,0x116f116f116f116e116d116d116d116c116b116b116b116b116b116b116b116a,0x117c117b117b117a117a11791178117711761175117411731172117111711170,0x118711871186118511841183118202c50dcb118111811180117f117f117e117d,0xb802da11921191119002d7118f118e118d118d118c118b118a118902ce1188,0x101910181017101610151014101310131197119600bc11951194119300b900b8,0x80e080e080d080d080c080b080b080a101f101e101d101d101c101b101a101a,0x47611a111a0119f119e119e119d063f063e119c119c119b119a119911991198,0x2ac11a511a511a511a411a411a311a2047a0479047904780478047704770476,0x9000900090008f008e008e008d008d11a60b1c0b1c0b1b0b1b0b1b02ad02ad,0x115811af11af11ae11ae11ad11ad11ad11ac11ab11aa11a911a811a811a811a7,0x11bb11bb11ba11b911b811b711b611b5060711b411b411b311b211b211b111b0,0x27c11c811c711c611c511c411c311c211c111c011bf11be11bd0442044211bc,0x11d611d511d411d311d211d111d011d011cf11ce11cd11cc11cb11ca11c9027c,0x11e311e311e211e111e011df11df11de11dd11dc11db11da11d911d811d711d7,0x11ef11ee11ee11ed11ec11ec11eb11eb11ea11e911e911e811e711e611e511e4,0x11f711f611f611f611f511f511f411f311f211f211f211f211f111f011f011f0,0x120011ff11ff11fe11fd11fd11fc11fc11fb11fb11fa11f911f811f811f811f7,0x120a120912081207120712061206120512041204120312031202120212011200,0x12141214121312121211121112100e830e83120f120f120e120d120d120c120b,0x22402250226022702280228121c121b121a121a121912181217121612161215,0x122512241223122212211220121f121e121d0c120c1303f403f50c1402240224,0x12331233123212311230122f122e122d122c122b122a12291228122712261226,0x123f10c7123e123e123d123d123c123b123a1239123812371236123512351234,0x12401240124010c110c110c110c110c110c210c210c210c210c310c410c510c5,0x1243124312431242124112411241124112401240124012401240124012401240,0x10d010cf10ce10cd10cc10cb10ca10ca10c910c910c810c81246124512451244,0x124c03bf03bd03bc03bb03ba0bde0bdd124b0bdc124a12490bd91248124710d1,0x1cc01cb10d810d701c801c810d61253125212511250124f124e124d01c003c0,0x10e410e310e310e210e110e010df10de10dd10dc01d010db10da10d901cd01cc,0x8f408f308f208f208f108f008ef08ee08ee08ed08ec08ec08eb08ea08e908e9,0x56c056b056a056a0569056905680568056708f908f908f808f808f708f608f5,0x3a803a703a703a603a603a603a503a403a303a203a2056f056f056e056e056d,0x12541254125401a901a803ae03ae03ad03ac03ab03ab03aa03aa03a903a903a9,0x125b125a125a1259125912581258125812571257125612561255125512551254,0x12611260125f070d070c070b0e330e320e320e310e31125e125d10e5125c125c,0x37d037c126e126d126c126b126a126912681268126712661265126412631262,0x127a127912791278127712761275127412731272127101781270126f037e037d,0x1289128812871286128512841283128212811280127f127e127d127c127b127b,0x129302450245129212911290128f128f128e128e128e128d128d128c128b128a,0x1299129912981298129812971297129612951295129512951295129412931293,0x12a212a212a112a0129f129f129e129e129d129d129c129c129b129a129a1299,0x12ae12ad12ad12ac12ac12ab12ab12aa12a912a812a712a612a512a412a412a3,0x12b812b812b712b606b612b512b40e030e0312b312b312b212b112b112b012af,0x323032312c103250326032612c012bf12be12be12bd12bc12bb12ba12ba12b9]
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

def localPhase12 : Phase := ⟨96,32,600,24⟩
def refs12 : Array ℕ := #[0x12c80aee12c712c612c50fbd12c412c412c312c20cd20cd204ee04ef04f004f1,0x12d712d612d512d412d312d212d112d012cf12ce12cd12cc12cb12ca12c912c9,0xfdc12e312e30fd912e212e112e012df12de12dd12dd12dc12db12da12d912d8,0x12e412e40fe00fe00fe00fe00fe00fe007cb07cb07cb07cb0fde0eb90eb90fdc,0x12e612e60fe50fe40fe40fe30fe30fe20fe10fe10fe112e512e512e512e512e4,0x12eb12ea12ea12e912e912e80fef12e70fec0fec0fea0fea0fe80fe80fe80fe6,0x12f612f612f512f412f30ffa12f200a112f112f012f012ef12ee12ee12ed12ec,0x497100b100a10091008100712fd100512fc100312fb12fa12f912f80fff12f7,0x13051304130413031302130113001300101212ff100f100f12fe100d00b700b7,0x13101310130f130e130d130c130c130b130b130a130913091308130713061306,0xef30ef20ef20ef10ef00eef0eee0eed0eec0eec0eeb0eea0ee90ee80ee80ee7,0x483048204820481048104800480047f0dc30dc20dc20dc10dc10dc00dc00dbf,0xb240b240b240b230b220b220b220b2113141313131213121312131113110483,0x131b131a131a1319131909c009c009c009bf1318131713171316131613161315,0x103d13271326132510381324132307df132213211320131f131e131d131c131c,0x44e104a1049104810471046104510441043104210411040132a060f13291328,0x1059105810571056105510541053105210511050104f104e104d104c104b0112,0x1066132b1065106410631062106210611060105f105e105d105c105b105a105a,0x13351334133413341333133213311331133013301330132f132f132e132d132c,0x107b133c133b133b133a133a133a133913381338133813371336133513351335,0x134613461345134413431342134213411340133f133f133e133e133d133d107b,0x1356135513541353135213511350134f134e134d134c134b134a134913481347,0x13601360135f135e135d135d135c09420942135b135b135a1359135813571357,0x3f703f803f903fa03fb03fc03fd03fe13661366136513641363136213621361,0x136b0ba810a4136a136913681367109f109d0a450a460a4605bf0171017303f7,0x13791378137713761375137413741373137213711370136f136e136d0ba6136c,0x8c208c308c308c408c5137f06fa137e06fc06fc10ba137d137d137c137b137a,0x10c110c110c108be08be08be08be08be08bf08bf08bf08bf08c008c108c108c1,0x10c410c410c410c310c210c210c210c210c110c110c110c110c110c110c110c1,0x138010cf10ce10cd10cc10cb10ca10ca10c910c910c808c610c710c610c610c5,0xf6508db0f641383138201b901b701b601b601b50a7a0a790a780a7713811381,0x1cc01cb10d810d7138501c813840f6b08e108e10f6a0f690f680f6708dc0f66,0x138b138a138a13891388138710de10de10dd138610db10db10da10d901cd01cc,0xf780f770f760f760f750f740f740f730f730f720f710f710f700f6f0f6e0f6e,0xe520e510e500e500e4f0e4f0e4e0e4e0f7f0f7f0f7e0f7d0f7c0f7b0f7a0f79,0x3ac05720572057105710570057007450e570e560e560e550e550e540e530e53,0xa6d0a6d0a6d0bd30bd30bd20bd20bd20bd10bd10bd10bd00bd00bcf0bcf03ac,0xa750a740a740a730a730a720a720a720a710a710a700a700a6f0a6f0a6f0a6e,0x10e710e7138e138d08d8138c08d708d608d608d408d40f5e0f5d0a770a760a76,0x54910f110f0054610ef10ee10ed10ec10ec10eb10ea10e9071210e8138f,0x10fe10fd10fd10fc10fb10fa10f910f810f710f610f510f410f310f200010000,0x110c1394110a110a139311071392110513911104110211021390110010ff10ff,0x139d139c139c139b139a13991398139813971397139713961396096809681395,0x13a113a1111e111e111d111d111d111c13a0139f139f139e139e139d139d139d,0x13aa13aa13a913a813a813a713a713a613a513a413a413a313a313a313a213a1,0x13b413b313b313b213b213b113b013b013af13af13ae13ae13ad13ad13ac13ab,0x13be13be13bd13bc13bb13ba08850884088413b913b813b713b613b613b513b5,0x4f104f104f204f304f404f504f613c513c413c413c313c213c113c013c013bf]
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

def localPhase13 : Phase := ⟨96,32,624,24⟩
def refs13 : Array ℕ := #[0x13cc13cb13ca13c913c8114613c713c713c60af3027802780322027a027b0323,0x13da13d913d813d713d613d513d411b513d313d213d113d013cf13ce13cd13cd,0x13e713e613e6116213e513e413e313e213e113e013e013df13de13dd13dc13db,0x13e813e8116a116a116a116a116a116a0fe40fe40fe40fe4116812e612e613e7,0x13ea13ea116f116e116e116d116d116c116b116b116b13e913e913e913e913e8,0x13ef13ee13ee13ed13ed13ec117913eb11761176117411741172117211721170,0x13fa13fa13f913f813f7118413f613f513f413f313f313f213f113f113f013f0,0xb802da11921191119002d71401118e1400118d13ff13fe13fd13fc118913fb,0x1305130413041303130213011300130011971403119511951402119300b800b8,0xee60ee60ee50ee40ee30ee20ee20ee1130b130a130913091308130713061306,0xc75140d140d140c140b140a14090db80db70db7140814071406140514051404,0xb1d02b002b002af02af02ae02ae140e0c790c780c780c770c770c760c760c75,0x9bb09bb09bb09ba09b909b909b909b814121411141014101410140f140f0b1d,0x141b141a141a1419141914181418141814171416141514151414141414141413,0x11bb14271426142511b7142414230606142214211420141f141e141d141c141c,0x27c11c811c711c611c511c411c311c211c111c011bf11be142a044214291428,0x11d611d511d411d311d211d111d011d011cf11ce11cd11cc11cb11ca11c9027c,0x11e3142b11e211e111e011df11df11de11dd11dc11db11da11d911d811d711d7,0x143314321432143214311431143014300345142f142f142e142e11e5142d142c,0x1439143911f911f911f811f81438143714361436143614351435143414341434,0x14441443144214411440143f143f143e143d143c143c143b143b143a143a1439,0x1453145214511450144f144e144d144c144b144a144914481447144614461445,0x145d145d145c145b145a145a1459078e078e1458145814571456145514541454,0x22402250226022702280229022a022b14631463146214611460145f145f145e,0x14690cfd12241468146714661465121f121d14640c130c1303f50c1402240224,0x147314720e2f125d125e147114711470146f146e0e34146d146c146b0cfb146a,0x10c510c610c610c708c6147908c7147808c908c9123a14771477147614751474,0x12401240124010c110c110c110c110c110c210c210c210c210c310c410c410c4,0x1243124312431242124112411241124112401240124012401240124012401240,0x138010cf10ce10cd10cc10cb10ca10ca10c910c910c810c81246124512451244,0x147e124c147d147c147b03bb03b903b803b803b70bdc0bdb0bda0bd9147a1381,0x1cc01cb10d810d7138501c813841484125212521483148214811480124d147f,0x138b138a138a13891388138710de10de10dd138610db10db10da10d901cd01cc,0xf780f770f760f760f750f740f740f730f730f720f710f710f700f6f0f6e0f6e,0xd1f0d1e0d1d0d1d0d1c0d1c0d1b0d1b0d1a0f7f0f7e0f7d0f7c0f7b0f7a0f79,0x3ac03ab03ab03aa03aa03a903a903a80bce0bcd0bcd0d220d220d210d200d20,0x1485148514850a6c0a6c0bd20bd20bd20bd10bd10bd10bd00bd00bcf0bcf03ac,0x148c148b148b148a148a12381238123814891489148814881487148714871486,0x126012601490148f070b148e070a07090709070707070e300e2f08d1148d148d,0x37d037c126e126d126c126b126a126912681268126712661265126412631491,0x127a127912791278127712761275127412731272127101781270126f037e037d,0x1497149612861286149512831494128114931280127e127e1492127c127b127b,0x149f149e149e149d149c149b149a149a1499149914990ad20ad20ad00ad01498,0x14a414a414a314a3129a129a129a14a214a114a114a114a014a0149f149f149f,0x14ae14ae14ad14ac14ac14ab14ab14aa14a914a814a814a714a714a614a514a4,0x14b814b714b714b614b614b514b414b414b314b314b214b214b114b114b014af,0x14c214c214c114c014bf14be06b506b406b414bd14bc0e0114bb14bb14ba14b9,0x32303230324032503260327032814c914c814c814c714c614c514c414c414c3]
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

def localPhase14 : Phase := ⟨64,64,648,24⟩
def refs14 : Array ℕ := #[0x14cf14ce14ce14cd14cc14cb14ca14ca0a100a11044c010e010f011001110112,0x14df14de14dd14dc14db14da14d914d814d714d614d514d414d314d214d114d0,0x14eb14ea14e914e914e814e814e714e614e514e514e414e314e214e114e114e0,0x14f114f114f114f114f114f114f014f014ef14ef14ee14ee14ee14ed14ed14ec,0x14f714f714f714f614f514f514f514f514f414f214f214f214f314f214f214f1,0x150315021502150115011500150014ff14fe14fd14fc14fb14fa14fa14f914f8,0x1509150915081507150602c9150502c602c604950c9204940c8f0c8f0c8d1504,0xb802da11921191119002d71401118e1400118d13ff13fe13fd13fc13fc13fb,0x803150f150f150e150d150c150b150b150a10111010100f100e100d100c00b7,0x638063806370637063606350635063406341514151315131512151115100804,0x2a3151b151b151b151a151a046f046f046e1519151915181517151615161515,0x87151f151f151e151e151d151d151c02a702a602a602a502a502a402a402a3,0x15231523152315221522152215211521152009b309b309b209b2008800880087,0x152c152b152b152a152a15291529152815271527152615261525152515251524,0x15361535153415331532153215310c460c4615301530152f152e152d0fcf0fcf,0x59005815400056153f153e153d153c153b153b153a02721539027015381537,0x154d154c154b154a1549154815471547154615451544154315421541005a0059,0x155a155a15591558155715561556155515541553155215511550154f154e154e,0x15650518051815641563156315621562156115611560155f155e155d155c155b,0x156b156b156b156a156a15691569156915681567156715671567156615661566,0x157715761575157415731572157215711570156f156f156e156e156d156c156c,0x1580157f157f157e157e157d157d157c157b157b157a157a1579157815781577,0x158915891588158705b205b215860d4f0d4f1585158515841583158215811581,0x1000200030004159215911590158f158f158e158d158c158b158b158a,0x15980e3915970cfe159615950543159415930d020ab90ab90222054800000000,0xf5c148d0f5d10e515a00f5f159f159e159e159d0f62159c159b159a0e371599,0x124412451245124610c810c810c910c910ca10ca10cb08cb08cb08cd15a1148c,0x1240124012401240124012401240124012411241124112411242124312431243,0x15a415a415a415a315a215a215a2124112401240124012401240124012401240,0x15b015af15ae15ad15ac15ab15aa15aa15a915a915a815a815a715a615a615a5,0x3bf03be03bd03bc03ba0bdf15b10bdd124b124a124a12490bd9124812471247,0x1cc01cb10d810d701c801c810d61253125212511250124f15b2124d01c003c0,0xe45138a138a13891388138710de10de10dd138610db10db15b310d901cd01cc,0xd130d120d110d110e4d0e4c0e4c15b40e4b0e4a0e490e490e480e470e460e46,0xd1f0d1e0d1d0d1d0d1c0d1c0d1b0d1b0d1a0d1a0d190d180d170d160d150d14,0x1a601a501a501a501a401a301a301a20a670a660a660bcc0bcc0d210d200d20,0x15b815b815b715b615b60a6c0a6b0a6b15b50a6a0a6a0a690a690a690a6801a6,0x137a137b137c1237123715bc15bc15bc15bb15bb15ba15ba15b915b915b915b8,0x15c315c315c215c1053615c015bf05340533053105310cf415be15be15bd15bd,0x173017215ce15cd016f15cc15cb15ca15c915c915c815c715c6037015c515c4,0x15dc15db15da15d915d815d715d615d515d415d315d215d115d015cf01740173,0x15e815e715e615e615e515e415e415e315e315e215e115e015df15de15dd15dd,0x15f015ef15ef15ef15ee15ed15ec15ec15eb15eb15eb15ea15ea0c2e0c2d15e9,0x15f615f615f615f515f515f515f415f415f315f315f215f215f215f115f115f0,0x1600160015ff15fe15fd15fd15fc15fb15fa15fa15f915f915f815f815f715f7,0x1609160816081607160716061606160616051605160416041603160316021601,0x1613161216111610160f160f04e004df04df160e160d160c160b160b160a160a,0x112011301140115011601170118161a16191619161816171616161516151614]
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

def localPhase15 : Phase := ⟨64,64,672,24⟩
def refs15 : Array ℕ := #[0x16251624162416231622162116201620161f161e0618161d161c061a061b161b,0x163516341633163216311630162f162e162d162c162b162a1629162816271626,0x16411640163f163f163e163e163d163c163b163b163a16391638163716371636,0x1645164516451645164516451644164414f614f6164316431643164216421642,0x164a164a164a1649164816481648164816461646164616461647164616461646,0x150315021502150115011500150014ff16511650164f164e164d164d164c164b,0x13fa13fa13f9165313f71184165213f502c604950c9204940c8f0c8f0c8d1504,0x66a165e165d165c165b165a1659100512fc1004165816571656165516551654,0x62c1664166416631662166116601660165f07fa07f907f807f707f607f5066a,0x4690469046804680467046604660465046516681667166716661665062d062d,0x7e166f166f166f166e166e029c029c029b166d166d166c166b166a166a1669,0x1674167316731672167216711671167000820081008100800080007f007f007e,0x167a167a167a1679167916791678167816771677167716761676167516751674,0x16821681168116801680167f167e167e167d167d167c167c167b167b167b167a,0x168a168916881687026a026a0ae80ae70ae716861686168507b4168416831683,0x16971696169516941693169216911690168f168e168d004f168c004d004c168b,0x16a516a416a316a216a116a0169f169f169e169d169c169b169a1699169806c7,0x15616b216b116b016af16ae16ae16ad16ac16ab16aa16a916a816a716a616a6,0x6ef06ee06ee06ee0e2a16ba16b916b916b816b816b716b616b516b416b30155,0x16c016c016c016bf16bf16be16be16bd16bc16bc16bc16bc16bc16bb16bb16bb,0x16cb16ca16c916c816c716c616c616c516c416c316c316c216c216c216c116c1,0x16d416d316d316d216d216d116d116d016cf16cf16ce16ce16cd16cc16cc16cb,0x16dd16dd16dc16db03e803e816da0c040c0416d916d916d816d716d616d516d5,0x71f0720072116e716e616e616e516e416e316e316e216e116e016df16df16de,0x16ee0f6716ed0e3a16ec16eb071816ea16e90e3e0e3f0e3f16e8071d071f071f,0x13810a760a7801b316f601b516f516f416f416f3138216f216f116f00f6516ef,0x124412451245124610c810c810c910c910ca10ca10cb10cd10cd10cf16f70a75,0x16f816f816f816f816f816f816f816f815a215a215a215a215a315a415a41243,0x15a415a415a415a315a215a215a215a216f816f816f816f816f816f816f816f8,0x15b015af15ae15ad15ac15ab15aa15aa15a915a915a815a815a715a615a615a5,0x3bf03be03bd03bc03ba0bdf15b10bdd124b124a124a12490bd9124812471247,0x753075208e508e4074f074f08e308e208e112511250124f15b2124d01c003c0,0xe450e440e440e430e420e410727072707260e4008e808e816f908e607540753,0xaa50bbe0bbd0bbd0d100e4c0e4c15b40e4b0e4a0e490e490e480e470e460e46,0xbc90bc80bc70bc70bc60bc60bc50bc50bc40bc40bc30bc20bc10bc00bbf0aa4,0x170016ff16ff16ff16fe16fd16fd16fc16fb16fa16fa0a650a650bcb0bca0bca,0x1708170817071706170617061705170517041703170317021702170217011700,0x170f170e170d170c170c08b008b008b0170b170b170a170a1709170917091708,0x171517141713171203691711171003670366036403640b9f0362052f0cf20cf2,0x5c1172217211720171f171e171d171c171b171b171a17191718016617171716,0x17311730172f172e172d172c172b172a172917281727172617251724172305c1,0x97b0d74173b173b173a17391739173817381737173617351734173317321732,0x17441743174317431742174217411741174017401740173f173f173e173d173c,0x174b174b174b174a174917491748174817471747174617461746174517451744,0x1755175517541753175217521751175117501750174f174e174d174d174c174c,0x175f175e175e175d175d175c175c175c175b175a175917591758175817571756,0x1769176917681767176617661765031303131764176317621761176117601760,0x161b161b177517741773177217711770176f176f176e176d176c176b176b176a]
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

def localPhase16 : Phase := ⟨64,64,696,24⟩
def refs16 : Array ℕ := #[0x1780177f177f177e177d177c177b177b177a177907f11778177707f307f41776,0x1790178f178e178d178c178b178a178917881787178617851784178317821781,0x179b179a17991799179817981797179717961796179517941793179217921791,0x164616461646164616461646179e179e16491649179d179d179d179c179c179c,0x164a164a164a1649164816481648164816461646164616461647164616461646,0x17a317a217a217a117a117a017a0179f14fe14fd14fc14fb14fa14fa14f914f8,0x12f612f612f517aa12f30ffa17a900a100a117a817a717a617a517a517a413f0,0x61d17b617b517b417b317b217b107ee0ed017b017af17ae17ad17ac17ac17ab,0x45d17bc17bc17bb17ba17b917b817b817b70623062206210620061f061e061d,0x2950295029402940293029202920291029117c017bf17bf17be17bd045e045e,0x17c917c817c817c817c717c717c60078007717c517c517c417c317c217c217c1,0x17d317d217d217d117d117d017d017cf17ce17cd17cd17cc17cc17cb17cb17ca,0x17db17db17db17da17da17d917d817d817d717d717d717d617d617d517d417d3,0x17e217e117e117e017e017df17df17df17de17de17dd17dd17dc17dc17dc17db,0x17ed17ec17eb17ea17e917e917e80d6d098017e717e717e617e517e417e317e3,0x17fb05c217fa17f917f817f717f617f517f417f417f317f217f117f017ef17ee,0x1809180818071806180518041803180318021801180017ff17fe17fd17fc17fb,0x35f035f1815181418131812181218111810180f180e180d180c180b180a180a,0x8b808b608b6181e181d181d181c181c181b181b181a1819181818171816035e,0x1824182418241823182218211821182118201820182018201820181f181f181f,0x182d182c182b182a182918281828170517041827182718261826182618251825,0x183618351835183418341833183318321831183118301830182f182e182e182d,0x183f183f183e183d02150215183c0aaa0aaa183b183b183a1839183818371837,0x753075408e616f9184818481847184618451845184418431842184118411840,0x16ee0f6716ed0f68184d184c08e1184b184a0f6c0f6d0f6d184908e507530753,0x147a0bd80bda03b5184f03b7184e16f416f416f3138216f216f116f00f6516ef,0x15a515a615a615a715a815a815a915a915aa15aa15ab15ad15ad15af18500bd7,0x16f816f816f816f816f816f816f816f815a215a215a215a215a315a415a415a4,0x15a415a415a415a315a215a215a215a216f816f816f816f816f816f816f816f8,0x10d015af15ae15ad15ac15ab15aa15aa15a915a915a815a815a715a615a615a5,0x1bd01bc01bb01ba01b80a7d18510a7b10d510d410d410d30a7710d210d110d1,0x753075208e508e4074f074f08e308e208e108e008df08de185208dc074701be,0xd080d070d070d060d050d04054f054f054e0d030723072316e708e607540753,0xbff18540bbc0bbc0bbb0d0f0d0f18530d0e0d0d0d0c0d0c0d0b0d0a0d090d09,0x1859185818570a600a5f0a5f0a5e0a5e0a5d0a5d0a5c0a5b0a5a185618550bfe,0x1863186218621862186118601860185f185e185d185d185c185c185b185a185a,0x186a186a186918681868186716c516c516c41866186618651865186518641863,0x18711870186f06e706e706e806e806e8186e186d186c186c186b186b186b186a,0x180a180a180b1875015f18741873015d015c015a015a1872181418140b9c0b9c,0x18811880187f187e187d18001801187c187b187b187a18791878187718761809,0x17ee188c17ef188b188a1889188818871886188517f717f81884188318821881,0xae318940ae40ae418931892189218911891004518900046188f188e188d188d,0x189e189d189d189c189b189b189a189a1899189918990eac1898189718961895,0x18a518a418a418a318a318a318a218a218a118a118a018a018a0189f189f189e,0x18af18ae18ad18ac18ab18ab18aa18aa18a918a918a818a818a718a718a618a6,0x18b818b718b718b618b618b518b518b518b418b418b318b318b218b218b118b0,0x18c318c318c218c118c018c018bf00ff00ff18be18bd18bc18bb18bb18ba18b9,0x1776177618cf18ce18cd18cc18cb18ca18c918c918c818c718c618c518c518c4]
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

def localPhase17 : Phase := ⟨64,32,720,48⟩
def refs17 : Array ℕ := #[0x18d918d818d818d718d618d518d418d418d318d2119018d118d0119202da00b8,0x492049218e518e418e318e218e218e118e018df18de18de18dd18dc18db18da,0x179c164d179a179a18ea18ea18e918e918e818e718e70c8a0c8a18e6048f0490,0x18ec18ec18ec18ec18eb18eb18eb18eb16481648164816491649164a164b164b,0x18f118f118f118f018ef18ef18ef18ee18ed18ed18ed18ed18ed18ed18ed18ed,0xff218f518f518f418f418f318f218f211761175117411731172117111711170,0x7e607e607e507e407e307e207e107e0132218f918f918f818f718f718f60ff3,0x161b19071906190519041903190219011900190018ff18fe18fd18fc18fb18fa,0x28a190d190c190b190a190919081908045504540453045204510450044f044e,0x71007100700070006f006e1914191319131912191119111910190f190e028b,0x191f191e191d191c191b191b191a191a191919181918191719161915191504da,0x192819271927192719261926192519241923192219221921192119201920191f,0x193019301930192f192e192e192d192d192c192b192b192a192a192a19291929,0x1939193819381937193719361936193619351935193419331932193219321931,0x17321732194419431942173519411940193f193e193e193d193c193c193b193a,0x5c11723172417251726172717281729172a172b172c172d172e172f172f1731,0x17161717016617181719171a171b171b171c171d171e171f17201721172205c1,0x360036003610362036303640364036603671710171103691712171317151715,0x181f08b608b6194608b508b50f580f5805260527052705280529052a052b1945,0x1825182418241824182318231823194919481948194819481947181f181f181f,0x182d182c182c182a18291829194a194a17041704182718271826182618261825,0x194d194c194b183418341833183318321831183118301830182f182f182e182d,0x183f183f183e0216021502150aab0aaa0aaa183b183b1950183916d7194f194e,0x71f0720072116e716e616e616e516e416e316e316e218431842184118411840,0x19581597195719561955195416ea195316e919520e3f195116e8071d071f071f,0x125c125c196519641963196219611960195f195e195d195c195b195a19591959,0x123f10c7123e123e123d123d123c123b123a123912381967148a19661966125b,0x10c110c110c110c110c110c110c110c110c210c210c210c210c310c410c510c5,0x8c108c108c110c310c210c210c210c210c110c110c110c110c110c110c110c1,0x701070006ff06fe06fd196a196919691968196808c508c508c408c308c308c2,0x53b053a05390538053705360535053407080707070607050704070307020702,0x22419710c14037a126c126c1970196f1465196e196d196c196b053e053d053c,0x197301800180017f017e017d017c017b017a0179017802291972022602250224,0x197f197e197d197d197c197b197a197919791978197719771976197519741974,0x198a19891988198719861986198519851984198319830fa60fa6198219811980,0x19941993199319921992199219911990198f198e198e198d198d198c198c198b,0x199c199c199c199b199a199a199a199919981997199719961996199519951995,0x33f19a319a319a219a119a019a019a0199f199f199e199e199d199d199d199c,0x19af19ae19ad19ac19ab19aa19a919a819a819a719a619a519a419a4033e033e,0x19bd19bc19bb19ba005e19b919b819b719b619b619b519b419b319b219b119b0,0x19ca19c919c919c819c719c619c519c419c319c219c1027719c019bf19be19bd,0x60119d819d719d619d519d419d319d219d119d019cf19ce19cd19cc19cb19cb,0x19e119e019e019df19de19dd13e213e219dc19dc19dc19db19db19da19d90600,0x19e819e819e719e719e719e619e619e619e519e419e419e419e419e319e219e2,0x19f019f019f019ef19ee19ee19ed09b819ec19ec19eb19eb19ea19ea19ea19e9,0x19fc19fb19fb19fa19fa19f919f919f819f719f619f519f419f319f219f219f1,0x1a071a071a061a051a041a031a021a011a011a001a0019ff19fe19fe19fd19fd,0xb800b81a1114021a101a101a0f1a0e1a0d1a0d1a0c1a0b1a0a1a091a091a08]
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

def localPhase18 : Phase := ⟨96,32,720,48⟩
def refs18 : Array ℕ := #[0x1a1513fc1a1413fd1a1318d5140014001a1214011190119018d0119202da00b8,0xc8d04910c8f0493049404951a1c02c61a1b1a1a15061a191a181a171a161a16,0x164a164c164c164d164e164f1650165114ff1500150015011a1d15020c8b1503,0x1a201a2018ec18ec18ec18ec18ec18ec1a1f1a1f1a1f1a1f16481a1e1a1e164a,0x1a221a2218f118f018f018ef18ef18ee18ed18ed18ed1a211a211a211a211a21,0x12eb1a251a251a241a241a2318f318f311761176117411741172117211721170,0xeca0eca0ec90ec80ec707e30ec60ec507e01a281a281a271a261a2612ec12ec,0x161b190719061905190419031a2f19011a2e19001a2d1a2c1a2b1a2a18fc1a29,0xafb1a341a341a331a321a311a301a3004550c54045204520c530450044e044e,0x99d099d099c099b099a09991a3b1a3a1a3a1a391a381a381a371a361a350afc,0x1a471a461a461a451a441a431a421a411a401a401a3f1a3e1a3d1a3c1a3c0cbd,0x192c1a4f1a4f1a4e1a4e1a4d1a4d1a4c1a4b1a4a1a4a1a491a491a481a481a47,0x1a571a571a571a561a551a551a541a531a521a521a511a511a511a501a50192c,0x1a5e173d173d1a5d1a5d1a5c1a5c1a5c1a5b1a5b1a5a1a5a1a591a591a591a58,0x17321a6417331a631a6217361737173817381a611739173a1a60173b1a5f1a5f,0x5c11723172417251726172717281729172a172b172c172d1a66172f17301a65,0x17161717016617181719171a171b171b171c171d171e171f17201721172205c1,0x3600b9d03610362036303640364036603671710171103691712171317151715,0x1a6b1a6a1a6a1a6a1a691a6908b308b308b208b208b21a681a68052b170d1a67,0x170417041827182718261826182618251a6d1a6d1a6d1a6c1a6c1a6b1a6b1a6b,0x1a761a761a751a741a731a721a721a711a701a6f1a6f1a6e1a6e170317031704,0x1a851a841a831a821a811a801a7f1a7e1a7d1a7c1a7b1a7a1a791a781a781a77,0x1a8d1a8d1a8c1a8b1a8a1a8a1a89021202121a881a880aa70aa61a871a861a86,0x71f0720072116e716e607230d031a941a931a931a921a911a901a8f1a8f1a8e,0x1a960e3915971a9516ec16eb071816ea16e90e3e0e3f0e3f16e8071d071f071f,0x148d1a990f5d10e510e6159f159f159e1a981a970f62159c159b159a0e371599,0x10c510c610c610c708c6147908c7147808c908c9123a1a9a1a9a15a1148b148c,0x10c110c110c110c110c110c110c110c110c210c210c210c210c310c410c410c4,0x8c108c108c110c310c210c210c210c210c110c110c110c110c110c110c110c1,0xe2d070006ff06fe06fd196a196919691968196808c508c508c408c308c308c2,0xcfb053b0cfa0cf90cf805370cf70cf60e320e3107070e300e2f07040e2e0e2e,0x22419710c14037a0c13126c14641a9e146514651a9d1a9c1a9b0cfd053e0cfc,0x1a9f0a4a0a4a0a490a480a47017b017b017a022a022902291972022602250224,0x1aaa1aa91aa81aa81aa71aa61aa61aa51aa51aa41aa31aa31aa21aa11aa01aa0,0x1ab71ab61ab51ab41ab31ab31ab21ab21ab11ab11ab01aaf1aae1aad1aac1aab,0x143d1abe1abe19961996199519951abd1abc1abb1abb1aba1aba1ab91ab81ab8,0x1ac21ac21ac21ac11ac11ac01ac01ac0143a143a143a1abf1abf143c143c143d,0xb900b910b9103411ac81ac71ac71ac71ac61ac61ac51ac51ac41ac41ac41ac3,0x19ae19ae1ad21ad119aa1ad01acf1ace1ace1acd1acc1acb1aca1ac90b8f0b8f,0x19bd19bc19bb19ba005e19b919b819b719b619b619b519b419b319b219b11ad3,0x19ca19c919c919c819c719c619c519c419c319c219c1027719c019bf19be19bd,0x6021ad819d619d61ad719d31ad619d11ad519d019ce19ce1ad419cc19cb19cb,0x1ae11ae01ae01adf1ade1add1adc1adc1adb1adb1adb1ada1ada1ad91ad90d88,0x1ae81ae81ae71ae71ae61ae61ae619e81ae51ae41ae41ae31ae31ae21ae21ae2,0x1aee1aee1aed1aec1aec1aeb1aeb008d11a61aea1aea1ae91ae91ae9141219ec,0x1af81af71af71af61af61af51af41af41af31af31af21af21af11af11af01aef,0x1b041b041b031b021b011b001aff1afe1afe1afd1afc1afb1afa1afa1af91af9,0xb800b8119314021a10119514031b0b1b0a1b0a1b091b081b071b061b061b05]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  · have hL0 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((96:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((528:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((504:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((552:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((576:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((576:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
              182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
              182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((528:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((504:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : γ ≤ ((552:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((576:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((576:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
              182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
              182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((648:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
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
      · have hR2 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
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
          by_cases hcut4 : φ ≤ ((96:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut4⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hL4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
              182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hφ.2⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR4 hR3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase18 localHeights18
              182741 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
