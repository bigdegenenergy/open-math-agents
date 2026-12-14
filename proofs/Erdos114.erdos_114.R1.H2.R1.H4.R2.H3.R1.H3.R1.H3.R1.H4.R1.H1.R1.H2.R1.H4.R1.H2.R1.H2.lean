import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
  | 0 => #[0x3f1c00,0x401d00,0x240024411d01,0x2c002b411d02,0x3e003d421d03,0x4d004b431d04,0x5a0058441d05,0x62005e441d06,0x670063451d06,0x73006e461d07,0x7a0074461d08,0x85007d471d09,0x8f0087481d0a,0x9a008f491d0b,0xa400984a1d0c,0xae009f4b1d0d,0xb800a74c1d0e,0xbf00ac4c1d0f,0xc100ae4d1d0f,0xcb00b54e1d10,0xd200b94e1d11,0xd400bb4f1d11,0xde00c3501e12,0xe800c9511e13,0xf100cf521e14,0xfa00d4531e15,0x10300d9541e16,0x10c00dd551e17,0x11500e1561e18,0x11e00e5571e19,0x12000e6581e19,0x12700e9581e1a,0x12f00ec591e1b,0x13700ed591e1c,0x13800ee5a1e1c,0x14000f05a1e1d,0x14100f15b1e1d,0x14900f25b1e1e,0x14a00f35c1e1e,0x15200f45c1e1f,0x15000f35b1e1f,0x15000f75a1f1f,0x14e00f25a1e1f,0x14f00f6591f1f,0x14d00f2591e1f,0x14500f0591e1e,0x14500f4581f1e,0x14400f3571f1e,0x13c00f1571f1d,0x13a00f0561f1d,0x13900ef551f1d,0x13100ed551f1c,0x12f00ec541f1c,0x12600e8531f1b,0x11d00e4521f1a,0x11400e0511f19,0x11200df501f19,0x10800da4f1f18,0xff00d54e1f17,0xfc00d34d1f17,0xf500cf4d1f16,0xeb00c94c1f15,0xe200c34b1f14,0xdf00c14a1f14]
  | 1 => #[0xd800bc4a1f13,0xce00b5491f12,0xc400ae481f11,0xba00a6471f10,0xaf009e461f0f,0xae009d461e0f,0xa70097461e0e,0x9c008f451f0d,0x940088451e0c,0x900085441e0c,0x890080441f0b,0x7d0074431e0a,0x700069421e09,0x670062421e08,0x5f005b421e07,0x50004d411e06,0x470045411e05,0x3e003c411e04,0x2a0029401e03,0x1e001e401e02,0x110011401e01,0x401e00,0x3f1e00,0x3f1e01,0x3f1e02,0x1600153f1e03,0x2700253f1e04,0x3400323f1e05,0x40003d3f1e06,0x4b00473f1e07,0x5600503f1e08,0x6000593f1e09,0x6900613f1e0a,0x7300693f1e0b,0x7c00713f1e0c,0x810076401e0c,0x8a007d401e0d,0x920084401e0e,0x9b008a401e0f,0x9e008e411e0f,0xa60094411e10,0xaf009a411e11,0xb2009d421e11,0xba00a2421e12,0xbd00a5431e12,0xc300a8431d13,0xcb00ad431d14,0xce00b0441d14,0xd600b4441d15,0xd800b6451d15,0xe000bb451d16,0xea00c1461d17,0xf400c7471d18,0xfe00cc481d19,0x10000ce491d19,0x10700d1491d1a,0x10900d34a1d1a,0x11100d64a1d1b,0x11300d74b1d1b,0x11d00db4c1d1c,0x11f00dc4d1d1c,0x12600df4d1d1d,0x12800e04e1d1d,0x12a00e14f1d1d]
  | 2 => #[0x12f00df4f1c1e,0x13100e0501c1e,0x13300e1511c1e,0x13c00e3521c1f,0x13e00e4531c1f,0x14000e5541c1f,0x14100e6551c1f,0x14300e6561c1f,0x14500e7571c1f,0x14200e2571b1f,0x13b00e1571b1e,0x13400e0571b1d,0x13600e1581b1d,0x12d00df571b1c,0x12600de571b1b,0x11f00dc571b1a,0x11c00d7561a1a,0x11500d5561a19,0x10c00d3551a18,0x10600d1551a17,0x10400cf541a17,0xfd00cd541a16,0xf400c9531a15,0xec00c5521a14,0xe500c2521a13,0xdc00bd511a12,0xd900b9501912,0xd200b6501911,0xd000b34f1911,0xc900b04f1910,0xc000aa4e190f,0xbd00a84d190f,0xb700a44d190e,0xae009d4c190d,0xa400964b190c,0x9a008e4a190b,0x91008649190a,0x86007e481909,0x7b0074471808,0x75006f471807,0x6a0066461806,0x650061451806,0x590056441805,0x520050441804,0x450043431803,0x3d003b421803,0x360035421802,0x240024411801,0x401800,0x3f1800,0x3e1700,0x3d1701,0x3c1702,0x3c1703,0x3b1703,0x3a1704,0x391705,0x391706,0x381706,0x371707,0x371708,0x361609,0x35160a,0x34160b]
  | 3 => #[0x34160c,0x33160c,0x33160d,0x15000b32160e,0x33002532160f,0x25001731160f,0x380028311510,0x4a0037311511,0x41002e301511,0x52003c301512,0x5900412f1513,0x66004c2f1514,0x7300552f1515,0x7f005e2f1516,0x8500612e1517,0x82005e2e1417,0x8d00652e1418,0x97006c2e1419,0xa100722e141a,0xa500752f141a,0xaf007b2f141b,0xab00772f131b,0xb5007c2f131c,0xb8007e30131c,0xc1008330131d,0xc5008531131d,0xcd008931131e,0xd1008b32131e,0xcd008632121e,0xd0008833121e,0xd8008c33121f,0xdb008e34121f,0xdf008f35121f,0xe2009136121f,0xe5009337121f,0xe1008d37111f,0xe4008f38111f,0xe7009139111f,0xe900923a111f,0xec00933b111f,0xe500923b111e,0xe4008d3c101e,0xe7008f3d101e,0xe3008f3e101d,0xe600903f101d,0xe2009040101c,0xde008a400f1c,0xe1008b410f1c,0xda008a410f1b,0xdd008b420f1b,0xd6008a420f1a,0xd2008a430f19,0xd4008b440f19,0xcb0083440e18,0xc50082440e17,0xc70084450e17,0xc10083450e16,0xbb0081450e15,0xb50080450e14,0xb80082460e14,0xaf007b460d13,0xa9007a460d12,0xa30078460d11,0x9d0077460d10]
  | 4 => #[0x980075460d0f,0x920073460d0e,0x8a006d460c0d,0x800068450c0c,0x7b0066450c0b,0x750063450c0a,0x6a005c440c09,0x640059440c08,0x5e0054440b07,0x52004b430b06,0x4c0047430b05,0x3f003b420b04,0x390037420b03,0x2f002d410b03,0x280027410a02,0x240024410a01,0x400a00,0x3f0a00,0x3e0a00,0x3d0a01,0x3d0a02,0x3c0a03,0x3b0903,0x3b0904,0x3a0905,0x390906,0x380906,0x380907,0x370908,0x360909,0x35080a,0x34080a,0x34080b,0x33080c,0x32080c,0x31080d,0x30080e,0x30070f,0x2f070f,0x2e0710,0x2e0711,0x2d0711,0x2c0712,0x2b0713,0x2b0714,0x2a0614,0x290615,0x280616,0x280617,0x270617,0x270618,0x260618,0x260519,0x250519,0x24051a,0x23051b,0x23041c,0x22041c,0x22041d,0x21041d,0x21041e,0x20041e,0x20031e,0x20031f]
  | 5 => #[0x20021f,0x20011f,0x21011e,0x22011e,0x23001e,0x23001d,0x24001d,0x25001d,0x25001c,0x26001c,0x27001b,0x28001b,0x28001a,0x29001a,0x2a0019,0x2b0019,0x2c0018,0x2d0017,0x2e0017,0x2e0016,0x2f0015,0x300015,0x300014,0x310014,0x320013,0x320012,0x330012,0x340011,0x340111,0x350110,0x36010f,0x37010e,0x38010d,0x38010c,0x39010c,0x39020b,0x3a020a,0x3b0209,0x3b0208,0x3c0207,0x3c0206,0x3d0206,0x3d0205,0x3d0304,0x3e0303,0x3e0302,0x3f0301,0x3f0300,0x3f0400,0x400400,0xb000b400401,0x140012400402,0x1c0018400403,0x23001d400404,0x16000f3f0405,0x24001b3f0506,0x2d00213f0507,0x3500253f0508,0x3d00293f0509,0x3900243e050a,0x45002e3e060b,0x4d00313e060c,0x44002b3d060c,0x4c002f3d060d]
  | 6 => #[0x5300323d060e,0x5300303c060f,0x53002e3b0610,0x6000383b0711,0x5900333a0711,0x6100373a0712,0x5b0032390712,0x630036390713,0x640035380714,0x660034370715,0x6f003b360816,0x77003e360817,0x71003b350817,0x74003b340818,0x77003b330819,0x710038320819,0x78003f320919,0x7c003f31091a,0x7f004030091b,0x7a003d2f091b,0x8300402f091c,0x7e003d2e091c,0x8900452d0a1d,0x8400422c0a1d,0x7f003f2b0a1d,0x8800432b0a1e,0x8400402a0a1e,0x7f003d290a1e,0x79003a280a1e,0x8b0046280b1f,0x860043270b1f,0x810040260b1f,0x7c003c250b1f,0x840043250c1f,0x7f0040240c1f,0x7a003c230c1f,0x810043230d1f,0x75003d230d1e,0x700039220d1e,0x620031220d1d,0x6a0038220e1d,0x630034230e1c,0x53002a230e1b,0x4b0025240e1a,0x42001f250e19,0x4a0027250f19,0x52002d260f19,0x410021260f18,0x4a0028270f18,0x36001a270f17,0x410023280f17,0x2a0012280f16,0x1b0009290f15,0x1600062a1014,0x2a00142b1014,0x2b1013,0x2c1012,0x2d1011,0x2e1011,0x2e1010,0x2f100f,0x30110f,0x30110e,0x31110d]
  | 7 => #[0x32110c,0x33110b,0x34110a,0x35110a,0x351109,0x361208,0x371207,0x381206,0x391205,0x3a1204,0x3b1203,0x3c1203,0x3c1202,0x3d1201,0x3e1300,0x3f1300,0x401300,0x240024411301,0x2a002a411302,0x3c003a421303,0x440042431303,0x4a0047431304,0x570053441305,0x62005e451306,0x63005e451406,0x6e0068461407,0x74006d461408,0x7f0075471409,0x85007a47140a,0x89007d48140a,0x8f008148140b,0x99008849140c,0xa0008e49150d,0xaa00954a150e,0xb000984a150f,0xb3009b4b150f,0xba009e4b1510,0xc000a14b1511,0xc900a64c1512,0xcf00a84c1513,0xd600ab4c1514,0xde00b14c1615,0xe700b54d1616,0xeb00b54c1617,0xee00b74d1617,0xf400b84d1618,0xf200b74c1618,0xf900b94c1619,0x10200bf4c171a,0x10900c14c171b,0x10700c04b171b,0x10e00c14b171c,0x11300c24a171d,0x11100c149171d,0x11b00c749181e,0x11900c648181e,0x11700c547181e,0x11e00c747181f,0x11c00c646181f,0x11a00c545181f,0x11800c444181f,0x11600c343181f,0x11900c743191f,0x11700c642191f]
  | 8 => #[0x11500c541191f,0x11300c440191f,0x11000c23f191f,0x10800c03f191e,0x10600be3e191e,0x10300bc3d191e,0xf800b73c191d,0xfb00bb3c1a1d,0xf800b93b1a1d,0xf000b53b1a1c,0xed00b33a1a1c,0xe100ad391a1b,0xd900a8391a1a,0xd600a6381a1a,0xcd00a1381a19,0xca009e371a19,0xc10099371a18,0xba0096371b17,0xad008c361b16,0xa30086361b15,0x99007f361b14,0x8f0077361b13,0x85006f361b12,0x7a0067361b11,0x6f005e361b10,0x630053361b0f,0x69005a371b0f,0x5d004f371b0e,0x510046371c0d,0x420038371c0c,0x3c0033381c0b,0x280021381c0a,0x20001a391c09,0x391c08,0x391c07,0x3a1c06,0x3b1c05,0x3b1c04,0x3c1c03,0x3d1c02,0x3e1c01,0x3e1c00,0x3f1d00,0x900087481e0a,0x9b0090491e0b,0xa500994a1e0c,0xaf00a14b1e0d,0xb900a84c1e0e,0xbf00ad4c1e0f,0xc200b04d1e0f,0xcc00b64e1e10,0xd300bb4e1e11,0xd500bd4f1e11,0x14c00f75c1f1e,0x15400f85c1f1f,0x15200f75b1f1f,0x14700f5591f1e,0xf400cd4d1e16,0xea00c74c1e15,0xe100c14b1e14,0xde00bf4a1e14,0xcd00b4491e12,0xc300ac481e11,0xb900a5471e10]
  | 9 => #[0x9c008e451e0d,0x89007f441e0b,0x7200683f1d0b,0x7b00703f1d0c,0x800075401d0c,0x89007c401d0d,0x910082401d0e,0x9a0089401d0f,0x9d008c411d0f,0xa50092411d10,0xad0098411d11,0xb0009b421d11,0xb800a0421d12,0xbb00a3431d12,0xfe00cb491c19,0x10600ce491c1a,0x10800cf4a1c1a,0x10f00d24a1c1b,0x11100d44b1c1b,0x11b00d84c1c1c,0x11d00d94d1c1c,0x12400db4d1c1d,0x12600dc4e1c1d,0x12800dd4f1c1d,0x13c00df531b1f,0x13d00e0541b1f,0x13f00e1551b1f,0x14100e1561b1f,0x13900dc571a1e,0x13200db571a1d,0x13400dc581a1d,0x12b00da571a1c,0x12400d9571a1b,0x11e00d8571a1a,0x11300d1561919,0x10b00cf551918,0x10400cd551917,0x10200cc541917,0xfc00ca541916,0xf300c6531915,0xea00c2521914,0xe400bf521913,0xdb00bb511912,0xce00b14f1811,0xc800ae4f1810,0xbf00a84e180f,0xbc00a64d180f,0xb600a24d180e,0xad009c4c180d,0xa300954b180c,0x9a008d4a180b,0x90008549180a,0x86007d481809,0x74006f471707,0x690065461706,0x640060451706,0x580055441705,0x520050441704,0x450043431703,0x3d003b421703,0x360035421702,0x240024411701,0x401700,0x3f1700]
  | 10 => #[0x3f1600,0x3e1600,0x3d1601,0x3c1602,0x3c1603,0x3b1603,0x3a1604,0x391605,0x391606,0x381606,0x371507,0x371508,0x361509,0x35150a,0x34150b,0x34150c,0x33150c,0x33150d,0xb000332150e,0x2f002132150f,0x1f001231150f,0x340024311410,0x470033311411,0x3d002a301411,0x4e0038301412,0x55003d2f1413,0x6300482f1414,0x7000522f1415,0x6c004e2f1315,0x7800562f1316,0x7e005a2e1317,0x8900612e1318,0x9400682e1319,0x9e006e2e131a,0xa200712f131a,0xa800722f121b,0xb100772f121c,0xb5007a30121c,0xbe007e30121d,0xc1008031121d,0xca008431121e,0xc6007f31111e,0xc9008132111e,0xcc008333111e,0xd4008633111f,0xd8008834111f,0xdb008a35111f,0xd6008435101f,0xda008636101f,0xdd008737101f,0xe0008938101f,0xe3008b39101f,0xe5008c3a101f,0xe100863a0f1f,0xe400873b0f1f,0xdd00863b0f1e,0xe000873c0f1e,0xe300883d0f1e,0xdf00883e0f1d,0xe2008a3f0f1d,0xde00833f0e1d,0xdb0083400e1c,0xdd0084410e1c,0xd70083410e1b]
  | 11 => #[0xd90084420e1b,0xd30083420e1a,0xcb007d430d19,0xce007d440d19,0xc8007d440d18,0xc2007c440d17,0xc4007d450d17,0xbe007c450d16,0xb8007b450d15,0xb50075450c15,0xb00074450c14,0xb20075460c14,0xad0074460c13,0xa70074460c12,0xa10073460c11,0x99006c460b10,0x93006b460b0f,0x8e006a460b0e,0x880069460b0d,0x7f0064450b0c,0x77005e450a0b,0x72005d450a0a,0x680057440a09,0x620054440a08,0x5d0052440a07,0x510049430a06,0x4b0046430a05,0x3e0039420904,0x380036420903,0x2e002c410903,0x280027410902,0x240024410901,0x400900,0x3f0900,0x3e0800,0x3d0801,0x3d0802,0x3c0803,0x3b0803,0x3b0804,0x3a0805,0x390706,0x380706,0x380707,0x370708,0x360709,0x35070a,0x34070a,0x34070b,0x33070c,0x32060c,0x31060d,0x30060e,0x30060f,0x2f060f,0x2e0610,0x2e0611,0x2d0611,0x2c0512,0x2b0513,0x2b0514,0x2a0514,0x290515,0x280416]
  | 12 => #[0x280417,0x270417,0x270418,0x260418,0x260419,0x250419,0x24041a,0x24031a,0x23031b,0x23031c,0x22031c,0x22021d,0x21021d,0x21021e,0x20021e,0x20001f,0x21001e,0x22001e,0x2c0118,0x2d0117,0x2e0117,0x2e0116,0x2f0115,0x300115,0x300114,0x310114,0x320213,0x320212,0x330212,0x340211,0x350210,0x36020f,0x37020e,0x38030d,0x38030c,0x39030c,0x39030b,0x3a030a,0x3b0409,0x3b0408,0x3c0407,0x3c0406,0x3d0406,0x3d0405,0x3d0404,0x3e0403,0x3e0502,0x3f0501,0x3f0500,0x400500,0xc000b400501,0x160014400602,0x1e001b400603,0x260021400604,0x1c00163f0605,0x27001e3f0606,0x3000253f0607,0x3b002d3f0708,0x4200323f0709,0x41002f3e070a,0x4900333e070b,0x5000373e070c,0x4800303d070c,0x5000343d070d]
  | 13 => #[0x5800383d070e,0x5c003c3c080f,0x5d003b3b0810,0x65003e3b0811,0x5e003a3a0811,0x66003d3a0812,0x600039390812,0x6d0043390913,0x6f0042380914,0x720042370915,0x740042360916,0x7c0045360917,0x770042350917,0x800049340a18,0x830049330a19,0x7e0046320a19,0x820046310a1a,0x860047300a1b,0x8100442f0a1b,0x90004f2f0b1c,0x8b004c2e0b1c,0x90004c2d0b1d,0x8b004a2c0b1d,0x8600462b0b1d,0x9600512b0c1e,0x92004f2a0c1e,0x8d004c290c1e,0x880048280c1e,0x92004d280c1f,0x8d004a270c1f,0x940051270d1f,0x90004e260d1f,0x8b004a250d1f,0x860047240d1f,0x88004a230e1f,0x7c0044230e1e,0x770040220e1e,0x71003e220f1d,0x69003a230f1c,0x5b0031230f1b,0x5a003224101a,0x51002d251019,0x590033261019,0x480027261018,0x51002e271018,0x3e0021271017,0x480029281017,0x3b0021281116,0x300019291115,0x22000f2a1114,0x32001b2b1114,0xc00022b1113,0x2c1112,0x2d1111,0xa00022e1211,0x2e1210,0x2f120f,0x30120f,0x30120e,0x31120d,0x32120c,0x33120b,0x34120a,0x35130a]
  | 14 => #[0x351309,0x361308,0x371307,0x381306,0x391305,0x3a1304,0x3b1303,0x3c1303,0x3c1302,0x3d1401,0x3e1400,0x3f1400,0x401400,0x240024411401,0x2b002a411402,0x3c003a421403,0x440042431403,0x4b0048431504,0x570054441505,0x63005f451506,0x6f0069461507,0x75006e461508,0x800076471509,0x86007b47150a,0x8a007f48150a,0x90008348150b,0x9a008a49150c,0xa1009049160d,0xab00974a160e,0xb2009a4a160f,0xb4009d4b160f,0xbb00a04b1610,0xc100a44b1611,0xca00a94c1612,0xd100ac4c1613,0xd900b14c1714,0xe000b44c1715,0xe900b84d1716,0xed00b94c1717,0xef00bb4d1717,0xf600bd4d1718,0xf400bb4c1718,0xfb00bd4c1719,0xfd00c14c1819,0x10400c34c181a,0x10b00c54c181b,0x10900c44b181b,0x11000c64b181c,0x11500c74a181d,0x11300c549181d,0x11d00cc49191e,0x11b00cb48191e,0x11900ca47191e,0x12100cc47191f,0x11f00cb46191f,0x11d00ca45191f,0x11b00c844191f,0x11a00cb421a1f,0x11800c9411a1f,0x11600c8401a1f,0x11300c73f1a1f,0x10b00c43f1a1e,0x10800c23e1a1e,0x10600c03d1a1e]
  | 15 => #[0xf200b93b1b1c,0xef00b73a1b1c,0xe400b0391b1b,0xdb00ac391b1a,0xd800a9381b1a,0xcf00a4381b19,0xcc00a1371b19,0xc3009c371b18,0xa50088361c15,0x9b0081361c14,0x910079361c13,0x870071361c12,0x7c0069361c11,0x700060361c10,0x640055361c0f,0x6b005c371c0f,0x5e0051371c0e,0x391d07,0x3a1d06,0x3b1d05,0x3b1d04,0x3c1d03,0x3d1d02,0x3e1d01,0x3e1d00,0x14300f0581e1e,0x14200ef571e1e,0x13a00ed571e1d,0x13900ec561e1d,0x13700eb551e1d,0x12f00e9551e1c,0x12e00e8541e1c,0x12400e5531e1b,0x11b00e1521e1a,0x11200dd511e19,0x11000dc501e19,0x10700d74f1e18,0xfd00d24e1e17,0xfb00d04d1e17,0xf200ca4d1d16,0xe900c54c1d15,0xdf00bf4b1d14,0xdd00bd4a1d14,0xd600b94a1d13,0xcc00b2491d12,0xc200ab481d11,0xb800a3471d10,0xad009b461d0f,0xa60096461d0e,0x9b008d451d0d,0x930087451d0c,0x900084441d0c,0x88007e441d0b,0x7c0073431d0a,0x6f0068421d09,0x670061421d08,0x5f005a421d07,0x50004c411d06,0x470044411d05,0x3e003c411d04,0x2a0029401d03,0x1e001d401d02,0x110011401d01,0x3f1d01]
  | 16 => #[0x3f1c02,0x1500143f1c03,0x2600243f1c04,0x3300313f1c05,0x3f003c3f1c06,0x4a00453f1c07,0x54004f3f1c08,0x5e00573f1c09,0x68005f3f1c0a,0x7100673f1c0b,0x7a006f3f1c0c,0x7f0074401c0c,0x88007a401c0d,0x900081401c0e,0x990087401c0f,0x9c008b411c0f,0xa40091411c10,0xac0096411c11,0xaf0099421c11,0xb7009f421c12,0xba00a1431c12,0xc000a4431b13,0xc800a9431b14,0xcb00ab441b14,0xd300b0441b15,0xd500b2451b15,0xdd00b6451b16,0xe700bc461b17,0xf000c1471b18,0xfa00c6481b19,0xfc00c8491b19,0x10400cb491b1a,0x10600cc4a1b1a,0x10d00cf4a1b1b,0x10f00d04b1b1b,0x11900d44c1b1c,0x11600d04c1a1c,0x11800d14d1a1c,0x12000d34d1a1d,0x12200d44e1a1d,0x12300d54f1a1d,0x12b00d64f1a1e,0x12d00d7501a1e,0x12e00d8511a1e,0x13700da521a1f,0x13900da531a1f,0x13800d654191f,0x13a00d655191f,0x13c00d756191f,0x13e00d757191f,0x13700d757191e,0x13400d157181e,0x12e00d157181d,0x12f00d158181d,0x12700d057181c,0x12000cf57181b,0x11a00ce57181a,0x11600c956171a,0x10f00c8561719,0x10700c6551718,0x10100c5551717,0xff00c4541717,0xf800c2541716,0xf000bf531715]
  | 17 => #[0xe700bc521714,0xe100ba521713,0xd700b2511612,0xd500b1501612,0xce00ae501611,0xcc00ac4f1611,0xc600a94f1610,0xbd00a44e160f,0xba00a24d160f,0xb4009f4d160e,0xab00984c160d,0xa200924b160c,0x98008b4a160b,0x8e008249150a,0x84007a481509,0x790072471508,0x73006d471507,0x690064461506,0x51004f441504,0x440043431503,0x350035421402,0x3c1402,0x3c1403,0x3b1403,0x391306,0x371308,0x361309,0x34130b,0x34120c,0x33120c,0x33120d,0x32120e,0x20001232120f,0x31120f,0x2b001a311210,0x3f002b311211,0x340021301211,0x42002c301112,0x4900312f1113,0x58003c2f1114,0x6500462f1115,0x71004e2f1116,0x7700512e1117,0x8200582e1118,0x7e00532e1018,0x88005a2e1019,0x9200602e101a,0x9700632f101a,0xa000682f101b,0xa9006d2f101c,0xa500672f0f1c,0xa9006a300f1c,0xb1006e300f1d,0xb50070310f1d,0xbd0073310f1e,0xc10076320f1e,0xbc0070320e1e,0xbf0072330e1e,0xc70074330e1f,0xca0076340e1f,0xcd0078350e1f,0xd10079360e1f,0xcf0074370d1f,0xd20076380d1f]
  | 18 => #[0xd50077390d1f,0xd800783a0d1f,0xdb00793b0d1f,0xd000713b0c1e,0xd300723c0c1e,0xd600733d0c1e,0xd200733e0c1d,0xd500743f0c1d,0xd0006d3f0b1d,0xce006d400b1c,0xd0006e410b1c,0xca006d410b1b,0xcd006e420b1b,0xc7006d420b1a,0xbf0065430a19,0xc20066440a19,0xbd0066440a18,0xb70066440a17,0xba0066450a17,0xb40066450a16,0xaf0066450a15,0xab005d450915,0xa6005d450914,0xa9005d460914,0xa4005d460913,0x9e005d460912,0x99005d460911,0x910058460810,0x8c005846080f,0x87005846080e,0x82005846080d,0x79005345080c,0x72005045070b,0x6d005045070a,0x630049440709,0x5e0049440708,0x590048440707,0x4e0042430706,0x490040430705,0x3b0035420604,0x370033420603,0x2c0029410603,0x270025410602,0x240024410601,0x400600,0x3f0600,0x3e0500,0x3d0501,0x3d0502,0x3c0503,0x3b0503,0x3b0504,0x3a0505,0x390406,0x380406,0x380407,0x370408,0x360409,0x35040a,0x34040a,0x34040b,0x33040c,0x32030c,0x31030d]
  | 19 => #[0x30030e,0x30030f,0x2f030f,0x2e0310,0x2e0211,0x2d0211,0x2c0212,0x2b0213,0x2b0214,0x2a0214,0x290215,0x280116,0x280117,0x270117,0x270118,0x260118,0x260119,0x250119,0x24001a,0x23001b,0x23001c,0x22001c,0x22001d,0x21001d,0x20001e,0x25011d,0x25011c,0x26011c,0x27011b,0x28011b,0x28011a,0x29011a,0x2a0219,0x2b0219,0x2c0218,0x2d0217,0x2e0217,0x2e0216,0x2f0215,0x300315,0x300314,0x310314,0x320313,0x320312,0x330312,0x340411,0x350410,0x36040f,0x37040e,0x38040d,0x38040c,0x39040c,0x39050b,0x3a050a,0x3b0509,0x3b0508,0x3c0507,0x3c0506,0x3d0606,0x3d0605,0x3d0604,0x3e0603,0x3e0602,0x3f0601]
  | 20 => #[0x3f0700,0x400700,0xd000c400701,0x160015400702,0x1f001d400703,0x270023400704,0x1f00193f0705,0x2b00243f0806,0x34002b3f0807,0x3d00313f0808,0x4500363f0809,0x4400333e080a,0x4e003b3e090b,0x5600403e090c,0x4f003a3d090c,0x57003e3d090d,0x5f00433d090e,0x6000413c090f,0x6100403b0910,0x6d00493b0a11,0x6700453a0a11,0x6f00493a0a12,0x690045390a12,0x710049390a13,0x740048380a14,0x770048370a15,0x7e004f360b16,0x870052360b17,0x82004f350b17,0x85004f340b18,0x890050330b19,0x84004c320b19,0x88004d310b1a,0x8d0053310c1a,0x910054300c1b,0x8d00512f0c1b,0x9600552f0c1c,0x9100522e0c1c,0x9600532d0c1d,0x9700572c0d1d,0x9300542b0d1d,0x9c00582b0d1e,0x9800552a0d1e,0x930052290d1e,0x8f004f280d1e,0x980054280d1f,0x9a0057270e1f,0x960054260e1f,0x910051250e1f,0x8d004e240e1f,0x930054240f1f,0x8e0051230f1f,0x83004a230f1e,0x7d0046220f1e,0x84004c22101e,0x77004522101d,0x70004123101c,0x68003d23111b,0x60003824111a,0x570033251119,0x5f0039261119,0x4f002e261118,0x570034271118,0x450027271117]
  | 21 => #[0x4e002f281117,0x420027281216,0x38001f291215,0x2b00162a1214,0x3900212b1214,0x1c000b2b1213,0x2c1212,0x2d1211,0x19000b2e1311,0x2e1310,0x2f130f,0x30130f,0x30130e,0x31130d,0x32130c,0x33130b,0x34130a,0x35140a,0x351409,0x361408,0x371407,0x381406,0x391405,0x3a1404,0x3d1501,0x3e1500,0x3f1500,0x401500,0x240024411501,0x2b002a411502,0x3c003b421503,0x580055441605,0x64005f451606,0x6f0069461607,0x76006e461608,0x800077471609,0x87007c47160a,0x8b008048160a,0x91008448160b,0x9b008c49160c,0xac00984a170e,0xb3009c4a170f,0xb6009f4b170f,0xbc00a24b1710,0xc300a64b1711,0xcc00ab4c1712,0xd200af4c1713,0xef00bd4c1817,0xf100be4d1817,0xf800c04d1818,0xf600bf4c1818,0x11200ca4b191c,0x11800cb4a191d,0x11600ca49191d,0x11f00ce451a1f,0x11d00cd441a1f,0x11c00cc431a1f,0x10800c43d1b1e,0xfd00bf3c1b1d,0xfb00bd3b1b1d,0xbc0099371c17,0xaf008f361c16,0x240024411e01,0x2c002c411e02]
  | 22 => #[0x3e003d421e03,0x4d004b431e04,0x5b0058441e05,0x62005e441e06,0x670064451e06,0x73006e461e07,0x7a0074461e08,0x85007e471e09,0xb900a94c1f0e,0xcd00b84e1f10,0xdf00c5501f12,0xe900cb511f13,0xf200d1521f14,0xfb00d6531f15,0x10400db541f16,0x10d00e0551f17,0x11600e4561f18,0x11f00e8571f19,0x12100ea581f19,0x12800ec581f1a,0x13100ef591f1b,0x13800f1591f1c,0x13a00f25a1f1c,0x14100f45a1f1d,0x14300f55b1f1d,0x14a00f65b1f1e,0xd700bb4a1e13,0xab0094411b11,0xae0097421b11,0xb6009d421b12,0xb9009f431b12,0xfa00c4491a19,0x10200c7491a1a,0x10400c94a1a1a,0x10b00cb4a1a1b,0x10d00cc4b1a1b,0x12c00d351191e,0x13500d552191f,0x13700d553191f,0x13900d156181f,0x13b00d257181f,0x12500ca57171c,0x11e00ca57171b,0x11800c957171a,0x10500c1551618,0xff00c0551617,0xfd00bf541617,0xf700be541616,0xee00bb531615,0xe600b8521614,0xe000b6521613,0xd300ad501512,0xcd00ab501511,0xcb00a94f1511,0xc500a74f1510,0xbc00a24e150f,0xb900a04d150f,0xb3009c4d150e,0xaa00974c150d,0xa100904b150c,0x9700894a150b,0x8d008149140a,0x830079481409,0x790071471408]
  | 23 => #[0x73006c471407,0x680063461406,0x570054441405,0x51004f441404,0x350034421302,0x3d1301,0x391206,0x371208,0x361209,0x35120a,0x34120b,0x34110c,0x33110c,0x33110d,0x32110e,0x18000c32110f,0x31110f,0x240015311110,0x3b0027311111,0x2e001c301111,0x3d0027301012,0x44002c2f1013,0x5400372f1014,0x6100412f1015,0x6d004a2f1016,0x73004c2e1017,0x6e00472e0f17,0x79004e2e0f18,0x8400552e0f19,0x8e005a2e0f1a,0x92005e2f0f1a,0x9c00632f0f1b,0x97005d2f0e1b,0xa000612f0e1c,0xa40064300e1c,0xac0068300e1d,0xb0006a310e1d,0xb8006d310e1e,0xb30067310d1e,0xb70069320d1e,0xba006b330d1e,0xc2006e330d1f,0xc5006f340d1f,0xc90071350d1f,0xc3006a350c1f,0xc7006c360c1f,0xca006d370c1f,0xcd006e380c1f,0xd00070390c1f,0xce00693a0b1f,0xd1006a3b0b1f,0xca006a3b0b1e,0xcd006b3c0b1e,0xd0006c3d0b1e,0xcb00633d0a1e,0xc800643e0a1d,0xcb00643f0a1d,0xc90065400a1c,0xcb0065410a1c,0xc50065410a1b,0xc3005d42091b,0xbd005d42091a,0xbb005d430919,0xbd005d440919]
  | 24 => #[0xb8005d440918,0xae0054440817,0xb10054450817,0xac0054450816,0xa70054450815,0xa20054450814,0xa50058460814,0x9c0058460713,0x970058460712,0x930058460711,0x8e0058460710,0x89005846070f,0x84005846070e,0x7d005846060d,0x74005045060c,0x6f005045060b,0x6b005045060a,0x610048440609,0x5c0048440608,0x560048440507,0x4b003e430506,0x47003e430505,0x3a0033420504,0x360033420503,0x2b0027410503,0x260024410402,0x240024410401,0x3e0400,0x3d0401,0x3d0402,0x3c0403,0x3b0303,0x3b0304,0x3a0305,0x390306,0x380306,0x380307,0x370208,0x360209,0x35020a,0x34020a,0x34020b,0x33020c,0x32020c,0x31020d,0x30020e,0x30010f,0x2f010f,0x2e0110,0x2e0111,0x2d0111,0x2c0112,0x2b0113,0x2b0014,0x2a0014,0x290015,0x280016,0x280017,0x270017,0x270018,0x260018,0x260019,0x250019,0x21031e]
  | 25 => #[0x22031e,0x23031e,0x23031d,0x24031d,0x24041d,0x25041d,0x25041c,0x26041c,0x27041b,0x28041b,0x28041a,0x29041a,0x2a0519,0x2b0519,0x2c0518,0x2d0517,0x2e0517,0x2e0616,0x2f0615,0x140003300615,0x300614,0xb0001310614,0x320613,0x320612,0x330612,0x160005340711,0x110004350710,0xd000236070f,0xa000137070e,0x9000138070d,0x38070c,0xb000239070c,0x39080b,0x3a080a,0x3b0809,0x3b0808,0x3c0807,0x3c0806,0x3d0906,0x3d0905,0x3d0904,0x3e0903,0x3e0902,0x3f0901,0xe000d400a01,0x180017400a02,0x22001f400a03,0x2a0027400a04,0x24001f3f0a05,0x30002a3f0b06,0x3a00323f0b07,0x4200383f0b08,0x4b003e3f0b09,0x4b003c3e0b0a,0x5500453e0c0b,0x5e004b3e0c0c,0x5600443d0c0c,0x5f004a3d0c0d,0x67004f3d0c0e,0x69004f3c0c0f,0x6b004e3b0c10,0x7600573b0d11,0x7100533a0d11,0x7900573a0d12]
  | 26 => #[0x740053390d12,0x7c0058390d13,0x800058380d14,0x830059370d15,0x8a005e360e16,0x930063360e17,0x8e005f350e17,0x930060340e18,0x970061330e19,0x92005e320e19,0x97005f310e1a,0x9b0065310f1a,0xa00066300f1b,0xa100642e0f1c,0xa600662d0f1d,0xa100632c0f1d,0xa200652b101d,0xab006a2b101e,0xa800672a101e,0xa3006429101e,0x9f006128101e,0xa9006628101f,0xa5006327101f,0xaa006927111f,0xa6006626111f,0xa2006325111f,0x9e006024111f,0x9e006223121f,0x93005b23121e,0x8e005822121e,0x82005022121d,0x87005522131d,0x80005123131c,0x73004823131b,0x6b004324131a,0x62003e251319,0x670043251419,0x6e0049261419,0x5f003e261418,0x660044271418,0x560038271417,0x5e003e281417,0x4d0031281416,0x43002a291415,0x3e00282a1514,0x4800302b1514,0x33001f2b1513,0x2500152c1512,0x1100062d1511,0x2800182e1511,0x2e1510,0x2f150f,0x30150f,0x30150e,0x31150d,0x32160c,0x33160b,0x34160a,0x351609,0x361608,0x371607,0x2b002b411802,0x4b0049431804,0x70006b461807]
  | 27 => #[0x770070461808,0x820079471809,0x88007e47180a,0x8c008248180a,0x93008748180b,0x9e009049190c,0xa4009449190d,0xae009c4a190e,0xb500a04a190f,0xb800a34b190f,0xbe00a74b1910,0xc500aa4b1911,0xcf00b04c1912,0xd500b44c1913,0xdc00b74c1914,0xe500bd4c1a15,0xee00c24d1a16,0xf300c34c1a17,0xf500c54d1a17,0xfc00c84d1a18,0xfa00c64c1a18,0x10100c94c1a19,0x10800cb4c1a1a,0x10f00ce4c1a1b,0x11400cf4b1a1c,0x11700d34b1b1c,0x11c00d44a1b1d,0x11a00d2491b1d,0x12200d5491b1e,0x12000d4481b1e,0x11e00d2471b1e,0x12600d5471b1f,0x12400d3461b1f,0x12200d2451b1f,0x12400d7451c1f,0x12200d5441c1f,0x12000d4431c1f,0x11f00d3421c1f,0x11d00d2411c1f,0x11b00d0401c1f,0x11800cf3f1c1f,0x11000cc3f1c1e,0x10d00ca3e1c1e,0x10b00c83d1c1e,0x10000c23c1c1d,0xfd00c03b1c1d,0xf700c03b1d1c,0xf400bd3a1d1c,0xe800b7391d1b,0xdf00b2391d1a,0xdc00af381d1a,0xd300aa381d19,0xd000a7371d19,0xc700a1371d18,0xbe009b371d17,0xb10091361d16,0xa7008b361d15,0x9d0083361d14,0x93007c361d13,0x880074361d12,0x7d006b361d11,0x740063361e10,0x680059361e0f,0x6e005f371e0f]
  | 28 => #[0x620055371e0e,0x540049371e0d,0x45003c371e0c,0x3f0037381e0b,0x2c0025381e0a,0x24001e391e09,0x391e08,0x391e07,0x3a1e06,0x3b1e05,0x3b1e04,0x3c1e03,0x3d1e02,0x3e1e01,0x3e1e00,0x5b0058441f05,0x73006f461f07,0x910088481f0a,0x9b0091491f0b,0xa5009a4a1f0c,0xb000a24b1f0d,0xc000ae4c1f0f,0xc300b14d1f0f,0xd400bc4e1f11,0xd600bf4f1f11,0x4f004c411c06,0x460044411c05,0x3d003c411c04,0x290028401c03,0x1e001d401c02,0x110011401c01,0x401c00,0x3f1c01,0x53004e3f1b08,0x5d00563f1b09,0x67005e3f1b0a,0x7000663f1b0b,0x79006d3f1b0c,0x7e0072401b0c,0x870079401b0d,0x8f0080401b0e,0x970086401b0f,0x9b0089411b0f,0xa3008f411b10,0xbf00a2431a13,0xc700a6431a14,0xc900a9441a14,0xd100ad441a15,0xd300af451a15,0xdb00b3451a16,0xe500b9461a17,0xef00be471a18,0xf800c3481a19,0x10900c74a191b,0x10b00c84b191b,0x11400cb4c191c,0x11600cd4d191c,0x11d00ce4d191d,0x11f00cf4e191d,0x12100d04f191d,0x12800d14f191e,0x12a00d250191e,0x13200cf52181f,0x13400d053181f]
  | 29 => #[0x13600d054181f,0x13800d155181f,0x13700cb56171f,0x13900cb57171f,0x13200cb57171e,0x12b00cb57171d,0x12d00cb58171d,0x12900c557161d,0x12200c457161c,0x11c00c457161b,0x11600c457161a,0x11400c356161a,0x10d00c2561619,0x10b00bd561519,0x10300bc551518,0xfd00bb551517,0xfb00ba541517,0xf500b9541516,0xed00b7531515,0xe400b4521514,0xde00b3521513,0xd600af511512,0xd200aa501412,0xcc00a8501411,0xc900a64f1411,0xc300a44f1410,0xbb009f4e140f,0xb8009d4d140f,0xb2009a4d140e,0xa900954c140d,0xa0008f4b140c,0x9f008d4b130c,0x9600864a130b,0x8c007f49130a,0x820078481309,0x780070471308,0x72006c471307,0x680063461306,0x51004e441304,0x430042431203,0x3b003a421203,0x350034421202,0x240024411201,0x401200,0x3f1200,0x3e1200,0x3c1103,0x3b1103,0x3a1104,0x391105,0x391106,0x381106,0x371107,0x371108,0x361109,0x35100a,0x34100b,0x34100c,0x33100c,0x33100d,0x32100e,0xc000332100f,0x31100f,0x120006310f10]
  | 30 => #[0x30001c310f11,0x20000f300f11,0x380022300f12,0x3f00262f0f13,0x4f00322f0f14,0x5d003c2f0f15,0x5800372f0e15,0x6400402f0e16,0x6a00422e0e17,0x7500492e0e18,0x7f004f2e0e19,0x84004f2e0d1a,0x8900532f0d1a,0x9200572f0d1b,0x9b005b2f0d1c,0x9f005e300d1c,0xa80062300d1d,0xa2005b300c1d,0xa6005e310c1d,0xae0060310c1e,0xb20063320c1e,0xb50065330c1e,0xbd0067330c1f,0xba0061340b1f,0xbe0063350b1f,0xc10064360b1f,0xc40066370b1f,0xbe005e370a1f,0xc1005f380a1f,0xc50060390a1f,0xc800613a0a1f,0xcb00623b0a1f,0xc500623b0a1e,0xc2005a3c091e,0xc5005b3d091e,0xc2005b3e091d,0xc5005c3f091d,0xbd005340081c,0xc0005441081c,0xba005341081b,0xbd005442081b,0xb8005442081a,0xb0004a430719,0xb2004a440719,0xae004a440718,0xa9004a440717,0xac0050450717,0xa70050450716,0xa20050450715,0x9d0050450615,0x990050450614,0x9c0058460614,0x980058460613,0x930058460612,0x8f0058460611,0x860058460510,0x82005846050f,0x7e005846050e,0x79005846050d,0x71005045050c,0x69005045040b,0x65005045040a,0x5c0048440409,0x580048440408]
  | 31 => #[0x540048440407,0x4a003e430406,0x46003e430405,0x380033420304,0x340033420303,0x290024410303,0x250024410302,0x240024410301,0x400300,0x3f0200,0x3e0200,0x3d0201,0x3d0202,0x3c0203,0x3b0203,0x3b0204,0x3a0205,0x390106,0x380106,0x380107,0x370108,0x360109,0x35010a,0x34010a,0x34010b,0x33000c,0x32000c,0x31000d,0x30000e,0x30000f,0x2f000f,0x2e0010,0x2e0011,0x2d0011,0x2c0012,0x2b0013,0x23011c,0x22011c,0x22011d,0x21011d,0x20041f,0x22041e,0x23051e,0x23051d,0x24051d,0x25051d,0x25051c,0x26051c,0x26061c,0x27061b,0x16000228061b,0x28061a,0x29061a,0x2a0619,0x1b00042b0619,0x2b000c2c0718,0x25000a2d0717,0x3300112e0717,0x1e00072e0716,0x1500042f0715,0x29000d300715,0x90000300714,0x24000b310714,0x2d0012320813]
  | 32 => #[0x140004320812,0x290010330812,0x25000f340811,0x21000d350810,0x1d000c36080f,0x27001336090f,0x24001237090e,0x22001238090d,0x38090c,0x21001239090c,0x39090b,0x3a090a,0xe00073b0a09,0x3b0a08,0x3c0a07,0x3c0a06,0x3d0a06,0x3d0a05,0x3d0a04,0x3e0a03,0x3e0b02,0x3f0b01,0x3f0b00,0x400b00,0xe000e400b01,0x190018400c02,0x230021400c03,0x2c0029400c04,0x2700223f0c05,0x31002c3f0c06,0x3b00343f0c07,0x45003c3f0d08,0x4e00433f0d09,0x4e00423e0d0a,0x5700483e0d0b,0x60004e3e0d0c,0x5900473d0d0c,0x61004d3d0d0d,0x6900523d0d0e,0x6e00563c0e0f,0x7100563b0e10,0x79005b3b0e11,0x7400563a0e11,0x7c005c3a0e12,0x770057390e12,0x80005c390e13,0x83005d380e14,0x860061380f14,0x8a0062370f15,0x8e0063360f16,0x970068360f17,0x920064350f17,0x960065340f18,0x9b0066330f19,0x9a0068321019,0x9f006a31101a,0xa4006b30101b,0xa5006a2e101c,0xae00712d111d,0xab006e2c111d,0xa7006b2b111d,0xb000702b111e,0xac006d2a111e,0xa8006a29111e]
  | 33 => #[0xa4006728111e,0xb3007128121f,0xaf006e27121f,0xab006c26121f,0xa7006825121f,0xa3006524121f,0xa7006b24131f,0xa3006723131f,0x98006123131e,0x93005d22131e,0x8c005b22141d,0x85005623141c,0x78004d23141b,0x74004d24151a,0x6c0048251519,0x72004d261519,0x640042261518,0x6a0048271518,0x5b003d271517,0x620043281517,0x520036281516,0x48002f291515,0x43002d2a1614,0x4c00352b1614,0x3800242b1613,0x2c001a2c1612,0x1c000e2d1611,0x2d001d2e1611,0x2e1610,0x2f160f,0x7000130160f,0x30170e,0x31170d,0x32170c,0x33170b,0x34170a,0x35170a,0x351709,0x361708,0x381806,0x391805,0x3a1804,0x3b1803,0x3c1803,0x3c1802,0x3d1801,0x3e1800,0x3d003c421903,0x450044431903,0x4c004a431904,0x590056441905,0x650061451906,0x71006b461907,0x770071461908,0x82007a471909,0x89007f47190a,0x8d008348190a,0x94008848190b,0xa50096491a0d,0xaf009d4a1a0e,0xb600a24a1a0f,0xb900a44b1a0f,0xc000a84b1a10,0xc600ad4b1a11]
  | 34 => #[0xd000b34c1a12,0xd700b64c1a13,0xde00ba4c1a14,0xf400c64c1b17,0xf600c84d1b17,0xfe00cb4d1b18,0xfb00c94c1b18,0x10300cc4c1b19,0x10a00cf4c1b1a,0x11100d14c1b1b,0x11e00d84a1c1d,0x11c00d6491c1d,0x12400d9491c1e,0x12200d8481c1e,0x12000d6471c1e,0x12800d9471c1f,0x12600d8461c1f,0x11d00d4401d1f,0x11a00d33f1d1f,0x11200cf3f1d1e,0x11000cd3e1d1e,0x10d00cc3d1d1e,0x10200c63c1d1d,0xff00c43b1d1d,0xc0009e371e17,0xb20094361e16,0xa9008d361e15,0x9f0085361e14,0x94007e361e13,0x8a0076361e12,0x7f006d361e11,0x460045431d03,0x7e0078471d08,0x890081481d09,0x93008a491d0a,0x9d00934a1d0b,0xa7009b4b1d0c,0xb100a24c1d0d,0xbb00aa4d1d0e,0xc400b14e1d0f,0xcd00b74f1d10,0xd700be501d11,0xe100c5511e12,0xea00cb521e13,0xf300d1531e14,0xfc00d6541e15,0x10500da551e16,0x10e00df561e17,0x11700e3571e18,0x12800ea591e1a,0x13100ed5a1e1b,0x13a00ef5b1e1c,0x14200f2561f1e,0x12e00eb531f1c,0x12400e7521f1b,0x11b00e3511f1a,0x11000dd4f1f19,0x10600d84e1f18,0xfa00d14c1f17,0xf300cd4c1f16,0xe900c74b1f15,0xdd00bf491f14,0xd500ba491f13,0xcb00b3481f12]
  | 35 => #[0xc100ac471f11,0xb700a4461f10,0xab009a451e0f,0xa30094451e0e,0x99008c441f0d,0x8d0081431e0c,0x85007c431f0b,0x780070421e0a,0x590055411e07,0x40003d401e05,0x350033401e04,0x4a0046401e06,0x53004f401e07,0x5d0057401e08,0x660060401e09,0x6f0067401e0a,0x74006c411e0a,0x7c0073411e0b,0x85007a411e0c,0x910084421e0d,0x99008b421e0e,0xa10091421e0f,0xa50094431e0f,0xad009a431e10,0xb800a2441e11,0xc200aa451e12,0xc900ad451d13,0xd300b4461d14,0xdd00bb471d15,0xe700c1481d16,0xee00c5481d17,0xf100c7491d17,0xfa00cc4a1d18,0x10400d14b1d19,0x10600d34c1d19,0x11000d74d1d1a,0x11900db4e1d1b,0x12200df4f1d1c,0x12400e0501d1c,0x12e00e3511d1d,0x12f00e4521d1d,0x13600e3531c1e,0x13800e4541c1e,0x13a00e4551c1e,0x14600e8581c1f,0x14800e8591c1f,0x14600e3591b1f,0x14100e35a1b1e,0x13a00e25a1b1d,0x13100e0591b1c,0x12a00df591b1b,0x12100dd581b1a,0x12000d9581a1a,0x11900d7581a19,0x11700d6571a19,0x11000d5571a18,0x10e00d4561a18,0x10800d2561a17,0xff00cf551a16,0xf700cb541a15,0xee00c7531a14,0xdf00bf521a12,0xc300ad4f190f,0xa700994c190c]
  | 36 => #[0x94008a4a190a,0x3d1702,0x3b1704,0x3a1705,0x381707,0x381708,0x371609,0x36160a,0x35160b,0x11000935160c,0x1f001434160d,0x37002a34160e,0x3f003033160f,0x4c003a331510,0x53003f321511,0x60004a321512,0x6d0053321513,0x730057311514,0x7e005f311515,0x890067311516,0x93006e311517,0x90006a311417,0x9a0071311418,0xa40076311419,0xa8007a321419,0xb1007f32141a,0xba008432141b,0xb7007f32131b,0xc3008633131c,0xcf008c34131d,0xd2008f35131d,0xda009235131e,0xdd009436131e,0xda008f36121e,0xdd009137121e,0xe7009538121f,0xea009639121f,0xed00983a121f,0xf000993b121f,0xef00953c111f,0xf200963d111f,0xf500973e111f,0xf700993f111f,0xf000973f111e,0xef009240101e,0xf2009341101e,0xed009342101d,0xef009443101d,0xeb009444101c,0xe8008d440f1c,0xe3008d450f1b,0xe0008d460f1a,0xd9008d460f19,0xdc008d470f19,0xd30086470e18,0xcd0086470e17,0xc90086480e16,0xc30085480e15,0xbd0084480e14,0xb5007d480d13,0xaf007d480d12,0xaa007c480d11,0xa4007b480d10,0x9e0079480d0f]
  | 37 => #[0x950076470d0e,0x8e0070470c0d,0x88006e470c0c,0x7f0069460c0b,0x790067460c0a,0x6f0060450c09,0x69005d450c08,0x630059450b07,0x580050440b06,0x470043430b04,0x370907,0x21021f,0x22021f,0x22011f,0x23011f,0x23011e,0x24011e,0x25011e,0x25001e,0x26001d,0x27001d,0x28001c,0x29001c,0x2a001b,0x2b001a,0x2c001a,0x2c0019,0x2d0019,0x2e0019,0x2e0018,0x2f0018,0x300017,0x310016,0x310015,0x320015,0x330014,0x340013,0x350012,0x360011,0x360111,0x370110,0x38010f,0x39010e,0x39010d,0x3a010c,0x3b020b,0x3b020a,0x3c020a,0x3c0209,0x3c0208,0x3d0207,0x3e0206,0x3e0205,0x3e0304,0x3f0303,0x3f0302,0x3f0402,0x3f0403,0x3f0404,0x27001a3e0508,0x3100203e0509,0x2d001b3d050a,0x3b00263d060b,0x3a00233c060c]
  | 38 => #[0x4300283c060d,0x4b002c3c060e,0x4b002a3b060f,0x4b00293a0610,0x52002e390711,0x53002d380712,0x5c0031380713,0x5e0031370714,0x57002c360714,0x600030360715,0x59002c350715,0x690037350816,0x6b0037340817,0x6e0037330818,0x680034320818,0x6c0034310819,0x6d0038300919,0x76003c30091a,0x7100382f091a,0x7500392e091b,0x79003a2d091c,0x7300372c091c,0x7a003c2a0a1d,0x740036270a1e,0x740039220c1f,0x7c0040220d1f,0x5c002f220e1c,0x96008548140c,0xa7009249150e,0xb7009b4a1510,0xc600a44b1512,0xcd00a64b1513,0xd300a94b1514,0xdc00af4b1615,0xe500b34c1616,0xe900b44b1617,0xf000b64b1618,0xf700b84b1619,0x10000be4b171a,0xfe00bd4a171a,0x10500be4a171b,0x10c00c04a171c,0x10a00bf49171c,0x10f00c048171d,0x11500c446181e,0x11300c345181e,0x11400c242181f,0x11200c141181f,0x10e00c13e191f,0x10b00bf3d191f,0x10100bb3c191e,0xfe00b93b191e,0xf300b33a191d,0xf500b73a1a1d,0xf200b5391a1d,0xea00b1391a1c,0xe700af381a1c,0xde00aa381a1b,0xdb00a8371a1b,0xd300a3371a1a,0xc6009b361a19,0xbd0096361a18,0xb2008f351b17,0xa90089351b16]
  | 39 => #[0x9f0082351b15,0x95007b351b14,0x8a0073351b13,0x80006a351b12,0x740061351b11,0x690058351b10,0x550048361b0e,0x49003d361c0d,0x37002e361c0c,0x300027371c0b,0x11000b371c0a,0x381c09,0x530051441d04,0x6c0068461d06,0xe300c7521e12,0x14b00f1581e1f,0x14d00f5581f1f,0x14000f1551f1e,0x13700ee541f1d,0x13500ed531f1d,0x12c00ea521f1c,0x12200e6511f1b,0x11900e2501f1a,0x11700e04f1f1a,0x10d00dc4e1f19,0x10b00da4d1f19,0x10400d74d1f18,0x10200d54c1f18,0xf800cf4b1f17,0xf100cb4b1f16,0xe700c54a1f15,0xe500c3491f15,0xdb00bd481f14,0xd300b8481f13,0xc900b1471f12,0xbe00a9461f11,0xb400a1451f10,0xac009b451f0f,0xa80097441e0f,0xa00091441e0e,0x960089431f0d,0x810078421f0b,0x6b0064411e09,0x62005d411e08,0x810077421e0b,0x89007e421e0c,0x950088431e0d,0x9d008e431e0e,0xb0009d441e10,0xba00a5451e11,0xc500ac461e12,0xce00b2471d13,0xd500b6471d14,0xd800b9481d14,0xdf00bd481d15,0xe200bf491d15,0xe900c3491d16,0xf300c94a1d17,0xfd00ce4b1d18,0xff00cf4c1d18,0x10800d44d1d19,0x11200d94e1d1a,0x11b00dc4f1d1b,0x11d00de501d1b]
  | 40 => #[0x12600e1511d1c,0x13100e5531d1d,0x13c00e5561c1e,0x14a00e95a1c1f,0x14800e45a1b1f,0x14200e35b1b1e,0x13300e15a1b1c,0x12300de591b1a,0xf900cc551a15,0x3a1706,0x37160a,0x36160b,0x28001d36160c,0x30002435160d,0x49003934160f,0x540042341510,0x5a0046331511,0x670050331512,0x730059331513,0x7e0061331514,0x78005c321514,0x830064321515,0x8e006b321516,0x980072321517,0x95006e321417,0xa30078331418,0xac007d331419,0xb5008233141a,0xb8008534141a,0xc1008934141b,0xbe008534131b,0xc6008934131c,0xca008b35131c,0xd5009136131d,0xd8009337131d,0xe0009637131e,0xe3009838131e,0xe0009238121e,0xe3009439121e,0xf3009b3c121f,0xf5009c3d121f,0xfa009a40111f,0xfc009a41111f,0xf5009941111e,0xf4009442101e,0xf6009543101e,0xf1009544101d,0xf4009545101d,0xed009545101c,0xec008e460f1c,0xe6008e460f1b,0xe8008f470f1b,0xe2008e470f1a,0xde008e480f19,0xd50087480e18,0xd70087490e18,0xd20087490e17,0xcc0087490e16,0xc60086490e15,0xc00085490e14,0xb8007e490d13,0xb2007e490d12,0xad007d490d11,0xa7007c490d10]
  | 41 => #[0xa1007b490d0f,0x990078480d0e,0x910072480c0d,0x8c0071480c0c,0x83006c470c0b,0x7d006a470c0a,0x740064460c09,0x5e0056450b06,0x53004d440b05,0x3a0904,0x360908,0x33080b,0x21031f,0x23021f,0x24011f,0x26011e,0x26001e,0x28001d,0x29001d,0x2a001c,0x2b001b,0x2c001b,0x2d001a,0x2f0019,0x300018,0x310017,0x320016,0x330015,0x340014,0x350014,0x350013,0x360012,0x370011,0x380111,0x380110,0x39010f,0x3a010e,0x3a010d,0x3b010c,0x3d0209,0x3d0208,0x3f0401,0x700023e0506,0x1c00123e0507,0x2200133d0509,0x30001d3c060b,0x2e001a3b060c,0x3900203b060d,0x4200263b060e,0x4200243a060f,0x430023390610,0x4a0028380711,0x4c0028370712,0x4d0027360713,0x4f0027350714,0x520027340715,0x5c002f330816,0x650033330817,0x5f002f320817,0x620030310818,0x660030300819,0x6700342f0919,0x6b00352e091a,0x6f00362d091b]
  | 42 => #[0x6900322c091b,0x6e00332b091c,0x750038290a1d,0x6f0035280a1d,0x6e0033260a1e,0x770039240b1f,0x710035230b1f,0x6e0034210c1f,0x76003c210d1f,0x690034210d1e,0x5b002c210d1d,0x3d1202,0x5d0058441306,0x690063451407,0x7b0071461409,0x8c007e47140b,0x9d008b48150d,0xad009549150f,0xbd009f4a1511,0xc400a24a1512,0xca00a54a1513,0xd100a74a1514,0xd900ad4a1615,0xe000b04a1616,0xe700b24a1617,0xee00b44a1618,0xf400b64a1619,0xf200b5491619,0xfb00bb49171a,0x10200bd49171b,0x10000bc48171b,0x10800be48171c,0x10500bd47171c,0x10d00bf47171d,0x10b00be46171d,0x11100c244181e,0x11000bf40181f,0x10e00be3f181f,0x10900bd3c191f,0x10600bc3b191f,0xfb00b73a191e,0xf800b539191e,0xed00af38191d,0xf000b3381a1d,0xed00b1371a1d,0xe400ac371a1c,0xe100aa361a1c,0xd800a5361a1b,0xcc009e351a1a,0xc30098351a19,0xbf0095341a19,0xb6008f341a18,0xae008c341b17,0xa50085341b16,0x9b007e341b15,0x900076341b14,0x86006e341b13,0x7a0065341b12,0x6f005c341b11,0x620051341b10,0x5c004d351b0f,0x4d0040351b0e,0x3f0034351c0d,0x381c08]
  | 43 => #[0x391c06,0x3a1c05,0x3d1c01,0x94008b491e0a,0xa8009c4b1e0c,0xb200a34c1e0d,0xc500b24e1e0f,0xd800bf501e11,0x14700f15a1e1e,0x14b00f4571f1f,0x12a00e8511f1c,0x12000e5501f1b,0xed00c74a1e16,0xe600c34a1e15,0xdc00bd491e14,0xd900bb481e14,0xc800af471e12,0xbd00a7461e11,0xb3009f451e10,0x7c0072411d0b,0x840079411d0c,0x900083421d0d,0x980089421d0e,0xa0008f421d0f,0xa40092431d0f,0xac0098431d10,0xb600a0441d11,0xbe00a6441d12,0xc100a8451d12,0x10400d04c1c19,0x10c00d24c1c1a,0x10e00d44d1c1a,0x11700d84e1c1b,0x12000db4f1c1c,0x12200dc501c1c,0x12a00de501c1d,0x12c00df511c1d,0x12d00e0521c1d,0x13500e2521c1e,0x14400e3581b1f,0x13f00e2591b1e,0x13d00dd591a1e,0x13600dc591a1d,0x12f00dc591a1c,0x12d00db581a1c,0x12600da581a1b,0x10d00d0561918,0xf500c8541915,0xec00c4531914,0x70006a461707,0x2b002a411702,0x3d1602,0x3a1605,0x381507,0x371509,0x36150a,0x35150b,0x4000035150c,0x1a000f34150d,0x34002634150e,0x3c002c33150f,0x490037331410,0x50003b321411,0x5d0047321412]
  | 44 => #[0x64004a311413,0x700054311414,0x7b005c311415,0x780058311315,0x830060311316,0x8d0066311317,0x97006d311318,0xa10072311319,0xae007b32131a,0xb3007b32121b,0xbc007f32121c,0xc0008233121c,0xc8008533121d,0xcb008734121d,0xd7008d35121e,0xd3008735111e,0xd6008936111e,0xd9008b37111e,0xe8008d3b101f,0xeb008f3c101f,0xee00903d101f,0xf100913e101f,0xed008a3e0f1f,0xef008b3f0f1f,0xe9008b3f0f1e,0xeb008c400f1e,0xee008c410f1e,0xe9008c420f1d,0xe80086430e1d,0xe40086440e1c,0xe00086450e1b,0xda0086450e1a,0xdc0086460e1a,0xd3007f460d19,0xd5007f470d19,0xcf007f470d18,0xca007f470d17,0xc6007f480d16,0xc1007e480d15,0xbe0077480c15,0xb80077480c14,0xb30077480c13,0xad0076480c12,0xa70076480c11,0xa0006e480b10,0x9a006e480b0f,0x97006c470b0f,0x91006c470b0e,0x8c006b470b0d,0x87006a470b0c,0x7c0061460a0b,0x760060460a0a,0x6d005b450a09,0x670059450a08,0x620056450a07,0x57004f440a06,0x450041430904,0x3a0804,0x390805,0x370707,0x360708,0x350709,0x33070b,0x32070c]
  | 45 => #[0x21001f,0x22001f,0x24001e,0x29001b,0x2f0118,0x2f0117,0x300117,0x310116,0x310115,0x320115,0x330114,0x340213,0x350212,0x360211,0x370210,0x38020f,0x39020e,0x39030d,0x3a030c,0x3b030b,0x3b030a,0x3c030a,0x3c0409,0x3c0408,0x3d0407,0x3e0406,0x3e0405,0x3e0404,0x3f0502,0x3f0602,0x3f0603,0xe000a3f0604,0x1000093e0606,0x2000163e0607,0x2f00233e0708,0x2b001e3d0709,0x3600253d070a,0x3400223c070b,0x3e00293c070c,0x3300203b070c,0x3e00273b070d,0x48002c3b070e,0x4d00303a080f,0x4e0030390810,0x580035390811,0x50002f380811,0x52002f370812,0x5a0035360913,0x63003a360914,0x5d0035350914,0x600035340915,0x630036330916,0x6c003b330917,0x660036320917,0x70003e310a18,0x74003f300a19,0x6e003b2f0a19,0x72003c2e0a1a,0x77003d2d0a1b,0x7100392c0a1b,0x8200452c0b1c,0x7d00422b0b1c,0x77003e2a0b1c,0x8100432a0b1d]
  | 46 => #[0x7c0040290b1d,0x77003c280b1d,0x830045270c1e,0x7e0041260c1e,0x79003e250c1e,0x7e0043210e1f,0x71003b210e1e,0x6b0037200e1e,0x6b003a210f1d,0x630035220f1c,0x5e005a441506,0x6a0064451507,0x7c0072461509,0x8d007f47150b,0x97008748150c,0x9e008d48160d,0xa8009449160e,0xaf009849160f,0xb5009b491610,0xbf00a14a1611,0xc500a44a1612,0xcc00a84a1613,0xd400ae4a1714,0xdb00b14a1715,0xe200b34a1716,0xe900b64a1717,0xf000b84a1718,0xf700bb4a1719,0xf400b9491719,0xf600bd491819,0xfe00bf49181a,0x10500c249181b,0x10300c048181b,0x10a00c248181c,0x10800c147181c,0x10f00c347181d,0x10d00c246181d,0x11500c845191e,0x11300c644191e,0x11100c543191e,0x11100c53e1a1f,0x10e00c33d1a1f,0x10b00c23c1a1f,0x10900c03b1a1f,0x10000bd3b1a1e,0xfe00bb3a1a1e,0xfb00b9391a1e,0xe600b0371b1c,0xe300ae361b1c,0xdb00a9361b1b,0xd700a6351b1b,0xce00a1351b1a,0xc5009b351b19,0xc20098341b19,0xb80092341b18,0x98007c331c15,0x920079341c14,0x880071341c13,0x7c0068341c12,0x71005e341c11,0x640054341c10,0x560048341c0f,0x5e004f351c0f,0x4f0043351c0e]
  | 47 => #[0x1f0017361c0b,0x391d06,0x3a1d05,0x3b1d03,0x3d1d01,0x460045431e03,0x7e0078471e08,0x14900f55a1f1e,0x12800e5511e1c,0x12100e2511e1b,0x11700df501e1a,0x11500dd4f1e1a,0x10c00d94e1e19,0x10a00d74d1e19,0x10200d44d1e18,0x10000d24c1e18,0xf900cf4c1e17,0xf700cd4b1e17,0xe300c1491e15,0xd200b6481e13,0x3f1d02,0x1500143f1d03,0x2600253f1d04,0x3400313f1d05,0x40003c3f1d06,0x490046401d06,0x53004e401d07,0x5c0057401d08,0x65005f401d09,0x6e0066401d0a,0x73006b411d0a,0xc700ab451c13,0xd200b2461c14,0xdc00b8471c15,0xe500be481c16,0xed00c2481c17,0xef00c4491c17,0xf900c94a1c18,0x10200ce4b1c19,0x12800da501b1d,0x12900db511b1d,0x12b00dc521b1d,0x13200dd521b1e,0x13400de531b1e,0x13600df541b1e,0x14000dd571a1f,0x14200dd581a1f,0x14400de591a1f,0x13300d759191d,0x12d00d659191c,0x12b00d658191c,0x12400d558191b,0x11e00d458191a,0x11c00d357191a,0x11500d2571919,0x10b00cb561818,0x10200c9551817,0xfa00c6541816,0xf400c4541815,0xf100c3531815,0xeb00c1531814,0xe900bf521814,0xe200bd521813,0xda00b8511812]
  | 48 => #[0xd700b6501812,0xd100b3501811,0xc700ac4f1710,0xbe00a64e170f,0xbb00a44d170f,0xb500a04d170e,0xac009a4c170d,0xa300934b170c,0x99008c4a170b,0x8f008449170a,0x8b008148170a,0x85007c481709,0x7a0073471608,0x690064461606,0x51004f441604,0x440043431603,0x3c003b421603,0x2b002a411602,0x240024411601,0x3d1502,0x3c1503,0x3b1503,0x3a1504,0x3a1505,0x391506,0x381407,0x371408,0x371409,0x36140a,0x35140b,0x35140c,0x34140c,0x13000934140d,0x2d001f34130e,0x34002533130f,0x460033331310,0x4c0038321311,0x5a0043321312,0x600047311313,0x6d0050311314,0x750054311215,0x80005c311216,0x8a0062311217,0x940068311218,0x9d006e311219,0xa7007232111a,0xb0007632111b,0xb8007a32111c,0xbc007d33111c,0xc4008033111d,0xc8008234111d,0xc4007d34101d,0xcf008235101e,0xd2008436101e,0xd5008537101e,0xdb0083380f1f,0xde0084390f1f,0xe700883c0f1f,0xe500833d0e1f,0xe800843e0e1f,0xeb00843f0e1f,0xe500843f0e1e,0xe70085400e1e,0xea0085410e1e]
  | 49 => #[0xe5007e410d1e,0xe1007e420d1d,0xe4007f430d1d,0xe0007f440d1c,0xdc007f450d1b,0xd80077450c1b,0xd20077450c1a,0xd50077460c1a,0xcf0077460c19,0xd20078470c19,0xcc0077470c18,0xc3006f470b17,0xc0006f480b16,0xbb006f480b15,0xb5006f480b14,0xad0067480a13,0xa80066480a12,0xa20066480a11,0x9d0066480a10,0x980066480a0f,0x950066470a0f,0x8f0065470a0e,0x88005f47090d,0x83005f47090c,0x7a005c46090b,0x75005b46090a,0x6b0057450909,0x660056450908,0x600050450807,0x55004b440806,0x4a0043430805,0x450040430804,0x380035420803,0x270026410702,0x240024410701,0x3e0700,0x3d0701,0x3d0702,0x3c0703,0x3b0603,0x3a0604,0x390605,0x390606,0x380606,0x370607,0x360608,0x350609,0x35050a,0x34050a,0x33050b,0x32050c,0x31050d,0x30050e,0x30040f,0x2f040f,0x2e0410,0x2e0411,0x2d0411,0x2c0412,0x2b0413,0x2b0414,0x2a0314,0x290315,0x280316]
  | 50 => #[0x280317,0x270317,0x270218,0x260218,0x260219,0x250219,0x24021a,0x23021b,0x27011d,0x28011c,0x29011c,0x29011b,0x2a011b,0x2b011a,0x2c0219,0x2d0219,0x2e0218,0x2f0218,0x2f0217,0x300217,0x310216,0x310215,0x320315,0x330314,0x340313,0x350312,0x360411,0x370410,0xb000138040f,0x12000339040e,0x39040d,0x3a040c,0x1600083b050b,0x3b050a,0x1c000d3c050a,0x3c0509,0x3c0508,0x3d0507,0x3d0506,0x3e0605,0x3e0604,0x3f0701,0x3f0702,0x3f0703,0x11000d3f0704,0x1800123e0806,0x26001e3e0807,0x3100263e0808,0x2f00223d0809,0x39002a3d080a,0x3c002b3c090b,0x4600323c090c,0x3c002a3b090c,0x4700313b090d,0x5000373b090e,0x5100363a090f,0x530035390910,0x600040390a11,0x5a003a380a11,0x5c003a370a12,0x5f003b360a13,0x680040360a14,0x62003b350a14,0x65003c340a15]
  | 51 => #[0x6e0042330b16,0x770047330b17,0x720043320b17,0x760044310b18,0x7a0045300b19,0x7400412f0b19,0x7a00482f0c19,0x7f00492e0c1a,0x83004b2d0c1b,0x7e00472c0c1b,0x88004c2c0c1c,0x8300482b0c1c,0x7e00452a0c1c,0x8e00512a0d1d,0x89004d290d1d,0x85004a280d1d,0x8a004c270d1e,0x850048260d1e,0x800045250d1e,0x830047220e1f,0x89004d220f1f,0x840049210f1f,0x780042210f1e,0x7e004821101e,0x79004420101e,0x71004021101d,0x6a003c22101c,0x76004723111c,0x5c003a271218,0x4c002d271217,0x540034281217,0x1200052c1312,0x2d1311,0x34140a,0x3c1502,0x4b0049431604,0x5f005a441606,0x6a0065451607,0x7c0073461609,0x8d008147160b,0x99008a48170c,0x9f008e48170d,0xa9009649170e,0xb0009a49170f,0xb6009e491710,0xc000a44a1711,0xc700a74a1712,0xcf00ad4a1813,0xd600b04a1814,0xdd00b44a1815,0xe400b74a1816,0xeb00b94a1817,0xf200bc4a1818,0xf900bf4a1819,0x10000c349191a,0x10700c649191b,0x10500c448191b,0x10c00c748191c,0x10a00c547191c,0x11200c847191d,0x11000c746191d,0x11600cb441a1e,0x11400c9431a1e,0x10e00c63c1b1f]
  | 52 => #[0x10b00c43b1b1f,0x10300c13b1b1e,0x10000bf3a1b1e,0xfe00bd391b1e,0xf200b7381b1d,0xef00b4371b1d,0xda00a9351c1b,0xd000a4351c1a,0xc7009e351c19,0xc4009b341c19,0xba0095341c18,0xb1008f341c17,0xa70088341c16,0x9d0080341c15,0x660056341d10,0x58004a341d0f,0x5f0051351d0f,0x510045351d0e,0x410036351d0d,0x390030361d0c,0x22001a361d0b,0x15000f371d0a,0x381d09,0x381d08,0xfd00d8541f15,0x14900f0571e1f,0x14000ee561e1e,0x13e00ed551e1e,0x13500ea541e1d,0x13300e9531e1d,0x12a00e6521e1c,0x11f00e1501e1b,0x10e00da4f1e19,0x3f003d401d05,0x350033401d04,0x7b0071411c0b,0x830078411c0c,0x8f0082421c0d,0x970088421c0e,0x9f008e421c0f,0xa30091431c0f,0xaa0096431c10,0xb5009f441c11,0xbd00a4441c12,0xc000a6451c12,0xf700c64a1b18,0x10000cb4b1b19,0x10c00d04d1b1a,0x11500d44e1b1b,0x11e00d74f1b1c,0x12000d8501b1c,0x13000d9521a1e,0x13200d9531a1e,0x13400da541a1e,0x13d00dc551a1f,0x13e00dc561a1f,0x13f00d858191f,0x14100d859191f,0x13a00d859191e,0x13100d159181d,0x12b00d159181c,0x12900d158181c,0x12200d058181b,0x11c00cf58181a]
  | 53 => #[0x11300cd571819,0x11100cd561819,0xf200c1541715,0xea00bd531714,0xd800b5511712,0xd600b4501712,0xd000b1501711,0x8e008349160a,0x3d1402,0x3a1305,0x381307,0x371309,0x36130a,0x35130b,0x35130c,0x34130c,0x34120d,0x28001a34120e,0x30002033120f,0x420030331210,0x490034321211,0x57003f321212,0x5d0043311213,0x660048311114,0x710050311115,0x7c0058311116,0x86005e311117,0x900064311118,0x960065311019,0xa3006d32101a,0xac007132101b,0xb4007532101c,0xb8007733101c,0xb40072330f1c,0xbc0075330f1d,0xbf0077340f1d,0xcb007c350f1e,0xce007e360f1e,0xcd0079370e1e,0xd4007b370e1f,0xd7007c380e1f,0xda007e390e1f,0xdd007f3a0e1f,0xe000803b0e1f,0xde007a3c0d1f,0xe1007b3d0d1f,0xe4007c3e0d1f,0xe6007d3f0d1f,0xe0007d3f0d1e,0xde0076400c1e,0xe10076410c1e,0xdd0076420c1d,0xdf0077430c1d,0xd7006f440b1c,0xd4006f450b1b,0xce006f450b1a,0xd1006f460b1a,0xc70066460a19,0xca0067470a19,0xc40067470a18,0xbf0066470a17,0xbc0067480a16,0xb70067480a15,0xb40066480915]
  | 54 => #[0xaf0066480914,0xaa0066480913,0xa50066480912,0xa00066480911,0x980066480810,0x93006648080f,0x90005f47080f,0x8b005f47080e,0x86005f47080d,0x81005f47080c,0x76005846070b,0x71005846070a,0x680050450709,0x630050450708,0x5f0050450707,0x540048440706,0x43003e430604,0x3a0504,0x390505,0x370407,0x360408,0x350409,0x33040b,0x32040c,0x25021e,0x25021d,0x26021d,0x27021d,0x28021c,0x29021c,0x29021b,0x2a031b,0x2b031a,0x2c0319,0x2d0319,0x2e0418,0xf00012f0418,0x2f0417,0x90000300417,0x310416,0x310415,0x320415,0x330414,0x220009340513,0x200009350512,0x200009360511,0x20000a370510,0x20000b38050f,0x2c001438060f,0x2c001539060e,0x1b000a39060d,0x1d000d3a060c,0x2000103b060b,0x3b060a,0x2300143c060a,0x18000e3c0709,0x3c0708,0x3d0707,0x3d0706,0x15000e3e0706,0x3e0705,0x3e0704,0x3e0703,0x3f0802]
  | 55 => #[0x3f0801,0x3f0800,0x3f0902,0x3f0903,0x1500123f0904,0x22001d3f0905,0x1b00153e0906,0x2900213e0907,0x36002c3e0a08,0x3500293d0a09,0x3f00313d0a0a,0x3f002f3c0a0b,0x4900363c0a0c,0x40002e3b0a0c,0x4a00353b0a0d,0x54003b3b0a0e,0x59003f3a0b0f,0x5b003f390b10,0x640045390b11,0x5e003f380b11,0x610040370b12,0x680045360c13,0x71004b360c14,0x6b0046350c14,0x6f0047340c15,0x730048330c16,0x7c004d330c17,0x770049320c17,0x800050310d18,0x840051300d19,0x7f004e2f0d19,0x8900512d0d1b,0x84004d2c0d1b,0x9300582c0e1c,0x8f00552b0e1c,0x8a00512a0e1c,0x9400572a0e1d,0x8f0053290e1d,0x8b0050280e1d,0x900052270e1e,0x910055260f1e,0x8d0051250f1e,0x970057250f1f,0x94005723101f,0x8f005322101f,0x8a005021101f,0x90005621111f,0x84004e21111e,0x7f004a20111e,0x77004621111d,0x75004722121c,0x7b004c23121c,0x6d004323121b,0x65003e24121a,0x5d0039251219,0x690044261319,0x5a0039261318,0x61003f271318,0x510033271317,0x590039281317,0x48002c281316,0x3e0025291315,0x33001d2a1314,0x3e00272b1314]
  | 56 => #[0x2500132b1313,0x1d000e2c1412,0x2d1411,0x2100122e1411,0x2e1410,0x2f140f,0x30140f,0x30140e,0x31140d,0x32150c,0x33150b,0x34150a,0x351509,0x361508,0x381506,0x391505,0x401600,0x4b0049431704,0x5f005b441706,0x6b0065451707,0x76006f461708,0x7d0074461709,0x88007d47170a,0x8f008347180b,0x99008b48180c,0xa0009048180d,0xaa009749180e,0xb1009c49180f,0xb800a0491810,0xc100a64a1811,0xc800aa4a1812,0xd700b34a1914,0xde00b74a1915,0xe500ba4a1916,0xec00bd4a1917,0xf300c04a1918,0xfb00c24a1919,0xf800c1491919,0x10900ca491a1b,0x10700c8481a1b,0x10e00cb481a1c,0x10c00ca471a1c,0x11400cc471a1d,0x11200cb461a1d,0x11800cc451a1e,0x11e00d0431b1f,0x11c00cf421b1f,0x11a00ce411b1f,0x11800cc401b1f,0x11600cb3f1b1f,0x11300c93e1b1f,0x11100c73d1b1f,0x10300c23a1c1e,0x10000c0391c1e,0xf400ba381c1d,0xf200b8371c1d,0xe900b3371c1c,0xe600b1361c1c,0xdd00ac361c1b,0xb30091341d17,0xa9008a341d16,0x9f0083341d15,0x9a007f331d15,0x94007b341d14]
  | 57 => #[0x890073341d13,0x7e006a341d12,0x720060341d11,0x391e06,0x3a1e05,0x3b1e03,0x3d1e01,0xe200c7511f12,0xf400d3531f14,0xa70095441d0f,0x9f0090441d0e,0x940086431d0d,0x8c0080431d0c,0x800076421d0b,0x78006f421d0a,0x6a0064411d09,0x62005c411d08,0x590054411d07,0x490045401c06,0x52004e401c07,0x5c0056401c08,0x65005e401c09,0x6e0065401c0a,0x72006a411c0a,0xb4009d441b11,0xbc00a2441b12,0xbe00a4451b12,0xc600a9451b13,0xd000b0461b14,0xda00b6471b15,0xe400bc481b16,0xeb00bf481b17,0xed00c1491b17,0x10a00cd4d1a1a,0x11300d04e1a1b,0x11c00d34f1a1c,0x11e00d4501a1c,0x12500d6501a1d,0x12700d6511a1d,0x12900d7521a1d,0x13100d554191e,0x13f00d259181f,0x13800d259181e,0x12800cb59171c,0x12700cb58171c,0x12000ca58171b,0x11a00ca58171a,0x11100c8571719,0x10900c7561718,0x10700c2561618,0xf000bd541615,0xe800ba531614,0x3d1302,0x3a1205,0x381207,0x371209,0x36120a,0x35120b,0x35110c,0x34110d,0x23001534110e,0x2b001c33110f,0x3f002c331110,0x450030321111]
  | 58 => #[0x500037321012,0x55003b311013,0x620044311014,0x6e004c311015,0x790053311016,0x83005a311017,0x7f0055310f17,0x89005b310f18,0x920060310f19,0x9f0068320f1a,0xa8006c320f1b,0xa40066320e1b,0xac006a320e1c,0xb0006c330e1c,0xb8006f330e1d,0xbb0071340e1d,0xc60076350e1e,0xc1006f350d1e,0xc50071360d1e,0xc80073370d1e,0xd300713a0c1f,0xd600723b0c1f,0xd900733c0c1f,0xdc00743d0c1f,0xd9006d3e0b1f,0xdc006d3f0b1f,0xd6006d3f0b1e,0xd9006e400b1e,0xdb006e410b1e,0xd60066410a1e,0xd30066420a1d,0xd50066430a1d,0xd20066440a1c,0xcf0066450a1b,0xca005d45091b,0xc5005d45091a,0xc7005d46091a,0xc2005d460919,0xc5005f470919,0xc0005f470918,0xb6005f470817,0xb40066480816,0xb00066480815,0xab0066480814,0xa20066480713,0x9e0066480712,0x990066480711,0x950066480710,0x90006648070f,0x8d005f47070f,0x88005f47070e,0x81005f47060d,0x7c005f47060c,0x74005846060b,0x6f005846060a,0x660050450609,0x620050450608,0x5c0050450507,0x520048440506,0x43003e430504,0x3a0304,0x390305,0x370307,0x360208]
  | 59 => #[0x350209,0x33020b,0x23021e,0x24031e,0x25031e,0x25031d,0x26031d,0x26041d,0x27041d,0x28041c,0x29041c,0x29041b,0x2a041b,0x2b041a,0x900002c0519,0x2400072d0519,0x1f00052e0518,0x2e000c2f0518,0x1a00042f0517,0x2b000b300517,0x380014310616,0x28000c310615,0x350013320615,0x330013330614,0x310012340613,0x2f0012350612,0x37001a360711,0x35001a370710,0x34001b38070f,0x33001c39070e,0x24001239070d,0x2500143a070c,0x2c001c3b080b,0x1b000f3b080a,0x2d001f3c080a,0x1e00133c0809,0x3c0808,0xe00083d0807,0x3d0806,0x3e0905,0x3e0904,0x3f0a01,0x3f0a02,0x3f0a03,0x1700143f0a04,0x20001a3e0b06,0x2d00263e0b07,0x38002e3e0b08,0x37002c3d0b09,0x4100343d0b0a,0x4400363c0c0b,0x4f003d3c0c0c,0x4600353b0c0c,0x50003d3b0c0d,0x5a00433b0c0e,0x5c00433a0c0f,0x5f0044390c10,0x6b004e390d11,0x650048380d11,0x680049370d12,0x6c004a360d13,0x750050360d14,0x6f004b350d14,0x73004c340d15]
  | 60 => #[0x7c0053330e16,0x850058330e17,0x800054320e17,0x840056310e18,0x890057300e19,0x8400532f0e19,0x8900552e0e1a,0x93005c2d0f1b,0x8e00592c0f1b,0x98005e2c0f1c,0x94005b2b0f1c,0x8f00572a0f1c,0x99005d2a0f1d,0x950059290f1d,0x95005c28101d,0x9b005e27101e,0x97005b26101e,0x92005725101e,0x9d005d25101f,0x98005a24101f,0x99005c23111f,0x95005922111f,0x95005b21121f,0x8a005421121e,0x85005020121e,0x7d004c21121d,0x82005121131d,0x7b004d22131c,0x5f005b441806,0x6b0066451807,0x7e0075461809,0x9a008d48190c,0xa1009148190d,0xab009949190e,0xb2009d49190f,0xb900a2491910,0xc200a84a1911,0xc900ac4a1912,0xd000b04a1913,0xe000b94a1a15,0xe700bd4a1a16,0xee00c04a1a17,0xf500c34a1a18,0xfd00c64a1a19,0x11100cf481b1c,0x10f00cd471b1c,0x11600d0471b1d,0x11400cf461b1d,0x11a00d0451b1e,0x11800cf441b1e,0x11600cd431b1e,0x11600cd3e1c1f,0x11300cb3d1c1f,0x11000ca3c1c1f,0x10e00c83b1c1f,0x10500c43b1c1e,0xeb00b7371d1c,0xe800b4361d1c,0xdf00af361d1b,0xdc00ac351d1b,0xd300a7351d1a,0xc900a1351d19,0xc6009e341d19,0xbc0098341d18]
  | 61 => #[0x680058341e10,0x5a004c341e0f,0x610053351e0f,0x530047351e0e,0x430038351e0d,0x3b0032361e0c,0x25001d361e0b,0x190013371e0a,0x40001381e09,0x381e08,0x94008c491f0a,0xa9009d4b1f0c,0xb200a54c1f0d,0xc600b34e1f0f,0xd900c1501f11,0xec00c54a1d16,0xe400c14a1d15,0xda00bb491d14,0xd000b4481d13,0xc600ad471d12,0xbc00a6461d11,0xb2009e451d10,0xaa0098451d0f,0x3f003c401c05,0x340033401c04,0x5b0055401b08,0x64005d401b09,0x6d0064401b0a,0x720069411b0a,0x7a0070411b0b,0x820076411b0c,0x8e0080421b0d,0x960086421b0e,0x9e008c421b0f,0xa1008f431b0f,0xa90095431b10,0xc500a7451a13,0xcf00ad461a14,0xd800b3471a15,0xe200b9481a16,0xe900bc481a17,0xec00be491a17,0xff00c74b1a19,0x11100cc4e191b,0x11a00cf4f191c,0x11c00d050191c,0x12300d150191d,0x12500d251191d,0x12700d352191d,0x12e00d452191e,0x13000d453191e,0x13d00d258181f,0x13c00cc59171f,0x13500cc59171e,0x12f00cc59171d,0x12c00c559161d,0x12600c559161c,0x12400c558161c,0x11e00c458161b,0x11800c458161a,0x10f00c3571619,0x10500bc561518,0xef00b8541515,0xe600b6531514]
  | 62 => #[0x88007c48130a,0x6e0067461307,0x2a0029411202,0x3a1105,0x381107,0x371109,0x36100a,0x35100b,0x35100c,0x34100d,0x1d001034100e,0x26001633100f,0x360023330f10,0x3c0027320f11,0x4c0033320f12,0x510036310f13,0x5e003f310f14,0x6a0047310f15,0x660043310e15,0x70004a310e16,0x7b0050310e17,0x8e005b310e19,0x97005d320d1a,0x9f0060320d1b,0xa70064320d1c,0xab0066330d1c,0xb30069330d1d,0xb6006b340d1d,0xb10064340c1d,0xbc0068350c1e,0xc0006a360c1e,0xc3006c370c1e,0xc70067380b1f,0xca0068390b1f,0xce00633c0a1f,0xd100643d0a1f,0xd400643e0a1f,0xd600653f0a1f,0xd100653f0a1e,0xce005d40091e,0xd0005d41091e,0xcd005d42091d,0xd0005d43091d,0xc7005444081c,0xc4005445081b,0xc0005445081a,0xc2005846081a,0xb80058460719,0xba005f470719,0xb6005f470718,0xb1005f470717,0xb00066480716,0xab0066480715,0xa60066480615,0xa20066480614,0x9e0066480613,0x9a0066480612,0x950066480611,0x8d0066480510,0x89006648050f,0x85005f47050f,0x81005f47050e,0x7d005f47050d,0x79005f47050c]
  | 63 => #[0x6e005846040b,0x6a005846040a,0x620050450409,0x5e0050450408,0x5a0050450407,0x500048440406,0x41003e430304,0x3a0204,0x390205,0x370107,0x360108,0x350109,0x33010b,0x21041f,0x22041f,0x23041e,0x24041e,0x25051e,0x26051d,0x17000227051d,0x9000028051c,0x3b001029061c,0x29000929061b,0x36000e2a061b,0x31000d2b061a,0x2c000b2c0619,0x3800112d0619,0x4200192e0718,0x4b001e2f0718,0x3e00182f0717,0x47001d300717,0x44001d310716,0x360015310715,0x41001c320715,0x3e001b330714,0x430022340813,0x410022350812,0x3e0021360811,0x3c0021370810,0x3a002238080f,0x40002738090f,0x3e002839090e,0x31001f39090d,0x30001f3a090c,0x3000213b090b,0x2100153b090a,0x3100233c090a,0x26001c3c0a09,0x13000b3c0a08,0x1800113d0a07,0x1e00183e0a06,0x400023e0a05,0x3e0a04,0x3f0b02,0x3f0c02,0x3f0c03,0x1a00173f0c04,0x22001d3e0c06,0x2f00283e0c07,0x3b00333e0d08,0x3b00313d0d09,0x4600393d0d0a,0x4700393c0d0b,0x5100403c0d0c]
  | 64 => #[0x4800383b0d0c,0x5300403b0d0d,0x5c00473b0d0e,0x62004b3a0e0f,0x65004b390e10,0x6e0052390e11,0x68004c380e11,0x6b004d370e12,0x6f004f360e13,0x790054360e14,0x770054350f14,0x7b0056340f15,0x7f0057330f16,0x89005d330f17,0x840059320f17,0x8d005c300f19,0x8d005e2f1019,0x9700622d101b,0x93005e2c101b,0x9d00642c101c,0x9800602b101c,0x94005d2a101c,0xa200682a111d,0x9e006529111d,0x9a006128111d,0xa0006427111e,0x9c006026111e,0x97005d25111e,0x9a005f22121f,0x9f006422131f,0x9b006121131f,0x8f005921131e,0x8a005520131e,0x87005621141d,0x7f005222141c,0x60005c441906,0x6c0067451907,0x7e0076461909,0x90008447190b,0xa20093481a0d,0xac009a491a0e,0xb3009f491a0f,0xba00a3491a10,0xc400aa4a1a11,0xcb00ae4a1a12,0xd200b24a1a13,0xd900b64a1a14,0xf000c34a1b17,0xfe00c94a1b19,0x10b00cd491b1b,0x10900cc481b1b,0x11600d3461c1d,0x11c00d4451c1e,0x11a00d3441c1e,0x11800d1431c1e,0x11300cd3c1d1f,0x11000cc3b1d1f,0x10800c83b1d1e,0x10500c63a1d1e,0x10200c4391d1e,0xf700bd381d1d,0xf400bb371d1d,0xb50094341e17,0xab008d341e16]
  | 65 => #[0xa00085341e15,0x9c0081331e15,0x96007d341e14,0x8b0075341e13,0x80006c341e12,0x740062341e11]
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
  k < 4166 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4160 : ∀ i : Fin 6, validPacked (4160+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4166) : validPacked i := by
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

def localPhase0 : Phase := ⟨192,32,288,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x19001900180018001700160016001500140013001200110010000f000e000e,0x2300220022002100200020001f001f001e001d001d001c001c001b001b001a,0x28002800280027002700270027002700260026002500250025002400240024,0x3100310030002f002e002e002e002d002c002b002a002a0029002800280028,0x3c003b003a0039003900380038003700360036003500350034003400330032,0x4900480047004600450044004300420042004100410040003f003e003d003d,0x560055005400530052005200510050004f004f004e004d004c004b004b004a,0x6100600060005f005e005d005c005c005b005a005900590058005700560056,0x710070006f006e006d006c006b006a00690068006700660065006400630062,0x7d007c007b007b007a00790078007700760075007500740074007300730072,0x86008500850085008400840083008300820082008100810080007f007e007e,0x8c008b008b008a008a008a008a008a00890088008700870087008700860086,0x9500940093009200920091009100910090008f008e008e008d008d008d008b,0xa200a200a100a0009f009e009d009c009b009a009900980097009700960096,0xb100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a400a3,0xbf00be00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b1,0xcc00cc00cb00cb00ca00c900c900c800c700c600c500c400c300c200c100c0,0xd800d700d600d600d500d400d300d200d100d100d100d000d000cf00ce00cd,0xe200e100e000e000e000df00df00de00dd00dc00db00da00da00d900d800d8,0xec00ec00eb00ea00ea00e900e900e800e700e600e600e500e500e400e400e3,0xf800f700f600f500f500f400f300f300f200f200f100f000ef00ee00ed00ec,0x1030103010201010100010000ff00fe00fe00fd00fd00fc00fb00fa00f900f9,0x1110110010f010e010d010c010b010a01090109010801070106010501050104,0x120011f011e011d011c011b011a011901180117011601150114011301120111,0x12e012e012d012c012b012a012a012901280127012601250124012301220121,0x13a01390139013801370137013601360135013501340133013201310130012f,0x1400140014001400140013f013f013f013e013e013e013d013c013b013b013b,0x146014601450144014301430142014201410141014101410140014001400140,0x1530152015101500150014f014e014e014d014c014b014a0149014901480147,0x16201610160015f015e015e015d015c015b015a015901580157015601550154,0x170016f016e016d016c016c016b016a01690168016701660165016401640163,0x17c017b017b017a017901780177017701760175017401740173017201710170,0x189018901880188018701860185018401830182018101810180017f017e017d,0x19601950195019401930192019101910190018f018e018d018d018c018b018a,0x1a101a0019f019f019e019e019e019d019c019b019b019a0199019801970197,0x1a701a701a701a601a601a601a501a501a401a301a301a301a201a201a201a1,0x1b301b201b101b001af01ae01ad01ac01ab01ab01aa01aa01a901a901a901a8,0x1c001c001bf01be01bd01bc01bb01ba01b901b801b801b701b601b501b401b4,0x1cf01ce01cd01cc01cb01ca01c901c801c701c701c601c501c401c301c201c1,0x1de01dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf,0x1e901e901e801e801e701e601e601e501e501e401e301e201e101e001df01df,0x1f401f301f301f301f201f101f001f001ef01ef01ef01ee01ed01ec01eb01ea,0x1fd01fc01fb01fb01fa01fa01fa01f901f801f701f701f601f601f501f401f4,0x2070207020602050205020402040203020202010201020001ff01ff01fe01fe,0x2120211021102100210020f020e020e020d020c020b020b020a020a02090208,0x21d021d021c021b021a02190218021702170216021602150214021402130213,0x22902280227022602260225022402230223022202210220021f021f021e]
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

def localPhase1 : Phase := ⟨192,32,300,12⟩
def refs1 : Array ℕ := #[0x22c022b022b000b000a0009000800070006000500040004000300020001022a,0x1900190018001800170016001602340233023202310230022f022e022d022d,0x2300220022002100200020001f001f001e001d001d001c001c001b001b001a,0x237023702370027002702360027002702350026002500250025002400240024,0x3100310030002f002e002e002e0238002b002b002900290029023702370237,0x239003b003a0039003900380038003700360036003500350034003400330032,0x4900480240004600450045023f023e023e023d023d0040023c023b003d023a,0x560055005400530052005200510050004f004f004e004d004c004b004b0241,0x24200600060005f005e005d005c005c005b005a005900590058005700560056,0x710070006f006e006d024d024c024b024a0249024802470246024502440243,0x255025402530253025202510250024f024e0075007500740074007300730072,0x25a025902590259025800840083008300820082008100810080025702560256,0x25e025d025d025c025c008a008a008a00890089025b025b025b025b025a025a,0x26602650264026302630262009100910090026102600260025f025f025f025d,0x27102710270026f026e026d026c026b009b009a026a02690268026802670267,0x27f027e027d027c027b027a0279027802770276027500a60274027302730272,0x28e028d028d028c028b028a0289028802870286028502840283028202810280,0x29c029b029a029a02990298029802970296029502940293029202910290028f,0x2a602a502a402a402a302a302a202a102a002a002a0029f029f029e029e029d,0x2b102b002af02ae02ae02ad02ad02ac02ab02aa02aa02a902a802a702a602a6,0x2bc02bb02ba02b902b902b802b802b702b602b502b402b302b302b202b202b1,0x2c702c602c502c402c402c302c202c202c102c102c002bf02be02bd02bd02bc,0x2d302d302d202d102d002d002cf02ce02ce02cd02cd02cc02cb02ca02c902c8,0x2e102e002df02de02dd02dc02db02da02d902d902d802d702d602d502d502d4,0x2f002ef02ee02ed02ec02eb02ea02e902e802e702e602e502e402e302e202e1,0x2fe02fe02fd02fc02fb02fa02fa02f902f802f702f602f502f402f302f202f1,0x30b030a030a03090308030803070306030503050304030303020301030002ff,0x1410141014101410141014101410141030e030e030e030e030d030c030c030c,0x1460146014501440311031103100310030f030f030f030f030f030f030f030f,0x3150314031303120150014f014e014e014d014c014b014a0149014901480147,0x323032203210320031f031f031e031d031d031c031b031a0319031803170316,0x3300330032f032e032d032d032c032b032a0329032803270326032503250324,0x33c033b033b033a033903380337033703360335033403340333033203310330,0x349034903480348034703460345034403430342034103410340033f033e033d,0x3550354035403530352035103500350034f034f034e034d034d034c034b034a,0x3600360035f035f035e035d035d035c035b035a035a03590358035703560356,0x365036503650364036403640363036303620362036203620361036103610360,0x36f036e036d036c036b036a0369036903680368036703670366036603660365,0x37c037c037b037a037903780377037603750374037403730372037103700370,0x38b038a03890388038703860385038403830383038203810380037f037e037d,0x3990398039703960395039403930393039203910390038f038e038d038c038b,0x3a403a403a303a303a203a103a103a003a0039f039e039d039c039b039a039a,0x3b003af03af03af03ae03ad03ac03ac03ab03aa03aa03a903a803a703a603a5,0x1fe03b803b703b703b603b603b603b503b403b303b303b201f603b103b003b0,0x2070207020703bf03bf03be03be03bd03bc03bb03bb03ba03b903b901fe01fe,0x2120211021103c703c703c603c503c503c403c303c203c203c103c103c00208,0x21d021d021c03d003cf03ce03cd03cc03cc03cb03cb03ca03c903c903c80213,0x22a03d803d703d603d503d503d403d303d203d203d102210220021f021f021e]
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

def localPhase2 : Phase := ⟨192,32,312,24⟩
def refs2 : Array ℕ := #[0xd000c000c000b000a0009000800070006000500040004000300020001022a,0x19001900180018001700160016001500140013001200110010000f000e000e,0x2300220022002100200020001f001f001e001d001d001c001c001b001b001a,0x28002800280027002700270027002700260026002500250025002400240024,0x3dc03dc03db03da03d903d903d9002d002c002c002a002a002a002800280028,0x3e703e603e503e403e403e303e303e203e103e103e003e003df03df03de03dd,0x3f303f203f103f003ef03ef03ee03ed03ed03ec03ec03eb03ea03e903e803e8,0x22a000103fe03fd03fc03fc03fb03fa03f903f903f803f703f603f503f503f4,0x40904080408040704060405040404040403040204010401040003ff022a022a,0x419041804170416041504140413041204110410040f040e040d040c040b040a,0x426042504240423042204210420041f041e041d041d041c041c041b041b041a,0x42f042e042e042e042d042d042c042c042b042b042a042a0429042804270427,0x4350434043404330433043204320432043104310430043004300430042f042f,0x43e043d043c043b043b043a043a043a04390438043704370436043604360434,0x44b044b044a04490448044704460445044404430442044104400440043f043f,0x38b038c038d0454038f045304520392039304510450044f044e044d044d044c,0x45b037f037f045a0459038203830458038403850457045604550389038a038b,0x46804680467046704660465046504640463046204610460045f045e045d045c,0x47404730472047104700470046f046e046d046d046d046c046b046a046a0469,0x47e047d047c047c047c047b047b047a04790478047704760476047504740474,0x488048704860485048504840484048304820481048104800480047f047f047e,0x4930492049104900490048f048e048e048d048d048c048b048a048904890488,0x49f049f049e049d049c049c049b049a049a0499049904980497049604950494,0x4ad04ac04ab04aa04a904a804a704a604a504a504a404a304a204a104a104a0,0x4bc04bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae04ad,0x4ca04ca04c904c804c704c604c604c504c404c304c204c104c004bf04be04bd,0x4d604d504d504d404d304d304d204d204d104d104d004cf04ce04cd04cc04cb,0x30f030f030f030f030f030f030f030f04d804d804d804d8031004d704d704d7,0x1460146014501440311031103100310030f030f030f030f030f030f030f030f,0x4e504e404e304e204e204e104e004e004df04de04dd04dc04db04db04da04d9,0x4f304f204f104f004ef04ef04ee04ed04ed04ec04eb04ea04e904e804e704e6,0x50004ad04ff04fe04fd04fd04fc04fb04fa04f904f804f704f604f504f504f4,0x50c050b050b050a050905080507050705060505050405040503050205010500,0x519051905180518051705160515051405130512051105110510050f050e050d,0x5260525052505240523052205210520051f051f051e051d051d051c051b051a,0x5300530052f052f052e052e052e052d052c052b052b052a0529052805270527,0x537053705370536053605350534053405330533053305330532053205310530,0x5410540053f053e053d053c053b053b053a053a053905390538053805380537,0x54e054e054d054c054b054a0549054805470546054605450544054305420542,0x55a05590558045504560457055705560555055505540553055205510550054f,0x5660565056405630562056105600560055f03910453055e055d055c055b055a,0x3a403a403a303a3056e056d056d056c056c056b056a05690568039b05670567,0x5740573057303af03ae03ad03ac03ac03ab03ab03ab057205710570056f03a5,0x57805770576057603b603b603b603b503b403b303b303b203b2057505740574,0x57a057a057a0579057903be03be03bd03bc03bb03bb03ba03b903b905780578,0x57d057c057c03c703c703c603c503c503c403c303c203c203c103c103c0057b,0x21d021d021c03d003cf03ce03cd03cc03cc03cb03cb03ca03c903c903c803c8,0x22a03d803d703d603d503d503d403d303d203d203d102210220021f021f021e]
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

def localPhase3 : Phase := ⟨192,32,336,12⟩
def refs3 : Array ℕ := #[0x22c022b022b058705860585058405830582058105800580057f057e00550056,0x58d058d058c058c058b058a058a023402330589023102300588022e022d022d,0x597059605960595059405940593059305920591059105900590058f058f058e,0x28002802370027002702360236023602350235059905990599059805980598,0x3dc03dc03db03da03d903d903d9002d002c002c002a002a002a002800280237,0x23903e603e503e403e403e303e303e203e103e103e003e003df03df03de03dd,0x3f303f203f103f003ef0045023f023e023e023d023d059a023c023b023a023a,0x22a000103fe03fd03fc03fc03fb03fa03f903f903f803f703f603f503f503f4,0x40904080408040704060405040404040403040204010401040003ff022a022a,0x4190418041704160415059e059d059c059b0410040f040e040d040c040b040a,0x42604250424042405a305a205a105a0059f041d041d041c041c041b041b041a,0x42f042e042e042e05a605a605a505a505a405a4042a042a0429042804270427,0x435043404340433043304330433043305a805a805a705a704300430042f042f,0x5af05ae05ad05ac043b043a043a043a043905ab05aa05aa05a905a905a90434,0x5bb05bb05ba05b905b805b705b605b505b405b3044205b205b105b105b005b0,0x1cf01d001d105c401d3039005c305c201d805c105c005bf05be05bd044d05bc,0x5ca05c905c905c805c701c601c705c601c801c903860387038805c501ce01cf,0x5d705d705d605d605d505d405d405d305d205d105d005cf05ce05cd05cc05cb,0x5e305e205e105e105e005df05de05dd05dc05dc05dc05db05db05da05d905d8,0x5ee05ed05ec05eb05eb05ea05ea05e905e805e705e705e605e505e405e305e3,0x5f805f805f705f605f505f405f405f305f205f105f105f005f005ef05ef05ee,0x603060206010600060005ff05fe05fe05fd05fd05fc05fb05fa05f905f905f8,0x60e060e060d060c060b060b060a060906090608060806070606060506040604,0x1700171061a061906180617061606150614061406130612061106100610060f,0x629062806270626062506240623062206210620061f061e061d061c061b0170,0x637063706360635063406330633063206310630062f062e062d062c062b062a,0x4d604d504d504d404d304d304d204d2063e063e063d063c063b063a06390638,0x141014101410141014101410141014104d804d804d804d8031004d704d704d7,0x64406430642064106400640063f030d01400140014001400140014001400140,0x6510650064f064e064e064d064c064c064b064a064906480647064706460645,0x65f065e065d065c065b065b065a065906590658065706560655065406530652,0x11102e1066b066a066906690668066706660665066406630662066106610660,0x67606750675067406730672067106710670066f066e066e066d066c01100111,0x68306830682068206810680067f067e067d067c067b067b067a067906780677,0x68e068d068d047205df068c068b068a06890689068806870687068606850684,0x6990699069806980697069606960695069406930693069206910690068f068f,0x69f069f069e069d069d069d069c069c069b069b069b069b069a069a069a0699,0x6aa06a906a806a706a606a506a406a306a206a206a106a106a006a006a0069f,0x6b706b706b606b506b406b306b206b106b006af06af06ae06ad06ac06ab06ab,0x27f00b200b300b400b500b600b700b80289028906bc06bb06ba00be06b906b8,0x6c406c306c206c106c006bf00a900a900aa06be00ac00ad06bd027d027e027f,0x6cf06cf06ce06ce06cd06cc06cc06cb06cb06ca06c906c806c706c606c506c5,0x6da06d906d906d805a306d706d606d606d506d506d506d406d306d206d106d0,0x6e406e306e206e106e006e006e006df06de06dd06dd06dc06dc06db06da06da,0x6ec06ec06ec06eb06eb06ea06ea06e906e806e706e706e606e506e506e406e4,0x6f706f606f606f506f506f406f306f306f206f106f006f006ef06ef06ee06ed,0x70207020701070006ff06fe06fd06fc06fc06fb06fb06fa06f906f906f806f8,0x56070e070d070c070b070b070a070907080708070707060705070407040703]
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

def localPhase4 : Phase := ⟨192,32,348,12⟩
def refs4 : Array ℕ := #[0x7120711071105870586071005840583070f058105800580057f057e00550056,0x58d058d058c058c058b058a058a071807170589071607150588071407130713,0x23059605960595059405940593059305920591059105900590058f058f058e,0x28002800280027002700270027002700260026002505990025002405980024,0x3dc03dc03db03da03d903d903d9002d002c002c002a002a002a002800280028,0x3e703e603e503e403e403e303e303e203e103e103e003e003df03df03de03dd,0x3f303f203f103f003ef03ef03ee03ed03ed03ec03ec03eb03ea03e903e803e8,0x71f071e071d071c071c071b071a071903f903f803f703f603f503f503f4,0x724072307230722072104050404040404030402040104010400072000000000,0x730072f072e072d072c059e059d059c059b072b072a07290728072707260725,0x7390738073707370736073505a105a0059f0734073407330733073207320731,0x741074007400740073f073f073e073e05a405a4073d073d073c073b073a073a,0x746074507450744074407440744074407430743074205a705a705a707410741,0x7510750074f074e074e074d074c074c074b074a074907490748074807480747,0x75f075e075d075c075b075a0759075807570756075507540753075307520752,0x76c076b076a076907680767076601d601d70765076407630762076107610760,0x778077707770776077507740773077207710770076f076e01cc01cd076d076c,0x78607850784078407830782078207810780077f077e077d077c077b077a0779,0x790078f078e078e078d078d078c078b078a078a078a07890789078807880787,0x79a079907980798079807970797079607950794079407930793079207910790,0x7a407a407a307a207a207a107a107a0079f079e079e079d079d079c079c079b,0x7af07ae07ad07ac07ac07ab07aa07aa07a907a907a807a707a607a507a507a4,0x7bb07bb07ba07b907b807b807b707b607b607b507b507b407b307b207b107b0,0x7c907c807c707c607c507c407c307c207c107c107c007bf07be07bd07bd07bc,0x7d807d707d607d507d407d307d207d107d007cf07ce07cd07cc07cb07ca07c9,0x63706370636063507e307e207e207e107e007df07de07dd07dc07db07da07d9,0x7e607e507e507e404d304d304d204d2063e063e063d063c063b063a06390638,0x13f013f013f01400140014001400140030e030e030e030e014207e707e707e7,0x7ec07ec07eb07ea07e907e9013c013c07e807e807e807e807e8013f013f013f,0x7fa07f907f807f707f707f607f507f507f407f307f207f107f007ef07ee07ed,0x809080808070806080508040803080208020801080007ff07fe07fd07fc07fb,0x81608160815081408130813081208110810080f080e080d080c080b080b080a,0x822082108210820081f081e081d081d081c081b081a081a0819081808170816,0x8300830082f082e082d082c082b082a08290828082708270826082508240823,0x83a083908390471047008380837083708360836083508340834083308320831,0x84408440843084308420842084208410840083f083f083e083d083c083b083b,0x84a084a084a0849084908490848084808470847084708470846084608450844,0x8540853085208510850084f084e084e084d084d084c084c084b084b084b084a,0x86108610860085f085e085d085c085b085a0859085908580857085608550855,0xb1086e086d086c086b086a08690868086700ba00bb08660865086408630862,0x8790878087708760875087408730873087208710870086f06bd00af00b000b1,0x6cf06cf08820882088108800880087f087f087e087d087c087b087a06c506c5,0x6da06d906d906d90422088908880888088708870887088608850884088306d0,0x6e406e306e206e2089008900890088f088e088d088d088c088c088b088a06da,0x896089608960895089508940894089308920891089106e606e506e506e406e4,0x8990898089806f506f506f406f306f306f206f106f006f006ef06ef06ee0897,0x70207020701070006ff06fe06fd089e089e089d089d089c089b089b089a089a,0x56070e070d070c070b070b070a070907080708070707060705070407040703]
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

def localPhase5 : Phase := ⟨224,16,288,12⟩
def refs5 : Array ℕ := #[0x8a308a2000c08a108a000090008000800060005089f00040003000200010000,0x8ad08ad08ac08ac08ab08aa08aa08a9001508a808a7001208a608a508a4000e,0x2408b30022002208b208b208b108b1001e001e001d08b008b008af08af08ae,0x28002800280027002700270027002700260026002600260026002400240024,0x320031003108b4002f002f002e03d9002c002b002c002a0029002a00280028,0x8bb08ba003b08b908b908b808b8003808b708b708b608b608b508b500340032,0x8c5004908c408c308c2004408c108c008c008bf08bf08be08bd003f08bc08bc,0x560055005400530052005208ca08c9004f004f08c8004d004c08c7004b08c6,0x8d108d008cf08ce08cd08cc08cb005c005b005a005900590058005700560056,0x8dc08dc08db08db08da08d908d908d808d808d708d608d508d408d308d208d2,0x8e708e608e508e508e408e408e308e308e208e108e108e008e008df08de08dd,0x8ec008800880088008700870086008608eb08ea08ea08e908e908e808e808e7,0x8f008f008f008ef08ef08ef08ef08ef08ee08ed08ed08ed08ed08ec08ec08ec,0x8fa009308f908f808f708f608f608f508f408f308f208f208f108f108f108f0,0xa208ff00a100a0009e08fe009d009b009b026a08fd009808fc08fc08fb08fb,0xb100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a4090000a3,0x9080907090709060905090400b900b90903090200b600b5090100b300b200b1,0x9120912091109110910090f090f090e090e090d090c090c090b090a09090909,0x91d091c091c091c091b091a0919091909180917091709160916091509140913,0x92609250925092409240923092300e2092209210920091f091f091e091d091d,0x92f092e092e092d092d092c092c092b092a09290929092809280927092700e7,0x93809370937093609360935093409340933093309320932093109310930092f,0x942094209410940093f093f093e093d093d093c093c093b093a093a09390939,0x1110110010f010e010c010c0949010a09480948094709460945094409440943,0x120011f011e011d011c094a011a011901180117011601150114011301120111,0x12e012e012d012c012b012a012a012901280127012601250124012301220121,0x13a01390139013801370137013601360135013501340133013201310130012f,0x94b094b014001400140013f013f013f013e013e013e013d013c013b013b013b,0x954095309530952095109500950094f094e094e094d094d094c094c094b094b,0x960095f095f095e095d095c095b095a09590958095709570956095609550954,0x96c096c096b096a096909690968096709660965096509640963096309620961,0x170016f016e09770976016c0975097409730169097209710970096f096e096d,0x97e097d017b097c097b0178017701770176097a097909790978017201710170,0x98a0989098809870986098501860984018409830982098209810980097f017e,0x19809950994099409930193099209910990098f018f098e098d098c098c098b,0x1a201a001a001a0019f019f019f019e0997019c019c019b019b099609960198,0x1a701a701a701a601a601a601a601a60999099801a301a301a301a301a201a2,0x1b301b201b101b001af01ae01ad01ac01ab01ab01aa01aa01a901a9099a01a8,0x1c001c001bf01be01bd01bc01bb01ba01b901b801b801b701b601b501b401b4,0x1cf01ce01cd01cc01cb01ca01c901c801c701c701c601c501c401c301c201c1,0x1de01dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf,0x1e909a109a009a0099f099e099e01e501e5099d01e201e2099c01e001df099b,0x1f509aa09aa09a909a809a809a709a609a509a509a509a409a409a309a309a2,0x9af09ae01fd01fd01fc01fc01fc01fb09ad09ac09ac01f801f809ab09ab09ab,0x9b509b509b409b309b309b209b2020509b109b009b002020202020102000200,0x9bf09be09be09bd09bd09bc09bc09bc09bb09bb09ba09b909b809b809b709b6,0x21d09c809c709c60219021909c509c409c409c309c309c209c109c109c009c0,0x229022802270226022602250224022302230222022109cb021f09ca09c9]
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

def localPhase6 : Phase := ⟨240,16,288,12⟩
def refs6 : Array ℕ := #[0x8a308a208a208a108a0000909cd0008000609cc089f00040003000200010000,0x8ad08ad08ac08ac08ab09ce08aa08a908a908a808a708a708a608a508a408a4,0x2400220022002208b2002008b108b1001e001e001d08b008b008af08af08ae,0x2a002a00280028002800280028002800250025002500250025002400240024,0x9d209d2003209d108b408b4002f03da09cf09d009cf002c002b002c002a002a,0x9dd09dc08ba09db09da09d909d808b809d709d609d509d509d409d408b509d3,0x8c508c509e809e709e609e509e409e309e309e209e209e109e008bd09df09de,0x560055005400530052005208ca08c908cb004f08c809eb09ea08c708c709e9,0x9ec08d008d009ea08cd08cc08cb08cb08c908ca005200590058005700560056,0x9f709f609f509f409f309f209f209f109f109f009e608d609ef09ee09ed09ed,0x8e80a000a0008e609ff09fe09fd09fd09fc09fc08e209fb09fa09f909f909f8,0x8ed08ed08ec08ec00880088008800870a020a0208eb08eb08ea0a010a010a01,0x8f008f008f008ef0a0508ef0a0508ef0a040a030a030a030a030a0308ed08ed,0x8fa08f908f908f808f708f608f508f508f40a0708f208f20a060a060a0608f0,0xa208ff00a100a0009e009e009d009b009b026a08fd009808fc08fc08fb0a08,0xb100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a400a3,0xa0b09070a0a09060905090400b90a090903090200b600b5090100b300b200b1,0xa150a150a140a130a120a110a110a100a100a0f0a0e0a0e090b0a0d09090a0c,0x91e0a200a200a1f0a1e0a1d0a1c0a1b0a1a0a1a0a1a0a190a190a180a170a16,0xa280a270a27092609260925092509240a260a250a240a230a230a220a210a21,0xa2f0a2e0a2e0a2d0a2d0a2c0a2c0a2b0a2a0a2a0a29092a092a092909290928,0xa390a380a380a370a360a350a350a350a340a340a330a320a310a310a300a2f,0x9420a430a420a41093f0a400a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3b0a3a0a3a,0x1110110010f010e010c010c09490a4809480a47094709460a4609440a450a44,0xa4b011f011e011d0a4a094a011a011901180a49011601150114011301120111,0x12e012e012d012c012b012a012a012901280127012601250124012301220122,0x13a01390139013801370137013601360135013501340133013201310130012f,0x94c094c094b094b094b0a4c013f013f013e013e013e013d013c013b013b013b,0xa510a5109540a500a4f0a4f095109510a4e0a4e094e094e0a4d0a4d094c094c,0xa5a0a590a590a58095e0a57095c095b0a5609590a550a540a530a5309560a52,0xa660a660a650a640a630a630a620a610a600a5f0a5f0a5e0a5d0a5c0a5b0a5b,0x170016f016e097709760976097509740973097309720a680a67096f096f096d,0xa6d097d097d0a6c097b0a6b0a6a0a6a0176097a0979097909780a6901700170,0xa77098a0a7609880a750a740a740a7309840a720a710a710a700a6f0a6e097f,0x9960a810a8109950a800a7f0a7e0a7e0a7d0a7c0a7c0a7b098e0a7a0a790a78,0x1a30a860a850a850a8501a001a001a00a840a8409970997019c0a830a820996,0xa8a0a8a0a8a0a890a890a890a890a890a880a87099809980998099801a301a3,0x1b301b201b101b001af01ae01ad01ac01ab01ab01aa01aa01a9099a099a01a8,0x1c001c001bf01be01bd01bc01bb01ba01b901b801b801b701b601b501b401b4,0x1cf01ce01cd0a8b01cb01ca01c901c805c601c701c601c501c401c301c201c1,0xa8f01dc01dc0a8e01da0a8d01d80a8c01d601d501d401d301d201d101d001cf,0xa960a960a950a950a940a930a930a920a92099d0a910a91099c0a90099b099b,0xaa10aa00a9f0a9f0a9e0a9d0a9c0a9c0a9b0a9b0a9a0a990a990a980a980a97,0xaa50aa409af09af09af09ae01fd01fd0aa30aa30aa309ad09ad0aa20aa20aa1,0xaab0aab0aaa0aa90aa90aa80aa809b30aa70aa60aa609b109b109b009b00202,0xab50ab40ab40ab30ab30ab20ab20ab10ab00ab00aaf0aaf0aae0aad0aad0aac,0x9c809c80abe0abd0abc0abc0abb0aba0aba0ab90ab90ab80ab70ab70ab60ab6,0x2290ac202270226022602250ac102230ac002220abf09cb09ca09ca09c9]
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

def localPhase7 : Phase := ⟨224,32,300,12⟩
def refs7 : Array ℕ := #[0x22c0ac3022b000b08a000090008000800060005089f0004000300020001022a,0x8ad001908ac0018001708aa00160ac7023402320ac60231022f0ac50ac4022d,0x2300220021002100200020001f001f001d001d001d001c001c001b001b001a,0x2900290029002a002a0029002a002a059900250ac800250ac8002300230023,0x9d209d209d209d109d108b408b4002f0ac909d009d009d0002b002b002b002b,0xacc09dc08ba09db09da09d909d808b809d709d60acb09d50aca09d409d409d3,0x8c508c509ee09e709e608c20ad20ad10ad10ad00ad009e10acf0ace09df0acd,0x560055005400530052005208ca08c908cb004f08c809eb09ea08c708c709ec,0xad308d008cf08ce08cd08cc08cb005c005b005a005900590058005700560056,0x8dc08dc08db08db08da0adc0adb0ada0ada0ad90ad80ad70ad60ad50ad40ad4,0xae30ae20ae10ae10ae00ae00adf0ade0add08e108e108e008e008df08de08dd,0x8900890089025b025b00860086008608ea08ea08e908e90ae60ae50ae40ae4,0xaea0aea0aea0ae90ae90ae80ae80ae808ee08ee08ee08ee0ae70ae70ae70089,0x266026402640aee0aee026208f608f6026108f40aed0aed0aec0aeb0aeb0aea,0x27102710270026f026e026d026c026b009b009a026a026902680af002670aef,0x27f027e027d0af2027b027a02790278027702760af100a6027406c302730272,0xaf80af70af70af6028b0af5028802880af40286028502840af3028202810280,0xb030b020b010b010b000aff0aff0afe0afe0afd0afc0afc0afb0afa028f0af9,0xb0c0b0b0b0b0b0a0b090b090b080b080b070b070b070b060b060b050b050b04,0xb1202b402b400e500e500e400e400e30b110b100b100b0f0b0e0b0d0b0d0b0d,0xb1c0b1b0b1b0b1a0b1a0b190b190b180b170b160b150b140b140b130b130b12,0xb250b240b240b230b230b220b210b210b200b1f0b1e0b1e0b1d0b1d0b1d0b1c,0xb310b310b300b2f0b2e0b2d0b2c0b2b0b2b0b2a0b2a0b290b280b280b270b26,0x2e102e002df02de02dc02dc0b3802da0b370b370b360b350b340b330b330b32,0xb3e02ef02ee0b3d0b3c0b3b02ea02e90b3a0b3902e602e502e402e302e202e1,0x2fe02fe02fd02fc02fb02fa02fa02f902f802f702f602f502f402f302f20b3f,0x30b030a030a03090308030803070306030503050304030303020301030002ff,0x1410141014101410141014101410141030e030e030e030e030d030c030c030c,0x9530953014709520b420b42014401440b410b410b410b410b400b400b400b40,0xb470b460b450b44095d095b095b095a0958095809570b430956095509550954,0xb520b520b510b500b4f0b4f0b4e0b4d0b4d0b4c0b4c0b4b0b4a0b4a0b490b48,0x3300330032f0b5c0979032d0b5b0b5a0b59032a0b580b570b560b550b540b53,0xb650b640b640b630b620b610b600b6003360b5f0b5e0b5e0b5d032f03300330,0xb720b720b710b700b6f0b6e0b6e0b6d0b6c0b6b0b6a0b6a0b690b680b670b66,0xb7f0b7e0b7d0b7c0b7b0b7a0b790b790b780b780b770b760b760b750b740b73,0x1a401a401a401a4036101a201a201a10b840b830b830b820b820b810b800b80,0xb880b880b880b860b870b860b860b860b850b850b850b850999099909990999,0x36f036e036d036c036b036a03690369036803680367036703660b890b890365,0x37c037c037b037a037903780377037603750374037403730372037103700370,0x38b038a03890388038703860385038403830383038203810380037f037e037d,0xb8d039703970b8c03950b8b03930b8a039203910390038f038e038d038c038b,0xb970b970b960b960b950b940b940b930b930b920b910b910b900b8f0b8e0b8e,0xba30ba20ba10ba10ba00b9f0b9e0b9e0b9d0b9c0b9b0b9a0b9a0b990b990b98,0x20202010201020001ff01ff01fe01fe0ba70ba60ba60ba509ad0ba40ba40ba3,0xaab0aab0aab0bae0bae0bad0bad0bac0bab0baa0baa0ba90ba90ba809b00202,0xab50ab40ab40bb60bb60bb50bb50bb40bb30bb30bb20bb10bb00bb00baf0aac,0x9c809c80abe0bbf0bbe0bbd0bbc0bbb0bbb0bba0bba0bb90bb80bb80bb70ab6,0x22a03d80bc403d603d50bc303d40bc203d20bc103d10abf09cb09ca09ca0bc0]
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

def localPhase8 : Phase := ⟨224,32,312,12⟩
def refs8 : Array ℕ := #[0x22c0ac3022b05870bc6058505840584058205810bc50580057f057e0055022a,0x8ad001908ac0018001708aa00160ac7023402320ac60231022f0ac50ac4022d,0x2305960021002105940020001f001f001d001d001d001c001c001b001b001a,0x290029002900290029002900290029059905990bc705990bc7059705970023,0x9d209d209d209d109d108b408b4002f0ac909d009d009d0002b002b002b002b,0xacc0bd10bd00bcf0bce0bcd0bcc08b80bcb0bca0acb0bc90bc809d409d409d3,0x8c508c509ee09e709e608c20ad20ad10ad10ad00ad00bd30acf0ace0bd20acd,0x560055005400530052005208ca08c908cb004f08c809eb09ea08c708c709ec,0xad30bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd50bd4005700560056,0xbe10be10be00be00bdf0adc0adb0ada0ada0ad90ad80ad70ad60ad50ad40ad4,0xbe70ae20ae10ae10ae00ae00adf0ade0add0be60be60be50be50be40be30be2,0xbed00890089025b025b025a025a025a0bec0bec0beb0beb0bea0be90be80be8,0xbf00bf00aea0ae90ae90ae90ae90ae90bef0bef0bef0bef0bee0bee0bee0bed,0xbf90bf80bf80bf70aee02620bf60bf60bf50bf40bf30bf30bf20bf10bf10bf0,0xc070c070c060c050c040c030c02026b0c010c000bff0bfe0bfd0bfc0bfb0bfa,0x55a055b0c120c110c100c0f0c0e055f05600c0d05610c0c0c0b0c0a0c090c08,0xc1d0c1c0c1c0c1b0c1a0c190c180c180c170c160c150c140c1305580559055a,0xc280c280c270c270c260c250c250c240c240c230c220c220c210c200c1f0c1e,0xc310c300c300c2f0c2e0c2e0c2d0c2d0c2c0c2c0c2c0c2b0c2b0c2a0c2a0c29,0x2b602b502b50c380c380c3702b202b10c360c350c350c340c340c330c330c32,0xc420c410c410c400c3f0c3e0c3e0c3d0c3c0c3b0c3b0c3a0c3a0c390c3902b6,0xc4c0c4b0c4b0c4a0c4a0c490c480c480c470c460c450c440c430c430c430c42,0xc570c570c560c550c540c530c520c510c510c500c500c4f0c4e0c4e0c4d0c4d,0x50005010c620c610c600c600c5f0c5e0c5d0c5d0c5c0c5b0c5a0c590c590c58,0xc710c700c6f0c6e0c6d0c6c0c6b0c6a0c690c680c670c660c650c640c630500,0xc7e0c7e0c7d0c7c0c7b0c7a0c7a0c790c780c770c760c750c740c730c720c72,0x7e607e507e507e40c870c870c860c860c850c850c840c830c820c810c800c7f,0x30f030f030f030f030f030f030f030f04d804d804d804d8014207e707e707e7,0x9530953014709520b420b42014401440b410b410b410b410b400b400b400b40,0xc940c930c920c910c900c8f0c8f0c8e0c8d0c8d0c8c0c8b0c8a0c890c890c88,0xc9f0c9f0c9e0c9d0c9c0c9c0c9b0c9a0c9a0c990c990c980c970c970c960c95,0x50004ad04ff0b5d0b5e04fd0ca80ca70b600ca60ca50ca40ca30ca20ca10ca0,0xcb20cb10cb10cb00caf0cae0cad0cad05060cac0cab0cab0caa0ca905000500,0xcbf0cbf0cbe0cbd0cbc0cbb0cbb0cba0cb90cb80cb70cb70cb60cb50cb40cb3,0xccd0ccc0ccb0cca0cc90cc80cc70cc70cc60cc50cc40cc30cc30cc20cc10cc0,0x36203620362036205310531053105300cd20cd10cd10cd00cd00ccf0cce0cce,0xcd90cd90cd90cd70cd80cd70cd60cd60cd50cd50cd50cd50cd40cd40cd40cd3,0x5410cde0cdd0cdc053d053c053b053b053a053a053905390cdb0cda0cda0537,0x54e054e054d054c054b054a054905480ce00cdf054605450544054305420542,0x55a055905580ce20c140c15055705560555055505540553055205510ce1054f,0xce7056405640ce605620ce505600ce4055f0ce30453055e055d055c055b055a,0xcf10cf10cf00cf00cef0cee0cee0ced0ced0cec0ceb0ceb0cea0ce90ce80ce8,0xcfb0cfa0cf90cf90cf80cf70cf60cf60b9d0b9d0cf50cf40cf40cf30cf30cf2,0x3bc03bb03bb03ba03b903b9057805780cfe0cfd0ba60ba50ba50cfc0cfc0cfb,0xd040d040d040d030d030d020d020d010d000cff0cff0ba90ba90ba80ba803bc,0xd0c0d0b0d0b0d0a0d0a0d090d090d080d070d070d060bb10bb00bb00baf0d05,0xd130d130d120d110d100d0f0d0e0bbb0bbb0bba0bba0bb90bb80bb80bb70d0d,0x22a03d80bc403d603d50bc303d40bc203d20bc103d10d170d160d150d150d14]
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

def localPhase9 : Phase := ⟨224,32,324,12⟩
def refs9 : Array ℕ := #[0x22c0ac3022b05870bc6058505840584058205810bc50580057f057e00550056,0xd18001908ac0018001708aa00160ac7023402320ac60231022f0ac50ac4022d,0x5970596059505950594059405930593059105910591001c001c058f001b001a,0x290029002900290029002900290029059905990bc705990bc7059705970597,0xd1c0d1c0d1c09d10d1b0d1a08b403da0d1909d009d009d0002b002b002b002b,0xacc0bd10bd00bcf0bce0bcd0bcc0d200bcb0bca0d1f0bc90bc80d1e0d1e0d1d,0x8c508c509ee09e709e608c20ad20ad10ad10ad00ad00bd30acf0ace0bd20acd,0x22a000103fe03fd03fc03fc0d220d210bd9004f08c809eb09ea08c708c709ec,0xd230bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd50bd403ff022a022a,0xbe10be10be00be00bdf0d2c0d2b0d2a0d2a0d290d280d270d260d250d240d24,0xbe70d320d310d310d300d300d2f088808870d2e0d2e0d2d0d2d0be40be30be2,0xbed0bed0bed0d370d370d360d360d360d350d350d340d340d330be90be80be8,0xbf00bf00bf00d3a0d3a0d3a0d3a0d3a0d390d390d390d390d380d380bee0bed,0x43e043c043c0bf70bf70d410d400d4004380d3f0d3e0d3e0d3d0d3c0d3c0d3b,0x44b044b044a044904480447044604450d460d450d44044104400d43043f0d42,0x38b038c055c055d055e045304520392039304510394044f044e03980d47044c,0xd4d0d4c0d4c0d4b04590d4a045804580d490557045704560d480389038a038b,0xd580d580d570d570d560d550d550d540d540d530d520d520d510d500d4f0d4e,0xd620d610d600d5f0d5e0d5e0d5d0d5d0d5c0d5c0d5c0d5b0d5b0d5a0d5a0d59,0xd6b0d6a0d6a0d690d690d680d680d670d660d650d650d640d640d630d630d63,0xd740d730d730d720d720d710d710d700d6f0d6e0d6e0d6d0d6d0d6c0d6c0482,0xd7d0d7c0d7c0d7b0d7b0d7a0d790d790d780d770d760d760d750d750d750d74,0xd890d890d880d870d860d850d840d830d830d820d820d810d800d800d7f0d7e,0x4ad04ac04ab04aa04a804a80d9004a60d8f0d8f0d8e0d8d0d8c0d8b0d8b0d8a,0xd9604bb04ba0d950d940d9304b604b50d920d9104b204b104b004af04ae04ad,0x4ca04ca04c904c804c704c604c604c504c404c304c204c104c004bf04be0d97,0x4d604d504d504d404d304d304d204d204d104d104d004cf04ce04cd04cc04cb,0x30f030f030f030f030f030f030f030f04d804d804d804d8031004d704d704d7,0xd9a0d9a0d990d9809500950094f094f094d094d094d094d0b400b400b400b40,0xda70da60da50da40da30da20da20da10da00da00d9f0d9e0d9d0d9c0d9c0d9b,0xdb30db30db20db10db00daf0dae0dad0dad0dac0dac0dab0daa0daa0da90da8,0xdc10dc10dc00dbf0cab0dbe0dbd0dbc0dbb0dba0db90db80db70db60db50db4,0xdcb0dca0dca0dc90dc80dc70dc60dc60dc50dc40dc30dc30dc20dc00dc10dc1,0xdd80dd80dd70dd60dd50dd40dd40dd30dd20dd10dd00dd00dcf0dce0dcd0dcc,0xde40de30de20de10de00ddf078b078b0dde0dde0ddd0ddc0ddc0ddb0dda0dd9,0xdeb0deb053305330532053205320dea0de90de80de80de70de70de60de50de5,0xdf10df10df10def0df00def0def0def0dee0ded0ded0ded0dec0dec0dec0dec,0xdfc0dfb0dfa0df90df80df70df60df60df50df50df40df40df30df20df2069e,0xe090e090e080e070e060e050e040e030e020e010e010e000dff0dfe0dfd0dfd,0x280028102820283028402850c160e0f0e0e0e0e028a0e0d0e0c028d0e0b0e0a,0xe170e160e160e150e140e1302770e1202780e11027a027b0c110c120e100280,0xe200e200e1f0e1f0cef0e1e0e1e0e1d0e1d0e1c0e1b0e1b0e1a0e190e180e18,0xe2a0e290e280e280e270e260cf60cf60e250e250e240e230e230e220e220e21,0xe310e300e300e2f0e2e0e2e0e2d05780cfe0cfd0cfd0e2c0e2c0e2b0e2b0e2a,0xe360e360e360e350e350e340e340d010d000cff0cff0e330e330e320e320e31,0xe3c0e3b0e3b0d0a0d0a0d090d090d080d070d070d060e3a0e390e390e380e37,0xd130d130d120d110d100d0f0d0e0e420e420e410e410e400e3f0e3f0e3e0e3d,0x56070e0e46070c070b0e45070a0e4407080e4307070d170d160d150d150d14]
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

def localPhase10 : Phase := ⟨224,32,336,12⟩
def refs10 : Array ℕ := #[0x22c0ac3022b05870bc6058505840584058205810bc50580057f057e00550056,0xd18058d0e48058c058b0e47058a0ac7023405890ac6023105880ac50ac4022d,0x597059605950595059405940593059305910591059105900590058f058f058e,0x2a002a0029002a002a002900290029059905990bc705990bc7059705970597,0xd1c0d1c0d1c0d1b0d1b0d1a0d1a03da0d1909cf09cf09cf002c002c002c002b,0xacc0bd10bd00bcf0bce0bcd0bcc0d200bcb0bca0d1f0bc90bc80d1e0d1e0d1d,0xe4c0e4c0e4b0e4a0e4908c20ad20ad10ad10ad00ad00bd30acf0ace0bd20acd,0x22a000103fe03fd03fc03fc0d220d210bd903f90e510e500e4f0e4e0e4e0e4d,0xd230e570e560e550e540e530e5204040403040204010401040003ff022a022a,0xe5d0e5d0e5c0e5c0e5b0e5a0e590e580e580d290d280d270d260d250d240d24,0xe650e640e630e630e620e620e6106d606d50d2e0d2e0d2d0d2d0e600e5f0e5e,0x4310431043104300430042f042f042f0e680e680d340d340d330e670e660e66,0xd3b0d3b0d3b0e6a0e6a0e6a0e6a0e6a0e690e690e690e690d380d380d380431,0x5af05ad05ad0e710e70043a0e6f0e6f05ab0e6e0e6d0e6d0e6c0e6b0e6b0d3b,0x5bb05bb05ba05b905b805b705b605b505b405b3044205b205b10e7305b00e72,0x1cf01d001d101d201d3039005c305c201d805c101d905bf05be01dd044d05bc,0xe790e780e780e7705c70e7605c605c60e7501c9038603870e7405c501ce01cf,0xe830e830e820e820e810e800e800e7f0e7f0e7e0e7d0e7d0e7c0e7b05cb0e7a,0xe8e0e8d0e8d0e8c0e8b0e8a0e890e890e880e880e880e870e870e860e850e84,0xe950e940e9404800480047f047f047e0e930e920e920e910e900e8f0e8f0e8f,0xe9f0e9e0e9e0e9d0e9c0e9b0e9b0e9a0e990e980e980e970e970e960e960e95,0xea90ea80ea80ea70ea70ea60ea50ea50ea40ea30ea20ea10ea00ea00ea00e9f,0xeb40eb40eb30eb20eb10eb00eaf0eae0eae0ead0ead0eac0eab0eab0eaa0eaa,0x1700171061a0619061706170ebb06150eba0eba0eb90eb80eb70eb60eb60eb5,0xec1062806270ec00ebf0ebe062306220ebd0ebc061f061e061d061c061b0170,0x637063706360635063406330633063206310630062f062e062d062c062b062b,0x4d604d504d504d404d304d304d204d2063e063e063d063c063b063a06390638,0x141014101410141014101410141014104d804d804d804d8031004d704d704d7,0xec70ec60ec50ec40ec30ec306410ec2094c094c094c094c094b094b094b094b,0xed40ed30ed20ed10ed00ecf0ecf0ece0ecd0ecd0ecc0ecb0eca0ec90ec90ec8,0xedf0edf0ede0edd0edc0edc0edb0eda0eda0ed90ed90ed80ed70ed70ed60ed5,0x11102e1066b0dc20dc306690ee80ee70dc60ee60ee50ee40ee30ee20ee10ee0,0xef20ef10ef10ef00eef0eee0eed0eed06700eec0eeb0eeb0eea0ee901110111,0xeff0eff0efe0efd0efc0efb0efb0efa0ef90ef80ef70ef70ef60ef50ef40ef3,0xf0c0f0b0f0a0f090f080f0705dd0f060f050f050f040f030f030f020f010f00,0xf140f140f140f14069a0f130f130f120f110f100f100f0f0f0f0f0e0f0d0f0d,0xf1a0f1a0f190f170f180f170f170f170f160f160f160f160f150f150f150f15,0x6aa06a906a806a706a606a506a406a306a206a206a106a106a00f1b0f1b069f,0x6b706b706b606b506b406b306b206b106b006af06af06ae06ad06ac06ab06ab,0x27f00b200b300b400b500b600b700b80289028906bc06bb06ba00be06b906b8,0xe1706c206c20f1e06c00f1d00a90f1c00aa06be00ac00ad06bd027d027e027f,0xf270f270e1f0e1f0f260f250f250f240f240f230f220f220f210f200f1f0f1f,0xf2e0f2d0f2c0e280e270e2605a005a0059f059f0f2b0f2a0f2a0f290f290f28,0x6e806e706e70e2f0e2e0e2e0e2d0e2d0f320f310f310f300f300f2f0f2f0f2e,0xe360e360e360e350e350e340e340f370f360f350f350f340f340f330f3306e8,0xe3c0e3b0e3b0f3f0f3f0f3e0f3e0f3d0f3c0f3c0f3b0f3a0f390f390f380e37,0xf450f450f440f430f420f410f400e420e420e410e410e400e3f0e3f0e3e0e3d,0x56070e0e46070c070b0e45070a0e4407080e4307070f490f480f470f470f46]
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

def localPhase11 : Phase := ⟨224,32,348,12⟩
def refs11 : Array ℕ := #[0x7120f4a071105870bc6071005840584070f05810bc50580057f057e00550056,0xd18058d0e48058c058b0e47058a0f4e071805890f4d071605880f4c0f4b0713,0x23059605950595059405940593059305910591059105900590058f058f058e,0x2a002a002a002a002a002a002a002a002500250ac805990ac8002305970023,0xd1c0d1c0d1c0d1b0d1b0d1a0d1a03da0d1909cf09cf09cf002c002c002c002c,0xf4f0bd10bd00bcf0bce0bcd0bcc0d200bcb0bca0d1f0bc90bc80d1e0d1e0d1d,0xe4c0e4c0e4b0e4a0e490f560f550f540f540f530f530f5209f50f5109f70f50,0x71f071e071d071c071c0f580f570e5203f90e510e500e4f0e4e0e4e0e4d,0xf5d0f5c0f5b0f5a0f590e530e52040404030402040104010400072000000000,0xf660f660f650f650f640e5a0e590e580e580f630f620f610f600f5f0f5e0f5e,0xf6e0f6d0f6c0f6c0f6b0f6b0e6106d606d50f6a0f6a0f2a0f2a0f690f680f67,0x5a805a805a805a705a70741074107410e680e680f720f720f710f700f6f0f6f,0xf760f760f760f750f750f750f750f750f740f740f740e690f730f730f7305a8,0x751074f074f0f7d0f7d074d0f7c0f7c074a0f7b0f7a0f7a0f790f780f780f77,0x75f075e075d075c075b075a07590758075707560755075407530f7f07520f7e,0x76c076b076a0f8207680767076601d601d707650f81076307620f8007610760,0xf870f860f860f8507750f84077207720f830770076f076e0a8b01cd076d076c,0xf920f910f900f900f8f0f8e0f8e0f8d0f8d0f8c0f8b0f8b0f8a0f8907790f88,0xf9a0f990f990f980f970f970f960f960f950f950f950f030f030f940f940f93,0x5f205f105f10fa10fa10fa00fa005ee0f9f0f9e0f9e0f9d0f9d0f9c0f9c0f9b,0xfaa0fa90fa90fa80fa80fa70fa70fa60fa50fa40fa40fa30fa30fa20fa2079f,0xfb30fb20fb20fb10fb10fb00faf0faf0fae0fad0fac0fac0fab0fab0fab0faa,0xfbf0fbf0fbe0fbd0fbc0fbb0fba0fb90fb90fb80fb80fb70fb60fb60fb50fb4,0x7c907c807c707c607c407c40fc607c20fc50fc50fc40fc30fc20fc10fc10fc0,0xfcc07d707d60fcb0fca0fc907d207d10fc80fc707ce07cd07cc07cb07ca07c9,0x63706370636063507e307e207e207e107e007df07de07dd07dc07db07da07da,0x7e607e507e507e404d304d304d204d2063e063e063d063c063b063a06390638,0x13f013f013f01400140014001400140030e030e030e030e014207e707e707e7,0xfd20fd207ed0fd10fd00fd00fcf0fcf0fce0fce0fce0fce0fcd0a4c0a4c0a4c,0xfdf0fde0fdd0fdc0fdb0fda0fda0fd90fd80fd80fd70fd60fd50fd40fd40fd3,0xfeb0feb0fea0fe90fe80fe70fe60fe50fe50fe40fe40fe30fe20fe20fe10fe0,0x816081608150ff50eeb08130ff40ff30ff208100ff10ff00fef0fee0fed0fec,0xffe0ffd0ffd0ffc0ffb0ffa0ff90ff9081c0ff80ff70ff70ff6081508160816,0x100b100b100a1009100810071007100610051004100310031002100110000fff,0x101610151014101310121011046e046e10101010100f0e870e87100e100d100c,0x69b069b069b069b0845084508450844101b101a101a10191019101810171017,0x102110211021101f1020101f101f101f101e101e101e101e101d101d101c101c,0x8540853085208510850084f084e084e084d084d084c084c084b10221022084a,0x86108610860085f085e085d085c085b085a0859085908580857085608550855,0xb1086e086d086c086b086a08690868086700ba00bb08660865086408630862,0x10260877087710250875102408731023087208710870086f06bd00af00b000b1,0xf270f27102e102e102d102c102c102b102b102a10291029102810270f1f0f1f,0xf2e0f2d0f2c0f2c10321031041f041f041e041e10300d2d0d2d102f102f0f28,0x6e806e706e706e606e506e506e406e410361035103510341034103310330f2e,0x103c103c103c103b103b103a103a10391038103710370f340f340f330f3306e8,0x103f103e103e0f3f0f3f0f3e0f3e0f3d0f3c0f3c0f3b0f3a0f390f390f38103d,0xf450f450f440f430f420f410f40104510451044104410431042104210411040,0x56070e0e46070c070b0e45070a0e4407080e4307070f490f480f470f470f46]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((224:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((312:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((300:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((336:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((348:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((312:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((300:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/768)) ((300:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((300:ℝ)*(Real.pi/768)) ((312:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
          182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((336:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((324:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((312:ℝ)*(Real.pi/768)) ((324:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((324:ℝ)*(Real.pi/768)) ((336:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((348:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((336:ℝ)*(Real.pi/768)) ((348:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((348:ℝ)*(Real.pi/768)) ((360:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
