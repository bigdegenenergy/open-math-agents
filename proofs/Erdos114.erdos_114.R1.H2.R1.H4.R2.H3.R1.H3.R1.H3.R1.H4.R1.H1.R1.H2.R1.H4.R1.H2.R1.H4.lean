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
  | 0 => #[0x3f1e00,0x401f00,0x110011401f01,0x2c002c411f02,0x350034411f03,0x3e003d421f03,0x4d004c431f04,0x550052431f05,0x62005f441f06,0x6f006a451f07,0x7b0075461f08,0x82007b461f09,0x8d0085471f0a,0x910088481f0a,0x98008e481f0b,0xa20097491f0c,0xac009f4a1f0d,0xb600a74b1f0e,0xbe00ac4b1f0f,0xc000ae4c1f0f,0xca00b64d1f10,0xd100ba4d1f11,0xd400bc4e1f11,0xdd00c34f1f12,0xe600c9501f13,0xf000cf511f14,0xf900d4521f15,0xfb00d6531f15,0x10200da531f16,0x10b00de541f17,0x11300e0551e18,0x11d00e7561f19,0x11e00e5571e19,0x12600eb571f1a,0x12700e9581e1a,0x12e00eb581e1b,0x12f00ec591e1b,0x13700ed591e1c,0x13800ee5a1e1c,0x14000f05a1e1d,0x14100f15b1e1d,0x14900f25b1e1e,0x14a00f35c1e1e,0x15200f45c1e1f,0x15000f35b1e1f,0x14700f15a1e1e,0x14500f0591e1e,0x13e00ef591e1d,0x13c00ee581e1d,0x13a00ed571e1d,0x13300eb571e1c,0x13100ea561e1c,0x12f00e6561d1c,0x12600e4551d1b,0x11d00e0541d1a,0x11400dd531d19,0x11200db521d19,0x10900d7511d18,0x10000d3501d17,0xfe00d14f1d17,0xf700ce4f1d16,0xed00c94e1d15,0xe400c34d1d14,0xe200c14c1d14]
  | 1 => #[0xda00bd4c1d13,0xd100b64b1d12,0xc700b04a1d11,0xc400ad491d11,0xbd00a8491d10,0xb300a1481d0f,0xb2009f481c0f,0xa80098471c0e,0xa10092471c0d,0x96008a461c0c,0x920086451c0c,0x8b0080451c0b,0x7f0077441c0a,0x780070441c09,0x6b0065431c08,0x63005f431c07,0x560052421c06,0x460044411c05,0x3d003c411c04,0x350033411c03,0x290028401c03,0x1e001d401c02,0x110011401c01,0x401c00,0x3f1b00,0x3f1b01,0x3e1b02,0x3e1b03,0xb00093e1b04,0x2400213e1b05,0x3300303e1b06,0x40003b3e1b07,0x42003c3d1b08,0x56004f3e1b09,0x6000583e1b0a,0x69005f3e1a0b,0x7200673e1a0c,0x7b006e3e1a0d,0x8400753e1a0e,0x8d007c3e1a0f,0x9200803f1a0f,0x9a00863f1a10,0xa2008c3f1a11,0xae0095401a12,0xb6009a401a13,0xc100a2411a14,0xca00a6421915,0xd200aa421916,0xdc00b0431917,0xe600b6441918,0xf000ba451919,0xf200bc461919,0xf900bf46191a,0xfb00c047191a,0x10300c347191b,0x10500c448191b,0x10a00c248181c,0x10c00c449181c,0x11500c74a181d,0x11700c84b181d,0x12000ca4c181e,0x12200cb4d181e,0x12400cc4e181e,0x12d00cd4f181f]
  | 2 => #[0x12a00c84f171f,0x12c00c850171f,0x12e00c951171f,0x13000ca52171f,0x13100ca53171f,0x12f00c453161f,0x13100c454161f,0x12c00c455161e,0x12500c455161d,0x12400be56151d,0x11e00be56151c,0x11c00bd55151c,0x11800bd56151b,0x11600bd55151b,0x11000bd55151a,0x10900bc551519,0x10700b6551419,0xff00b5541418,0xf900b5541417,0xf700b4531417,0xf100b3531416,0xeb00b2531415,0xe900b1521415,0xe300b0521414,0xde00aa511314,0xd900a9511313,0xd300a8511312,0xd000a6501312,0xca00a5501311,0xc800a34f1311,0xbf009f4e1310,0xb9009d4e130f,0xb7009a4d130f,0xb100984d130e,0xa800934c130d,0x9e008b4b120c,0x9500854a120b,0x8b007e49120a,0x820077481209,0x77006f471208,0x72006b471207,0x670062461206,0x62005d451206,0x5c0058451105,0x50004d441104,0x430042431103,0x3b0039421103,0x350034421102,0x240024411101,0x401100,0x3f1100,0x3e1000,0x3d1001,0x3c1002,0x3c1003,0x3b1003,0x3a1004,0x391005,0x381006,0x370f07,0x360f08,0x350f09,0x350f0a,0x340f0a]
  | 3 => #[0x340f0b,0x330f0c,0x320f0c,0x320f0d,0x310e0e,0x310e0f,0x300e0f,0x300e10,0x2f0e11,0x2e0e12,0x2c00162e0e13,0x2d00152d0d14,0x4100232d0d15,0x4800272c0d16,0x5600312c0d17,0x63003a2c0d18,0x69003b2c0c19,0x7400412c0c1a,0x7e00472c0c1b,0x88004c2c0c1c,0x8200452c0b1c,0x90004c2d0b1d,0x9800502d0b1e,0x96004b2e0a1e,0x9a004e2f0a1e,0xa200502f0a1f,0xa50052300a1f,0xa90054310a1f,0xa6004e32091f,0xaa005033091f,0xad005234091f,0xb1005335091f,0xa9004b35081f,0xad004c36081f,0xb0004d37081f,0xaa004d37081e,0xae004e38081e,0xb1004f39081e,0xa9004639071e,0xa700473a071d,0xab00473b071d,0xae00483c071d,0xa900483c071c,0xac00493d071c,0xab00493e071b,0xa300403e061b,0xa200403f061a,0x9d00403f0619,0xa10040400619,0x9f0040410618,0x930036410517,0x960036420517,0x920036420516,0x8e0036420515,0x91003e430515,0x8d003e430514,0x82003e430413,0x7e003e430412,0x810048440412,0x7d0048440411,0x790048440410,0x75004844040f,0x71004844040e,0x68004844030d]
  | 4 => #[0x64004844030c,0x61004844030b,0x5d004844030a,0x4f003e430209,0x4c003e430208,0x48003e430207,0x45003e430206,0x3d0033420206,0x3a0033420205,0x360033420204,0x330033420203,0x280024410203,0x240024410102,0x80007400101,0x400100,0x3f0100,0x3e0100,0x3e0101,0x3d0102,0x3c0003,0x3b0004,0x3a0005,0x3a0006,0x390006,0x380007,0x370008,0x370009,0x36000a,0x35000a,0x34000b,0x34000c,0x33000c,0x32000d,0x31000e,0x31000f,0x30000f,0x2f0010,0x2e0011,0x2d0011,0x2d0012,0x2c0012,0x2b0013,0x2b0014,0x2a0014,0x290015,0x280116,0x280117,0x270117,0x270118,0x260118,0x260119,0x250119,0x24021a,0x23021b,0x23021c,0x22021c,0x22021d,0x21021d,0x21031d,0x21031e,0x20031e,0x20041e,0x20041f,0x20051f]
  | 5 => #[0x20061f,0x20061e,0x21061e,0x21061d,0x22061d,0x22071d,0xc000023071d,0x23071c,0x24071c,0x25071b,0x26071a,0x27071a,0x270819,0x110002280819,0x27000a290819,0x290818,0x1d00062a0818,0x1000022b0817,0x1e00082c0916,0x1000022d0915,0x2e0914,0x1f00092f0914,0x150005300913,0x300912,0x40000310912,0x130005320a11,0x280013330a11,0x330a10,0x340a0f,0x1e000d350a0f,0x350a0e,0x360a0d,0x370a0c,0x380b0b,0x380b0a,0x390b0a,0x3a0b09,0x3a0b08,0x3b0b07,0x3b0b06,0x3c0c06,0x3c0c05,0x3d0c04,0x3d0c03,0x3e0c03,0x3e0c02,0x3e0c01,0x3f0c00,0x3f0d00,0x400d00,0xe000e400d01,0x1a0019400d02,0x230022400d03,0x2d002a400d04,0x360031400d05,0x3f003a400e06,0x470040400e07,0x4f0046400e08,0x57004c400e09,0x5f0052400e0a,0x6000513f0e0b,0x6800563f0e0c,0x6a00593f0f0c,0x71005e3f0f0d]
  | 6 => #[0x74005e3e0f0e,0x7b00633e0f0f,0x7e00633d0f10,0x8600673d0f11,0x8900683c0f12,0x8b006b3c1012,0x9300703c1013,0x9700703b1014,0x9a00713a1015,0x96006e391015,0x9e0072391016,0xa60076391017,0xa20073381017,0xaa0078371118,0xae0079361119,0xaa0076351119,0xaf007834111a,0xb3007933111b,0xbc007f32121c,0xb8007c31121c,0xbe007e30121d,0xba007b2f121d,0xbf007d2e121e,0xbc007a2d121e,0xbc007d2c131e,0xc2007f2b131f,0xbe007c2a131f,0xbb007929131f,0xb7007728131f,0xb7007927141f,0xb4007626141f,0xb0007325141f,0xa5006d25141e,0xa9007125151e,0xa5006e24151e,0x9a006724151d,0x8e005f24151c,0x93006325151c,0x87005b25151b,0x7e005725161a,0x70004d251619,0x760052261619,0x680047261618,0x6e004d271618,0x5f0041271617,0x660047281617,0x56003b281616,0x510038291715,0x4700312a1714,0x5000392b1714,0x3d00292b1713,0x3100202c1712,0x2300142d1711,0x3200222e1711,0xb00032e1710,0x2f170f,0x1c001030180f,0x30180e,0x31180d,0x32180c,0x33180b,0x34180a,0x35180a,0x351809]
  | 7 => #[0x361808,0x371807,0x381806,0x391905,0x3a1904,0x3b1903,0x3c1903,0x3c1902,0x3d1901,0x3e1900,0x3f1900,0x401900,0x240024411901,0x360035421902,0x3d003c421903,0x450044431903,0x530051441a04,0x590056441a05,0x660062451a06,0x6b0067461a06,0x71006c461a07,0x7c0076471a08,0x83007b471a09,0x8e0084481a0a,0x98008c491a0b,0xa200944a1a0c,0xa800994a1a0d,0xb200a04b1a0e,0xb900a44b1a0f,0xbd00a94c1b0f,0xc300ad4c1b10,0xca00b14c1b11,0xcd00b34d1b11,0xd400b74d1b12,0xdd00bd4e1b13,0xe400c04e1b14,0xeb00c34e1b15,0xed00c54f1b15,0xf400c84f1b16,0xfb00cb4f1b17,0x10200ce4f1b18,0x10b00d44f1c19,0x11200d64f1c1a,0x11900d94f1c1b,0x11700d84e1c1b,0x11e00da4e1c1c,0x12600dc4e1c1d,0x12400db4d1c1d,0x12c00dd4d1c1e,0x12a00dc4c1c1e,0x12800db4b1c1e,0x13000dd4b1c1f,0x13000e04a1d1f,0x12e00df491d1f,0x12c00de481d1f,0x12a00dd471d1f,0x12900dc461d1f,0x12700da451d1f,0x12500d9441d1f,0x12300d8431d1f,0x11b00d5431d1e,0x11900d4421d1e,0x11700d2411d1e,0x10c00ce401d1d]
  | 8 => #[0x10a00cc3f1d1d,0x10400cb3f1e1c,0x10100c93e1e1c,0xfe00c73d1e1c,0xf600c33d1e1b,0xea00bc3c1e1a,0xe200b73c1e19,0xdf00b43b1e19,0xd600af3b1e18,0xd300ac3a1e18,0xca00a73a1e17,0xbd009e391e16,0xb40097391e15,0xab0091391e14,0xa1008a391e13,0x93007e381e12,0x890076381e11,0x7f006e381e10,0x740065381e0f,0x68005b381e0e,0x630057391e0d,0x56004c391e0c,0x490040391e0b,0x390032391e0a,0x43003c3a1e0a,0x33002d3a1e09,0x1d00183a1e08,0x3a1e07,0x3b1e06,0x3c1e05,0x3c1e04,0x3c1e03,0x3d1f03,0x3d1e02,0x3e1e01,0x3e1f00,0x3f1f00,0xd000b84d1e11,0xd300bb4e1e11,0xdc00c14f1e12,0xe500c7501e13,0xee00cd511e14,0xf800d2521e15,0xfa00d4531e15,0x10100d7531e16,0x10a00dc541e17,0x11c00e4561e19,0x12500e7571e1a,0x14e00ee5b1d1f,0x14500ed5a1d1e,0x14300ec591d1e,0x13c00eb591d1d,0x13a00ea581d1d,0x13800e9571d1d,0x13100e7571d1c,0xf500cb4f1c16,0xec00c64e1c15,0xe300c14d1c14,0xe000bf4c1c14,0xd900bb4c1c13,0xd000b54b1c12,0xc600ae4a1c11,0xc300ab491c11,0xbc00a7491c10]
  | 9 => #[0x770070441b09,0x6b0065431b08,0x63005e431b07,0x550052421b06,0x460043411b05,0x3d003b411b04,0x340033411b03,0x290028401b03,0x1e001d401b02,0x110011401b01,0x401b00,0x3e1a02,0x3e1a03,0x900073e1a04,0x2300203e1a05,0x32002f3e1a06,0x3f003a3e1a07,0x41003b3d1a08,0x55004e3e1a09,0x5f00573e1a0a,0x7a006c3e190d,0x8300733e190e,0x8c007a3e190f,0x90007e3f190f,0x9900843f1910,0xa1008a3f1911,0xad0093401912,0xb50098401913,0xc0009f411914,0xd000a7421816,0xda00ad431817,0xe400b2441818,0xee00b7451819,0xf000b9461819,0xf700bb46181a,0xf900bd47181a,0x10100bf47181b,0x10300c048181b,0x10a00bf49171c,0x11300c24a171d,0x11500c34b171d,0x11e00c54c171e,0x12000c64d171e,0x12100c64e171e,0x12800c24f161f,0x12900c350161f,0x12b00c351161f,0x12d00c452161f,0x12c00be53151f,0x12e00be54151f,0x12900be55151e,0x12300be55151d,0x12200b756141d,0x11b00b756141c,0x11a00b755141c,0x11500b756141b,0x11300b755141b,0x10d00b655141a,0x10b00b055131a,0x10500b0551319,0xfd00af541318,0xf700af541317,0xf500ae531317,0xef00ae531316]
  | 10 => #[0xe900ad531315,0xe700ac521315,0xdf00a6521214,0xdd00a5511214,0xd700a4511213,0xd100a3511212,0xcf00a2501212,0xc900a1501211,0xc6009f4f1211,0xbe009b4e1210,0xb8009a4e120f,0xb500974d120f,0xae00924d110e,0xa6008e4c110d,0x9d00884b110c,0x9400834a110b,0x8a007c49110a,0x810075481109,0x77006e471108,0x700069471007,0x660060461006,0x61005b451006,0x5b0057451005,0x50004d441004,0x430041431003,0x3b0039421003,0x350034421002,0x240024411001,0x400f00,0x3f0f00,0x3e0f00,0x3d0f01,0x3c0f02,0x3c0f03,0x3b0f03,0x3a0f04,0x390e05,0x380e06,0x370e07,0x360e08,0x350e09,0x350e0a,0x340e0a,0x340e0b,0x330d0c,0x320d0c,0x320d0d,0x310d0e,0x310d0f,0x300d0f,0x300d10,0x2f0d11,0x2e0c12,0x1500062e0c13,0x23000d2d0c14,0x39001c2d0c15,0x4000212c0c16,0x4800242c0b17,0x56002d2c0b18,0x6200342c0b19,0x6700342c0a1a,0x7100392c0a1b,0x7b003e2c0a1c,0x8900452d0a1d]
  | 11 => #[0x81003e2d091d,0x8a00412d091e,0x8e00442e091e,0x9300462f091e,0x9a00492f091f,0x96004330081f,0x9a004531081f,0x9e004632081f,0x9a003f33071f,0x9d004134071f,0xa1004235071f,0xa5004436071f,0xa8004537071f,0xa2004437071e,0x9d003c38061e,0xa1003d39061e,0x9f003d3a061d,0xa3003e3b061d,0xa6003f3c061d,0x9800353c051c,0x9c00353d051c,0x9b00363e051b,0x9a00363f051a,0x8c002c3f0419,0x90002c400419,0x8f002c410418,0x8b002c410417,0x8e0033420417,0x8a0033420416,0x860033420415,0x80003e430315,0x7d003e430314,0x7a003e430313,0x76003e430312,0x7a0048440312,0x6d0048440211,0x6a0048440210,0x67004844020f,0x64004844020e,0x61004844020d,0x5e004844020c,0x52004844010b,0x50004844010a,0x48003e430109,0x46003e430108,0x43003e430107,0x41003e430106,0x390033420106,0x330033420005,0x330033420004,0x330033420003,0x240024410003,0x240024410002,0x400001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x31010f,0x30010f,0x2f0110,0x2e0111,0x2d0111]
  | 12 => #[0x2d0112,0x2c0112,0x2b0113,0x2b0214,0x2a0214,0x290215,0x280216,0x280217,0x270217,0x270218,0x260218,0x260319,0x250319,0x24031a,0x23031b,0x23041b,0x23041c,0x22041c,0x22041d,0x21041d,0x21041e,0x20051e,0x16000220071f,0x20071e,0x2a000921081e,0x21081d,0x1e000522081d,0x2e000b23081d,0x7000023081c,0x24000724081c,0x38001124091c,0x2f000d25091b,0x24000926091a,0x33001027091a,0x160003270919,0x2a000c280919,0x370014290919,0x300011290a18,0x3c00192a0a18,0x3500152b0a17,0x2d00112c0a16,0x24000c2d0a15,0x1a00072e0a14,0x2c00122f0a14,0x2f0016300b13,0x120004300b12,0x280012310b12,0x21000e320b11,0x30001a330b11,0x180009330b10,0xe0003340b0f,0x2d001a350c0f,0x120007350c0e,0x30000360c0d,0x370c0c,0x380c0b,0x380c0a,0x390c0a,0x3a0d09,0x3a0d08,0x3b0d07,0x3b0d06,0x3c0d06,0x3c0d05]
  | 13 => #[0x3d0d04,0x3d0d03,0x3e0d03,0x3e0e02,0x3e0e01,0x3f0e00,0x400e00,0xf000e400e01,0x1a0019400e02,0x240022400e03,0x250023400f03,0x2e002b400f04,0x370033400f05,0x40003b400f06,0x480042400f07,0x510048400f08,0x59004e400f09,0x600054400f0a,0x62005640100a,0x6300553f100b,0x6b005b3f100c,0x7300603f100d,0x7500613e100e,0x7d00663e100f,0x8000663d1010,0x8a006e3d1111,0x8e006f3c1112,0x9600733c1113,0x9900743b1114,0x9d00753a1115,0x990072391115,0xa4007a391216,0xac007e391217,0xa8007b381217,0xad007c371218,0xb1007e361219,0xad007b351219,0xb2007c34121a,0xba008233131b,0xc0008432131c,0xbc008131131c,0xc1008330131d,0xbe00802f131d,0xc300822e131e,0xc0007f2d131e,0xc300842d141e,0xc000812c141e,0xc600842b141f,0xc200812a141f,0xbf007e29141f,0xc3008329151f,0xbf008028151f,0xbb007e27151f,0xb8007b26151f,0xb4007825151f,0xad007625161e,0xa9007324161e,0x9e006c24161d,0x92006424161c,0x97006825161c,0x8e006425171b,0x82005b25171a,0x740051251719,0x7a0056261719]
  | 14 => #[0x6c004b261718,0x720051271718,0x630045271717,0x6a004b281717,0x5e0043281816,0x55003c291815,0x4c00352a1814,0x54003d2b1814,0x41002d2b1813,0x3600242c1812,0x29001a2d1811,0x3700262e1811,0x17000b2e1810,0x2f180f,0x30190e,0x31190d,0x32190c,0x33190b,0x34190a,0x35190a,0x351909,0x361908,0x371907,0x381906,0x3b1a03,0x3c1a03,0x3c1a02,0x3d1a01,0x3e1a00,0x3f1a00,0x401a00,0x240024411a01,0x360036421a02,0x3d003c421a03,0x450044431a03,0x6b0067461b06,0x72006d461b07,0x7d0076471b08,0x84007c471b09,0x8e0085481b0a,0x98008d491b0b,0xa300954a1b0c,0xa9009a4a1b0d,0xb300a24b1b0e,0xba00a64b1b0f,0xd500b94d1c12,0xde00bf4e1c13,0xe500c34e1c14,0xee00c84f1c15,0xfc00ce4f1c17,0x10300d14f1c18,0x12000de4e1d1c,0x12800e04e1d1d,0x12600df4d1d1d,0x12e00e14d1d1e,0x12c00e04c1d1e,0x12a00df4b1d1e,0x13200e14b1d1f,0x12900de451e1f,0x12700dd441e1f,0x12500dc431e1f,0x11d00d9431e1e,0x11b00d7421e1e,0x11900d6411e1e]
  | 15 => #[0x10f00d1401e1d,0x10c00cf3f1e1d,0x58004e391f0c,0x44003d3a1f0a,0x3a1f07,0x3b1f06,0x3c1f05,0x3c1f04,0x3c1f03,0x3d1f02,0x3e1f01,0x7a0074461e08,0x81007a461e09,0x900087481e0a,0x97008d481e0b,0xa20096491e0c,0xac009e4a1e0d,0xb600a64b1e0e,0xbd00aa4b1e0f,0xbf00ad4c1e0f,0xc900b44d1e10,0x14f00ef5c1d1f,0x12d00e2561c1c,0x12500e0551c1b,0x11c00dd541c1a,0x11300d9531c19,0x11100d8521c19,0x10800d4511c18,0xfe00d0501c17,0xc500ac4a1b11,0xc200aa491b11,0xbb00a5491b10,0xb1009e481b0f,0xa70096471b0e,0xa00091471b0d,0x950089461b0c,0x910085451b0c,0x8a007f451b0b,0x7f0076441b0a,0x550051421a06,0x460043411a05,0x3d003b411a04,0x340033411a03,0x290028401a03,0x1d001d401a02,0x110010401a01,0x3f1a01,0x600053e1904,0x22001f3e1905,0x31002e3e1906,0x3e00393e1907,0x40003a3d1908,0x54004d3e1909,0x5e00563e190a,0x68005e3e190b,0x7100653e190c,0x8a00783e180f,0x8f007c3f180f,0x9700823f1810,0xa000883f1811,0xac0091401812,0xb30096401813,0xbe009d411814,0xc800a3421815]
  | 16 => #[0xd800aa431717,0xe200af441718,0xeb00b3451719,0xee00b5461719,0xf500b746171a,0xf700b947171a,0xfe00bb47171b,0x10000bc48171b,0x10500b948161c,0x10700ba49161c,0x11000bd4a161d,0x11200be4b161d,0x11b00bf4c161e,0x11d00c04d161e,0x11c00bb4e151e,0x12500bc4f151f,0x12600bd50151f,0x12800bd51151f,0x12a00bd52151f,0x12900b753141f,0x12b00b754141f,0x12600b755141e,0x12300b055131e,0x11d00b055131d,0x11f00b056131d,0x11900b056131c,0x11700b055131c,0x11300b056131b,0x11100b055131b,0x10800a955121a,0x10200a9551219,0xfb00a8541218,0xf500a8541217,0xf300a8531217,0xed00a7531216,0xe500a1531115,0xe300a0521115,0xdd00a0521114,0xdb009f511114,0xd5009f511113,0xd0009e511112,0xcd009d501112,0xc7009c501111,0xc5009b4f1111,0xbb00934e1010,0xb500924e100f,0xb200904d100f,0xad008f4d100e,0xa4008b4c100d,0x9c00864b100c,0x9300814a100b,0x89007b49100a,0x880079490f0a,0x7f0072480f09,0x75006b470f08,0x700068470f07,0x66005f460f06,0x60005a450f06,0x5b0056450f05,0x4f004c440f04,0x430041430f03,0x3a0038420e03,0x340033420e02,0x240024410e01]
  | 17 => #[0x3e0e00,0x3d0e01,0x3c0e02,0x3c0d03,0x3b0d03,0x3a0d04,0x390d05,0x380d06,0x370d07,0x360d08,0x350d09,0x350c0a,0x340c0a,0x340c0b,0x330c0c,0x320c0c,0x320c0d,0x310c0e,0x310c0f,0x300b0f,0x300b10,0x2f0b11,0x2e0b12,0x2e0b13,0x2d0a14,0x40001d2c0a17,0x4e00262c0a18,0x5300262c0919,0x5f002c2c091a,0x6900322c091b,0x7300372c091c,0x6a002f2c081c,0x7900362d081d,0x8200392d081e,0x7d00332e071e,0x8200362f071e,0x8900382f071f,0x8d003a30071f,0x92003c31071f,0x8c003532061f,0x90003633061f,0x94003834061f,0x98003935061f,0x8d003035051f,0x91003136051f,0x94003237051f,0x8f003137051e,0x93003238051e,0x97003339051e,0x8b002939041e,0x8a002a3a041d,0x8e002a3b041d,0x91002b3c041d,0x8d002b3c041c,0x91002b3d041c,0x90002c3e041b,0x8300213e031b,0x8400213f031a,0x8000213f0319,0x840021400319,0x750024410218,0x720024410217,0x750033420217,0x730033420216]
  | 18 => #[0x700033420215,0x73003e430215,0x71003e430214,0x5b003e430113,0x5a003e430112,0x5d0048440112,0x5c0048440111,0x5a0048440110,0x59004844010f,0x48004844000e,0x48004844000d,0x48004844000c,0x48004844000b,0x48004844000a,0x3e003e430009,0x3e003e430008,0x3e003e430007,0x3e003e430006,0x330033420006,0x3a0106,0x390106,0x380107,0x370108,0x370109,0x36010a,0x35010a,0x34010b,0x34020c,0x33020c,0x32020d,0x31020e,0x31020f,0x30020f,0x2f0210,0x2e0211,0x2d0211,0x2d0312,0x2c0312,0x2b0313,0x2b0314,0x2a0314,0x290315,0x290415,0x280416,0x280417,0x270417,0x270418,0x260418,0x260419,0x250419,0x24051a,0x23051b,0x23051c,0x22051c,0x34000d20081f,0x46001720091f,0x32000d20091e,0x3e001321091e,0x27000921091d,0x35000f22091d,0x440019220a1d,0x4d001e230a1d,0x3b0014230a1c,0x45001b240a1c]
  | 19 => #[0x3e0017250a1b,0x350012260a1a,0x400019270a1a,0x390017270b19,0x43001e280b19,0x4c0024290b19,0x3c001a290b18,0x4600212a0b18,0x3f001d2b0b17,0x3200182e0c14,0x3d00212f0c14,0x37001d300c13,0x21000e300c12,0x310019310c12,0x31001c320d11,0x3d0026330d11,0x2a0018330d10,0x230013340d0f,0x320020350d0f,0x1c000e350d0e,0x140009360d0d,0xa0003370d0c,0xd0006380e0b,0x380e0a,0x390e0a,0x3a0e09,0x3a0e08,0x3b0e07,0x3b0e06,0x3c0e06,0x3c0e05,0x3d0f04,0x3d0f03,0x3e0f03,0x3e0f02,0x3e0f01,0xf000f401001,0x1b001a401002,0x250023401003,0x2f002c401004,0x380034401005,0x41003c401006,0x490043401007,0x53004b401108,0x5b0051401109,0x63005740110a,0x6500573f110b,0x6d005d3f110c,0x7500633f110d,0x7700633e110e,0x81006b3e120f,0x84006c3d1210,0x8c00713d1211,0x9000723c1212,0x9800773c1213,0x9c00783b1214,0xa2007c3a1315,0x9e0079391315,0xa7007e391316,0xaf0082391317,0xab007f381317,0xb00081371318,0xb40082361319,0xb0007f351319]
  | 20 => #[0xb5008134131a,0xb8008534141a,0xbe008733141b,0xc3008832141c,0xbf008631141c,0xc5008730141d,0xc100852f141d,0xc500892f151d,0xcb008b2e151e,0xc700892d151e,0xc400862c151e,0xca00882b151f,0xc600862a151f,0xc6008829161f,0xc3008528161f,0xbf008227161f,0xbc007f26161f,0xb8007c25161f,0xb1007a25171e,0xad007724171e,0xa2007024171d,0x96006824171c,0x9e007025181c,0x92006825181b,0x85005f25181a,0x780055251819,0x7d005a261819,0x70004f261818,0x760055271818,0x670049271817,0x6d004f281817,0x590040291915,0x4f00392a1914,0x5700402b1914,0x4500312b1913,0x3a00292c1912,0x2e001e2d1911,0x3b002a2e1911,0x1e00122e1910,0x2f190f,0x22001530190f,0x321a0c,0x331a0b,0x341a0a,0x351a0a,0x351a09,0x361a08,0x371a07,0x381a06,0x391a05,0x3a1a04,0x3d1b01,0x3e1b00,0x240024411b01,0x360036421b02,0x3d003c421b03,0x450044431b03,0x530051441b04,0x5a0057441b05,0x660062451b06,0x8f0086481c0a,0x99008e491c0b,0xa300974a1c0c,0xaa009b4a1c0d]
  | 21 => #[0xb400a34b1c0e,0xbb00a74b1c0f,0xbe00aa4c1c0f,0xc400ae4c1c10,0xcb00b34c1c11,0xce00b54d1c11,0x10500d44f1d18,0x10c00d74f1d19,0x11400da4f1d1a,0x11b00dc4f1d1b,0x11900db4e1d1b,0x13200e44a1e1f,0x13000e3491e1f,0x12f00e2481e1f,0x12d00e1471e1f,0x12b00e0461e1f,0xac0093391f14,0x950080381f12,0x800070381f10,0x750067381f0f,0x69005d381f0e,0x640059391f0d,0x4a0042391f0b,0x3a0033391f0a,0x34002f3a1f09,0x1e001a3a1f08,0x110011401e01,0x2c002c411e02,0x3e003d421e03,0x4d004b431e04,0x550052431e05,0x62005e441e06,0x6e006a451e07,0x8c0084471e0a,0xa500994a1e0c,0xde00c3501e12,0xf100cf521e14,0x10300d9541e16,0x10c00dd551e17,0x11500e1561e18,0x12000e6581e19,0x12800ea591e1a,0x13100ed5a1e1b,0x13a00ef5b1e1c,0x13f00ec5b1d1d,0x14100ed5c1d1d,0x14800ee5c1d1e,0x14a00ee5d1d1e,0x15100ef5d1d1f,0x15300f05e1d1f,0x14d00ea5c1c1f,0x14600e95c1c1e,0x14400e85b1c1e,0x14300e85a1c1e,0x13c00e75a1c1d,0x13a00e6591c1d,0x13100e4581c1c,0x12f00e3571c1c,0x12800e2571c1b,0x12600e1561c1b,0x11d00de551c1a,0x11500db541c19,0x10a00d4531b18,0x10800d2521b18]
  | 22 => #[0xff00ce511b17,0xf600ca501b16,0xda00bb4d1b13,0xd100b54c1b12,0xc800ae4b1b11,0xbe00a84a1b10,0xb400a1491b0f,0xb0009c481a0f,0xa90098481a0e,0x9f0090471a0d,0x98008b471a0c,0x940087461a0c,0x8d0082461a0b,0x820079451a0a,0x76006f441a09,0x6f0069441a08,0x62005d431a07,0x5b0057431a06,0x4d004a421a05,0x340033411903,0x1d001d401902,0x110010401901,0x3f1901,0x3e1902,0x3e1903,0x30002d3e1806,0x3d00383e1807,0x4900433e1808,0x53004c3e1809,0x5d00543e180a,0x67005c3e180b,0x7000643e180c,0x79006b3e180d,0x8200723e180e,0x8e007b3f170f,0x9600803f1710,0x9e00863f1711,0xaa008e401712,0xb20093401713,0xbc009a411714,0xc700a0421715,0xcc00a1421616,0xd600a6431617,0xe000ab441618,0xe900af451619,0xec00b1461619,0xf300b346161a,0xf500b447161a,0xf900b247151b,0xfc00b348151b,0x10200b448151c,0x10500b549151c,0x10d00b74a151d,0x10f00b84b151d,0x11100b94c151d,0x11800ba4c151e,0x11a00ba4d151e,0x11900b54e141e,0x12200b64f141f,0x12300b650141f,0x12500b651141f,0x12700b752141f,0x12400b052131f,0x12600b053131f]
  | 23 => #[0x12800b054131f,0x12900b055131f,0x12000a955121e,0x12200a956121e,0x11c00a956121d,0x11600a956121c,0x10d00a956111b,0x10800a956111a,0x10000a5551119,0xfa00a5551118,0xf000a1541017,0xeb00a1541016,0xe3009d531015,0xdb0099521014,0xd30098511013,0xce0098511012,0xc90091500f12,0xc40091500f11,0xc100904f0f11,0xbc008f4f0f10,0xb4008d4e0f0f,0xac008b4d0f0e,0xa300874c0f0d,0x9e00864c0f0c,0x9900804b0e0c,0x90007b4a0e0b,0x8b00794a0e0a,0x870076490e0a,0x7e0070480e09,0x79006e480e08,0x6f0066470e07,0x65005e460e06,0x600059450e06,0x5a0055450d05,0x4e004b440d04,0x420040430d03,0x3a0038420d03,0x340033420d02,0x240024410d01,0x3e0c00,0x3d0c01,0x3c0c02,0x3c0c03,0x3b0c03,0x3a0c04,0x390c05,0x380c06,0x380b06,0x370b07,0x360b08,0x360b09,0x350b0a,0x340b0a,0x340b0b,0x330a0c,0x320a0d,0x310a0e,0x310a0f,0x300a0f,0x300a10,0x2f0a11,0x2f0912,0x2e0912,0x2e0913]
  | 24 => #[0x2d0914,0x2e00112d0916,0x27000b2c0817,0x3a00162c0818,0x49001e2c0819,0x4a001c2c071a,0x5600212c071b,0x6000262c071c,0x67002a2d071c,0x70002d2d071d,0x6500252d061d,0x72002a2e061e,0x77002d2f061e,0x7f002f2f061f,0x77002830051f,0x7c002a31051f,0x80002b32051f,0x85002d33051f,0x77002333041f,0x7c002534041f,0x80002635041f,0x84002736041f,0x88002837041f,0x83002737041e,0x78001e38031e,0x7c001f39031e,0x7c001f3a031d,0x8000203b031d,0x6d00153b021d,0x6d00163c021c,0x7100163d021c,0x7200163e021b,0x6f00163e021a,0x7300163f021a,0x57000b3f0119,0x5b000b400119,0x5c0024410118,0x5b0024410117,0x5d0033420117,0x5c0033420116,0x330033420015,0x3e003e430015,0x3e003e430014,0x3e003e430013,0x3e003e430012,0x480048440012,0x480048440011,0x480048440010,0x48004844000f,0x3d0203,0x3c0203,0x3b0204,0x3b0205,0x3a0206,0x390206,0x390207,0x380208,0x370209,0x37030a,0x36030a,0x35030b,0x34030c,0x33030d,0x32040e]
  | 25 => #[0x31040f,0x300410,0x2f0411,0x2e0411,0x2e0412,0x2d0412,0x2c0413,0x2b0514,0x2a0515,0x290515,0x290516,0x280517,0x270517,0x270618,0x260618,0x260619,0x250619,0x24061a,0x23061b,0x23071b,0x22071c,0x21071d,0x21071e,0x17000320081e,0x530020200a1f,0x430017200a1e,0x4c001c210a1e,0x570025210b1e,0x500021220b1d,0x580026230b1d,0x500023240b1c,0x610030250c1c,0x530027250c1b,0x5a002d260c1b,0x530029270c1a,0x4c0025280c19,0x54002b290c19,0x55002f2a0d18,0x4f002b2b0d17,0x4a002b2e0d15,0x3a001f2e0d14,0x4400272f0d14,0x440029300e13,0x3d0026310e12,0x370022320e11,0x42002b330e11,0x31001d330e10,0x2a0019340e0f,0x370025350e0f,0x230015350e0e,0x230016360f0d,0x1c0011370f0c,0x16000c380f0b,0xf0008390f0a,0x900043a0f09,0x3a0f08,0x3b0f07,0x3b1006,0x3c1006,0x3c1005,0x3d1004,0x3d1003,0x3e1003,0x3e1002]
  | 26 => #[0x3e1001,0x3f1000,0xf000f401101,0x1b001a401102,0x250024401103,0x2f002d401104,0x41003d411105,0x4a0045411206,0x52004c411207,0x5a0052411208,0x610058411209,0x64005940120a,0x6c005f40120b,0x74006540120c,0x7d006c40130d,0x80006d3f130e,0x8800723f130f,0x9000773f1310,0x9300783e1311,0x9b007d3e1312,0x9600793d1312,0x9e007e3d1313,0xa2007f3c1314,0xa400823c1414,0xa900833b1415,0xb100883b1416,0xb500893a1417,0xba008a391418,0xb60087381418,0xbe008c381419,0xbd008d371519,0xc2008e36151a,0xc8009035151b,0xcd009234151c,0xc9008f33151c,0xcf009132151d,0xcc008e31151d,0xcb009030161d,0xd5009530161e,0xd100922f161e,0xce00902e161e,0xd400922d161f,0xd1008f2c161f,0xd100912b171f,0xcd008f2a171f,0xca008c29171f,0xc6008928171f,0xc3008727171f,0xc6008b27181f,0xbc008527181e,0xb8008226181e,0xad007b26181d,0xa2007426181c,0x9a007026191b,0x8e006726191a,0x860062271919,0x790058271918,0x7e005d281918,0x710053281917,0x69004d291916,0x6000472a1915,0x53003d2a1a14,0x5b00442b1a14,0x4900352b1a13]
  | 27 => #[0x3e002d2c1a12,0x3200232d1a11,0x3e002e2e1a11,0x2400172e1a10,0xd00052f1a0f,0x26001a301a0f,0x301a0e,0x311a0d,0x341b0a,0x351b0a,0x351b09,0x361b08,0x371b07,0x381b06,0x391b05,0x3a1b04,0x3b1b03,0x3c1b03,0x3c1b02,0x240024411c01,0x360036421c02,0x3e003c421c03,0x460044431c03,0x530051441c04,0x60005d451c05,0x660063451c06,0x6b0068461c06,0x72006d461c07,0x7d0077471c08,0x880080481c09,0x920089491c0a,0x9d00924a1c0b,0xa6009a4b1c0c,0xad009e4b1c0d,0xb700a64c1c0e,0xc100ae4d1d0f,0xc800b24d1d10,0xcf00b74d1d11,0xd200b94e1d11,0xd800bd4e1d12,0xe200c34f1d13,0xe900c74f1d14,0xf000ca4f1d15,0xf200cc501d15,0xf900d0501d16,0x10700d6501d18,0x10e00d9501d19,0x11600db501d1a,0x11d00de501d1b,0x12400e0501d1c,0x12600e4501e1c,0x12c00e54f1e1d,0x13200e64e1e1e,0x13000e54d1e1e,0x13800e74d1e1f,0x13600e64c1e1f,0x13400e54b1e1f,0x12100db451e1e,0x11f00da441e1e,0x11300d4421e1d,0x11100d3411e1d,0x10600cd401e1c,0xfb00c73f1e1b,0xf900c53e1e1b]
  | 28 => #[0xf000c13e1e1a,0xf200c33e1f1a,0xe500ba3d1e19,0xe700bc3d1f19,0xd900b23c1e18,0xd200af3c1f17,0xcf00ac3b1f17,0xc600a63b1f16,0xbd00a03b1f15,0xba009d3a1f15,0xb000963a1f14,0xa700903a1f13,0x9e00883a1f12,0x8f007d391f11,0x850075391f10,0x7b006c391f0f,0x700063391f0e,0x5f00553a1f0c,0x52004a3a1f0b,0x2f002a3b1f08,0x1700143b1f07,0x11000f3c1f06,0x3e1f02,0x240024411e01,0x670064451e06,0x85007e471e09,0x9b0090491e0b,0xaf00a14b1e0d,0xc200b04d1e0f,0xcc00b64e1e10,0xd500bd4f1e11,0xe800c9511e13,0xfc00d6541e15,0x14c00e95b1c1f,0x13800e5581c1d,0x10600d1511b18,0xfd00cd501b17,0xe100be4d1b14,0xd800b94c1b13,0xce00b34b1b12,0xa60095471a0e,0x89007e451a0b,0x7e0075441a0a,0x6a0064431a08,0x290027401903,0x3f1902,0x7600693f180c,0x7e00703f180d,0x8700763f180e,0x92007f40170f,0x9a0084401710,0xa20089401711,0xa5008c411711,0xad0091411712,0xb80098421713,0xbf009c421714,0xc2009f431714,0xc900a3431715,0xd100a5441616,0xd800a8441617,0xdb00aa451617,0xe200ad451618,0xe400ae461618,0xee00b2471619]
  | 29 => #[0xf700b648161a,0xfe00b449151b,0x10000b54a151b,0x10700b64a151c,0x10900b74b151c,0x11300ba4d151d,0x11e00bc4f151e,0x11b00b54f141e,0x11d00b650141e,0x12b00b056131f,0x12500b056131e,0x12400ad57121e,0x11e00ad57121d,0x11800ad57121c,0x10f00ad57111b,0x10a00ad57111a,0x10200a9561119,0xf200a5551017,0xe500a1541015,0xdd009d531014,0xd60099521013,0xcc0095510f12,0xa6008a4d0f0d,0x94007e4b0e0b,0x390c06,0x370b08,0x340a0c,0x320a0e,0x310a10,0x300a11,0x2f0913,0x27000d2e0915,0x3a00192e0916,0x3f001a2e0817,0x3400132d0817,0x44001c2d0818,0x5100232d0819,0x5200202d071a,0x5d00252d071b,0x6c002d2e071c,0x7500302e071d,0x7a00332f071d,0x70002a2f061d,0x7c002f30061e,0x81003131061e,0x88003331061f,0x89002e34051f,0x8b002938041f,0x8f002a39041f,0x8000203a031e,0x8300203b031e,0x8300203c031d,0x8700213d031d,0x7400163d021d,0x7700163e021d,0x7500163e021c,0x7800163f021c,0x7600163f021b,0x79001640021b,0x77001640021a,0x79002441021a,0x5d0024410119,0x5f0033420119,0x5e0033420118]
  | 30 => #[0x60003e430118,0x60003e430117,0x610048440116,0x480048440015,0x480048440014,0x480048440013,0x500050450012,0x500050450011,0x500050450010,0x50005045000f,0x50005045000e,0x50005045000d,0x50005045000c,0x480048440009,0x480048440008,0x3a0205,0x380207,0x35030a,0x33030c,0x32030d,0x30040f,0x2f0410,0x2c0412,0x2a0514,0x280516,0x540021220a1e,0x5e002a220b1e,0x5f002b240b1d,0x580028250b1c,0x670035260c1c,0x610032270c1b,0x5b002f280c1a,0x5c00312a0c19,0x5c00342b0d18,0x5e00372d0d17,0x50002e2d0d16,0x5300322f0d15,0x4d002f300d14,0x4d0031310e13,0x47002e320e12,0x3c0028340e10,0x320022360e0e,0x320023370f0d,0x2e0021380f0c,0x2a001f390f0b,0x27001d3a0f0a,0x600023b0f08,0x3d1005,0x3f1001,0x390035401105,0x42003e401206,0x4b0045401207,0x54004c401208,0x5c0053401209,0x6600593f120b,0x6e005f3f120c,0x7800673f130d,0x83006d3e130f,0x8b00733e1310,0x8e00743d1311,0x9200753c1312,0x9a007a3c1313,0x9e007b3b1314,0x9c007b3a1414]
  | 31 => #[0xa500803a1415,0xa90081391416,0xb10086391417,0xae0083381417,0xb20085371418,0xb70086361419,0xba008a361519,0xb60087351519,0xbf008c35151a,0xbb008934151a,0xc1008b33151b,0xc6008d32151c,0xc3008a31151c,0xc8008c30151d,0xc8008e2f161d,0xcb008d2d161e,0xc7008b2c161e,0xcd008d2b161f,0xca008a2a161f,0xbf008426171f,0xc3008826181f,0xb5007f25181e,0xa9007825181d,0x95006c25191b,0x89006325191a,0x81005e261919,0x6b004d271917,0x620047281916,0x5a0057441c05,0xbf00ac4c1d0f,0xc500b04c1d10,0xd600bb4d1d12,0xdf00c14e1d13,0xe600c54e1d14,0x12200e14e1e1c,0x12a00e44e1e1d,0x12800e34d1e1d,0x12e00e44c1e1e,0x12c00e34b1e1e,0xec00bf3c1f1a,0xe100b73b1f19,0xcc00a93a1f17,0xbf00a0391f16,0xb6009a391f15,0xa3008c391f13,0x8b0078381f11,0x240024411f01,0x5b0058441f05,0x670064451f06,0x73006f461f07,0x86007f471f09,0x9b0091491f0b,0xa5009a4a1f0c,0xb000a24b1f0d,0xb900a94c1f0e,0xc300b14d1f0f,0xcd00b84e1f10,0xd600bf4f1f11,0xdf00c5501f12,0xe900cb511f13,0xf200d1521f14,0x10400db541f16,0x10d00e0551f17,0x11f00e8571f19]
  | 32 => #[0x12800ec581f1a,0x14e00f25a1e1f,0x14d00f2591e1f,0x14300f0581e1e,0x14200ef571e1e,0x13900ec561e1d,0x13700eb551e1d,0x12f00e9551e1c,0x12e00e8541e1c,0x12c00e4541d1c,0x12300e1531d1b,0x11900de521d1a,0x11000da511d19,0xfc00cf4e1d17,0xfa00ce4d1d17,0xf200ca4d1d16,0xe900c54c1d15,0xdf00bf4b1d14,0xdd00bd4a1d14,0xd600b94a1d13,0xcc00b2491d12,0xc200ab481d11,0xb800a3471d10,0xad009b461d0f,0xac009a461c0f,0xa50095461c0e,0x9a008c451c0d,0x8f0083441c0c,0x87007d441c0b,0x7b0073431c0a,0x6f0068421c09,0x660061421c08,0x5e0059421c07,0x4f004c411c06,0x3f1b02,0x1400133f1b03,0x2500243f1b04,0x3300303f1b05,0x3e003b3f1b06,0x4900453f1b07,0x53004e3f1b08,0x5d00563f1b09,0x67005e3f1b0a,0x6f00653f1a0b,0x78006c3f1a0c,0x7d0071401a0c,0x860078401a0d,0x8e007e401a0e,0x960084401a0f,0x9a0087411a0f,0xa2008d411a10,0xaa0093411a11,0xad0095421a11,0xb4009b421a12,0xb7009d431a12,0xbf00a2431a13,0xc700a6431a14,0xc900a9441a14,0xcf00aa441915,0xd200ad451915,0xd900b0451916,0xe300b6461917,0xed00bb471918,0xf600bf481919]
  | 33 => #[0xf800c1491919,0x10000c349191a,0x10200c54a191a,0x10900c74a191b,0x10b00c84b191b,0x11200c74c181c,0x11400c84d181c,0x11b00c94d181d,0x11d00ca4e181d,0x11f00cb4f181d,0x12600cc4f181e,0x12800cd50181e,0x12a00ce51181e,0x13200cf52181f,0x13300ca54171f,0x13500cb55171f,0x13700cb56171f,0x13400c556161f,0x13600c557161f,0x12f00c557161e,0x12900c557161d,0x12600be57151d,0x12800be58151d,0x12000be57151c,0x11a00be57151b,0x11300be57151a,0x11100bd56151a,0x10b00bd561519,0x10900b7561419,0x10100b6551418,0xfb00b5551417,0xf300b4541416,0xe100ab521314,0xdb00aa521313,0xc200a14f1310,0x560052441105,0x391006,0x370f08,0x360f09,0x340f0c,0x330f0d,0x320e0e,0x320e0f,0x310e10,0x2a0016310e11,0x150007300e11,0x32001c300e12,0x3900212f0e13,0x5f003a2f0d16,0x64003d2e0d17,0x7000442e0d18,0x7500442e0c19,0x7f00492e0c1a,0x84004d2f0c1a,0x8d00512f0c1b,0x9600552f0c1c,0x90004f2f0b1c,0x940051300b1c,0x9c0055300b1d,0xa00057310b1d,0xa8005a310b1e,0xa20052310a1e,0xa60054320a1e,0xa90056330a1e]
  | 34 => #[0xb10058330a1f,0xb4005a340a1f,0xb7005b350a1f,0xb4005536091f,0xb8005637091f,0xbb005738091f,0xbe005839091f,0xba00503a081f,0xbd00513b081f,0xb800513b081e,0xbb00523c081e,0xbe00523d081e,0xb700493d071e,0xb500493e071d,0xb8004a3f071d,0xb6004a40071c,0xb9004a41071c,0xb4004a41071b,0xaf004042061b,0xab004042061a,0xa90040430619,0xac0048440619,0xa80048440618,0x9c0048440517,0x9f0050450517,0x9b0050450516,0x970050450515,0x930050450514,0x960058460514,0x8c0058460413,0x880058460412,0x850058460411,0x810058460410,0x7d005846040f,0x79005846040e,0x71005846030d,0x69005045030c,0x65005045030b,0x62005045030a,0x550048440209,0x520048440208,0x4f0048440207,0x42003e430205,0x240024410101,0x3d0101,0x3b0003,0x380006,0x360009,0x34000a,0x32000c,0x31000d,0x30000e,0x2f000f,0x2e0010,0x22061e,0x23061e,0x23061d,0x24061d,0x25000724071d,0x33000d25071d,0x19000325071c,0x2b000a26071c,0x23000727071b,0x31000d28071b]
  | 35 => #[0x17000328071a,0x2a000a29071a,0x3500112a0819,0x4000182b0819,0x3500162f0915,0x40001e300915,0x2f0014300914,0x3b001c310914,0x37001a320913,0x24000e320912,0x320018330912,0x36001d340a11,0x32001c350a10,0x2e001a360a0f,0x2b0019370a0e,0x290018380a0d,0xf0005380a0c,0x270018390a0c,0x16000c390b0b,0x15000b3a0b0a,0x15000d3b0b09,0x3b0b08,0x3c0b07,0x3c0b06,0x3d0c06,0x3d0c05,0x3f0c01,0x2800243f0d05,0x34002f3f0e06,0x3e00373f0e07,0x47003e3f0e08,0x5000453f0e09,0x5000443e0e0a,0x59004a3e0e0b,0x6100503e0e0c,0x5c004d3d0f0c,0x6500533d0f0d,0x6e00593d0f0e,0x7000593c0f0f,0x7300593b0f10,0x7c005f3b0f11,0x76005a3a0f11,0x7f005f3a0f12,0x7d005f391012,0x850064391013,0x890065381014,0x8d0066371015,0x910068361016,0x9a006c361017,0x960069351017,0x9d006f341118,0xa20070331119,0x9e006d321119,0xa3006f31111a,0xa8007030111b,0xa4006d2f111b,0xb100772f121c,0xad00742e121c,0xb300762d121d,0xaf00732c121d,0xab00702b121d,0xb400752b121e,0xb100722a121e,0xad006f29121e]
  | 36 => #[0xb1007429131e,0xad007128131e,0xb3007427131f,0xaf007126131f,0xab006e25131f,0xac007024141f,0xa8006d23141f,0x9d006623141e,0x9d006722151e,0x91005f22151d,0x89005b23151c,0x7c005223151b,0x78005224161a,0x2b002b411902,0x4c004a431a04,0x780072461a08,0x8a0080471a0a,0x940089481a0b,0x9e0091491a0c,0xa50096491a0d,0xaf009d4a1a0e,0xb600a24a1a0f,0xc100aa4b1b10,0xdf00bc4c1b14,0xe600c04c1b15,0xef00c54d1b16,0xf400c64c1b17,0xf600c84d1b17,0xfe00cb4d1b18,0xfb00c94c1b18,0x10400d04c1c19,0x10c00d24c1c1a,0x11300d54c1c1b,0x11100d44b1c1b,0x11900d64b1c1c,0x11e00d84a1c1d,0x11c00d6491c1d,0x12400d9491c1e,0x12200d8481c1e,0x12000d6471c1e,0x12800d9471c1f,0x12100d7421d1f,0x11f00d6411d1f,0x11d00d4401d1f,0x11a00d33f1d1f,0x11200cf3f1d1e,0x11000cd3e1d1e,0x10d00cc3d1d1e,0x10200c63c1d1d,0xff00c43b1d1d,0xf900c33b1e1c,0xf600c13a1e1c,0xea00ba391e1b,0xe100b4391e1a,0xde00b2381e1a,0xd500ac381e19,0xd200aa371e19,0xc900a4371e18,0xc0009e371e17,0xb20094361e16,0xa9008d361e15,0x9f0085361e14,0x94007e361e13,0x8a0076361e12]
  | 37 => #[0x7f006d361e11,0x740063361e10,0x680059361e0f,0x6e005f371e0f,0x620055371e0e,0x540049371e0d,0x45003c371e0c,0x3f0037381e0b,0x2c0025381e0a,0x24001e391e09,0x391e08,0x391e07,0x3a1e06,0x3b1e05,0x3b1e04,0x14a00ed591d1f,0x14100eb581d1e,0x14000ea571d1e,0x13700e8561d1d,0x13500e7551d1d,0x12e00e5551d1c,0xf100c84d1c16,0xe700c24c1c15,0xde00bd4b1c14,0xdb00bb4a1c14,0xd400b64a1c13,0xcb00b0491c12,0xc100a9481c11,0xb600a2471c10,0x6e0067421b09,0x660060421b08,0x5e0059421b07,0x4f004b411b06,0x3f1a02,0x1400123f1a03,0x2500233f1a04,0x32002f3f1a05,0x3e003a3f1a06,0x4800443f1a07,0x53004d3f1a08,0x5c00553f1a09,0x66005d3f1a0a,0x85007640190d,0x8d007c40190e,0x95008240190f,0x98008641190f,0xa0008b411910,0xa80091411911,0xab0093421911,0xb30098421912,0xb6009b431912,0xbe00a0431913,0xc500a4431914,0xc800a6441914,0xd700ad451816,0xe100b3461817,0xeb00b7471818,0xf400bc481819,0xf600bd491819,0xfe00bf49181a,0x10000c14a181a,0x10700c34a181b,0x10900c44b181b,0x11000c24c171c]
  | 38 => #[0x11200c34d171c,0x11900c44d171d,0x11b00c54e171d,0x11c00c64f171d,0x12300c74f171e,0x12500c850171e,0x12700c851171e,0x13200c555161f,0x13100be56151f,0x13300be57151f,0x12d00be57151e,0x12300b757141d,0x12500b858141d,0x11d00b757141c,0x11700b757141b,0x11100b757141a,0x10d00b056131a,0x10700b0561319,0xff00af551318,0xf900af551317,0xf100ae541316,0xd900a5521213,0xc1009d4f1210,0x550051441005,0x390e06,0x370e08,0x360e09,0x340d0c,0x330d0d,0x320d0e,0x320d0f,0x310d10,0x21000f310d11,0x300d11,0x2a00132f0c13,0x4d002c2f0c15,0x5a00342f0c16,0x5800302e0b17,0x6400372e0b18,0x6f003d2e0b19,0x72003c2e0a1a,0x7800402f0a1a,0x8100442f0a1b,0x8a00482f0a1c,0x8e004a300a1c,0x96004d300a1d,0x8f004630091d,0x94004831091d,0x9b004b31091e,0x9f004d32091e,0xa3004f33091e,0xa6004a34081f,0xac004638071f,0xaf004739071f,0xb200473a071f,0xb500483b071f,0xb000483b071e,0xab003f3c061e,0xae00403d061e,0xad00403e061d,0xb000403f061d,0xa6003640051c,0xa8003641051c,0xa4003641051b]
  | 39 => #[0xa7003642051b,0xa3003642051a,0x98003e430419,0x9b0048440419,0x980048440418,0x940048440417,0x970050450417,0x930050450416,0x900050450415,0x870050450315,0x840050450314,0x870058460314,0x840058460313,0x810058460312,0x740058460211,0x720058460210,0x6f005846020f,0x6d005846020e,0x6a005846020d,0x63005045020c,0x57005045010b,0x55005045010a,0x4e0048440109,0x4c0048440108,0x4a0048440107,0x3e003e430005,0x240024410001,0x3d0001,0x2f010f,0x2e0110,0x1e000422071e,0x42001423081e,0x3a001124081d,0x44001725081d,0x33000e25081c,0x3e001426081c,0x4b001d26091c,0x45001a27091b,0x4d002028091b,0x3e001728091a,0x48001d29091a,0x42001a2a0919,0x4b00202b0919,0x4900232d0a17,0x5100292e0a17,0x4400212e0a16,0x3e001e2f0a15,0x480025300a15,0x39001b300a14,0x430023310a14,0x450028320b13,0x36001d320b12,0x410026330b12,0x3c0024340b11,0x380022350b10,0x340020360b0f,0x390025360c0f,0x360024370c0e,0x330022380c0d,0x200013380c0c,0x300021390c0c,0x1d0012390c0b,0x1b00113a0c0a,0x1f00163b0d09]
  | 40 => #[0x3b0d08,0x3c0d07,0x3d0d06,0x3d0d05,0x3f0e01,0x2a00263f0f05,0x3500303f0f06,0x3f00383f0f07,0x4800403f0f08,0x5100473f0f09,0x5200463e0f0a,0x5300483e100a,0x5c004f3e100b,0x6500553e100c,0x5e004f3d100c,0x6700553d100d,0x70005b3d100e,0x73005c3c100f,0x76005d3b1010,0x8100653b1111,0x7b00613a1111,0x8400673a1112,0x7f0062391112,0x880068391113,0x8c0069381114,0x90006a371115,0x970070361216,0xa00075361217,0x9c0071351217,0xa10073341218,0xa60075331219,0xa10071321219,0xa7007331121a,0xaf007a30131b,0xab00772f131b,0xb5007c2f131c,0xb100792e131c,0xb6007b2d131d,0xb300782c131d,0xaf00752b131d,0xb8007a2b131e,0xb500772a131e,0xb5007929141e,0xb1007628141e,0xbb007c28141f,0xb0007524151f,0xac007123151f,0xa1006b23151e,0xa1006c22161e,0x95006422161d,0x8d006023161c,0x84005b23171b,0x7c005624171a,0x2c002b411a02,0x790072461b08,0x8a0081471b0a,0x95008a481b0b,0x9f0092491b0c,0xa60097491b0d,0xb0009f4a1b0e,0xb700a34a1b0f,0xd200b74c1c12,0xf600c94c1c17,0xf800cb4d1c17]
  | 41 => #[0xff00ce4d1c18,0xfd00cc4c1c18,0x11b00da4b1d1c,0x12000db4a1d1d,0x11e00da491d1d,0x12600dd491d1e,0x12400db481d1e,0x12200da471d1e,0x11f00d8401e1f,0x11d00d63f1e1f,0x11400d33f1e1e,0x11200d13e1e1e,0x10f00cf3d1e1e,0x10400c93c1e1d,0x10100c73b1e1d,0x47003e371f0c,0x2e0027381f0a,0x391f07,0x3a1f06,0x3b1f05,0x3b1f04,0xb900a84c1e0e,0x14c00ee5a1d1f,0x12a00e0541c1c,0x12100de531c1b,0x11800da521c1a,0x10f00d7511c19,0x10d00d5501c19,0xfa00cd4e1c17,0xbf00a7481b11,0xb500a0471b10,0xab0098461b0f,0xa40093461b0e,0x99008b451b0d,0x8e0082441b0c,0x86007c441b0b,0x7a0072431b0a,0x4e004b411a06,0x2400223f1904,0x32002f3f1905,0x3d00393f1906,0x4800433f1907,0x52004c3f1908,0x5c00543f1909,0x65005c3f190a,0x6e00643f190b,0x77006b3f190c,0x7c007040190c,0x94008140180f,0x97008441180f,0x9f0089411810,0xa7008e411811,0xaa0091421811,0xb20096421812,0xb50099431812,0xbc009d431813,0xc400a1431814,0xc600a4441814,0xce00a8441815,0xd000aa451815,0xdf00af461717,0xe900b4471718,0xf200b8481719,0xf400b9491719]
  | 42 => #[0xfb00bb49171a,0xfe00bd4a171a,0x10500be4a171b,0x10700c04b171b,0x10d00bd4c161c,0x10f00be4d161c,0x11600bf4d161d,0x11800c04e161d,0x11a00c14f161d,0x12100c14f161e,0x12300c250161e,0x12200bd51151e,0x12f00be55151f,0x12e00b756141f,0x13000b857141f,0x12a00b757141e,0x12700b057131e,0x12100b057131d,0x12200b158131d,0x11b00b057131c,0x11500b057131b,0x10c00ad57121a,0x10a00a956121a,0x10400a9561219,0xfd00a9551218,0xf700a8551217,0xef00a8541216,0xd8009f521113,0xbe00954f1010,0x550051440f05,0x390d06,0x370d08,0x360d09,0x340c0c,0x330c0d,0x320c0e,0x320c0f,0x310b0f,0x310b10,0x310b11,0x300b11,0x1f000b2f0b13,0x4c00272f0a16,0x5d00312e0a18,0x61002f2e0919,0x6b00352e091a,0x7100382f091a,0x7a003d2f091b,0x8300402f091c,0x7b00382f081c,0x80003b30081c,0x88003e30081d,0x8c004031081d,0x93004331081e,0x8b003a31071e,0x8f003c32071e,0x93003e33071e,0x9b003a36061f,0x9f003c37061f,0xa2003c38061f,0xa6003d39061f,0x9f00343a051f,0xa200353b051f,0x9e00353b051e]
  | 43 => #[0xa100353c051e,0xa400363d051e,0x98002b3d041e,0x98002c3e041d,0x9b002c3f041d,0x9b002c40041c,0x9d002c41041c,0x9a002c41041b,0x90003342031b,0x8d003342031a,0x8d003e430319,0x8f0048440319,0x7d0048440218,0x7b0048440217,0x7e0050450217,0x7c0050450216,0x7a0050450215,0x770050450214,0x7a0058460214,0x630058460113,0x620058460112,0x610058460111,0x610058460110,0x60005846010f,0x58005846000e,0x58005846000d,0x50005045000b,0x50005045000a,0x480048440007,0x380106,0x360109,0x34010a,0x32020c,0x31020d,0x30020e,0x2f020f,0x2e0210,0x47001922091e,0x50001e23091e,0x40001523091d,0x49001b24091d,0x550023240a1d,0x5c0028250a1d,0x4e0020250a1c,0x560025260a1c,0x500023270a1b,0x570028280a1b,0x490020280a1a,0x520025290a1a,0x54002a2a0b19,0x5c002f2b0b19,0x51002a2d0b17,0x52002e2e0c16,0x550032300c15,0x470029300c14,0x500030310c14,0x4b002e320c13,0x3c0023320c12,0x46002b330c12,0x47002e340d11,0x42002c350d10,0x3e002a360d0f,0x3a0028370d0e,0x370026380d0d]
  | 44 => #[0x250018380d0c,0x340025390d0c,0x26001b390e0b,0x24001a3a0e0a,0x2200193b0e09,0x3b0e08,0x3c0e07,0xa00063d0e06,0x3d0e05,0x3f0f01,0x2b00273f1005,0x3600313f1006,0x40003a3f1007,0x4a00433f1108,0x53004a3f1109,0x55004a3e110a,0x5e00513e110b,0x6700573e110c,0x6000513d110c,0x6900583d110d,0x72005e3d110e,0x7700613c120f,0x7a00633b1210,0x8300683b1211,0x7e00643a1211,0x86006a3a1212,0x820065391212,0x8a006b391213,0x8f006d381214,0x960072371315,0x9a0074361316,0xa30079361317,0x9f0075351317,0xa40077341318,0xa90079331319,0xa50076321319,0xaa007831131a,0xad007c31141a,0xb3007e30141b,0xaf007b2f141b,0xb800802f141c,0xb4007d2e141c,0xba007f2d141d,0xb6007d2c141d,0xb6007e2b151d,0xc000832b151e,0xbc00812a151e,0xb9007e29151e,0xb5007b28151e,0xb4007924161f,0xb0007623161f,0xa9007423171e,0xa5007022171e,0x99006922171d,0x91006423171c,0x95006823181c,0x88006023181b,0x80005a24181a,0x2c002b411b02,0x4c004a431b04,0x8b0082471c0a,0x96008b481c0b,0xa00093491c0c,0xa70098491c0d]
  | 45 => #[0xb100a04a1c0e,0xb800a54a1c0f,0xc200ac4b1c10,0xc900b04b1c11,0xf700cc4c1d17,0x10100d14d1d18,0xff00cf4c1d18,0x10600d34c1d19,0x10e00d64c1d1a,0x11500d94c1d1b,0x11300d74b1d1b,0x12300db421e1f,0x12100d9411e1f,0xa00088361f14,0x8c0077361f12,0x750065361f10,0x69005b361f0f,0x6f0061371f0f,0x630056371f0e,0x56004b371f0d,0x400038381f0b,0x260020391f09,0x391f08,0x5b0058441e05,0x73006e461e07,0x13e00eb5a1d1d,0x14600ed5b1d1e,0x14800e8591c1f,0x14100e7591c1e,0x13f00e7581c1e,0x13e00e6571c1e,0x13600e5571c1d,0x13500e4561c1d,0x13300e3551c1d,0x12c00e1551c1c,0xf900ca4e1b17,0xdd00ba4b1b14,0xda00b84a1b14,0xd300b44a1b13,0xc900ae491b12,0xaa0097461a0f,0xa30092461a0e,0x980089451a0d,0x910084451a0c,0x8d0080441a0c,0x85007b441a0b,0x7a0071431a0a,0x6d0066421a09,0x65005f421a08,0x5d0058421a07,0x1300123f1903,0x3c00393f1806,0x4700423f1807,0x51004b3f1808,0x5b00533f1809,0x64005b3f180a,0x6d00623f180b,0x7b006e40180c,0x83007540180d,0x8c007b40180e,0x96008241170f,0x9e0087411710,0xa9008f421711,0xb00094421712]
  | 46 => #[0xb30096431712,0xba009b431713,0xc500a1441714,0xcc00a5441715,0xce00a7451715,0xd400a7451616,0xdd00ac461617,0xe700b0471618,0xf000b4481619,0xf200b5491619,0xf900b749161a,0xfb00b84a161a,0x10200b64b151b,0x10b00b84c151c,0x10d00b94d151c,0x11500ba4e151d,0x11700bb4f151d,0x12000bc50151e,0x11f00b651141e,0x12d00b057131f,0x12000b158121d,0xb1008c4d0f0f,0x9a00834b0f0c,0x74006a470e08,0x54004f440d05,0x330a0d,0x320a0f,0x310a11,0x4400202f0916,0x4d00212e0818,0x5800282e0819,0x5900252e071a,0x6000292f071a,0x69002d2f071b,0x7200302f071c,0x77003330071c,0x7f003630071d,0x75002d30061d,0x7a002f31061d,0x85003332061e,0x8a003533061e,0x92002a3a041f,0x96002b3b041f,0x92002b3b041e,0x8700213c031e,0x8a00213d031e,0x8a00213e031d,0x8d00213f031d,0x7a00163f021d,0x7b001640021c,0x7d002441021c,0x7c002441021b,0x7e003342021b,0x7c003342021a,0x61003e430119,0x630048440119,0x620048440118,0x620048440117,0x630050450117,0x630050450116,0x500050450015,0x500050450014,0x580058460014,0x580058460013]
  | 47 => #[0x580058460012,0x580058460011,0x580058460010,0x58005846000f,0x3b0203,0x380206,0x370208,0x360209,0x34030a,0x34030b,0x32030c,0x31030d,0x30040e,0x2f040f,0x2e0410,0x2d0411,0x2b0413,0x65002e230b1e,0x650030250b1d,0x5f002d260b1c,0x680036280c1b,0x620034290c1a,0x6300362b0c19,0x5800342e0d16,0x5a0038300d15,0x550035310d14,0x550038320e13,0x500035330e12,0x4b0033340e11,0x460031350e10,0x42002e360e0f,0x3e002c370e0e,0x3e002e380f0d,0x3a002c390f0c,0x25001d3b0f09,0x900043c0f07,0x12000e3d1006,0x2c00283f1105,0x3800333f1206,0x42003c3f1207,0x4b00443f1208,0x55004c3f1209,0x56004c3e120a,0x5f00533e120b,0x6800593e120c,0x6200533d120c,0x6c005c3d130d,0x7500633d130e,0x7800643c130f,0x7c00653b1310,0x85006b3b1311,0x8000673a1311,0x89006d3a1312,0x840068391312,0x8d006e391313,0x910070381314,0x930073381414,0x980075371415,0x9d0077361416,0xa6007c361417,0xa20079351417,0xa7007b341418,0xac007d331419,0xab007e321519]
  | 48 => #[0xb0008031151a,0xb6008230151b,0xb2007f2f151b,0xbc00842f151c,0xb800822e151c,0xbe00842d151d,0xba00812c151d,0xba00822b161d,0xc400882b161e,0xc000852a161e,0xbc008229161e,0xb9007f28161e,0xbc008125171f,0xb8007e24171f,0xb4007b23171f,0xb8007f23181f,0xad007823181e,0xa9007522181e,0x9d006d22181d,0x8c006423191b,0x84005e24191a,0x7c0059251919,0x730053261918,0x2c002b411c02,0x4d004b431c04,0x790073461c08,0x84007d471c09,0xbc00a94b1d0f,0xc300ae4b1d10,0xca00b24b1d11,0xd300b94c1d12,0x11d00dd4b1e1c,0x12200df4a1e1d,0x12100de491e1d,0x12800e0491e1e,0x12700df481e1e,0x12500de471e1e,0xe000b5381f1a,0xd400ac371f19,0xc100a0371f17,0xb40096361f16,0xaa008f361f15,0x960080361f13,0x81006f361f11,0x401e00,0x460045431e03,0x7e0078471e08,0x94008b491e0a,0xa8009c4b1e0c,0xb200a34c1e0d,0xc500b24e1e0f,0xd800bf501e11,0xe100c5511e12,0xf300d1531e14,0x14900ec581d1f,0x14700ec571d1f,0x13e00ea561d1e,0x13c00e9551d1e,0x13300e6541d1d,0x13100e5531d1d,0x12800e2521d1c,0x12400dd511c1c,0x11d00db511c1b,0x11b00da501c1b]
  | 49 => #[0x11400d8501c1a,0x10900d24e1c19,0x10600d14d1c19,0xf400c84b1c17,0xea00c24a1c16,0xe300be4a1c15,0xe000bc491c15,0xd900b8491c14,0xd700b6481c14,0xcf00b2481c13,0xc500ab471c12,0xbb00a4461c11,0xb1009c451c10,0xa90097451c0f,0xa50092441b0f,0x9d008d441b0e,0x920084431b0d,0x8a007e431b0c,0x7e0074421b0b,0x76006d421b0a,0x690062411b09,0x60005b411b08,0x580053411b07,0x480044401b06,0x3e003c401b05,0x340032401b04,0x480044401a06,0x51004c401a07,0x5a0054401a08,0x62005b401909,0x6b006240190a,0x70006741190a,0x78006d41190b,0x80007441190c,0x8c007e42190d,0x94008342190e,0x9c008942190f,0x9f008c43190f,0xa70091431910,0xb10099441911,0xb9009e441912,0xbc00a0451912,0xc200a2451813,0xcc00a8461814,0xd500ae471815,0xdf00b3481816,0xe600b6481817,0xe800b8491817,0xf200bc4a1818,0xfb00c04b1819,0xfb00bd4c1719,0x10200bf4c171a,0x10400c04d171a,0x10d00c34e171b,0x11600c54f171c,0x11700c650171c,0x11e00c750171d,0x12000c851171d,0x12200c852171d,0x12900c952171e,0x12b00c953171e,0x12800c453161e,0x12a00c454161e,0x13500bf58151f]
  | 50 => #[0x13600bf59151f,0x13000bf59151e,0x12d00b859141e,0x12700b859141d,0x12100b859141c,0x11f00b758141c,0x11900b758141b,0x11100b158131a,0x10f00b057131a,0x10900b0571319,0x10100b0561318,0xe900a8541215,0xe700a7531215,0xe100a7531214,0xbf00994f1110,0xb700964e110f,0xb400944d110f,0x87007948110a,0x76006c471008,0x6c0064461007,0x2a0029411002,0x240024410f01,0x3d0f02,0x3a0e04,0x3a0e05,0x380e07,0x370e09,0x360e0a,0x350d0b,0x350d0c,0x340d0d,0x340d0e,0x330d0f,0x2a0015320c11,0x420026310c13,0x5c0038310c15,0x560032310b15,0x620039310b16,0x6c003f310b17,0x760044310b18,0x7f0049310b19,0x87004a320a1a,0x8f004d320a1b,0x970050320a1c,0x9b0052330a1c,0xa20054330a1d,0xa60056340a1d,0xa0004f34091d,0xaa005235091e,0xae005336091e,0xb1005537091e,0xb4004f38081f,0xb7005039081f,0xb800493c071f,0xbb00493d071f,0xbe004a3e071f,0xc1004a3f071f,0xbd004a3f071e,0xb7004040061e,0xba004041061e,0xb8004042061d,0xba004043061d,0xb0004844051c,0xae005045051b]
  | 51 => #[0xab005045051a,0xad005846051a,0xa00058460419,0xa3005f470419,0xa0005f470418,0x9d005f470417,0x9c0066480416,0x990066480415,0x8f0066480315,0x8d0066480314,0x8a0066480313,0x870066480312,0x7b0066480211,0x790066480210,0x76006648020f,0x73005f47020f,0x71005f47020e,0x6e005f47020d,0x6c005f47020c,0x5b005846010b,0x5a005846010a,0x540050450109,0x520050450108,0x500050450107,0x480048440106,0x3e003e430004,0x3a0004,0x390005,0x370007,0x360008,0x350009,0x33000b,0x21051f,0x22051f,0x18000222061f,0x21000524061e,0x30000a25061e,0x15000225061d,0x29000826061d,0x3e001226071d,0x47001727071d,0x42001528071c,0x4b001a29071c,0x3d001329071b,0x4600182a071b,0x4100162b071a,0x5500272f0818,0x4900202f0817,0x510026300817,0x55002c310916,0x490025310915,0x51002b320915,0x4e002a330914,0x4a0029340913,0x470028350912,0x4a002e360a11,0x47002d370a10,0x45002d380a0f,0x43002d390a0e,0x360024390a0d,0x3500243a0a0c,0x3700293b0b0b,0x29001e3b0b0a,0x37002a3c0b0a]
  | 52 => #[0x2a001f3c0b09,0x1800103c0b08,0x1b00153d0b07,0x3d0b06,0x20001a3e0b06,0xb00073e0b05,0x3e0c04,0x3f0c03,0x3f0c02,0x3f0d01,0x3f0d02,0x3f0d03,0x1b00183f0d04,0x24001e3e0d06,0x2500203e0e06,0x32002b3e0e07,0x3d00353e0e08,0x3d00333d0e09,0x48003c3d0e0a,0x49003b3c0e0b,0x5300433c0e0c,0x4b003c3b0e0c,0x5800463b0f0d,0x61004d3b0f0e,0x64004e3a0f0f,0x67004f390f10,0x710055390f11,0x6b0050380f11,0x6f0051370f12,0x760057361013,0x7f005d361014,0x7a0058351014,0x7e005a341015,0x83005c331016,0x8c0062331017,0x88005e321017,0x8d0060311018,0x900064311118,0x950066301119,0x9100622f1119,0x9600652e111a,0x9c00672d111b,0x9700632c111b,0xa100692c111c,0x9d00662b111c,0x9800622a111c,0xa7006d2a121d,0xa3006a29121d,0x9e006628121d,0xa5006927121e,0xa0006626121e,0x9c006225121e,0xa7006b24131f,0xa3006723131f,0x9f006422131f,0xa4006922141f,0x9f006621141f,0x94005f21141e,0x8f005b20141e,0x8c005b21151d,0x84005722151c,0x74004d24151a,0x4d0034291615,0x43002d2a1614]
  | 53 => #[0x14000a30170f,0x30170e,0x31170d,0x32170c,0x33170b,0x391805,0x3a1804,0x3b1803,0x3c1803,0x3c1802,0x4c004a431904,0x590056441905,0x60005c441906,0x650061451906,0x6c0067451907,0x770071461908,0x7f0077461a09,0x910085471a0b,0x9b008e481a0c,0xa20093481a0d,0xac009a491a0e,0xb3009f491a0f,0xba00a3491a10,0xc400aa4a1a11,0xcb00ae4a1a12,0xe100bc4a1b15,0xe800c04a1b16,0xf000c34a1b17,0xf700c64a1b18,0xfe00c94a1b19,0xfc00c8491b19,0x10400cb491b1a,0x10b00cd491b1b,0x10900cc481b1b,0x11100cf481b1c,0x11300d2481c1c,0x11100d1471c1c,0x11800d4471c1d,0x11600d3461c1d,0x11c00d4451c1e,0x11a00d3441c1e,0x11800d1431c1e,0x12000d4431c1f,0x11f00d3421c1f,0x11d00d2411c1f,0x11b00d0401c1f,0x11800cf3f1c1f,0x11600cd3e1c1f,0x11300cb3d1c1f,0x11300cd3c1d1f,0x11000cc3b1d1f,0x10800c83b1d1e,0x10500c63a1d1e,0x10200c4391d1e,0xf700bd381d1d,0xf400bb371d1d,0xeb00b7371d1c,0xe800b4361d1c,0xdf00af361d1b,0xdc00ac351d1b,0xd300a7351d1a,0xc900a1351d19,0xc6009e341d19,0xbc0098341d18]
  | 54 => #[0xb30091341d17,0xa9008a341d16,0x9f0083341d15,0x9a007f331d15,0x94007b341d14,0x890073341d13,0x7e006a341d12,0x720060341d11,0x680058341e10,0x5a004c341e0f,0x610053351e0f,0x530047351e0e,0x430038351e0d,0x3b0032361e0c,0x25001d361e0b,0x190013371e0a,0x40001381e09,0x381e08,0x391e06,0x3a1e05,0x3b1e03,0x3d1e01,0x3e1e00,0x460045431f03,0xba00a2461b11,0xaf009a451b10,0xa80095451b0f,0x3e003b401a05,0x340032401a04,0x470043401906,0x50004b401907,0x590053401908,0x9b008742180f,0x9e008a43180f,0xa6008f431810,0xb00097441811,0xb7009b441812,0xba009e451812,0xe400b3481717,0xe600b4491717,0xf000b84a1718,0xf900bc4b1719,0x11300c04f161c,0x11500c150161c,0x11c00c150161d,0x11e00c251161d,0x12000c352161d,0x12600c352161e,0x12700be54151e,0x13200b858141f,0x13300b859141f,0x12a00b559131e,0x12400b559131d,0x11e00b559131c,0x11c00b158131c,0x11700b158131b,0x10e00b158121a,0x10600ad571219,0xff00a9561218,0xe700a1541115,0xdf00a0531114,0x850075480f0a,0x6b0063460f07,0x290028410e02]
  | 55 => #[0x3d0e02,0x3a0d05,0x380d07,0x370d09,0x360c0a,0x350c0b,0x350c0c,0x340c0d,0x340c0e,0x330c0f,0x330b0f,0x3b0020310b13,0x50002c310a15,0x5c0033310a16,0x660039310a17,0x70003e310a18,0x73003b310919,0x81004232091a,0x89004532091b,0x90004832091c,0x8d004333081c,0x95004533081d,0x99004734081d,0xa3004a35081e,0x9b004135071e,0x9f004336071e,0xa9003e3a061f,0xac003f3b061f,0xb0003f3c061f,0xb300403d061f,0xab00363e051f,0xae00363f051f,0xaa00363f051e,0xad003640051e,0xb0003641051e,0xa4002c41041e,0xa3003342041d,0xa5003e43041d,0xa5004844041c,0xa4005045041b,0x97005045031b,0x94005045031a,0x97005846031a,0x940058460319,0x97005f470319,0x84005f470218,0x82005f470217,0x830066480216,0x820066480215,0x800066480214,0x660066480113,0x660066480112,0x660066480111,0x660066480110,0x66006648010f,0x62005f47010f,0x5f005f47000e,0x5f005f47000d,0x5f005f47000c,0x58005846000b,0x58005846000a,0x500050450009,0x500050450008,0x500050450007]
  | 56 => #[0x480048440006,0x370107,0x360108,0x350109,0x33010b,0x3f001221081f,0x48001722081f,0x56002022091f,0x57002224091e,0x5e002625091e,0x51002025091d,0x59002426091d,0x63002c260a1d,0x690031270a1d,0x64002f280a1c,0x6a0033290a1c,0x5e002d290a1b,0x6500312a0a1b,0x60002f2b0a1a,0x6900392d0b19,0x6a003c2f0b18,0x5f00362f0b17,0x66003a300b17,0x67003f310c16,0x63003d320c15,0x5f003c330c14,0x5b003a340c13,0x570039350c12,0x57003c360d11,0x53003b370d10,0x50003a380d0f,0x4d0039390d0e,0x410030390d0d,0x3f00303a0d0c,0x4000333b0e0b,0x3300283b0e0a,0x3e00333c0e0a,0x3100283c0e09,0x22001a3c0e08,0x23001d3d0e07,0x1400103e0e05,0x3e0f04,0x700063f0f03,0x3f0f02,0x3f1002,0x900083f1003,0x1e001b3f1004,0x2800233e1006,0x35002f3e1007,0x41003a3e1108,0x4200393d1109,0x4d00423d110a,0x4f00433c110b,0x59004b3c110c,0x5100433b110c,0x5c004c3b110d,0x6600533b110e,0x6b00573a120f,0x6f0058391210,0x78005f391211,0x73005a381211,0x77005c371212,0x7b005e361213,0x850064361214]
  | 57 => #[0x800060351214,0x880066341315,0x8d0068331316,0x96006e331317,0x92006a321317,0x97006d311318,0x9c006f301319,0x98006b2f1319,0x9e006e2e131a,0xa100722e141a,0xa700752d141b,0xa300712c141b,0xad00772c141c,0xa900742b141c,0xa500712a141c,0xaf00772a141d,0xab007329141d,0xab007528151d,0xb1007827151e,0xad007526151e,0xac007322161f,0xa8007021161f,0xa0006d21171e,0x9c006920171e,0x94006521171d,0x8c006022171c,0x61005d441b06,0x6d0068451b07,0x800078461b09,0x920088471c0b,0x9d0090481c0c,0xa40095481c0d,0xae009d491c0e,0xb500a2491c0f,0xcd00b24a1c12,0xf300c94a1d17,0xfa00cc4a1d18,0x10200d04a1d19,0x10000ce491d19,0x10700d1491d1a,0x10f00d4491d1b,0x10d00d3481d1b,0x11500d6481d1c,0x11300d5471d1c,0x11b00d8471d1d,0x11900d6461d1d,0x11f00d8451d1e,0x11d00d6441d1e,0x11a00d53e1e1f,0x11800d33d1e1f,0x11500d13c1e1f,0x11300cf3b1e1f,0x10a00cb3b1e1e,0x10700c93a1e1e,0x10500c7391e1e,0xf900c1381e1d,0xf600bf371e1d,0xed00ba371e1c,0xea00b7361e1c,0xe100b2361e1b,0xde00af351e1b,0xd500aa351e1a,0xcb00a4351e19,0xc800a1341e19]
  | 58 => #[0xbe009b341e18,0xb50094341e17,0xab008d341e16,0xa00085341e15,0x9c0081331e15,0x96007d341e14,0x980080341f14,0x8b0075341e13,0x80006c341e12,0x82006e341f12,0x740062341e11,0x69005a341f10,0x5c004e341f0f,0x630055351f0f,0x550049351f0e,0x45003a351f0d,0x3d0034361f0c,0x270020361f0b,0x1c0016371f0a,0xc0008381f09,0x381f08,0x391f06,0x3a1f05,0x3b1f03,0x3d1f01,0x14500e7571c1f,0x13c00e5561c1e,0x13a00e4551c1e,0x13100e2541c1d,0x12f00e1531c1d,0x12600de521c1c,0xf200c54b1b17,0xdf00ba491b15,0xd800b6491b14,0xd500b4481b14,0xce00b0481b13,0xc400a9471b12,0xa40091441a0f,0x9c008b441a0e,0x910083431a0d,0x89007d431a0c,0x7d0073421a0b,0x75006c421a0a,0x680061411a09,0x60005a411a08,0x570052411a07,0x460043401806,0x50004b401807,0x590052401808,0x62005a401809,0x6a006140180a,0x6f006641180a,0x77006c41180b,0x7f007241180c,0x8b007c42180d,0x93008242180e,0x9d008843170f,0xa4008d431710,0xaf0095441711,0xb60099441712,0xb9009b451712,0xc0009f451713,0xca00a5461714,0xd400ab471715]
  | 59 => #[0xdb00ac481616,0xe200af481617,0xe400b1491617,0xee00b44a1618,0xf700b84b1619,0xf900b94c1619,0x10000ba4c161a,0x10200bc4d161a,0x10800b94e151b,0x11100ba4f151c,0x11300bb50151c,0x11900bc50151d,0x11b00bc51151d,0x11d00bd52151d,0x12300bd52151e,0x12500bd53151e,0x12400b754141e,0x12c00b755141f,0x12f00b158131f,0x13000b559131f,0x12700b559121e,0x12100b559121d,0x11c00b559121c,0x11a00b158121c,0x11100b158111b,0x10c00b158111a,0x10400ad571119,0xfc00a9561118,0x840073480e0a,0x6a0062460e07,0x290028410d02,0x3d0c02,0x3a0c05,0x390b06,0x380b07,0x370b09,0x360b0a,0x350b0b,0x350a0c,0x340a0d,0x340a0e,0x330a0f,0x290011310913,0x58002b310817,0x620030310818,0x6c0034310819,0x72003332071a,0x79003632071b,0x81003832071c,0x86003a33071c,0x8c003c33071d,0x91003e34071d,0x88003534061d,0x92003835061e,0x96003a36061e,0x9a003b37061e,0x98003338051f,0x9b003439051f,0x99002b3c041f,0x9c002c3d041f,0x9f002c3e041f,0xa2002c3f041f,0x9f002c3f041e,0x93002140031e]
  | 60 => #[0x95002441031e,0x95003342031d,0x83003e43021d,0x84004844021c,0x84005045021b,0x83005045021a,0x85005846021a,0x650058460119,0x66005f470119,0x65005f470118,0x65005f470117,0x660066480116,0x660066480015,0x660066480014,0x660066480013,0x660066480012,0x660066480011,0x660066480010,0x66006648000f,0x5f005f47000f,0x3a0204,0x390205,0x370207,0x360208,0x350209,0x33030b,0x4e001c21091f,0x5b0024210a1f,0x620029220a1f,0x5b0026230a1e,0x62002b240a1e,0x710036250b1e,0x6c0034260b1d,0x710038270b1d,0x6c0036280b1c,0x790041290c1c,0x6e003b290c1b,0x73003f2a0c1b,0x6e003d2b0c1a,0x6f003f2d0c19,0x7500482f0d18,0x6b00422f0d17,0x710046300d17,0x6c0044310d16,0x61003d310d15,0x670043320d15,0x630041330d14,0x630044340e13,0x5f0042350e12,0x5b0041360e11,0x57003f370e10,0x53003e380e0f,0x50003d390e0e,0x470037390f0d,0x4400363a0f0c,0x4200353b0f0b,0x35002b3b0f0a,0x4000353c0f0a,0x34002b3c0f09,0x24001d3c0f08,0x25001f3d0f07,0x1700143e1005,0x3e1004,0x3f1101]
  | 61 => #[0x3f1102,0xb000a3f1103,0x1f001c3f1104,0x2b00263e1206,0x3700323e1207,0x42003b3e1208,0x43003b3d1209,0x4e00443d120a,0x5000453c120b,0x5b004d3c120c,0x5300463b120c,0x6000503b130d,0x6900583b130e,0x6d00593a130f,0x71005b391310,0x7b0062391311,0x75005d381311,0x79005f371312,0x7e0061361313,0x880068361314,0x850067351414,0x8a0069341415,0x90006c331416,0x990072331417,0x95006e321417,0x9a0071311418,0xa00073301419,0x9f00742f1519,0xa400762e151a,0xaa00792d151b,0xa600762c151b,0xb0007c2c151c,0xac00782b151c,0xa800752a151c,0xb3007b2a151d,0xaf007829151d,0xae007928161d,0xb5007c27161e,0xb1007926161e,0xb0007822171f,0xac007421171f,0xb0007921181f,0xa4007121181e,0xa0006e20181e,0x98006921181d,0x90006422181c,0x61005d441c06,0x6d0069451c07,0x800079461c09,0xb600a4491d0f,0xce00b44a1d12,0xe400c14a1d15,0xec00c54a1d16,0x11700d9481e1c,0x11500d8471e1c,0x11d00db471e1d,0x11b00da461e1d,0xd700ad351f1a,0xca00a4341f19,0xb60096341f17,0xac008f341f16,0xa20088341f15,0x9e0084331f15,0x8d0077341f13]
  | 62 => #[0x760064341f11]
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
  k < 3969 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3968 : ∀ i : Fin 1, validPacked (3968+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3969) : validPacked i := by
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
  have hh := validCert_3968 ⟨i-3968,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨160,32,360,12⟩
def refs0 : Array ℕ := #[0xe000d000c000b000a00090008000800070006000500040003000200010000,0x1b001a001900190018001700170016001500140013001200110010000f000f,0x27002600260025002400230022002100200020001f001e001e001d001d001c,0x2b002b002b002b002b002b002b002b002a002a002a002a0029002800280028,0x300030002f002e002e002d002d002d002c002c002c002c002b002b002b002b,0x3c003b003a0039003900380038003700360036003500350034003300320031,0x4a00490048004700460045004400430042004100410040003f003e003d003d,0x58005700560055005400530052005100500050004f004e004d004c004c004b,0x630062006200610060005f005e005e005d005c005b005b005a005900580058,0x6e006e006d006d006c006b006b006a006a0069006800670066006500640064,0x7a00790079007800770076007500740073007200720071007100700070006f,0x83008200820082008100810080007f007e007e007d007d007c007b007b007b,0x89008900880087008700870087008700860086008600850084008400830083,0x9400930092009100910090008f008f008e008e008d008c008b008a008a0089,0xa300a300a200a100a0009f009e009d009c009b009a00990098009700960095,0xb200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a500a4,0xc000bf00be00bd00bc00bb00ba00ba00b900b800b700b600b500b400b300b2,0xcc00cc00cb00cb00ca00c900c900c800c800c700c600c500c400c300c200c1,0xd500d400d400d300d200d200d100d100d000d000d000cf00cf00ce00ce00cd,0xdc00dc00dc00db00db00da00da00d900d800d700d700d700d600d500d500d5,0xe800e700e700e600e500e400e400e300e200e100e000df00df00de00de00dd,0xf400f300f200f100f100f000f000ef00ee00ee00ed00ec00eb00eb00ea00e9,0x100010000ff00fe00fd00fd00fc00fb00fb00fa00f900f800f700f700f600f5,0x10f010e010d010c010b010a0109010801070106010501040103010201020101,0x11d011c011b011a01190118011701160115011401130113011201110110010f,0x12c012c012b012a0129012801270126012501240123012201210120011f011e,0x138013701370136013501350134013401330133013201310130012f012e012d,0x13e013e013e013e013e013e013e013e013d013c013c013c013b013a013a0139,0x14501440143014201410141014101410140013f013f013f013f013f013f013f,0x152015101510150014f014e014d014c014b014a014901490148014801470146,0x1600160015f015e015d015c015b015a01590158015701560155015401530153,0x170016f016e016d016c016b016a016901680167016601650164016301620161,0x17c017b017b017a017901780177017701760175017401740173017201710170,0x189018801870187018601850184018301830182018101810180017f017e017d,0x1940193019201920191019101900190018f018e018e018d018d018c018b018a,0x19c019b019b019b019a019a0199019901980198019701970196019501950194,0x1a301a301a301a201a101a101a001a0019f019e019e019e019d019d019d019c,0x1ae01ad01ac01ab01aa01a901a901a801a701a701a601a601a501a401a401a3,0x1bb01bb01ba01b901b801b701b601b501b401b301b301b201b101b001af01af,0x1ca01c901c801c701c601c501c401c301c201c201c101c001bf01be01bd01bc,0x1d801d701d701d601d501d401d301d201d101d001cf01ce01cd01cc01cb01ca,0x1e501e401e301e301e201e101e101e001df01de01dd01dc01db01da01d901d9,0x1ee01ed01ed01ed01ec01eb01ea01ea01e901e901e901e801e801e701e701e6,0x1f601f601f501f501f501f401f401f301f201f201f101f101f001ef01ef01ef,0x20001ff01ff01fe01fe01fd01fd01fc01fb01fa01f901f901f801f801f801f7,0x20b020a020a0209020802070207020602050205020402040203020202010200,0x21502150214021302120212021102100210020f020f020e020d020d020c020c,0x223022202210220021f021e021d021c021c021b021a0219021802170216]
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

def localPhase1 : Phase := ⟨160,32,372,12⟩
def refs1 : Array ℕ := #[0xe000d000c000b000a00090008000800070006000500040003000200010224,0x22b022a022900190228022700170226022500140013001200110010000f000f,0x27002600260025002400230022022f00200020022e001e001e022d022d022c,0x2b002b002b002b002b002b002b002b002a002a002a002a0029002800280028,0x23402340233023202320231023102310230002c002c002c002b002b002b002b,0x237003b003a0039003900380038003700360036003500350034003402360235,0x4a00490048004700460046023f023e023d023c023c023b023a023902380238,0x58024a02490248024702460245024402430243024202410240004c004c004b,0x6302530253025202510250024f024f024e024d024c024c024b005900580058,0x6e006e025c025c025b025a025a025902590258025702560255025400640064,0x2670266026600780265026402630262026102600260025f025f025e025e025d,0x26f026e026e026e026d026d026c026c026b026b026a026a0269026802680268,0x2740274027302720272027202720272027102710271027002700270026f026f,0x27f027e027d027c027c027b027b027b027a0279027802770276027502750274,0x28e028e028d028c028b028a0289028802870286028502840283028202810280,0x29d029c029b029a02990298029702960295029402930292029102900290028f,0x2ab02aa02a902a802a702a602a502a502a402a302a202a102a0029f029e029d,0x2b702b702b602b602b502b402b402b302b302b202b102b002af02ae02ad02ac,0x2bf02be02be02be02bd02bd02bc02bc02bb02bb02bb02ba02ba02b902b902b8,0x2c702c702c702c602c602c502c502c402c302c202c202c202c102c002c002bf,0x2d102d002d002cf02cf02ce02ce02cd02cc02cb02ca02ca02ca02c902c902c8,0x2dc02db02da02d902d902d802d802d702d602d602d502d502d402d402d302d2,0x2e802e802e702e602e502e502e402e302e302e202e102e002df02df02de02dd,0x2f702f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02ea02e9,0x11d011c011b011a0119011801170116011501140113011302fa02f902f802f7,0x30503050304030303020301030002ff02fe02fd02fc02fb01210120011f011e,0x312031103110310030f030e030d030d030c030c030b030a0309030803070306,0x1400140014001400140013f013f013f03150315031503150314031303130313,0x31a031a03190318031703170317031703160316031603160316014001400140,0x328032703270326032503240323032203210320031f031f031e031d031c031b,0x3360336033503340333033203310330032f032e032d032c032b032a03290329,0x345034503440343034203410340033f033e033d033c033b033a033903380337,0x353035203510350034f034e034d034d034c034b034a03490348034703460345,0x35e035d035c035c035b035a035a035903590358035703570356035503540354,0x36903680367036703660366036503650364036303630362036203610360035f,0x37303720371037103700370036f036f036e036e036d036c036b036a036a0369,0x3790379037903780377037701a101a103760375037503750374037403740373,0x3840383038203810380037f037f037e037d037d037c037c037b037a037a0379,0x3900390038f038e01b8038d038c038b038a0389038903880387038603850385,0x39d039c039b039a0399039801c401c303970397039603950394039303920391,0x3a803a703a703a603a503a403a301d201d101d003a203a103a0039f039e039d,0x3b0023803af03af03ae03ad03ad01e001df01de01dd03ac03ab03aa03a903a9,0x3b403b303b301ed01ec01eb01ea01ea01e901e901e903b203b203b103b10237,0x1f601f601f501f501f501f401f403b903b803b803b703b703b603b503b503b5,0x3c103c003c003bf03bf03be03be03bd03bc03bb03ba01f901f801f801f801f7,0x20b020a020a02090208020702070206020502050204020402030202020103c1,0x3c202150214021302120212021102100210020f020f020e020d020d020c020c,0x224022303ca03c9022003c803c703c603c503c503c4021a021903c302170216]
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

def localPhase2 : Phase := ⟨160,32,384,12⟩
def refs2 : Array ℕ := #[0x3ce03cd000c03cc03cb00090008000800070006000500040003000200010224,0x22b022a022902290228022702270226022503d403d303d203d103d003cf000f,0x27002600260025002400230022022f00200020022e001e001e022d022d022c,0x3d503d503d503d503d5002b002b002b002a002a002a002a0029002800280028,0x2340234023302320232023102310231023002300230023003d503d503d503d5,0x23703b103dc03db03db03da03da03d903d803d803d703d703d6003402360235,0x3e403e303e203e103e003e003df03de03dd023c023c023b023a023902380238,0x39d039e03ed03ec03eb03ea03e903e803e7024302420241024003e603e603e5,0x3f603f503f503f403f303f203f103f103f003ef024c024c024b03ee039d039d,0x3ff03ff03fe03fe03fd03fc03fc03fb03fb03fa03f903f80255025403f703f7,0x40a04090409040804070406040504040403040204020401040104000400025d,0x41204110411041104100410040f040f040e040e040d040d040c040b040b040b,0x418041804170416041604150415041504140414041404130413041304120412,0x42204210420041f041f041e041e041e041d041d041c041b041a041904190418,0x43104310430042f042e042d042c042b042a0429042804270426042504240423,0x3450346043f043e043d043c043b043a04390438043704360435043404330432,0x44d044c044b044a044904480447044704460445044404430442044104400345,0x3290329045804580457045604560455045504540453045204510450044f044e,0x460045f045f045e045d045d045c045c045b045b045b045a045a045904590328,0x467046704670466046604650465046404630462046204620461046004600460,0x4730472047204710470046f046f046e046d046c046b046a046a046904690468,0x47f047e047d047c047c047b047b047a04790479047804770476047604750474,0x48b048b048a0489048804880487048604860485048404830482048204810480,0x2f702f602f502f402f302f202f102f0049204910490048f048e048d048d048c,0x49a0499049804970496049504940493011501140113011302fa02f902f802f7,0x4aa04a904a804a704a604a504a404a304a204a104a0049f049e049d049c049b,0x14404b504b504b404b304b304b204b204b104b104b004af04ae04ad04ac04ab,0x316031603160316031603160316031603170141014101410142014301430143,0x4bc04bb04ba04b904b804b804b804b804b704b604b604b604b604b604b604b6,0x2b804c804c804c704c604c504c404c304c204c104c004c004bf04bf04be04bd,0x4d504d504d404d304d204d104d004cf04ce04cd04cc04cb04ca04c902b702b7,0x29d029d04e304e204e104e004df04de04dd04dc04db04da04d904d804d704d6,0x4ee04ed04ed04ec04eb04ea04e904e904e804e704e604e604e504e4029c029d,0x4f904f804f704f704f604f504f504f404f404f304f204f204f104f004ef04ef,0x505050405030503050205020501050004ff04fe04fe04fd04fd04fc04fb04fa,0x50e050d03720372050c050c050b050b050a050a050905090508050705060505,0x51405140514051305120512051205120511051005100510050f050f050f050e,0x384051e051d051c051b051a051a051905180518051705170516051505150514,0x5290529038f038e0528052705260525052405230523052205210520051f051f,0x5805340533039a039903980532053105300530052f052e052d052c052b052a,0x53d053c053c03a603a503a403a3053b053a05390538053705360535024a0058,0x3b0023803af03af03ae03ad03ad054505440543054205410540053f053e053e,0x3b403b303b303b3054a05490548054805470547054705460546003b003b0237,0x54d054d054c054c054c054b054b03b903b803b803b703b703b603b503b503b5,0x3c103c003c003bf03bf03be03be03bd03bc03bb03ba03ba054f054f054f054e,0x20b020a020a02090208020702070206020502050204020402030202020103c1,0x3c203c205550554055305530552021002100551020f020e0550020d020c020c,0x224022303ca03c9022003c803c703c603c503c503c40559055803c305570556]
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

def localPhase3 : Phase := ⟨160,16,396,12⟩
def refs3 : Array ℕ := #[0x3ce03cd056103cc03cb0560055f055f055e055d055c0005055b055a00010000,0x22b022a056402290228056302270226022603d403d303d303d103d0056203cf,0x56c056b00260026056a0024056900220568002000200567001e0566022d0565,0x5700570057105700570057005700570056f056f056f056f056e056d056d056c,0x5770576057605750574057405740573057203d503d505700570057005700570,0x58105800580057f057e03d9057d057d057c057c057b057a0579057805780577,0x58b058a0589058805870586058503dd058405830583058201e301e301e501e5,0x1ca01cb059505940593059303e9059203e705910590058f058e058d058d058c,0x59e059d059d059c059b059a0599059903f003ef059805980597059601ca01ca,0x5a805a805a705a705a605a505a505a405a405a305a203f805a105a0059f059f,0x5b405b305b305b205b105b005af05ae05ad05ac05ac05ab05ab05aa05aa05a9,0x5be05bd05bc05bc05bb05bb05ba05ba05b905b905b805b805b705b605b505b5,0x5c405c405c405c305c305c20416041605c105c005c005c005bf05bf05bf05be,0x5cb05ca05ca05c905c905c805c805c805c705c705c605c605c505c505c505c4,0x5d805d705d605d505d405d405d305d205d105d005cf05ce05cd05cd05cc05cc,0x170017105e605e505e405e305e205e105e005df05de05dd05dc05db05da05d9,0x5f505f405f305f205f105f005ef05ee05ed05ec05eb05ea05e905e805e70170,0x15301530600015405ff05fe05fd05fc05fc05fb05fa05f905f805f705f605f6,0x609060806070607060606060605060506040604060406030603060206020601,0x61106100610060f060f060e060e060d060c060c060b060b060b060a060a0609,0x61c061b061a0619061906180618061706160615061506140614061306130612,0x627062606250624062406230623062206210620061f061f061e061e061d061c,0x48b048b048a048906300630062f062e062e062d062c062b062a062a06290628,0x10f010e010d010c02f302f202f102f0049204910490048f048e048d048d048c,0x63c063b063a063906380637063606350634063306320631011201110110010f,0x64906480647064706460645064406430642064106400640063f063e063d063d,0x145065406540147065306520651065106500650064f064e064d064c064b064a,0x4b704b704b704b704b704b604b604b606570657065706570656065506550655,0x65d065c065c065b065a065a065906590658065806580658065804b704b704b7,0xcd00ce0666066506650664066306630662066206610660065f065e065e065d,0x6730673067206710670066f066e066d066c066b066b066a06690668066700cc,0xb206810680067f067e067d067c067b067a0679067806770676067506750674,0x68c068b068b068a068906880687068706860685068406840683068200b100b2,0x69806980697069606950694069306920692069106900690068f068e068d068d,0x6a306a206a206a106a006a0069f069f069e069e069d069c069b069a069a0699,0x6ac06ab06ab06ab06aa06aa06a906a906a806a806a706a706a606a506a406a3,0x6b306b306b306b206b206b206b106b106b006af06ae06ae06ae06ad06ad06ac,0x6bb06ba06ba06b906b806b706b706b706b606b606b506b506b406b406b406b3,0x529052906c706c606c506c406c306c206c106c006c006bf06be06bd06bc051f,0x580534053306d206d106d006cf06ce06cd06cd06cc06cb06ca06c906c8052a,0x6df06de053c06dd06dc06db06da06d906d806d706d606d506d406d300570058,0x6eb06ea06e906e906e806e706e706e606e506e406e3054206e206e106e0053e,0x6f306f206f206f106f006f006ef06ef06ee06ee06ee06ed06ed003a003a06ec,0x54b054b054b06f806f806f706f706f606f506f506f406f406f406f306f306f3,0x6fc06fb06fb03bd03bd06fa06fa06f9054f054f054e054e054e054d054c054c,0x70707060705070407040703070207020701070006ff06fe020106fd06fd06fc,0x711071105550710070f070f070e070d070d070c070c070b070a070a07090708,0x22303ca07160220022003c703c6071503c507140713055803c303c30712]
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

def localPhase4 : Phase := ⟨176,16,396,12⟩
def refs4 : Array ℕ := #[0x71a03cd0561071903cb05600718055f055e055d055c0005055b071700010000,0x720022b05640564071f05630563071e0226071d071c03d303d1071b056203cf,0x56c056b056b0026056a00240569002205680020002005670567056605660565,0x5700570057005700570057005700570056f056f056f056f056e056d056d056d,0x7220577057705750575057505740574072103d503d503d503d5057005700570,0x1e6072407240723057f03da03d903d903d8057c03d7057b03d6057905790722,0x58b058b05890728058703e003df03dd03dd0727072707260725072501e401e5,0x1ca01cb05950594072c059303e903e803e703e70590072b058e072a058d0729,0x59e059d059d059c059b059a0599059903f003ef05980598072d059601ca01ca,0x739073907380737073607350735073407330732073103f90730072f072e072e,0x5b60744074407430742074107400740073f073f05ad073e073d073c073b073a,0x5c00413041305bd05bd05bc05bc05bc074807470746040e040e0745074505b6,0x74c074c074c074b074b074b074a074a0749074905c105c105c105c105c005c0,0x5cb05ca075105c905c907500750075005c7074f074e074e074d074d074d074c,0x5d805d7075605d505d405d405d305d105d1075505cf075405cd075305cc0752,0x170017105e605e505e405e305e205e105e005df05de05dd05dc05db05da0757,0x5f505f305f305f2075905f005ef075805ed05ec05eb05ea05e905e805e70170,0x75f075f01540154075e05fd05fd075d075d075c05f905f9075b05f705f6075a,0x768076707670767076607660765076507640764076407630763076207610760,0x46b076e076e0611061106100610076d076c076b076b076b060c076a076a0769,0x77507740773077207720771077104710770076f076f06160616061506150614,0x782078107810780077f077e077e077d077c077b077a07790778077707770776,0x78c078c078b078a078907890788078707870786078607850784078407830783,0x10f010e010d010c02f302f202f102f0049104910490078e078d048d048d048c,0x63c0791063b06390638079006360635078f063306320632011201110110010f,0x64906480797064706460796064506430642079507940640063f07930792063d,0x145065406540147065306520651065106500650064f064e064d064c064b0798,0x4b704b704b704b704b704b604b604b606570657065706570656065506550655,0x79b065d065d079a0799065a065a065a0658065806580658065804b704b704b7,0x7a307a200ce07a107a107a006640664079f0662079e0661079d079c079c079b,0x7ab067307aa07a90670067007a8066d066d07a7066b07a607a5066907a40667,0xb2068107b0067f067e067e067c07af067a067a067807ae067607ad067507ac,0x7b6068b068b07b507b407b307b207b207b10685068406840683068200b100b2,0x7c007c007bf07be07bd07bc07bc07bb07bb07ba07b907b9068f07b807b707b7,0x7cd07cc07cb07cb07ca07ca07c907c807c707c607c507c407c407c307c207c1,0x6ae06ad06ad06ac07d207d107d107d107d007d007cf06a806a807ce050707cd,0x7d607d607d607d507d507d507d506b207d407d307d306af06af06af06ae06ae,0x7db06ba07da06b806b807d907d907d906b607d807d707d705160516051607d6,0x529052906c706c606c506c406c306c206c106c006c006bf06be06bd051f051f,0x580534053306d206d106d006cf06ce06cd06cd06cc06cb06ca06c906c8052a,0x53d06de053c06dd06dc06db06da06d907dc06d706d606d506d406d300570058,0x6ea06ea07e107e107e006e707df06e506e507de07dd0542054006e1053e053e,0x7e307e207e203b3054905490548054805470547054705460546003b003b003c,0x54e054d054c054c054b054b054b06f807e607e607e507e506f507e407e407e4,0x3c103c003c003bf03bf03be03bd03bd03bb03bb03bb03ba054f054f054e054e,0x7ea07e907e90209020807e80207020607e702050204020402020202020203c1,0x3c203c20555055405530553055207ed07ed0551055107ec0550055007eb07eb,0x22303ca03c9022003c803c703c603c503c503c40559055803c305570556]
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

def localPhase5 : Phase := ⟨192,32,360,12⟩
def refs5 : Array ℕ := #[0x7f3000d000d07f2000a07f107f0000807ef000600050005000307ee00010000,0x1b001b07fc07fc07fb07fa07fa07f9001607f807f7001307f607f507f407f4,0x2700260026002500240024002208000568002007ff0567056707fe07fe07fd,0x2c002c002c002b002b002b002b002b002a002a002900290029002800280028,0x805080500310804080308030803002e08020802080108010801002c002c002c,0x80f080e080d0546054606ee06ee080c080b080b080a080a0809080808070806,0x81b004a081a0819081808170816081508150814081408130812081108100810,0x580057005600550054005400520051082108210820081f081e081d081d081c,0x82b082a082a0829082808270826082608250824082308230822005900580058,0x83b083a0839083808370836083508340833083208310830082f082e082d082c,0x84708460845084508440843084208410840083f083f083e083e083d083d083c,0x84f084e084e084e008400840083084d084c084c084b084b084a084908480848,0x8560855085408530853085308530853085208520851085108500850084f084f,0x85f0092085e085d085d085c085b085b085a0859085808580857085708570855,0xa300a300a200a100a0009f0862009d009c009b009a08610860009700950095,0xb200b100b000af00ae00ad00ac086300aa00a900a800a700a600a500a500a4,0xc000be00be0866086500bb00ba086400b900b800b700b600b500b400b300b2,0x7a407a406690669086f086e086e086d086c086b00c5086a0869086800c10867,0x87a087908780877087608760875087408730873087308720872087108710870,0x884088300df08820882088108810880087f087e087e087d087c087b087a087a,0x88e088e088d088c088b088a088a088908880887088708860886088508850884,0x899089808970896089608950894089408930893089208910890088f088f088e,0x8a408a408a308a208a108a108a0089f089f089e089e089d089c089b089a089a,0x10f010e08ab010c010b010a010908aa0106010608a908a808a708a608a608a5,0x11d08b0011c08af0119011808ae01170115011408ad0113011208ac0110010f,0x12c012c012b012a0129012801280126012508b508b4012308b308b208b1011f,0x138013701370136013501350134013401330133013201310130012f012e012d,0x13e013e013e013e013e013e013e013e013d013c013c013c013b013a013a0139,0x8ba08b908b808b708b608b6014201420140013f013f013f013f013f013f013f,0x760076107620603060308c308c208c208c108c008bf08be08bd08bd08bc08bb,0x8d108d008cf08ce08cd08cd08cc08cb08cb08ca08c908c808c708c608c508c4,0x170016f08da016d016c016c016a08d908d808d708d608d508d408d308d308d2,0x8e108e008e008df08de08dd08dc08dc08db0175017401740173017201710170,0x8ee08ee08ed08ed08ec08eb08ea08e908e808e708e608e608e508e408e308e2,0x8fa08f908f908f808f708f608f508f508f408f408f308f208f208f108f008ef,0x904090409030903090209020902019c0901090008ff08fe08fd08fc08fb08fb,0x909090909090908090809080907090709060906090609060905090509050904,0x1ae01ad01ac01ab01aa01a901a801a8090c090c090b090b090a090a090a0909,0x1bb01bb01ba01b901b801b701b601b501b401b301b301b201b101b001af01af,0x1ca01c901c801c701c601c501c401c301c201c201c101c001bf01be01bd01bc,0x91101d7091001d6090f01d401d201d201d1090e01cf01ce090d01cc01cb01ca,0x91809180917091707260583058305840584091603ac09150914091309120912,0x92309220922092209210920091f091f091e091e091e091d091c091b091a0919,0x1fb01fa01f901f901f801f801f8092809270926092609250925092409230923,0x93009300930092f092f092e092e092d092c092b092b092a0929092901fb01fb,0x93b093a093a0939093909380937093709360935093409340933093309320931,0x94609460945094409430942094109400940093f093f093e093d093d093c093c,0x2230222022103c8021f094e094d094c094c094b094a0949094809480947]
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

def localPhase6 : Phase := ⟨192,32,372,12⟩
def refs6 : Array ℕ := #[0x7f3000d000d07f2000a07f107f0000807ef000600050005000307ee00010224,0x22b022b056407fc071f056307fa071e022607f807f7001307f607f507f407f4,0x27002600260025002400240022002205680020002005670567056605660565,0x2c002c002c002b002b002b002b002b002a002a002900290029002800280028,0x9520952023509510950095009500232094f0802080108010801002c002c002c,0x955080e080d0546054606ee06ee080c080b080b080a080a0809080909540953,0x81b004a081a081908180818095c095b095b095a095a09590958095709560956,0x58024a02490248024702470245024409600960095f095e095d081d081d081c,0x82b096909690968096709660965096509640963096209620961005900580058,0x83b083a097509740973097209710970096f096e096d096c096b096a082d082c,0x9810980097f0845097e097d097c097b097a0979097909780978097709770976,0x98700860086008600850085026f026f09860986098509850984098309820982,0x98c098b0855098a098a098a098a098a09890989098809880988098809870987,0x994027d0993099209920991099109910990098f098e098e098d098d098d098b,0x28e028e028d028c028b028a0996028802870286028509950282028202800280,0x29d029c029b029a02990298029709970295029402930292029102900290028f,0x2ab02a902a9099a099902a602a5099802a402a302a202a102a0029f029e029d,0x9a309a304ca04ca09a204cc04cc09a109a0099f02b0099e099d099c02ac099b,0x9ad09ac09ab09ab09aa09aa09a909a809a709a709a709a609a609a509a509a4,0xe200e100e000e000e009b309b300dd09b209b109b109b009b009af09ae09ad,0x9bc09bc09bb09ba09ba09b909b909b809b709b609b609b509b509b409b402cc,0x9c709c609c509c409c409c309c209c209c109c109c009bf09be09bd09bd09bc,0x9d309d309d209d109d009d009cf09ce09ce09cd09cd09cc09cb09ca09c909c8,0x2f702f609da02f402f302f202f109d902ee02ee09d809d709d609d509d509d4,0x11d08b0011c08af0119011808ae01170115011408ad011302fa09db02f802f7,0x30503050304030303020301030102ff02fe09dd09dc02fc08b308b208b1011f,0x312031103110310030f030e030d030d030c030c030b030a0309030803070306,0x1400140014001400140013f013f013f03150315031503150314031303130313,0x9e009e0031b09df09de09de0656065603160316031603160316014001400140,0x9ed09ec09eb045a045a09ea09e909e909e809e709e609e509e409e309e209e1,0x9fc09fb09fa09f909f809f709f609f509f509f409f309f209f109f009ef09ee,0x34503450a0403430342034203400a030a02033e0a010a0009ff09fe09fe09fd,0xa0c0a0b0a0a0a090a080a070a060a060a05034b034a03490348034703460345,0xa190a190a180a180a170a160a150a140a130a120a110a110a100a0f0a0e0a0d,0xa250a240a240a230a220a210a200a200a1f0a1f0a1e0a1d0a1d0a1c0a1b0a1a,0x3760376019e019e019d019d019d0a2c0a2b0a2a0a2a0a290a280a270a260a26,0xa310a310a310a300a300a300a2f0a2f0a2e0a2e0a2e0a2e0a2d0a2d0a2d0376,0x3840383038203810380037f037e037e0a340a340a330a330a320a320a320a31,0x3900390038f038e01b8038d038c038b038a0389038903880387038603850385,0x39d039c039b039a0399039801c401c303970397039603950394039303920391,0xa3803a70a3703a60a3603a4053b01d201d1090e03a203a10a35039f039e039d,0x9560956023a023a023b0a3d0a3d05840584091603ac0a3c0a3b0a3a0a390a39,0xa430a420a42092209210920091f091f091e091e091e0a410a400a3f0a3e0955,0x1fb01fa01f901f901f801f801f801f70a470a460a460a450a450a440a430a43,0xa4d0a4d0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a48092a0929092901fb01fb,0x93b093a093a0939093909380937093709360935093409340933093309320a4e,0xa4f09460945094409430942094109400940093f093f093e093d093d093c093c,0x224022303ca03c903c803c80a540a530a520a520a51094a09490a5009480947]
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

def localPhase7 : Phase := ⟨192,32,384,12⟩
def refs7 : Array ℕ := #[0x71a03cd000d071903cb07f107f0000807ef000600050005000307ee00010224,0x22b022b05640564071f05630563071e0226071d071c03d30a55071b056207f4,0x27002600260025002400240022002205680020002005670567056605660565,0x2300230023003d503d5002b002b002b002a002a002900290029002800280028,0x9520952023509510950095009500232094f094f0a560a560a56023002300230,0x9550a3f0a5c03b203b20a5b0a5b0a5a0a590a590a580a580a57080909540953,0xa6203e40a610a600a5f0a5f0a5e0a5d0a5d095a095a09590958095709560956,0x39d039e03ed03ec03eb03eb03e903e80a650960095f095e095d0a640a640a63,0xa6d0a6c0a6c0a6b0a6a0a690a680a680a670a6609620962096103ee039d039d,0xa7b0a7a0a790a780a770a760a750a740a730a720a710a70096b096a0a6f0a6e,0xa860a850a840a840a830a820a810a800a7f0a7e0a7e0a7d0a7d0a7c0a7c0976,0xa8c02710271027102700270041204120a8b0a8b0a8a0a8a0a890a880a870a87,0xa920a910a910a900a900a8f0a8f0a8f0a8e0a8e0a8d0a8d0a8d0a8d0a8c0a8c,0xa9a04200a990a980a980a970a970a970a960a950a940a940a930a930a930a91,0x43104310430042f042e042d0a9c042b042a042904280a9b0425042504230423,0x3450346043f043e043d043c043b0a9d04390438043704360435043404330432,0x44d044b044b0aa00a9f044804470a9e04460445044404430442044104400345,0x9ee09ee032b032b0aa9032d032d0aa80aa70aa60aa50aa40aa30aa2044e0aa1,0xab30ab20ab10ab00aaf0aaf0aae0aad0aac0aac0aac0aab0aab09ec09ec0aaa,0xaba0ab9046a02ca02ca02c902c902c80ab80ab70ab70ab60ab50ab40ab30ab3,0xac40ac40ac30ac20ac10ac00ac00abf0abe0abd0abd0abc0abc0abb0abb0aba,0xacf0ace0acd0acc0acc0acb0aca0aca0ac90ac90ac80ac70ac60ac50ac50ac4,0x78c078c0ad90ad80ad70ad70ad60ad50ad50ad40ad40ad30ad20ad10ad00ad0,0x2f702f609da02f402f302f202f109d9049104910adc078e078d0adb0adb0ada,0x49a0adf04990ade049604950add04940115011408ad011302fa09db02f802f7,0x4aa04a904a804a704a604a504a504a304a20ae40ae304a00ae20ae10ae0049c,0x14404b504b504b404b304b304b204b204b104b104b004af04ae04ad04ac04ab,0x316031603160316031603160316031603170141014101410142014301430143,0xae90ae80ae70ae60ae50ae504b904b904b704b604b604b604b604b604b604b6,0xaf409a50af302ba02ba0af20af10af10af00aef0aee0aed0aec0aec0aeb0aea,0xb010b000aff0afe0afd0afd0afc0afb0afb0afa0af90af80af70af60af509a3,0x29d029d0b0904e204e104e104df0b080b0704dd0b060b050b040b030b030b02,0xb100b0f0b0f0b0e0b0d0b0c0b0b0b0b0b0a04e704e604e604e504e4029c029d,0xb1d0b1d0b1c0b1c0b1b0b1a0b190b180b170b160b150b150b140b130b120b11,0xb2a0b290b290b280b270b260b250b240b230b230b220b210b210b200b1f0b1e,0x51105110375037503740374037403730b300b2f0b2f0b2e0b2d0b2c0b2b0b2b,0xb350b350b350b340b340b340b330b330b320b320b320b320b310b310b310511,0x384051e051d051c051b051a051905190b390b390b380b380b370b360b360b35,0x5290529038f038e0528052705260525052405230523052205210520051f051f,0x5805340533039a039903980532053105300530052f052e052d052c052b052a,0xb3d053c0b3c03a60a3603a4053b053b053a0b3b053805370b3a0535024a0058,0x9560956023a023a023b0a3d0a3d0b430b430b4205410b410b400b3f0b3e0b3e,0xa430a420a420a420b4a0b490b480b480b470b470b470b460b45080e0b440955,0x3bc03bb03ba03ba054f054f054f01f70a470a460a460a450a450a440a430a43,0xa4d0a4d0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a480b4c0b4b0b4b03bc03bc,0x93b093a093a0939093909380937093709360935093409340933093309320a4e,0xa4f0a4f0b530b520b510b500b4f094009400b4e093f093e0b4d093d093c093c,0x224022303ca03c903c803c80a540a530a520a520a510b560b550a500a500b54]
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

def localPhase8 : Phase := ⟨192,32,396,12⟩
def refs8 : Array ℕ := #[0x71a03cd03cd071903cb0b580718055f0b57055d055c0005055b071700010000,0x22b022b05640564071f05630563071e0226071d071c03d30a55071b05620562,0xb59002600260025002400240022002205680020002005670567056605660565,0x2300230023003d503d503d503d503d5056e056e0b5a0b5a0b5a056c056c056c,0xb600b600b5f0b5e0b5d0b5d0b5d0b5c0b5b094f0a560a560a56023002300230,0x919091b0b6301e801e80a5b0a5b0a5a0a590a590a580a580a570a570b620b61,0xb6c0b6b0b6a0b690b680a5f0a5e0a5d0a5d0b670b670b660b650b6409180918,0x1ca01cb05950594072c072c03e903e80a650a650b710b700b6f0b6e0b6e0b6d,0xb780b770b770b760b750b740b730b730a670a660b720b72072d059601ca01ca,0xb840b830b8207380b810b800b7f0b7e07340b7d0b7c0a700b7b0b7a0b79072e,0x7450b8e0b8d0b8d0b8c07420b8b0b8a0b890b880b880b870b870b860b860b85,0x5c10414041404140413041305bd05bd0b920b920b910b9107460b900b8f0b8f,0xb94074c074c074b074b074b0a900a900b930b93074907490749074905c105c1,0x5cb05ca075105c905c907500750075005c7074f074e074e074d074d074d074c,0x5d80b9605d605d50b9505d405d305d205d105d005cf075405cd05cd05cc05cc,0x170017105e605e505e405e305e20b9805e005df05de0b9705dc05db05db05d9,0x5f505f305f305f2075905f005ef075805ed05ec05eb05ea05e905e805e70170,0x8c408c401550155075e01570157075d0b9b075c05f90b9a075b0b9905f6075a,0xba40ba30ba20ba20ba10ba10ba00b9f0b9e0b9e0b9e0b9d0b9d076107610b9c,0x46d046c046b046b046b076e076e04680ba80ba70ba7076c076c0ba60ba50ba4,0xbb00baf0bae0bad0bad0bac0bac0bab0baa0ba90ba907700770076f076f0616,0xbbb0bba0bb90bb80bb80bb70bb60bb60bb50bb50bb40bb30bb20bb10bb10bb0,0x78c078c0ad90ad80bc30bc30bc20bc10bc10bc00bc00bbf0bbe0bbd0bbc0bbc,0x10f010e08ab010c02f302f202f109d9049104910adc078e078d0adb0adb0ada,0xbc90bc807910bc70bc607900bc50636078f06330bc40632011208ac0110010f,0x6490649079706470bd0079607960bcf06430bce0bcd07940bcc0bcb0bca0792,0x145065406540147065306520651065106500650064f064e064d064c064b0798,0x4b704b704b704b704b704b604b604b606570657065706570656065506550655,0x79b079b065d0bd107990799065a065a0658065806580658065804b704b704b7,0xbd7087107a200cf00cf0bd607a007a00bd5079f0bd4079e079d0bd3079c0bd2,0xbe107ab0be00bdf0bde0bde0bdd0bdc0bdc0bdb07a70bda0bd907a50bd807a4,0xb2068107b0067f067e067e067c07af0be4067a0be307ae0be207ad07ad07ac,0xbeb0bea0bea0be90be80be70be60be60be50685068406840683068200b100b2,0xbf90bf90bf80bf70bf60bf50bf40bf30bf20bf10bf00bf00bef0bee0bed0bec,0xc050c040c040c030c020c010c000c000bff0bff0bfe0bfd0bfd0bfc0bfb0bfa,0xc0c0c0c07d307d3050f050f050f050e0c0b0c0a0c0a0c090c080c070c060c06,0xc120c120c120c110c110c110c100c100c0f0c0e0c0e0c0e0c0d0c0d0c0d0c0c,0x7db06ba07da06b80c1607d90c150c150c140c140c130c130b370b370b370c12,0x529052906c706c606c506c406c306c206c106c006c006bf06be06bd051f051f,0x580534053306d206d106d006cf06ce06cd06cd06cc06cb06ca06c906c8052a,0xb3d053c0b3c0c1a0c1906db06d906d907dc0c1806d606d50c1706d300570058,0x8100810003f003f00400c1e0c1e0c1d0c1d0c1c0c1b0b410b400b3f0b3e0b3e,0xc200c1f0c1f0a420b4a0b490b480b480b470b470b470b460b45080e0b44080f,0x3bc03bb03ba03ba054f054f054f054e0c240c230c230c220c220c210c200c20,0xa4d0a4d0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a480b4c0b4b0b4b03bc03bc,0xc280c270c27093909390c26093709370c250935093409340933093309320a4e,0xa4f0a4f0b530b520b510b500b4f0c2b0c2b0b4e0b4e0c2a0b4d0b4d0c290c29,0x22303ca03c903c803c80a540a530a520a520a510b560b550a500a500b54]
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

def localPhase9 : Phase := ⟨224,32,360,24⟩
def refs9 : Array ℕ := #[0x71a0c2f03cd07190c2e0b58071807180b57055d0c2d055c055b07170c2c0000,0x720022b0c350564071f0c3405630c33071e071d0c32071c0a550c310c300562,0xb59002600250025002400240022002200200020002005670567056605660565,0xa560a560a560a560a560a560a560a560b5a0b5a02310b5a02310b590b590b59,0xc3a0c3a0c3a0c390c390c380c3809510c370c360c360c36094f094f094f094f,0xc440c430a3e0a410a400c420c4101e901ea0c400c3f0c3e0c3d0c3c0c3c0c3b,0xc510c510c500c4f0c4e0c4d0c4c0c4b0c4b0c4a0c4a0c490c480c470c460c45,0x39d039e03ed0248024702470c590c580c5709600c560c550c540c530c530c52,0xc600c5f0c5e0c5d0c5c0c5b0c5a09650964096309620962096103ee039d039d,0xc6c0c6c0c6b0c6b0c6a0c690c680c670c670c660c650c640c630c620c610c61,0xc780c770c760c760c750c750c740c730c720c710c710c700c700c6f0c6e0c6d,0x85208520852085108510987098709870c7e0c7e0c7d0c7c0c7b0c7a0c790c79,0xc830c830c830c820c820c810c810c810c800c800c800c800c7f0c7f0c7f0852,0x994099309930c8a0c8a09910c890c890c880c870c860c860c850c840c840c83,0x28e028e028d028c0c900c8f0c8e0288028702860285099502820c8d0c8c0c8b,0x29d029c0c950c940299029802970997029502940c930c9202910c910290028f,0xc9c0c9b0c9b0c9a09990c99099809980c980c9702a202a10c96029f029e029d,0xca40ca30af70af70ca20af90af90ca104ce04d00ca00ca00c9f0c9e099b0c9d,0xcad0cac0cac0cab0caa0caa0ca90ca90ca80ca80ca80ca70ca70ca60ca60ca5,0x888088708870cb40cb40cb30cb308840cb20cb10cb10cb00cb00caf0caf0cae,0xcbd0cbc0cbc0cbb0cbb0cba0cba0cb90cb80cb70cb70cb60cb60cb50cb509b7,0xcc60cc50cc50cc40cc40cc30cc20cc20cc10cc00cbf0cbf0cbe0cbe0cbe0cbd,0xcd20cd20cd10cd00ccf0cce0ccd0ccc0ccc0ccb0ccb0cca0cc90cc90cc80cc7,0x2f702f609da02f402f202f20cd909d90cd80cd80cd70cd60cd50cd40cd40cd3,0xcdf08b0011c0cde0cdd0cdc08ae01170cdb0cda08ad011302fa09db02f802f7,0x12c012c012b012a0129012801280126012508b508b4012308b308b208b108b1,0x138013701370136013501350134013401330133013201310130012f012e012d,0x13e013e013e013e013e013e013e013e013d013c013c013c013b013a013a0139,0xce70ce60ce50ce40ce30ce308b708b70ce20ce10ce10ce10ce00ce00ce00ce0,0xcf10cf00cef0cee0b9d0764076406040ced0ced0cec0ceb0cea0ce90ce90ce8,0xcfc0cfc0cfb0cfa0cf90cf90cf80cf70cf70cf60cf60cf50cf40cf40cf30cf2,0x16f016f08da0d080d07016c0d060d050d040d030d020d010d000cff0cfe0cfd,0xd130d120d120d110d100d0f0d0e0d0d08db0d0c0d0b0d0b0d0a0d0901700170,0xd200d200d1f0d1e0d1d0d1c0d1c0d1b0d1a0d190d180d180d170d160d150d14,0xd2e0d2d0d2c0d2b0d2a0d290d280d280d270d270d260d250d240d230d220d21,0xd350d350d350d350d340d340d3409040d330d320d320d310d310d300d2f0d2f,0xd3b0d3b0d3b0d390d3a0d390d390d390d380d380d380d380d370d370d360d36,0x1ae01ad01ac01ab01aa01a901a801a8090c0d3d090b090b090a0d3c0d3c0909,0xd430d430d420d410d4001b701b601b501b401b301b301b201b10d3f0d3e0d3e,0x1ca01c901c80d490d480d470d460d4501c201c201c101c001bf01be01bd0d44,0xd51091009100d500d4f0d4e0d4d0d4c0d4b0d4a01cf01ce090d01cc01cb01ca,0xd590d590b650b650b660d580d580d570d570d560d550d550d540d530d520d52,0xd650d640d630d620d610d600d5f0d5f0d5e0d5e0d5d0d5c0d5c0d5b0d5b0d5a,0xd6e0d6d0d6d0d6c0d6b0d6b0d6a0d6a0d690d680d680d670d670d660d660d65,0xd760d760d760d750d750d740d740d730d720d710d710d700d700d6f0d6f0d6e,0xd810d800d800d7f0d7f0d7e0d7e0d7d0d7c0d7c0d7b0d7a0d790d790d780d77,0xd8d0d8d0d8c0d8b0d8a0d890d880d870d870d860d860d850d840d840d830d82,0xd960d950221021f0d94094e0d93094c0d92094b0d910d900d8f0d8f0d8e]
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

def localPhase10 : Phase := ⟨224,32,384,12⟩
def refs10 : Array ℕ := #[0x71a0c2f000d07190c2e07f107f007f007ef00060d970005000307ee00010224,0x720022b0c350564071f0c3405630c33071e071d0c32071c0a550c310c3007f4,0x27002600250025002400240022002200200020002005670567056605660565,0xa560a560a560a560a5608010801080100290029002d0029002d002700270027,0xc3a0c3a0c3a0c390c390c380c3809510c370c360c360c36094f094f094f094f,0xc440c430a3e0a410a400c420c4101e901ea0c400c3f0c3e0c3d0c3c0c3c0c3b,0xc510c510c500c4f0c4e0d9a0d990d980d980c4a0c4a0c490c480c470c460c45,0x39d039e03ed03ec03eb03eb0d9c0d9b0c5a09600c560c550c540c530c530c52,0xc600c5f0c5e0c5d0d9f0d9e0d9d0a680a670a6609620962096103ee039d039d,0xc6c0c6c0c6b0c6b0c6a0da50da40da30da30da20da10da00c630c620c610c61,0xdac0dab0daa0daa0c750c750c740c730c720da90da90da80da80da70da60c6d,0x98909890989098809880a8c0a8c0a8c0db00db00c7d0c7d0daf0dae0dad0dad,0xdb40db40db40db30db30c820c820c820db20db20db20db20db10db10c7f0989,0xa9a0a990a990dba0dba0a970db90db90a950db80db70db70db60db50db50db4,0x43104310430042f042e042d0a9c042b042a042904280a9b04250dbc04230dbb,0x3450346043f0dbf043d043c043b0a9d043904380dbe043604350dbd04330432,0xdc50dc40dc40dc30a9f0dc20a9e0a9e0dc10445044404430dc0044104400345,0xdcc0dcc09f109f10dcb09f309f3032f032f03310dca0dc90dc80dc70aa10dc6,0xdd50dd40dd40dd30dd20dd20dd10dd10dd00dd00dd00dcf0dcf0dce0dce0dcd,0xddb0dda0dda09b509b509b409b402cc02cd0dd90dd90dd80dd70dd60dd60dd6,0xde50de40de40de30de20de10de10de00ddf0dde0dde0ddd0ddd0ddc0ddc0ddb,0xdef0dee0dee0ded0ded0dec0deb0deb0dea0de90de80de70de60de60de60de5,0xdfa0dfa0df90df80df70df60df50df40df40df30df30df20df10df10df00df0,0x2f702f609da02f402f202f20cd909d90e000e000dff0dfe0dfd0dfc0dfc0dfb,0xe040adf04990e030e020e010add04940cdb0cda08ad011302fa09db02f802f7,0x4aa04a904a804a704a604a504a504a304a20ae40ae304a00ae20ae10ae00ae0,0x14404b504b504b404b304b304b204b204b104b104b004af04ae04ad04ac04ab,0x316031603160316031603160316031603170141014101410142014301430143,0xe0c0e0b0e0a0e090e080e080ae60ae60e070e060e060e060e050e050e050e05,0xe170e160e150e1409a60e130e1302bb0e120e120e110e100e0f0e0e0e0e0e0d,0xe210e210e200e1f0e1e0e1e0e1d0e1c0e1c0e1b0e1b0e1a0e190e190e180ca3,0x29d029d0b090e2b0e2a04e10e290e280d0e0b070e270e260e250e240e230e22,0xe340e330e330e320e310e300e2f0e2f0b0a0e2e0e2d0e2d0e2c07b0029d029d,0xe410e410e400e3f0e3e0e3d0e3d0e3c0e3b0e3a0e390e390e380e370e360e35,0xe4f0e4e0e4d0e4c0e4b0e4a0e490e480e470e470e460e450e450e440e430e42,0xb320b320a2e0a2e0a2d0a2d0a2d037601a10e530e530e520e520e510e500e50,0xe580e580e580e560e570e560e560e560e550e550e550e550e540e540e540e54,0x384051e051d051c051b051a051905190b390b390b380b380b370e590e590b35,0x5290529038f038e0528052705260525052405230523052205210520051f051f,0x5805340533039a039903980532053105300530052f052e052d052c052b052a,0xe5d0b3c0b3c0e5c0a360e5b053b0e5a053a0b3b053805370b3a0535024a0058,0xc450c450958095809590e620e62023d023d023f0e610e610e600e5f0e5e0e5e,0xe6c0e6b0e6a0e6a0e690e680e670e670e660e660e650e640e640e630e630c44,0xa490a480a480b4c0b4b0b4b03bc01fb01fc0e6f0e6f0e6e0e6e0e6d0e6d0e6c,0xe770e770e770e760e760e750e750e740e730e720e720e710e710e700e700a49,0xe820e810e810e800e800e7f0e7f0e7e0e7d0e7d0e7c0e7b0e7a0e7a0e790e78,0xe900e900e8f0e8e0e8d0e8c0e8b0e8a0e8a0e890e880e870e860e850e840e83,0x22402230e9803c903c80e970a540e960a520e950a510e940e930e920e920e91]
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

def localPhase11 : Phase := ⟨224,32,396,12⟩
def refs11 : Array ℕ := #[0x71a0c2f03cd07190c2e0b58071807180b57055d0c2d0005055b071700010000,0x720022b0c350564071f0c3405630c33071e071d0c32071c0a550c310c300562,0xb59002600250025002400240022002200200020002005670567056605660565,0xa560a560a560a560a560a560a560a560b5a0b5a02310b5a02310b590b590b59,0xe9c0e9c0e9c0e9b0e9b0e9a0e9a0b5e0e990c360c360c36094f094f094f094f,0xd5a0e9f091a091d091c0c420c4101e901ea0c400c3f0c3e0c3d0e9e0e9e0e9d,0xea80ea80ea70ea60ea50d9a0d990d980d980ea40ea40ea30ea20ea10ea00d59,0x1ca01cb05950594072c072c0d9c0d9b0c5a0a650ead0eac0eab0eaa0eaa0ea9,0xeb40eb30eb20eb10eb00eaf0eae0b730a670a660b720b72072d059601ca01ca,0xebf0ebf0ebe0ebe0ebd0ebc0ebb0eba0eba0eb90eb80da00eb70eb60eb50eb5,0xecb0eca0ec90ec90ec80ec80ec70ec60ec50ec40ec40ec30ec30ec20ec10ec0,0xb930a8e0a8e0a8d0a8d0ed10ed10ed10ed00ed00ecf0ecf0ece0ecd0ecc0ecc,0xed50ed50ed50ed40ed40ed40db30db30ed30ed30ed30ed30ed20ed20ed20b93,0x5cb075107510edb0edb07500eda0eda074f0ed90ed80ed80ed70ed60ed60ed5,0x5d80b9605d605d50b9505d405d305d205d105d005cf075405cd075305cc0752,0x170017105e60ede05e405e305e20b9805e005df0edd0b9705dc0edc05db05d9,0xee50ee40ee40ee307590ee20ee107580ee005ec05eb05ea0edf05e805e70170,0xcf20cf208c708c70eea08c908c901590159015b0ee90ee90ee80ee7075a0ee6,0xef20ef10ef10ef00eef0eef0eee0eee0eed0eed0eed0eec0eec0eeb0eeb0cf1,0xabe0abd0abd0ef90ef90ef80ef80aba0ef70ef60ef60ef50ef50ef40ef40ef3,0xf020f010f010f000f000eff0eff0efe0efd0efc0efc0efb0efb0efa0efa0baa,0xf0b0f0a0f0a0f090f090f080f070f070f060f050f040f040f030f030f030f02,0xdfa0dfa0df90df80f130f120f110f100f100f0f0f0f0f0e0f0d0f0d0f0c0f0c,0x10f010e08ab010c02f202f20cd909d90e000e000dff0dfe0dfd0dfc0dfc0dfb,0xf190bc807910f180f170f160bc506360f150f140bc40632011208ac0110010f,0x6490649079706470bd0079607960bcf06430bce0bcd07940bcc0bcb0bca0bca,0x145065406540147065306520651065106500650064f064e064d064c064b0798,0x4b704b704b704b704b704b604b604b606570657065706570656065506550655,0xf200f200bd20f1f0f1e0f1e0f1d0f1d0f1c0f1c0f1c0f1c0f1b0f1a0f1a0f1a,0xf2b0f2a0f290f2808720f270f2700d00f260f260f250f240f230f220f220f21,0xf360f360f350f340f330f330f320f310f310f300f300f2f0f2e0f2e0f2d0f2c,0xb2068107b00e2c0e2d067e0f3e0f3d0e2f0be40f3c0f3b0f3a0f390f380f37,0xf480f470f470f460f450f440f430f430be50f420f410f410f400f3f00b200b2,0xf550f550f540f530f520f510f510f500f4f0f4e0f4d0f4d0f4c0f4b0f4a0f49,0xf620f610f600f5f0f5e0f5d0f5c0f5c0f5b0f5b0f5a0f590f590f580f570f56,0xc0e0c0e0c0e0c0e0b310b310b31051103770f660f660f650f650f640f630f63,0xf6c0f6c0f6c0f6a0f6b0f6a0f6a0f6a0f690f680f680f680f670f670f670f67,0x7db06ba07da06b80c1607d90c150c150c140c140c130c130b370f6d0f6d0c12,0x529052906c706c606c506c406c306c206c106c006c006bf06be06bd051f051f,0x580534053306d206d106d006cf06ce06cd06cd06cc06cb06ca06c906c8052a,0xe5d0b3c0b3c0f700c190f6f06d90f6e07dc0c1806d606d50c1706d300570058,0xf730f730812081208130f720f720042004200440f710e610e600e5f0e5e0e5e,0xf770f760f750e6a0e690e680e670e670e660e660e650e640e640e630e630f74,0xa490a480a480b4c0b4b0b4b03bc03bc03bd06fa06fa06f906f90f780f780f77,0xe770e770e770e760e760e750e750e740e730e720e720e710e710e700e700a49,0xf7c0f7b0f7b0e800e800f7a0e7f0e7e0f790e7d0e7c0e7b0e7a0e7a0e790e78,0xe900e900e8f0e8e0e8d0e8c0e8b0f800f800e890e890f7f0e860e860f7e0f7d,0x2230e9803c903c80e970a540e960a520e950a510e940e930e920e920e91]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  by_cases hcut0 : φ ≤ ((192:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((384:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((372:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((372:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((396:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((396:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : φ ≤ ((176:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((176:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((176:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : φ ≤ ((224:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((372:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((372:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((372:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((396:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((396:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((360:ℝ)*(Real.pi/768)) ((384:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
          182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((396:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((384:ℝ)*(Real.pi/768)) ((396:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((396:ℝ)*(Real.pi/768)) ((408:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
