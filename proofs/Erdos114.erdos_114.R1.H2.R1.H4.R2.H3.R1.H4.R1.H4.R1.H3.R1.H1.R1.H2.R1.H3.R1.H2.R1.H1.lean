import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
  | 0 => #[0x3f1e00,0x401e00,0xe000e401e01,0x1a0019401e02,0x240024401e03,0x2e002d401e04,0x370036411e04,0x3f003e411e05,0x470046411e06,0x550053421e07,0x5d005a421e08,0x5d005b421f08,0x650062421f09,0x71006d431f0a,0x780074431f0b,0x84007f441f0c,0x8b0085441f0d,0x8e0088451f0d,0x96008f451f0e,0x9d0096451f0f,0xa00098461f0f,0xa7009f461f10,0xaa00a1471f10,0xb100a7471f11,0xbb00b0481f12,0xc200b6481f13,0xc400b8491f13,0xcc00be491f14,0xce00c04a1f14,0xd500c64a1f15,0xde00ce4b1f16,0xe800d54c1f17,0xf100dd4d1f18,0xfa00e44e1f19,0x10100e94e1f1a,0x10300ea4f1f1a,0x10c00f1501f1b,0x11500f7511f1c,0x11e00fe521f1d,0x12000ff531f1d,0x1270103531f1e,0x1290105541f1e,0x1300109541f1f,0x132010a551f1f,0x1300108551e1f,0x1290104551e1e,0x12000fe541e1d,0x11900f9541e1c,0x11700f8531e1c,0x11000f3531e1b,0x10e00f2521e1b,0x10700ed521e1a,0x10600ec511e1a,0xfe00e7511e19,0xfd00e5501e19,0xf500e0501e18,0xed00d94f1e17,0xe300d24e1e16,0xda00cb4d1e15,0xd300c54d1e14,0xd100c34c1e14,0xca00be4c1e13,0xc800bb4b1e13,0xc100b64b1e12]
  | 1 => #[0xb800ae4a1e11,0xae00a5491e10,0xa7009f491e0f,0xa5009d481e0f,0x9e0097481e0e,0x94008e471e0d,0x890084461e0c,0x890084461d0c,0x82007d461d0b,0x770074451d0a,0x6c0069441d09,0x650063441d08,0x590058431d07,0x520051431d06,0x4d004b421d06,0x450044421d05,0x3e003d421d04,0x360036411d04,0x2e002e411d03,0x270027411d02,0x1a0019401d02,0xe000e401d01,0x401d00,0x3f1d00,0x3f1d01,0x3e1d01,0x3e1d02,0x3e1d03,0x3d1d04,0x700053d1d05,0x11000f3d1d06,0x2700253d1d07,0x1800123c1d07,0x2600243c1c08,0x3600333c1c09,0x4300403c1c0a,0x4f004b3c1c0b,0x5a00553c1c0c,0x64005e3c1c0d,0x6e00673c1c0e,0x7700703c1c0f,0x8000783c1c10,0x8900803c1c11,0x9200883c1c12,0x9b008f3c1c13,0xa8009b3d1c14,0xb000a13d1c15,0xb800a83d1c16,0xbc00ac3e1c16,0xc400b23e1c17,0xc300b03e1b17,0xce00ba3f1b18,0xd600c03f1b19,0xda00c3401b19,0xe100c9401b1a,0xeb00d0411b1b,0xf500d7421b1c,0xff00de431b1d,0x10000df441b1d,0x10800e4441b1e,0x10a00e6451b1e,0x10800e3451a1e,0x10a00e4461a1e,0x11100e9461a1f]
  | 2 => #[0x11300ea471a1f,0x11500ec481a1f,0x11700ed491a1f,0x11800ee4a1a1f,0x11a00ef4b1a1f,0x11a00ee4c191f,0x11200ea4c191e,0x11400eb4d191e,0x10d00e74d191d,0x10700e44e191c,0x10000e04e191b,0xf800d94e181a,0xf100d54e1819,0xea00d14e1818,0xe300cc4e1817,0xe100ca4d1817,0xdb00c64d1816,0xd400c14d1815,0xcd00bc4d1814,0xcb00ba4c1814,0xc400b54c1813,0xc300b44c1713,0xbd00af4c1712,0xbb00ac4b1712,0xb400a74b1711,0xab00a04a1710,0xa5009b4a170f,0x9b009349170e,0x95008e49170d,0x8b008548170c,0x82007d47170b,0x7b007747170a,0x71006d461609,0x660063451608,0x60005e451607,0x550053441606,0x4f004e441605,0x490048431605,0x430042431604,0x360035421603,0x260026411602,0x200020411601,0x401600,0x3f1600,0x3f1500,0x3e1500,0x3e1501,0x3d1502,0x3c1503,0x3c1504,0x3b1505,0x3a1506,0x391507,0x391508,0x381509,0x381409,0x37140a,0x36140b,0x36140c,0x35140c,0x35140d,0x34140e,0x26001f34140f,0xc000633140f]
  | 3 => #[0x2e0025331410,0x410037331411,0x36002c321411,0x440039321312,0x530046321313,0x4a003e311313,0x59004a311314,0x650055311315,0x5f004f301315,0x6b005a301316,0x770063301317,0x7f0069301218,0x8a0071301219,0x84006d2f1219,0x8f00752f121a,0x99007c2f121b,0x9d008030121b,0xa7008730121c,0xad008a30111d,0xb1008d31111d,0xba009331111e,0xbe009632111e,0xc7009b32111f,0xc7009933101f,0xca009c34101f,0xce009f35101f,0xd100a236101f,0xd1009f370f1f,0xd400a1380f1f,0xcd009d380f1e,0xd000a0390f1e,0xd300a23a0f1e,0xcc009f3a0f1d,0xcf00a13b0f1d,0xcc009c3b0e1d,0xcf009e3c0e1d,0xc8009b3c0e1c,0xcc009d3d0e1c,0xc4009a3d0e1b,0xc8009d3e0e1b,0xc100993e0e1a,0xc4009c3f0e1a,0xbd00983f0e19,0xbb00933f0d19,0xb80093400d18,0xb1008f400d17,0xb30091410d17,0xad008e410d16,0xa6008a410d15,0xa9008c420d15,0xa00085420c14,0x9a0081420c13,0x93007d420c12,0x90007c430c11,0x890078430c10,0x830074430c0f,0x7d006f430c0e,0x750068430b0d,0x6f0064430b0c,0x69005f430b0b,0x63005b430b0a,0x580051420b09,0x51004c420b08,0x4b0047420b07]
  | 4 => #[0x4a0046420a07,0x440041420a06,0x370034410a05,0x30002f410a04,0x2a0029410a03,0x240024410a02,0xc000c400a01,0x400a00,0x3f0a00,0x3f0900,0x3e0901,0x3e0902,0x3d0902,0x3d0903,0x3d0904,0x3c0904,0x3c0905,0x3b0906,0x3b0806,0x3a0807,0x3a0808,0x390808,0x390809,0x38080a,0x37080b,0x37080c,0x36080c,0x36080d,0x35080d,0x35070e,0x34070f,0x330710,0x320711,0x320712,0x310712,0x310713,0x300713,0x300614,0x2f0614,0x2f0615,0x2e0616,0x2e0617,0x2d0617,0x1100032d0618,0x2c0618,0x2c0518,0x2c0519,0x2b051a,0x500002a051b,0x2b000d2a051c,0x2a041c,0x29041c,0x5000029041d,0x15000328041e,0x28031f,0x28021f,0x28021e,0x29021e,0x29011e,0x2a011e,0x2a011d,0x2b011d,0x2b011c,0x2c011c]
  | 5 => #[0x2c001c,0x2d001b,0x2e001a,0x2f001a,0x2f0019,0x300019,0x300018,0x310018,0x310017,0x320017,0x320016,0x330016,0x330015,0x340015,0x340014,0x350014,0x350013,0x360013,0x360012,0x370012,0x370011,0x370010,0x380010,0x38000f,0x39000f,0x39000e,0x39000d,0x3a000d,0x3a000c,0x3b000c,0x3b000b,0x3b000a,0x3c000a,0x3c0009,0x3c0108,0x3d0108,0x3d0107,0x3d0106,0x3e0106,0x3e0105,0x3e0104,0x3e0103,0x3f0102,0x3f0202,0x3f0201,0x3f0200,0x400200,0x90008400201,0x10000f400202,0x170014400203,0x180016400303,0x3f0304,0xc00083f0305,0x1900133f0306,0x23001a3f0307,0x2b001f3f0308,0x3200243f0309,0x2c001d3e030a,0x3100243e040a,0x3900293e040b,0x41002e3e040c,0x3e002a3d040d,0x46002e3d040e,0x45002b3c040f]
  | 6 => #[0x4c002f3c0410,0x4b002d3b0411,0x5200363b0511,0x59003a3b0512,0x5200343a0512,0x5a00393a0513,0x5b0037390514,0x62003b390515,0x5c0036380515,0x64003a380516,0x5d0036370516,0x6c0043370617,0x66003f360617,0x6e0043360618,0x68003e350618,0x700043350619,0x73004234061a,0x6d003e33061a,0x7d004c33071b,0x77004832071b,0x7a004931071c,0x7e004930071d,0x7800462f071d,0x80004f2f081d,0x8400502e081e,0x7e004c2d081e,0x8800512d081f,0x82004d2c081f,0x7d00492b081f,0x8500522b091f,0x7f004e2a091f,0x7a004a29091f,0x810052290a1f,0x76004c290a1e,0x6b0044290a1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x6600462b0b1b,0x5a003c2b0b1a,0x4b00312b0b19,0x5a003f2c0c19,0x4c00342c0c18,0x54003c2d0c18,0x4500302d0c17,0x3f002b2e0c16,0x2b001a2e0c15,0x3800262f0c15,0x2200142f0c14,0x320022300c14,0x210014300d13,0x17000c310d12,0x20000320d11,0x320d10,0x330d0f,0x340d0e,0x340e0e,0x350e0d,0x350e0c,0x360e0c,0x360e0b,0x370e0a,0x380e09,0x390e08]
  | 7 => #[0x390e07,0x3a0e06,0x3a0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0x401000,0x200020411001,0x250025411002,0x2c002b411003,0x350034421003,0x3b003a421004,0x41003f421005,0x470046431005,0x4d004b431006,0x540051431007,0x590056441007,0x5f005b441008,0x660061441109,0x70006b45110a,0x77007045110b,0x7d007545110c,0x80007846110c,0x87007d46110d,0x8d008246110e,0x93008746110f,0x9a008c461110,0x9b008e461210,0xa20093461211,0xa40095471211,0xab009a471212,0xb1009f471213,0xb800a3471214,0xbe00a8471215,0xc300aa461216,0xca00ae461217,0xcb00b1461317,0xd200b5461318,0xd900b9461319,0xd700b8451319,0xde00bc45131a,0xe500c045131b,0xe300be44131b,0xea00c244131c,0xec00c644141c,0xea00c443141c,0xf100c843141d,0xef00c642141d,0xf700ca42141e,0xf500c941141e,0xf300c740141e,0xfa00cb40141f,0xfa00cd3f151f,0xf700cb3e151f,0xf400c83d151f,0xf100c63c151f,0xee00c43b151f,0xec00c13a151f,0xee00c53a161f]
  | 8 => #[0xeb00c339161f,0xe300be39161e,0xe000bb38161e,0xd700b538161d,0xd400b337161d,0xc800aa36161c,0xc100a636171b,0xbe00a335171b,0xb5009c35171a,0xac0095351719,0xa2008e351718,0x9e008a341718,0x940082341717,0x8b007a341716,0x800071341715,0x870078351815,0x7d0070351814,0x720066351813,0x67005c351812,0x5b0051351811,0x4e0045351810,0x56004d361810,0x48004136180f,0x38003236180e,0x33002d37180d,0x1c001737180c,0x15000e37190b,0x17001338190b,0x10000b38190a,0xa0007391909,0x40003391908,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1902,0x3e1901,0x3f1900,0x3f1a00,0x401a00,0x200020411a01,0x260026411a02,0x360036421a03,0x3d003c421a04,0x440043431a04,0x4a0049431a05,0x560055441a06,0x620060451a07,0x680066451a08,0x6c006a461a08,0x73006f461a09,0x7d0079471a0a,0x84007f471a0b,0x8d0088481a0c,0x8e0088481b0c,0x980091491b0d,0xa1009a4a1b0e,0xa8009f4a1b0f,0xaa00a24b1b0f,0xb100a74b1b10,0xb800ad4b1b11,0xba00af4c1b11]
  | 9 => #[0xc100b44c1b12,0xc300b74d1b12,0xca00bc4d1b13,0xd300c34e1b14,0xd900c84e1b15,0xdb00ca4f1b15,0xe200cf4f1b16,0xeb00d6501b17,0xf200da501b18,0xf300dc501c18,0xfa00e1501c19,0xfc00e3511c19,0x10300e8511c1a,0x10a00ec511c1b,0x10c00ee521c1b,0x11300f2521c1c,0x11a00f6521c1d,0x12100fa521c1e,0x12000f9511c1e,0x12700fd511c1f,0x1290100511d1f,0x12700ff501d1f,0x12500fd4f1d1f,0x12400fc4e1d1f,0x12200fb4d1d1f,0x11b00f64d1d1e,0x11900f54c1d1e,0x11700f44b1d1e,0x11000ef4b1d1d,0x10e00ed4a1d1d,0x10500e7491d1c,0x10300e5481d1c,0xfb00e0481d1b,0xfa00df471d1b,0xf200d9471d1a,0xf300db471e1a,0xf100d9461e1a,0xea00d4461e19,0xe800d2451e19,0xe000cc451e18,0xde00ca441e18,0xd600c4441e17,0xcc00bc431e16,0xc500b6431e15,0xc200b4421e15,0xbb00ad421e14,0xb300a7421e13,0xb000a4411e13,0xa8009e411e12,0x9e0094401e11,0x96008d401e10,0x8d0086401e0f,0x85007f401e0e,0x7800723f1e0d,0x6f006a3f1e0c,0x6600623f1e0b,0x5d005a3f1e0a,0x5400513f1e09,0x4a00483f1e08,0x41003f3e1e08,0x3600343e1e07,0x2800273e1e06,0x2a00293f1e05,0x1d001c3f1e04]
  | 10 => #[0x600053f1e03,0x3f1e02,0x3f1e01,0x650062421e09,0x70006d431e0a,0x780074431e0b,0x83007e441e0c,0x8a0085441e0d,0x8e0088451e0d,0x95008e451e0e,0x9c0095451e0f,0x9f0097461e0f,0xa6009e461e10,0xa900a0471e10,0xb000a6471e11,0xba00af481e12,0xc100b5481e13,0xc400b7491e13,0xcb00bd491e14,0xcd00bf4a1e14,0xd400c54a1e15,0xdd00cc4b1e16,0xe700d44c1e17,0xf000db4d1e18,0xf900e24e1e19,0x10000e74e1e1a,0x10200e84f1e1a,0x10b00ef501e1b,0x11400f5511e1c,0x11d00fb521e1d,0x11f00fd531e1d,0x1260101531e1e,0x1270102541e1e,0x1260100541d1e,0x12d0104541d1f,0x12f0105551d1f,0x1270101551d1e,0x11f00fb541d1d,0x11800f7541d1c,0x11600f6531d1c,0x10f00f1531d1b,0x10d00f0521d1b,0x10600eb521d1a,0x10400ea511d1a,0xfd00e5511d19,0xfb00e3501d19,0xf400de501d18,0xeb00d74f1d17,0xe200d04e1d16,0xd900c94d1d15,0xd800c84d1c15,0xd200c24d1c14,0xcf00c04c1c14,0xc800bb4c1c13,0xc600b94b1c13,0xbf00b34b1c12,0xb600ab4a1c11,0xad00a3491c10,0xa6009e491c0f,0xa3009b481c0f,0x9c0095481c0e,0x92008c471c0d,0x880083461c0c,0x81007d461c0b]
  | 11 => #[0x770073451c0a,0x6c0069441c09,0x650062441c08,0x590057431c07,0x520050431c06,0x4c004b421c06,0x450044421c05,0x3e003d421c04,0x360035411c04,0x2e002e411c03,0x270026411b02,0x190019401b02,0xe000e401b01,0x401b00,0x3f1b00,0x3f1b01,0x3e1b01,0x3e1b02,0x3e1b03,0x3d1b04,0x3d1b05,0xe000c3d1b06,0x2500233d1b07,0xc00083c1b07,0x2500233c1b08,0x3500323c1b09,0x42003f3c1b0a,0x4e004a3c1b0b,0x5900543c1b0c,0x63005d3c1b0d,0x62005c3c1a0d,0x6c00653c1a0e,0x75006d3c1a0f,0x7e00753c1a10,0x87007d3c1a11,0x9000853c1a12,0x99008c3c1a13,0xa500973d1a14,0xae009e3d1a15,0xb600a53d1a16,0xba00a83e1a16,0xc200af3e1a17,0xcc00b63f1918,0xd300bc3f1919,0xd700be401919,0xde00c440191a,0xe800cb41191b,0xf200d242191c,0xfb00d843191d,0xfd00da44191d,0x10500de44191e,0x10600e045191e,0x10400dd45181e,0x10600de46181e,0x10e00e246181f,0x10f00e447181f,0x11100e548181f,0x11300e649181f,0x11400e84a181f,0x11600e94b181f,0x11400e54b171f,0x11600e64c171f,0x10f00e34c171e,0x11000e44d171e]
  | 12 => #[0x10900e14d171d,0x10400de4e171c,0x10200db4e161c,0xfc00d84e161b,0xf500d44e161a,0xee00d04e1619,0xe700cc4e1618,0xe100c84e1617,0xdf00c64d1617,0xd800c24d1616,0xd200bd4d1615,0xd000bb4d1515,0xca00b74d1514,0xc800b54c1514,0xc100b04c1513,0xbb00ab4c1512,0xb800a94b1512,0xb200a44b1511,0xa9009d4a1510,0xa300984a150f,0x9a009149150e,0x93008a49140d,0x89008248140c,0x80007a47140b,0x7a007547140a,0x70006c461409,0x660062451408,0x5f005d451407,0x540052441406,0x4e004d441405,0x490047431405,0x420041431304,0x350035421303,0x260025411302,0x200020411301,0x401300,0x3f1300,0x3e1300,0x3e1301,0x3d1302,0x3c1303,0x3c1204,0x3b1205,0x3a1206,0x391207,0x391208,0x381209,0x37120a,0x36120b,0x36120c,0x35120c,0x35110d,0x34110e,0x17001034110f,0x33110f,0x210018331110,0x37002c331111,0x2a001f321111,0x3d0031321112,0x4d003f321113,0x440036311113,0x4f0040311014,0x5c004b311015,0x550044301015]
  | 13 => #[0x62004f301016,0x6e0058301017,0x790061301018,0x83006a301019,0x7b00602f0f19,0x8500682f0f1a,0x8f00702f0f1b,0x940074300f1b,0x9d007a300f1c,0xa70080300f1d,0xa3007b300e1d,0xa7007f310e1d,0xb00084310e1e,0xb40087320e1e,0xbc008c320e1f,0xc0008f330e1f,0xbc0089330d1f,0xbf008b340d1f,0xc3008e350d1f,0xc60091360d1f,0xca0093370d1f,0xc6008c370c1f,0xc9008f380c1f,0xc2008c380c1e,0xc5008e390c1e,0xc900903a0c1e,0xc2008d3a0c1d,0xc500903b0c1d,0xc900923c0c1d,0xbe00883c0b1c,0xc2008b3d0b1c,0xbb00883d0b1b,0xbe008b3e0b1b,0xb800883e0b1a,0xbb008a3f0b1a,0xb500883f0b19,0xb100813f0a19,0xaf0081400a18,0xa9007f400a17,0xab0081410a17,0xa5007e410a16,0x9f007c410a15,0xa1007e420a15,0x9b007b420a14,0x920073420913,0x8c0070420912,0x890070430911,0x84006d430910,0x7e006943090f,0x78006643090e,0x70005f43080d,0x6a005c43080c,0x64005843080b,0x5f005443080a,0x54004c420809,0x4e0048420808,0x480043420807,0x470041420707,0x42003d420706,0x340031410705,0x2e002c410704,0x290027410703,0x230023410702,0xb000b400701]
  | 14 => #[0x400700,0x3f0700,0x3f0600,0x3e0601,0x3e0602,0x3d0602,0x3d0603,0x3d0604,0x3c0604,0x3c0605,0x3b0606,0x3b0506,0x3a0507,0x3a0508,0x390508,0x390509,0x38050a,0x37050b,0x37050c,0x36050c,0x36040d,0x35040d,0x35040e,0x34040f,0x330410,0x320411,0x320412,0x310412,0x310313,0x300313,0x300314,0x2f0314,0x2f0315,0x2e0316,0x2e0317,0x2d0317,0x2d0318,0x2c0318,0x2c0218,0x2c0219,0x2b021a,0x2a021b,0x2a021c,0x2a011c,0x29011c,0x29011d,0x28011e,0x28001e,0x28001f,0x29001e,0x2a001e,0x2a001d,0x2b001d,0x2b001c,0x360112,0x370112,0x370111,0x370110,0x380110,0x38010f,0x39010f,0x39010e,0x39010d,0x3a010d]
  | 15 => #[0x3a020c,0x3b020c,0x3b020b,0x3b020a,0x3c020a,0x3c0209,0x3c0208,0x3d0208,0x3d0207,0x3d0206,0x3e0306,0x3e0305,0x3e0304,0x3e0303,0x3f0302,0x3f0301,0x3f0300,0x400300,0xa000a400401,0x120011400402,0x1a0018400403,0x3f0404,0x11000d3f0405,0x1d00183f0406,0x26001f3f0407,0x2900233f0507,0x3100293f0508,0x39002f3f0509,0x35002a3e050a,0x3d002f3e050b,0x4500343e050c,0x4300313d050d,0x4f003c3d060e,0x4f003a3c060f,0x57003f3c0610,0x57003e3b0611,0x5f00423b0612,0x58003c3a0612,0x6000413a0613,0x660048390714,0x6e004c390715,0x680047380715,0x70004c380716,0x6a0047370716,0x72004c370717,0x6c0047360717,0x74004c360718,0x6f0047350718,0x77004c350719,0x7d0054350819,0x80005434081a,0x7b005033081a,0x83005533081b,0x7e005132081b,0x81005231081c,0x8b005b30091d,0x8600572f091d,0x8a00582e091e,0x8500552d091e,0x9500622d0a1f,0x90005e2c0a1f,0x8b005a2b0a1f,0x8600572a0a1f,0x8c005e2a0b1f]
  | 16 => #[0x87005a290b1f,0x7d0053290b1e,0x82005a290c1e,0x770052290c1d,0x6b004a290c1c,0x72004f2a0c1c,0x6500462a0c1b,0x7100522b0d1b,0x6500492b0d1a,0x58003e2b0d19,0x5f00452c0d19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17,0x4500312e0d16,0x3900282e0e15,0x4400322f0e15,0x3100222f0e14,0x3d002d300e14,0x29001c300e13,0x200015310e12,0x15000c320e11,0x320e10,0x330e0f,0x330f0f,0x340f0e,0x350f0d,0x350f0c,0x360f0c,0x360f0b,0x370f0a,0x380f09,0x390f08,0x391007,0x3a1006,0x3b1005,0x3c1004,0x3c1003,0x3d1002,0x3e1001,0x3e1000,0x3f1000,0x3f1100,0x401100,0x200020411101,0x250025411102,0x2c002b411103,0x350034421103,0x3b003a421104,0x410040421105,0x480046431105,0x4e004c431106,0x540051431107,0x5a0057441207,0x60005d441208,0x660062441209,0x71006c45120a,0x77007145120b,0x7e007645120c,0x81007a46120c,0x88007f46120d,0x8e008446120e,0x94008946120f,0x9c0090461310]
  | 17 => #[0xa30095461311,0xa50097471311,0xac009c471312,0xb300a1471313,0xb900a6471314,0xc000aa471315,0xc400ad461316,0xcd00b4461417,0xd400b8461418,0xdb00bd461419,0xd900bb451419,0xe000bf45141a,0xe700c345141b,0xe500c244141b,0xec00c743151c,0xf300cc43151d,0xf200ca42151d,0xf900ce42151e,0xf700cd41151e,0xf500cb40151e,0xfd00cf40151f,0xfc00d13f161f,0xf900ce3e161f,0xf700cc3d161f,0xf400ca3c161f,0xf100c83b161f,0xe500c139171e,0xe200be38171e,0xd900b938171d,0xd600b637171d,0xca00ad36171c,0xb7009f35181a,0xae0098351819,0xa40090351818,0xa0008c341818,0x960085341817,0x8c007c341816,0x820073341815,0x5d0053351911,0x4f0047351910,0x57004f361910,0x4a004336190f,0x3a003436190e,0x35002f37190d,0x1f001a37190c,0x3b1a05,0x3c1a04,0x3c1a03,0x3d1a03,0x3d1a02,0x3e1a01,0x620060451b07,0x690066451b08,0x6d006a461b08,0x730070461b09,0x7e007a471b0a,0x84007f471b0b,0xe300d14f1c16,0xec00d8501c17,0xf000d8461d1a,0xe900d2461d19,0xe700d0451d19,0xdf00ca451d18,0xdd00c9441d18]
  | 18 => #[0xd500c3441d17,0xcb00bb431d16,0xc400b5431d15,0xc100b2421d15,0xba00ac421d14,0xb200a6421d13,0xc300b6491d13,0xca00bc491d14,0xcc00be4a1d14,0xd300c34a1d15,0xdc00cb4b1d16,0xe600d24c1d17,0xef00d94d1d18,0xf800e04e1d19,0xff00e54e1d1a,0x10100e64f1d1a,0x10a00ed501d1b,0x11300f3511d1c,0x11b00f9521d1d,0x11d00fa531d1d,0x12400fe531d1e,0x12d0102551c1f,0x12600fe551c1e,0x11d00f9541c1d,0x11600f5541c1c,0x11500f3531c1c,0x10d00ef531c1b,0x10500e9521c1a,0xea00d64f1c17,0xe100cf4e1c16,0xe000cd4e1b16,0xd700c64d1b15,0xd100c14d1b14,0xce00bf4c1b14,0xc800ba4c1b13,0xc500b84b1b13,0xbe00b24b1b12,0xb500aa4a1b11,0xac00a2491b10,0xa5009d491b0f,0xa2009a481b0f,0x9b0094481b0e,0x92008b471b0d,0x880082461b0c,0x81007c461b0b,0x760072451b0a,0x6b0068441b09,0x640062441b08,0x590057431b07,0x510050431a06,0x4c004a421a06,0x440043421a05,0x360035411a04,0x2e002d411a03,0x190019401a02,0xe000e401a01,0x3f1a01,0x3e1a02,0x3e1a03,0x3d1a04,0x3d1a05,0x3d1905,0x900083d1906,0x2300213d1907]
  | 19 => #[0x3c1907,0x2300213c1908,0x3300303c1909,0x40003d3c190a,0x4c00483c190b,0x5700523c190c,0x61005b3c190d,0x6b00643c190e,0x74006c3c190f,0x7d00743c1910,0x86007c3c1911,0x8d00823c1812,0x9600893c1813,0xa300943d1814,0xab009a3d1815,0xb300a13d1816,0xb700a43e1816,0xbf00aa3e1817,0xca00b43f1818,0xd200b93f1819,0xd500bc401819,0xdd00c140181a,0xdb00bf40171a,0xe500c641171b,0xee00cc42171c,0xf700d243171d,0xf900d444171d,0x10100d844171e,0x10300da45171e,0x10400db46171e,0x10200d746161e,0x10a00db46161f,0x10b00dc47161f,0x10d00de48161f,0x10f00df49161f,0x11000e04a161f,0x11200e14b161f,0x11000dd4b151f,0x11200df4c151f,0x10b00db4c151e,0x10c00dd4d151e,0x10600da4d151d,0x10000d84e151c,0xff00d44e141c,0xf800d14e141b,0xf100cd4e141a,0xeb00ca4e1419,0xe400c64e1418,0xde00c24e1417,0xda00be4d1317,0xd400ba4d1316,0xcd00b64d1315,0xc700b24d1314,0xc500b04c1314,0xbf00ac4c1313,0xb800a84c1312,0xb600a64b1312,0xb000a14b1311,0xa7009a4a1310,0xa600984a1210,0xa000944a120f,0x97008d49120e,0x91008849120d,0x88008048120c]
  | 20 => #[0x7e007847120b,0x78007347120a,0x6f006a461209,0x640061451208,0x5e005c451207,0x5e005b451107,0x530051441106,0x4d004c441105,0x420041431104,0x340f0f,0x330e10,0x2a001f330e11,0x310024320e12,0x420033320e13,0x370029310e13,0x470037310e14,0x550043310e15,0x4d003b300e15,0x560041300d16,0x63004b300d17,0x6e0054300d18,0x79005c300d19,0x7300572f0d19,0x7d005e2f0d1a,0x8700662f0d1b,0x8300602f0c1b,0x880064300c1b,0x92006a300c1c,0x9b0070300c1d,0x9f0073310c1d,0xa80078310c1e,0xa30072310b1e,0xa70075320b1e,0xaf0079320b1f,0xb3007b330b1f,0xb7007e340b1f,0xb20076340a1f,0xb60079350a1f,0xb9007b360a1f,0xbd007d370a1f,0xc0007f380a1f,0xb5007538091e,0xb8007739091e,0xbc00793a091e,0xb500773a091d,0xb900793b091d,0xbc007a3c091d,0xb1006f3c081c,0xb500713d081c,0xae00703d081b,0xb200723e081b,0xac00703e081a,0xb000723f081a,0xaa00713f0819,0xa500673f0719,0xa30067400718,0x9e0066400717,0xa00067410717,0x9b0066410716,0x950065410715,0x980067420715,0x920066420714,0x89005b420613,0x83005a420612]
  | 21 => #[0x81005a430611,0x7c0059430610,0x76005843060f,0x71005643060e,0x69004c43050d,0x64004b43050c,0x5e004a43050b,0x59004843050a,0x4f0042420509,0x4a003f420508,0x44003c420507,0x430038420407,0x3e0036420406,0x31002c410405,0x2c0029410404,0x270025410403,0x220021410402,0x3e0301,0x3e0302,0x3d0302,0x3d0303,0x3d0304,0x3c0304,0x3c0305,0x3b0306,0x3b0206,0x3a0207,0x3a0208,0x390208,0x390209,0x38020a,0x37020b,0x37020c,0x36020c,0x36010d,0x35010d,0x35010e,0x34010f,0x330110,0x320111,0x320112,0x310112,0x310013,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2d0018,0x2c0018,0x2c0019,0x2b001a,0x2a001b,0x2a001c,0x29001c,0x29001d,0x2c021c,0x2d021b,0x2e021a,0x2f021a,0x2f0219,0x300219]
  | 22 => #[0x300218,0x300318,0x120002310318,0x310317,0x100002320317,0x320316,0x100002330316,0x330315,0x100002340315,0x340314,0x120003350314,0x350313,0x140004360313,0x160007360412,0x2a0013370412,0x180008370411,0x370410,0x1a000a380410,0x38040f,0x1d000d39040f,0x39040e,0x39040d,0x700013a040d,0x3a050c,0x1e00123b050c,0x3b050b,0x3b050a,0x1000083c050a,0x3c0509,0x3c0508,0x3d0508,0x3d0507,0x3d0506,0x3e0606,0x3e0605,0x3e0604,0x3e0603,0x3f0602,0x3f0601,0x140013400702,0x1c001b400703,0x500033f0704,0x1900163f0705,0x2400203f0706,0x2d00283f0707,0x2f002a3f0807,0x3700323f0808,0x4000383f0809,0x3d00353e080a,0x46003c3e080b,0x4e00423e080c,0x4d00403d080d,0x58004a3d090e,0x5900493c090f,0x61004f3c0910,0x63004f3b0911,0x6b00543b0912,0x64004e3a0912,0x6c00543a0913,0x720059390a14,0x7a005f390a15,0x75005a380a15,0x7d005f380a16,0x78005b370a16]
  | 23 => #[0x800060370a17,0x7b005c360a17,0x830061360a18,0x7e005c350a18,0x870062350a19,0x8b0068350b19,0x8e0069340b1a,0x8a0065330b1a,0x92006a330b1b,0x8e0066320b1b,0x920068310b1c,0x96006c2f0c1d,0x9b006e2e0c1e,0x96006a2d0c1e,0x9f00702d0c1f,0x9b006c2c0c1f,0xa000732c0d1f,0x9b006f2b0d1f,0x97006c2a0d1f,0x97006e290e1f,0x8c0067290e1e,0x81005f290e1d,0x860064290f1d,0x7b005c290f1c,0x8000612a0f1c,0x7400582a0f1b,0x7a005d2b0f1b,0x6e00542b0f1a,0x62004a2b0f19,0x6c00552c1019,0x5f004a2c1018,0x6600502d1018,0x5900452d1017,0x5300412e1016,0x4300332e1015,0x4c003c2f1015,0x3c002d2f1014,0x460037301014,0x39002c301113,0x310026311112,0x321110,0x2c002c411303,0x3c003b421304,0x430041421405,0x4f004d431406,0x560053431407,0x5b0058441407,0x61005e441408,0x680064441409,0x72006d45140a,0x79007345140b,0x7f007945140c,0x83007c46140c,0x89008146140d,0x91008846150e,0x98008d46150f,0x9e0093461510,0xa50098461511,0xa8009b471511,0xaf00a0471512,0xb500a5471513,0xbc00aa471514,0xc300af471515,0xc400b1471615]
  | 24 => #[0xc900b4461616,0xd000b9461617,0xd700be461618,0xde00c2461619,0xdc00c0451619,0xe300c545161a,0xeb00ca45161b,0xe900c844161b,0xf000cc44161c,0xf200cf44171c,0xf000ce43171c,0xf600d142171d,0xfd00d542171e,0xfb00d441171e,0xf900d240171e,0x10100d640171f,0xfe00d43f171f,0x10000d83f181f,0xfe00d53e181f,0xfb00d33d181f,0xf800d13c181f,0xf500ce3b181f,0xf200cc3a181f,0xef00c939181f,0xe700c439181e,0xe400c138181e,0xe600c438191e,0xde00be38191d,0xda00bc37191d,0xce00b236191c,0xc500ac36191b,0xc200a835191b,0xb900a235191a,0xb0009a351919,0xa60093351918,0xa2008f341918,0x9a0089341a17,0x900081341a16,0x860078341a15,0x8b007d351a15,0x800074351a14,0x76006a351a13,0x6a0060351a12,0x5e0055351a11,0x510049351a10,0x590051361a10,0x4c0044361a0f,0x3c0036361a0e,0x370031371a0d,0x380033371b0d,0x27001f371b0c,0x220019371b0b,0x220019381b0b,0x1e0015381b0a,0x180012391b09,0x12000d391b08,0xc00083a1b07,0x400033a1b06,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b03,0x3d1b02,0x200020411b01]
  | 25 => #[0x370036421c03,0x440044431c04,0x4b004a431c05,0x570056441c06,0x620060451c07,0x690066451c08,0x6d006b461c08,0x740071461c09,0x7e007a471c0a,0x850080471c0b,0x8f0089481c0c,0x980092491c0d,0xa2009a4a1c0e,0xa800a04a1c0f,0xab00a34b1c0f,0xb200a84b1c10,0xb800ae4b1c11,0xbb00b04c1c11,0xc200b64c1c12,0xc400b84d1c12,0xcb00bd4d1c13,0xd400c44e1c14,0xda00ca4e1c15,0xde00cd4f1d15,0xe400d24f1d16,0xed00d9501d17,0x10b00ee511d1b,0x11400f4521d1c,0x12300fd521d1e,0x12100fc511d1e,0x11c00f94d1e1e,0x11b00f84c1e1e,0x11900f64b1e1e,0x11100f14b1e1d,0x11000f04a1e1d,0x10600e9491e1c,0x10500e8481e1c,0xfd00e2481e1b,0xfb00e1471e1b,0x240024401d03,0x2e002d401d04,0x3f003e411d05,0x470045411d06,0x550053421d07,0x5c005a421d08,0x640061421d09,0x70006c431d0a,0x770073431d0b,0x82007d441d0c,0x8a0084441d0d,0x8d0087451d0d,0x94008d451d0e,0x9c0094451d0f,0x9e0096461d0f,0xa6009d461d10,0xa8009f471d10,0xaf00a5471d11,0xb900ae481d12,0xc000b4481d13,0xff00e44f1c1a,0x10800eb501c1b,0x11100f1511c1c,0x11c00f8531c1d,0x12300fc531c1e]
  | 26 => #[0x12400fd541c1e,0x12c0101541c1f,0x12b00ff551b1f,0x12400fb551b1e,0x11c00f6541b1d,0x11500f2541b1c,0x11300f1531b1c,0x10c00ed531b1b,0x10a00eb521b1b,0x10300e7521b1a,0x10200e5511b1a,0xfb00e1511b19,0xf800dd501a19,0xf100d8501a18,0xe800d24f1a17,0xdf00cb4e1a16,0xd600c54d1a15,0xcf00bf4d1a14,0xcd00bd4c1a14,0xc700b84c1a13,0xc400b64b1a13,0xbd00b14b1a12,0xb400a94a1a11,0xab00a1491a10,0xa4009c491a0f,0xa20099481a0f,0x9a009248190e,0x90008a47190d,0x86008146190c,0x80007b46190b,0x75007145190a,0x6b0067441909,0x640061441908,0x580056431907,0x51004f431906,0x4b004a421906,0x440043421905,0x3d003c421904,0x350035411904,0x2e002d411903,0x260026411902,0x190019401902,0xe000e401801,0x401800,0x3f1800,0x3f1801,0x3e1801,0x3e1802,0x3e1803,0x3d1804,0x3d1805,0x600043d1806,0x2200203d1807,0x3c1807,0x22001f3c1808,0x32002f3c1809,0x31002e3c1709,0x3e003a3c170a,0x4a00453c170b,0x55004f3c170c,0x5f00583c170d,0x6800613c170e,0x7200693c170f,0x7b00713c1710]
  | 27 => #[0x8400793c1711,0x8c00803c1712,0x9300853c1613,0xa000903d1614,0xa800963d1615,0xb0009d3d1616,0xb400a03e1616,0xbc00a63e1617,0xc700af3f1618,0xce00b43f1619,0xd200b7401619,0xd900bc40161a,0xd700b940151a,0xe100c041151b,0xea00c642151c,0xf500cd44151d,0xfd00d144151e,0xfe00d245151e,0xfc00ce45141e,0xfe00d046141e,0x10500d346141f,0x10700d447141f,0x10900d548141f,0x10a00d749141f,0x10c00d84a141f,0x10a00d34a131f,0x10b00d44b131f,0x10d00d54c131f,0x10600d34c131e,0x10800d44d131e,0x10100d14d131d,0xff00cd4d121d,0xfa00cb4e121c,0xf400c94e121b,0xee00c64e121a,0xe700c34e1219,0xe500bf4e1119,0xdf00bc4e1118,0xd900b94e1117,0xd700b74d1117,0xd100b44d1116,0xca00b14d1115,0xc400ad4d1114,0xc200ab4c1114,0xbc00a74c1113,0xbb00a54c1013,0xb500a14c1012,0xb2009f4b1012,0xac009b4b1011,0xa400954a1010,0x9e00904a100f,0x95008949100e,0x8f008549100d,0x86007e48100c,0x85007c480f0c,0x7c0074470f0b,0x760070470f0a,0x6d0068460f09,0x63005f450f08,0x5d005a450f07,0x520050440f06,0x4d004b440f05,0x470045430f05,0x410040430e04]
  | 28 => #[0x340033420e03,0x250025410e02,0x200020410e01,0x400e00,0x3f0e00,0x3e0e00,0x3e0e01,0x3d0e02,0x3d0d02,0x3c0d03,0x3c0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d09,0x370d0a,0x370c0a,0x360c0b,0x360c0c,0x350c0c,0x350c0d,0x340c0e,0x340c0f,0x330c0f,0x330c10,0x1d0011330c11,0x320c11,0x1b000f320b12,0x330023320b13,0x230015310b13,0x380026310b14,0x480033310b15,0x3d002a300b15,0x4c0036300b16,0x54003a300a17,0x600043300a18,0x6b004a300a19,0x6400452f0a19,0x6f004c2f0a1a,0x7900532f0a1b,0x7f0058300a1b,0x82005630091c,0x90005e31091d,0x98006231091e,0x92005a31081e,0x97005d32081e,0x9e006032081f,0xa3006333081f,0xa7006534081f,0xa0005b34071f,0xa4005d35071f,0xa8005f36071f,0xac006137071f,0xaf006338071f,0xa2005638061e,0xa6005839061e,0xaa00593a061e,0xa400583a061d,0xa800593b061d,0xab005b3c061d,0x9e004d3c051c,0xa2004e3d051c,0x9d004e3d051b]
  | 29 => #[0xa1004f3e051b,0x9b004e3e051a,0x9f004f3f051a,0x9a004f3f0519,0x9300413f0419,0x920041400418,0x8d0041400417,0x900041410417,0x8b0041410416,0x860041410415,0x890041420415,0x7d0032420314,0x790032420313,0x740032420312,0x730037430311,0x6f0037430310,0x6b003743030f,0x66003743030e,0x5c003743020d,0x58003743020c,0x54003743020b,0x50003743020a,0x47002d420209,0x42002d420208,0x3e002d420207,0x3a002d420107,0x37002d420106,0x2b0020410105,0x270020410104,0x230020410103,0x200020410102,0x80007400101,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3d0002,0x3d0003,0x3d0004,0x3c0004,0x3c0005,0x3b0006,0x3a0007,0x3a0008,0x390008,0x390009,0x38000a,0x37000b,0x37000c,0x36000c,0x36000d,0x35000d,0x35000e,0x34000f,0x330010,0x320011,0x320012,0x310012,0x28031e,0x29031e,0x2a000a29041e,0x3700112a041e,0x2400082a041d,0x33000f2b041d]
  | 30 => #[0x1e00062b041c,0x2f000e2c041c,0x43001b2c051c,0x3f001a2d051b,0x3b00192e051a,0x45001f2f051a,0x3700172f0519,0x42001f300519,0x340016300518,0x410022300618,0x4b0029310618,0x3e0020310617,0x480028320617,0x3b001f320616,0x450027330616,0x38001e330615,0x420027340615,0x35001e340614,0x400026350614,0x3b0026350713,0x46002e360713,0x390025360712,0x44002e370712,0x380025370711,0x29001a370710,0x370026380710,0x28001a38070f,0x36002639070f,0x28001b39070e,0x13000a39070d,0x29001d3a070d,0x1d00143a080c,0x2e00243b080c,0x1f00173b080b,0x3b080a,0x22001b3c080a,0xc00073c0809,0x3c0808,0x1600113d0808,0x3d0807,0x3d0806,0xf000c3e0906,0x3e0905,0x3e0904,0x3e0903,0x3f0902,0x3f0901,0x150015400a02,0x1e001d400a03,0xe000c3f0a04,0x1d001b3f0a05,0x2800253f0a06,0x32002e3f0a07,0x33002f3f0b07,0x3c00373f0b08,0x44003e3f0b09,0x43003c3e0b0a,0x4c00443e0b0b,0x54004a3e0b0c,0x55004a3d0b0d,0x5f00533d0c0e,0x6000533c0c0f,0x69005a3c0c10,0x6b005a3b0c11]
  | 31 => #[0x7300603b0c12,0x6d005b3a0c12,0x7600613a0c13,0x790062390c14,0x84006c390d15,0x7f0068380d15,0x87006e380d16,0x820069370d16,0x8b006f370d17,0x86006b360d17,0x8e0071360d18,0x89006c350d18,0x920072350d19,0x960074340d1a,0x9a0079340e1a,0x950075330e1a,0x9e007b330e1b,0x9a0077320e1b,0x9e0079310e1c,0x9f00782f0e1d,0xa2007d2f0f1d,0xa7007f2e0f1e,0xa3007c2d0f1e,0xad00822d0f1f,0xa8007e2c0f1f,0xa4007b2b0f1f,0xa800802b101f,0xa4007c2a101f,0xa0007929101f,0x99007629111e,0x8e006e29111d,0x83006629111c,0x8c006f2a121c,0x8000662a121b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219,0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5d004d2e1316,0x4f00402e1315,0x5700482f1315,0x48003a2f1314,0x510043301314,0x410034301313,0x39002e311312,0x320028321311,0x16000e321310,0x33130f,0x391408,0x391407,0x3a1406,0x401500,0x200020411501,0x2d002d411603,0x3c003b421604,0x430042421605,0x50004e431606,0x570054431607,0x5c0059441607,0x62005f441608,0x690065441609]
  | 32 => #[0x74006f45160a,0x7a007545160b,0x81007b45160c,0x85007f46170c,0x8c008546170d,0x93008a46170e,0x99009046170f,0xa00096461710,0xa7009b461711,0xaa009e471711,0xb100a3471712,0xb800a9471713,0xbf00ae471714,0xc600b3471715,0xc700b5471815,0xcc00b8461816,0xd300bd461817,0xda00c2461818,0xe100c7461819,0xdf00c6451819,0xe700ca45181a,0xee00cf45181b,0xec00ce44181b,0xf400d244181c,0xf200d143181c,0xf400d443191c,0xf900d742191d,0x10100db42191e,0xff00da41191e,0xfd00d840191e,0x10500dd40191f,0x10200db3f191f,0x10000d93e191f,0xfd00d63d191f,0xfc00d73c1a1f,0xf900d53b1a1f,0xf600d23a1a1f,0xf400d0391a1f,0xeb00ca391a1e,0xe800c7381a1e,0xdf00c1381a1d,0xdc00be371a1d,0xd000b5361a1c,0xd200b8361b1c,0xc900b1361b1b,0xc600ad351b1b,0xbc00a6351b1a,0xb3009f351b19,0xaa0097351b18,0xa60093341b18,0x9c008b341b17,0x920083341b16,0x87007a341b15,0x8c007e351b15,0x820075351b14,0x77006c351b13,0x6c0062351b12,0x600057351b11,0x54004d351c10,0x5c0054361c10,0x4f0048361c0f,0x40003a361c0e,0x3a0035371c0d,0x2d0022371c0c]
  | 33 => #[0x28001e371c0b,0x28001e381c0b,0x24001a381c0a,0x1f0016391c09,0x190012391c08,0x12000d3a1c07,0xa00073a1c06,0x100013b1c05,0x3c1c04,0x3c1c03,0x3d1c03,0x3d1c02,0x3e1c01,0x3f1c00,0x401c00,0x200020411c01,0x370036421d03,0x440044431d04,0x4b004a431d05,0x570056441d06,0x630061451d07,0x690067451d08,0x6d006b461d08,0x740071461d09,0x7e007b471d0a,0x850081471d0b,0x8f008a481d0c,0x990093491d0d,0xa2009b4a1d0e,0xa900a14a1d0f,0xac00a44b1d0f,0xb200a94b1d10,0xb900af4b1d11,0xbc00b14c1d11,0xc200b74c1d12,0xc500b94d1d12,0xcc00be4d1d13,0xd500c64e1d14,0xdb00cb4e1d15,0x11600f7521e1c,0x1240100521e1e,0x12300fe511e1e,0x12a0103511e1f,0x1290101501e1f,0x12701004f1e1f,0x12500ff4e1e1f,0x12400fe4d1e1f,0x6f006c431c0a,0x770072431c0b,0x82007c441c0c,0x890083441c0d,0x8c0086451c0d,0x93008c451c0e,0x9b0093451c0f,0x9e0096461c0f,0xa5009c461c10,0xa7009e471c10,0xaf00a4471c11,0xb800ac481c12,0xbf00b2481c13,0xc200b4491c13,0xc900ba491c14,0xcb00bc4a1c14,0xd200c24a1c15]
  | 34 => #[0xdb00c94b1c16,0xe400d04c1c17,0xed00d74d1c18,0xf600de4e1c19,0xfc00e14e1b1a,0xfe00e24f1b1a,0x10700e8501b1b,0x11000ee511b1c,0x11800f4521b1d,0x11a00f5531b1d,0x12100f9531b1e,0x12300fa541b1e,0x12a00fe541b1f,0x12a00fc551a1f,0x12300f8551a1e,0x11a00f3541a1d,0x11900f054191d,0x11200ed54191c,0x11000eb53191c,0x10900e853191b,0x10700e652191b,0x10100e252191a,0xff00e151191a,0xf800dc511919,0xf600db501919,0xef00d6501918,0xe700d04f1917,0xde00ca4e1916,0xd500c34d1915,0xc200b34b1813,0xbc00ae4b1812,0xb200a64a1811,0xa9009f491810,0xa3009949180f,0xa0009748180f,0x99009148180e,0x90008947180d,0x86008046180c,0x7f007a46180b,0x74007045170a,0x690066441709,0x630060441708,0x570055431707,0x50004f431706,0x4b0049421706,0x440042421705,0x3d003c421704,0x350034411704,0x2d002d411703,0x260026411702,0x190018401702,0xe000d401701,0x401700,0x3f1601,0x3e1601,0x3e1602,0x3e1603,0x3d1604,0x3d1605,0x3d1606,0x20001e3d1607,0x3c1607,0x1f001c3c1608,0x30002d3c1609]
  | 35 => #[0x2f002b3c1509,0x3c00383c150a,0x4800433c150b,0x53004d3c150c,0x5d00563c150d,0x66005e3c150e,0x6f00663c150f,0x78006e3c1510,0x8100753c1511,0x88007b3c1412,0x9000813c1413,0x9d008c3d1414,0xa500923d1415,0xad00983d1416,0xb0009b3e1416,0xb800a13e1417,0xc300aa3f1418,0xc900ab3f1319,0xcc00ae401319,0xd300b340131a,0xdd00b941131b,0xe600bf42131c,0xef00c443131d,0xef00c144121d,0xf600c444121e,0xf800c645121e,0xf900c746121e,0x10000ca46121f,0x10200cb47121f,0x10400cc48121f,0x10300c849111f,0x10500c94a111f,0x10600ca4b111f,0x10800cb4c111f,0x10200c94c111e,0xff00c34c101e,0x10100c44d101e,0xfa00c24d101d,0xf600c14e101c,0xf300bb4e0f1c,0xed00b94e0f1b,0xe700b84e0f1a,0xe100b64e0f19,0xdb00b34e0f18,0xd500b14e0f17,0xd100ab4d0e17,0xcb00a84d0e16,0xc500a64d0e15,0xc000a34d0e14,0xbd00a14c0e14,0xb7009e4c0e13,0xb2009b4c0e12,0xaf00994b0e12,0xa900964b0e11,0xa800934b0d11,0xa0008d4a0d10,0x9a008a4a0d0f,0x910084490d0e,0x8c0080490d0d,0x830079480d0c,0x7a0072470d0b,0x75006d470d0a,0x6a0064460c09,0x61005c450c08]
  | 36 => #[0x5b0057450c07,0x51004e440c06,0x4c0049440c05,0x460044430c05,0x40003f430c04,0x340033420c03,0x250024410c02,0x200020410b01,0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b02,0x3c0b03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x360a0b,0x36090c,0x35090c,0x35090d,0x34090e,0x34090f,0x33090f,0x330910,0x330911,0x320911,0x320812,0x150008320813,0x310813,0x1c000c310814,0x32001d310815,0x230011300815,0x370020300816,0x3d0022300717,0x4b002b300718,0x570033300719,0x4f002d2f0719,0x5a00352f071a,0x65003b2f071b,0x6b004030071b,0x6c003b30061c,0x75003f30061d,0x7b004331061d,0x83004631061e,0x79003b31051e,0x7f003e32051e,0x86004032051f,0x8b004233051f,0x8f004434051f,0x84003734041f,0x89003935041f,0x8d003b36041f,0x92003c37041f,0x84002e37031f,0x89002f38031f,0x84002e38031e,0x88002f39031e,0x8c00303a031e,0x8700303a031d]
  | 37 => #[0x8b00303b031d,0x8f00313c031d,0x7c00213c021c,0x8000213d021c,0x7c00213d021b,0x8000223e021b,0x7c00213e021a,0x8000223f021a,0x7d00223f0219,0x6700113f0119,0x690011400118,0x660011400117,0x690020410117,0x670020410116,0x640020410115,0x67002d420115,0x2d002d420014,0x2d002d420013,0x2d002d420012,0x370037430011,0x370037430010,0x37003743000f,0x37003743000e,0x37003743000d,0x37003743000c,0x37003743000b,0x37003743000a,0x2d002d420009,0x2d002d420008,0x2d002d420007,0x2d002d420006,0x200020410005,0x200020410004,0x200020410003,0x200020410002,0x400001,0x310213,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0216,0x2e0217,0x2d0217,0x2c0319,0x2b031a,0x2a031b,0x2a031c,0x36001228051e,0x46001a28051f,0x56002728061f,0x55002b28071e,0x5d003029071e,0x6400352a071e,0x58002e2a071d,0x5f00342b071d,0x53002c2b071c,0x5b00322c071c,0x64003b2c081c,0x5f003a2d081b,0x5b00382e081a,0x62003d2f081a,0x5700362f0819,0x5e003c300819]
  | 38 => #[0x530034300818,0x5a003c300918,0x610042310918,0x56003a310917,0x5d0040320917,0x520038320916,0x5a003f330916,0x4e0036330915,0x56003d340915,0x4b0035340914,0x53003c350914,0x4d0039350a13,0x550041360a13,0x4a0038360a12,0x520040370a12,0x470037370a11,0x3a002c370a10,0x450036380a10,0x38002b380a0f,0x430035390a0f,0x36002b390a0e,0x27001e390a0d,0x35002b3a0a0d,0x2b00233a0b0c,0x38002f3b0b0c,0x2b00243b0b0b,0x1800133b0b0a,0x2b00253c0b0a,0x1b00163c0b09,0x3c0b08,0x1f001b3d0b08,0x400023d0b07,0x3d0b06,0x1600143e0c06,0x3e0c05,0x3e0c04,0x3e0c03,0x3f0c02,0x3f0c01,0x3f0c00,0x400c00,0xc000c400d01,0x160016400d02,0x1f001f400d03,0x1200113f0d04,0x20001f3f0d05,0x2b00293f0d06,0x3500323f0d07,0x3e003a3f0d08,0x4800433f0e09,0x4700423e0e0a,0x5000493e0e0b,0x5900513e0e0c,0x5a00513d0e0d,0x6300583d0e0e,0x6400593c0e0f,0x6d005f3c0e10,0x6f00623c0f10,0x7100633b0f11,0x7a006a3b0f12,0x7400653a0f12,0x7d006b3a0f13,0x80006d390f14,0x890073390f15]
  | 39 => #[0x84006f380f15,0x8c0075380f16,0x880071370f16,0x93007b371017,0x8e0076361017,0x97007d361018,0x920079351018,0x9b007f351019,0xa0008134101a,0x9b007e33101a,0xa4008433101b,0xa0008032101b,0xa3008432111b,0xa8008731111c,0xa900862f111d,0xaf00892e111e,0xae008a2d121e,0xb700902d121f,0xb3008d2c121f,0xaf008a2b121f,0xab00862a121f,0xaf008a2a131f,0xab008729131f,0xa0007f29131e,0x95007729131d,0x99007b29141d,0x8d007229141c,0x9200772a141c,0x87006e2a141b,0x8c00722b141b,0x8000692b141a,0x74005f2b1419,0x7a00652c1419,0x71005e2c1518,0x7700632d1518,0x6a00592d1517,0x6300532e1516,0x5500472e1515,0x5d004e2f1515,0x4e00412f1514,0x560049301514,0x47003b301513,0x400035311512,0x3c0032321611,0x26001e321610,0x1b001433160f,0xa000634160e,0x5000335160d,0x1000035160c,0x1000036160c,0x36160b,0x37160a,0x381609,0x391608,0x391707,0x3a1706,0x3b1705,0x3c1704,0x3c1703,0x3d1702,0x3e1701,0x3e1700,0x3f1700,0x200020411701]
  | 40 => #[0x260026411802,0x2e002d411803,0x360036421803,0x3d003c421804,0x440043421805,0x4a0049431805,0x51004f431806,0x580055431807,0x5c005a441807,0x630060441808,0x6a0066441809,0x75007045180a,0x7c007745180b,0x82007d45180c,0x8d008646180d,0x94008c46190e,0x9b009246190f,0xa20098461910,0xa9009e461911,0xac00a1471911,0xb300a6471912,0xba00ac471913,0xc100b1471914,0xc800b7471915,0xcd00ba461916,0xd400bf461917,0xdc00c5461918,0xdd00c7461a18,0xe400cc461a19,0xe200ca451a19,0xea00cf451a1a,0xf100d4451a1b,0xf000d3441a1b,0xf700d8441a1c,0xf500d6431a1c,0xfd00db431a1d,0xfb00da421a1d,0x10300de421a1e,0x10100dd411a1e,0x10300e0411b1e,0x10100de401b1e,0x10900e3401b1f,0x10600e13f1b1f,0x10400df3e1b1f,0x10100dc3d1b1f,0xfe00da3c1b1f,0xfb00d73b1b1f,0xf800d53a1b1f,0xf600d2391b1f,0xed00cd391b1e,0xea00ca381b1e,0xe300c6381c1d,0xe000c4371c1d,0xd400ba361c1c,0xcb00b3361c1b,0xc700b0351c1b,0xbe00a9351c1a,0xb500a1351c19,0xab0099351c18,0xa70095341c18,0x9d008d341c17,0x930085341c16,0x89007c341c15,0x8e0080351c15]
  | 41 => #[0x830077351c14,0x79006e351c13,0x6d0064351c12,0x63005a351d11,0x56004e351d10,0x5d0056361d10,0x50004a361d0f,0x41003c361d0e,0x3c0036371d0d,0x330026371d0c,0x2e0022371d0b,0x2e0022381d0b,0x2a001f381d0a,0x25001b391d09,0x1f0017391d08,0x1800123a1d07,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d03,0x3d1d02,0x200020411d01,0x90008b481e0c,0x990093491e0d,0xa3009c4a1e0e,0xaa00a24a1e0f,0xac00a44b1e0f,0xb300aa4b1e10,0xba00b04b1e11,0xbc00b24c1e11,0xc300b84c1e12,0xc600ba4d1e12,0xcc00c04d1e13,0xd600c74e1e14,0xdc00cd4e1e15,0xdf00cf4f1e15,0xe500d44f1e16,0xee00db501e17,0x10d00f0511e1b,0xaf00a3411d13,0xa7009d411d12,0x9d0093401d11,0x95008c401d10,0x8d0085401d0f,0x85007e401d0e,0x7700713f1d0d,0x6e00693f1d0c,0x6600613f1d0b,0x5d00593f1d0a,0x5300513f1d09,0x4a00483f1d08,0x41003e3e1d08,0x3500333e1d07,0x2800263e1d06,0x2a00293f1d05,0x1c001c3f1d04,0x400043f1d03,0x3f1d02,0xec00d54d1b18,0xf500dc4e1b19,0x12100f7541a1e,0x12800fb541a1f,0x12100f555191e]
  | 42 => #[0xf700da511819,0xf500d8501819,0xee00d4501818,0xe500ce4f1817,0xdd00c84e1816,0xb200a54a1711,0xa8009d491710,0xa2009849170f,0x9f009648170f,0x98009048170e,0x8f008847170d,0x7e007946170b,0x4a0049421606,0x350034411604,0x180018401602,0xd000d401601,0x3e1502,0x3e1503,0x3d1504,0x3d1505,0x3d1506,0x1f001d3d1507,0x3c1507,0x1d001b3c1508,0x4700423c140b,0x51004b3c140c,0x5b00543c140d,0x65005d3c140e,0x6e00653c140f,0x77006c3c1410,0x7f00743c1411,0x8f007f3c1313,0x9b008a3d1314,0xa300903d1315,0xab00953d1316,0xaf00993e1316,0xb6009e3e1317,0xc100a73f1318,0xc700a83f1219,0xca00ab401219,0xd100af40121a,0xdb00b541121b,0xe400bb42121c,0xed00c043121d,0xec00bc44111d,0xf300bf44111e,0xf500c145111e,0xf700c246111e,0xfe00c446111f,0xff00c547111f,0x10100c748111f,0xfe00c148101f,0x10000c249101f,0x10200c34a101f,0x10400c44b101f,0x10200be4c0f1f,0xfc00bc4c0f1e,0xfe00bd4d0f1e,0xf800bc4d0f1d,0xf100b54e0e1c,0xeb00b34e0e1b,0xe500b24e0e1a,0xdf00b04e0e19,0xd900ae4e0e18]
  | 43 => #[0xd700a84e0d18,0xd100a74e0d17,0xcf00a54d0d17,0xc900a34d0d16,0xc300a14d0d15,0xbe009f4d0d14,0xbb009d4c0d14,0xb6009b4c0d13,0xb400964c0c13,0xae00944c0c12,0xac00924b0c12,0xa6008f4b0c11,0x9e008a4a0c10,0x9900874a0c0f,0x900081490c0e,0x8b007e490c0d,0x820077480c0c,0x810075480b0c,0x78006e470b0b,0x73006a470b0a,0x6a0063460b09,0x60005b450b08,0x5b0056450b07,0x50004d440b06,0x4b0048440a05,0x450042430a05,0x40003e430a04,0x330032420a03,0x200020410a01,0x3e0a00,0x3c0903,0x3b0905,0x3a0906,0x390907,0x380809,0x37080a,0x36080b,0x35080c,0x34080e,0x34080f,0x33070f,0x330711,0x320713,0x310714,0x160007310615,0x300615,0x1c000a300616,0x320018300617,0x4e002a300619,0x5100262f051b,0x59002b30051b,0x62003030051c,0x5f002830041d,0x66002b31041d,0x6e002e31041e,0x73003132041e,0x7b003332041f,0x71002733031f,0x76002934031f,0x7b002b35031f,0x80002c36031f,0x6e001d36021f,0x72001e37021f,0x77001f38021f]
  | 44 => #[0x72001f38021e,0x77002039021e,0x6000103a011e,0x5d00103a011d,0x6100103b011d,0x6600103c011d,0x6300103c011c,0x6700113d011c,0x6400113d011b,0x3d001b,0x3e001b,0x3e001a,0x3f001a,0x3f0019,0x400018,0x400017,0x200020410017,0x200020410016,0x200020410015,0x2d002d420015,0x3e0201,0x3e0202,0x3d0202,0x3d0203,0x3d0204,0x3c0204,0x3a0307,0x3a0308,0x390308,0x390309,0x38030a,0x37030b,0x37040c,0x36040c,0x310513,0x300513,0x300514,0x2f0514,0x2f0515,0x2e0516,0x2e0517,0x2d0517,0x1b00082c0619,0x24000c2b061a,0x2b000f2a061b,0x3b001c2a071b,0x4b00262a071c,0x41001f29071c,0x50002829071d,0x60003528081e,0x6c003c28081f,0x74004628091f,0x700047280a1e,0x7c00502a0a1e,0x7100492a0a1d,0x77004e2b0a1d,0x6c00472b0a1c,0x72004c2c0a1c,0x7800532c0b1c,0x7300502d0b1b,0x6e004e2e0b1a,0x7400532f0b1a,0x69004b2f0b19,0x700051300b19]
  | 45 => #[0x650049300b18,0x6a004f300c18,0x700054310c18,0x65004c310c17,0x6c0052320c17,0x61004a320c16,0x670050330c16,0x5d0047330c15,0x63004e340c15,0x590045340c14,0x60004c350c14,0x550043350c13,0x5c004a360c13,0x550045360d12,0x5c004c370d12,0x510043370d11,0x450039370d10,0x4e0042380d10,0x420037380d0f,0x4c0040390d0f,0x400036390d0e,0x32002a390d0d,0x3e00353a0d0d,0x33002c3a0e0c,0x3f00373b0e0c,0x32002c3b0e0b,0x22001d3b0e0a,0x32002d3c0e0a,0x23001f3c0e09,0xa00073c0e08,0x2500223d0e08,0x1200103d0e07,0x3d0e06,0x1a00183e0e06,0x3e0e05,0x3e0f04,0x3e0f03,0x3f0f02,0x3f0f01,0xd000c400f01,0x170017401002,0x210020401003,0x1500143f1004,0x2300213f1005,0x2e002c3f1006,0x3800353f1007,0x41003e3f1008,0x4a00453f1009,0x4a00453e100a,0x4b00463e110a,0x54004e3e110b,0x5d00563e110c,0x5e00563d110d,0x67005e3d110e,0x6a005f3c110f,0x7200663c1110,0x7500683b1111,0x77006a3b1211,0x8000713b1212,0x7a006c3a1212,0x8300733a1213,0x870076391214,0x8f007d391215,0x8b0078381215]
  | 46 => #[0x93007f381216,0x8f007a371216,0x980081371217,0x93007d361217,0x9c0084361218,0x9a0083351318,0xa3008a351319,0xa8008d34131a,0xa4008933131a,0xad008f33131b,0xa9008c32131b,0xae008f31131c,0xb6009630141d,0xb200922f141d,0xb800962e141e,0xb400922d141e,0xbe00992d141f,0xba00962c141f,0xb900962b151f,0xb500932a151f,0xb1008f29151f,0xaa008b29161e,0x9f008329161d,0x93007a29161c,0x98007e2a161c,0x8d00752a161b,0x94007d2b171b,0x8900732b171a,0x7d00692b1719,0x82006e2c1719,0x7600642c1718,0x7c00692d1718,0x6f005f2d1717,0x6900592e1716,0x5b004d2e1715,0x6200542f1715,0x5400472f1714,0x5c004f301714,0x4f0044301813,0x48003e311812,0x410038321811,0x2d0025321810,0x23001c33180f,0x1a001234180e,0x16000f35180d,0x12000c35180c,0x12000c36180c,0xd000936180b,0x8000637180a,0x10000b37190a,0xa0007381909,0x391907,0x3e1900,0x401900,0x580056431a07,0x5d005b441a07,0x640061441a08,0x6b0068441a09,0x760072451a0a,0x7d0078451a0b,0x84007e451a0c,0x870081461a0c,0x8e0087461a0d,0x96008e461b0e]
  | 47 => #[0x9d0095461b0f,0xa4009b461b10,0xab00a1461b11,0xae00a3471b11,0xb500a9471b12,0xbc00af471b13,0xc300b4471b14,0xca00ba471b15,0xd000be461b16,0xd700c3461b17,0xde00c9461b18,0xe600ce461b19,0xe700d0461c19,0xe500ce451c19,0xed00d4451c1a,0xf400d9451c1b,0xf300d7441c1b,0xfa00dd441c1c,0xf800db431c1c,0x10000e0431c1d,0xfe00df421c1d,0x10600e4421c1e,0x10500e2411c1e,0x10300e1401c1e,0x10b00e6401c1f,0x10800e43f1c1f,0x10500e13e1c1f,0x10700e43e1d1f,0x10400e23d1d1f,0x10200df3c1d1f,0xff00dd3b1d1f,0xfc00da3a1d1f,0xf900d8391d1f,0xf100d2391d1e,0xee00cf381d1e,0xe500c9381d1d,0xe200c6371d1d,0xd600bc361d1c,0xcd00b5361d1b,0xc900b2351d1b,0xc000ab351d1a,0xb600a3351d19,0xb800a5351e19,0xae009d351e18,0xaa0099341e18,0xa10091341e17,0x960088341e16,0x8c007f341e15,0x910084351e15,0x86007b351e14,0x7c0071351e13,0x700067351e12,0x64005c351e11,0x570050351e10,0x5f0057361e10,0x52004b361e0f,0x43003d361e0e,0x3d0038371e0d,0x38002a371e0c,0x340027371e0b,0x340027381e0b,0x2f0024381e0a,0x2a0020391e09,0x24001b391e08]
  | 48 => #[0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x200020411e01,0x270027411e02,0x370037421e03,0x3e003d421e04,0x450044431e04,0x4b004a431e05,0x580056441e06,0x630061451e07,0x6a0067451e08,0x6e006b461e08,0x750072461e09,0x7f007c471f0a,0x860082471f0b,0x90008b481f0c,0x9a0094491f0d,0xa4009d4a1f0e,0xaa00a34a1f0f,0xad00a54b1f0f,0xb400ab4b1f10,0xbb00b14b1f11,0xbd00b34c1f11,0xc400b94c1f12,0xc600bb4d1f12,0xcd00c14d1f13,0xd600c84e1f14,0xdd00ce4e1f15,0xdf00d04f1f15,0xe600d54f1f16,0xef00dc501f17,0xf700e2501f18,0xfe00e7501f19,0x10000e9511f19,0x10700ee511f1a,0x10e00f3511f1b,0x11000f4521f1b,0x11700f9521f1c,0x1260102521f1e,0x1240101511f1e,0x12c0105511f1f,0xe000e401c01,0x190019401c02,0x240023401c03,0x2e002d401c04,0x3e003d411c05,0x470045411c06,0x540052421c07,0x5c0059421c08,0x640061421c09,0xa7009d471b10,0xb700ab481b12,0xbe00b1481b13,0xc100b3491b13,0xc800b9491b14,0xca00bb4a1b14,0xd100c04a1b15,0xda00c74b1b16]
  | 49 => #[0xe300cf4c1b17,0xfd00e04f1a1a,0x10500e6501a1b,0x10e00eb511a1c,0x11700f1521a1d,0x11900f2531a1d,0x12000f6531a1e,0x12800f855191f,0x11f00f255181e,0x11700ed54181d,0x11000ea54181c,0x10e00e853181c,0x10800e553181b,0x10600e352181b,0xff00df52181a,0xfd00de51181a,0xf500d7511719,0xf300d6501719,0xed00d2501718,0xe400cc4f1717,0xdb00c64e1716,0xd300bf4d1715,0xcc00ba4d1714,0xca00b84c1714,0xc100b14b1713,0xb900ab4b1612,0xb100a44a1611,0xa7009c491610,0xa1009749160f,0x9e009448160f,0x98008f48160e,0x8e008747160d,0x84007e46160c,0x7e007846160b,0x62005f441508,0x560054431507,0x50004e431506,0x4a0048421506,0x430042421505,0x3c003b421504,0x340033411504,0x2d002c411503,0x260026411502,0x180018401502,0xd000d401501,0x3f1400,0x3f1401,0x3e1401,0x3e1402,0x3e1403,0x3d1404,0x3d1405,0x3d1406,0x1d001b3d1407,0x3c1407,0x1c00193c1408,0x2d002a3c1409,0x2c00283c1309,0x3a00353c130a,0x4500403c130b,0x50004a3c130c,0x5a00533c130d,0x63005b3c130e,0x6d00633c130f]
  | 50 => #[0x75006a3c1310,0x7c00703c1211,0x8500763c1212,0x8d007d3c1213,0x9900873d1214,0xa1008d3d1215,0xa900933d1216,0xad00963e1216,0xb4009b3e1217,0xbd00a03f1118,0xc500a53f1119,0xc800a8401119,0xcf00ac40111a,0xd800b141111b,0xe100b642111c,0xdf00b242101c,0xe800b643101d,0xea00b744101d,0xf000ba44101e,0xf200bb45101e,0xf400bc46101e,0xfb00bf46101f,0xfa00b9470f1f,0xfb00ba480f1f,0xfd00bb490f1f,0xff00bc4a0f1f,0xfe00b64b0e1f,0xff00b64c0e1f,0xf900b54c0e1e,0xfb00b64d0e1e,0xf500b54d0e1d,0xf200ad4d0d1d,0xee00ad4e0d1c,0xe800ac4e0d1b,0xe000a34e0c1a,0xda00a24e0c19,0xd400a14e0c18,0xcf00a04e0c17,0xcd009f4d0c17,0xc7009e4d0c16,0xc1009c4d0c15,0xbf00954d0b15,0xba00944d0b14,0xb700934c0b14,0xb200914c0b13,0xad008f4c0b12,0xaa008d4b0b12,0xa5008b4b0b11,0x9c00864a0b10,0x9b00824a0a10,0x9600804a0a0f,0x8d007b490a0e,0x880078490a0d,0x800072480a0c,0x77006c470a0b,0x720068470a0a,0x690061460a09,0x5e0058450908,0x590054450907,0x4f004b440906,0x4a0047440905,0x440041430905,0x3f003d430904,0x330032420903]
  | 51 => #[0x240023410902,0x200020410801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0802,0x3c0803,0x3c0804,0x3b0805,0x3b0705,0x3a0706,0x390707,0x390708,0x380709,0x37070a,0x36070b,0x36060c,0x35060c,0x35060d,0x34060e,0x34060f,0x33060f,0x330610,0x330611,0x320611,0x320512,0x320513,0x310514,0x310515,0x300515,0x300516,0x300417,0x200008300418,0x320012300419,0x23000a2f0419,0x3500132f041a,0x42001a2f041b,0x4c001f30041b,0x44001630031c,0x4e001a30031d,0x56001e31031d,0x5e002031031e,0x48001131021e,0x4f001432021e,0x57001632021f,0x5d001833021f,0x63001a34021f,0x42000a34011f,0x49000b35011f,0x4f000d36011f,0x55000e37011f,0x37001f,0x38001f,0x38001e,0x39001e,0x3a001e,0x3a001d,0x3b001d,0x3c001d,0x3c001c,0x3d001c,0x5f0037430111,0x5c0037430110]
  | 52 => #[0x5a003743010f,0x56003743010e,0x53003743010d,0x50003743010c,0x4d003743010b,0x3a002d420206,0x2e0021410205,0x2b0026410304,0x260023410303,0x220021410302,0xa0009400301,0x3e0401,0x3e0402,0x3d0402,0x3d0403,0x3d0404,0x3c0404,0x3c0405,0x3b0406,0x3a0407,0x3a0408,0x390408,0x36050d,0x35050d,0x35050e,0x34050f,0x320612,0x310612,0x310613,0x300613,0x2f0715,0x2e0716,0x21000d2e0717,0x2d0717,0x2800112d0718,0x1200042c0718,0x2f00152c0719,0x3b00202c0819,0x4100232b081a,0x4700262a081b,0x5500302a081c,0x4d002a29081c,0x5a003329081d,0x63003c29091d,0x68003e28091e,0x7b004e280a1f,0x820056280b1f,0x77004e280b1e,0x8200582a0b1e,0x7d00572a0c1d,0x82005c2b0c1d,0x7800542b0c1c,0x7d00592c0c1c,0x7800572d0c1b,0x7300542e0c1a,0x740059310d18,0x690051310d17,0x6f0057320d17,0x65004f320d16,0x6b0054330d16,0x640050330e15,0x6a0056340e15,0x60004e340e14,0x660054350e14]
  | 53 => #[0x5b004b350e13,0x630052360e13,0x580049360e12,0x5f0050370e12,0x540047370e11,0x48003c370e10,0x510045380e10,0x45003b380e0f,0x500046390f0f,0x45003c390f0e,0x380030390f0d,0x43003a3a0f0d,0x36002f3a0f0c,0x41003a3b0f0c,0x34002e3b0f0b,0x2500203b0f0a,0x34002f3c0f0a,0x2500213c0f09,0xf000c3c0f08,0x2700233d0f08,0x1700143d1007,0x3d1006,0x1d001b3e1006,0x3e1005,0x3e1004,0x3e1003,0x3f1002,0x3f1001,0xd000d401101,0x170017401102,0x210020401103,0x1600153f1104,0x2400223f1105,0x2f002d3f1106,0x3900363f1107,0x3900373f1207,0x4300403f1208,0x4c00483f1209,0x4c00473e120a,0x55004f3e120b,0x5e00573e120c,0x6000583d120d,0x6900603d120e,0x6b00613c120f,0x7400683c1210,0x79006c3b1311,0x8100743b1312,0x7c006f3a1312,0x8500763a1313,0x890078391314,0x91007f391315,0x8d007b381315,0x960082381316,0x91007d371316,0x9c0087371417,0x980083361417,0xa1008a361418,0x9c0086351418,0xa5008d351419,0xaa009034141a,0xa6008c33141a,0xaf009333141b,0xab008f32141b,0xb1009231141c]
  | 54 => #[0xb3009631151c,0xb9009930151d,0xb500962f151d,0xbb00992e151e,0xb700962d151e,0xc1009d2d151f,0xbd00992c151f,0xc0009d2c161f,0xbc009a2b161f,0xb800962a161f,0xb4009329161f,0xac008e29171e,0xa1008629171d,0x96007d29171c,0x9b00812a171c,0x9000782a171b,0x9700802b181b,0x8b00762b181a,0x80006c2b1819,0x8500712c1819,0x7900672c1818,0x7e006c2d1818,0x7200622d1817,0x6b005c2e1816,0x5e00502e1815,0x6500572f1815,0x56004a2f1814,0x5e0052301814,0x520047301913,0x4b0041311912,0x43003b321911,0x300028321910,0x27002033190f,0x21001734190e,0x1d001435190d,0x19001235190c,0x19001236190c,0x15000e36190b,0x12000c381a09,0xc0008391a08,0x50003391a07,0x3a1a06,0x3e1a00,0x370036421b03,0x3d003d421b04,0x450044421b05,0x4b004a431b05,0x520050431b06,0x5e005b441b07,0x7d0079451b0b,0x84007f451b0c,0x8f0088461b0d,0xb600aa471c12,0xbd00b0471c13,0xc400b6471c14,0xcc00bc471c15,0xd100bf461c16,0xd800c5461c17,0xe000cb461c18,0xfa00dd431d1c,0x10200e3431d1d,0x10000e1421d1d,0x10800e6421d1e,0x10600e5411d1e]
  | 55 => #[0x10400e3401d1e,0x10c00e9401d1f,0x10a00e63f1d1f,0xef00d2381e1e,0xe700cb381e1d,0xe400c8371e1d,0xd700bf361e1c,0xce00b7361e1b,0xcb00b4351e1b,0xc100ad351e1a,0x3f1f00,0x401f00,0x200020411f01,0x270027411f02,0x370037421f03,0x3e003e421f04,0x450044431f04,0x4c004b431f05,0x580056441f06,0x630061451f07,0x6a0068451f08,0x6e006c461f08,0x750072461f09,0x460045411b06,0x540052421b07,0x5b0059421b08,0x630060421b09,0x6f006b431b0a,0x760072431b0b,0x81007c441b0c,0x880082441b0d,0x8c0085451b0d,0x93008c451b0e,0x9a0092451b0f,0xc000b2491a13,0xc700b7491a14,0xc900b94a1a14,0xd000bf4a1a15,0xd900c64b1a16,0xe200cd4c1a17,0xeb00d34d1a18,0xf400da4e1a19,0xfb00de4e1a1a,0x10d00e951191c,0x11500ee52191d,0x11700ef53191d,0x11e00f353191e,0x11f00f454191e,0x12600f754191f,0x12600f555181f,0x11d00ee55171e,0x11500ea54171d,0x10e00e654171c,0x10d00e553171c,0x10600e253171b,0x10400e052171b,0xfe00dd52171a,0xfc00db51171a,0xf400d5511619,0xf200d3501619,0xeb00cf501618,0xe300c94f1617,0xda00c34e1616,0xcb00b94d1614]
  | 56 => #[0xc900b74c1614,0xc200b24c1613,0xc000b04b1613,0xb000a24a1511,0xa6009b491510,0xa0009649150f,0x9d009348150f,0x97008e48150e,0x8d008647150d,0x84007d46150c,0x7d007746150b,0x73006e45150a,0x4a0048421406,0x3c003b421404,0x340033411404,0x2d002c411403,0x260025411402,0x180018401402,0xd000d401401,0x401400,0x3f1301,0x3e1302,0x3e1303,0x3d1304,0x3d1305,0x3d1306,0x1b00183d1207,0x3c1207,0x1800153c1208,0x2b00273c1209,0x3800343c120a,0x44003f3c120b,0x4f00483c120c,0x5900513c120d,0x6200593c120e,0x7b006d3c1111,0x8300743c1112,0x8b007a3c1113,0x9800853d1114,0x9f008a3d1115,0xa700903d1116,0xa900903e1016,0xb000953e1017,0xbb009d3f1018,0xc200a13f1019,0xc600a4401019,0xcd00a840101a,0xd600ad41101b,0xd300a8410f1b,0xdc00ad420f1c,0xe500b1430f1d,0xe700b2440f1d,0xee00b4440f1e,0xef00b5450f1e,0xed00af450e1e,0xee00b0460e1e,0xf500b2460e1f,0xf700b3470e1f,0xf800b3480e1f,0xfa00b4490e1f,0xf700ac490d1f,0xf900ad4a0d1f,0xfa00ae4b0d1f,0xfc00ae4c0d1f]
  | 57 => #[0xf600ae4c0d1e,0xf300a54c0c1e,0xf500a54d0c1e,0xef00a54d0c1d,0xeb00a54e0c1c,0xe8009b4e0b1c,0xe2009b4e0b1b,0xdd009b4e0b1a,0xd7009a4e0b19,0xd200994e0b18,0xcf00904e0a18,0xca00904e0a17,0xc7008f4d0a17,0xc2008e4d0a16,0xbd008e4d0a15,0xb8008d4d0a14,0xb5008c4c0a14,0xb0008b4c0a13,0xab00894c0a12,0xa600814b0912,0xa100804b0911,0x99007d4a0910,0x94007b4a090f,0x8c007749090e,0x87007549090d,0x7e006f48090c,0x7d006b48080c,0x74006647080b,0x6f006447080a,0x66005d460809,0x5d0056450808,0x580053450807,0x4e004a440806,0x4a0047440805,0x440041430805,0x3e003c430704,0x320031420703,0x200020410701,0x3e0700,0x3c0603,0x3b0605,0x3a0606,0x390607,0x380509,0x37050a,0x36050b,0x35050c,0x34050e,0x34040e,0x33040f,0x330411,0x320413,0x310413,0x310414,0x310315,0x300315,0x300316,0x300317,0x140003300319,0x2f021b,0x10000130021b,0x26000630021c,0x30011d,0x31011d]
  | 58 => #[0x13000131011e,0x26000432011e,0x32001f,0x33001f,0x34001f,0x35001f,0x36001f,0x74002d420214,0x70002d420213,0x6c002d420212,0x6c0037430211,0x680037430210,0x64003743020f,0x62003743030d,0x5d003743030c,0x59003743030b,0x54003743030a,0x4a0031420309,0x48003a420408,0x400500,0x3f0500,0x3e0501,0x3e0502,0x3d0502,0x3d0503,0x3d0504,0x3c0504,0x3a0607,0x3a0608,0x390608,0x390609,0x38060a,0x37060b,0x37070c,0x36070c,0x36070d,0x35070d,0x310812,0x300813,0x300814,0x2f0814,0x2f0815,0x1400062e0816,0x3000192e0817,0x1f000c2d0817,0x3f00262d0918,0x34001c2c0918,0x4500292c0919,0x4b002c2b091a,0x5100302a091b,0x5900382a0a1b,0x6500412a0a1c,0x5e003b290a1c,0x88005d280c1f,0x7d0056280c1e,0x880061290d1e,0x8d00652a0d1e,0x82005e2a0d1d,0x8700622b0d1d,0x7d005a2b0d1c,0x82005f2c0d1c,0x8600652c0e1c,0x8100622d0e1b,0x7c005f2e0e1a]
  | 59 => #[0x8100642f0e1a,0x77005c2f0e19,0x7c0061300e19,0x720059300e18,0x78005e310e18,0x71005a310f17,0x760060320f17,0x6c0057320f16,0x72005d330f16,0x670054330f15,0x6d005a340f15,0x630051340f14,0x690058350f14,0x5e004f350f13,0x650055360f13,0x5b004c360f12,0x620053370f12,0x59004d371011,0x4e0043371010,0x56004a381010,0x4a004038100f,0x53004839100f,0x47003e39100e,0x3a003339100d,0x45003d3a100d,0x3800313a100c,0x43003c3b100c,0x3600303b100b,0x2700233b100a,0x3700323c110a,0x2900253c1109,0x1500123c1108,0x2a00273d1108,0x1900163d1107,0x3d1106,0x1e001c3e1106,0x3e1105,0x3e1104,0x3e1103,0x3f1102,0x3f1202,0x3f1201,0x3f1200,0x401200,0xd000d401201,0x180017401202,0x210021401203,0x1600153f1204,0x2400233f1205,0x2f002d3f1206,0x30002e3f1306,0x3a00383f1307,0x4400403f1308,0x4d00493f1309,0x4d00483e130a,0x5600513e130b,0x5f00593e130c,0x61005a3d130d,0x6b00633d140e,0x7a006e3b1411,0x8300763b1412,0x7e00713a1412,0x8700783a1413,0x8a007b391414]
  | 60 => #[0x930082391415,0x8f007d381415,0x990087381516,0x950083371516,0x9e008a371517,0x9a0086361517,0xa3008d361518,0x9e0089351518,0xa80090351519,0xad009334151a,0xa9008f33151a,0xb2009633151b,0xae009332151b,0xb0009632161b,0xb6009931161c,0xbb009d30161d,0xb800992f161d,0xbd009d2e161e,0xba00992d161e,0xc300a02d161f,0xc200a12c171f,0xbf009d2b171f,0xbb009a2a171f,0xb7009629171f,0xaf009229181e,0xa4008929181d,0x99008029181c,0x9e00852a181c,0x92007b2a181b,0x9900832b191b,0x8e00792b191a,0x82006f2b1919,0x8700742c1919,0x7b006a2c1918,0x81006f2d1918,0x7400642d1917,0x6e005f2e1916,0x6000532e1915,0x6700592f1915,0x59004d2f1914,0x600054301914,0x4d0043311a12,0x46003d321a11,0x33002b321a10,0x2b0023331a0f,0x28001c341a0e,0x24001a351a0d,0x200017351a0c,0x200017361a0c,0x1c0014361a0b,0x170010371a0a,0x3e1b00,0x2e002e411b03,0x5e005c441c07,0x7e0079451c0b,0x850080451c0c,0x8f0089461c0d,0x96008f461c0e,0xac00a2461c11,0xd200c1461d16,0xd900c7461d17,0xe100cc461d18,0xee00d6451d1a,0xf600db451d1b]
  | 61 => #[0xf400da441d1b,0xfc00df441d1c,0x10900e73e1e1f,0x10600e43d1e1f,0x10300e23c1e1f,0x10100df3b1e1f,0xfe00dd3a1e1f,0xfb00da391e1f,0xf200d4391e1e,0x350028381f0a,0x2f0024391f09,0x2a0020391f08,0x23001b3a1f07,0x1c00153a1f06,0x13000e3b1f05,0x800063c1f04,0x3c1f03,0x3d1f03,0x3d1f02,0x3e1f01,0x5c00583f1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3e1c08,0x3400323e1c07,0x2700263e1c06,0x2a00293f1c05,0x1c001b3f1c04,0x200013f1c03,0x3f1c02,0x3f1c01]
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
  k < 3935 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3904 : ∀ i : Fin 31, validPacked (3904+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3935) : validPacked i := by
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
  have hh := validCert_3904 ⟨i-3904,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨73,36,464,16⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080008000700060005000400030002000200010000,0x1a00190018001800170016001500140013001200110010000f000f000e000d,0x230023002200210021002000200020001f001f001e001e001d001d001c001b,0x29002900290028002800280027002600260026002500250025002400240024,0x2c002c002c002c002c002c002c002c002c002c002c002c002c002b002a002a,0x3000300030002f002e002e002e002e002d002d002d002d002d002d002c002c,0x3a003a00390039003800380037003700360035003500340033003300320031,0x47004600450045004400430042004100400040003f003f003e003d003c003b,0x5500540053005200510050004f004e004d004c004b004b004a004900490048,0x610060005f005e005d005d005c005b005b005a005900580057005700560056,0x6b006a006a0069006900680067006700660066006500640064006300620062,0x7500740074007300730072007200710070006f006e006e006d006d006c006b,0x7d007c007b007a007a00790079007900780078007800770077007700760076,0x84008300830083008200820082008100810081008000800080007f007e007e,0x89008900880088008800880087008700870086008600860085008400840084,0x900090008f008e008d008d008c008c008c008b008b008a008a008a00890089,0x9c009b009b009a009900990098009800970096009500940093009200910091,0xa700a700a600a500a400a300a200a200a100a000a0009f009e009e009d009d,0xb300b300b200b200b100b000af00af00ae00ad00ac00ab00aa00aa00a900a8,0xc100c000bf00be00bd00bd00bc00bb00ba00b900b800b800b700b600b500b4,0xcc00cb00cb00ca00ca00c900c900c800c700c600c600c500c400c300c300c2,0xd400d300d200d200d200d100d100d100d100d000cf00cf00ce00ce00cd00cc,0xd900d900d900d800d800d800d700d700d700d600d600d500d500d400d400d4,0xe200e100e100e000df00de00de00de00dd00dc00db00db00db00da00da00da,0xee00ed00ec00ec00eb00ea00e900e900e800e700e600e600e500e400e400e3,0xf700f700f600f600f500f500f400f400f300f200f200f100f000ef00ef00ee,0x103010201010101010000ff00fe00fd00fc00fc00fb00fb00fa00f900f900f8,0x110010f010e010d010c010b010a010901090108010701060106010501040104,0x11e011e011d011c011b011a0119011801170117011601150114011301120111,0x12b012a012901280128012701270126012501240123012201210120011f011f,0x13401340134013301320131013001300130012f012f012f012e012e012d012c,0x136013601360136013601360136013601360135013501350135013501350134,0x13c013b013a013a013a01390138013701370137013701370137013701370136,0x1460146014501440143014201420141014101410140013f013e013d013d013c,0x156015501540153015201510150014f014e014d014c014b014a014901480147,0x166016501640163016201610160015f015e015d015c015b015a015901580157,0x17201710170016f016f016e016d016d016d016c016b016a0169016801680167,0x17e017d017d017c017b017b017a017901780177017601760175017501740173,0x18b018a018901880187018601860185018401830182018101800180017f017f,0x195019401940194019301930192019101900190018f018f018e018d018c018b,0x19d019c019c019b019b019b019a019901990198019801980197019601960195,0x1a101a101a101a101a101a001a0019f019f019e019e019e019e019e019d019d,0x1a901a801a701a701a601a501a501a401a401a301a301a201a201a201a201a1,0x1b401b301b301b201b201b101b001af01ae01ad01ad01ac01ac01ab01aa01a9,0x1c001bf01be01be01bd01bd01bc01bb01ba01b901b801b701b601b601b501b4,0x1cd01cc01cb01ca01c901c901c801c701c601c601c501c401c301c301c201c1,0x1db01da01d901d901d801d701d701d601d501d401d301d201d101d001cf01ce,0x1e601e601e501e501e401e401e301e301e201e101e001df01de01dd01dd01dc,0x1f101f001ef01ee01ee01ed01ed01ec01eb01eb01ea01ea01e901e801e701e7,0x1f901f901f901f801f701f701f601f601f601f501f401f401f301f301f201f2,0x2010201020001ff01ff01fe01fd01fd01fc01fc01fc01fb01fb01fb01fa01fa,0x208020802070207020602050205020502040204020402040203020202020202,0x212021102100210020f020e020d020d020c020c020c020b020a020902090209,0x21d021d021c021b021a02190218021802170217021602150214021302130212,0x229022902280227022602260225022402230222022102210220021f021f021e,0x23602350235023402330232023102300230022f022e022d022c022b022b022a,0x24302430242024202410240023f023e023d023c023b023a0239023902380237,0x24e024d024c024c024c024b024b024a02490248024702470246024602450244,0x25302530252025202510251025102510250025002500250024f024f024f024f,0x258025802570257025702560256025602550255025502550255025402540253,0x26102600260025f025e025e025d025d025d025c025b025b025a025a02590259,0x26d026d026c026b026a026a0269026902680267026702660265026402630262,0x2780277027602760275027502740273027302720272027102700270026f026e,0x282028202810280027f027f027e027d027d027c027b027a02790278]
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

def localPhase1 : Phase := ⟨73,36,480,32⟩
def refs1 : Array ℕ := #[0x2840283000a000a000900080008000700060005000400030002000200010000,0x2910290028f028f028e028d028c028b028a0289028802870286028602850284,0x29a029a02990298029802970297029702960296029502950294029402930292,0x2a102a002a0029f029f029f029e029d029d029d029c029c029c029b029b029b,0x2a302a302a302a302a302a302a302a302a302a302a302a302a302a302a202a2,0x2a702a702a702a602a502a502a502a502a402a402a402a402a402a402a302a3,0x2b202b102b002b002af02af02ae02ae02ad02ac02ac02ab02aa02aa02a902a8,0x2be02be02bd02bd02bc02bb02ba02b902b802b802b702b702b602b502b402b3,0x2cc02cb02ca02c902c802c702c602c502c402c302c202c202c102c002c002bf,0x2d802d702d602d502d402d402d302d202d202d102d002cf02ce02ce02cd02cd,0x2e302e202e202e102e102e002df02df02de02dd02dc02db02db02da02d902d9,0x2ec02eb02eb02ea02ea02e902e902e902e802e702e602e602e502e502e402e3,0x2f402f302f202f102f102f002f002f002ef02ef02ef02ee02ee02ee02ed02ed,0x2fb02fa02fa02fa02f902f902f902f802f802f802f702f702f702f602f502f5,0x3010301030003000300030002ff02ff02ff02fe02fe02fe02fd02fc02fc02fb,0x309030903080307030603060305030503050304030403030303030303020301,0x31503140314031303120312031103110310030f030e030e030d030c030b030a,0x3200320031f031e031d031c031b031b031a0319031903180317031703160316,0x32b032b032a032a032903280327032703260325032403240323032303220321,0x338033703360335033403340333033203310330032f032f032e032e032d032c,0x343034203420341034103400340033f033e033d033d033c033b033a033a0339,0x34c034b034a0349034903480348034803480347034603460345034503440343,0x352035203520351035103510350034f034f034e034e034d034d034c034c034c,0x35b035b035b035a035903580358035803570356035503540354035303530353,0x367036603650365036403630362036203610360035f035f035e035d035d035c,0x3700370036f036f036e036e036d036d036c036b036b036a0369036803680367,0x37c037b037a037a037903780377037603750375037403740373037203720371,0x3890388038703860385038403830382038203810380037f037f037e037d037d,0x397039703960395039403930392039103900390038f038e038d038c038b038a,0x3a403a303a203a103a103a003a0039f039e039d039c039b039a039903980398,0x3ad03ad03ad03ac03ab03aa03a903a903a903a803a803a803a703a703a603a5,0x3b003b003b003b003b003b003b003b003b003af03af03ae03ae03ae03ae03ad,0x3b303b203b103b103b103b103af03b003b003b003b003b003b003b003b003b0,0x1460146014501440143014201420141014101410140014003b503b403b403b3,0x3ba03b903b803b703b601510150014f014e014d014c014b014a014901480147,0x3ca03c903c803c703c603c503c403c303c203c103c003bf03be03bd03bc03bb,0x3d403d403d303d203d203d103d003d003d003cf03ce03ce03cd03cc03cc03cb,0x3e003df03df03de03dd03dd03dc03dc03db03da03d903d803d703d703d603d5,0x3ec03eb03ea03e903e803e703e703e603e503e403e303e303e203e203e103e1,0x3f703f603f603f603f503f503f403f303f203f203f103f003ef03ee03ed03ec,0x3fd03fd03fd03fc03fc03fc03fb03fa03fa03f903f903f903f803f803f803f7,0x4020401040104010401040004000400040003ff03ff03fe03fe03fe03fd03fd,0x40a040904080408040704060406040504050404040404030403040304030402,0x4150414041404130413041204110410040f040e040e040d040d040c040b040a,0x4210420041f041f041e041e041d041c041b041a041904190418041704160415,0x42d042c042b042b042a04290428042704260426042504240423042304220422,0x43b043a043904390438043704370436043504340433043204310430042f042e,0x445044504440444044304430442044204410440043f01e0043e043d043d043c,0x1f101f1044d044c044c044b044b044a0449044904480448044701e904460446,0x45501f901f9045404530453045204520452045104500450044f044f044e01f2,0x45a0201020001ff01ff01ff0459045904580458045804570457045704560456,0x45f0208020702070206045e045e045e045d045d045d045d045c045b045b045b,0x212021102100210020f04650464046404630463046304620461046004600460,0x21d021d021c021b021a046c046b046b046a046a046904680467046604660212,0x2290229022802280472047204710470046f046e046d02210220021f021f021e,0x47804770477047604750474047302300230022f022e022d022c022b022b022a,0x24302430242024202410240023f023e023d023c023b023a0239023902380238,0x24e024d024c024c024c024b024b024a02490249047a047a0479024602450244,0x25302530252025202510251025102510250025002500250024f024f024f024f,0x258025802570257025702560256025602550255025502550255025402540253,0x26102600260025f025e025e025d025d025d025c025b025b025a025a02590259,0x4840484048304820481048104800480047f047e047e047d047c047b02620262,0x2780277027602760275027502740273027302720272027102700270026f0485,0x282028202810280027f027f027e027d027d027c027b027a02790278]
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

def localPhase2 : Phase := ⟨73,36,512,32⟩
def refs2 : Array ℕ := #[0x2840283000a000a000900080008000700060005000400030002000200010000,0x4860290028f028f028e028d028c028b028a0289028802870286028602850284,0x48f048f048e048d048d048c048c048c048b048b048a048a0489048904880487,0x2a102a102a10494049404940493049204920492049104910491049004900490,0x49502a302a302a302a302a302a302a302a302a302a302a302a302a302a202a2,0x499049904990498049704970497049704960496049604960496049604950495,0x49f049f049e049d049c049c02490249024a024b024b024c049b049b024e049a,0x4ab04ab04aa04aa04a904a804a704a604a504a504a404a404a304a204a104a0,0x4b704b6022b04b504b4022d04b304b204b104b004af04af04ae04ad04ad04ac,0x4c104c004bf04be04bd04bc04bb04ba04ba04b9047204b80228022802290229,0x4cb04ca04ca04c904c904c804c704c704c604c604c504c404c404c304c204c2,0x4d404d304d304d204d204d104d104d104d004cf04ce04ce04cd04cd04cc04cb,0x4dc04dc04db04da04da04d904d904d904d804d804d804d704d704d704d604d5,0x4e404e304e304e304e204e204e204e104e104e104e004e004e004df04de04dd,0x4eb04ea04e904e904e904e904e804e804e804e704e704e704e604e504e504e4,0x4f204f204f104f004ef04ef04ee04ee04ee04ed04ed04ec04ec04ec04eb04eb,0x4fe04fd04fd04fc04fb04fa04f904f904f804f704f604f604f504f404f304f3,0x42f042f05080432050705060505050405030502050205010500050004ff04ff,0x4220422042304230424042504260426042704280429042a042b042b042c042d,0x50b050a0417050904190419041a041b041c041d041e041e041f041f04200421,0x51505140514051305130512051205110510050f050f050e050d050c050c0415,0x51e051d051c051c051c051b051b051b051b051a051905180517051705160515,0x525052505250524052405230522052205220521052105200520051f051f051e,0x52d052d052d052c052b052a052a052a05290528052705270527052605260526,0x539053805370537053605350534053405330532053105310530052f052f052e,0x54205420541054105400540053f053f053e053d053d053c053b053a053a0539,0x54e054d054c054c054b054a0549054805470547054605460545054405440543,0x55705560555055405530552055103d003d003d003d103d203d20550054f054f,0x565056505640563056205610560055f055e055e055d055c055b055a05590558,0x57205710570056f056f056e056e056d056c056b056a05690568056705660566,0x579057905790578057705770576057605760575057505750574057405730573,0x3b003b003b003b003b003b003b003b003b003af03af03af03af03af03af0579,0x13c013b013a013a013a03b103af03b003b003b003b003b003b003b003b003b0,0x5810580057f057e057d057c057c057b057b057b057a013f013e013d013d013c,0x5910590058f058e058d058c058b058a05890588058705860585058405830582,0x5a105a0059f059e059d059c059b059a05990598059705960595059405930592,0x5a805a805a7037f037f038003810382038205a605a505a505a405a305a305a2,0x5b405b305b305b205b105b105b005b005af05ae05ad05ac05ab05ab05aa05a9,0x5c005bf05be05bd05bc05bb05bb05ba05b905b805b705b705b605b605b505b5,0x51c05ca05ca05ca05c905c905c805c705c605c605c505c405c305c205c105c0,0x5d105d105d105d005d005cf05ce05cd05cd05cc05cc05cc05cb05cb05cb051c,0x5d405d405d405d405d405d305d305d305d305d205d205d205d205d205d105d1,0x5dd05dc05db05db05da05d905d905d805d805d705d705d605d605d505d505d4,0x33905e705e705e605e605e505e405e305e205e105e105e005e005df05de05dd,0x32c032d032e032e032f032f0330033103320333033403340336033605e80339,0x32103220323032303240324032503260327032703280329032a032a032b032b,0x5f405f305f205f205f105f005f005ef05ee05ed05ec031e05eb05ea032005e9,0x5ff05fe05fd05fd05fc05fc05fb05fb05fa05f905f805f805f705f605f605f5,0x609060806070606060606050605060406030603060206020601060106000600,0x61106100610060f060e060e060d060d060d060c060b060b04d904d9060a060a,0x618061806170616061606160615061506140614061406130613061306120612,0x6200620061f061f061e061d061d061d061c061c061c061c061b061a061a0619,0x62a062906280628062706260625062506240624062406230622062106210621,0x6360636063506340633063206310630062f062f062e062d062c062b062b062a,0x2cd02cd02ce02ce02d002d0063e063d063c063b063a063a0639063806380637,0x649064806480647064606450644064306430642064102c7064002ca02ca063f,0x6550655065406540653065206510650064f064e064d064c064b064b064a064a,0x2a9065a02ab02ab02ab02ac02ac02ad02ae02ae065906590658065806570656,0x2540254065d065d065c065c065c065c0492049204920492065b065b065b065b,0x258025802570257025702560256025602550255025502550255025402540254,0x66606650665066406630663066206620662066106600660065f065f065e0259,0x26d026d026c026b026a026a0269026902680267026702660265026402630263,0x2780277027602760275027502740273027302720272027102700270026f026e,0x282028202810280027f027f027e027d027d027c027b027a02790278]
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

def localPhase3 : Phase := ⟨73,36,544,32⟩
def refs3 : Array ℕ := #[0x66e066d066c066c066b066a066a066900510668066700540055005500560057,0x486067a067906790678067706760675067406730672067106700670066f066e,0x67b048f048e048d048d048c048c048c048b048b048a048a0489048904880487,0x68006800680067f067f067f067e025002500250067d067d067d067c067c067c,0x682068206820495049504950495049504950495049504950495049506810681,0x686068606860685068406840684068406830683068306830683068306820682,0x6900690068f068f068e068e068d068d068c068b068b068a0689068906880687,0x69c069c069b069b069a06990698069706960696069506950694069306920691,0x6aa06a906a806a706a606a506a406a306a206a106a006a0069f069e069e069d,0x6b606b506b406b306b206b206b106b006b006af06ae06ad06ac06ac06ab06ab,0x6c106c006c006bf06bf06be06bd06bd06bc06bc06bb06ba06ba06b906b806b7,0x6ca06c906c906c806c806c706c706c706c606c506c406c406c306c306c206c1,0x6d206d106d006cf06cf044f044f044f06ce06ce06ce06cd06cd06cd06cc06cb,0x6da06d906d906d806d706d706d706d606d606d606d506d506d506d406d306d3,0x6e006e006df06df06df06de06dd06dd06dd06dc06dc06dc06db06da06da06da,0x6e806e806e706e606e506e506e406e306e306e206e206e106e106e106e006e0,0x6f406f306f306f206f106f106f006f006ef06ee06ed06ec06eb06ea06e906e9,0x700070006ff06fe06fd06fc06fb06fb06fa06f906f906f806f706f706f606f5,0x70c070c070b070b070a07090708070707060705070407040703070307020701,0x71a07190718071707160716071507140713071207110710070f070f070e070d,0x72507240724072307230722072207210720071f071f071e071d071c071c071b,0x72c072b03f703f703f7072a072a072a072a0729072807280727072707260725,0x73307330733073207320731073007300730072f072f072e072e072d072d072c,0x73b073b073b073a073907380738073807370736073507350735073407340734,0x747074607450745074407430742074207410740073f073f073e073d073d073c,0x7500750074f074f074e074e074d074d074c074b074b074a0749074807480747,0x75c075b075a075a075907580757075607550755075407540753075207520751,0x7680767076607650764076307620761076107610760075f075f075e075d075d,0x775077507740773077207710770076f076e076e076d076c076b076a07690769,0x57205710570056f056f056e056e056d056c056b056a07790778077707760776,0x3ad03ad03ad03ac03ab05770576057605760575057505750574057405730573,0x136013701370137013701370137013701370138013803ae03ae03ae03ae03ad,0x77e077d077c077c077c077b077a013601360136013601360136013601360136,0x789078807870786078507840784078307830783078207810780077f077f077e,0x799079807970796079507940793079207910790078f078e078d078c078b078a,0x7a907a807a707a607a507a407a307a207a107a0079f079e079d079c079b079a,0x7b007b007af01060106010701080109010907ae07ad07ad07ac07ab07ab07aa,0x7bc07bb07bb07ba07b907b907b807b807b707b607b507b407b307b307b207b1,0x7c807c707c607c507c407c307c307c207c107c007bf07bf07be07be07bd07bd,0x34a07d207d207d207d107d107d007cf07ce07cd07cc07cc07cb07ca07c907c8,0x7da07d907d907d807d807d807d707d607d607d507d507d507d407d307d3034a,0x7dd07dd07dd07dd07dd07dc07dc07dc07dc07db07db07db07db07db07da07da,0x7e507e407e307e307e207e107e107e007e007df07df07de07de07de07de07dd,0x7f007ef07ef07ee07ee07ed07ec07eb07ea07e907e907e807e807e707e607e5,0x7f407f300b700b700b800b800b900ba00bb00bc00bd00bd00bf07f207f107f0,0xa807f707f607f600ac00ac00ad00ae00af00af00b000b100b200b200b307f5,0x803080208010801080007ff07ff07fe07fd07fc07fb00a507fa07f900a707f8,0x80e080d080c080c080b080b080a080a08090808080708070806080508050804,0x8170817081608150815081408140813081208120811081108100810080f080f,0x81f081f081f081e081d081d081c081c081c081b081a081a02f002f008190818,0x826082608250824082408240823082308220822082208210821082108200820,0x82e082e082d082d082c082b082b082a08290829082908290828082708270827,0x838083708360836083508340833083308320832083208310830082f082f082f,0x8430843084208410840083f083e083e083d083d083c083b083a083908390838,0x84e084e084d084d084c084c084b084a08490848084708470846084508450844,0x85908580858085708560855085408530853085208510050085000530053084f,0x8650865086408640863086208610860085f085e085d085c085b085b085a085a,0x2a9065a02ab02ab02ab02ac02ac02ad02ae02ae065906590658065806570866,0x86a086a086908690868086808680868029d029d029d029d086708670867065b,0x86e086e086d086d086d086c086c086c086b086b086b086b086b086a086a086a,0x66606650665066406630663066206620662066106600660065f065f065e065e,0x26d026d026c026b026a026a0269026902680267026702660265026402630263,0x2780277027602760275027502740273027302720272027102700270026f026e,0x5700000282028202810280027f027f027e027d027d027c027b027a02790278]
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

def localPhase4 : Phase := ⟨73,36,576,32⟩
def refs4 : Array ℕ := #[0x86f066d066c066c066b066a066a066900510668066700540055005500560057,0x87c087b087a087a08790878087708760875087408730872087108710870086f,0x88508850884088308830882088208820881088108800880087f087f087e087d,0x88b088b088b088a088a088a0889088808880888088708870887088608860886,0x88d088d088d088d088d088d088d088d088d06820682068206820682088c088c,0x8920892089208910890088f088f088f088e088e088e088e088e088e088d088d,0x91089c089b089b089a089a0899089908980897089708960895089508940893,0x8a508a508a408a408a308a208a108a0089f089f089e089e089d009400930092,0x8b308b208b108b008af08ae08ad08ac08ab08aa08a908a908a808a708a708a6,0x8be08bd08bc08bb08ba08ba08b908b808b808b708b608b500ab00ab00aa08b4,0x8c908c808c808c708c708c608c508c508c408c408c308c208c208c108c008bf,0x8d208d108d108d008d008cf08cf08cf08ce08cd08cc08cc08cb08cb08ca08c9,0x8d908d908d808d708d708d608d608d608d508d508d508d408d408d408d308d3,0x8e008df08df08df08de08de08de08dd08dd08dd08dc08dc08dc08db08da08da,0x8e608e608e508e508e508e508e408e408e408e308e308e208e108e008e008e0,0x8ee08ee08ed08ec08eb08eb08ea08ea08ea08e908e908e808e808e808e708e6,0x8fa08f908f908f808f708f708f608f508f408f308f208f208f108f008ef08ef,0x905090509040903090209010900090008ff08fe08fe08fd08fc08fc08fb08fb,0x9100910090f090f090e090d090c090c090b090a090909090908090809070906,0x91d091c091b091a091909190918091709160915091409140913091309120911,0x928092709270926092609250925092409230922092209210920091f091f091e,0x930092f092e092e092e092d092d092d092d092c092b092b092a092a09290928,0x937093709370936093609350934093409340933093309320932093109310930,0x94009400940093f093e093d093d093d093c093b093a09390939093809380938,0x94c094b094a094a094909480947094709460945094409440943094209420941,0x9550955095409540953095309520952095109500950094f094e094d094d094c,0x960095f095e095e095d095d095c095b095a095a095909590958095709570956,0x768076707660765076407630762076107610761076009630963096209610961,0x565056505640563056207710770076f076e076e076d076c076b076a07690769,0x3a4096b096a0969096909680968096709660965096405690568056705660566,0x1340134013401330132096f096e096e096e096d096d096d096c096c03a503a5,0x972097109710971097109710971097109710970097001350135013501350134,0x976097509740974097409740973097209720972097209720972097209720972,0x9810980097f097e097d097c097c097b097b097b097a09790978097709770976,0x9910990098f098e098d098c098b098a09890988098709860985098409830982,0x9a109a0099f099e099d099c099b099a09990998099709960995099409930992,0x9ab09ab09aa09a909a909a809a709a709a709a609a509a509a409a309a309a2,0x9b609b509b509b409b309b309b209b209b109b009af09af09ae09ae09ad09ac,0x9c309c209c109c009bf09be09be09bd09bc09bb09ba09ba09b909b809b709b7,0xd209cd09cd09cd09cc09cb09ca09c909c809c809c709c709c609c509c409c3,0x9d309d309d309d209d209d209d109d009d009cf09cf09cf09ce09ce09ce00d2,0x9d709d709d709d709d709d609d609d609d609d509d509d409d409d409d309d3,0x9e009df09de09de09dd09dc09dc09db09db09da09da09d909d909d809d809d7,0x9eb09ea09ea09e909e909e809e709e609e509e409e409e309e309e209e109e0,0x9f609f509f409f409f309f309f209f109f009ef09ee09ee09ed09ed09ec09eb,0xa0009ff08b408b409fe09fe09fd09fc09fb09fb09fa09f909f809f809f709f7,0x8a50a0d0a0c0a0c0a0b0a0a0a0a0a090a080a070a060a050a040a030a020a01,0xa170a170a160a160a150a150a140a140a130a120a110a110a100a0f0a0f0a0e,0xa210a210a200a1f0a1f0a1e0a1e0a1d0a1c0a1c0a1b0a1a0a190a190a180a18,0xa2a0a2a0a2a0a290a280a280a270a260a260a250a240a240a230a230a220a22,0xa310a310a300a2f0a2f0a2f0a2e0a2e0a2d0a2d0a2d0a2c0a2c0a2c0a2b0a2b,0xa380a380a370a370a360a350a350a350a340a340a340a340a330a320a320a32,0xa420a410a400a400a3f0a3e0a3d0a3d0a3c0a3c0a3c0a3b0a3a0a390a390a39,0xa4d0a4d0a4c0a4b0a4a0a490a480a480a470a470a460a450a440a430a430a42,0x56005600570057005900590a550a540a530a520a510a510a500a4f0a4f0a4e,0x859085808580857085608550854085308530852085100500850005300530a56,0xa620a620a610a610a600a5f0a5e0a5d0a5c0a5b0a5a0a590a580a580a57085a,0x320a67003400340034003500350036003700370a660a660a650a650a640a63,0x86a086a086908690868086808680868029d029d029d029d0867086708670867,0x86e086e086d086d086d086c086c086c086b086b086b086b086b086a086a086a,0x66606650665066406630663066206620662066106600660065f065f065e065e,0x484026d026c026b026a026a0269026902680267026702660265026402630263,0xa710a700a6f0a6f0a6e0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a690a690a680485,0x570057005800580a7a0a790a780a780a770a760a760a750a740a730a720a71]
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

def localPhase5 : Phase := ⟨73,36,608,16⟩
def refs5 : Array ℕ := #[0x86f066d066c066c066b066a066a066900510668066700540055005500560057,0x87c087b087a087a08790878087708760875087408730872087108710870086f,0x885088508840a7c0a7c0a7b0a7b08820881088108800880087f087f087e087d,0xa7d088b088b088a088a088a0889088808880888088708870887088608860886,0x88d088d088d088d088d088d088d088d088d088d088d088d088d088d0a7e0a7e,0x89208920892089108900890089008900a7f0a7f0a7f0a7f0a7f088e088d088d,0x9100910a840a840a830a830a820a820a810a800a8008960895089508940893,0x80308030a8a0a8a0a890a880a870a860a850a850097089e089d009400930092,0xa8f0a8e00a807f80a8d07f907fa0a8c07fb07fc07fe08a908a808a708a70a8b,0xa970a960a950a940a930a930a920a910a910a9000ae08b500ab00ab00aa00aa,0x8c90a9e0a9e0a9d0a9d0a9c0a9b0a9b0a9a0a9a0a990a980a9808c108c008c0,0xaa70aa60aa60aa50aa50aa40aa40aa40aa30aa20aa10aa10aa00aa00a9f08c9,0xaae0aae0aad0aac0aac0aab0aab0aab0aaa0aaa0aaa0aa90aa90aa90aa80aa8,0xab60ab50ab50ab50ab40ab40ab40ab30ab30ab20ab10ab10ab10ab00aaf0aaf,0xabb08e70aba0aba0aba0aba0ab90ab90ab90ab80ab80ab80ab70ab60ab60ab6,0xac30ac30ac20ac10ac00abf0abe0abe0abe0abd0abd0abc0abc0abc0abb0abb,0xacf0ace0ace0acd0acc0acc0acb0acb0aca0ac90ac80ac70ac60ac50ac40ac4,0xadb0adb0ada0ad90ad80ad70ad60ad60ad50ad40ad40ad30ad20ad20ad10ad0,0xae00ae00adf0adf010f0ade010c010c010a0add01080108010701070adc0105,0xae9011f0ae80ae70ae60ae6011c0ae5011a0ae40ae30ae30ae20ae201150ae1,0xaf0078907890aef0aef0aee0aee0aed0aec0aeb0aeb01230aea012101210120,0xaf60af50af40af40af40af30af30af30af30af20af10af10785078507860af0,0xafb0afb0afb0afa0afa0afa0af90af90af90af80af80af70af70af60af60af6,0xb040b040b040b030b020b010b010b010b000aff0afe0afe0afe0afd0afd0afc,0xb100b0f0b0e0b0e0b0d0b0d0b0c0b0c0b0b0b0a0b090b080b070b060b060b05,0x95509550954095409530953095209520951095009500b130b120b110b110b10,0x75c075b075a075a0759095d095c095b095a095a095909590958095709570956,0x5570b190b180b170b160b150b14016d016d016d016e075f075f075e075d075d,0x39703970396039503940b210b200b1f0b1e0b1e0b1d0b1c0b1b0b1a05580558,0x12b0b290b280b270b270b260b260b250b240b230b22039b039a039903980398,0xb300b300b300b2f0b2e0b2e0b2d0b2c0b2c0b2b0b2b0b2b0b2a0b2a012c012c,0xb330b320b320b320b320b320b320b320b320b310b310b310b31097309730b30,0xb360b3501a101a101a101a10b340b330b330b330b330b330b330b330b330b33,0xb410b400b3f0b3e0b3d0b3c0b3c0b3b0b3b0b3b0b3a0b390b380b370b370b36,0xb510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b460b450b440b430b42,0xb610b600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b570b560b550b540b530b52,0xb690b690b680b670b6701ca01c901c901c90b660b650b650b640b630b630b62,0xb750b740b740b730b720b720b710b700b6f0b6e0b6d0b6d0b6c0b6c0b6b0b6a,0xb820b810b800b7f0b7e0b7d0b7d0b7c0b7b0b7a0b790b780b770b770b760b76,0xb8c0b8b0b8b0b8b0b8a0b8a0b890b880b870b870b860b860b850b840b830b82,0xb920b920b920b910b910b910b900b8f0b8f0b8e0b8e0b8e0b8d0b8d0b8d0b8c,0xb950b950b950b950b950b940b940b940b940b930b930b930b930b930b920b92,0xb9d0b9c0b9b0b9b0b9a0b990b990b980b980b970b970b960b960b960b960b95,0xba80ba70ba70ba60ba60ba50ba40ba30ba20ba10ba10ba00ba00b9f0b9e0b9d,0xbb3021e0bb20bb20bb10bb00baf0bae0bad0bac0bab0bab0baa0baa0ba90ba8,0x22b022a02290bb5022702270bb4022602250225022302220221022102200220,0xbbd0bbc0bbb0bbb0bba0bb90bb90bb80bb70bb604b1022f04b3022d022c04b5,0xbc70bc70bc60bc60bc50bc50bc40bc40bc30bc20bc10bc10bc00bbf0bbf0bbe,0xbd10bd10bd00bcf0bcf0bce0bce0bcd0bcc0bcb0bca0bca0bc90bc90bc80bc8,0xbd90bd90bd90bd80bd70bd70bd60bd60bd60bd50bd40bd40bd30bd30bd20bd2,0xbe10be10be00bdf0bdf0bdf0bde0bde0bdd0bdd0bdd0bdc0bdc0bdc0bdb0bda,0xbe80be80be70be70be60be50be50be50be40be40be40be40be30be20be20be2,0xbf30bf20bf10bf10bf00bef0bee0bee0bed0bed0bed0bec0beb0bea0bea0be9,0xbfe0bfe0bfd0bfc0bfb0bfa0bf90bf90bf80bf80bf70bf60bf50bf40bf40bf3,0x10001000000000c070c070c060c050c040c030c020c020c010c000c000bff,0xc140c130c130c120c110c100c0f0c0e0c0e0c0d0c0c0c0b0c0a0c090c090c08,0xc200c200c1f0c1f0c1e0c1d0c1c0c1b0c1a0c190c180c170c160c160c150c15,0xc2a0c290c280c280c280c270c270c260c250c250c240c240c230c230c220c21,0xc2e0c2e0c2d0c2d0c2c0c2c0c2c0c2c00260026002600260c2b0c2b0c2b0c2b,0x86e086e086d086d086d086c086c086c086b086b086b086b086b0c2e0c2e0c2e,0x66606650665066406630663066206620662066106600660065f065f065e065e,0x26d026d026c026b026a026a0269026902680267026702660265026402630263,0xa710277027602760275027502740273027302720272027102700270026f026e,0x570057005800580a7a0a790a780a780a770a760a760a750a740a730a720a71]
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

def localPhase6 : Phase := ⟨73,36,624,16⟩
def refs6 : Array ℕ := #[0x86f0c370c360c360c350c340c340c3302c80c320c310c300c2f0c2f084e084d,0xc3b0c3a0c390c390bc30c380bc108760875087408730872087108710870086f,0xc41088508840a7c0a7c0a7b0a7b0a7b0c400c400c3f0c3f0c3e0c3e0c3d0c3c,0xa7d0a7d0a7d0c460c460c460c450c440c440c440c430c430c430c420c420c42,0xc470c470c470c470c470c470c470c470c470c470c470c470c47088d0a7e0a7e,0xc4b0c4b0c4b0c4a0c490c490c490c490c480c480c480a7f0a7f0a7f0c470c47,0xc550c550c540c540c530c530c520c520c510c500c500c4f0c4e0c4e0c4d0c4c,0xc600c600c5f0c5f0c5e0c5d0c5c0c5b0c5a0c5a0c5900970c5800950c570c56,0xc6c0c6b0c6a0c690c680c670c660c650c640c630c6207fe07ff080008000c61,0xc770c760c750c740c730c730c720c710c710c700c6f0c6e0c6d00ac07f607f6,0xc820c810c810c800c800c7f0c7e0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c790c78,0xc8b0c8a0c8a0c890c890c880c880c880c870c860c850c850c840c840c830c82,0xc930c930c920c910c910c900c900c900c8f0c8e0c8e0c8d0c8d0c8d0c8c0c8c,0xc9a0c990c990c990c980c980c980c970c970c970c960c960c960c950c940c94,0xca00ca00c9f0c9f0c9f0c9e0c9d0c9d0c9d0c9c0c9c0c9c0c9b0c9a0c9a0c9a,0xca70ca70ca60ca50ca40ca40ca30ca30ca30ca20ca20ca10ca10ca10ca00ca0,0xcb40cb30cb30cb20cb10cb00caf0caf0cae0cad0cac0cac0cab0caa0ca90ca8,0xcbf0cbf0cbe0cbd0cbc0cbb0cba0cba0cb90cb80cb80cb70cb60cb60cb50cb5,0xccb0ccb0cca0cc90cc80cc70cc60cc60cc50cc40cc30cc30cc20cc20cc10cc0,0xcd80cd70cd60cd50cd40cd40cd30cd20cd10cd00ccf0ccf0cce0cce0ccd0ccc,0xce20ce10ce10ce00ce00cdf0cdf0cde0cdd0cdc0cdc0b220cdb0cda0cda0cd9,0xcea0ce90ce80ce80ce80ce70ce70ce70ce70ce60ce50ce50ce40ce40ce30ce2,0xcf10cf10cf10cf00cf00cef0cee0cee0cee0ced0ced0cec0cec0ceb0ceb0cea,0xcfa0cfa0cfa0cf90cf80cf70cf70cf70cf60cf50cf40cf30cf30cf20cf20cf2,0xb100b0f0b0e0b0e0b0d0b0d0b0c0b0c0b0b0b0a0b090b090cfd0cfc0cfc0cfb,0xd000d000cff0cff0cfe0953095209520951095009500b130b120b110b110b10,0xd070d060d050d0507580758075707560755075507540d040d030d020d020d01,0xd110d100d0f0d0e0d0d0d0c0d0b03d003d003d003d10d0a0d0a0d090d080d08,0xcd50d190d180d170d1603930392039103900390038f0d150d140d130d120d12,0xd220d210d200d1f0d1f0d1e0d1e012601250d1d0d1c0d1b0d1a0cd90cd70cd7,0xd2b0d2a0d2a0d290d280d280d270d270d270d260d260d260d250d240d230d23,0xd2d0d2d0d2d0d2d0d2d0d2d0d2d0b330b330d2c0d2c0d2c0d2c0d2c0d2c0d2b,0xd310d3004010401040104010d2f0d2e0d2e0d2e0d2e0d2d0d2d0d2d0d2d0d2d,0x51405140515051605170d360d360d350d350d350d340d340d330d320d320d31,0xd460d450d440d430d420d410d400d3f0d3e0d3d0d3c0d3b0d3a0d390d380d37,0xd560d550d540d530d520d510d500d4f0d4e0d4d0d4c0d4b0d4a0d490d480d47,0xd5e0d5e0d5d0d5c0d5c042b042a042904290d5b0d5a0d5a0d590d580d580d57,0xd6a0d690d690d680d670d670d660d660d650d640d630d620d610d610d600d5f,0xd760d750d740d730d720d710d710d700d6f0d6e0d6d0d6d0c800d6c0d6b0d6b,0xd810d800d800d7f0d7e0d7e0d7d0d7c0d7b0d7b0d7a0d7a0d790d780d770d76,0xd880d880d880d870d870d860d850d840d840d830d830d830d820d820d820d81,0xd8b0d8b0d8b0d8b0d8b0d8a0d8a0d8a0d8a0d890d890d890d890d890d880d88,0xd930d920d910d910d900d8f0d8f0d8e0d8e0d8d0d8d0d8c0d8c0d8c0d8c0d8b,0xd9e0d9d0d9d0d9c0d9c0d9b0d9a0d990d980d970d970d960d960d950d940d93,0xda80da70da60bb20bb10bb10da50da40da30da20da10da10da00da00d9f0d9e,0x22b022a02290229022802280daa047204710471046f046e046d046d0da90da9,0x4ab0db20db10db104ad04ae04ae04af0db004b00daf0dae0dad0dac0dab04b5,0xdb70db70db60db60db50db50db40db408790bc20bc10bc10bc00bbf0bbf0db3,0xbd10bd10bd00bcf0bcf0bce0bce0bcd0bcc0bcc0dba0dba0db90db90db80db8,0xdc20dc20dc20dc10dc00dc00dbf0dbf0dbf0dbe0dbd0dbd0dbc0dbc0dbb0bd2,0xbe10be10be00bdf0bdf0bdf0bde0bde0bdd0bdd0bdd0bdc0bdc0bdc0bdb0bdb,0xdc90dc90dc80dc80dc70dc60dc60dc60dc50dc50dc50dc50dc40dc30dc30be2,0xbf30bf20bf10bf10bf00bef0bee0bee0bed0bed0bed0bec0beb0bea0bea0bea,0xbfe0bfe0bfd0bfc0bfb0bfa0bf90bf90bf80bf80bf70bf60bf50bf40bf40bf3,0xdcb0dcb0dca00000c070c070c060c050c040c030c020c020c010c000c000bff,0xc140c130c130dd60dd50dd40dd30dd20dd20dd10dd00dcf0dce0dcd0dcd0dcc,0xc200c200c1f0c1f0c1e0c1d0c1c0c1b0c1a0c190c180c170c160c160c150c15,0xc2a0c290c280c280c280c270c270c260c250c250c240c240c230c230c220c21,0x86a086a086908690868086808680868029d029d029d029d08670c2b0c2b0c2b,0x86e086e086d086d086d086c086c086c086b086b086b086b086b086a086a086a,0x66606650665066406630663066206620662066106600660065f065f065e065e,0x484026d026c026b026a026a0269026902680267026702660265026402630263,0xa710a700a6f0a6f0a6e0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a690a690a680485,0x84d0057005800580a7a0a790a780a780a770a760a760a750a740a730a720a71]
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

def localPhase7 : Phase := ⟨73,36,640,16⟩
def refs7 : Array ℕ := #[0xddb0dda0dd90dd90dd80dd70dd70c3302c80c320c310c300c2f0c2f084e084d,0xde20c3a0c390c390bc30c380bc10bc00de10de00ddf0dde0ddd0ddd0ddc0ddb,0xc410c410dea0de90de90de80de80de80de70de70de60de60de50de50de40de3,0xdef0def0def0dee0dee0dee0ded0dec0dec0dec0deb0deb0deb0c420c420c42,0xdf10df10df10df10df10df10df10df10df10df10df10c470c470c470df00df0,0xdf50df50df50df40df30df30df30df30df20df20df20c480c480c480df10df1,0x30a030a0dfe0dfe0dfd0dfd0dfc0dfc0dfb0dfa0dfa0df90df80df80df70df6,0xe090e090e080e080e070e060e050e040e030e0303100c590e020e010e000dff,0xe120e110e100e0f0e0e0e0d05eb0e0c05ec05ed05ef05ef05f00e0b0e0b0e0a,0xe1c0e1b0e1a0e190e180e180e170e160e160e1503260e140324032403230e13,0xe240e230e230b770b770d6b0e220e220e210e210e200e1f0e1f0e1e0e1d0e1d,0xe2d0e2c0e2c0e2b0e2b0e2a0e2a0e2a0e290e280e270e270e260e260e250e24,0xe360e350e340e330e330e320e320e320e310e310e310e300e300e2f0e2e0e2e,0xe3e0e3d0e3d0e3d0e3c0e3b0e3b0e3a0e3a0e3a0e390e390e390e380e370e37,0xe440e440e430e430e430e430e420e420e420e410e410e400e3f0e3e0e3e0e3e,0xe4d0e4d0e4c0e4b0e4a0e490e480e480e480e470e470e460e460e460e450e44,0xe580e570e570e560e550e550e540e540e530e520e510e510e500e4f0e4e0e4e,0xe640e640e630e620e610e600e5f0e5f0e5e0e5d0e5d0e5c0e5b0e5b0e5a0e59,0xe690e690e680e6803880e670385038503830e6603810381038003800e65037e,0xe7203980e7103970e700e6f0d170e6e03930e6d0e6c0e6c0e6b0e6b038e0e6a,0xe7a058105810e790e790e780e780e770e760e750e750e740e73039a039a0399,0xe800e7f0e7e0e7e0e7e0e7d0e7d0e7d0e7d0e7c0e7b0e7b057d057d057e0e7a,0xe850e850e850e840e840e840e830e830e830e820e820e810e810e800e800e80,0xcfa0cfa0cfa0cf90cf80cf70cf70cf70cf60cf50cf40cf40cf40e860e860e86,0x94c094b094a094a09490b0d0b0c0b0c0b0b0b0a0b090b090cfd0cfc0cfc0cfb,0x7500e8c0e8b0e8b0e8a0e8a0e890e890e880e870e87094f094e094d094d094c,0x54e054d054c054c054b054b0e920e910e900e900e8f0e8f0e8e0e8d0e8d0751,0x3890e9a0e990e980e970e960e950e940e940e940e9303d203d20550054f054f,0x11e011e011d0ea40ea30ea20ea10ea00e9f0e9f0e9e0e9d0e9c0e9b038a038a,0xead0eac0eab0eaa0eaa0ea90ea90ea80ea70ea609210ea5091f0120011f011f,0x1a201a201a20eb40eb30eb30eb20eb10eb10eb00eb00eb00eaf0eaf0eae0eae,0xeb50d2e0d2e0d2e0d2e0d2e0d2e0d2e0d2e0d2f0d2f0b340b340b340b3401a2,0xeb90eb80eb70eb70eb704020eb60eb50eb50eb50eb50eb50eb50eb50eb50eb5,0xec30ec30ec20ec10ec00ebf0ebf0ebe0ebe0ebe0ebd0ebc0ebb0eba0eba0eb9,0xed30ed20ed10ed00ecf0ece0ecd0ecc0ecb0eca0ec90ec80ec70ec60ec50ec4,0xee30ee20ee10ee00edf0ede0edd0edc0edb0eda0ed90ed80ed70ed60ed50ed4,0xeee0eee0eed0eec0eec0eeb0eea0eea0eea0ee90ee80ee70ee60ee50ee50ee4,0xefa0ef90ef90ef80ef70ef70ef60ef60ef50ef40ef30ef30ef20ef10ef00eef,0xf040f030f020f010f000eff0eff0efe0efd0efc0efb0efb0a9d0a9d0a9c0a9c,0xf0f0f0e0f0e0f0e0f0d0f0c0f0b0f0a0f090f090f080f080f070f060f050f04,0xf150f150f150f140f140d870f130f120f120f110f110f110f100f100f100f0f,0xf180f180f180f180f180f170f170f170f170f160f160f160f160f160f150f15,0xf200f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1b0f1a0f1a0f190f190f190f190f18,0xf2a0f290f290d9c0d9c0f280f270f260f250f240f240f230f230f220f210f20,0xda80da70da60da60f320f320f310f300f2f0f2e0f2d0f2d0f2c0f2c0f2b0f2a,0x2ca063f02cd02cd02ce02ce0f3302d0063e063e063c063b063a063a06390da9,0x2be0f370f360f3602c002c102c102c20f3504b00daf0dae0dad0dac0dab0f34,0xdb70db70db60db60db50db50db40db408790f3a0877087708760f390f390f38,0xf410f410f400f3f0f3f0f3e0f3e047d047c047c0f3d0f3d0f3c0f3c0f3b0db8,0xdc20dc20dc20dc10dc00dc00dbf0dbf0dbf0dbe0dbd0dbd0dbc0dbc0dbb0dbb,0xf480f480f470f460f460f460f450f450f440f440f440f430f430f430f420bdb,0xdc90dc90dc80dc80dc70dc60dc60dc60dc50dc50dc50dc50dc40dc30dc30dc3,0xbf30bf20bf10bf10bf00bef0bee0bee0bed0bed0bed0bec0beb0bea0bea0bea,0xf4a0f4a0f490bfc0bfb0bfa0bf90bf90bf80bf80bf70bf60bf50bf40bf40bf3,0xdcb0dcb0dca0dca0f530f530f520f510f500f4f0f4e0f4e0f4d0f4c0f4c0f4b,0xc140c130c130dd60dd50dd40dd30dd20dd20dd10dd00dcf0dce0dcd0dcd0dcc,0xc200c200c1f0c1f0c1e0c1d0c1c0c1b0c1a0c190c180c170c160c160c150c15,0x320a67003400340034003500350036003700370a660a660a650c230c220c21,0x86a086a086908690868086808680868029d029d029d029d0867086708670867,0x86e086e086d086d086d086c086c086c086b086b086b086b086b086a086a086a,0x26106650665066406630663066206620662066106600660065f065f065e065e,0x4840484048304820481048104800480047f047e047e047d047c047b02620262,0xf540a700a6f0a6f0a6e0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a690a690a680485,0x84d084d0f5e0f5e0f5d0f5c0f5b0f5b0f5a0f590f590f580f570f560f550f54]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((576:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((512:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((544:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((624:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((624:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((608:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((608:ℝ)*(Real.pi/1024)) ((624:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((640:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
