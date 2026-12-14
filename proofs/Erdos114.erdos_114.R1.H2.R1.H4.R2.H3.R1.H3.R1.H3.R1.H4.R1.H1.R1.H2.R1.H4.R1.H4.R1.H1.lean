import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
  | 0 => #[0x3f1c00,0x401c00,0x110011401c01,0x2c002b411c02,0x350033411c03,0x3e003c421c03,0x450044421c04,0x540051431c05,0x5c0058431c06,0x61005d441c06,0x690064441c07,0x74006e451b08,0x800078461b09,0x87007d461b0a,0x8a0081471b0a,0x910087471b0b,0x9c008f481b0c,0x9f0092491b0c,0xa60097491b0d,0xb0009f4a1b0e,0xba00a64b1b0f,0xc300ad4c1b10,0xcd00b34d1b11,0xd600b94e1b12,0xd900bb4f1b12,0xdf00bf4f1b13,0xe800c4501b14,0xe900c3511a14,0xf000c6511a15,0xf200c8521a15,0xf900ca521a16,0x10200ce531a17,0x10400cf541a17,0x10a00d1541a18,0x10c00d3551a18,0x11500d5561a19,0x11700d6571a19,0x11e00d8571a1a,0x12000d9581a1a,0x12600da581a1b,0x12800db591a1b,0x12d00d659191c,0x12f00d75a191c,0x13500d85a191d,0x13700d85b191d,0x13900d85c191d,0x13f00d95c191e,0x14100d95d191e,0x14800d95d191f,0x14700d35e181f,0x14500d35d181f,0x14300cd5d171f,0x13c00cc5d171e,0x13b00cc5c171e,0x13900cc5b171e,0x13200cc5b171d,0x13100cc5a171d,0x12a00cc5a171c,0x12800cb59171c,0x12000ca58171b,0x11e00c458161b,0x11600c457161a,0x10d00c2561619,0x10b00c2551619]
  | 1 => #[0x10300c0541618,0xfb00be531617,0xf900bd521617,0xf200bb521616,0xea00b9511615,0xe600b3501515,0xdf00b1501514,0xdd00b04f1514,0xd400ac4e1513,0xce00aa4e1512,0xcc00a84d1512,0xc300a34c1511,0xba009e4b1510,0xb3009b4b150f,0xaf00964a140f,0xa6009049140e,0x9f008c49140d,0x96008548140c,0x92008247140c,0x8c007e47140b,0x81007646140a,0x76006d451409,0x6b0064441408,0x64005e441407,0x570053431306,0x4a0046421305,0x420040421304,0x320031411303,0x2a002a411302,0x10000f401301,0x401300,0x3f1300,0x3f1200,0x3e1201,0x3e1202,0x3e1203,0x3d1203,0x3d1204,0x3d1205,0x1700133d1206,0x1500113d1106,0x12000e3c1107,0x2900223c1108,0x37002f3c1109,0x4400393c110a,0x4f00433c110b,0x59004b3c110c,0x6300523c110d,0x6c00593c110e,0x73005c3c100f,0x8000663d1010,0x88006b3d1011,0x90006f3d1012,0x9400733e1012,0x9c00773e1013,0xa3007a3e1014,0xa100763e0f14,0xac007c3f0f15,0xb3007e3f0f16,0xbd0082400f17,0xc60086410f18,0xd00088420f19,0xcc0082420e19,0xd50084430e1a]
  | 2 => #[0xde0086440e1b,0xe60087450e1c,0xe80087460e1c,0xec0080470d1d,0xee0080480d1d,0xf60081490d1e,0xf800814a0d1e,0xfa00814b0d1e,0xfb00784b0c1f,0xfd007d4c0c1f,0xff00824d0c1f,0x10100874e0c1f,0xfd008c4f0b1f,0xff0090500b1f,0x1010095510b1f,0x1030099520b1f,0xf90099520a1e,0xfb009d530a1e,0xf6009d530a1d,0xf800a1540a1d,0xef00a154091c,0xeb00a154091b,0xe700a154091a,0xe200a1540919,0xdd00a1540819,0xdb009d530819,0xd7009d530818,0xd4009d530817,0xcd0099520816,0xc50099520715,0xbf0095510714,0xbb0095510713,0xb50090500712,0xae008c4f0711,0xa400874e0610,0xa100874e060f,0x9d00824d060f,0x9a00824d060e,0x93007d4c060d,0x8c00784b060c,0x8400724a060b,0x7e00724a050a,0x7a006c49050a,0x720066480509,0x6f0066480508,0x66005f470507,0x5e0058460506,0x580050450506,0x530050450405,0x490048440404,0x3e003e430403,0x350033420403,0x330033420402,0x240024410401,0x400400,0x3f0400,0x3e0300,0x3d0301,0x3c0302,0x3c0303,0x3b0303,0x3a0304,0x390205,0x380206]
  | 3 => #[0x370207,0x360208,0x350209,0x35020a,0x34020a,0x33020b,0x33010c,0x32010c,0x31010d,0x31010e,0x30010f,0x2f0110,0x2e0111,0x2e0011,0x2d0012,0x2d0013,0x2c0014,0x2b0015,0x2b0016,0x2b0017,0x2a0017,0x2a0018,0x2a0019,0x29001a,0x29001b,0x29001c,0x2a001c,0x2a001d,0x2a001e,0x2b001e,0x2c001f,0x2d001f,0x2e001f,0x2f001f,0x2f011f,0x30011f,0x31011f,0x1b000132011f,0x27000333011f,0x4a000d33021e,0x50000f34021e,0x55001035021e,0x56001136021d,0x5b001237021d,0x60001338021d,0x6f001d38031c,0x73001e39031c,0x73001f3a031b,0x74001f3b031a,0x80002a3b041a,0x80002a3c0419,0x84002b3d0419,0x80002b3d0418,0x84002b3e0418,0x7f002b3e0417,0x84002c3f0417,0x7f002c3f0416,0x8200353f0515,0x870036400515,0x820036400514,0x810036410513,0x7c0036410512,0x7c0040410611,0x800040420611]
  | 4 => #[0x7b0040420610,0x76004042060f,0x71004042060e,0x6b004042060d,0x66003f42060c,0x69004742070c,0x63004642070b,0x5e004542070a,0x580043420709,0x520041420708,0x4d003f420707,0x47003d420706,0x42003c420805,0x34002f410804,0x2d002b410803,0x280026410802,0xd000d400801,0x400800,0x3f0900,0x3e0901,0x3e0902,0x3d0903,0x3c0903,0x3c0904,0x3b0a05,0x3b0a06,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x360a0b,0x350b0c,0x340b0d,0x330b0e,0x330b0f,0x320b0f,0x310b10,0x300b11,0x2f0c12,0x2e0c12,0x2d0c13,0x23000d2d0c14,0x2c0c14,0x1b00082b0c15,0x3300172a0d16,0x3c001d290d17,0x2f0014280d17,0x440022280d18,0x3a001a270d18,0x4c0026270d19,0x43001f260d19,0x380018250d19,0x4b0024250d1a,0x4b0025240e1a,0x5b0030240e1b,0x53002a230e1b,0x630034230e1c,0x5c002f220e1c,0x6a0038220e1d,0x630033210e1d,0x6b003a210f1d,0x780042210f1e,0x72003e200f1e]
  | 5 => #[0x7f0045200f1f,0x85004c20101f,0x8b005220111f,0x7f004a20111e,0x84004e21111e,0x77004621111d,0x7d004c21121d,0x82005022121d,0x75004722121c,0x7b004c23121c,0x73004824121b,0x6c004325121a,0x72004826121a,0x690044261319,0x6f0049271319,0x680044281318,0x6e004a291318,0x600040291317,0x6700452a1317,0x6000412b1316,0x5000352b1315,0x58003c2c1315,0x55003b2d1414,0x4d00362e1413,0x4500302f1412,0x4e0038301412,0x3d002a301411,0x470033311411,0x40002e321410,0x2b001d32140f,0x38002933140f,0x30002334140e,0x2c002035150d,0x4000035150c,0x24001a36150c,0x1b001337150b,0x37150a,0x11000a38150a,0x391509,0x391508,0x3a1507,0x3a1506,0x3b1606,0x3c1605,0x3c1604,0x3d1603,0x3e1602,0x3e1601,0x3f1600,0x401600,0x100010401601,0x1d001c401702,0x330032411703,0x3c003a411704,0x440041411705,0x4d0049411706,0x53004f421706,0x5b0056421707,0x63005c421708,0x6b0063421709,0x73006942170a,0x7b006f42170b,0x82007542170c,0x83007642180c]
  | 6 => #[0x87007941180d,0x8f007e41180e,0x97008441180f,0x9f0089411810,0xa7008e411811,0xa4008c401811,0xac0091401812,0xb000923f1813,0xb800973f1814,0xb9009a3f1914,0xbe009c3e1915,0xc2009d3d1916,0xcb00a23d1917,0xd000a43c1918,0xd500a63b1919,0xd100a33a1919,0xda00a83a191a,0xd700a539191a,0xdf00a939191b,0xdc00a738191b,0xe400ac371a1c,0xe100aa361a1c,0xea00ae361a1d,0xe700ac351a1d,0xe400aa341a1d,0xed00ae341a1e,0xea00ac331a1e,0xe700aa321a1e,0xe400a7311a1e,0xed00ac311a1f,0xea00aa301a1f,0xea00ab2f1b1f,0xe700a92e1b1f,0xe400a72d1b1f,0xe100a42c1b1f,0xdd00a22b1b1f,0xda009f2a1b1f,0xd000992a1b1e,0xcd0096291b1e,0xc50094291c1d,0xc20091281c1d,0xb70089281c1c,0xab0082281c1b,0xa0007a281c1a,0x990075291c19,0x8c006c291c18,0x7f0062291c17,0x8500672a1c17,0x77005c2a1c16,0x6900512a1c15,0x6f00572b1c15,0x61004a2b1c14,0x6700512c1c14,0x5800442c1c13,0x4900372c1d12,0x51003f2d1d12,0x3e002e2d1d11,0x4800372e1d11,0x3d002f2f1d10,0x2200172f1d0f,0x320025301d0f,0x70001301d0e,0x311d0d,0x321d0c]
  | 7 => #[0x331d0b,0x341d0a,0x351d0a,0x351d09,0x361d08,0x371d07,0x381d06,0x391d05,0x3a1d04,0x3b1d03,0x3c1d03,0x3c1d02,0x3d1d01,0x3e1d00,0x3f1d00,0x401d00,0x240024411d01,0x370036421d02,0x3e003d421d03,0x460045431d03,0x530051441d04,0x60005d451d05,0x670063451d06,0x6c0068461e06,0x770073471e07,0x7e0078471e08,0x890082481e09,0x94008b491e0a,0x9e00944a1e0b,0xa8009c4b1e0c,0xb200a34c1e0d,0xb900a84c1e0e,0xc200b04d1e0f,0xcc00b64e1e10,0xd300bb4e1e11,0xd500bd4f1e11,0xdc00c14f1e12,0xde00c3501e12,0xe500c7501e13,0xec00cb501e14,0xee00cd511e14,0xf500d0511e15,0xff00d5521e16,0x10600d9521e17,0x10d00dc521e18,0x11400df521e19,0x11600e0531e19,0x11d00e3531e1a,0x12400e5531e1b,0x12c00e7531e1c,0x12a00e6521e1c,0x13100e8521e1d,0x13700e9511e1e,0x13500e8501e1e,0x13d00ea501e1f,0x13b00e94f1e1f,0x13900e84e1e1f,0x13800e74d1e1f,0x13600e64c1e1f,0x13400e54b1e1f,0x13200e44a1e1f,0x13000e3491e1f,0x12800e0491e1e,0x12700df481e1e]
  | 8 => #[0x12500de471e1e,0x11b00da461e1d,0x11700d5451d1d,0x10d00d0441d1c,0x10b00cf431d1c,0x10300cb431d1b,0x10000ca421d1b,0xf800c6421d1a,0xf600c4411d1a,0xee00c0411d19,0xec00be401d19,0xe100b73f1d18,0xd800b23f1d17,0xd500b03e1d17,0xcd00ab3e1d16,0xc400a53e1d15,0xc100a23d1d15,0xb8009c3d1d14,0xb000973d1d13,0xa3008d3c1d12,0x9a00863c1d11,0x91007f3c1d10,0x8200733b1d0f,0x78006b3b1d0e,0x6e00623b1d0d,0x6300593b1d0c,0x58004f3b1d0b,0x4b00443b1d0a,0x4600403c1c09,0x3800333c1c08,0x2700233c1c07,0xa00073c1c06,0x700053d1c05,0x3d1c04,0x3d1c03,0x3e1c03,0x3e1c02,0x3e1c01,0x6d0069451c07,0x95008a481b0b,0xa9009a4a1b0d,0xbd00a94c1b0f,0xcf00b54e1b11,0xe200c1501b13,0xeb00c6511b14,0xfb00cc531a16,0x10e00d4561a18,0x12f00cc59171d,0x12700cb58171c,0x11e00ca57171b,0x11c00c457161b,0x11400c356161a,0x10900c1541619,0x10100bf531618,0xf000ba511616,0xe700b7501615,0xdb00ae4e1514,0xc900a64c1512,0xc000a14b1511,0xb7009b4a1510,0xb000984a150f,0xac009349140f,0x9c008948140d,0x88007a46140b]
  | 9 => #[0x7d007245140a,0x1c001b401302,0x3f1201,0x3e1204,0x2800233d1107,0x36002f3d1108,0x4200393d1109,0x4d00423d110a,0x57004a3d110b,0x6000513d110c,0x6900583d110d,0x72005e3d110e,0x7800613d100f,0x7d00663e100f,0x85006a3e1010,0x8d006f3e1011,0x9900763f1012,0xa0007a3f1013,0xa7007d3f1014,0xa9007c400f14,0xaf007e400f15,0xb20080410f15,0xb90082410f16,0xc00084410f17,0xc20086420f17,0xc90087420f18,0xcc0088430f18,0xd2008a430f19,0xd10084440e19,0xda0086450e1a,0xe20087460e1b,0xea0088470e1c,0xed0088480e1c,0xf10081490d1d,0xf300814a0d1d,0xfc00814c0d1e,0xfe00824d0d1e,0x103008c4f0c1f,0x1040090500c1f,0x105009d530b1f,0xfd00a1540a1e,0xfa00a5550a1d,0xf100a555091c,0xed00a555091b,0xe900a555091a,0xe500a5550919,0xda00a1540818,0xd600a1540817,0xd0009d530816,0xc7009d530715,0xc10099520714,0xb80095510712,0xb10090500711,0xa7008c4f0610,0x8f007d4c060c,0x32010d,0x2f0111,0x2e0012,0x2d0014,0x2c0015,0x2c0016,0x2b0018,0x2b0019,0x2b001a]
  | 10 => #[0x2b001b,0x2b001c,0x2b001d,0x2c001d,0x2c001e,0x2d001e,0x30001f,0x31001f,0x30000434011f,0x37000635011f,0x5b001136021e,0x5f001237021e,0x65001439021d,0x6900153a021d,0x78001f3a031c,0x7c00203b031c,0x7c00203c031b,0x7c00213d031a,0x88002b3d041a,0x88002b3e0419,0x8c002c3f0419,0x88002c3f0418,0x88002c400417,0x87002c410416,0x8a0036410515,0x890036420514,0x850036420513,0x800036420512,0x840040430611,0x7f0040430610,0x7a004043060f,0x75004043060e,0x70004043060d,0x6b004043060c,0x6e004943070c,0x68004843070b,0x63004843070a,0x5e0047430709,0x580045430708,0x530044430707,0x3d0038420804,0x3e0900,0x3d0902,0x380a08,0x360a0a,0x340b0c,0x330b0d,0x310b0f,0x300b10,0x2f0b11,0x2d0c12,0x2b0c14,0x2a0c15,0x23000d290d16,0x42001e240d1a,0x7d004a22111d,0x80005024121c,0x79004d25121b,0x75004e281319,0x6d004b2b1317,0x5f00422d1315,0x5c00422e1414,0x55003d2f1413,0x50003b321411]
  | 11 => #[0x490037331410,0x43003234140f,0x3c002e35140e,0x33002837150c,0x28001f39150a,0x3a1508,0x3b1506,0x280027401703,0x550050411707,0x5e0057411708,0x66005e411709,0x6e006541170a,0x76006b41170b,0x7e007141170c,0x7f007241180c,0x8c007b40180e,0x94008140180f,0x9c0086401810,0xa000883f1811,0xa8008d3f1812,0xac008f3e1813,0xb400943e1814,0xb200933d1914,0xba00983d1915,0xb700953c1915,0xbf009a3c1916,0xc7009f3c1917,0xc4009c3b1917,0xcc00a13b1918,0xc9009e3a1918,0xce00a0391919,0xd300a238191a,0xd000a037191a,0xd900a437191b,0xd600a236191b,0xde00a8351a1c,0xdb00a5341a1c,0xe100a7331a1d,0xde00a5321a1d,0xe100a5301a1e,0xdd00a32f1a1e,0xe700a72f1a1f,0xe400a52e1a1f,0xd7009c291b1f,0xc90094281b1e,0xc60091271b1e,0xbe008d271c1d,0xb30086271c1c,0xa7007e271c1b,0x9c0076271c1a,0x8f006d271c19,0x940071281c19,0x870068281c18,0x720057291c16,0x50003c2b1c13,0x3100242e1d10,0xa500994a1e0c,0xaf00a14b1e0d,0xbf00ad4c1e0f,0xc900b44d1e10,0xe300c54f1e13,0xf300cf501e15,0xfc00d4511e16,0x10400d7511e17]
  | 12 => #[0x10b00da511e18,0x11200dd511e19,0x11b00e1521e1a,0x11900e0511e1a,0x12100e2511e1b,0x12800e5511e1c,0x13000e7511e1d,0x12e00e6501e1d,0x13400e74f1e1e,0x12f00e2481e1f,0x12d00e1471e1f,0x12300dd461e1e,0x12100db451e1e,0x11700d7441e1d,0x11300d2431d1d,0x10800cd421d1c,0x10600cc411d1c,0xfe00c8411d1b,0xfc00c6401d1b,0xf400c2401d1a,0xf100c03f1d1a,0xe900bc3f1d19,0xe600b93e1d19,0xde00b53e1d18,0xda00b23d1d18,0xd200ad3d1d17,0xc600a53c1d16,0xbe009f3c1d15,0xb500993c1d14,0xb100963b1d14,0xa8008f3b1d13,0x9f00893b1d12,0x9600823b1d11,0x8700763a1d10,0x7d006e3a1d0f,0x7300653a1d0e,0x68005c3a1d0d,0x5c00523a1d0c,0x3c00363b1c09,0x2b00263b1c08,0x10000d3b1c07,0x3c1c05,0x3f1b00,0x401b00,0x110011401b01,0x2c002b411b02,0x340033411b03,0x3d003c421a03,0x450043421a04,0x530050431a05,0x5b0057431a06,0x60005c441a06,0x680063441a07,0x74006d451a08,0x7b0073451a09,0x86007d461a0a,0x8a0080471a0a,0x910085471a0b,0x9b008e481a0c,0xa50096491a0d,0xaf009d4a1a0e,0xb500a04a190f,0xb800a34b190f,0xc100a94c1910]
  | 13 => #[0xc800ad4c1911,0xca00af4d1911,0xd400b54e1912,0xdd00ba4f1913,0xe600bf501914,0xee00c3511915,0xf700c7521916,0x10000ca531917,0x10700c9541818,0x10f00cc551819,0x11100cd561819,0x11a00ce57181a,0x12200d058181b,0x12b00d159181c,0x14100cc5c171f,0x14000c65d161f,0x13e00c65c161f,0x13600c65b161e,0x13400bf5b151e,0x13200bf5a151e,0x12c00bf5a151d,0x12a00bf59151d,0x12200be58151c,0x11d00b757141c,0x11700b757141b,0x11500b756141b,0x10f00b756141a,0x10d00b655141a,0x10700b6551419,0x10500b6541419,0xfd00b5531418,0xfb00b4521418,0xf500b3521417,0xf000ad511317,0xea00ac511316,0xe200aa501315,0xe000a94f1315,0xda00a84f1314,0xd700a64e1314,0xd100a54e1313,0xc900a14d1312,0xc6009f4c1312,0xc0009d4c1311,0xbb00984b1211,0xb300934a1210,0xac00904a120f,0xa9008e49120f,0xa0008848120e,0x9a008548120d,0x90007e47120c,0x86007746120b,0x7f007146110a,0x7a006e45110a,0x740069451109,0x690060441108,0x5d0056431107,0x560051431106,0x490045421105,0x42003f421104,0x310030411103,0x1b001a401002,0xf000f401001,0x401000,0x3f1000]
  | 14 => #[0x3e1001,0x3e1002,0x3e1003,0x3d0f03,0x3d0f04,0x3d0f05,0xf000b3d0f06,0x900043c0f07,0x24001d3c0f08,0x34002b3c0f09,0x4000353c0f0a,0x3e00333c0e0a,0x49003b3c0e0b,0x5300433c0e0c,0x5d004a3c0e0d,0x6600503c0e0e,0x6e00563c0e0f,0x74005b3d0e0f,0x7c005f3d0e10,0x8100603d0d11,0x8800633d0d12,0x8d00673e0d12,0x94006a3e0d13,0x9b006d3e0d14,0xa600713f0d15,0xa9006d3f0c16,0xb30071400c17,0xbc0073410c18,0xc30074410c19,0xc50075420c19,0xc1006d420b19,0xc9006e430b1a,0xd2006f440b1b,0xd9006f450b1c,0xdc006f460b1c,0xe1006f460b1d,0xde0067470a1d,0xe00067480a1d,0xe7006c490a1e,0xe900724a0a1e,0xeb00784b0a1e,0xf000784b0a1f,0xec007d4c091f,0xee00824d091f,0xf000874e091f,0xf1008c4f091f,0xea008c4f081f,0xec009050081f,0xee009551081f,0xf0009952081f,0xe5009952071e,0xe6009d53071e,0xe3009d53071d,0xd8009d53061c,0xda00a154061c,0xd700a154061b,0xd5009d53061b,0xd2009d53061a,0xcf009d530619,0xc7009d530519,0xc4009d530518,0xbf0099520517,0xbd0099520516,0xb20099520415]
  | 15 => #[0xb00095510415,0xad0095510414,0xa90090500413,0xa60090500412,0xa3008c4f0412,0xa1008c4f0411,0x9e00874e0411,0x9500874e0310,0x8f00824d030f,0x8a007d4c030e,0x87007d4c030d,0x8100784b030c,0x7b00784b020c,0x7600724a020b,0x70006c49020a,0x690066480209,0x62005f470208,0x60005f470207,0x580058460206,0x520050450206,0x500050450105,0x480048440104,0x3e003e430103,0x330033420103,0x330033420102,0x240024410101,0x400100,0x3f0100,0x3f0000,0x3e0000,0x3d0001,0x3c0002,0x3c0003,0x3b0003,0x3a0004,0x390005,0x380006,0x370007,0x360008,0x350009,0x35000a,0x34000a,0x33000b,0x32000c,0x31000d,0x30000e,0x30000f,0x2f000f,0x2f0010,0x2c0013,0x2b0014,0x2a0016,0x290019,0x29011a,0x29011b,0x29011c,0x29011d,0x2a021d,0x2a021e,0x2b021e,0x2c021f,0x39000a2c031f,0x42000d2d031f,0x49000f2e031f]
  | 16 => #[0x64001c2f041f,0x69001e30041f,0x6e002031041f,0x73002232041f,0x77002333041f,0x7f002c33051e,0x83002d34051e,0x87002f35051e,0x86002f36051d,0x8a003137051d,0x94003a37061d,0x98003b38061d,0x92003b38061c,0x96003c39061c,0x94003c3a061b,0x93003d3b061a,0x9a00463b071a,0x9900463c0719,0x9c00473d0719,0x9700473d0718,0x9b00483e0718,0x9500483e0717,0x9900493f0717,0x9400483f0716,0x9300503f0815,0x980052400815,0x920051400814,0x900052410813,0x8a0051410812,0x8b0059420911,0x860058420910,0x80005742090f,0x7a005642090e,0x74005442090d,0x6e005242090c,0x700057420a0c,0x6a0054420a0b,0x630051420a0a,0x5d004e420a09,0x57004b420a08,0x510047420a07,0x4a0043420a06,0x450040420b05,0x360033410b04,0x2f002d410b03,0x280027410b02,0xe000e400b01,0x400b00,0x3f0b00,0x3e0c00,0x3e0c01,0x3d0c02,0x3d0c03,0x3c0c03,0x3c0c04,0x3b0c05,0x3a0d06,0x390d07,0x380d08,0x380d09,0x370d0a,0x360d0a,0x350d0b,0x350d0c]
  | 17 => #[0x340e0c,0x330e0d,0x320e0e,0x320e0f,0x310e0f,0x300e10,0x2f0e11,0x2e0e12,0x2d0f12,0xa00012c0f13,0x3000192c0f14,0x20000d2b0f14,0x2d00152a0f15,0x38001c290f16,0x410023280f17,0x36001a270f17,0x51002e271018,0x480027261018,0x590033261019,0x51002d251019,0x5a003224101a,0x62003723101b,0x76004723111c,0x70004222111c,0x85005020121e,0x91005820121f,0x96005d20131f,0x8a005520131e,0x8f005b20141e,0x94005f21141e,0x87005621141d,0x8c005b22141d,0x7f005222141c,0x85005623141c,0x78004d23141b,0x81005724151b,0x74004d24151a,0x7a005225151a,0x72004d261519,0x780052271519,0x70004e281518,0x690049291517,0x6f004e2a1517,0x6500482a1616,0x5d00422b1615,0x6400482c1615,0x55003c2c1614,0x5c00432d1614,0x54003e2e1613,0x4d00382f1612,0x450032301611,0x4e003a311611,0x460035321610,0x33002532160f,0x42003333170f,0x3a002d34170e,0x24001934170d,0x17000e35170c,0x2b002136170c,0x23001a37170b,0x37170a,0x1a001338170a,0x10000a391709,0x391708]
  | 18 => #[0x3a1707,0x3a1706,0x3b1706,0x3c1705,0x3c1804,0x3d1803,0x3e1802,0x3e1801,0x3f1800,0x401800,0x100010401801,0x1d001c401802,0x280027401803,0x340033411903,0x3c003a411904,0x450042411905,0x4e004a411906,0x570052411907,0x5f0059411908,0x680060411909,0x70006741190a,0x78006d41190b,0x80007441190c,0x88007a41190d,0x8d007c40190e,0x960084401a0f,0x9e008a401a10,0xa2008c3f1a11,0xab00923f1a12,0xaf00943e1a13,0xb700993e1a14,0xb400963d1a14,0xbc009b3d1a15,0xc1009d3c1a16,0xc900a23c1a17,0xc6009f3b1a17,0xd000a73b1b18,0xcd00a43a1b18,0xd600a93a1b19,0xd200a7391b19,0xcf00a4381b19,0xd800a9381b1a,0xd500a6371b1a,0xde00ab371b1b,0xdb00a9361b1b,0xe300ae361b1c,0xe000ab351b1c,0xe600ad341b1d,0xe300ab331b1d,0xe000a9321b1d,0xe900ae321b1e,0xe600ab311b1e,0xe600ac301c1e,0xe300aa2f1c1e,0xed00af2f1c1f,0xea00ad2e1c1f,0xe600aa2d1c1f,0xe300a82c1c1f,0xe000a52b1c1f,0xdd00a32a1c1f,0xda00a0291c1f,0xd7009e281c1f,0xcc0097281c1e,0xc90094271c1e]
  | 19 => #[0xc10091271d1d,0xb6008a271d1c,0xaa0082271d1b,0x9e0079271d1a,0x920070271d19,0x8a006b281d18,0x7d0060281d17,0x820065291d17,0x74005a291d16,0x66004e291d15,0x6c00542a1d15,0x5c00472a1d14,0x63004d2b1d14,0x53003f2b1d13,0x341e0a,0x351e0a,0x351e09,0x361e08,0x371e07,0x381e06,0x391e05,0x3a1e04,0x3b1e03,0x3c1e03,0x3c1e02,0x3d1e01,0x3e1e00,0x3f1e00,0x401e00,0x240024411e01,0x370036421e02,0x3e003d421e03,0x460045431e03,0x540052441e04,0x5b0058441e05,0x670064451e06,0x73006e461e07,0x900087481e0a,0xd900bf4e1e12,0xea00c94f1e14,0xfa00d2501e16,0x13000e24e1d1e,0x13700e44e1d1f,0x13500e34d1d1f,0x13400e24c1d1f,0x13200e14b1d1f,0x13000e04a1d1f,0x12e00df491d1f,0x12c00de481d1f,0x12a00dd471d1f,0x12200da471d1e,0x12100d9461d1e,0x11f00d8451d1e,0x11500d3441d1d,0xdc00b23e1c18,0xd900af3d1c18,0xd000aa3d1c17,0xc400a23c1c16,0xbc009d3c1c15,0xb300973c1c14,0xaf00943b1c14,0xa6008d3b1c13,0x9d00873b1c12,0x9400803b1c11]
  | 20 => #[0x8600743a1c10,0x7c006c3a1c0f,0x7100643a1c0e,0x67005a3a1c0d,0x5b00513a1c0c,0x57004d3b1c0b,0x4a00423b1c0a,0x3b00343b1b09,0x2a00253b1b08,0xd00093b1b07,0x400023c1b06,0x3c1b05,0x3d1b04,0x3d1b03,0x3e1b02,0x3e1b01,0x3f1900,0x401900,0x110010401901,0x2b002b411902,0x3d003c421903,0x450043421904,0x530050431905,0x5a0056431906,0x60005c441906,0x670062441907,0x72006c451808,0x790071451809,0x84007b46180a,0x88007e47180a,0x8f008347180b,0x99008b48180c,0xa3009349180d,0xad009a4a180e,0xb4009e4a180f,0xb700a14b180f,0xc000a74c1810,0xc500a84c1711,0xc800aa4d1711,0xd100b04e1712,0xda00b44f1713,0xe300b8501714,0xeb00bc511715,0xf400c0521716,0xfc00c2531717,0x10500c5541718,0x12600c559161c,0x12e00c55a161d,0x12d00bf5b151d,0x13500bf5c151e,0x13b00bf5c151f,0x13a00c25d141f,0x13900bf5c141f,0x13500bf5c131f,0x12e00bc5b131e,0x12c00b85a131e,0x12600b85a131d,0x12400b559131d,0x12100b559121d,0x11a00b158121c,0x11800ad57121c,0x11200ad57121b,0x11000a956121b,0x10a00a956121a]
  | 21 => #[0x10800a955121a,0x10200a9551219,0xfe00a1541119,0xf600a1531118,0xf400a1521118,0xee00a1521117,0xec00a0511117,0xe600a0511116,0xde009f501115,0xdc009e4f1115,0xd6009d4f1114,0xd3009c4e1114,0xcc00964e1013,0xc300944d1012,0xc100934c1012,0xbb00914c1011,0xb800904b1011,0xaf008c4a1010,0xaa008a4a100f,0xa6008849100f,0x9d008348100e,0x96007d480f0d,0x8c0078470f0c,0x830071460f0b,0x7d006e460f0a,0x78006a450f0a,0x720066450f09,0x67005e440f08,0x5b0054430f07,0x54004e430e06,0x470043420e05,0x40003d420e04,0x30002e410e03,0x1a0019400e02,0xf000e400e01,0x400e00,0x3f0d00,0x3e0d01,0x3e0d02,0x3e0d03,0x3d0d03,0x3d0d04,0x3d0d05,0x3d0c06,0x3c0c07,0x1c00143c0c08,0x2d00233c0c09,0x39002d3c0c0a,0x4200333c0b0b,0x4c003a3c0b0c,0x5500403c0b0d,0x5e00463c0b0e,0x66004a3c0b0f,0x6c004f3d0b0f,0x7400533d0b10,0x7b00573d0b11,0x7800523d0a11,0x7f00543d0a12,0x8400583e0a12,0x8b005a3e0a13,0x91005c3e0a14,0x9c005f3f0a15,0xa200603f0a16,0xa7005b400917]
  | 22 => #[0xb0005c410918,0xb5005c410919,0xb8005d420919,0xc0005d43091a,0xbb005443081a,0xc2005444081b,0xc9005445081c,0xcb005846081c,0xd0005846081d,0xcb005f47071d,0xcd006648071d,0xd3006c49071e,0xd500724a071e,0xd700784b071e,0xdb00784b071f,0xd4007d4c061f,0xd600824d061f,0xd700874e061f,0xd9008c4f061f,0xce008c4f051f,0xd0009050051f,0xd1009551051f,0xd3009952051f,0xc2009952041e,0xc4009d53041e,0xc2009d53041d,0xae009d53031c,0xaf00a154031c,0xaf00a154031b,0xae009d53031b,0xad009d53031a,0x9d009d53021a,0x9d009d530219,0x9d009d530218,0x990099520217,0x990099520216,0x990099520115,0x950095510115,0x950095510114,0x900090500113,0x900090500112,0x8c008c4f0112,0x8c008c4f0111,0x8700874e0011,0x8700874e0010,0x8200824d000f,0x7d007d4c000e,0x7d007d4c000d,0x7800784b000c,0x7200724a000b,0x6c006c49000a,0x660066480009,0x5f005f470008,0x5f005f470007,0x580058460006,0x500050450006,0x500050450005,0x480048440004,0x3e003e430003,0x330033420003,0x330033420002,0x240024410001,0x400000,0x30010e]
  | 23 => #[0x2f010f,0x2e0211,0x2d0212,0x2c0213,0x2c0214,0x2b0214,0x2b0215,0x2a0216,0x2a0317,0x2a0318,0x290319,0x290419,0x29041a,0x29041b,0x29041c,0x12000129041d,0x4000102a051d,0x4c00152a051e,0x5300182b051e,0x6200222b061e,0x7000282c061f,0x75002b2d061f,0x7a002d2e061f,0x8900382f071f,0x8d003a30071f,0x92003c31071f,0x96003e32071f,0x9a003f33071f,0x9b004633081e,0x9f004834081e,0xa3004a35081e,0xa0004a36081d,0xa4004c37081d,0xab005437091d,0xae005538091d,0xa8005438091c,0xac005639091c,0xa900563a091b,0xa700563b091a,0xac005e3b0a1a,0xa9005f3c0a19,0xad00603d0a19,0xa7005f3d0a18,0xaa00613e0a18,0xa400603e0a17,0xa800613f0a17,0x9f00663f0b15,0xa30068400b15,0x9d0066400b14,0x9a0067410b13,0x940065410b12,0x910066420b11,0x8d0069420c10,0x870067420c0f,0x810064420c0e,0x7a0061420c0d,0x74005e420c0c,0x6f005d420d0b,0x680059420d0a,0x610055420d09,0x5a0050420d08,0x54004c420d07,0x4d0047420d06,0x460042420d05]
  | 24 => #[0x380035410e04,0x290028410e02,0x3f0e00,0x3e0e00,0x3e0f01,0x3d0f02,0x3c0f03,0x3c0f04,0x3b0f05,0x3a0f06,0x390f07,0x381008,0x381009,0x37100a,0x36100a,0x35100b,0x35100c,0x34100c,0x33100d,0x32100e,0x18000c32110f,0x31110f,0x70001301110,0x1d000e2f1111,0x2a00172e1112,0x1500082d1112,0x2600132c1113,0x3e00252c1114,0x32001b2b1114,0x3c00232a1115,0x4200282a1215,0x4b002f291216,0x540034281217,0x4c002d271217,0x5c003a271218,0x550033261218,0x64003f261219,0x5d0039251219,0x6b004324131a,0x73004823131b,0x80005123131c,0x7b004d22131c,0x87005522131d,0x82005121131d,0x9b006220141f,0x9f006720151f,0xa4006c20161f,0x98006520161e,0x9c006821161e,0x90006021161d,0x95006422161d,0x88005c22161c,0x91006423171c,0x84005b23171b,0x89006024171b,0x7c005624171a,0x82005b25171a,0x7a0056261719,0x7f005b271719,0x780056281718,0x700051291717,0x7600562a1717,0x68004b2a1716,0x6000462b1715]
  | 25 => #[0x6a00502c1815,0x5c00442c1814,0x63004a2d1814,0x5b00452e1813,0x53003f2f1812,0x4b0039301811,0x530041311811,0x4c003b321810,0x3a002c32180f,0x45003633180f,0x3d003034180e,0x2b002034190d,0x20001735190c,0x30002636190c,0x28002037190b,0x37190a,0x20001938190a,0x180012391909,0x391908,0x3a1907,0x3a1906,0x3b1906,0x3c1905,0x3c1904,0x3d1903,0x3e1a02,0x3e1a01,0x3f1a00,0x401a00,0x110010401a01,0x1d001d401a02,0x290028401a03,0x340033411a03,0x3d003b411a04,0x460043411a05,0x4e004b411a06,0x570052411a07,0x60005b411b08,0x690062411b09,0x720069411b0a,0x7a0070411b0b,0x820076411b0c,0x8b007d411b0d,0x8f0080401b0e,0x970086401b0f,0xa0008c401b10,0xa4008e3f1b11,0xac00943f1b12,0xb100963e1b13,0xb9009b3e1b14,0xb7009a3d1c14,0xbf00a03d1c15,0xcd00a83c1c17,0xca00a53b1c17,0xd200aa3b1c18,0xcf00a73a1c18,0xd800ac3a1c19,0xd500aa391c19,0xd100a7381c19,0xda00ac381c1a,0xd700a9371c1a,0xe000ae371c1b,0xdd00ac361c1b,0xe600b1361c1c]
  | 26 => #[0xe300ae351c1c,0xe900b1341c1d,0xe600af331c1d,0xe300ac321c1d,0xec00b1321c1e,0xe900af311c1e,0xe900b0301d1e,0xe600ad2f1d1e,0xef00b32f1d1f,0xec00b02e1d1f,0xe900ae2d1d1f,0xe600ab2c1d1f,0xe300a92b1d1f,0xe000a62a1d1f,0xdd00a4291d1f,0xda00a1281d1f,0xcf009b281d1e,0xcc0098271d1e,0x950073271e19,0x8d006e281e18,0x800063281e17,0x850068291e17,0x77005d291e16,0x680051291e15,0x6f00572a1e15,0x5f004a2a1e14,0x6600502b1e14,0x5600422b1e13,0x4b003a2c1e12,0x4100312d1e11,0x4a003a2e1e11,0x3500272e1e10,0x27001b2f1e0f,0x350029301e0f,0x120009301e0e,0x311e0d,0x321e0c,0x331e0b,0xf200cc501d15,0xf900d0501d16,0x10200d4511d17,0x10900d7511d18,0x11000da511d19,0x11800dd511d1a,0x11f00df511d1b,0x12600e1511d1c,0x12e00e3511d1d,0x12c00e2501d1d,0x13300e4501d1e,0x13100e34f1d1e,0x12c00db491c1f,0x12a00da481c1f,0x12800d9471c1f,0x12000d6471c1e,0x11e00d5461c1e,0x11c00d4451c1e,0x11200d0441c1d,0x11000ce431c1d,0x10600ca421c1c,0x10400c8411c1c,0xfc00c5411c1b,0xfa00c3401c1b,0xf200bf401c1a,0xef00bd3f1c1a]
  | 27 => #[0xe700b93f1c19,0xe400b63e1c19,0xda00af3e1b18,0xd700ad3d1b18,0xce00a83d1b17,0xc300a03c1b16,0xba009a3c1b15,0xb200953c1b14,0xae00913b1b14,0xa5008b3b1b13,0x9c00853b1b12,0x93007e3b1b11,0x8400723a1b10,0x7a006a3a1b0f,0x7000623a1b0e,0x6400573a1a0d,0x58004e3a1a0c,0x54004b3b1a0b,0x4800403b1a0a,0x3a00333b1a09,0x2800233b1a08,0x900053b1a07,0x3c1a06,0x3c1a05,0x3d1a04,0x3d1a03,0x3e1902,0x3e1901,0x3f1700,0x401700,0x100010401701,0x2b002a411702,0x3d003b421703,0x440042421704,0x52004f431705,0x590055431706,0x5f005b441706,0x660061441707,0x72006b451708,0x790070451709,0x83007846160a,0x87007c47160a,0x8d008147160b,0x98008948160c,0xa1009049160d,0xab00974a160e,0xb2009a4a160f,0xb4009d4b160f,0xbe00a34c1610,0xc400a64c1611,0xc700a84d1611,0xd700ae4f1513,0xe800b4511515,0xf000b7521516,0xf900b9531517,0xff00b5541418,0x10900b7561419,0x11100b757141a,0x11900b758141b,0x12100b859141c,0x11e00b559131c,0x12800bc5b131d,0x12f00bf5c131e,0x13200bf5c121f]
  | 28 => #[0x13400c25d121f,0x13000c25d111f,0x12f00bf5c111f,0x12700bc5b111e,0x12200b85a101e,0x11d00b85a101d,0x11b00b559101d,0x11400b158101c,0x11200ad57101c,0x10c00ad57101b,0x10700a9560f1b,0x10200a9560f1a,0x10000a5550f1a,0xfa00a5550f19,0xf800a1540f19,0xf1009d530f18,0xef0099520f18,0xe90099520f17,0xe40095510e17,0xdf0095510e16,0xd70090500e15,0xd5008c4f0e15,0xd0008c4f0e14,0xcd00894e0e14,0xc800894e0e13,0xc000884d0e12,0xbd00874c0e12,0xb500804c0d11,0xb2007f4b0d11,0xaa007e4a0d10,0xa5007d4a0d0f,0xa1007b490d0f,0x990078480d0e,0x930076480d0d,0x8a0072470d0c,0x7f0069460c0b,0x790067460c0a,0x750063450c0a,0x6f0060450c09,0x640059440c08,0x590050430c07,0x53004c430c06,0x52004b430b06,0x3f003b420b04,0x190018400b02,0x3f0a00,0x3e0a01,0x3e0a02,0x3e0a03,0x3d0a03,0x3d0a04,0x3d0a05,0x3d0a06,0x3d0906,0x3c0907,0xb00053c0908,0x2300183c0909,0x3100233c090a,0x3c002b3c090b,0x4600323c090c,0x42002e3c080c,0x4c00333c080d,0x5400383c080e,0x5c003c3c080f]
  | 29 => #[0x6300413d080f,0x6a00443d0810,0x7100463d0811,0x6c003f3d0711,0x7300413d0712,0x7800443e0712,0x7e00453e0713,0x8400463e0714,0x8e00483f0715,0x970040400617,0x9f0040410618,0xa40040410619,0xa60040420619,0xae004043061a,0xa6003e43051a,0xac004844051b,0xb2005045051c,0xb4005846051c,0xb8005846051d,0xae005f47041d,0xb0006648041d,0xb4006c49041e,0xb600724a041e,0xb800784b041e,0xba00784b041f,0xaa007d4c031f,0xab00824d031f,0xac00874e031f,0x90008c4f021f,0x90009050021f,0x95009551021f,0x99009952021f,0x99009952011e,0x9d009d53011e,0x9d009d53011d,0x9d009d53001d,0x9d009d53001c,0xa100a154001c,0xa100a154001b,0x9d009d53001b,0x9d009d53001a,0x9d009d530019,0x9d009d530018,0x990099520017,0x990099520016,0x990099520015,0x950095510015,0x950095510014,0x900090500013,0x900090500012,0x8c008c4f0012,0x8c008c4f0011,0x3f0200,0x3e0200,0x3d0201,0x3c0202,0x3c0203,0x3b0203,0x3a0204,0x380306,0x370307,0x360308,0x350309,0x35030a]
  | 30 => #[0x34030a,0x33040b,0x32040c,0x31040d,0x30040e,0x30040f,0x2f040f,0x2f0410,0x2e0411,0x2e0511,0x2d0512,0x2c0513,0x2c0514,0x2b0514,0x2b0515,0x2b0615,0x2a0616,0x2a0617,0x2a0618,0x290619,0x290719,0x2a000a29071a,0x3d001329071b,0x4b001a29071c,0x57002029071d,0x69002c2a081d,0x7200302a081e,0x7800332b081e,0x80003c2b091e,0x8e00422c091f,0x9200442d091f,0x9600462e091f,0xa200502f0a1f,0xa50052300a1f,0xa90054310a1f,0xad0056320a1f,0xb10058330a1f,0xb0005e330b1e,0xb3005f340b1e,0xb70061350b1e,0xb30061360b1d,0xb70063370b1d,0xba0065380b1d,0xb8006a380c1c,0xbc006c390c1c,0xb8006c3a0c1b,0xb5006c3b0c1a,0xb600733c0d19,0xb900753d0d19,0xb300733d0d18,0xb600753e0d18,0xb000733e0d17,0xb300753f0d17,0xad00733f0d16,0xad0079400e15,0xa60077400e14,0xa20077410e13,0x9c0074410e12,0x990074420e11,0x920071420e10,0x8d0072420f0f,0x86006e420f0e,0x7f006a420f0d,0x790066420f0c]
  | 31 => #[0x720062420f0b,0x6b005d420f0a,0x65005a421009,0x5d0055421008,0x56004f421007,0x4f004a421006,0x480044421005,0x390036411004,0x31002f411003,0x2a0029411102,0xf000f401101,0x401100,0x3f1100,0x3e1100,0x3e1101,0x3d1102,0x3d1103,0x3c1103,0x3c1104,0x3b1205,0x3a1206,0x391207,0x381208,0x381209,0x37120a,0x36120a,0x35120b,0x35130c,0x34130c,0x33130d,0x32130e,0x26001832130f,0xc000431130f,0x1f0011301310,0x2c001a2f1311,0x3600222e1312,0x2f001c2d1412,0x3a00242c1413,0x4d00342c1414,0x43002c2b1414,0x4d00322a1415,0x550039291416,0x5e003e281417,0x560038271417,0x660044271418,0x5f003e261418,0x6c0048251519,0x7c005223151b,0x89005b23151c,0x84005722151c,0xa8007120171f,0x9c006920171e,0xa0006e20181e,0xa4007121181e,0x98006921181d,0x9d006d22181d,0x90006422181c,0x95006823181c,0x88006023181b,0x91006824191b,0x84005e24191a,0x89006325191a,0x81005e261919,0x860062271919]
  | 32 => #[0x7e005d281918,0x770058291917,0x7c005d2a1917,0x6f00532a1916,0x67004d2b1915,0x6d00532c1915,0x5f00472c1914,0x65004e2d1914,0x61004b2e1a13,0x5900452f1a12,0x51003f301a11,0x580047311a11,0x510041321a10,0x400032321a0f,0x4a003b331a0f,0x420035341a0e,0x2e0023341a0d,0x24001b351a0c,0x330029361a0c,0x2b0023371a0b,0x371a0a,0x23001c381a0a,0x1e0018391b09,0x391b08,0x3a1b07,0x3a1b06,0x3b1b06,0x3c1b04,0x1e001d401b02,0x290028401b03,0x3d003c411c04,0x460044411c05,0x4f004c411c06,0x580054411c07,0x61005b411c08,0x6a0063411c09,0x72006a411c0a,0x7b0071411c0b,0x830078411c0c,0x8c007e411c0d,0x900081401c0e,0x990087401c0f,0xa1008e401c10,0xa500903f1c11,0xad00963f1c12,0xb200983e1c13,0xbb009e3e1c14,0xcf00aa3c1d17,0xcb00a73b1d17,0xd400ad3b1d18,0xd100aa3a1d18,0xda00af3a1d19,0xd700ac391d19,0xd300aa381d19,0xdc00af381d1a,0xd900ac371d1a,0xe200b2371d1b,0xdf00af361d1b,0xe800b4361d1c,0xe500b2351d1c,0xeb00b4341d1d,0xe800b2331d1d,0xe500af321d1d,0xef00b5321d1e]
  | 33 => #[0xec00b2311d1e,0xe600ac2b1e1f,0xe300aa2a1e1f,0xe000a7291e1f,0xdc00a5281e1f,0xd2009e281e1e,0xce009b271e1e,0xc30094271e1d,0xb8008d271e1c,0xad0085271e1b,0xa1007c271e1a,0x5a0058441d05,0x6c0068461d06,0x73006e461d07,0x7e0078471d08,0x890081481d09,0x8f0087481d0a,0x93008a491d0a,0x9d00934a1d0b,0xa400984a1d0c,0xa7009b4b1d0c,0xae009f4b1d0d,0xb800a74c1d0e,0xbf00ac4c1d0f,0xc100ae4d1d0f,0xc800b24d1d10,0xd200b94e1d11,0xd800bd4e1d12,0xdb00bf4f1d12,0xe200c34f1d13,0xe900c74f1d14,0xeb00c9501d14,0x11d00db511c1b,0x12400dd511c1c,0x12c00df511c1d,0x12a00de501c1d,0x13100e0501c1e,0x12f00df4f1c1e,0x12d00de4e1c1e,0x13500e04e1c1f,0x13300df4d1c1f,0x13100de4c1c1f,0x13000dd4b1c1f,0x12e00dc4a1c1f,0x12900d7491b1f,0x12800d6481b1f,0x12600d5471b1f,0x11e00d2471b1e,0x11c00d1461b1e,0x11a00d0451b1e,0x11000cc441b1d,0x10e00cb431b1d,0x10400c6421b1c,0x10200c5411b1c,0xfa00c1411b1b,0xf600bc401a1b,0xee00b9401a1a,0xeb00b73f1a1a,0xe300b33f1a19,0xe000b03e1a19,0xd800ac3e1a18,0xd500aa3d1a18,0xcd00a53d1a17,0xb800983c1a15]
  | 34 => #[0xb000923c1a14,0xac008f3b1a14,0xa200873b1913,0x9900803b1912,0x90007a3b1911,0x81006e3a1910,0x7700673a190f,0x6d005e3a190e,0x6200563a190d,0x57004c3a190c,0x5300493b190b,0x46003e3b190a,0x3700303b1809,0x2500203b1808,0x3b1807,0x3c1806,0x3c1805,0x3d1804,0x4d004b431c04,0x790072461b08,0x8e0085481b0a,0xa300954a1b0c,0xb300a24b1b0e,0xc600af4d1b10,0xdb00bd501b12,0xec00c5521a14,0xf400c9531a15,0xfd00cd541a16,0x10600d1551a17,0x11900d7581a19,0x12100da591a1a,0x12a00db5a1a1b,0x13000d85b191c,0x14400d35c181f,0x13700cc5a171e,0x12500ca57171c,0x11a00c456161b,0x11200c255161a,0x10700c0531619,0xff00be521618,0xf600bc511617,0xee00b9501616,0xe500b64f1615,0xe300b24f1515,0xd200aa4d1513,0xbd009f4a1511,0xad009549150f,0xa9009148140f,0xa2008d48140e,0x99008647140d,0x8f007f46140c,0x720069441409,0x5f0059431407,0x51004c421306,0x3a0038411304,0x1a00173e1205,0x2b00263e1206,0x2900253e1106,0x3600303e1107,0x41003a3e1108,0x4b00423e1109,0x55004a3e110a,0x5e00513e110b,0x6700573e110c]
  | 35 => #[0x6f005d3e110d,0x7700633e110e,0x83006a3f100f,0x8a006e3f1010,0x9100733f1011,0x9d007a401012,0xa4007d401013,0xae0082411014,0xac007e410f14,0xb50082420f15,0xbc0084420f16,0xc50087430f17,0xce008a440f18,0xd7008c450f19,0xd40085450e19,0xd60086460e19,0xdc0086460e1a,0xdf0087470e1a,0xe50087470e1b,0xe70088480e1b,0xef0088490e1c,0xf500814b0d1d,0xf700814c0d1d,0x10000874e0d1e,0x1060095510c1f,0x1080099520c1f,0x10700a1540b1f,0x10800a5550b1f,0xfe00a5550a1e,0x10000a9560a1e,0xfc00a9560a1d,0xf200a956091c,0xef00a956091b,0xeb00a956091a,0xe000a5550819,0xdc00a5550818,0xd200a1540816,0x360209,0x34020b,0x31010f,0x300110,0x2f0011,0x2f0012,0x2e0013,0x2e0014,0x2d0015,0x2d0016,0x2c0017,0x2c0018,0x2c0019,0x2c001a,0x2c001b,0x2c001c,0x2d001c,0x2d001d,0x2e001e,0x2f001e,0x32001f,0x33001f,0x3e000736011f,0x43000837011f,0x64001338021e,0x68001439021e,0x6d00153b021d]
  | 36 => #[0x8000203c031c,0x8300213d031c,0x8300213e031b,0x8000213e031a,0x90002c3f041a,0x90002c400419,0x8f002c410418,0x8b002c410417,0x8e0033420417,0x8a0033420416,0x8e0036420515,0x91003e430515,0x8d003e430514,0x88003e430513,0x84003e430512,0x870048440512,0x880048440611,0x830048440610,0x7e004844060f,0x79004844060e,0x74004844060d,0x70004844060c,0x72004a44070c,0x6d004a44070b,0x68004a44070a,0x4e0042430706,0x380035420803,0x3b0904,0x390a06,0x370a09,0x350a0b,0x320b0e,0x2e0b11,0x2c0c13,0x290c15,0x1f0009270d17,0x2d0011260d18,0x87005423121d,0x85005525121c,0x7f005126121b,0x78004d27121a,0x7b0053291319,0x74004f2a1318,0x7300502c1317,0x6600472c1316,0x6600482e1315,0x6300482f1414,0x5d0044301413,0x560040311412,0x580043331411,0x4c003b35140f,0x39002c36150d,0x2d002438150b,0x23001c3a1509,0x3b1507,0x3c1606,0x3d1604,0x3e1603,0x320030401704,0x69006040170a,0x72006740170b,0x7a006d40170c,0x7b006e40180c,0x83007540180d]
  | 37 => #[0x8700763f180e,0x8f007c3f180f,0x9700823f1810,0x9b00843e1811,0xa4008a3e1812,0x9f00863d1812,0xa8008b3d1813,0xac008d3c1814,0xae00903c1914,0xb300923b1915,0xbb00973b1916,0xc000993a1917,0xc6009c391918,0xc20099381918,0xcb009e381919,0xc7009b371919,0xcd009d36191a,0xd2009f35191b,0xd800a3331a1c,0xda00a3311a1d,0xd700a0301a1d,0xda00a02e1a1e,0xe100a32d1a1f,0xde00a02c1a1f,0xd4009a281b1f,0xd00097271b1f,0xc2008e261b1e,0xba008a261c1d,0xaf0083261c1c,0xa3007b261c1b,0x970072261c1a,0x820063271c18,0x7a005d281c17,0x63004b291c15,0x5900442a1c14,0xd000b84d1e11,0xf100cd4f1e15,0x10100d5501e17,0x10900d9501e18,0x11000dc501e19,0x11700df501e1a,0x11f00e1501e1b,0x12600e4501e1c,0x12c00e54f1e1d,0x13200e64e1e1e,0x13000e54d1e1e,0x12b00e0461e1f,0x11f00da441e1e,0x11d00d9431e1e,0x11300d4421e1d,0x10f00cf411d1d,0x10400ca401d1c,0x10200c83f1d1c,0xf900c43f1d1b,0xf700c23e1d1b,0xee00be3e1d1a,0xe300b73d1d19,0xd700af3c1d18,0xc300a23b1d16,0xba009c3b1d15,0xb600993a1d15,0xad00923a1d14,0xa4008c3a1d13,0x9b00853a1d12]
  | 38 => #[0x8c0079391d11,0x820071391d10,0x780069391d0f,0x6d0060391d0e,0x610056391d0d,0x5000473a1d0b,0x42003b3a1d0a,0x30002a3a1c09,0x3b1c06,0x3c1c04,0x3e1c00,0x240024411c01,0x660063451c06,0x84007c471b09,0x98008d491b0b,0xac009d4b1b0d,0xbf00ab4d1b0f,0xc900b24e1b10,0xd200b84f1b11,0xe400c3511b13,0xed00c8521b14,0xf700cb541a15,0x13f00cc5b171f,0x12d00cb58171d,0x12300ca56171c,0x11c00c956171b,0x11800c355161b,0x11000c254161a,0x10500bf521619,0xfd00bd511618,0xf400bb501617,0xec00b74f1616,0xe100b04e1515,0xd800ad4d1514,0xcf00a84c1513,0xc600a44b1512,0xb40099491510,0xaa009348150f,0x9f008a47140e,0x84007745140b,0x79006e44140a,0x66005f431408,0x42003f411305,0x260025401303,0x3f1202,0x6d005d3f110c,0x7500633f110d,0x7d00683f110e,0x87006e40100f,0x8f0072401010,0x960076401011,0x990079411011,0xa0007c411012,0xaa0082421013,0xb10084421014,0xb20082430f14,0xb80084430f15,0xc10087440f16,0xc80088440f17,0xca008a450f17,0xd1008b450f18,0xd3008c460f18,0xd9008d460f19,0xd90087470e19]
  | 39 => #[0xe10088480e1a,0xe90088490e1b,0xeb00894a0e1b,0xf100894a0e1c,0xf300894b0e1c,0xf900824d0d1d,0x102008c4f0d1e,0x1040090500d1e,0x10a009d530c1f,0x10a00a9560b1f,0x10200ad570a1e,0xfe00ad570a1d,0xf400ad57091c,0xf000ad57091b,0xed00ad57091a,0xe700a9560919,0xe200a9560819,0xd800a5550817,0xca00a1540715,0xc4009d530714,0xbe0099520713,0x9600824d060d,0x8800784b060b,0x390206,0x370208,0x34010c,0x32010e,0x310110,0x300111,0x300011,0x2f0013,0x2e0015,0x2e0016,0x2e0017,0x2d0017,0x2d0018,0x2d0019,0x2d001a,0x2d001b,0x2e001c,0x2e001d,0x2f001d,0x30001e,0x31001e,0x34001f,0x35001f,0x48000938011f,0x4c000939011f,0x6c00153a021e,0x7000153b021e,0x7000163c021d,0x7400163d021d,0x7700163e021d,0x8700213e031c,0x8a00213f031c,0x8700213f031b,0x8a002140031b,0x87002140031a,0x96002c41041a,0x93002c410419,0x960033420419,0x920033420418,0x95003e430418,0x91003e430417]
  | 40 => #[0x900048440416,0x940048440515,0x900048440514,0x8c0048440513,0x8b0050450512,0x8b0050450611,0x870050450610,0x82005045060f,0x7d005045060e,0x79005045060d,0x74005045060c,0x77005045070c,0x630049440709,0x5e0049440708,0x3a0a05,0x380a07,0x350a0a,0x330b0c,0x320b0d,0x300b0f,0x2f0b10,0x2c0c12,0x2a0c14,0x280d16,0x89005222111e,0x82004f23111d,0x8c005824121d,0x8a005926121c,0x84005527121b,0x7d005228121a,0x8000572a1319,0x7a00542b1318,0x7900552d1317,0x6d004c2d1316,0x6c004e2f1315,0x6a004e301414,0x64004a311413,0x5d0047321412,0x52003f341410,0x46003736140e,0x44003637150d,0x3e003338150c,0x3a003039150b,0x36002d3a150a,0x1f00193b1508,0x3c1506,0x3d1605,0x3f1601,0x3c0039401705,0x460042401706,0x4f004a401707,0x580052401708,0x610059401709,0x6c00613f170b,0x7500683f170c,0x7600693f180c,0x7e00703f180d,0x8a00783e180f,0x93007e3e1810,0x9700803d1811,0x9b00823c1812,0xa400883c1813,0xa8008a3b1814,0xa600893a1914]
  | 41 => #[0xaf008f3a1915,0xb40091391916,0xbd0096391917,0xb90093381917,0xbf0096371918,0xc40098361919,0xc00095351919,0xca009a35191a,0xc6009834191a,0xcc009a33191b,0xd400a0321a1c,0xd1009d311a1c,0xd4009d2f1a1d,0xd7009e2d1a1e,0xd4009b2c1a1e,0xda009e2b1a1f,0xcd0094261b1f,0xbe008b251b1e,0xb60087251c1d,0xab007f251c1c,0x9f0077251c1b,0x92006e251c1a,0x8a0068261c19,0x740058271c17,0x6c0051281c16,0x9b0090491e0b,0xb600a64b1e0e,0xc600b24c1e10,0xd700bd4d1e12,0xe100c34e1e13,0xe800c74e1e14,0xf800d04f1e16,0xff00d44f1e17,0x10700d74f1e18,0x10e00da4f1e19,0x11500dd4f1e1a,0x11d00e04f1e1b,0x12200e14e1e1c,0x12a00e44e1e1d,0x12800e34d1e1d,0x12e00e44c1e1e,0x12c00e34b1e1e,0x12900de451e1f,0x12700dd441e1f,0x11b00d7421e1e,0x11900d6411e1e,0x10f00d1401e1d,0x10a00cc3f1d1d,0xff00c63e1d1c,0xf400c03d1d1b,0xe800b93c1d1a,0xe000b43c1d19,0xdd00b23b1d19,0xc800a43a1d17,0xbc009b391d16,0xb30095391d15,0xa9008f391d14,0xa00088391d13,0x92007c381d12,0x880075381d11,0x7d006c381d10,0x720063381d0f,0x670059381d0e,0x55004b391d0c]
  | 42 => #[0x47003f391d0b,0x370030391d0a,0x1800133a1c08,0x3a1c07,0x3c1c03,0x3d1c02,0x4c004a431a04,0x6c0067451a07,0x780072461a08,0x7f0077461a09,0x8e0084481a0a,0x940089481a0b,0x9e0091491a0c,0xa800994a1a0d,0xb200a04b1a0e,0xbb00a54c190f,0xc400ab4d1910,0xcd00b14e1911,0xd600b74f1912,0xdf00bc501913,0xe800c0511914,0xf100c5521915,0xf300c6531915,0xf900c8531916,0x10200cc541917,0x10900ca551818,0x11300cd571819,0x11c00cf58181a,0x12400d059181b,0x12c00d15a181c,0x13d00c65b161f,0x13500c65a161e,0x13000bf59151e,0x12800be58151d,0x12600be57151d,0x12000be57151c,0x11e00be56151c,0x11b00b756141c,0x11300b755141b,0x10b00b654141a,0x10300b5531419,0x10100b4521419,0xf900b3511418,0xf000b1501417,0xec00ab4f1317,0xe600aa4f1316,0xdd00a84e1315,0xd500a54d1314,0xd200a34c1314,0xcc00a14c1313,0xc3009d4b1312,0xba00994a1311,0xb60093491211,0xb00091491210,0xa6008b48120f,0x9d008647120e,0x96008247120d,0x8c007b46120c,0x89007845120c,0x82007345120b,0x76006944110a,0x6f0065441109,0x64005b431108,0x50004b421106]
  | 43 => #[0x41003d411105,0x390037411104,0x250024401103,0x3f1001,0x3e0f03,0x3e0f04,0x1600123e0f05,0x2700223e0f06,0x33002d3e0f07,0x33002b3d0f08,0x48003f3e0f09,0x5200463e0f0a,0x5000443e0e0a,0x59004a3e0e0b,0x6100503e0e0c,0x6a00563e0e0d,0x72005b3e0e0e,0x79005f3e0e0f,0x7f00643f0e0f,0x8600683f0e10,0x8b00673f0d11,0x96006d400d12,0x9d0070400d13,0xa60074410d14,0xb00077420d15,0xb30072420c16,0xbc0074430c17,0xc40076440c18,0xcd0077450c19,0xcb006f460b19,0xd1006f460b1a,0xd3006f470b1a,0xd9006f470b1b,0xdb0070480b1b,0xe00070480b1c,0xe20070490b1c,0xea00724a0b1d,0xe700784b0a1d,0xed007d4c0a1e,0xef00824d0a1e,0xf100874e0a1e,0xf8008c4f0a1f,0xf3009050091f,0xf5009551091f,0xf7009952091f,0xf2009d53081f,0xf300a154081f,0xea00a555071e,0xe700a555071d,0xe800a956071d,0xdd00a956061c,0xdb00a555061c,0xda00a956061b,0xd900a555061b,0xd600a555061a,0xd300a5550619,0xcb00a5550519,0xc600a1540518,0xc400a1540517,0xc2009d530517,0xbf009d530516,0xb4009d530415,0xb00099520414,0xab0095510413]
  | 44 => #[0xa90095510412,0xa40090500411,0x9200874e030f,0x8d00824d030e,0x34000b,0x33000c,0x32000d,0x31000e,0x31000f,0x300010,0x2c011a,0x2c011b,0x2c011c,0x2d011d,0x2d021d,0x2d021e,0x1900012e021e,0x2800042f021e,0x3300062f021f,0x56001430031f,0x5c001631031f,0x62001732031f,0x7c002534041f,0x80002635041f,0x84002736041f,0x88002837041f,0x8f003137051e,0x93003238051e,0x97003339051e,0x9500343a051d,0xa3003e3b061d,0xa6003f3c061d,0xa1003f3c061c,0xa5003f3d061c,0xa300403e061b,0xa200403f061a,0xa900493f071a,0xa400493f0719,0xa8004a400719,0xa5004a410718,0xa0004a410717,0xa3004a420717,0x9e004a420716,0x9e0053420815,0xa10053430815,0x9c0053430814,0x960053430813,0x910053430812,0x940054440812,0x92005c440911,0x8d005b440910,0x87005b44090f,0x82005a44090e,0x7c005944090d,0x77005844090c,0x79005d440a0c,0x73005b440a0b,0x6d0059440a0a,0x630053430a09,0x5d0050430a08,0x57004c430a07,0x510049430a06,0x390037420b03,0x3b0c04]
  | 45 => #[0x3a0c05,0x390d06,0x380d07,0x370d08,0x370d09,0x350d0a,0x340d0b,0x340d0c,0x330e0c,0x320e0d,0x310e0e,0x300e0f,0x2f0e10,0x2e0e11,0x2d0e11,0x2d0e12,0x2c0f12,0x2b0f13,0x2a0f14,0x1b0009290f15,0x2a0012280f16,0x91005e23141d,0x8a005b24141c,0x82005625141b,0x87005b25151b,0x7f005726151a,0x84005b27151a,0x7d0057281519,0x83005c291519,0x760053291518,0x7c00582a1518,0x7500532b1517,0x7100532c1616,0x6a004e2d1615,0x63004a2e1614,0x6a004f2f1614,0x63004b301613,0x550040301612,0x5c0047311612,0x560042321611,0x5d0049331611,0x4f003d331610,0x49003934160f,0x53004335170f,0x45003735170e,0x3e003236170d,0x38002d37170c,0x32002938170b,0x2c002439170a,0x2700213a1709,0x3a1708,0x3b1707,0x3c1706,0x3e1803,0x290027401903,0x330031401904,0x3d003a401905,0x470043401906,0x50004b401907,0x590053401908,0x62005b401909,0x6b006240190a,0x6e00643f190b,0x77006b3f190c]
  | 46 => #[0x7f00713f190d,0x8300733e190e,0x8d007c3e1a0f,0x91007e3d1a10,0x9a00843d1a11,0x9f00873c1a12,0xa7008d3c1a13,0xb100913a1a15,0xad008e391a15,0xb60094391a16,0xbf0099391a17,0xbb0096381a17,0xc3009c371b18,0xc8009e361b19,0xc5009b351b19,0xcb009e341b1a,0xd100a1331b1b,0xd700a3321b1c,0xd400a1311b1c,0xda00a4301b1d,0xd700a12f1b1d,0xdd00a42e1b1e,0xda00a12d1b1e,0xdd00a52d1c1e,0xd900a22c1c1e,0xd3009b271c1f,0xd00098261c1f,0xcc0095251c1f,0xc2008e251c1e,0xbe008b241c1e,0xb50087241d1d,0xaa007f241d1c,0xae0083251d1c,0xa2007a251d1b,0x950071251d1a,0x880067251d19,0x8d006c261d19,0x800061261d18,0x850066271d18,0x77005b271d17,0x6f0055281d16,0x85007e471e09,0xac009e4a1e0d,0xbd00aa4b1e0f,0xcd00b64c1e11,0xef00cb4e1e15,0x11b00df4e1e1b,0x12a00df4b1d1e,0x12900dc461d1f,0x12700da451d1f,0x12500d9441d1f,0x12300d8431d1f,0x11b00d5431d1e,0x11900d4421d1e,0x11700d2411d1e,0x10c00ce401d1d,0xfc00c43d1d1c,0xc600a23a1c17,0xba0099391c16,0xb10093391c15,0xa8008c391c14,0x9e0086391c13,0x90007a381c12,0x860073381c11]
  | 47 => #[0x7c006a381c10,0x710061381c0f,0x650058381c0e,0x600054391c0d,0x540049391c0c,0x46003d391c0b,0x36002e391c0a,0x4100393a1c0a,0x2f00283a1b09,0x1500113a1b08,0x3c1b03,0x3d1b02,0x3e1b00,0x4c004a431904,0x6c0067451907,0x770070461808,0x7e0075461809,0x8c008248180a,0x93008748180b,0x9d008f49180c,0xa700964a180d,0xb0009d4b180e,0xba00a34c180f,0xc300a94d1810,0xcb00ad4e1711,0xd400b24f1712,0xdc00b6501713,0xe500ba511714,0xee00be521715,0xf000bf531715,0xf600c1531716,0xff00c4541717,0x10700c6551718,0x10f00c3571619,0x11800c458161a,0x12000c559161b,0x12800c55a161c,0x13000c65b161d,0x13700bc5b141f,0x13400bc5b131f,0x12a00b559131e,0x12200b158131d,0x11e00ad57121d,0x11600a956121c,0x10e00a955121b,0x10600a954121a,0xfe00a8531219,0xfa00a1521119,0xf200a0511118,0xea00a0501117,0xe7009f4f1117,0xe2009f4f1116,0xd9009d4e1115,0xd1009b4d1114,0xce009a4c1114,0xc700944c1013,0xbe00914b1012,0xb5008e4a1011,0xb2008c491011,0xac008a491010,0xa3008548100f,0x9a008047100e,0x92007a470f0d,0x890074460f0c]
  | 48 => #[0x850071450f0c,0x7f006e450f0b,0x740066440f0a,0x6d0062440f09,0x620059430f08,0x4e0048420e06,0x3f003b410e05,0x240022400e03,0x3f0d01,0x3e0d04,0x11000e3e0d05,0x22001d3e0c06,0x2f00283e0c07,0x2d00253d0c08,0x4400383e0c09,0x4d003f3e0c0a,0x5300423e0b0b,0x5b00473e0b0c,0x63004c3e0b0d,0x6b00503e0b0e,0x7200543e0b0f,0x7800583f0b0f,0x7e005b3f0b10,0x85005e3f0b11,0x8200593f0a11,0x8d005d400a12,0x94005f400a13,0x9d0061410a14,0xa60063420a15,0xac0064420a16,0xb0005d430917,0xb8005d440918,0xc0005d450919,0xc2005d460919,0xc7005d46091a,0xc5005f47081a,0xc9005f47081b,0xcb006648081b,0xd0006648081c,0xd2006c49081c,0xd900724a081d,0xd400784b071d,0xd9007d4c071e,0xdb00824d071e,0xdd00874e071e,0xe2008c4f071f,0xdb009050061f,0xdd009551061f,0xde009952061f,0xd4009d53051f,0xd500a154051f,0xc600a555041e,0xc500a555041d,0xc600a956041d,0xb000a956031c,0xb000a555031c,0xb000a956031b,0xaf00a555031b,0xaf00a555031a,0xa500a555021a,0xa500a5550219,0xa100a1540218,0xa100a1540217,0x9d009d530217]
  | 49 => #[0x9d009d530216,0x9d009d530115,0x990099520114,0x950095510113,0x950095510112,0x900090500111,0x8700874e000f,0x8200824d000e,0x2f0211,0x2e0212,0x2e0213,0x2d0214,0x2d0215,0x2c0216,0x2c0317,0x2c0318,0x2c0319,0x2c0419,0x2c041a,0x1e00042c041b,0x3000092c041c,0x4600112d041d,0x57001b2d051d,0x60001e2d051e,0x6600212e051e,0x77002d2f061e,0x7f002f2f061f,0x83003130061f,0x88003331061f,0x8c003532061f,0x9d004134071f,0xa1004235071f,0xa5004436071f,0xa8004537071f,0xaa004d37081e,0xae004e38081e,0xb1004f39081e,0xaf004f3a081d,0xb900593b091d,0xbc005a3c091d,0xb600593c091c,0xba005a3d091c,0xb7005b3e091b,0xb5005b3f091a,0xba00633f0a1a,0xb400633f0a19,0xb70064400a19,0xb40064410a18,0xaf0063410a17,0xb10064420a17,0xa9006a420b15,0xac006c430b15,0xa7006b430b14,0xa1006a430b13,0x9b0069430b12,0x9e006a440b12,0x980069440b11,0x95006e440c10,0x8f006c440c0f,0x88006a440c0e,0x820068440c0d,0x7c0065440c0c,0x780065440d0b,0x720062440d0a]
  | 50 => #[0x66005a430d09,0x600056430d08,0x5a0051430d07,0x53004d430d06,0x3a0038420e03,0x3b0f04,0x3a0f05,0x390f06,0x380f07,0x371008,0x371009,0x35100a,0x34100b,0x33100c,0x32100d,0x31100e,0x30110f,0x2f1110,0x2e1111,0x2d1111,0x2c1112,0xc00022b1113,0x22000f2a1114,0x300019291115,0x38001f291215,0x420027281216,0x99006823161d,0x8d006023161c,0x92006424161c,0x96006824171c,0x8e006425171b,0x87005f26171a,0x8c006427171a,0x85005f281719,0x8a0064291719,0x7d005b291718,0x83005f2a1718,0x7b005b2b1717,0x7400562c1716,0x6d00522d1715,0x7000552d1815,0x6900502e1814,0x6f00562f1814,0x680051301813,0x5b0046301812,0x62004d311812,0x5b0048321811,0x62004f331811,0x540043331810,0x4e003e34180f,0x56004635180f,0x47003935180e,0x43003736190d,0x3c003237190c,0x36002d38190b,0x30002939190a,0x2b00253a1909,0xf000a3a1908,0x3b1907,0x3c1906,0x3d1904,0x3e1903,0x340032401a04,0x3e003b401a05]
  | 51 => #[0x480044401a06,0x51004c401a07,0x5b0055401b08,0x64005d401b09,0x6d0064401b0a,0x7000663f1b0b,0x79006d3f1b0c,0x8200743f1b0d,0x8600773e1b0e,0x8e007d3e1b0f,0x9300803d1b10,0x9b00863d1b11,0xa000893c1b12,0xa9008f3c1b13,0xb500963a1c15,0xc3009f391c17,0xbf009c381c17,0xc5009e371c18,0xcb00a1361c19,0xc7009e351c19,0xcd00a1341c1a,0xd300a4331c1b,0xd900a7321c1c,0xd600a4311c1c,0xdd00a7301c1d,0xd900a42f1c1d,0xe000a72e1c1e,0xdf00a82d1d1e,0xdc00a62c1d1e,0xd6009e271d1f,0xd3009c261d1f,0xcf0099251d1f,0xc50092251d1e,0xc1008f241d1e,0x90006f261e19,0x830064261e18,0x880069271e18,0x7a005e271e17,0x710058281e16,0xf000ca4f1d15,0xf700ce4f1d16,0xfe00d14f1d17,0x10500d44f1d18,0x10c00d74f1d19,0x11400da4f1d1a,0x11b00dc4f1d1b,0x11900db4e1d1b,0x12000de4e1d1c,0x12800e04e1d1d,0x12600df4d1d1d,0x12e00e14d1d1e,0x12c00e04c1d1e,0x12600d8461c1f,0x12400d7451c1f,0x12200d5441c1f,0x12000d4431c1f,0x11800d1431c1e,0x11600d0421c1e,0x11400cf411c1e,0x10a00ca401c1d,0x10800c83f1c1d,0xff00c53f1c1c,0xfd00c33e1c1c,0xfa00c13d1c1c]
  | 52 => #[0xf200bd3d1c1b,0xe600b63c1c1a,0xde00b13c1c19,0xdb00af3b1c19,0xc4009f3a1b17,0xb80096391b16,0xaf0090391b15,0xa6008a391b14,0x9d0084391b13,0x8e0078381b12,0x840071381b11,0x7a0068381b10,0x6f0060381b0f,0x640056381b0e,0x5d0051391a0d,0x510046391a0c,0x43003a391a0b,0x32002b391a0a,0x3e00363a1a0a,0x2d00273a1a09,0x12000e3a1a08,0x3a1a07,0x3b1a06,0x3c1a04,0x3c1a03,0x3d1902,0x3e1900,0x4b0049431704,0x6b0065451707,0x76006f461708,0x7d0074461709,0x8b008048160a,0x91008448160b,0x9b008c49160c,0xa500934a160d,0xae00994b160e,0xb7009f4c160f,0xc000a54d1610,0xc900aa4e1611,0xd100ac4f1512,0xd900af501513,0xe200b3511514,0xea00b6521515,0xed00b7531515,0xf300b8531516,0xfb00ba541517,0x10100b6551418,0x10b00b7571419,0x11300b758141a,0x11b00b859141b,0x12300b85a141c,0x12000b85a131c,0x12d00bc5b111f,0x12600b85a111e,0x12400b559111e,0x12000b559101e,0x11900b158101d,0x11700ad57101d,0x11000a956101c,0x10800a555101b,0x10500a5550f1b,0xfe00a1540f1a,0xf6009d530f19,0xf40099520f19]
  | 53 => #[0xed0095510f18,0xe50091500f17,0xe0008c4f0e17,0xda008c4f0e16,0xd200894e0e15,0xcb00884d0e14,0xc800884c0e14,0xc200884c0e13,0xba00864b0e12,0xb0007e4a0d11,0xad007d490d11,0xa7007c490d10,0x9e0079480d0f,0x950076470d0e,0x8f0074470d0d,0x86006f460d0c,0x82006c450d0c,0x7b0066450c0b,0x70005f440c0a,0x6a005c440c09,0x5f0054430c08,0x4c0046420c06,0x4b0044420b06,0x3d0038410b05,0x220020400b03,0x3f0a01,0x3e0a04,0x400023e0a05,0x1e00183e0a06,0x1b00153e0906,0x2900213e0907,0x25001c3d0908,0x3d00303e0909,0x4600363e090a,0x4e003b3e090b,0x5600403e090c,0x53003c3e080c,0x5b003f3e080d,0x6200423e080e,0x6900453e080f,0x6f00493f080f,0x75004b3f0810,0x7b004c3f0811,0x7700453f0711,0x820048400712,0x880048400713,0x910049410714,0x99004a420715,0xa00040430617,0xa80048440618,0xaf0050450619,0xb10058460619,0xb5005846061a,0xb0005f47051a,0xb3005f47051b,0xb5006648051b,0xb9006648051c,0xbb006c49051c,0xc000724a051d,0xb600784b041d,0xba007d4c041e,0xbb00824d041e,0xbd00874e041e,0xc0008c4f041f]
  | 54 => #[0xad008c4f031f,0xae009050031f,0xae009551031f,0x9d009d53021f,0xa100a154021f,0xa500a555011e,0xa500a555011d,0xa900a956011d,0xa900a956001d,0xa900a956001c,0xa500a555001c,0xa900a956001b,0xa500a555001b,0xa500a555001a,0xa500a5550019,0xa100a1540018,0xa100a1540017,0x9d009d530017,0x9d009d530016,0x9d009d530015,0x990099520014,0x950095510013,0x950095510012,0x900090500011,0x34040b,0x33040c,0x32040d,0x31040e,0x31040f,0x300410,0x2f0411,0x2f0511,0x2e0512,0x2e0513,0x2d0514,0x2d0515,0x2d0615,0x2c0616,0x2c0617,0x1000012c0618,0x2c000b2c0619,0x3d00152c0719,0x4a001c2c071a,0x5600212c071b,0x6000262c071c,0x70002d2d071d,0x7900362d081d,0x8200392d081e,0x86003c2e081e,0x9300462f091e,0x9a00492f091f,0x9e004b30091f,0xa2004d31091f,0xa6004e32091f,0xb4005a340a1f,0xb7005b350a1f,0xbb005d360a1f,0xbe005e370a1f,0xbd0064370b1e,0xc10066380b1e,0xc40067390b1e,0xc100673a0b1d,0xc400693b0b1d,0xc7006a3c0b1d]
  | 55 => #[0xc600703c0c1c,0xc900723d0c1c,0xc600723e0c1b,0xc300723f0c1a,0xc000783f0d19,0xc40079400d19,0xc0007a410d18,0xba0078410d17,0xbc007a420d17,0xb60079420d16,0xb6007e430e15,0xaf007d430e14,0xa9007b430e13,0xa20079430e12,0xa5007b440e12,0x9f0079440e11,0x990077440e10,0x940078440f0f,0x8e0074440f0e,0x870071440f0d,0x81006e440f0c,0x7a006a440f0b,0x6a005f431009,0x63005a431008,0x5c0055431007,0x550050431006,0x41003f421004,0x3b0039421003,0x3b1104,0x3a1205,0x391206,0x381207,0x371208,0x371209,0x35120a,0x34120b,0x33130c,0x32130d,0x31130e,0x30130f,0x2f1310,0x19000b2e1311,0x2d1311,0x2800162d1312,0x1d000e2c1412,0x2d00192b1413,0x3900222a1414,0x43002a291415,0x4d0031281416,0xa1007123181d,0x9a006c24181c,0x92006825181b,0x95006c25191b,0x8e006726191a,0x93006b27191a,0x8b0067281919,0x90006b291919,0x840062291918,0x8900672a1918,0x8200622b1917,0x7a005d2c1916,0x7300582d1915,0x6c00532e1914,0x7200592f1914]
  | 56 => #[0x6d0057301a13,0x60004c301a12,0x670052311a12,0x60004d321a11,0x660054331a11,0x590048331a10,0x520043341a0f,0x5a004b351a0f,0x4b003e351a0e,0x450039361a0d,0x3e0034371a0c,0x38002f381a0b,0x3e1b03,0x290028401c03,0x340033401c04,0x3f003c401c05,0x490045401c06,0x52004e401c07,0x5c0056401c08,0x65005e401c09,0x6e0065401c0a,0x7100673f1c0b,0x7a006f3f1c0c,0x8300763f1c0d,0x8700783e1c0e,0x90007f3e1c0f,0x9400813d1c10,0x9d00883d1c11,0xa2008b3c1c12,0xaa00913c1c13,0xc500a1391d17,0xc1009e381d17,0xc700a1371d18,0xcd00a4361d19,0xc900a1351d19,0xcf00a4341d1a,0xd600a7331d1b,0xdc00aa321d1c,0xd900a7311d1c,0xdf00aa301d1d,0xdc00a82f1d1d,0xe300ab2e1d1e,0xd900a2271e1f,0xd6009f261e1f,0xd2009c251e1f,0xc70095251e1e,0xc40092241e1e,0xb8008b241e1d,0xad0083241e1c,0xb10086251e1c,0xa5007e251e1b,0x980074251e1a,0x8b006a251e19,0x85007d471d09,0x9a008f491d0b,0xab009d4a1d0d,0xb500a44b1d0e,0xbc00a94b1d0f,0xc500b04c1d10,0xcc00b44c1d11,0xcf00b74d1d11,0xd600bb4d1d12,0xdf00c14e1d13,0xe600c54e1d14]
  | 57 => #[0xed00c94e1d15,0x11700d84e1c1b,0x11e00da4e1c1c,0x12600dc4e1c1d,0x12400db4d1c1d,0x12c00dd4d1c1e,0x12a00dc4c1c1e,0x12800db4b1c1e,0x12400d3461b1f,0x12200d2451b1f,0x12000d1441b1f,0x11e00d0431b1f,0x11600cd431b1e,0x11400cc421b1e,0x11200cb411b1e,0x10800c6401b1d,0x10500c53f1b1d,0xfd00c13f1b1c,0xfb00bf3e1b1c,0xf800bd3d1b1c,0xf000b93d1b1b,0xed00b63d1a1b,0xe200b03c1a1a,0xda00ab3c1a19,0xd700a93b1a19,0xce00a43b1a18,0xcb00a13a1a18,0xc2009c3a1a17,0xa40088391a14,0x99007f391913,0x8b0074381912,0x81006c381911,0x770064381910,0x6c005c38190f,0x60005238190e,0x5c004f39190d,0x4f004439190c,0x41003839190b,0x3c00343a190a,0x2900233a1809,0x900053a1808,0x3a1807,0x3b1806,0x3c1803,0x3d1802,0x3e1800,0x5a0057441c05,0x72006d461c07,0xa600984b1b0c,0xb600a44c1b0e,0xdd00bf511b12,0xee00c7531a14,0xff00cf551a16,0x10800d2561a17,0x11000d5571a18,0x14200d35b181f,0x13500cc59171e,0x12b00cb57171d,0x12100c955171c,0x11a00c955171b,0x11600c254161b,0x10e00c153161a,0x10300be511619,0xfb00bc501618]
  | 58 => #[0xf200b94f1617,0xe900b64e1616,0xe000b24d1615,0xdf00af4d1515,0xd600ab4c1514,0xcd00a64b1513,0xc400a24a1512,0xba009c491511,0xb10096481510,0xa7009047150f,0xa6008e47140f,0x9c008746140e,0x95008346140d,0x8b007b45140c,0x80007344140b,0x75006a43140a,0x6d0064431409,0x590053421407,0x4a0046411306,0xc000b3f1203,0x20001d3f1204,0x2d00293f1205,0x3800333f1206,0x3700323f1106,0x41003b3f1107,0x4a00433f1108,0x53004a3f1109,0x5c00513f110a,0x6500573f110b,0x73006340110c,0x7a006840110d,0x82006d40110e,0x8b007241100f,0x920075411010,0x9d007c421011,0xa4007f421012,0xa70081431012,0xad0084431013,0xb40086431014,0xb50084440f14,0xbb0085440f15,0xbe0087450f15,0xc40088450f16,0xcd008b460f17,0xd6008d470f18,0xde008e480f19,0xdb0087480e19,0xdd0088490e19,0xe500884a0e1a,0xed00894b0e1b,0xf500894c0e1c,0xf700894d0e1c,0xfb00874e0d1d,0xfd008c4f0d1d,0x1060095510d1e,0x1080099520d1e,0x10c00a1540c1f,0x10e00a5550c1f,0x10c00ad570b1f,0x10400b1580a1e,0x10000b1580a1d,0xf600b158091c,0xf200b158091b,0xe900ad570919]
  | 59 => #[0xe400ad570819,0xde00a9560818,0xa4008c4f060f,0x3a0205,0x380207,0x36020a,0x33010d,0x33010e,0x32010f,0x310111,0x300012,0x300013,0x2f0014,0x2f0015,0x2f0016,0x2f0017,0x2f0018,0x2e0018,0x2f0019,0x2f001a,0x2f001b,0x2f001c,0x30001c,0x30001d,0x31001d,0x32001e,0x33001e,0x36001f,0x37001f,0x50000a3a011f,0x54000a3b011f,0x7300163c021e,0x7600163d021e,0x7a00163f021d,0x8d002140031c,0x90002441031c,0x8d002441031b,0x90003342031b,0x8d003342031a,0x99003342041a,0x98003e430419,0x980048440418,0x940048440417,0x970050450417,0x930050450416,0x970050450515,0x930050450514,0x960058460514,0x920058460513,0x8e0058460512,0x8f0058460611,0x8a0058460610,0x86005846060f,0x81005846060e,0x7d005846060d,0x78005846060c,0x72005045070b,0x6d005045070a,0x590048440707,0x540048440706,0x4a0043430805,0x240024410801,0x370a08,0x360a09]
  | 60 => #[0x340a0b,0x310b0e,0x2d0b11,0x2b0c13,0x90005621111f,0x8e005623111e,0x87005324111d,0x91005c25121d,0x8f005c27121c,0x89005928121b,0x82005629121a,0x85005c2b1319,0x7f00582c1318,0x7e005a2e1317,0x7300522e1316,0x720053301315,0x700054311414,0x6a0050321413,0x64004d331412,0x5f0049341411,0x590046351410,0x54004336140f,0x4f004037140e,0x4d003f38150d,0x48003c39150c,0x32002b3b1509,0x1d00183c1507,0x1e001a3d1606,0x50004a3f1708,0x5a00523f1709,0x63005a3f170a,0x6f00623e170c,0x7000643e180c,0x79006b3e180d,0x7d006d3d180e,0x8600733d180f,0x8a00763c1810,0x93007c3c1811,0x97007e3b1812,0x9c00803a1813,0xa400863a1814,0xa20085391914,0xab008b391915,0xa70088381915,0xb0008e381916,0xb60090371917,0xb2008d361917,0xbb0093361918,0xb70090351918,0xbd0092341919,0xc3009533191a,0xbf009232191a,0xc8009732191b,0xc5009431191b,0xce009b301a1c,0xca00982f1a1c,0xd1009b2e1a1d,0xcd00982d1a1d,0xd000982b1a1e,0xcd00962a1a1e,0xd7009b2a1a1f,0xd40099291a1f,0xc90091251b1f,0xc6008f241b1f]
  | 61 => #[0xbb0088241b1e,0xb20084241c1d,0xa7007c241c1c,0x9a0073241c1b,0x850064251c19,0x7d005e261c18,0xa20096491e0c,0xde00c14d1e13,0xe500c54d1e14,0xf600cf4e1e16,0xfd00d24e1e17,0x10400d54e1e18,0x10c00d94e1e19,0x11300dc4e1e1a,0x11100da4d1e1a,0x11900dd4d1e1b,0x12000e04d1e1c,0x11f00df4c1e1c,0x12600e14c1e1d,0x12400e04b1e1d,0x12a00e24a1e1e,0x12500dc431e1f,0x12300db421e1f,0x12100d9411e1f,0x11700d5401e1e,0x11400d33f1e1e,0x10900cd3e1e1d,0x10700ca3e1d1d,0x10500c83d1d1d,0xf900c23c1d1c,0xee00bb3b1d1b,0xe200b43a1d1a,0xce00a7391d18,0xb80098381d16,0xaf0092381d15,0xa10087371d14,0x970080371d13,0x8d0078371d12,0x830070371d11,0x780067371d10,0x6c005d371d0f,0x5a004f381d0d,0x4d0043381d0c,0x3d0035381d0b,0x20001a391c09,0x3a1c06,0x3b1c05,0x460044431c03,0x7d0076471b08,0x920088491b0a,0xaf00a04c1b0d,0xc200ae4e1b0f,0xd400ba501b11,0xe600c5521b13,0x14600d95c191f,0x14000d25a181f,0x13e00cc5a171f,0x13400cb58171e,0x12900ca56171d,0x11f00c954171c,0x11900c854171b,0x11400c253161b,0x10c00c052161a,0x10100bd501619]
  | 62 => #[0xf900bb4f1618,0xf000b84e1617,0xe700b54d1616,0xde00b14c1615,0xdc00ad4c1515,0xd300a94b1514,0xca00a54a1513,0xc1009f491512,0xb8009a481511,0xae0094471510,0xa3008b46140f,0x92008045140d,0x87007844140c,0x680060421409,0x61005a421408,0x63005740110a,0x6b005d40110b,0x77006741110c,0x7e006c41110d,0x86007041110e,0x8f007542100f,0x960078421010,0xa0007e431011,0xaa0084441012,0xb00086441013,0xba008a451014,0xb70085450f14,0xc00088460f15,0xc9008b470f16,0xcf008c470f17,0xd2008d480f17,0xd8008e480f18,0xda008e490f18,0xe0008f490f19,0xe000884a0e19,0xe800894b0e1a,0xea00894c0e1a,0xef00894c0e1b,0xf200894d0e1b,0xf900894e0e1c,0xff0090500d1d,0x1010095510d1d,0x10a009d530d1e,0x10f00a9560c1f,0x10e00b1580b1f,0x10500b5590a1e,0x10100b5590a1d,0xf800b559091c,0xef00b158091a,0xda00a9560817,0xd400a5550816,0xba0099520712,0x3d0302,0x370209,0x35020b,0x34010d,0x33010f,0x320110,0x320111,0x310011,0x310012,0x310013,0x300014,0x300015]
  | 63 => #[0x300016,0x300017,0x300018,0x300019,0x30001a,0x31001b,0x31001c,0x32001d,0x33001d,0x34001e,0x35001e,0x38001f,0x39001f,0x57000b3c011f,0x5a000b3d011f,0x7900163e021e,0x7c00163f021e,0x7d001640021d,0x7f002441021d,0x92003342031c,0x95003e43031c,0x92003e43031b,0x92004844031a,0x9e004844041a,0x9e0050450419,0x9a0050450418,0x9d0058460418,0x9a0058460417,0x960058460416,0x9d005f470515,0x99005f470514,0x95005f470513,0x91005f470512,0x92005f470611,0x8e005f470610,0x89005f47060f,0x85005f47060e,0x7b005846070c,0x76005846070b,0x680050450709,0x630050450708,0x450040430804,0x3b0903,0x380a06,0x320b0c,0x2f0b0f,0x2e0b10,0x8a005021101f,0x95005922111f,0x93005a24111e,0x8c005725111d,0x96006026121d,0x94006028121c,0x8e005d29121b,0x87005a2a121a,0x8a00602c1319,0x84005d2d1318,0x8900612e1318,0x83005e2f1317,0x7e005b301316,0x780058311315,0x760059321414,0x700056331413,0x6b0053341412]
  | 64 => #[0x650050351411,0x60004d361410,0x5c004a37140f,0x57004738140e,0x44003a3a150b,0x4100383b150a,0x2f00293c1508,0x1c00193d1506,0x3e1604,0x3f1602,0x30002d3f1705,0x3c00383f1706,0x4600413f1707,0x5c00533e170a,0x66005b3e170b,0x6a005e3d180c,0x7300663d180d,0x81006f3c180f,0x8500713b1810,0x8e00783b1811,0x8900733a1811,0x93007a3a1812,0x8e0076391812,0x97007c391813,0x9c007f381814,0x9e0082381914,0xa30084371915,0xa90087361916,0xae008a351917,0xb4008c341918,0xb9008f331919,0xb6008c321919,0xbb008f31191a,0xc2009230191b,0xc700952e1a1c,0xca00952c1a1d,0xc600922b1a1d,0xca0093291a1e,0xd10096281a1f,0xcd0093271a1f,0xc2008c231b1f,0xb70084231b1e,0xae0080231c1d,0xa20078231c1c,0x8e0069241c1a,0x4d004b431d04,0x7a0074461e08,0x8c0084471e0a,0x97008d481e0b,0xb300a34a1e0e,0xba00a84a1e0f,0xc400af4b1e10,0xcb00b44b1e11,0xd500bb4c1e12,0xdc00bf4c1e13,0xe300c34c1e14,0xec00c94d1e15,0xf400cd4d1e16,0xfb00d04d1e17,0x10200d44d1e18,0x10800d64c1e19,0x10f00d94c1e1a,0x11700dc4c1e1b,0x11500da4b1e1b]
  | 65 => #[0x11d00dd4b1e1c,0x12200df4a1e1d,0x12100de491e1d,0x11f00d8401e1f,0x11d00d63f1e1f,0x11200d13e1e1e,0x10f00cf3d1e1e,0x10400c93c1e1d,0xff00c43b1d1d,0xf700c03b1d1c,0xf400bd3a1d1c,0xe800b7391d1b,0xdf00b2391d1a,0xbe009b371d17,0xb40095371d16,0xa7008b361d15,0x9d0083361d14,0x93007c361d13,0x880074361d12,0x7d006b361d11,0x720062361d10,0x660057361d0f,0x600053371d0e,0x530047371d0d,0x44003a371d0c,0x2a0023381d0a,0x391c08,0x3b1c04,0x870080481b09,0x9c00914a1b0b,0xb900a74d1b0e,0xcb00b44f1b10,0xef00c9531b14,0x13f00d259181f,0x13c00cc59171f,0x13200cb57171e,0x13000cb56171e,0x12800ca55171d,0x11d00c853171c,0x11500c652171b,0x11200c152161b,0x10a00bf51161a,0xff00bc4f1619,0xf600ba4e1618,0xee00b74d1617,0xeb00b54c1617,0xe500b34c1616,0xdc00af4b1615,0xda00ab4b1515,0xd100a74a1514,0xce00a5491514,0xc800a2491513,0xbe009d481512,0xb50098471511,0xab0091461510,0xa4008d46150f,0x9f008845140f,0x99008445140e,0x8e007c44140d,0x83007443140c,0x7c006f43140b,0x70006542140a,0x53004e411407,0x3a0037401305]
  | 66 => #[0x30002e401304,0x42003d401106,0x4a0044401107,0x53004b401108,0x5b0051401109,0x68005c41110a,0x70006241110b,0x82006f42110d,0x8a007442110e,0x92007843100f,0x99007b431010,0xa30081441011,0xad0086451012,0xb30088451013,0xbd008c461014,0xba0087460f14,0xc3008a470f15,0xcc008c480f16,0xd4008e490f17,0xdd008f4a0f18,0xe500904b0f19,0xe200894b0e19,0xe400894c0e19,0xec00894d0e1a,0xf400894e0e1b,0xfb008c4f0e1c,0xfd0090500e1c,0x1030099520d1d,0x10c00a1540d1e,0x10d00a5550d1e,0x11100ad570c1f,0x10f00b5590b1f,0x10700b85a0a1e,0x10300b85a0a1d,0xf400b559091b,0xeb00b1580919,0xe000ad570818,0x6a005f470508,0x4d0048440405,0x3b0304,0x380208,0x35010c,0x34010e,0x330110,0x320011,0x320012,0x320013,0x310014,0x310015,0x310016,0x310017,0x310018,0x310019,0x320019,0x32001a,0x32001b,0x33001c,0x34001d,0x35001d,0x36001e,0x37001e,0x3a001f,0x3b001f,0x5d000b3e011f]
  | 67 => #[0x5f000b3f011f,0x7f001640021e,0x81002441021e,0x81003342021d,0x83003e43021d,0x97004844031c,0x97005045031b,0x97005846031a,0xa3005846041a,0xa00058460419,0xa3005f470419,0xa0005f470418,0x9d005f470417,0x9c0066480416,0xa00066480515,0x9c0066480514,0x990066480513,0x950066480512,0x950066480611,0x910066480610,0x8d006648060f,0x81005f47060d,0x7c005f47060c,0x7f005f47070c,0x71005846070a,0x5f0050450707,0x3d0901,0x370a07,0x340a0a,0x310b0d,0x300b0e,0x8f005322101f,0x99005c23111f,0x97005d25111e,0x91005a26111d,0x9a006327121d,0x98006429121c,0x9200612a121b,0x8c005e2b121a,0x9100622c121a,0x8f00642d1319,0x9400682e1319,0x8e00652f1318,0x880062301317,0x830060311316,0x7d005d321315,0x7b005e331414,0x76005b341413,0x710058351412,0x6c0055361411,0x670053371410,0x62005038140f,0x5e004e39140e,0x55004739150d,0x5100443a150c,0x4d00423b150b,0x4a00413c150a,0x3e00363c1509,0x2e00293d1507,0x2f002b3e1606,0x1f001c3e1605,0x11000f3f1603,0x3f1702,0x1100103f1703]
  | 68 => #[0x2300213f1704,0x4800413e1708,0x52004b3e1709,0x55004c3d170a,0x5f00543d170b,0x69005c3d170c,0x6400583c180c,0x6e00603c180d,0x7700683c180e,0x7b006a3b180f,0x80006c3a1810,0x84006f391811,0x890071381812,0x930078381813,0x98007b371814,0x95007a361914,0x9f0080361915,0x9b007d351915,0xa50083351916,0xaa0086341917,0xb00089331918,0xac0086321918,0xb20089311919,0xae0085301919,0xb8008c30191a,0xb400882f191a,0xbe008f2f191b,0xba008b2e191b,0xc300922d1a1c,0xc0008f2c1a1c,0xc3008f2a1a1d,0xc60090281a1e,0xc3008d271a1e,0xca0090261a1f,0xbf0088221b1f,0xb30081221b1e,0xaa007d221c1d,0x9e0074221c1c,0x96006f231c1b,0x2c002b411d02,0x9e0092481e0c,0xa9009b491e0d,0xb000a0491e0e,0xc100ad4a1e10,0xd200b84b1e12,0xd900bd4b1e13,0xe100c14b1e14,0xe800c54b1e15,0xea00c74c1e15,0xf100cb4c1e16,0xf700cd4b1e17,0xfe00d14b1e18,0x10600d44b1e19,0x10d00d74b1e1a,0x10b00d64a1e1a,0x11300d94a1e1b,0x11b00dc4a1e1c,0x11900db491e1c,0x11f00dc481e1d,0x11a00d53e1e1f,0x11800d33d1e1f,0x10d00cd3c1e1e,0x10a00cb3b1e1e,0xff00c53a1e1d]
  | 69 => #[0xfc00c23a1d1d,0xfa00c0391d1d,0xf100bb391d1c,0xee00b9381d1c,0xe500b4381d1b,0xc3009e361d18,0xb60095351d17,0xad008e351d16,0xa30087351d15,0x99007f351d14,0x8e0077351d13,0x83006f351d12,0x780066351d11,0x6c005c351d10,0x59004c361d0e,0x4a003f361d0d,0x390030361d0c,0x32002a371d0b,0x15000f371d0a,0x381c09,0x391c07,0x530051441c04,0x6b0068461c06,0xe000c1521b12,0x13e00d85b191e,0x14400d95b191f,0x13d00d258181f,0x13a00cc58171f,0x12e00ca55171e,0x12600c954171d,0x12400c953171d,0x11b00c752171c,0x11300c651171b,0x11000c051161b,0x10800bf50161a,0x10600be4f161a,0xfd00bb4e1619,0xfb00ba4d1619,0xf400b84d1618,0xf200b74c1618,0xe900b44b1617,0xe200b14b1616,0xd900ad4a1615,0xd500a8491515,0xcc00a3481514,0xc500a0481513,0xbb009b471512,0xb20095461511,0xa8008f451510,0xa1008a45150f,0x9c008544140f,0x95008144140e,0x8a007943140d,0x78006b42140b,0x63005b411409,0x5b0054411408,0x43003f401306,0x260024401203,0x30002d401204,0x390036401205,0x42003e401206,0x600057411109,0x74006642110b,0x7b006b42110c]
  | 70 => #[0x86007343110d,0x8d007743110e,0x96007b44100f,0x9d007e441010,0xa60083451011,0xb00088461012,0xb9008c471013,0xbf008e471014,0xc0008a480f14,0xc6008b480f15,0xc8008c490f15,0xce008d490f16,0xd7008f4a0f17,0xdf00904b0f18,0xe100904c0f18,0xe700904c0f19,0xe600894d0e19,0xee00894e0e1a,0xf6008c4f0e1b,0xf80090500e1b,0xff0095510e1c,0x105009d530d1d,0x10f00a9560d1e,0x11300b1580c1f,0x11500b5590c1f,0x11100b85a0b1f,0x10900bc5b0a1e,0xfa00b85a091c,0xf000b559091a,0xe600b1580819,0xcc00a5550715,0x3a0206,0x37020a,0x36020b,0x36010c,0x35010d,0x34010f,0x340110,0x330111,0x330011,0x330012,0x330013,0x330014,0x320014,0x320015,0x320016,0x320017,0x330018,0x330019,0x33001a,0x34001a,0x34001b,0x34001c,0x35001c,0x36001d,0x37001d,0x38001e,0x39001e,0x3c001f,0x3d001f,0x61000b40011f,0x62002441011f,0x83003342021e,0x85003e43021e]
  | 71 => #[0x85004844021d,0x87005045021d,0x99005045031c,0x9b005846031c,0x99005846031b,0x9b005f47031b,0x99005f47031a,0xa6005f47041a,0xa50066480419,0xa20066480418,0xa5006c490418,0xa2006c490417,0x9f006c490416,0xa3006c490515,0x9f006c490514,0x9c006c490513,0x98006c490512,0x99006c490611,0x94006c490610,0x90006c49060f,0x89006648060e,0x84006648060d,0x80006648060c,0x7a005f47070b,0x76005f47070a,0x6d0058460709,0x5a0050450706,0x510049440805,0x3a0904,0x360a08,0x330a0b,0x840049210f1f,0x94005723101f,0x9e006024111f,0x9c006026111e,0x96005e27111d,0x9a006128111d,0x9e006628121d,0xa3006a29121d,0x9d00672a121c,0x9700652b121b,0x9b00682c121b,0x9600662d121a,0x98006b2f1319,0x930069301318,0x8d0066311317,0x880064321316,0x830061331315,0x800062341414,0x850067351414,0x7b0060351413,0x76005d361412,0x72005b371411,0x770060381411,0x6d0058381410,0x69005639140f,0x6500543a140e,0x5c004e3a150d,0x58004c3b150c,0x4700403d1509,0x3c00353d1508,0x2e002a3e1506,0x30002c3e1706,0x3c00373e1707]
  | 72 => #[0x4a00423d1709,0x58004d3c170b,0x6200563c170c,0x5d00513b180c,0x67005a3b180d,0x7200623b180e,0x7600653a180f,0x7a0067391810,0x7f006a381811,0x84006d371812,0x890070361813,0x930077361814,0x910076351914,0x960079341915,0x9c007c331916,0xa60083331917,0xa2007f321917,0xa80082311918,0xaa00822f1919,0xb000852e191a,0xb700882d191b,0xb300852c191b,0xbc008c2b1a1c,0xbf008c291a1d,0xbc0089281a1d,0xbf008a261a1e,0xc6008e251a1f,0xbb0085211b1f,0xaf007e211b1e,0xa60079211c1d,0x391d06,0x3d1d02,0x62005e441d06,0x6e006a451e07,0x81007a461e09,0x94008a471e0b,0xa50098481e0d,0xb700a5491e0f,0xc800b14a1e11,0xcf00b64a1e12,0xd700bb4a1e13,0xde00bf4a1e14,0xe600c34a1e15,0xed00c74a1e16,0xf400cb4a1e17,0xfc00cf4a1e18,0x10400d24a1e19,0x10100d1491e19,0x10900d4491e1a,0x11100d8491e1b,0x10f00d6481e1b,0x11700d9481e1c,0x11500d8471e1c,0x11d00db471e1d,0x11500d13c1e1f,0x11300cf3b1e1f,0x10700c93a1e1e,0x10500c7391e1e,0xf900c1381e1d,0xf700bd381d1d,0xf400bb371d1d,0xeb00b7371d1c,0xd300a7351d1a,0xc6009e341d19]
  | 73 => #[0xbc0098341d18,0xb30091341d17,0xa9008a341d16,0x9f0083341d15,0x94007b341d14,0x890073341d13,0x7e006a341d12,0x720060341d11,0x660056341d10,0x5f0051351d0f,0x510045351d0e,0x410036351d0d,0x381c08,0x391c06,0x3a1c05,0x3d1c01,0x240024411b01,0x3d003c421b03,0x590056441a05,0x660062451a06,0x71006c461a07,0x83007b471a09,0x98008c491a0b,0xa200944a1a0c,0xab009c4b1a0d,0xb500a34c1a0e,0xbd00a84d190f,0xc700ae4e1910,0xd000b34f1911,0xd900b9501912,0xe100be511913,0xea00c2521914,0xfc00ca541916,0x10400cd551917,0x10b00cb561818,0x11500ce581819,0x13b00c65a161f,0x13900c559161f,0x13300c559161e,0x12e00bf58151e,0x12d00be57151e,0x12400be56151d,0x12300be55151d,0x11c00bd55151c,0x11a00bd54151c,0x11800b754141c,0x11000b653141b,0x10700b552141a,0xff00b4511419,0xfd00b3501419,0xf400b14f1418,0xec00af4e1417,0xe700a94d1317,0xe100a84d1316,0xd900a54c1315,0xd000a14b1314,0xcd00a04a1314,0xc7009e4a1313,0xbe0099491312,0xb50094481311,0xb30091481211,0xaa008c471210,0xa0008646120f,0x99008346120e]
  | 74 => #[0x8f007c45120d,0x85007444120c,0x7e007044120b,0x72006543110a,0x66005c421109,0x5e0056421108,0x570051421107,0x490044411106,0x3f1002,0x900083f1003,0x700063f0f03,0x1d001a3f0f04,0x2a00263f0f05,0x3500303f0f06,0x3f00383f0f07,0x4800403f0f08,0x5100473f0f09,0x59004d3f0f0a,0x58004b3f0e0a,0x6000513f0e0b,0x6800563f0e0c,0x6e005c400e0c,0x750060400e0d,0x7c0064400e0e,0x840068400e0f,0x87006b410e0f,0x8e006f410e10,0x93006d410d11,0x960070420d11,0x9d0072420d12,0xa00074430d12,0xa60076430d13,0xac0077430d14,0xaf0079440d14,0xb6007a440d15,0xb8007b450d15,0xbb0075450c16,0xc40077460c17,0xcc0077470c18,0xd40078480c19,0xd30070490b19,0xd80070490b1a,0xda00724a0b1a,0xdf00724a0b1b,0xe200784b0b1b,0xe9007d4c0b1c,0xeb00824d0b1c,0xf000824d0b1d,0xed00874e0a1d,0xef008c4f0a1d,0xf3008c4f0a1e,0xf50090500a1e,0xf70095510a1e,0xfd0099520a1f,0xf9009d53091f,0xfa00a154091f,0xfc00a555091f,0xf500a555081f,0xf700a956081f,0xf800ad57081f,0xed00ad57071e,0xea00ad57071d,0xec00b158071d,0xdf00ad57061c]
  | 75 => #[0xdc00ad57061b,0xd900ad57061a,0xd800a956061a,0xd500a9560619,0xcc00a9560519,0xc800a5550518,0xc600a5550517,0xc100a1540516,0xae0099520413,0x97008c4f0310,0x480048440105,0x390006,0x370008,0x360009,0x34000c,0x33000d,0x32000e,0x32000f,0x310010,0x2e0019,0x2e011a,0x2f011a,0x2f011b,0x2f011c,0x30011c,0x30011d,0x28000530021d,0x33000731021d,0x3c000931021e,0x43000b32021e,0x50000e33021f,0x6b001a34031f,0x70001c35031f,0x74001d36031f,0x8b002938041f,0x8f002a39041f,0x92002a3a041f,0x96002b3b041f,0x9e00353b051e,0xa100353c051e,0xa400363d051e,0xa300363e051d,0xa600363f051d,0xb000403f061d,0xaf004040061c,0xb1004041061c,0xad004041061b,0xaf004042061b,0xab004042061a,0xb2004a42071a,0xb0004a430719,0xb2004a440719,0xae004a440718,0xa9004a440717,0xac0050450717,0xa70050450716,0xa70054450815,0xa20054450814,0xa50058460814,0xa00058460813,0x9b0058460812,0x99005d460911,0x94005d460910,0x8f005d46090f]
  | 76 => #[0x8a005d46090e,0x84005c46090d,0x7b005a45090c,0x7d0060450a0c,0x77005e450a0b,0x72005d450a0a,0x680057440a09,0x620054440a08,0x5d0052440a07,0x4c0047430b05,0x240024410b01,0x3d0c01,0x3b0c03,0x380d06,0x360d09,0x340d0a,0x330d0c,0x320e0c,0x310e0d,0x300e0e,0x2f0e0f,0x2e0e10,0x2c0e12,0x8f005921131e,0x98006222141e,0x9d006623141e,0x96006224141d,0x9a006625141d,0x8f005f25141c,0x93006226141c,0x8c005f27141b,0x95006728151b,0x89006028151a,0x8e006429151a,0x8800602a1519,0x8d00642b1519,0x8600612c1518,0x80005d2d1517,0x8500612e1517,0x7c005d2e1616,0x7600592f1615,0x7c005e301615,0x700055301614,0x75005a311614,0x6f0057321613,0x63004d321612,0x6a0053331612,0x64004f341611,0x5e004c351610,0x59004836160f,0x5b004b36170f,0x56004737170e,0x51004438170d,0x43003838170c,0x4c004039170c,0x3e003439170b,0x3900313a170a,0x35002e3b1709,0x23001e3b1708,0x20001c3c1707,0x1f001c3d1706,0x3d1705,0x3f1801,0x32002f3f1905]
  | 77 => #[0x3d00393f1906,0x4800433f1907,0x52004c3f1908,0x5c00543f1909,0x5e00563e190a,0x68005e3e190b,0x7100653e190c,0x6b005f3d190c,0x7500673d190d,0x7e006e3d190e,0x8300723c1a0f,0x8800753b1a10,0x91007c3b1a11,0x8d00783a1a11,0x96007f3a1a12,0x91007a391a12,0x9b0081391a13,0xa00084381a14,0xa50087371a15,0xab008a361a16,0xb40090361a17,0xb0008d351a17,0xb80092341b18,0xbe0095331b19,0xba0092321b19,0xc00095311b1a,0xc70098301b1b,0xc300952f1b1b,0xcd009b2f1b1c,0xca00992e1b1c,0xd0009c2d1b1d,0xcd00992c1b1d,0xc900962b1b1d,0xd3009c2b1b1e,0xd0009a291c1e,0xc90092241c1f,0xc5008f231c1f,0xba0088231c1e,0xb60085221c1e,0xae0080221d1d,0xa6007b231d1c,0x990072231d1b,0x91006d241d1a,0x2c002c411e02,0x4d004b431e04,0xf900cf4c1e17,0x10000d24c1e18,0x12100d7421d1f,0x11f00d6411d1f,0x11d00d4401d1f,0x11a00d33f1d1f,0x11200cf3f1d1e,0x11000cd3e1d1e,0x10d00cc3d1d1e,0x10200c63c1d1d,0xd000a7371d19,0xbc0099371c17,0xaf008f361c16,0xa50088361c15,0x9b0081361c14,0x910079361c13,0x870071361c12,0x7c0069361c11,0x700060361c10]
  | 78 => #[0x640055361c0f,0x6b005c371c0f,0x5e0051371c0e,0x510046371c0d,0x420038371c0c,0x3c0033381c0b,0x280021381c0a,0x391b07,0x3b1b05,0x3b1b04,0x450044431a03,0x7c0076471a08,0x910087491a0a,0xa500974b1a0c,0xaf009f4c1a0d,0xc000aa4e190f,0xd200b6501911,0xdb00bb511912,0xec00c4531914,0xf500c8541915,0x13700c558161f,0x13600c557161f,0x12f00c557161e,0x12b00be56151e,0x12900be55151e,0x12100bd54151d,0x11f00bd53151d,0x11600bc52151c,0x11200b551141c,0x10c00b551141b,0x10a00b450141b,0x10300b450141a,0x10100b34f141a,0xfb00b24f1419,0xf900b14e1419,0xf600b04d1419,0xf000af4d1418,0xee00ae4c1418,0xe700ad4c1417,0xe300a64b1317,0xda00a44a1316,0xd400a24a1315,0xd100a0491315,0xcb009e491314,0xc8009c481314,0xc2009a481313,0xb80095471312,0xaf0090461311,0xad008c461211,0xa30087451210,0x9d008345120f,0x99008044120f,0x92007c44120e,0x88007543120d,0x81007043120c,0x75006842120b,0x6d006142110a,0x590051411108,0x51004b411107,0x390035401105,0x2f002d401104,0x40003b400f06,0x480042400f07,0x510048400f08]
  | 79 => #[0x59004e400f09,0x600054400f0a,0x640057410e0a,0x6b005b410e0b,0x730060410e0c,0x7e0068420e0d,0x85006b420e0e,0x8b006e420e0f,0x8f0071430e0f,0x950074430e10,0x9d0074440d11,0xa30076440d12,0xa60078450d12,0xac0079450d13,0xb5007c460d14,0xbe007e470d15,0xc30077480c16,0xc90078480c17,0xcb0078490c17,0xd300784a0c18,0xdb00784b0c19,0xda007d4c0b19,0xdf007d4c0b1a,0xe100824d0b1a,0xe800874e0b1b,0xef008c4f0b1c,0xf10090500b1c,0xf60090500b1d,0xf30095510a1d,0xf50099520a1d,0x10300a5550a1f,0xfe00a956091f,0x10000ad57091f,0xfa00b158081f,0xfc00b559081f,0xf000b559071e,0xed00b559071d,0xe200b559061c,0xe000b158061c,0xde00b158061b,0xdb00b158061a,0xd700ad570619,0xce00ad570519,0xca00a9560518,0xb600a1540415,0xb2009d530414,0x6b006648020a,0x5b0058460207,0x240024410102,0x3d0002,0x3a0005,0x380007,0x370009,0x36000a,0x35000b,0x35000c,0x34000d,0x34000e,0x33000f,0x330010,0x32011a,0x32011b,0x32011c,0x33011c]
  | 80 => #[0x12000033011d,0x4a000e34021d,0x63001337021f,0x7c001f38031f,0x80001f39031f,0x8300203a031f,0x99002b3c041f,0x9c002c3d041f,0x9f002c3e041f,0xa2002c3f041f,0xaa00363f051e,0xad003640051e,0xb0003641051e,0xae003642051d,0xba004043061d,0xb8004844061c,0xb7005045061b,0xb3005045061a,0xbc005846071a,0xb80058460719,0xba005f470719,0xb6005f470718,0xb1005f470717,0xb00066480716,0xb00066480815,0xab0066480814,0xa60066480813,0xa10066480812,0xa00066480911,0x9b0066480910,0x96006648090f,0x92005f47090f,0x8d005f47090e,0x88005f47090d,0x83005f47090c,0x850064470a0c,0x7c0061460a0b,0x760060460a0a,0x6d005b450a09,0x670059450a08,0x620056450a07,0x57004f440a06,0x470043430b04,0x3a0c04,0x390c05,0x370d07,0x360d08,0x350d09,0x330d0b,0x320d0c,0x9b006121131f,0x9f006422131f,0x98006123131e,0xa1006924141e,0xa5006d25141e,0x9e006926141d,0xa3006d27141d,0x9c006a28141c,0xa1006d29141c,0x96006729141b,0x9e006f2a151b,0x98006b2b151a,0x9100682c1519,0x96006c2d1519]
  | 81 => #[0x9000692e1518,0x94006d2f1518,0x8a00662f1517,0x8f006a301517,0x8c006a311616,0x810063311615,0x860067321615,0x800064331614,0x7b0061341613,0x75005e351612,0x70005b361611,0x6b0058371610,0x66005538160f,0x68005738170f,0x64005539170e,0x58004b39170d,0x5400483a170c,0x5000463b170b,0x44003b3b170a,0x4d00443c170a,0x4000393c1709,0x32002d3c1708,0x30002c3d1707,0x20001d3e1705,0x200003e1804,0x1200113f1803,0x3f1802,0x1300123f1903,0x2400223f1904,0x31002e3e1906,0x3e00393e1907,0x4900443e1908,0x4c00453d1909,0x57004e3d190a,0x5a00503c190b,0x6500593c190c,0x5e00533b190c,0x69005c3b190d,0x7300643b190e,0x7900693a1a0f,0x7e006b391a10,0x880073391a11,0x83006e381a11,0x880072371a12,0x8d0075361a13,0x97007c361a14,0x930078351a14,0x99007b341a15,0x9e007f331a16,0xa80086331a17,0xa40082321a17,0xad0088311b18,0xb3008c301b19,0xaf00882f1b19,0xb5008c2e1b1a,0xbc008f2d1b1b,0xb8008c2c1b1b,0xc300932c1b1c,0xbf00902b1b1c,0xbb008c2a1b1c,0xc600932a1b1d,0xc20090291b1d,0xbf008d281b1d,0xc50091261c1e]
  | 82 => #[0xc2008c221c1f,0xbe0089211c1f,0xb20082211c1e,0xae007e201c1e,0xa9007d211d1d,0xa10078221d1c,0x62005e441e06,0xbe00aa491e10,0x11800d13e1d1f,0x11500cf3d1d1f,0x11300cd3c1d1f,0x11000cc3b1d1f,0x10800c83b1d1e,0x10500c63a1d1e,0x10200c4391d1e,0xdc00ac351d1b,0xba0095341c18,0xb1008f341c17,0xa70088341c16,0x9d0080341c15,0x98007c331c15,0x920079341c14,0x880071341c13,0x7c0068341c12,0x71005e341c11,0x640054341c10,0x560048341c0f,0x5e004f351c0f,0x4f0043351c0e,0x3f0034351c0d,0x37002e361c0c,0x1f0017361c0b,0x11000b371c0a,0x381b09,0x381b08,0x391b06,0x3a1b05,0x3b1b03,0x3d1b01,0x240024411901,0x590056441905,0x650061451906,0x71006b461907,0x820079471809,0x96008a49180b,0xa000924a180c,0xaa00994b180d,0xb300a04c180e,0xbc00a64d180f,0xc500ac4e1810,0xcd00af4f1711,0xd600b4501712,0xdf00b8511713,0xe700bc521714,0xf800c2541716,0x10100c5551717,0x10900c7561718,0x11100c4581619,0x13500b85a141f,0x13000b559131f,0x12800b158131e,0x12700b057131e,0x12100b057131d,0x11f00b056131d]
  | 83 => #[0x11a00a955121d,0x11400a955121c,0x11200a954121c,0x10a00a853121b,0x10200a852121a,0xfa00a7511219,0xf600a0501119,0xed00a04f1118,0xe5009e4e1117,0xe3009e4d1117,0xdd009d4d1116,0xd4009b4c1115,0xcc00994b1114,0xc900974a1114,0xc100914a1013,0xb8008e491012,0xaf008a481011,0xa60085471010,0x9d008046100f,0x96007d46100e,0x8b0074450f0d,0x6f0062430f0a,0x640059420f09,0x5d0054420f08,0x55004e420f07,0x470041410e06,0x3f0d02,0x3f0d03,0x1b00183f0d04,0x2800243f0d05,0x31002c3f0c06,0x3b00343f0c07,0x44003b3f0c08,0x4c00413f0c09,0x5500473f0c0a,0x5b00493f0b0b,0x62004d3f0b0c,0x680053400b0c,0x6f0056400b0d,0x760059400b0e,0x7d005c400b0f,0x81005f410b0f,0x870062410b10,0x8e0064410b11,0x8e0060420a11,0x940061420a12,0x980062430a12,0x9e0063430a13,0xa30064430a14,0xa60065440a14,0xac0065440a15,0xaf0066450a15,0xb40066450a16,0xb8005d460917,0xc0005f470918,0xc70066480919,0xca006c490919,0xcf006c49091a,0xcc00724a081a,0xd000724a081b,0xd200784b081b,0xd9007d4c081c,0xdb00824d081c,0xdf00824d081d]
  | 84 => #[0xda00874e071d,0xdc008c4f071d,0xdf008c4f071e,0xe1009050071e,0xe3009551071e,0xe8009952071f,0xe0009d53061f,0xe100a154061f,0xe300a555061f,0xd700a555051f,0xd800a956051f,0xd900ad57051f,0xc800ad57041e,0xc700ad57041d,0xc800b158041d,0xb000ad57031c,0xb000ad57031b,0xb000ad57031a,0xa900a956021a,0xa900a9560219,0xa500a5550218,0xa500a5550217,0xa100a1540216,0x990099520113,0x8c008c4f0010,0x480048440005,0x300211,0x300212,0x2f0213,0x2f0214,0x2f0215,0x2f0216,0x2e0317,0x2e0318,0x2e0319,0x1400022e0419,0x2a00082e041a,0x36000d2f041a,0x4200112f041b,0x4c00142f041c,0x53001730041c,0x5b001a30041d,0x69002430051d,0x6f002631051d,0x75002831051e,0x7a002a32051e,0x8a003533061e,0x90003633061f,0x94003834061f,0x98003935061f,0x9b003a36061f,0xac004638071f,0xaf004739071f,0xb200473a071f,0xb500483b071f,0xb800513b081e,0xbb00523c081e,0xbe00523d081e,0xbc00533e081d,0xbf00533f081d,0xc5005c3f091d,0xc3005c40091c,0xc6005d41091c,0xc0005c41091b]
  | 85 => #[0xc3005d42091b,0xbd005d42091a,0xc20065420a1a,0xbf0065430a19,0xc20066440a19,0xbd0066440a18,0xb70066440a17,0xba0066450a17,0xb2006e450b15,0xad006d450b14,0xb0006e460b14,0xaa006e460b13,0xa4006d460b12,0x9f006c460b11,0x9b0072460c10,0x960070460c0f,0x90006f460c0e,0x8a006d460c0d,0x800068450c0c,0x7c0069450d0b,0x760066450d0a,0x6b005e440d09,0x65005b440d08,0x5f0057440d07,0x4d0049430d05,0x240024410e01,0x3d0f01,0x3b0f03,0x380f06,0x361009,0x34100a,0x32100c,0x31100d,0x30100e,0x2f110f,0x2e1110,0xa1006c22161e,0xa5006f23161e,0x9e006c24161d,0xa2006f25161d,0x97006825161c,0x9b006c26161c,0x9f007026171c,0x98006c27171b,0x9c007028171b,0x91006828171a,0x95006c29171a,0x8e00682a1719,0x93006c2b1719,0x8c00682c1718,0x8600642d1717,0x8b00692e1717,0x7f00602e1716,0x79005c2f1715,0x810064301815,0x75005b301814,0x7b0060311814,0x74005d321813,0x680053321812,0x6e0059331812,0x680055341811,0x630051351810,0x5d004d36180f,0x58004937180e]
  | 86 => #[0x54004838190d,0x46003c38190c,0x3800323b1909,0x2700213b1908,0x23001f3c1907,0x22001e3d1906,0x3d1905,0x3f1a01,0x32002f3f1a05,0x3e003a3f1a06,0x4800443f1a07,0x53004e3f1b08,0x5d00563f1b09,0x6000583e1b0a,0x6a00603e1b0b,0x7300683e1b0c,0x6d00623d1b0c,0x77006a3d1b0d,0x8100723d1b0e,0x8500743c1b0f,0x8900773b1b10,0x8e007a3a1b11,0x9800813a1b12,0x93007d391b12,0xa20086381b14,0xa40089381c14,0xa9008c371c15,0xb80095361c17,0xb40092351c17,0xc00098331c19,0xbd0095321c19,0xc30098311c1a,0xc9009c301c1b,0xc600992f1c1b,0xd0009f2f1c1c,0xcc009c2e1c1c,0xd3009f2d1c1d,0xcf009c2c1c1d,0xcc00992b1c1d,0xd600a02b1c1e,0xd3009d2a1c1e,0xd2009e291d1e,0xcc0096241d1f,0xc90093231d1f,0xbd008c231d1e,0xb90089221d1e,0xe900c54c1d15,0xf200ca4d1d16,0xf700cc4c1d17,0xfa00ce4d1d17,0x10100d14d1d18,0xff00cf4c1d18,0x10600d34c1d19,0x10e00d64c1d1a,0x11500d94c1d1b,0x11300d74b1d1b,0x11b00da4b1d1c,0x12000db4a1d1d,0x11e00da491d1d,0x12600dd491d1e,0x12400db481d1e,0x11f00d3421c1f,0x11d00d2411c1f,0x11b00d0401c1f]
  | 87 => #[0x11800cf3f1c1f,0x11000cc3f1c1e,0x10d00ca3e1c1e,0x10b00c83d1c1e,0x10000c23c1c1d,0xfd00c03b1c1d,0xf400bc3b1c1c,0xf200ba3a1c1c,0xe600b3391c1b,0xdd00af391c1a,0xce00a4371c19,0xba0096371b17,0xad008c361b16,0xa30086361b15,0x99007f361b14,0x8f0077361b13,0x85006f361b12,0x7a0067361b11,0x6f005e361b10,0x630053361b0f,0x69005a371b0f,0x5d004f371b0e,0x4e0042371a0d,0x1b0015391a09,0x391a08,0x391a07,0x3a1a06,0x3b1a05,0x3b1a04,0x450044431903,0x7b0074471808,0x90008549180a,0xa300954b180c,0xad009c4c180d,0xbf00a84e180f,0xd000b1501711,0xd800b5511712,0xea00bd531714,0xf200c1541715,0x13800bf5a151f,0x13300b859141f,0x13200b858141f,0x12f00b158131f,0x12d00b057131f,0x12500b056131e,0x12300b055131e,0x11b00b054131d,0x11600a953121d,0x10e00a852121c,0x10c00a851121c,0x10600a851121b,0x10400a850121b,0xfe00a750121a,0xfc00a74f121a,0xf600a64f1219,0xf1009f4e1119,0xef009f4d1119,0xe9009e4d1118,0xe7009e4c1118,0xe1009d4c1117,0xde009c4b1117,0xd6009a4a1116,0xd000984a1115,0xcd0097491115]
  | 88 => #[0xc70096491114,0xc40094481114,0xbc008e481013,0xb3008a471012,0xa90086461011,0xa00081451010,0x99007e45100f,0x8f007744100e,0x83006e430f0d,0x7d006a430f0c,0x5e0053410f09,0x57004e410f08,0x4f0048410f07,0x3f003a400e06,0x360032400e05,0x2d002b400e04,0x3d0037400c06,0x45003d400c07,0x4d0043400c08,0x550048400c09,0x5c004d400c0a,0x610052410c0a,0x670053410b0b,0x6d0057410b0c,0x78005d420b0d,0x7f0060420b0e,0x850062420b0f,0x890065430b0f,0x8f0066430b10,0x950063440a11,0x9b0064440a12,0x9e0065450a12,0xa40065450a13,0xac0066460a14,0xb50066470a15,0xbc0067480a16,0xbe0066480917,0xc0006c490917,0xc700724a0918,0xcf00784b0919,0xd1007d4c0919,0xd5007d4c091a,0xd200824d081a,0xd900874e081b,0xdf008c4f081c,0xe1009050081c,0xe5009050081d,0xdf009551071d,0xe1009952071d,0xe800a154071e,0xed00a555071f,0xe400a956061f,0xe600ad57061f,0xda00b158051f,0xdc00b559051f,0xca00b559041e,0xc900b559041d,0xb500b559031c,0xb100b158031c,0xb100b158031b,0xb100b158031a,0xad00ad57021a,0xad00ad570219,0xa900a9560218]
  | 89 => #[0xa100a1540115,0x9d009d530114,0x66006648000a,0x580058460007,0x240024410002,0x320211,0x320212,0x310213,0x310214,0x310215,0x310216,0x310317,0x130001310318,0x270006310319,0x3e0011310419,0x50001832041a,0x58001a32041b,0x5f001d32041c,0x65001f33041c,0x6b002133041d,0x7d002c34051d,0x8b003036051e,0x9a003b37061e,0x9f003c37061f,0xa2003c38061f,0xa6003d39061f,0xa9003e3a061f,0xb800493c071f,0xbb00493d071f,0xbe004a3e071f,0xc1004a3f071f,0xc400533f081e,0xc7005440081e,0xc9005441081e,0xc7005442081d,0xd0005d43091d,0xcd005d44091c,0xca005d45091b,0xc5005d45091a,0xcc0066460a1a,0xc70066460a19,0xca0067470a19,0xc40067470a18,0xbf0066470a17,0xbb006f480b15,0xb5006f480b14,0xb0006f480b13,0xaa006f480b12,0xa5006e480b11,0xa20075480c10,0x9c0074480c0f,0x990072470c0f,0x930071470c0e,0x8e0070470c0d,0x88006e470c0c,0x80006c460d0b,0x7a006a460d0a,0x700063450d09,0x6a005f450d08,0x65005c450d07,0x590053440d06,0x480045430e04,0x3a0f04,0x390f05]
  | 90 => #[0x370f07,0x361008,0x351009,0x33100b,0xa4006b21151f,0xa8006e22151f,0xac007322161f,0xa9007324161e,0xad007625161e,0xa6007326161d,0xaa007627161d,0xa4007328161c,0xab007a29171c,0xa0007329171b,0xa500772a171b,0x9e00732b171a,0x9800702c1719,0x9c00742d1719,0x9600702e1718,0x9a00742f1718,0x90006d2f1717,0x940071301717,0x8e006e311716,0x830066311715,0x8b006d321815,0x85006a331814,0x7f0067341813,0x7a0063351812,0x740060361811,0x6f005d371810,0x6a005a38180f,0x65005739180e,0x4f00473c190a,0x43003c3c1909,0x35002f3c1908,0x33002e3d1907,0x22001f3e1905,0x600053e1904,0x3f1a02,0x1400123f1a03,0x2500233f1a04,0x32002f3e1a06,0x3f003a3e1a07,0x4b00463e1b08,0x4e00473d1b09,0x5900513d1b0a,0x5d00533c1b0b,0x67005c3c1b0c,0x6100563b1b0c,0x6c005f3b1b0d,0x7600673b1b0e,0x7f006d391b10,0x890075391b11,0x8a0074371b12,0x97007d351c14,0xa30084331c16,0xad008b331c17,0xa90088321c17,0xaf008b311c18,0xb5008f301c19,0xb1008b2f1c19,0xb8008f2e1c1a,0xbf00922d1c1b,0xbb008f2c1c1b]
  | 91 => #[0xc500962c1c1c,0xc200932b1c1c,0xbe00902a1c1c,0xc900972a1c1d,0xc80095261d1e,0xc50090221d1f,0xc1008d211d1f,0xb60085211d1e,0xb20082201d1e,0xe400c14a1d15,0xec00c54a1d16,0xf300c94a1d17,0xfa00cc4a1d18,0x10200d04a1d19,0x10000ce491d19,0x10700d1491d1a,0x10f00d4491d1b,0x10d00d3481d1b,0x11500d6481d1c,0x11300d5471d1c,0x11b00d8471d1d,0x11900d6461d1d,0x11d00d6441d1e,0x11300cb3d1c1f,0x11000ca3c1c1f,0x10e00c83b1c1f,0x10500c43b1c1e,0x10300c23a1c1e,0x10000c0391c1e,0xf400ba381c1d,0xf200b8371c1d,0xe900b3371c1c,0xda00a9351c1b,0xd000a4351c1a,0xc4009b341c19,0xae008c341b17,0xa50085341b16,0x9b007e341b15,0x96007a331b15,0x900076341b14,0x86006e341b13,0x7a0065341b12,0x6f005c341b11,0x620051341b10,0x540046341b0f,0x5c004d351b0f,0x4d0040351b0e,0x3a002f351a0d,0x180010361a0b,0x381a09,0x381a08,0x391a06,0x3a1a05,0x3b1a03,0x3d1901,0x240024411701,0x640060451706,0x810078471709,0x9e008f4a160c,0x11f00b758141c,0x11c00b158131c,0x12d00b559121f,0x12b00b158121f,0x12800b158111f]
  | 92 => #[0x12600ad57111f,0x12400a956111f,0x11f00a956111e,0x11d00a555111e,0x11700a154101e,0x11200a154101d,0x110009d53101d,0x10e009952101d,0x108009952101c,0x106009951101c,0xfe009950101b,0xfb0091500f1b,0xf300914f0f1a,0xec00914e0f19,0xe900914d0f19,0xd9008f4b0f17,0xd600884b0e17,0xce00874a0e16,0xc800874a0e15,0xc60086490e15,0xc00085490e14,0xbd0084480e14,0xb70083480e13,0xaf0081470e12,0xac007f460e12,0xa30078460d11,0x9a0075450d10,0x940073450d0f,0x910070440d0f,0x8a006e440d0e,0x800068430d0d,0x7a0065430d0c,0x6d005b420c0b,0x670057420c0a,0x5a004e410c09,0x530049410c08,0x4c0044410c07,0x45003f410c06,0x3c0036400b06,0x34002f400b05,0x2b0028400b04,0x3f0a02,0x3f0a03,0x1700143f0a04,0x24001f3f0a05,0x2f00283f0a06,0x2d00263f0906,0x36002d3f0907,0x3f00343f0908,0x4700393f0909,0x4f003e3f090a,0x5600423f090b,0x5d00463f090c,0x62004640080c,0x68004940080d,0x6e004b40080e,0x74004c40080f,0x79004e41080f,0x7f004f410810,0x840050410811,0x840049420711,0x8a004a420712,0x92004a430713,0x97004a430714]
  | 93 => #[0x9b004a440714,0x9f004a440715,0xa20050450715,0xa90058460617,0xb0005f470618,0xb60066480619,0xb9006c490619,0xbc006c49061a,0xb700724a051a,0xba00724a051b,0xbc00784b051b,0xbf00784b051c,0xc1007d4c051c,0xc600824d051d,0xb900824d041d,0xbb00874e041d,0xbe008c4f041e,0xc0009050041e,0xc1009551041e,0xc3009551041f,0xaf009952031f,0xb0009d53031f,0xb000a154031f,0xa500a555021f,0xa900a956021f,0xa900a956011e,0xa100a1540019,0x7d007d4c000f,0x7800784b000d,0x7200724a000c,0x6c006c49000b,0x5f005f470009,0x3e003e430104,0x360309,0x32040e,0x310410,0x300411,0x300511,0x300512,0x2f0512,0x2f0513,0x2f0514,0x2e0515,0x2e0615,0x2e0616,0x2100072e0617,0x3400102e0618,0x4200162e0619,0x4e001f2e0719,0x5900252e071a,0x6300292e071b,0x69002d2f071b,0x7200302f071c,0x7f003630071d,0x88003e30081d,0x8c004031081d,0x93004331081e,0x97004532081e,0xa3004f33091e,0xaa005033091f,0xad005234091f,0xb1005335091f,0xb4005536091f,0xc1005f380a1f]
  | 94 => #[0xc50060390a1f,0xc800613a0a1f,0xcb00623b0a1f,0xca006a3b0b1e,0xcd006b3c0b1e,0xd0006c3d0b1e,0xcd006c3e0b1d,0xd0006d3f0b1d,0xd20075400c1c,0xd50075410c1c,0xcf0075410c1b,0xd10076420c1b,0xcb0075420c1a,0xcb007d430d19,0xc8007d440d18,0xc2007c440d17,0xc4007d450d17,0xbe007c450d16,0xbb0081450e15,0xb50080450e14,0xb20080460e13,0xa6007d460e11,0x9f007b460e10,0x9b007d460f0f,0x95007a460f0e,0x6e0063441009,0x68005f441008,0x62005a441007,0x4f004b431005,0x3d1101,0x3c1102,0x3b1103,0x3a1104,0x391205,0x381206,0x371207,0x361208,0x351209,0x34120a,0x33120b,0x32130c,0x31130d,0x30130e,0x2f130f,0x2e1310,0x1200052c1312,0xa9007522181e,0xa5007424181d,0x9e007025181c,0xa2007426181c,0x97006c26181b,0x9e007427191b,0x97006f28191a,0x95006f2a1919,0x8e006b2b1918,0x92006f2c1918,0x8700672c1917,0x8c006b2d1917,0x8500672e1916,0x7e00632f1915,0x78005e301914,0x7d0063311914,0x73005d311a13,0x6d0058321a12]
  | 95 => #[0x73005e331a12,0x6d005a341a11,0x670055351a10,0x610051361a0f,0x5b004d371a0e,0x48003e381a0c,0x2600223c1b07,0x2400213d1b06,0x100003d1b05,0x3f1b01,0x3f1b02,0x1400133f1b03,0x1500143f1c03,0x2600243f1c04,0x3300313f1c05,0x3400303e1c06,0x40003c3e1c07,0x4c00473e1c08,0x4f00483d1c09,0x5a00523d1c0a,0x5e00553c1c0b,0x68005e3c1c0c,0x6200573b1c0c,0x6d00613b1c0d,0x7700693b1c0e,0x81006f391c10,0x8b0077391c11,0x8b0076371c12,0xa50087331d16,0xaf008e331d17,0xab008a321d17,0xb1008e311d18,0xb80092301d19,0xb4008e2f1d19,0xba00922e1d1a,0xb7008f2d1d1a,0xc100962d1d1b,0xbd00932c1d1b,0xc400962b1d1c,0xc100932a1d1c,0xc80097291d1d,0xc40094281d1d,0xc40091211e1f,0xc1008e201e1f,0xb50085201e1e,0xb90089211e1e,0xad0080211e1d,0xb10084221e1d,0xa4007b221e1c,0xa8007f231e1c,0x9c0076231e1b,0x940070241e1a,0x540052431d05,0x6e0069451d07,0x75006f451d08,0x810079461d09,0x88007f461d0a,0x8c0083471d0a,0x930089471d0b,0x9a008e471d0c,0x9e0091481d0c,0xa50097481d0d,0xac009c481d0e,0xb600a4491d0f]
  | 96 => #[0xbd00a8491d10,0xc400ad491d11,0xce00b44a1d12,0xd600b94a1d13,0xdd00bd4a1d14,0x10b00d0481c1b,0x11300d2481c1c,0x11100d1471c1c,0x11800d4471c1d,0x11600d3461c1d,0x11a00d3441c1e,0x11600cd3e1c1f,0x11100c73d1b1f,0x10e00c63c1b1f,0x10b00c43b1b1f,0x10300c13b1b1e,0x10000bf3a1b1e,0xfe00bd391b1e,0xf200b7381b1d,0xef00b4371b1d,0xe600b0371b1c,0xd500a3351a1b,0xcc009e351a1a,0xc30098351a19,0xbf0095341a19,0xb6008f341a18,0xac0089341a17,0x940077331a15,0x89006f331a14,0x7c0064331913,0x71005b331912,0x760061341912,0x6b0057341911,0x5e004d341910,0x50004134190f,0x58004835190f,0x49003c35190e,0x38002d35190d,0x13000b36190b,0x381809,0x381808,0x391807,0x391806,0x3a1806,0x3a1805,0x3b1804,0x3b1803,0x3d1801]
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
  k < 6192 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6176 : ∀ i : Fin 16, validPacked (6176+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6192) : validPacked i := by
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
  have hh := validCert_6176 ⟨i-6176,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,16,456,24⟩
def refs0 : Array ℕ := #[0xf000e000d000c000b000a0009000800070006000500040003000200010000,0x1d001c001b001a001900180017001600160015001400140013001200110010,0x2b002a002a00290028002700260025002400230023002200210020001f001e,0x310031003100310031003000300030002f002f002e002e002e002d002c002c,0x38003700370036003500350035003400330032003200320032003100310031,0x430042004100400040003f003f003e003d003d003c003b003a003a00390038,0x5200510050004f004e004d004c004b004b004a004900480047004600450044,0x5f005e005d005c005b005b005a005900580058005700560055005400540053,0x6d006c006c006b006a00690068006700660065006400630062006100600060,0x79007900780077007600750074007300730072007100710070006f006e006e,0x8300820081008100800080007f007f007e007e007d007c007c007b007b007a,0x8c008b008b008a008a00890089008800870086008600850085008400840083,0x930092009200910091009100900090008f008e008e008e008d008d008d008c,0x9c009b009b009a009a00990098009700960096009500950094009400940093,0xa700a700a600a500a400a300a200a100a100a000a0009f009e009e009d009d,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b800b7,0xd100d100d000d000cf00ce00ce00cd00cc00cb00ca00ca00c900c800c700c6,0xdb00da00da00d900d800d800d700d700d600d600d600d500d500d400d300d2,0xe100e000e000e000df00df00de00de00dd00dd00dd00dd00dc00db00db00db,0xeb00eb00ea00e900e900e800e800e700e600e500e500e400e400e300e300e2,0xf800f700f600f500f400f300f200f200f100f000ef00ef00ee00ee00ed00ec,0x10501040103010201010101010000ff00fe00fd00fd00fc00fb00fb00fa00f9,0x11201110110010f010e010e010d010c010b010b010a01090108010701070106,0x11f011e011e011d011c011b011a011901180117011601150114011301120112,0x12c012c012b012a012901280127012601260125012401230122012101200120,0x13b013a013a0139013801370136013501340133013201310130012f012e012d,0x1410141014101410141014001400140013f013f013f013f013e013d013c013c,0x146014501450144014301430143014301420142014201420141014101410141,0x153015201510150014f014e014e014d014c014b014a014a0149014901480147,0x16201610160015f015e015d015c015b015a0159015801570156015601550154,0x1700170016f016e016d016d016c016b016a0169016801670166016501640163,0x17d017c017c017b017a01790178017701760175017401740173017201710170,0x18a018a018901880187018601860185018401830182018201810180017f017e,0x1960195019401940193019201910190018f018e018e018d018d018c018c018b,0x1a001a001a0019f019f019e019e019d019c019b019b019a0199019801970197,0x1a801a701a701a601a601a601a501a501a401a301a301a301a201a201a101a1,0x1b001af01ae01ad01ad01ac01ac01ac01ab01ab01aa01aa01a901a901a901a8,0x1bf01bf01be01bd01bc01bb01ba01b901b801b701b601b501b401b301b201b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x1dc01db01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce,0x1e901e901e801e701e601e501e401e301e201e101e001e001df01de01dd01dd,0x1f301f201f201f101f001f001ef01ef01ee01ee01ed01ec01ec01eb01eb01ea,0x1f901f801f801f801f701f701f601f601f501f401f401f401f401f301f301f3,0x202020102010200020001ff01ff01fe01fd01fc01fc01fb01fb01fa01fa01f9,0x20e020d020c020b020b020a020a020902080207020602050204020302030202,0x21902190218021702160216021502140214021302130212021102110210020f,0x22502240223022202210220021f021f021e021d021c021b021b021a]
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

def localPhase1 : Phase := ⟨144,16,456,24⟩
def refs1 : Array ℕ := #[0x227000e000e000c000b02260009000900070006000500040003000200010000,0x1d001d001b022c022b00180018022a00160015022900140013022800110010,0x2c002a002a002a0028002800260026002400240023022e002200200020022d,0x310031003100310031003000300030002f002f002f002e002e002d002d002c,0x38003800370036003600350035003500330032003200320032003200310031,0x23600420042023502350234003f003f023302330232023102300230003a022f,0x520052023e004f023d023c023b023a004b0239004a00480238004700450237,0x5f005e005d0241005b005b005a00590058005800570056005502400054023f,0x248024702470246024502440068006700660243006300630062024200600060,0x255025402530252025102500250024f024f024e024d024c024b024a02490249,0x840260025f025f025e025e025d025d025c025c025b025a0259025802570256,0x8d026602660265008b008b008b008a02640263008700870086026202610261,0x2690269009302680268026802680268026702670267008f008f008f008e008e,0x270009b026f026e026e00980098026d026c026c026b026b026a026a026a0269,0xa7027600a600a500a400a3027500a1027400a00273009f02720272009d0271,0xb700b600b500b400b200b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc500c400c300c200c100c000bf00bf00be00bd00bc00bb00ba00b900b800b7,0x27b027b027a027a00cf0279027900cd027800cb00ca00ca00c9027700c700c6,0x28202810281028102800280027f027f027e027e027e027d027d00d300d3027c,0x2870286028600e100e100e000e000e002850285028502840284028302830282,0x28c00ec00ec028b028b028a028a00e902890288028800e600e600e500e500e4,0x29702960296029502950294029302930292029102900290028f028f028e028d,0x2a202a102a0029f029e029e029d029c029c029b029b029a0299029902980298,0x11201110110010f010e010e02a8010c010b010b02a702a602a502a402a402a3,0x11f02ac011e011d02ab011b011a011a011801170116011502aa011302a90112,0x2b4012c02b3012b012902b2012802b1012602b002af0124012202ae02ad0120,0x13b013a013a013901380138013602b601340134013301310131012f012e02b5,0x1410141014101410141014001400140013f013f013f013f013e013d013c013c,0x14702b701450144014301430143014301420142014201420141014101410141,0x15302bb01520150015002ba02ba014e014c014c02b902b902b8014901490147,0x2c30162016002c202c1015e02c002bf015b0159015902be02bd02bd02bc0155,0x1700170016f016e016d016d016c016b016a02c6016802c5016602c401650163,0x2cc02cb02cb02ca02c902c80177017701760175017402c70173017201710170,0x2d802d702d602d502d402d302d302d202d202d102d002d002cf018002ce02cd,0x19802e402e3019502e202e102e002df02de02de02de02dd02dc02db02da02d9,0x1a201a201a101a101a002ea02ea02e902e802e7019c019c019b02e602e502e5,0x2ee02ee02ee02ed02ec02ec02ec02ec02eb02eb02eb01a401a401a301a301a3,0x2f501ae01ae02f402f402f302f302f202f102f102f002f002ef02ef02ef02ee,0x1bf01bf01be01bd01bc01bb02f701b901b801b701b602f601b301b301b101b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x1dc01db01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce,0x1e902fd01e701e702fc01e401e401e201e202fb01e002fa01df02f901dd02f8,0x306030503050305030403040303030201ed030103010300030002ff02ff02fe,0x1fb01fa01fa01f901f901f801f801f803080308030801f501f5030703070306,0x30e030d030d030c030c030b030b0200030a030901fd01fd01fc01fc01fc01fb,0x31a031903190318031703160315031503140313031203110310030f030f030e,0x32503250324032303220322032103200320031f031f031e031d031c031b031b,0x22502240222022202210329021f021f032803270326021b021b021a]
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

def localPhase2 : Phase := ⟨128,32,480,24⟩
def refs2 : Array ℕ := #[0x339033803370336033503340333033203310330032f032e032d032c032b032a,0x34503450344034403430342034203410340033f033e033d033c033b033a033a,0x38034d034d034d034c034c034b034b034a034a034903480348034703470346,0x34f034f034f00330033034e034e034e00350035003500360036003700380038,0x3550354035403530352035203520351035003500350035003500350034f034f,0x36203610360035f035e035d035d035c035b035a035903580357035603560355,0x37103710370036f036e036d036c036b036a0369036803670366036503640363,0x37f037e037d037c037b037b037a037903780378037703760375037403730372,0x38c038b038a03890388038703860386038503840383038203810380037f037f,0x39803980397039703960395039403930393039203910390038f038e038d038d,0x3a303a203a103a103a003a0039f039f039e039d039c039b039b039a039a0399,0x3ad03ac03ab03ab03ab03aa03aa03a903a803a703a703a603a603a503a403a4,0x3b403b403b403b303b303b203b203b203b103b003b003b003af03af03ae03ad,0x3be03bd03bd03bc03bc03bb03bb03ba03b903b903b803b703b603b503b503b4,0x3cc03cb03ca03c903c803c803c703c603c503c403c303c203c103c103c003bf,0x3db03da03d903d803d703d603d503d403d303d203d103d003cf03ce03ce03cd,0x3ea03e903e803e703e603e503e403e403e303e203e103e003df03de03dd03dc,0xd100d103f200d003f100ce00ce00cd00cd03f003ef03ee03ed03ec03eb03eb,0x3f803f703f703f703f603f603f503f503f403f403f400d500d500d400d403f3,0x40003ff03ff03fe03fe03fd03fd03fc03fb03fb03fb03fa03fa03f903f903f9,0x40a040904080407040704060406040504040403040304020402040104010400,0x41704160415041404130412041104110410040f040e040e040d040d040c040b,0x423042204210420041f041f041e041d041d041c041c041b041a041a04190418,0x430042f042e042d042c042c042b042a04290429042804270426042504250424,0x43e043d043c043b043a04390438043804370436043504340433043204310430,0x44c044c044b044a04490448044704460446044504440443044204410440043f,0x2b7045704570456045504550454045404530453045204510450044f044e044d,0x459045904590459045904590459045904580143014301430144014501450145,0x45e045e045e045d045c045c045b045b045a045a045a045a045a045a045a045a,0x46b046a0469046804680467046604660465046404630462046104600460045f,0x47a04790478047704760475047404730472047104710470046f046e046d046c,0x4880488048704860485048504840483048204810480047f047e047d047c047b,0x4950494049404930492049104900490048f048e048d048c048b048a04890488,0x4a004a0049f049e049d049c049c049b049b049a049904990498049704960496,0x4af04ae04ae04ad04ac04ab04aa04a904a804a704a604a504a404a304a204a1,0x4ba04b904b904b804b804b704b704b604b504b404b404b304b204b104b004b0,0x4c004c004c004bf04bf04be04be04be04bd04bc04bc04bc04bb04bb04ba04ba,0x4c804c704c604c504c504c404c404c404c304c304c204c204c104c104c104c0,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b604cd04cc04cb04ca04c9,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce01c0,0x1dc01db04e501da01d904e401d704e304e204e104e004df04de04dd04dc04db,0x2fd02fd01e704e702fc01e404e601e201e202fb01e002fa01df02f901dd02f8,0x30603050305030503040304030303030301030103010300030002ff02ff04e8,0x4ed04ec04ec04eb04eb04eb04ea04ea04e903080308030801f5030703070307,0x30e04f504f504f404f404f304f304f204f104f004f004ef04ef04ee04ee04ed,0x4f904f804f804f704f603160315031503140313031203110310030f030f030e,0x50405040503050205010501050004ff04ff04fe04fe04fd04fc04fb04fa04fa,0x32a032a050f050e050d050d050c050b050a050a050905080507050605060505]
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

def localPhase3 : Phase := ⟨128,32,504,24⟩
def refs3 : Array ℕ := #[0x51e051d051c051b051a051905180517051605150514048d0513051205110510,0x52a052a052905290528052705270526052505240523052205210520051f051f,0x52f052e052e052e003c003c003d003d003e003e003f052d052d052c052c052b,0x53305330533053305330532053205320531053105310352035205300354052f,0x539053805380537053605360536053605350535053405340534053405330533,0x54705460545054405430542054205410540053f053e053d053c053b053b053a,0x5560556055505540553055205510550054f054e054d054c054b054a05490548,0x56405630562056105600560055f055e055d055d055c055b055a055905580557,0x570056f056f056e056d056c056b056b056a0569056805670566056505640564,0x57d057d057c057c057b057a0579057805770576057505740573057205710571,0x588058705860586058505850584058305820582058105800580057f057f057e,0x5920591059005900590058f058f058e058d058c058c058b058b058a05890589,0x599059905990598059805970597059705960595059505950594059405930592,0x5a305a205a205a105a105a005a005a0059f059e059d059c059b059a059a0599,0x5b005b005af05ae05ad05ad05ac05ab05aa05a905a805a705a605a605a505a4,0x3dc05be05bd05bc05bb05ba05b905b805b705b605b505b405b305b205b205b1,0x3ea03e903e803e703e603e503e403e403e303e203e103e003df03de03dd03dc,0x5c605c605c505c405c305c205c205c100cc00cb05c000ca05bf00c800c700c7,0x5cf05ce05ce05ce05cd05cd05cc05cc05cb05ca05ca05c905c905c805c805c7,0x5d705d605d605d505d505d405d405d405d305d205d205d105d105d005d005d0,0x5e105e005df05de05de05dd05dd05dc05db05da05da05d905d905d805d805d7,0x57e05ed05ec05eb05ea05e905e805e805e705e605e505e505e405e405e305e2,0x5f805f805f705f605f505f505f405f305f305f205f205f105f005f005ef05ee,0x60205630562060105600560060005ff05fe05fe05fd05fc05fb05fa05fa05f9,0x60f060e060d060c060b060a0609060906080607060603830605060406030602,0x61e061d061c061b061a06190618061706170616061506140613061206110610,0x62a06290629062806270627062606260625062506240623062206210620061f,0x62d062d062d062c062c062c062c062c045c045c045c045c045d045e062b062b,0x631063106310630062f062f062f062f062e062d062d062d062d062d062d062d,0x63e063d063c063b063b063a0639063906380637063606350634063306330632,0x64d064c064b064a06490648064706460645064406440643064206410640063f,0x65b065b065a06590658065806570656065506540653065206510650064f064e,0x6680667066706660665066406630663066206610660065f065e065d065c065b,0x6730673067206710670066f066f066e066e066d066c066c066b066a06690669,0x68106800680067f067e067d067c067b067a06790678067706760675067404f9,0x68c068b068b068a068a06890689068806870686068606850684068306820682,0x4c004c004c006910691069006900690068f068e068e068e068d068d068c068c,0x69606950694069306930692069204c404c304c304c204c204c104c104c104c0,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906980697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0x1dc01db04e501da01d904e401d704e304e204e104e004df04de04dd04dc04db,0x6a602fd01e704e702fc01e404e601e201e202fb01e002fa01df02f901dd02f8,0x6ae06ad06ad06ad06ac06ac06ab06ab06aa06aa06aa06a906a906a806a806a7,0x4ed04ec04ec04eb04eb04eb04ea04ea04e906b106b106b106b006af06af06af,0x6b906b806b806b706b706b606b606b506b406b306b306b206b204ee04ee04ed,0x6c506c406c406c306c206c106c006c006bf06be06bd06bc06bb06ba06ba06b9,0x6d006d006cf06ce06cd06cd06cc06cb06cb06ca06ca06c906c806c706c606c6,0x510051006db06da06d906d906d806d706d606d606d506d406d306d206d206d1]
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

def localPhase4 : Phase := ⟨128,32,528,24⟩
def refs4 : Array ℕ := #[0x6ea06e906e806e706e606e506e406e306e206e106e0017406df06de06dd06dc,0x6f406f40046004606f30049004906f206f106f006ef06ee06ed06ec06eb06eb,0x53806fc06fb06fb06fa06fa06f906f906f806f8035c06f706f706f606f606f5,0x700070007000700070006ff06ff06ff06fe06fe06fe0536053606fd05380538,0x706070507050704070307030703070307020702070207020702070207010700,0x713071207110710070f070e070e070d070c070b070a07090708070707070706,0x722072207210720071f071e071d071c071b071a071907180717071607150714,0x430042f042e072c042c042c072b042a072a0729072807270726072507240723,0x73a07390739073807370736073507340733073207310730072f072e072d072d,0x7480748074707470746074507440743074207410740073f073e073d073c073b,0x752075107500750074f074f074e074d074c074c074b074a074a074907490417,0x75c075b075a075a075a07590759075807570756075607550755075407530753,0x7620762076207610761076007600760075f075e075e075e075d075d075c075c,0x76c076b076b076a076a07690769076907680768076707660765076407640763,0x5b005b005af05ae05ad05ad05ac05ab0773077207710770076f076f076e076d,0x3db03da03d903d803d703d603d503d405b705b605b505b405b305b205b205b1,0x7810780077f077e077d077c077b00bf00be077a077907780777077607750774,0x78f078e078d078c078b078a078a078907880787078607850784078307820782,0x798079707970797079607960795079507940793079307920792079107910790,0x7a0079f079f079e079e079d079d079d079c079b079b079a079a079907990799,0x7a907a907a807a707a707a607a607a507a407a307a307a207a207a107a107a0,0x7b507b407b307b207b107b007af07af07ae07ae07ad07ad07ac07ac07ab07aa,0x7bf07bf07be07bd07bc07bc07bb07ba07ba07b907b907b807b707b707b60398,0x7cc07cb07ca07c907c807c807c707c607c507c507c407c307c207c107c107c0,0x7da07d907d807d707d607d507d407d407d307d207d107d007cf07ce07cd07cc,0x7e807e807e707e607e507e407e307e207e207e107e007df07de07dd07dc07db,0x63207f107f107f007ef07ef0464046407ee07ee046607ed07ec07eb07ea07e9,0x7f207f207f207f207f2062e062e062e062f062f062f062f0630063106310631,0x7f607f607f607f507f407f407f407f307f207f207f207f207f207f207f207f2,0x803080208010800080007ff07fe07fe07fd07fc07fb07fa07f907f807f807f7,0x81208110810080f080e080d080c080b080a0809080908080807080608050804,0x32a032a050f050e050d050d081b050b081a0819081808170816081508140813,0x8250824082408230822082108200820081f081e0004081d081c032c032b032a,0x21002100211082e082d082c082c082b082b082a082908290828082708260826,0x83c083b083b083a0839083808370836083508340833083208310830082f031a,0x68c068b068b068a068a0689068906880687068606860840083f083e083d083d,0x84708470847084608460845084508450844084308430843084208420841068c,0x6960695069406930693069206920692084a084a084908490848084808480847,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906980697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0x85208510850084f084e084d084c01d6084b04e104e004df04de04dd04dc04db,0x6a606a6085f085e085d085c085b085a085a0859085808570856085508540853,0x862086108610861086006ac06ab06ab06aa06aa06aa06a906a906a806a806a7,0x86a086908690868086808680867086708660865086508650864086308630863,0x873087208720871087108700870086f086e086d086d086c086c086b086b086a,0x4a1087e087e087d087c087b087a087a08790878087708760875087408740873,0x8890889088808870886088608850884088408830883088208810880087f087f,0x6dc0488048704860485048508910890088f088f088e088d088c088b088b088a]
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

def localPhase5 : Phase := ⟨160,16,456,24⟩
def refs5 : Array ℕ := #[0x2270894000e000c089302260009000900070892000500050003000200010000,0x89a001d0899022c022b08980018022a022a0897022902290896022808950011,0x2c08a0002a002a089f0028089e0026089d00240024022e0022089c0020089b,0x320032003100320032003000300030002f002f002f002f002e002d002d002c,0x22f0038003808a20036003600360035034e08a108a100320032003200320032,0x8a908a808a808a7023508a60234023408a508a508a4023108a302300230022f,0x8b2005208b108b008af08ae023b08ad023a0239023908ac0238023808ab08aa,0x5f005e005d0241005b005b08b6005908b5005808b4005608b302400240023f,0x8be08bd08bd08bc08bb08ba08b908b808b70243006300630062024200600060,0x8c908c908c808c708c608c508c508c408c408c308c2024d08c108c008bf08bf,0x26208d408d4026008d308d208d108d008cf08ce08cd08cc08cc08cb08cb08ca,0x8f08d908d808d8026602660265026508d708d702640264026308d608d508d5,0x8de08de08de08dd08dd08dc08dc08dc08db08da08da08da026702670267008f,0x8e4026f026f08e308e308e208e2026d08e108e108e008e008df08df08df08de,0xa7027600a600a500a300a3027500a1027400a00273009f0272027202710271,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0x8e600c400c308e500c100c000bf00bf00be00bd00bc00bb00ba00b900b800b7,0x8ed08ed027a08ec08eb027908ea08e9027808e800ca08e700c9027700c600c6,0x8f608f508f408f408f308f308f208f208f108f108f108f008f008ef08ef08ee,0x8fa08f908f9028702870286028600e108f808f808f708f708f708f608f608f6,0x8ff08ff028d08fe08fe08fd08fd028b08fc08fb08fb028902890288028800e6,0x9090908090709060906090509050294090409030902090209010901090008ff,0x91609150914091309120912091109100910090f090e090d090c090c090b090a,0x11201110110010f010e091a02a8010c010b091902a702a602a5091809180917,0x91e02ac011e091d02ab011b091c011a0118091b0116011502aa011302a90112,0x92202b402b302b3092102b20128092002b102b002af02af091f02ae02ad02ad,0x13b013a013a013901380138013602b6013401340133092401310923012f02b5,0x1410141014101410141014001400140013f013f013f013f013e013d013c013c,0x92502b702b70144014401440143014301420142014201420141014101410141,0x92c092b02bb092a092a092902ba02ba09280928092702b9092602b802b80925,0x2c302c3093302c2093202c102c0093102bf09300930092f092e02bd092d02bc,0x1700170016f016e0939016d0938016b093702c6093602c5093502c402c40934,0x93c093b093b02ca02c902c8017701770176093a02c702c70173017201710170,0x949094909480947094609450944094309430942094109410940093f093e093d,0x2e60952095202e40951095109500950094f094f094e094d094c094b094b094a,0x1a401a301a301a301a20957095609560955095502e802e802e70954095302e6,0x95b095b095b095a095a095a02ed02ed0959095909580958095802eb02eb01a4,0x2f50960096002f4095f02f202f202f2095e095e095d095d095c095c095c095b,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b602f601b3096201b10961,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x1dc01db04e501da01d904e401d701d601d501d401d301d201d101d001cf01ce,0x2fd096404e704e702fc04e604e601e2096302fb01e002fa01df02f901dd02f8,0x96b096a096a096a0969096909680968096709670967096609660965096504e8,0x1fc01fc01fc01fb01fb01fa01fa01f9096d096d096c096c096c096b096b096b,0x9720971097109700970096f096f030c096e096e030a030a030a030901fd01fd,0x97a0830082f0979097909780978097809770977097609750974097309730972,0x32503250984098309820982098109800980097f097f097e097d097d097c097b,0x98a022502240222022209890329021f0988032803270987098609860985]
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

def localPhase6 : Phase := ⟨176,16,456,24⟩
def refs6 : Array ℕ := #[0x98e0894000e098d08930226098c000900070892000500050003098b00010000,0x995089a089909940993089808980992022a0991099002290896098f08950011,0x2c08a008a0002a089f0028089e0026089d00240024022e022e089c089c089b,0x320032003200320032003000300030002f002f002f002f002e002d002d002d,0x997022f022f08a208a208a200360036099608a108a108a108a1003200320032,0x99f099e099e099d08a7099c08a608a6099b08a5099a0999099808a308a30997,0x8b208b208b109a608af09a509a408ad08ad09a309a309a209a109a109a008aa,0x5f005e005d024109ab005b08b609aa08b508b508b409a908b309a8024009a7,0x8be08bd08bd08bc08bb08ba08b908b808b702430063006309ac024200600060,0x9b809b809b709b609b509b409b409b309b209b109b008c209af09ae09ad09ad,0x8d609c409c409c309c209c109c009c009bf09bf09be09bd09bc09bb09ba09b9,0x8da09c809c808d908d908d808d808d809c709c609c608d708d709c509c508d6,0x9cb09cb09cb09ca09ca09ca08dd08dd09c909c908db08db08db08db08da08da,0x8e4026f09d108e308e309d009d009cf08e109ce09cd09cd09cc09cc09cc09cb,0xa7027609d500a500a300a30275027402740273027309d4027209d3027109d2,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a909d6,0x8e600c300c308e509d800c000bf09d700be00bd00bc00bb00ba00b900b800b7,0x9df09df08ec08ec09de08ea08ea09dd09dc09db08e708e709da027700c609d9,0x9e809e709e709e709e609e609e509e509e409e409e409e309e309e209e109e0,0x9ed09ec09ec08fa08fa08f908f9028709eb09ea09ea09ea08f809e909e909e9,0x9f309f309f209f109f109f009f008fe09ef09ee09ee08fc08fc08fb08fb0289,0xa0009ff09ff09fe09fd09fc09fc09fb09fa09f909f809f709f609f509f509f4,0xa0b0a0a0a090a080a070a070a060a050a050a040a040a030a020a020a010a01,0x11201110110010f010e091a02a8010c0919091902a70a0d0a0c091809180917,0x91e0a1002ac091d02ab0a0f091c011a0a0e091b0116011602aa011302a90112,0x92202b40a1602b309210a1502b2092002b10a140a1302af091f0a120a1102ad,0x13b013a013a013901380138013602b6013401340133092401310923012f0a17,0x1410141014101410141014001400140013f013f013f013f013e013d013c013c,0xa1a0a190a190a180a1801440144014401420142014201420141014101410141,0xa210a20092b0a1f0a1f0a1e092909290a1d09280a1c09270a1b092609260a1a,0xa2902c30a280a27093209320a26093109310a2509300a240a23092e0a22092d,0x17001700a2f016e0939093909380a2e09370a2d09360a2c09350a2b02c40a2a,0xa35093b093b0a340a330a320a310a310a30093a02c702c70173017201710170,0xa400a400a3f0a3e0a3d0a3c0a3c0a3b0a3b0a3a0a390a3909400a380a370a36,0x9540a4b0a4a0a4a0a490a490a480a470a460a450a450a440a440a430a420a41,0x95802eb02eb01a401a40a4f0a4f0a4f0a4e0a4e0a4d095509550a4c0a4c0954,0xa520a520a520a510a510a510a51095a0a500a500a5009590959095909580958,0xa5809600a57095f095f0a560a560a56095e0a550a540a540a530a530a530a52,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b602f601b3096209610961,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0xa5901db04e501da01d904e401d701d6084b01d401d301d201d101d001cf01ce,0x96409640a5e0a5e0a5d04e60a5c096309630a5b02fa02fa0a5a02f902f802f8,0xa660a650a650a650a640a640a630a630a620a620a620a610a610a600a600a5f,0x30a030901fd01fd01fc01fc01fc01fb0a690a690a680a68096d0a670a670a67,0xa6f0a6e0a6e0a6d0a6d0a6c097009700a6b0a6b0a6b0a6a096e096e030a030a,0xa760a750a75083208310a740a740a730a720a720a710a710a700a700a700a6f,0xa7f0a7f09840a7e0a7d0a7d0a7c0a7b0a7b0a7a0a7a0a790a780a780a770a77,0x98a02250a8502220a8409890329098809880a830a82098709860a810a80]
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

def localPhase7 : Phase := ⟨160,32,480,24⟩
def refs7 : Array ℕ := #[0xa8b0a8a03380a890a880a870333033303310a86032f032e032d032c032b032a,0xa960a950a940a940a930a920a920a9103410a900a8f033e0a8e0a8d0a8c0a8c,0x380a9d0a9d034d0a9c034c0a9b034b0a9a0a9a034a0a990a990a980a980a97,0x35003500350034e034e034e034e034e00350035003500350036003700370037,0xaa10aa103550aa00aa0035303530a9f0a9e0a9e0a9e0a9e0350035003500350,0xaad0aac0aab0aaa0aaa0aa90aa90aa80aa70aa70aa60aa60aa50aa40aa30aa2,0xaba0ab90ab80ab70ab60ab60ab50ab40ab30ab20ab20ab10ab00aaf0aae0aae,0x37f037e037d037c0ac2037b0ac10ac00abf0abf03770abe0abd0abc0abc0abb,0xacd0acc0acb0aca0ac90ac80ac70ac70ac60ac50ac4038203810ac3037f037f,0xad80ad80ad70ad70ad60ad50ad50ad40ad40ad30ad20ad10ad00acf0ace0ace,0xae40ae30ae30ae20ae10ae00adf0ade0add0adc0adc0adb0adb0ada0ada0ad9,0xaec0aeb0aeb0aeb0aea0aea03ad0ae90ae80ae80ae70ae70ae60ae50ae50ae5,0xaf10af10af00aef0aef0aef0aef0aef0aee0aee0aee0aed0aed0aed03b10aec,0xafc0afb0afa0af90af90af80af80af70af60af60af50af40af30af20af20af1,0x3cc03cb03ca0b0303c80b0203c703c50b0103c30b000aff03c10afe03bf0afd,0x3db03da03d903d803d703d603d503d403d303d203d103d003cf03ce03ce03cd,0xb0403e903e803e703e603e503e403e403e303e203e103e003df03de03dd03dc,0x8ed08ed027a027a08eb0279027908e908e90b0903ee0b080b070b0603eb0b05,0xb0d0b0c0b0c0b0c0b0b0b0b0b0a0b0a08f108f108f108f008f008ef08ef027c,0x4030b150b150b140b140b130b130b120b110b100b100b100b0f0b0e0b0e0b0e,0xb1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b190b180b170b170b170b160b160404,0xb2a0b290b280b270b270b260b260b250b240b230b220b220b210b210b200b1f,0xb370b360b350b340b330b330b320b310b310b300b2f0b2e0b2d0b2d0b2c0b2b,0x430042f042e042d042c0b3e072b042a04290b3d0b3c0b3b0b3a0b390b390b38,0xb460b45043d0b440b430b420b4104380b400b3f043504350433043204310430,0xb530b530b52044b0b510b500b4f0b4e0b4d0b4c0b4b04440b4a0b490b480b47,0x2b7045704570456045504550454045404530453045204510450044f044e0b54,0x459045904590459045904590459045904580143014301430144014501450145,0x45f045f045e045d045c045c045b045b045a045a045a045a045a045a045a045a,0xb600b5f0b5f0b5e0b5d0b5c0b5b04670b5a0b590b580b570b560b5604610b55,0xb6e0b6e0b6d0b6c0b6b0b6a0b690b680b670b660b650b640b630b620b610b61,0x4880488048704860b750485089104830b7404820b730b720b710b70047d0b6f,0xb7e0b7d0b7d0b7c0b7b0b7a0b790b790b780b770b76048c048b048a04890488,0xb880b87088108810b860b850b850b840b840b830b820b820b810b800b7f0b7f,0xb930b920b910b910b900b900b8f0b8f0b8e0b8d0b8d0b8c0b8c0b8b0b8a0b89,0x4bd04bc04bc04bc04bb04bb04ba04ba0b980b980b970b960b950b940b940b93,0xb9e0b9e0b9e0b9d0b9c0b9c0b9c0b9c0b9b0b9a0b9a0b9a0b990b990b9904bd,0xba804c60ba70ba60ba50ba40ba40ba30ba20ba20ba10ba10ba00b9f0b9f0b9e,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b604cd04cc04cb04c904c9,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce01c0,0xa5904e504e50ba901d904e401d704e304e204e104e004df04de04dd04dc04db,0x9640bad0a5e0a5e0a5d0a5c0a5c09630bac0a5b02fa0bab0a5a0baa02f802f8,0xa660a650a650a650bae0a640a630a630a620a620a620a610a610a600a600a5f,0x4f004f004ef04ef04ef04ee04ee04ed0baf0a690a680a68096d0a670a670a67,0xa6f0bb70bb70bb60bb60bb50bb50bb40bb30bb20bb10bb10bb00bb00bb004f1,0xbba0bb90bb9067706760a740a740a730a720a720a710a710bb80a7009740a6f,0xbc40bc40bc30bc20bc10bc10bc00bbf0bbf0bbe0bbe0bbd0bbc0bbc0bbb0bbb,0x32a0bcc050f0bcb050d0bca081b050b081a081a08180bc90bc80bc70bc60bc5]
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

def localPhase8 : Phase := ⟨160,32,504,24⟩
def refs8 : Array ℕ := #[0xbd20bd1051d0bd00bcf0bce0518051805160bcd0514048d0513051205110510,0xbdd0bdc0bdb0bdb0bda0bd90bd90bd805260bd70bd605230bd50bd40bd30bd3,0x52f0be40be4052e0be3003c0be2003d0be10be1003e0be00be00bdf0bdf0bde,0x534053405340534053405320532053205310531053105310352053005300be5,0xbe90be905390be80be80537053705370be70be70be60be60534053405340534,0xbf30bf20bf10bf00bf00bef0bef0bee0bed0bed0bec0bec0beb0beb053c0bea,0xc000bff0bfe0bfd0bfc0bfc0bfb0bfa0bf90bf80bf80bf70bf60bf50bf40bf4,0x5640563056205610c07056006000c060c050c05055c0c040c030c020c020c01,0xc100c0f0c0f0c0e0c0d0c0c0c0b0c0b0c0a0c090567056705660c0805640564,0xc1c0c1c0c1b0c1b0c1a0c190c190c180c170c160c150c140c130c120c110c11,0xc280c270c270c260c250c240c230c220c210c200c200c1f0c1f0c1e0c1e0c1d,0xc300c2f0c2f0c2f0c2e0c2e05920c2d0c2c0c2c0c2b0c2b0c2a0c290c290c29,0xc350c350c340c330c330c330c330c330c320c320c320c310c310c3105960c30,0xc400c3f0c3e0c3d0c3d0c3c0c3c0c3c0c3b0c3a0c390c380c370c360c360c35,0x5b005b005af0c4705ad0c4605ac07730c4505a80c440c4305a60c4205a40c41,0x3dc05be05bd05bc05bb05ba05b905b805b705b605b505b405b305b205b205b1,0xb0403e903e803e703e603e503e403e403e303e203e103e003df03de03dd03dc,0xc4c0c4c0c4b0c4b0c4a0c490c490c48027808e800ca08e700c9027700c700c6,0xc550c540c540c540c530c530c520c520c510c500c500c4f0c4f0c4e0c4e0c4d,0x5da0c5d0c5d0c5c0c5c0c5b0c5b0c5a0c590c580c580c580c570c560c560c56,0xc660c650c650c640c640c630c630c620c610c600c5f0c5f0c5f0c5e0c5e05db,0xc1d0c710c700c6f0c6f0c6e0c6e0c6d0c6c0c6b0c6a0c6a0c690c690c680c67,0xc7d0c7d0c7c0c7b0c7a0c7a0c790c780c780c770c760c750c740c740c730c72,0x60205630562060105600c84055f05ff05fe0c830c820c810c800c7f0c7f0c7e,0xc8c0c8b060e0c8a0c890c880c8706090c860c85060606060605060406030602,0xc980c970c96061c0c950c9406190c930c920c910c9006150c8f0c8e0c8d0611,0x62a062906290628062706270626062606250625062406230622062106200c99,0x62d062d062d062c062c062c062c062c045c045c045c045c045d045e062b062b,0x632063206310630062f062f062f062f062e062d062d062d062d062d062d062d,0xca60ca50ca50ca40ca30ca20ca1063a0ca00c9f0c9e0c9e0c9d0c9c0c9b0c9a,0xcb50cb50cb40cb30cb20cb10cb00caf0cae0cad0cac0cab0caa0ca90ca80ca7,0x65b065b065a06590cbd06580cbc06560cbb06550cba0cb90cb80cb706500cb6,0xcc50cc40cc40cc30cc20cc10cc00cc00cbf0cbe065f065f065e065d065c065b,0xbbb0cce04fc06c80ccd0ccc0ccc0ccb0ccb0cca0cc90cc90cc80cc70cc60cc6,0xcd80cd70cd60cd60cd50cd50cd40cd40cd30cd20cd20cd10cd10cd00ccf0bba,0x68f068e068e068e068d068d068c068c0cdc0cdc0cdb0b970cda0cd90cd90cd8,0xb9e0b9e0b9e0ce10ce00ce00ce00ce00cdf0cde0cde0cde0cdd0cdd0cdd068f,0xce606940ce50ce40ce30ce20ce20ba30ba20ba20ba10ba10ba00b9f0b9f0b9e,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906970697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0xa5904e504e50ba901d904e401d704e304e204e104e004df04de04dd04dc04db,0xce70bad0a5e0a5e0a5d0a5c0a5c09630bac0a5b02fa0bab0a5a0baa02f802f8,0xcf00cef0cef0cef0cee0ced0cec0cec0ceb0ceb0ceb0cea0cea0ce90ce90ce8,0x4f004f004ef04ef04ef04ee04ee04ed0baf0baf0cf30cf30cf20cf10cf10cf1,0xcfc0cfb0cfb0cfa0cfa0cf90cf90cf80cf70cf60cf50cf50cf40bb00bb004f1,0xd050d040d0404a504a40d030d030d020d010d010d000d000cff0cfe0cfd0cfc,0xd0f0d0f0d0e0d0d0d0c0d0c0d0b0d0a0d0a0d090d090d080d070d070d060d06,0x5100d1a06db0d1906d90d180d1706d70d160d160d150d140d130d120d110d10]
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

def localPhase9 : Phase := ⟨160,32,528,24⟩
def refs9 : Array ℕ := #[0xd200d1f06e90d1e0d1d0d1c06e406e406e20d1b06e0017406df06de06dd06dc,0xd2b0d2a0d290d290d280d270d270d2606f20d250d2406ef0d230d220d210d21,0x5380d330d3206fb0d3106fa0d3006f90d2f0d2f06f80d2e0d2e0d2d0d2d0d2c,0x6ff06ff06ff06ff06ff06ff06ff06ff06fe06fe06fe06fe053606fd06fd06fd,0xd380d3807060d370d360d350d350d350d340d340d340d3407020702070206ff,0xd430d420d410d400d400d3f0d3f0d3e0d3d0d3d0d3c0d3b0d3a0d3a07080d39,0xd500d4f0d4e0d4d0d4c0d4c0d4b0d4a0d490d480d480d470d460d450d440d44,0x430042f042e072c0d58042c042b0d570d560d5507280d540d530d520d520d51,0xd620d610d610d600d5f0d5e0d5d0d5c0d5b0d5a07300730072f0d59072d072d,0xd6f0d6f0d6e0d6e0d6d0d6c0d6c0d6b0d6a0d690d680d670d660d650d640d63,0xd7a0d790d790d780d770d760d750d740d730d720d720d710d710d700d700b2a,0x75f0d820d820d820d810d810d800d7f0d7e0d7e0d7d0d7d0d7c0d7b0d7b0d7b,0xd870d870d860d850d850d850d850d850d840d840d840d830d830d83075f075f,0xd920d910d900d8f0d8f0d8e0d8e0d8e0d8d0d8d0d8c0d8b0d8a0d890d890d88,0x5b005b005af0c4705ad0c4605ac07730d9707710d960d95076f0d94076d0d93,0x3db03da03d903d803d703d603d503d405b705b605b505b405b305b205b205b1,0xd980780077f077e077d077c077b00bf00be077a077907780777077607750774,0xda40da30da20da20da10da00da00d9f0d9e0d9d07850d9c0d9b0d9a07820d99,0xdad0dac0dac0dac0dab0dab0daa0daa0da90da80da80da70da70da60da60da5,0x7a30db50db50db40db40db30db30db20db10db00db00db00daf0dae0dae0dae,0xdbe0dbd0dbd0dbc0dbc0dbb0dbb0dba0db90db80db70db70db70db60db607a4,0xdc90dc80dc70dc60dc60dc50dc50dc40dc30dc30dc20dc20dc10dc10dc00dbf,0xdd40dd40dd30dd20dd10dd10dd00dcf0dcf0dce0dcd0dcc0dcb0dcb0dca0ad8,0x7cc07cb07ca07c907c80ddb0dda07c607c50dd90dd80dd70dd60c020c020dd5,0xde30de207d90de10de00ddf0dde07d40ddd0ddc07d107d107cf07ce07cd07cc,0xdef0def0dee07e70ded0dec0deb0dea0de90de80de707e00de60de50de407dc,0x63207f107f107f007ef07ef0464046407ee07ee046607ed07ec07eb07ea0df0,0x7f207f207f207f207f2062e062e062e062f062f062f062f0630063106310631,0x7f707f707f607f507f407f407f407f307f207f207f207f207f207f207f207f2,0xdfc0dfb0dfb0dfa0df90df80df707ff0df60df50df40df30df20df207f90df1,0xe0a0e0a0e090e080e070e060e050e040e030e020e010e000dff0dfe0dfd0dfd,0x32a032a050f050e0e0c050d050c050b050a081a05090bc90bc80d1108150e0b,0xe150e140e140e130e120e110e100e100e0f0e0e0e0d081d081c032c032b032a,0xa77097c031d04fc0e1d0e1c0e1c0e1b0e1b0e1a0e190e190e180e170e160e16,0xe270e260e250e250e240e240e230e230e220e210e210e200e200e1f0e1e0a76,0x68f068e068e068e068d068d068c068c0cdc0cdc0cdb0cdb0e290e280e280e27,0xe2f0e2f0e2f0e2e0e2d0e2d0e2d0e2d0e2c0e2b0e2b0e2b0e2a0e2a0e2a068f,0xce606940ce50ce40ce30ce20ce20e340e330e330e320e320e310e300e300e2f,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906970697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0xe36085008500e35084e084d084c01d6084b04e104e004df04de04dd04dc04db,0xce70e400e3f0e3f0e3e0e3d0e3d0e3c0e3b0e3a08570e390e380e3708530853,0xe430e420e420e420e410ced0cec0cec0ceb0ceb0ceb0cea0cea0ce90ce90ce8,0x6b306b306b206b206b2086b086b086a0e470e470e460e460e450e440e440e44,0xe500e4f0e4f0e4e0e4e0e4d0e4d0e4c0e4b0e4a0e490e490e480cf40cf406b4,0xb890e5b0e5b0e5a0e590e580e580e570e560e560e550e540e530e520e510e50,0xe640e640e630e620e610e610e600e5f0e5f0e5e0e5e0e5d0e5c0e5c0b880b88,0x6dc0e6d04870e6c04850e6b048408900e6a0e6a0e690e680e670e660cb70e65]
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

def localPhase10 : Phase := ⟨192,16,456,24⟩
def refs10 : Array ℕ := #[0x98e08940894098d08930e6f098c00090e6e0892000500050003098b00010000,0x995089a0e73099409930e720898099209920991099009900e71098f0e700895,0x2c08a008a0002a089f089f089e089e089d089d00240e76022e0e75089c0e74,0x8a10032003200320032003000300030002f002f002f002e002e002d002d002d,0xe79099709970e780e7808a208a208a209960e770e7708a108a108a108a108a1,0xe810e800e800e7f099d0e7e099c099c0e7d099b0e7c0e7b0e7a099809980e79,0xe8d0e8d0e8c0e8b0e8a0e890e880e870e870e860e860e850e840e840e830e82,0x5f005e005d024109ab005b08b609aa0e9208b50e9109a90e900e8f09a80e8e,0xe9c0e9b0e9b0e9a0e990e980e970e960e950e940e930e9309ac024200600060,0xea90ea80ea70ea60ea50ea40ea30ea209b30ea10ea009b00e9f0e9e0e9d09ad,0x9c50eb30eb20eb20eb10eb10eb00eb00eaf0eae0ead0eac0eac0eab0eab0eaa,0x8db0eb90eb80eb809c809c809c808d90eb70eb60eb609c709c70eb50eb50eb4,0xebc0ebc0ebc0ebb0ebb0ebb0ebb0ebb0eba0eba0eba0eba09c909c909c908db,0x8e409d109d10ec10ec109d00ec00ebf09ce09ce09cd0ebe0ebd0ebd0ebd0ebc,0xa7027609d500a500a30ec20275027402740273027309d409d309d309d209d2,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0x8e600c30ec508e509d80ec400bf09d70ec300bd00bc00bb00ba00b900b800b7,0xecd0ecd0ecc0ecc0ecb0eca0eca09dd0ec909db0ec80ec80ec70ec600c609d9,0xed70ed60ed50ed50ed40ed40ed30ed30ed20ed20ed20ed10ed00ecf0ecf0ece,0xedc0edb0edb09ed09ed09ec09ec08fa0eda0ed90ed90ed909eb0ed80ed80ed7,0xee109f409f40ee00ee00edf0edf09f10ede0edd0edd09ef09ef09ee09ee08fc,0xeec0eeb0eea0ee90ee90ee80ee80ee80ee70ee60ee50ee40ee30ee20ee20ee1,0xa0b0ef70ef60ef50ef40ef40ef30ef20ef20ef10ef10ef00eef0eee0eed0eed,0x11201110efd010f010e091a02a80efc09190efb0efa0a0d0a0c0ef90ef90ef8,0xf000a1002ac0eff0efe0a0f091c091c0a0e091b0116011602aa011302a90112,0x92209220a1602b30f030a1502b20f0209200a140a130a130f010a120a110a11,0x13b013a013a013901380138013602b6013401340133092401310923012f0a17,0x1410141014101410141014001400140013f013f013f013f013e013d013c013c,0xa1a0f060f060f050f050a180a1801440f040f04014201420141014101410141,0xf0e0f0d0a200f0c0f0c0f0b0a1e0a1e0f0a0f0a0f090a1c0f080a1b0a1b0f07,0xf180a290f170f160f150f150f140f130f130f120f120f110f100f100f0f0a22,0x17001700a2f016e0939093909380a2e0f1b0a2d0f1a0a2c0f190a2b0a2b0a2a,0xa350f1e0f1e0f1d0f1c0a320a310a310a30093a02c702c70173017201710170,0xf2b0f2a0f290f280f270f260f260f250f250f240f230f230f220f210f200f1f,0xa4c0f370f360a4b0f350f340f330f320f310f310a460f300f2f0f2e0f2d0f2c,0x95909590958095809580f3d0f3d0f3c0f3b0f3a0f3a0a4e0a4e0f390f390f38,0xf410f410f410f400f400f400f400f400f3f0f3e0f3e0f3e0a500a500a500959,0xa5809600a57095f0f450a560a560f440a550a550f430f430f420f420f420f41,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b602f601b3096209610961,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0xa5904e504e50ba901d904e401d701d6084b01d401d301d201d101d001cf01ce,0xbad0bad0f480f480f470a5c0a5c0bac0bac0a5b0bab0bab0a5a0baa02f80f46,0xf520f510f500f500f4f0f4f0f4e0f4d0f4c0f4c0f4c0f4b0f4b0f4a0f4a0f49,0x96e096e030a030a030a0309030901fd01fe0f540f540a690a690f530f520f52,0xf5b0f5a0f5a0f590f590f580a6d0a6d0f570f560f550f550a6b0a6b0a6b0a6a,0xf610e1f0e1f0f600f600834083408330f5f0f5f0f5e0f5e0f5d0f5d0bb80f5c,0xf6a0f6a0f690a7e0f680f680f670f660f660f650f650f640f630f630f620f62,0x98a02250a8502220a8409890f6e09880f6d0a830a820f6c0a810a810f6b]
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

def localPhase11 : Phase := ⟨208,16,456,24⟩
def refs11 : Array ℕ := #[0x98e0f710894098d0f700e6f098c098c0e6e08920f6f00050003098b00010000,0x99509950e7309940f750e7208980f74099209910f7309900e710f720e700895,0x2c08a008a0002a089f089f089e089e089d089d00240e76022e0e75089c0e74,0x8a108a108a108a108a10f760f760f76002e002e002e002e002e002d002d002c,0xf7a0e790e790f790f790f790e780e780f780f770f770e770e770e770e7708a1,0xf820f810f810f800f800f7f0e7e0e7e0f7e0f7e0f7d0f7c0f7b0e7a0e7a0f7a,0xf8c0e8d0f8b0e8b0f8a0e890f890f880f880f870f870f860f850f850f840f83,0x5f005e005d024109ab09ab08b609aa0e920e920e910f8e0f8d0e8f0e8f0e8e,0xf900f8f0f8f0e9a0e990e980e970e960e950e940e930e9309ac024200600060,0xf9b0f9b0f9a0f990f980f970ea40f960f960f950f940ea00f930f920f910e9d,0xeb50fa70fa70eb30fa60fa50fa40fa30fa20fa20fa10fa00f9f0f9e0f9d0f9c,0x9c90fab0fab0eb90eb90eb80eb80eb80faa0faa0eb70eb70eb60fa90fa80fa8,0xfae0fae0fae0fad0fad0fad0fad0fad0fac0fac0fac0fac0fac0eba0eba0eba,0xfb209d10fb10ec10ec10ec00ec00ebf0fb00fb00ebe0ebe0ebd0faf0faf0fae,0xa7027609d500a500a30ec202750274027402730fb309d409d309d309d209d2,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xfb600c30ec50fb509d80ec400bf09d70ec300bd00bc00bb0fb400b900b800b7,0xfbf0fbf0fbe0fbe0fbd0fbc0fbc0fbb0fba0fb90ec80fb80ec70fb709d909d9,0xfc70fc60fc60fc60fc50fc50fc40fc40fc30fc30fc30fc20fc20fc10fc10fc0,0xfcc0fcb0fcb0edc0edc0edb0edb09ed0fca0fc90fc90eda0eda0fc80fc70fc7,0xfd20fd10fd10fd00fd00fcf0fcf0ee00fce0fcd0fcd0ede0ede0edd0edd09ef,0xfdc0fdb0fdb0fda0fd90fd80fd80fd80fd70fd60fd50fd50fd40fd30fd30fd2,0xfe50ef70ef60fe40fe30fe30fe20fe10fe10fe00fe00fdf0fde0fde0fdd0fdd,0x11201110efd010f091a091a0fe90efc09190efb0efa0fe80fe70ef90ef90fe6,0xf000a100a100eff0efe0a0f0feb091c0a0e091b0fea011602aa011302a90112,0x92209220a1602b30f030a150a150f0209200fee0fed0a130f010a120fec0a11,0x13b013a013a013901380138013602b6013401340133092401310923012f0a17,0x1410141014101410141014001400140013f013f013f013f013e013d013c013c,0xff30ff20ff20ff10ff10f050f050a180ff00ff00f040f040fef0fef01410141,0xffb0ffa0f0d0ff90ff80ff70ff70f0b0ff60ff60ff50f090ff40f080f080ff3,0xf180f180f171003100210021001100010000fff0fff0ffe0ffd0ffd0ffc0f0f,0x17001700a2f10090939093910080a2e0f1b10070f1a10060f19100510051004,0x100e100d100d0f1d0f1c100c100b100b100a093a02c702c70173017201710170,0x101a101a10191018101710161015101410131012101110110f221010100f0f1f,0xf39102210220f371021102110201020101f101e101e101d101d101c101c101b,0xa500a500a5009590959102710261026102510250f3b0f3b0f3a102410231023,0x102a102a102a10291029102910291029102810280f3f0f3f0f3f0f3e0f3e0f3e,0xa5809600a57095f0f450a560f440f44102c102c0f430f43102b102b102b102a,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b602f601b3096209610961,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x103004e5102f0ba9102e04e404e301d6084b102d01d301d201d101d001cf01ce,0x10381038103710371036103510350bac103410330bab103210310baa0f460f46,0x1041104010401040103f103e103d103d103c103c103c103b103b103a103a1039,0xa6b0a6b0a6b0a6a096e096e030a030a020001ff01ff01fe01fe104210411041,0x10481047104710461046104510450f59104410430f570f570f570f560f550f55,0x104e104d104d0e200e200835083508350836104c104b104b104a104a10491048,0x10581058105710560f68105510541053105310521052105110501050104f104f,0x98a02250a850a840a84105b0f6e0f6d0f6d0a83105a0f6c105910590f6b]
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

def localPhase12 : Phase := ⟨224,16,456,24⟩
def refs12 : Array ℕ := #[0x105d0f710894105c0f700e6f098c098c0e6e08920f6f00050003098b00010000,0x99509950e7310600f750e720e720f740992105f0f730990105e0f720e700895,0x2c08a0002a002a089f089f089e089e089d089d00240e760e760e750e750e74,0xe770e770e7708a108a10f760f760f76002e002e002e002e002e002c002c002c,0x10650f7a0f7a1064106310630f790f791062106110610f770f770f770e770e77,0x106e106d106c106b106b106a106a0f7f1069106910681067106610660f7b1065,0x107b0f8c107a107910781077107610751075107410741073107210711070106f,0x5f005e005d024109ab09ab1080107f0e920e92107e0f8e0f8d107d0e8f107c,0x108610850f8f10841083108210810e960e950e940e930e9309ac024200600060,0x10901090108f108e108d108c108c108b108b108a10890f94108810870f910f91,0xfa9109a1099109910981098109710971096109510941093109310920f9e1091,0xfac109e109e109e0fab0fab0eb90eb9109d109c109c0faa0faa109b109b0fa9,0x10a110a110a110a010a010a010a010a0109f109f109f109f109f0fac0fac0fac,0xfb209d10fb10ec110a40ec00ec010a30fb00fb010a210a20faf0faf0faf10a1,0xa7027600a600a500a30ec202750274027402730fb309d409d309d309d209d2,0xb700b600b500b400b300b200b110a600af00ae00ad10a500ab00aa00a900a8,0xfb60ec50ec50fb510a80ec409d709d70ec310a700bc00bb0fb400b900b800b7,0x10b010b010af10af10ae10ad10ad10ac0fba10ab0fb80fb810aa0fb710a910a9,0x10b910b810b810b810b710b710b610b610b510b410b410b310b310b210b210b1,0x10be10bd10bd0fcc0fcc0fcb0fcb0edc10bc10bb10bb0fca0fca10ba10b910b9,0x10c410c310c310c210c210c110c10fd010c010bf10bf0fce0fce0fcd0fcd0ede,0x10cd10cc10cc10cb10cb10ca10c910c910c810c710c610c610c510c510c510c4,0x10d710d610d50fe410d410d410d310d210d210d110d110d010cf10cf10ce10ce,0x11201110efd010f091a091a0fe90efc0efb0efb10d90fe80fe710d810d80fe6,0xf0010dc0a100eff0efe10db0feb091c0a0e091b0fea011602aa10da02a90112,0x92209220a1602b30f030a150a150f0209200fee0fed0a1310de10dd0fec0a11,0x13b013a013a013901380138013602b6013401340133092401310923012f0a17,0xfef0fef014101410141014001400140013f013f013f013f013e013d013c013c,0x10e310e210e210e110e10ff10ff10f0510e010e00ff00ff010df10df0fef0fef,0x10ec10eb10eb10ea0ff910e910e80ff710e710e610e510e510e410e40ff410e3,0x10f610f610f510f410f310f310f210f110f110f010f010ef10ee10ee10ed0ffc,0x17001700a2f100910fd0939100810fc10fb100710fa100610f910f8100510f7,0x11041103100d11021101100c100b100b100a110010ff10ff10fe017201710170,0x11111110110f110e110d110c1016110b1014110a110911091108110711061105,0x1024111d111c111c111b111a1119111811171116101f11151114111311131112,0xf3f0f3e0f3e0f3e0a501121112110271120111f111f10251025111e111e1024,0x112411241124112311231123112311231122112210281028102810280f3f0f3f,0xa5809600a57095f0f450a560f440f44102c102c11261126102b102b11251124,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b602f601b3096209610961,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x103004e5102f0ba9102e04e404e301d6084b102d01d301d2112701d001cf01ce,0x1130112f112e112e112d112c112c10341034112b10321032112a11290f461128,0x1042113911391138113711371136113511341134113411331133113211321131,0xf570f560f550f550a6b0a6b0a6b0a6a030c030b030b02000200113a113a113a,0x1140113f113f113e113e113d113d1046113c113b113b1044104410430f570f57,0x114711461146114511450e210e210e2108370837083811441143114311421141,0x10581150114f114e10551055114d114c114c114b114b114a1149114911481148,0x98a02250a850a840a84105b0f6e0f6d0f6d1154105a1153105911521151]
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

def localPhase13 : Phase := ⟨240,16,456,24⟩
def refs13 : Array ℕ := #[0x105d0f710f71105c0f700e6f1156098c0e6e11550f6f00050003098b00010000,0x99509950e7310600f7511570e720f740f74105f0f730f73105e0f720e700e70,0x2c002a002a002a089f0028089e089e089d089d00240e760e760e750e750e74,0xf770f770e770e770e7711591159115911581158115811581158002c002c002c,0x115d115d1065115c1064106410631063115b115a115a1061106110610f770f77,0x11691168106d1167116611651164106a1163116211611160115f115f1066115e,0x107b107b11741173117211711170116f116f116e116e116d116c1072116b116a,0x5f005e005d024109ab09ab1080107f11780e92107e11771176107d107d1175,0x117e10851085117d108310821081117c117b117a11790e9309ac024200600060,0x118a1189118811871186118511851184118411831182108911811180117f117f,0x109b11941194109a119311921191119111901190118f118e118d118c118c118b,0x109f119811971197109e109e109e0fab11961196109d109d109c119511951195,0x10a110a110a110a0119a10a0119a10a0119911991199119911991199109f109f,0xfb20fb10fb10ec110a40ec0119d10a30fb0119c10a210a2119b119b119b10a1,0xa7027600a600a500a300a302750274027402730fb309d409d309d309d2119e,0xb700b600b500b400b300b200b110a600af00ae00ad10a500ab00aa00aa00a8,0x11a10ec511a00fb510a80ec409d7119f0ec310a700bc00bb0fb400b900b800b7,0x11ac11ac11ab11aa11a911a811a811a711a611a511a411a410aa11a310a911a2,0x10ba11b511b511b411b311b311b211b111b011b011b011af11af11ae11ae11ad,0x11bb11ba11ba10be10be10bd10bd0fcc11b911b811b810bc10bc11b711b611b6,0x11c111c011c011bf11bf11be11be10c211bd11bd11bc10c010c010bf10bf0fce,0x11cc11cb11cb11ca11c911c811c811c811c711c611c511c411c311c311c211c1,0x10d711d611d511d410d411d311d211d111d111d011d011cf11ce11ce11cd11cd,0x11201110efd010f091a091a0fe911db0efb11da10d90fe811d910d811d811d7,0x11de10dc0a100eff11dd10db0feb091c0a0e11dc0fea011602aa10da02a90112,0x92209220a1602b30f030a150a150f0209200fee0fed0a1310de10dd0fec0fec,0x13b013a013a013901380138013602b6013401340133092401310923012f0a17,0x10df10df0fef0fef0fef11df01400140013f013f013f013f013e013d013c013c,0x11e511e411e311e211e211e210e110e111e111e110e010e011e011e010df10df,0x11ee11ed11ed11ec10ea11eb10e910e811ea10e711e911e811e711e710e411e6,0x11fa11fa11f911f811f711f711f611f511f411f311f311f211f111f011ef11ef,0x17001700a2f100910fd10fd100810fc10fb11fd10fa11fc11fb10f810f810f7,0x1201110311031200110111ff11fe11fe100a110010ff10ff10fe0a2f01700170,0x120d1111120c120b120a120912091208110b1207120612061205120412031202,0x111e12161216111d1215121412131213121211171117121111151210120f120e,0x102810280f3f0f3f0f3f121a121a121a1219121911201120111f12181217111e,0x121d121d121d121c121c121c121c121c121b121b112211221122112210281028,0xa5809600a57095f0f450a560f440f44102c102c11261126102b112511251124,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b602f601b3096209610961,0x1ce01cd01cc121f01ca01c901c801c7121e01c601c501c401c301c201c101c0,0x1223102f102f1222102e122104e31220084b102d01d301d2112701d001cf01ce,0x122a122a1229122912281227122712261226112b12251225112a122411281128,0x12351234123312331232123112301230122f122f122e122d122d122c122c122b,0x104410430f570f570f570f560f550f55096f096f096f030c030c020102011235,0x123b123a123a1239123912381238113e123712361236113c113c113b113b1044,0x12421241124112401240123f123f0e22123e123e08390839083a123d123d123c,0x11501150124b124a124912491248124712471246124612451244124412431243,0x98a124f0a850a840a84105b124e0f6d124d1154124c1153115211521151]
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

def localPhase14 : Phase := ⟨192,32,480,24⟩
def refs14 : Array ℕ := #[0x12560a8a0a8a12550a8812541253033312520a86032f1251032d1250032b032a,0xa960a96125f125f125e125d125d125c0a91125b125a0a8f1259125812571257,0x380a9d0a9d034d0a9c0a9c0a9b0a9b12630a9a0a9a12621262126112611260,0xa9e0a9e0a9e034e034e034e034e034e00350035003600360036003700370037,0x126912690aa212681267126712671266126512651264126412640a9e0a9e0a9e,0x12751274127312721272127112711270126f126f126e126e126d126c126b126a,0x12810aba1280127f127e127e127d127c127b127a127a12791278127712761276,0x37f037e037d037c0ac20ac20ac10ac012871287128612851284128312831282,0x1293129212911290128f128e128d128d128c128b128a128912880ac3037f037f,0x12a312a212a112a0129f129e129d129c129b129a129912981297129612951294,0x12af12ae12ad12ad12ac12ab12aa12a912a812a712a712a612a612a512a512a4,0x12b812b712b712b712b612b60aec12b512b412b412b312b312b212b112b012b0,0x12be12bd12bd12bc12bc12bc12bc12bc12bb12bb12ba12ba12ba12ba12b912b8,0x12c70afa12c612c512c512c412c412c312c212c112c012c012bf12bf12bf12bd,0x3cc03cb03ca0b0303c80b0212c903c50b0103c30b0012c80afe0afe0afd0afd,0x3db03da03d903d803d703d603d512ca03d303d203d103d003cf03ce03ce03cd,0xb0403e803e812cd12cc03e503e412cb03e303e203e103e003df03de03dd03dc,0xecd0ecd0ecc0ecc09de0eca0eca09dd0fbb12d20b0812d112d012cf0b0512ce,0x12d912d812d712d712d612d612d512d412d312d312d30ed10ed109e109e10ece,0xb1912e112e012e012e012df12df12de00e712dd12dd12dc12dc12db12da12da,0x12eb12ea12e912e812e812e712e712e612e512e412e412e312e312e212e20b19,0x12f712f612f512f412f412f312f212f212f112f012ef12ee12ed12ec12ec12eb,0x130313021301130012ff12ff12fe12fd12fd12fc12fc12fb12fa12f912f812f8,0x430042f130a042d042c0b3e072b13090b3d0b3d130813071306130513051304,0xb46130f0b45130e0b430b42130d0b410b400b3f130c04350433130b04310430,0xb530b530b52044b0b510b5013160b4e0b4d131513140b4b1313131213111310,0x2b7045704570456045504550454045404530453045204510450044f044e0b54,0x459045904590459045904590459045904580143014301430144014501450145,0x131a131a0b5513191318131813171317045a045a045a045a045a045a045a045a,0x1327132613251324132413231322132213211320131f131e131d131d131c131b,0x1336133513341333133213311330132f132f132e132d132c132b132a13291328,0x4880488133e04860b750b750891133d133c0b74133b133a1339133813381337,0x13451344134413431342134113401340133f0b770b76048c048b048a04890488,0x13521352135113511350134f134e134d134c134b134a134a1349134813471346,0x135e135d135d135c135b135a1359135913581358135713561356135513541353,0xb9b0b9b0b9a0b9a0b990b990b9904bd04be1362136201a513611360135f135f,0x1367136713671366136613661365136513641364136413641363136313630b9b,0xba804c60ba70ba60ba50ba40ba30ba3136a136a136913691368136813681367,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b604cd04cc04cb04c904c9,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce01c0,0x103004e5102f0ba9102e04e404e304e304e2136c04e004df136b04dd04dc04db,0x11301130103710371036103510351034103410330bab1032103111290f460f46,0x1041104010401040103f103e103d103d103c103c103c136e103b103a136d1039,0xbb30bb20bb10bb10bb00bb00bb004f104f201ff01ff01fe01fe104210411041,0x137613761376137513751374137413731372137113711370136f136f0bb30bb3,0x1379137813780cd10cd11377083508350836104c104b104b104a104a10491048,0x138413841383138213811380137f137e137e137d137d137c137b137b137a137a,0x32a0bcc050f0bcb0bca0bca1389138808190819138708170816138613861385]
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

def localPhase15 : Phase := ⟨224,32,480,24⟩
def refs15 : Array ℕ := #[0x1256138c0a8a1255138b12541253125312520a86138a1251032d1250032b032a,0x13930a961392125f125e1391125d1390125c125b138f125a1259138e138d1257,0x380a9d034d034d0a9c0a9c0a9b0a9b0a9a0a9a0a9a12621262126112611260,0x1264126412640f780f780f780f780f780036003608a2003608a2003800380038,0x1399139913991398139813971397139613951394139413941265126512651265,0x13a813a713a613a513a413a313a213a113a0139f139e139d139c139b139b139a,0x13b613b613b513b413b313b213b113b013af13ae13ae13ad13ac13ab13aa13a9,0x37f037e037d037c0ac20ac213bc13bb1081128713ba13b9117d13b813b813b7,0x13c313c213c113c013bf13be13bd128d128c128b128a128912880ac3037f037f,0x13cf13cf13ce13ce13cd13cc13cb13ca13ca13c913c813c713c613c513c413c4,0x13db13da13d913d913d813d813d713d613d513d413d413d313d313d213d113d0,0x13e013e013e013df13df12b812b813de0268026800910091009013dd13dc13dc,0x13e413e413e413e313e313e313e313e313e213e213e213e213e113e113e113e0,0x12c712c612c613eb13eb12c413ea13e912c113e813e713e713e613e513e513e4,0x3cc03cb03ca0b0303c80b0212c903c50b0103c30b0012c80afe13ed0afd13ec,0x3db03da03d913f003d703d603d512ca03d303d213ef03d003cf13ee03ce03cd,0x13f613f513f513f412cc13f312cb12cb13f203e203e103e013f103de03dd03dc,0x10b010b010af10af0fbd10ad10ad10ac10ac13fb13fa13fa13f913f812ce13f7,0x140013ff13ff13fe13fd13fd13fc13fc10b410b410b410b310b310b210b210b1,0x12e51405140514041404140314031402028b028a028a00e900e9140114011401,0x140e140d140d140c140c140b140b140a140914081408140714071406140612e5,0x141714161416141514151414141314131412141114101410140f140f140f140e,0x1423142214211420141f141e141d141c141c141b141b141a1419141914181418,0x430042f130a042d0b3e0b3e142a130914291429142814271426142514251424,0x1430130f0b45142f142e142d130d0b41142c142b130c04350433130b04310430,0xb530b530b52044b0b510b5013160b4e0b4d131513140b4b1313131213111431,0x2b7045704570456045504550454045404530453045204510450044f044e0b54,0x459045904590459045904590459045904580143014301430144014501450145,0x14371437131b1436143514351434143414331433143314331432143214321432,0x14441443144214411440143f143f143e143d143d143c143b143a143914391438,0x14501450144f144e144d144c144b144a144a1449144914481447144714461445,0x4880488133e145a14590b751458145711fe133c145614551454145314521451,0x1462146114611460145f145e145d145d133f145c145b1459145a133e04880488,0x146f146f146e146d146c146b146b146a14691468146714671466146514641463,0x147c147b147a1479147814771476147614751475147414731473147214711470,0x13641364136413641363136313630b9b0b9c147f147f02ed02ed147e147d147d,0x1484148414841482148314821482148214811481148114811480148014801480,0xba804c60ba70ba60ba50ba40ba30ba3136a136a136913691368148514851367,0x1bf01bf01be01bd01bc01bb02f701b901b801b601b604cd04cc04cb04c904c9,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce01c0,0x1223102f102f1222102e122104e3148604e2136c04e004df136b04dd04dc04db,0x122a122a1229122912281227122712261226148712251225112a122411281128,0x12351234123312331232123112301230122f122f122e122d122d122c122c122b,0x1372137113711370136f136f0bb30bb30bb4096f096f030c030c020102011235,0x123b123b123b148e148e148d148d148c148b148a148a14891489148814881372,0x14921491149114901490123f123f0e22123e123e148f0839083a083a123d123c,0x149e149e149d149c149b149a1499149814981497149714961495149514941493,0x32a0bcc14a60bcb0bca14a5138914a4081914a3138714a214a114a014a0149f]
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

def localPhase16 : Phase := ⟨192,32,504,24⟩
def refs16 : Array ℕ := #[0x14ac0bd10bd114ab0bcf14aa14a9051814a80bcd05140514051314a705110510,0xbdd0bdd14b514b514b414b314b314b20bd814b114b00bd614af14ae14ad14ad,0x52f0be40be4052e0be30be30be20be214b90be10be114b814b814b714b714b6,0xbe60be60be60534053405320532053205310531035203520352053005300be5,0x14bf14bf14be14bd14bc14bc14bc0be814bb14bb14ba14ba14ba0be60be60be6,0x14ca14c914c814c714c714c614c614c514c414c414c314c314c214c214c114c0,0xdd40c0014d414d314d214d214d114d014d014cf14cf14ce14cd14cc14cb14cb,0x5640563056205610c070c0706000c0614d914d914d814d714d614d514d50dd5,0x14e314e214e214e114e014df14de14de14dd14dc14db14db14da0c0805640564,0x14f314f214f114f014ef14ee14ed14ec14eb14ea14e914e814e714e614e514e4,0x14ff14fe14fd14fd14fc14fb14fa14f914f814f714f714f614f614f514f514f4,0x1508150715071507150615060c30150515041504150315031502150115001500,0x150e150d150d150c150c150c150c150c150b150b150a150a150a150a15091508,0x15160c3e1515151415141513151315131512151115101510150f150f150f150d,0x5b005b005af0c4705ad0c46151807730c4505a80c4415170c420c420c410c41,0x3dc05be05bd05bc05bb05ba05b9151905b705b605b505b405b305b205b205b1,0xb0403e803e812cd12cc03e503e412cb03e303e203e103e003df03de03dd03dc,0x151e151e151d151d151c151b151b151a0ec909db08e70ec809da0ec600c609d9,0x152915281527152715261526152515241523152215221521152115201520151f,0xc61153215311531153115301530152f152e152d152d152c152c152b152a152a,0x153c153b153a1539153915381538153715361535153515341534153315330c61,0x14f41547154615451545154415431543154215411540153f153e153d153d153c,0x1552155215511550154f154f154e154d154d154c154c154b154a154915481548,0x60205631559060105600c84055f15580c830c83155715561555155415541553,0xc8c155e0c8b155d0c890c88155c0c870c860c85155b06060605155a06030602,0xc980c970c96061c0c950c940c940c930c92156315620c9015611560155f0c8d,0x62a062906290628062706270626062606250625062406230622062106200c99,0x62d062d062d062c062c062c062c062c045c045c045c045c045d045e062b062b,0x156615660c9a15651564156406300630062e062d062d062d062d062d062d062d,0x157415731572157115711570156f156f156e156d156c156b156a156915681567,0xe6415811580157f157e157e157d157c157c157b157a15791578157715761575,0x65b065b158706590cbd0cbd0cbc158615850cbb1584158315820e660e660e65,0x158e158d158d158c158b158a1589158915880cbe065f065f065e065d065c065b,0x159a159a159915980d0815971596159506cb159415931593159215911590158f,0x15a415a315a315a215a115a0159f159f159e159e159d14901490159c159b1379,0xcdf0cdf0cde0cde0cdd0cdd0cdd068f069015a915a915a815a715a615a515a5,0x13671367136715ad15ad15ad15ac15ac15ab15ab15ab15ab15aa15aa15aa0cdf,0xce606940ce50ce40ce30ce20e340ba3136a136a136913691368136813681367,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906970697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0x103004e5102f0ba9102e04e404e304e304e2136c04e004df136b04dd04dc04db,0x15ae1130103710371036103510351034103410330bab1032103111290f460f46,0x15b915b815b815b815b715b615b515b515b415b415b415b315b215b115b015af,0xbb30bb20bb10bb10bb00bb00bb004f104f215bc15bc15bb15bb15ba15b915b9,0x15c415c415c415c315c315c215c215c115c015bf15bf15be15bd136f0bb30bb3,0x15cc15cb15cb0b8c0b8c15ca067a067a067b15c915c815c815c715c715c615c5,0xe0a0e0a15d615d515d415d315d215d115d115d015d015cf15ce15ce15cd15cd,0x5100d1a06db0d190d180d1815dc15db15da15da15d915d815d7081508150e0b]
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

def localPhase17 : Phase := ⟨224,32,504,24⟩
def refs17 : Array ℕ := #[0x14ac15df0bd114ab15de14aa14a914a914a80bcd15dd0514051314a705110510,0x15e60bdd15e514b514b415e414b315e314b214b115e214b014af15e115e014ad,0x52f0be4052e052e0be30be30be20be20be10be10be114b814b814b714b714b6,0x14ba14ba14ba14ba14ba15e715e715e70352035203530352035303540354052f,0x15ee15ee15ee15ed15ed15ec15ec14bd15eb15ea15e915e915e815e815e815e8,0x15fd15fc15fb15fa15f915f815f715f615f515f415f315f215f115f015f015ef,0x1609160916081607118216061605160416041603160316021601160015ff15fe,0x5640563056205610c070c07160f160e160d14d9160c160b160a07c107c107c0,0x161616151614161316121611161014de14dd14dc14db14db14da0c0805640564,0x16221622162116211620161f161e161d0c78161c161b161a1619161816171617,0x162e162d162c162c162b162b162a162916281627162716261626162516241623,0x163416341634163316331508150816321631163103b303b303b21630162f162f,0x1638163816381637163716371637163716361636163616361635163516351634,0x151615151515163f163f1513163e163e163d163c163b163b163a163916391638,0x5b005b005af0c4705ad0c46151807730c4505a80c4415170c4216410c411640,0x3dc05be05bd164405bb05ba05b9151905b705b6164305b405b3164205b205b1,0x13f613f513f513f412cc13f312cb12cb13f203e203e103e013f103de03dd03dc,0x164916491648164816471646164616450fba10ab0fb80fb810aa0fb709d910a9,0x165316521652165116501650164f164f164e164d164d164c164c164b164b164a,0x1536165a165a1659165916581658165716561655165504070407165416541654,0x1663166216621661166116601660165f165e165d165d165c165c165b165b1536,0x1623166b166b166a166a16691668166816671666166516651664166416641663,0x167616761675167416731672167116701670166f166f166e166d166d166c166c,0x6020563155906010c840c84167d1558167c167c167b167a1679167816781677,0x1683155e0c8b168216811680155c0c87167f167e155b06060605155a06030602,0xc980c970c96061c0c950c940c940c930c92156315620c9015611560155f155f,0x62a062906290628062706270626062606250625062406230622062106200c99,0x62d062d062d062c062c062c062c062c045c045c045c045c045d045e062b062b,0x1689168915671688168716871565156516861685168516851684168416841684,0x16961695169416931692169116911690168f168f168e168d168c168b168b168a,0x88908890e63169f169e169e169d169c169c169b169b169a1699169916981697,0x65b065b158716a6145b0cbd16a516a4145d158516a316a216a116a0088b088a,0x16ae16ad16ad16ac16ab16aa16a916a9158816a816a716a716a61587065b065b,0x1493149316b615ce15cf16b516b50d0a16b416b306cd06cd16b216b116b016af,0x16c316c216c116c016bf16be16bd16bd16bc16bc16bb16ba16ba16b916b816b7,0x15ab15ab15ab15ab15aa15aa15aa0cdf0ce016c416c404bf04bf01a801a701a7,0x14841484148416c716c816c716c716c716c616c616c616c616c516c516c516c5,0xce606940ce50ce40ce30ce20e340ba3136a136a136913691368148514851367,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906970697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0x1223102f102f1222102e122104e3148604e2136c04e004df136b04dd04dc04db,0x16c9122a1229122912281227122712261226148712251225112a122411281128,0x16d416d316d216d216d116d016cf16cf16ce16ce16cd16cc16cc16cb16cb16ca,0x1372137113711370136f136f0bb30bb30bb416d616d604f404f416d516d516d4,0x16dd16dd16dd16dc16dc16db16db16da16d916d816d816d716d7148814881372,0x16e416e316e31356135616e216e20cd316e116e116e0067e067f067f16df16de,0x812081216ef16ee16ed16ec16eb16ea16ea16e916e916e816e716e716e616e5,0x5100d1a16f60d190d1816f515dc16f415da16f315d916f216f10814081416f0]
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

def localPhase18 : Phase := ⟨192,64,528,24⟩
def refs18 : Array ℕ := #[0xd200d1f06e916f90d1d0d1c16f806e406e20d1b06e006e006df16f706dd06dc,0xd2a0d2a0d2900460d280d270d270d260d260d250d240d240d230d2216fa0d21,0xbe916fc16fb16fb0358035806f9035a06f8035c035c0d2e06f70d2d06f60d2c,0x16fe16fd16fd16fd16fd16fd16fd16fd0be80be80be80be80be8053905390be9,0x170617061705170417031703170317021701170017001700170016ff16ff16fe,0x17111710170f118e118e170e170d170d170c170c170b170a1709170917081707,0x171f171f171e171d171c171b171a171917191718171717161715171417131712,0x430042f042e072c0d580d581728172717261725172417231722172117211720,0x17331732173217311730172f172e172d172c172b172a172a17290d59072d072d,0x174217411740173f173e173d173d173c173b173a173917381737173617351734,0x174d174c174c174b174a174917481747174617451745174417441743174312f7,0xd84175617551755175417541754175317521751175117501750174f174f174e,0xd870d870d871759175917591759175917581758175817571757175717570d84,0xd920d910d910d8f0d8f175a0d8e0d8e0d8d0d8d0d8b0d8b0d890d890d890d88,0x175d05b0175c05ae175b05ad05ac05ab0773077207710770076f076f076d076d,0x3db03da03d913f003d703d6176012ca05b705b7164305b4175f164205b2175e,0xd98077f077f1761077d077c077b00bf00be077a077907780777077607750774,0x176b176a176917691768176717661765176417630d9c0d9c17620d9a0d990d99,0x177517741774177417731772177117711770176f176f176e176e176d176d176c,0xdb8177e177e177d177d177c177b177b177a1779177917781778177717761776,0x1787178617861785178517841784178317821781178117801780177f177f0db9,0x17911790178f178e178e178d178d178d178c178c178b178a1789178817881787,0xc000c0014d417981797179717961795179517181718179417931793179212a3,0x7cc07cb07ca07c907c80ddb0dda179c0dd90dd9179b179a17990c0205590c01,0x17a717a60de217a517a417a317a217a217a117a0179f07d1179e179d07cd07cc,0xdef0def0dee07e70ded0dec17ad0dea0de917ac17ab0de717aa17a917a817a8,0x63207f107f107f007ef07ef0464046407ee07ee046607ed07ec07eb07ea0df0,0x7f207f207f207f207f2062e062e062e062f062f062f062f0630063106310631,0xdf10df107f717ae07f507f507f407f307f207f207f207f207f207f207f207f2,0x17ba17b917b817b717b617b517b50df817b417b417b317b217b117b00df217af,0xd0f17c515d617c417c30e0717c217c10e0417c017bf17be17bd17bc17bb17bb,0x32a032a17c9050e0e0c0e0c050c17c817c7050a17c6050805070d120d120d10,0x17d417d317d317d217d117d017cf17cf17ce17cd17cc17cb17ca17c9032a032a,0x124312431149137b137c17db17db0bbf17da17d90501050117d817d717d617d5,0x17e817e717e617e617e517e417e317e217e117e117e017df17df17de17dd17dc,0x16c516c516c515ab15ab15ab15aa15aa0ce00ce016c416c4069117e917e917e8,0x17ee17ee17ee17ed17ec17ec17ec17ec17eb17eb17eb17eb17eb17ea17ea16c6,0xce606940ce50ce40ce30ce20e340e3417f317f317f217f217f117f017f017ef,0x6a406a406a306a206a106a0069f069e069d069c069c069b069a069906970697,0x4db04da04d904d804d704d604d504d404d304d304d204d104d004cf04ce06a5,0x17fa17f917f817f717f617f51220122017f4136c04df04df136b04dd04dc04db,0x16c916c91804180418031802180218011801180017ff17ff17fe17fd17fc17fb,0x1808180718071806180516d116cf16cf16ce16ce16ce16cc16cc16cb16cb16ca,0x15c015bf15be15be15be15bd15bd0cf70cf8180a180a06b706b7180918091809,0x1812181218121811181118101810180f180e180d180d180c180c180b180b15c0,0x1470181a181a1819181918181818181718161816181504ac04ad04ad18141813,0x64d064c1825182418231822182118201820181f181e181d181c181c181b181b,0x6dc0e6d182f0e6c0e6b182e182d182c182b182a182918281827064f064f1826]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  · have hL0 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((160:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((480:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((144:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
            182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((504:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((528:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
              182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
              182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((480:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((176:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((176:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((176:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((504:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((528:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
              182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
              182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((480:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((480:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((224:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((208:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((208:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((208:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : φ ≤ ((240:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((240:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hL3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase12 localHeights12
            182741 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((240:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase13 localHeights13
            182741 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((504:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((224:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase14 localHeights14
            182741 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase15 localHeights15
            182741 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((528:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          by_cases hcut4 : φ ≤ ((224:ℝ)*(Real.pi/768))
          · have hL4 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hL4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase16 localHeights16
              182741 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR0.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR4 hL3
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase17 localHeights17
              182741 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((528:ℝ)*(Real.pi/768)) ((552:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase18 localHeights18
            182741 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
