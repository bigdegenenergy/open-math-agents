import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def localGrid : Grid := ⟨2048,64,64,48,2048⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 853/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f2c00,0x402c00,0xf000f402c01,0x1b001a402c02,0x3f003f412c03,0x460045412c04,0x4d004c412c05,0x630061422c06,0x690068422c07,0x7b0079432c08,0x82007f432d09,0x880085432d0a,0x92008f442d0a,0x980094442d0b,0xa600a2452d0c,0xad00a8452d0d,0xb300ae452d0e,0xba00b5462d0e,0xc000ba462d0f,0xcd00c6472d10,0xd300cc472d11,0xdf00d7482d12,0xe600dc482d13,0xec00e3492e13,0xf200e8492e14,0xfd00f24a2e15,0x10300f74a2e16,0x10e01014b2e17,0x11401064b2e18,0x119010b4c2e18,0x11f01104c2e19,0x12a01194d2e1a,0x130011e4d2e1b,0x13401224e2e1b,0x13a01274e2e1c,0x144012f4f2e1d,0x14b01354f2f1e,0x14f0139502f1e,0x155013d502f1f,0x15f0146512f20,0x165014a512f21,0x169014e522f21,0x16f0152522f22,0x1730155532f22,0x179015a532f23,0x1820161542f24,0x18c0168552f25,0x192016c552f26,0x1950170562f26,0x19c0175563027,0x19f0178573027,0x1a5017c573028,0x1af0183583029,0x1b8018959302a,0x1be018d59302b,0x1c101905a302b,0x1c701935a302c,0x1ca01965b302c,0x1d001995b302d,0x1d3019c5c302d,0x1d9019f5c302e,0x1dc01a15d302e,0x1e201a55d302f,0x1e601a95e312f]
  | 1 => #[0x1ec01ad5e3130,0x1eb01aa5e3030,0x1ef01af5f3130,0x1f501b25f3131,0x1fe01b7603132,0x20601bc613133,0x20d01be613134,0x20f01c0623134,0x21801c5633135,0x22001c9643136,0x22801cf643237,0x22a01d0653237,0x23101d3653238,0x23301d4663238,0x23901d6663239,0x23b01d8673239,0x24201da67323a,0x24401db68323a,0x24a01dd68323b,0x24c01de69323b,0x25401e469333c,0x25301e069323c,0x25601e56a333c,0x25d01e76a333d,0x25f01e86b333d,0x26501e96b333e,0x26701ea6c333e,0x26f01f06c343f,0x26d01ec6c333f,0x27101f56c353f,0x26d01ef6b343f,0x26801f26b353e,0x26601f16a353e,0x26001ef6a353d,0x25e01ee69353d,0x25701ec69353c,0x25501ea68353c,0x24f01e868353b,0x24e01ea67363b,0x24801e867363a,0x24501e666363a,0x23f01e4663639,0x23d01e2653639,0x23401de643638,0x22b01d9633637,0x22201d5623636,0x21c01d2623635,0x21a01d0613635,0x21101cb603634,0x21201cd603734,0x20901c85f3733,0x20001c25e3732,0x1f701bc5d3731,0x1ee01b65c3730,0x1e501b05b372f,0x1de01ac5b372e,0x1db01a95a372e,0x1d501a55a372d,0x1d201a359372d,0x1cc019f59372c,0x1c9019c58372c,0x1c2019858372b,0x1bf019557372b,0x1b9019157372a]
  | 2 => #[0x1b00189563729,0x1a70184553828,0x19c017b543727,0x19d017c543827,0x1970177543826,0x1940174533826,0x18d016f533825,0x1830167523824,0x17d0163523823,0x179015f513823,0x173015a513822,0x16f0157503822,0x1690152503821,0x15f01494f3820,0x15801444f381f,0x15401404e381f,0x14e013b4e381e,0x14a01374d381e,0x14301324d381d,0x13d012c4d381c,0x13201234c381b,0x12701194b381a,0x12101144b3819,0x11c010f4a3819,0x116010a4a3918,0x10b0100493917,0x10400f9493816,0x10400fa493916,0xf800ef483915,0xf200e9483914,0xe600de473913,0xdf00d8473912,0xd200cc463911,0xcc00c6463910,0xbe00b945390f,0xb700b345390e,0xb000ac44390e,0xa900a544390d,0xa2009f44390c,0x93009043390b,0x8c008943390a,0x850083433909,0x7a0078423909,0x730071423908,0x6c006a423907,0x650064423906,0x570056413906,0x4f004e413905,0x470047413904,0x400040413903,0x270027403a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3e3a03,0x3e3a04,0x3e3a05,0x3e3a06,0x3d3a07,0x3d3a08]
  | 3 => #[0x20001e3d3a09,0x3600333d3a0a,0x4600433d3a0b,0x40003d3c3a0c,0x50004c3c3a0d,0x5e005a3c3a0e,0x6a00663c3a0f,0x7600713c3a10,0x81007c3c3a11,0x8c00863c3a12,0x96008f3c3a13,0xa000993c3a14,0xaa00a23c3a15,0xb400ab3c3a16,0xbe00b43c3b17,0xc600bc3c3a18,0xc700bc3c3b18,0xd000c53c3b19,0xe000d33d3b1a,0xe800db3d3b1b,0xf100e33d3b1c,0xf900ea3d3b1d,0x10200f13d3b1e,0x10a00f93d3b1f,0x11000fe3e3b1f,0x11801053e3b20,0x120010c3e3b21,0x12801133e3b22,0x135011f3f3b23,0x13d01253f3b24,0x145012c3f3b25,0x1510136403b26,0x159013d403b27,0x1640147413b28,0x16c014d413b29,0x1770156423b2a,0x17f015c423b2b,0x18a0165433b2c,0x192016b433b2d,0x195016e443b2d,0x19c0174443b2e,0x1a00177453b2e,0x1a7017c453b2f,0x1af0181453b30,0x1b20184463b30,0x1b9018a463b31,0x1bc018c473b31,0x1c40192473b32,0x1cf019b483c33,0x1ce0199483b33,0x1d801a1493b34,0x1da01a3493c34,0x1e101a8493c35,0x1e301a84a3b35,0x1e401aa4a3c35,0x1eb01af4a3c36,0x1ee01b24b3c36,0x1f101b44c3c36,0x1f801b94c3c37,0x20201bf4d3c38,0x20c01c64e3c39,0x20f01c84f3c39,0x21601cd4f3c3a,0x21801cf503c3a]
  | 4 => #[0x22001d3503c3b,0x22201d5513c3b,0x22501d7523c3b,0x22c01db523c3c,0x22e01dd533c3c,0x23801e2543c3d,0x23a01e4553c3d,0x23d01e6563c3d,0x24401ea563c3e,0x24601ec573c3e,0x24801ed583c3e,0x24b01ef593c3e,0x25201f2593c3f,0x25401f45a3c3f,0x25601f65b3c3f,0x25901f75c3c3f,0x25b01f95d3c3f,0x25d01fb5e3c3f,0x25f01fc5f3c3f,0x25b01fb603c3e,0x25d01fc613c3e,0x25601f9613c3d,0x25001f6613c3c,0x25201f8623c3c,0x24b01f5623c3b,0x24501f2623c3a,0x23e01ee623c39,0x23701eb623c38,0x23101e8623c37,0x22a01e4623c36,0x22401e1623c35,0x22101df613c35,0x21b01db613c34,0x21401d7613c33,0x20e01d3613c32,0x20b01d1603c32,0x20501cd603c31,0x1fe01c9603c30,0x1f501c35f3c2f,0x1ef01bf5f3c2e,0x1e501b85e3c2d,0x1df01b45e3c2c,0x1d601ad5d3c2b,0x1d001a95d3c2a,0x1c601a25c3c29,0x1bd019b5b3c28,0x1b701965b3c27,0x1ad018f5a3c26,0x1a7018a5a3c25,0x1a40187593c25,0x19e0182593c24,0x194017b583c23,0x18e0176583c22,0x185016e573c21,0x17b0166563c20,0x1750161563c1f,0x16b0158553c1e,0x1610150543c1d,0x1580147533c1c,0x1510142533c1b,0x1470139523c1a,0x1410134523c19,0x13d0130513c19,0x137012b513c18]
  | 5 => #[0x1330127503c18,0x12d0122503c17,0x127011d503c16,0x12201184f3c16,0x11c01134f3c15,0x11201094e3c14,0x10700ff4d3c13,0x10100fa4d3c12,0xfc00f54c3c12,0xf600f04c3c11,0xf100ea4b3c11,0xeb00e54b3c10,0xdf00da4a3c0f,0xd900d54a3c0e,0xcd00c9493c0d,0xc000bd483c0c,0xbb00b8483c0b,0xae00ab473c0a,0xa600a4463c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x8c008b453c07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423b04,0x520052423c03,0x3a003a413c02,0x380038413b01,0xf000f403b01,0x403b00,0x3f3b00,0x3e3b01,0x3d3b01,0x3d3b02,0x3c3b03,0x3b3b04,0x3b3b05,0x3a3b05,0x3a3b06,0x393b07,0x393b08,0x383b08,0x383b09,0x373b0a,0x373b0b,0x363b0c,0x353b0d,0x343b0e,0x40003343b0f,0xb0007333b10,0x11000c333b11,0x170010323b12,0x1c0014313b13,0x220018313b14,0x220018303b14,0x27001b303b15,0x2b001e2f3b16,0x3000222f3b17,0x3000222e3b17,0x3400252e3b18,0x3800282e3b19]
  | 6 => #[0x3c002a2d3b1a,0x4e00422d3b1b,0x5400472c3b1c,0x67005a2c3a1d,0x6e00602b3b1e,0x7f006f2b3a1f,0x8400742a3a20,0x9400832a3a21,0xa200902a3a22,0x990087293a22,0xa70094293a23,0xb500a1293a24,0xc200ac293a25,0xba00a5283a25,0xc700b0283a26,0xd400bb283a27,0xd900bf273a28,0xe400ca273a29,0xf000d4273a2a,0xfb00de273a2b,0x10600e7273a2c,0x11100f1273a2d,0x10c00eb263a2d,0x11600f4263a2e,0x12100fd263a2f,0x12b0106263a30,0x136010e263a31,0x13e0115263932,0x1400117263a32,0x14a011f263a33,0x148011d263933,0x14d0121273933,0x1560129273934,0x1600130273935,0x16a0138273936,0x1770143283937,0x181014a283938,0x18a0151283939,0x18e0155293939,0x197015b29393a,0x19b015f2a393a,0x1a401652a393b,0x1a801692b393b,0x1b1016f2b393c,0x1af016c2b383c,0x1b401722c393c,0x1bb01762c383d,0x1bf01792d383d,0x1cb01812e383e,0x1ce01842f383e,0x1d2018730383e,0x1da018d30383f,0x1de019031383f,0x1e1019332383f,0x1e4019533383f,0x1e8019834383f,0x1e6019534373f,0x1eb019b35383f,0x1e9019835373f,0x1ec019b36373f,0x1ef019d37373f,0x1f301a038373f,0x1f601a339373f,0x1ee019e39373e]
  | 7 => #[0x1f101a13a373e,0x1f401a33b373e,0x1f701a63c373e,0x1f001a13c373d,0x1f301a43d373d,0x1f601a63e373d,0x1ee01a23e373c,0x1f001a23f363c,0x1f301a440363c,0x1eb01a040363b,0x1ee01a241363b,0x1e901a042363a,0x1ec01a243363a,0x1e5019e433639,0x1e0019c443638,0x1dc019a453637,0x1d70198463636,0x1d60195463536,0x1ce0191463535,0x1d10193473535,0x1ca018f473534,0x1c6018d483533,0x1bf0188483532,0x1b80183483531,0x1bb0186493531,0x1b40181493530,0x1ad017c49352f,0x1b0017f4a352f,0x1a9017b4a352e,0x1a101744a342d,0x1a201764a352d,0x19b01714a352c,0x19a016f4a342c,0x196016d4b342b,0x18f01684b342a,0x18801634b3429,0x182015e4b3428,0x17b01594b3427,0x17401544b3426,0x16d014f4b3425,0x167014a4b3424,0x16001454b3423,0x15f01444b3323,0x15901404b3422,0x15201394b3321,0x14b01344b3320,0x145012f4b331f,0x13e012a4b331e,0x13701254b331d,0x131011f4b331c,0x12601164a331b,0x12001104a331a,0x119010b4a3319,0x11301064a3318,0x10800fb493317,0x10700fb493217,0x10100f6493316,0xfb00f1493315,0xfa00f0493215,0xf400ea493214,0xe800e0483213,0xe200da483212,0xdc00d5483211,0xcf00c9473210]
  | 8 => #[0xc900c347320f,0xc300be47320e,0xbc00b746320e,0xb600b146320d,0xb000ac46320c,0xa2009f45320b,0x9c009945320a,0x9b009945310a,0x8c008a443109,0x860084443108,0x81007f443107,0x760074433107,0x70006f433106,0x6a0069433105,0x570056423104,0x520051423103,0x40003f413103,0x3a0039413102,0x380038413101,0xf000f403101,0x403100,0x3f3100,0x3f3000,0x3e3100,0x3e3101,0x3d3002,0x3d3003,0x3c3004,0x3b3004,0x3b3005,0x3b3006,0x3a3007,0x393007,0x393008,0x383009,0x37300a,0x37300b,0x36300c,0x35300d,0x352f0d,0x352f0e,0x342f0f,0x332f0f,0x332f10,0x322f11,0x312f12,0x302f13,0x302f14,0x2f2f15,0x2e2f16,0x2e2f17,0x2d2f17,0x2d2e17,0x2c2e18,0x2c2e19,0x2b2e1a,0x2a2e1b,0x2a2e1c,0x292e1c,0x292e1d,0x282e1e,0x272e1f,0x2d001e272e20,0x262e20]
  | 9 => #[0x380027262e21,0x252d21,0x3c002a252d22,0x590044252d23,0x450032242d23,0x60004a242d24,0x4e003a232d24,0x670050232d25,0x570041222d25,0x6e0056222d26,0x74005b212d27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a,0x9100731f2c2a,0xa100811f2c2b,0x9700781e2c2b,0xa700861e2c2c,0x9d007d1d2c2c,0xad008b1d2c2d,0xb3008f1c2c2e,0xc1009c1c2c2f,0xb900941b2c2f,0xc700a01b2c30,0xbf00981a2c30,0xcd00a41a2c31,0xc6009d192c31,0xc20099192b31,0xd000a5192b32,0xde00b0192b33,0xd600a9182b33,0xe400b4182b34,0xdc00ae172b34,0xe900b8172b35,0xef00bd162b36,0xfc00c7162b37,0xf600c1152b37,0xf200bd152a37,0xff00c7152a38,0xf800c1142a38,0x10500cb142a39,0xfe00c5132a39,0x10b00cf132a3a,0x11700d8132a3b,0x11100d3122a3b,0x10d00ce12293b,0x11900d712293c,0x11300d211293c,0x11f00db11293d,0x11900d610293d,0x12500df10293e,0x12200db10283e,0x12700e011283e,0x13200e811283f,0x13400e812273f,0x13800ec12283f,0x13900ec13273f,0x13e00f114273f,0x14000f115263f,0x13500e915263e,0x13a00ee16263e,0x13f00f217263e,0x14400f718263e]
  | 10 => #[0x13a00ef18263d,0x13700eb18253d,0x13c00f019253d,0x13200e819253c,0x13700ed1a253c,0x13c00f11b253c,0x13200ea1b253b,0x13700ef1c253b,0x13400ea1c243b,0x13c00f31d253b,0x13200ec1d253a,0x13400ec1e243a,0x12a00e51e2439,0x12f00ea1f2439,0x13400ef202439,0x12b00e8202438,0x13000ec212438,0x12600e5212437,0x12b00ea222437,0x12100e3222436,0x12400e4232336,0x12000e2242335,0x11b00e0252334,0x12100e4262334,0x11700de262333,0x11d00e3272333,0x11300dc272332,0x10f00da282331,0x10d00d6282231,0x11200db292231,0x10900d4292230,0x10500d22a222f,0x10b00d82b222f,0x10100d12b222e,0x10700d62c222e,0xfe00cf2c222d,0x10400d52d222d,0xfb00ce2d222c,0xf800ca2d212c,0xf500c92e212b,0xf200c82f212a,0xef00c6302129,0xe600bf302128,0xec00c5312128,0xe300be312127,0xe000bd322126,0xd500b3322025,0xdc00b9332025,0xd300b2332024,0xd000b1342023,0xce00b1352022,0xc500a9352021,0xc400a9362020,0xba00a136201f,0xc000a7371f1f,0xb7009f371f1e,0xae0097371f1d,0xad0098381f1c,0xac0098391f1b,0xa30090391f1a,0xa300913a1f19,0x9900893a1f18,0x9000813a1f17,0x8e007f3a1e17]
  | 11 => #[0x9800893b1e17,0x8f00813b1e16,0x8600793b1e15,0x87007b3c1e14,0x7e00733c1e13,0x74006a3c1e12,0x76006d3d1e11,0x6d00653d1e10,0x61005a3d1d0f,0x66005f3e1d0e,0x5c00563e1d0d,0x52004d3e1d0c,0x4700423e1d0b,0x3a00373e1d0a,0x4600423f1d09,0x3b00383f1d08,0x2e002c3f1c07,0x1f001e3f1c06,0x3f1c05,0x3f1c04,0x3f1c03,0x3f1c02,0x3f1c01,0x3f1c00,0x3f1b00,0x3f1b01,0x3f1b02,0x3f1b03,0x3f1b04,0x3f1b05,0x3e1b06,0x3e1b07,0x3e1a07,0x11000f3e1a08,0x2800253e1a09,0x3700333e1a0a,0xc00093d1a0a,0x2900253d1a0b,0x3a00343d1a0c,0x4700413d1a0d,0x3f00383c1a0e,0x4d00453c1a0f,0x4b00433c190f,0x44003c3b1910,0x5200483b1911,0x5e00533b1912,0x5b004f3a1913,0x67005a3a1914,0x640056391915,0x700060391916,0x7b006a391917,0x6c005b381817,0x770065381818,0x82006e381819,0x760063371819,0x81006c37181a,0x81006a36181b,0x8b007336181c,0x80006935181c,0x8b007235181d,0x96007b35181e,0x8c007134181e,0x94007734171f,0x940076331720]
  | 12 => #[0x9f007e331721,0x950075321721,0xa0007e321722,0xa1007d311723,0x9e0079311623,0xa2007d301724,0xad0085301725,0xa90081301625,0xa000792f1625,0xab00812f1626,0xad00812e1627,0xaf00812d1628,0xb900892d1629,0xb100812c1629,0xb700842c152a,0xaf007c2b152a,0xb900842b152b,0xb1007d2a152b,0xbb00842a152c,0xbe008529152d,0xc0008628152e,0xc3008627152f,0xb6007926142f,0xc10081261430,0xcb0088261431,0xc40082251431,0xbc007b241431,0xc70082241432,0xca0083231433,0xc2007d221433,0xcd0084221434,0xc5007e211434,0xbf0077211334,0xca007e211335,0xc20078201335,0xcd007f201336,0xc600791f1336,0xd100801f1337,0xc9007a1e1337,0xba006c1d1237,0xcd007b1d1338,0xbe006e1c1238,0xc900751c1239,0xc1006f1b1239,0xcd00761b123a,0xc500701a123a,0xc9007119123b,0xc1006919113b,0xb9006318113b,0xc5006a18113c,0xbd006417113c,0xb4005e16113c,0xc1006616113d,0xb8006015113d,0xaf005715103d,0xb3005814103e,0xaa005213103e,0x950041120f3e,0xa1004b12103e,0xaf005412103f,0xa3004a120f3f,0x9a0043110f3f,0x810031100e3f,0x700026100d3f]
  | 13 => #[0x5b001b100d3e,0x41000e100c3e,0x110001100c3d,0x39000b110c3d,0x110c3c,0x120b3c,0x120b3b,0x130b3b,0x130b3a,0x140b39,0x140a39,0x140a38,0x150a38,0x150a37,0x160a36,0x160936,0x160a35,0x170935,0x170934,0x180934,0x180933,0x190932,0x190831,0x1a0831,0x1a0830,0x1b0830,0x1b082f,0x1c082e,0x1c072e,0x1c082d,0x1d082d,0x1d072c,0x1e072c,0x1e072b,0x1f072a,0x1f0729,0x200729,0x200728,0x200628,0x210627,0x220626,0x230625,0x230624,0x240624,0x240623,0x250622,0x250521,0x260521,0x270520,0x27051f,0x28051e,0x29051e,0x29051d,0x29041c,0x2a041c,0x2b041b,0x2b041a,0x2c0419,0x2d0419,0x2d0418,0x2d0417,0x2e0417,0x2f0416,0x2f0415]
  | 14 => #[0x300315,0x300314,0x310314,0x310313,0x320312,0x330311,0x330310,0x340210,0x34030f,0x35030e,0x35020d,0x36020d,0x36020c,0x37020c,0x37020b,0x38020a,0x390209,0x390208,0x3a0108,0x3a0107,0x3b0106,0x3b0105,0x3c0104,0x3d0103,0x3d0002,0x3e0101,0x3f0000,0x400000,0x400001,0x380038410002,0x380038410003,0x4f004f420004,0x4f004f420005,0x4f004f420006,0x610061430006,0x610061430007,0x610061430008,0x700070440008,0x700070440009,0x70007044000a,0x7d007d45000b,0x7d007d45000c,0x7d007d45000d,0x89008946000e,0x89008946000f,0x890089460010,0x890089460011,0x940094470011,0x940094470012,0x940094470013,0x940094470014,0x940094470015,0x9e009e480016,0x9e009e480017,0x9e009e480018,0x9e009e480019,0x9e009e48001a,0x9e009e48001b,0xa800a849001b,0x9e009e48001c,0xa800a849001d,0xa800a849001e,0xa800a849001f,0xa800a8490020]
  | 15 => #[0xa800a8490021,0xa800a8490022,0xa800a8490023,0x9e009e480023,0xa800a8490024,0x9e009e480025,0x9e009e480026,0x9e009e480027,0x9e009e480028,0x9e009e480029,0x940094470029,0x94009447002a,0x94009447002b,0x94009447002c,0x94009447002d,0x89008946002d,0x89008946002e,0x89008946002f,0x7d007d45002f,0x7d007d450030,0x7d007d450031,0x700070440031,0xac0070440132,0x700070440032,0xaa0061430133,0xab0061430134,0xa9004f420134,0xa9004f420135,0xd90038410236,0xda0038410237,0xd7001d400237,0xd9001d400238,0xd5001d3f0238,0xf1002c3e0339,0xd3001d3e0239,0xf0002c3d033a,0xeb002c3c033a,0xee002c3c033b,0xea002b3b033b,0xff00393a043c,0xfb003939043c,0xfe003939043d,0xfa003938043d,0xf6003837043d,0xf9003937043e,0x107004636053e,0x103004535053e,0xfe004534053e,0x103004534053f,0xfe004433053f,0x10e005233063f,0x109005132063f,0x104005031063f,0x100004f30063f,0xfa004e2f063f,0x109005a2f073f,0x10400592e073f,0xff00582d073f,0xf900562c073f,0x10600622c083f,0x10100612b083f,0xee00532b073e,0xf5005d2a083e,0xef005b29083e]
  | 16 => #[0xe9005929083d,0xee006228093d,0xe8006027093d,0xe1005d27093c,0xdb005a26093c,0xe60065260a3c,0xde0063260a3b,0xd3005826093b,0xd7005f250a3b,0xcf005c250a3a,0xc60058250a39,0xbf0054240a39,0xca005f240b39,0xc0005a240b38,0xb90056230b38,0xb70056240b37,0xa4004b230b36,0x990046230b35,0xa40050230c35,0x990049230c34,0x8d0043230c33,0x80003b230c32,0x7d003c230d31,0x620029230c30,0x6f0033230d30,0x5e0029230d2f,0x4a001c230d2e,0x48001b240d2d,0x400018240e2c,0x1c0005240e2b,0x240e2a,0x170004250e2a,0x250e29,0x250e28,0x260e27,0x260e26,0x260f26,0x260f25,0x270f24,0x270f23,0x280f22,0x281021,0x291020,0x290f20,0x29101f,0x2a101e,0x2a101d,0x2b101c,0x2c101b,0x2c111a,0x2d1119,0x2d1118,0x2e1117,0x2f1116,0x2f1115,0x301114,0x301113,0x311213,0x311212,0x321211,0x321210,0x33120f,0x34120f,0x34120e]
  | 17 => #[0x34120d,0x35130d,0x36130c,0x36120b,0x36130b,0x37130a,0x381309,0x381308,0x391307,0x3a1307,0x3a1306,0x3a1405,0x3b1405,0x3c1404,0x3c1403,0x3d1402,0x3e1401,0x3e1400,0x3f1400,0x401400,0xd000d401401,0x380038411501,0x380038411502,0x4f004f421503,0x540052421504,0x660064431505,0x720070441505,0x760074441506,0x850082451507,0x92008e461508,0x960092461509,0x970092461609,0xa3009e47160a,0xa800a147160b,0xaf00a948160b,0xb400ac48160c,0xbf00b649160d,0xc400ba49160e,0xca00c04a160e,0xcf00c34a160f,0xd600ca4b170f,0xda00cd4b1710,0xe400d44c1611,0xe500d64c1711,0xef00de4d1712,0xf300e14d1713,0xf900e64e1713,0xfd00e84e1714,0x10200eb4e1715,0x10700f04f1715,0x10b00f24f1716,0x11100f9501816,0x11600fb501817,0x11f0101511818,0x1240104511819,0x12d010952181a,0x136010f53181b,0x13b011153181c,0x144011554181d,0x148011754181e,0x14a011b54191e,0x152011f55191f,0x15b0123561920,0x1600125561921]
  | 18 => #[0x1680128571922,0x16d0129571923,0x171012b581923,0x176012b581924,0x1800134591a25,0x1850135591a26,0x18d01375a1a27,0x19201375a1a28,0x19501385b1a28,0x19a01395b1a29,0x19f01395b1a2a,0x1a2013a5c1a2a,0x1a7013a5c1a2b,0x1a901425c1b2b,0x1ae01425c1b2c,0x1b101435d1b2c,0x1b601435d1b2d,0x1bb01435d1b2e,0x1c301445e1b2f,0x1c001435d1b2f,0x1c801445e1b30,0x1d0014d5e1c31,0x1d8014d5f1c32,0x1dd014d5f1c33,0x1e2014d5f1c34,0x1e7014d5f1c35,0x1e901565f1d35,0x1ef01565f1d36,0x1f10156601d36,0x1f70156601d37,0x1f401565f1d37,0x1fc0156601d38,0x1f901565f1d38,0x1fe01565f1d39,0x2010156601d39,0x201015f5f1e39,0x206015f5f1e3a,0x20c015f5f1e3b,0x211015f5f1e3c,0x20f015f5e1e3c,0x21101675e1f3c,0x21701675e1f3d,0x21401675d1f3d,0x21a01675d1f3e,0x21701675c1f3e,0x21a016f5c203e,0x218016e5b203e,0x21d016f5b203f,0x21b016e5a203f,0x219016e59203f,0x21b017559213f,0x219017558213f,0x216017457213f,0x214017356213f,0x214017a55223f,0x20c017854223e,0x209017753223e,0x207017652223e,0x201017a51233d,0x1fe017950233d,0x1fb01784f233d,0x1f501764f233c,0x1f301754e233c,0x1ea01724d233b]
  | 19 => #[0x1ec01774d243b,0x1e901764c243b,0x1e301744c243a,0x1e001724b243a,0x1d7016e4a2439,0x1d4016c492439,0x1cd016a492438,0x1ca0168482438,0x1cd016c482538,0x1c6016a482537,0x1c10163472437,0x1bc0165472536,0x1b90163462536,0x1b30160462535,0x1b0015d452535,0x1a9015a452534,0x1a60158442534,0x19f0154442533,0x195014e432532,0x1970151432632,0x194014f422632,0x18d014b422631,0x1860147422630,0x1820144412630,0x17b014041262f,0x171013940262e,0x16a013440262d,0x16701333f272d,0x160012f3f272c,0x159012a3f272b,0x15401263e272b,0x14d01213e272a,0x146011c3e2729,0x14101173d2729,0x13a01123d2728,0x132010d3d2727,0x12b01073d2726,0x12701053c2826,0x11f00ff3c2825,0x11600f73c2724,0x11800f93c2824,0x11000f33c2823,0x10800ed3c2822,0x10200e73b2822,0xfa00e13b2821,0xf200da3b2820,0xea00d43b281f,0xe200cd3b281e,0xd400c13a291d,0xcb00b93a291c,0xc200b13a291b,0xb900a93a291a,0xb000a13a2919,0xa600993a2918,0x9d00903a2917,0x9300873a2916,0x89007f3a2a15,0x7e00753a2a14,0x7200693a2913,0x73006a3a2a13,0x66005f3a2a12,0x74006c3b2a12,0x6800613b2a11,0x5c00553b2a10]
  | 20 => #[0x4d00483b2a0f,0x3d00383b2a0e,0x2800243b2a0d,0x3b2a0c,0x3b2a0b,0x3b2b0b,0x3c2b0a,0x3c2b09,0x3c2b08,0x3d2b07,0x3d2b06,0x3d2b05,0x3d2b04,0x3e2b03,0x3e2b02,0x3e2b01,0x3f2b01,0x403000,0xf000f403001,0x1b001b403002,0x40003f413003,0x460046413004,0x4e004d413005,0x630062423006,0x6a0069423007,0x7c007a433008,0x830080433009,0x8a008743310a,0x93009044310a,0x99009644300b,0x99009644310b,0xa800a445310c,0xae00aa45310d,0xb500b045310e,0xbc00b746310e,0xc200bc46310f,0xcf00c8473110,0xd500ce473111,0xe100d9483112,0xe800df483113,0xed00e4493113,0xf300ea493114,0xff00f44a3115,0x10500fa4a3116,0x10600fa4a3216,0x11101044b3217,0x117010a4b3218,0x11c010e4c3218,0x12201134c3219,0x12d011d4d321a,0x13301224d321b,0x13701264e321b,0x13d012b4e321c,0x14701344f321d,0x14e01394f321e,0x152013c50321e,0x158014150321f,0x1620149513220,0x169014f513321,0x16c0153523321,0x1720156523222,0x176015b533322,0x17c015f533323,0x1860167543324]
  | 21 => #[0x18f016f553325,0x1960173553326,0x1990176563326,0x19f017a563327,0x1a2017d573327,0x1a80182573328,0x1b20188583329,0x1bb018f59332a,0x1c1019359332b,0x1c401965a332b,0x1cb019c5a342c,0x1ce019e5b342c,0x1d301a05b332d,0x1d501a25b342d,0x1d701a45c342d,0x1de01a85c342e,0x1e101ab5d342e,0x1e701ae5d342f,0x1ea01b05e342f,0x1f001b45e3430,0x1f201b65f3430,0x1f901ba5f3431,0x20201bf603432,0x20a01c4613433,0x21101c7613434,0x21301c9623434,0x21501cc623534,0x21d01d1633535,0x21c01ce633435,0x22601d6643536,0x22c01d8643537,0x22f01da653537,0x23501dd653538,0x23701de663538,0x23e01e1663539,0x24001e2673539,0x24601e567353a,0x24901e668353a,0x25101ea69353b,0x25301ed69363b,0x25901ef69363c,0x25b01f16a363c,0x26101f36a363d,0x26401f46b363d,0x26a01f66b363e,0x26c01f76c363e,0x27201f96c363f,0x27401fd6c373f,0x27201fc6b373f,0x26c01fa6b373e,0x26d01fd6b383e,0x26901f86a373e,0x26b01fc6a383e,0x26501fa6a383d,0x26201f969383d,0x25c01f669383c,0x25a01f568383c,0x25301f368383b,0x25101f167383b,0x24b01ee67383a,0x24801ed66383a,0x24201ea663839,0x24001e9653839,0x23701e4643838]
  | 22 => #[0x23801e7643938,0x22f01e2633937,0x22e01df633837,0x22601dd623936,0x22001d9623935,0x21d01d7613935,0x21401d2603934,0x20b01cc5f3933,0x20201c65e3932,0x1f901c05d3931,0x1f001ba5c3930,0x1e701b45b392f,0x1e001b05b392e,0x1de01ad5a392e,0x1d701a95a392d,0x1d401a659392d,0x1ce01a259392c,0x1cb019f58392c,0x1c4019b58392b,0x1c1019857392b,0x1bc0195573a2a,0x1b1018d563929,0x1b2018e563a29,0x1a90187553a28,0x19f017f543a27,0x199017a543a26,0x1950177533a26,0x18f0172533a25,0x185016a523a24,0x17e0165523a23,0x17b0161513a23,0x174015c513a22,0x1710159503a22,0x16a0154503a21,0x160014b4f3a20,0x15a01464f3a1f,0x15601424e3a1f,0x14f013d4e3a1e,0x14b01394d3a1e,0x14501344d3a1d,0x13e012e4d3a1c,0x13401254c3a1b,0x129011b4b3a1a,0x12201154b3a19,0x11d01114a3a19,0x117010b4a3a18,0x10b0100493a17,0x10500fb493a16,0xf900f0483a15,0xf200ea483a14,0xe600de473a13,0xe700df473b13,0xe000d9473b12,0xd300cc463a11,0xd300cd463b11,0xcc00c7463b10,0xbf00ba453b0f,0xb800b4453b0e,0xb100ac443b0e,0xaa00a6443b0d,0xa3009f443b0c,0x930090433b0b,0x8c008a433b0a,0x850083433b09]
  | 23 => #[0x7b0079423b09,0x730072423b08,0x6c006b423b07,0x650064423b06,0x570056413b06,0x4f004f413b05,0x480047413b04,0x400040413b03,0x270027403b03,0x1c001c403b02,0x3f3b01,0x3f3b02,0x3e3b03,0x3e3b04,0x3e3b05,0x3e3b06,0x3d3b07,0x3d3b08,0x21001f3d3b09,0x3600343d3b0a,0x4700443d3b0b,0x41003e3c3b0c,0x51004d3c3b0d,0x5e005a3c3b0e,0x6c00673c3c0f,0x7700723c3b10,0x83007d3c3c11,0x8d00873c3c12,0x9700903c3b13,0x9800913c3c13,0xa2009a3c3c14,0xac00a33c3c15,0xb500ac3c3c16,0xbf00b53c3c17,0xc800bd3c3c18,0xd100c63c3c19,0xe100d43d3c1a,0xe900dc3d3c1b,0xf200e43d3c1c,0xfa00eb3d3c1d,0x10300f23d3c1e,0x10b00fa3d3c1f,0x11100ff3e3c1f,0x11901063e3c20,0x121010d3e3c21,0x12901143e3c22,0x13601203f3c23,0x13e01263f3c24,0x146012d3f3c25,0x1520138403c26,0x15a013e403c27,0x1660148413c28,0x16d014e413c29,0x1780158423c2a,0x180015e423c2b,0x18b0167433c2c,0x193016c433c2d,0x1960170443c2d,0x19e0175443c2e,0x1a10178453c2e,0x1a8017e453c2f,0x1b00183453c30,0x1b30186463c30,0x1ba018b463c31]
  | 24 => #[0x1be018e473c31,0x1c50193473c32,0x1e401b75e3b2d,0x1d501ac5d3b2b,0x1c501a05c3b29,0x1bc01995b3b28,0x1b601955b3b27,0x1ad018d5a3b26,0x1a601895a3b25,0x1a30186593b25,0x19d0181593b24,0x1940179583b23,0x18e0175583b22,0x184016d573b21,0x17a0165563b20,0x1740160563b1f,0x16b0158553b1e,0x161014f543b1d,0x1570146533b1c,0x1510142533b1b,0x1470139523b1a,0x1410134523b19,0x13d0130513b19,0x137012b513b18,0x1320126503b18,0x12c0121503b17,0x127011c503b16,0x12201184f3b16,0x11c01134f3b15,0x11101094e3b14,0x10700ff4d3b13,0x10100fa4d3b12,0xfc00f44c3b12,0xf600ef4c3b11,0xf000ea4b3b11,0xea00e54b3b10,0xdf00da4a3b0f,0xd900d44a3b0e,0xcd00c9493b0d,0xc000bd483b0c,0xc000bd483a0c,0xba00b8483b0b,0xad00ab473b0a,0xa600a3463a0a,0xa0009e463a09,0x9a0098463a08,0x910090453a08,0x8c008a453a07,0x7c007b443a06,0x6b006a433a05,0x660065433a04,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0x3e3a01,0x3d3a01,0x3d3a02,0x3c3a03,0x3b3a04,0x3b3a05,0x3a3a05,0x3a3a06,0x393a07]
  | 25 => #[0x393a08,0x383a08,0x383a09,0x373a0a,0x373a0b,0x363a0c,0x353a0d,0x35390d,0x343a0e,0x343a0f,0x333910,0x40003333911,0xa0007323912,0x10000b313913,0x15000e313914,0x15000e303914,0x1a0012303915,0x1f00152f3916,0x2300182f3917,0x2300182e3917,0x28001b2e3918,0x2c001e2e3919,0x3000212d391a,0x49003d2d391b,0x4f00432c391c,0x6500582c391d,0x6a005c2b391e,0x7d006d2b391f,0x8200722a3920,0x9200812a3921,0x9f008c2a3822,0x970085293922,0xa60092293923,0xb2009d293824,0xbf00a9293825,0xb700a1283825,0xc400ac283826,0xd000b8283827,0xd500bb273828,0xe100c6273829,0xed00d027382a,0xf800da27382b,0x10300e327382c,0x10e00ed27382d,0x10800e726382d,0x11300f026382e,0x11d00f926382f,0x1280102263830,0x12600ff263730,0x132010a263831,0x1300108263731,0x13a0110263732,0x1440118263733,0x149011d273733,0x1530124273734,0x15d012c273735,0x1660133273736,0x174013e283737,0x17d0145283738,0x186014c283739,0x18a0150293739,0x193015629373a,0x191015429363a,0x19501572a363a]
  | 26 => #[0x19e015d2a363b,0x1a201612b363b,0x1ab01672b363c,0x1af016a2c363c,0x1b701702c363d,0x1bb01732d363d,0x1c7017c2e363e,0x1cb017f2f363e,0x1ce018230363e,0x1cc017f30353e,0x1d4018430353f,0x1d8018731353f,0x1db018a32353f,0x1df018d33353f,0x1e2018f34353f,0x1e5019235353f,0x1e8019536353f,0x1ec019737353f,0x1ea019437343f,0x1ef019a38353f,0x1ed019738343f,0x1f0019a39343f,0x1e8019539343e,0x1eb01983a343e,0x1ef019a3b343e,0x1f2019d3c343e,0x1ea01983c343d,0x1ed019b3d343d,0x1f1019e3e343d,0x1e901993e343c,0x1ea01993f333c,0x1ec019c3f343c,0x1ed019b40333c,0x1e6019740333b,0x1e9019a41333b,0x1e4019842333a,0x1e7019a43333a,0x1e00196433339,0x1db0194443338,0x1d70192453337,0x1d5018f453237,0x1d30190463336,0x1d1018d463236,0x1ca0189463235,0x1cd018c473235,0x1c60187473234,0x1c20185483233,0x1bb0181483232,0x1b4017d483231,0x1b7017f493231,0x1b0017b493230,0x1a9017649322f,0x1ab01774a312f,0x1a401724a312e,0x19d016e4a312d,0x19601694a312c,0x19301684b312b,0x18c01634b312a,0x185015e4b3129,0x17e01594b3128,0x17701534b3027,0x17801554b3127,0x17101504b3126,0x16901494b3025]
  | 27 => #[0x16301444b3024,0x15c013f4b3023,0x156013b4b3022,0x14f01364b3021,0x14901314b3020,0x142012c4b301f,0x13c01264b301e,0x13501214b301d,0x12f011c4b301c,0x12e011b4b2f1c,0x12301124a2f1b,0x11d010d4a2f1a,0x11701074a2f19,0x11001024a2f18,0x10500f8492f17,0xff00f3492f16,0xf900ee492f15,0xf200e8492f14,0xe700de482f13,0xe000d8482f12,0xe000d8482e12,0xda00d2482e11,0xce00c7472e10,0xc700c1472e0f,0xc100bc472e0e,0xbb00b5462e0e,0xb400b0462e0d,0xae00aa462e0c,0xa1009d452e0b,0x9b0098452e0a,0x8c0089442e09,0x860084442e08,0x80007e442e07,0x750074432d07,0x6f006e432d06,0x6a0069432d05,0x570056422d04,0x510051422d03,0x3f003f412d03,0x390039412d02,0x380038412d01,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d00,0x3e2d01,0x3d2d02,0x3d2c02,0x3d2c03,0x3c2c04,0x3b2c04,0x3b2c05,0x3b2c06,0x3a2c07,0x392c07,0x392c08,0x382c09,0x372c0a,0x372c0b,0x362c0c,0x352c0d,0x352b0d,0x352b0e,0x342b0f]
  | 28 => #[0x332b0f,0x332b10,0x322b11,0x312b12,0x302b13,0x302b14,0x2f2b15,0x2e2b16,0x2e2b17,0x2d2b17,0x2d2a17,0x2c2a18,0x2c2a19,0x2b2a1a,0x2a2a1b,0x2a2a1c,0x292a1c,0x292a1d,0x282a1e,0x272a1f,0x27291f,0x272a20,0x262a20,0x70001262921,0x252921,0x200010252922,0x470033252923,0x2e001c242923,0x4f0039242924,0x390025232924,0x570040232925,0x43002d222925,0x5e0046222926,0x65004c212927,0x7a005e212928,0x68004d202828,0x7c005f202829,0x8300641f282a,0x9400731f282b,0x8900691e282b,0x9a00781e282c,0x8f006e1d282c,0xa0007c1d282d,0xa600811c282e,0xa2007d1c272e,0xb5008d1c282f,0xac00851b282f,0xa800811b272f,0xb7008e1b2730,0xae00851a2730,0xbd00921a2731,0xb5008a192731,0xc30096192732,0xd100a1192733,0xc9009a182733,0xd600a5182734,0xcf009e172734,0xd900a5172635,0xde00a9162636,0xeb00b3162637,0xe400ad152637,0xf100b7152638,0xea00b1142638,0xf700ba142639]
  | 29 => #[0xf300b6142539,0xec00b0132539,0xf900ba13253a,0x10500c313253b,0xff00bd12253b,0x10b00c612253c,0x10700c112243c,0x10500c111253c,0x10100bc11243c,0x10c00c511243d,0x10600c010243d,0x11200c810243e,0x11800cd11243e,0x11400c911233e,0x11f00d111233f,0x12500d512233f,0x12100d012223f,0x12600d513223f,0x12c00da14223f,0x12d00d915213f,0x12200d215213e,0x12800d716213e,0x12d00db17213e,0x13200df18213e,0x12800d918213d,0x12400d418203d,0x12a00d819203d,0x11f00d119203c,0x12500d61a203c,0x12a00da1b203c,0x12000d41b203b,0x12500d81c203b,0x12200d31c1f3b,0x12700d81d1f3b,0x11d00d11d1f3a,0x12200d61e1f3a,0x11900cf1e1f39,0x11e00d41f1f39,0x12400d8201f39,0x11a00d2201f38,0x11f00d7211f38,0x11600d0211f37,0x11200cb211e37,0x11800d0221e37,0x10e00c9221e36,0x11300ce231e36,0x11000cd241e35,0x10c00cb251e34,0x11100d0261e34,0x10800c9261e33,0x10400c5261d33,0x10a00ca271d33,0x10100c3271d32,0xfd00c2281d31,0x10300c7291d31,0xfa00c1291d30,0xf700bf2a1d2f,0xfd00c52b1d2f,0xf300be2b1d2e,0xf700c02c1c2e,0xed00b92c1c2d,0xf400bf2d1c2d,0xea00b82d1c2c,0xe800b72e1c2b]
  | 30 => #[0xe500b62f1c2a,0xe200b6301c29,0xd900af301c28,0xdd00b1311b28,0xd400ab311b27,0xd200aa321b26,0xc900a3321b25,0xd000aa331b25,0xc700a3331b24,0xc500a3341b23,0xc400a3351b22,0xbb009c351b21,0xb80099351a21,0xb70099361a20,0xae0092361a1f,0xb6009a371a1f,0xad0092371a1e,0xa4008b371a1d,0xa4008c381a1c,0xa3008d391a1b,0x9a0085391a1a,0x98008339191a,0x9900853a1919,0x90007d3a1918,0x8600753a1917,0x91007f3b1917,0x8800773b1916,0x7e006f3b1915,0x8000733c1914,0x77006a3c1913,0x6d00623c1912,0x6b00603c1812,0x6f00653d1811,0x66005c3d1810,0x5b00533d180f,0x6100593e180e,0x5700513e180d,0x4d00473e180c,0x42003d3e180b,0x3500313e180a,0x3400303e170a,0x41003e3f1709,0x3600343f1708,0x2a00283f1707,0x1b00193f1706,0x3f1705,0x3f1604,0x3f1704,0x3f1703,0x3f1602,0x3f1601,0x3f1600,0x3f1502,0x3f1503,0x3f1504,0x3f1505,0x3e1506,0x3e1507,0x3e1508,0x21001e3e1509,0x32002d3e150a,0x3d140a,0x1c00173d140b,0x30002a3d140c]
  | 31 => #[0x3e00373d140d,0x33002b3c140e,0x4200393c140f,0x3900303b1410,0x48003d3b1411,0x5500483b1412,0x5300463b1312,0x4d003f3a1313,0x5a004a3a1314,0x550045391315,0x620050391316,0x6d0059391317,0x5b0048381217,0x6a0056381318,0x75005f381319,0x65004e371219,0x70005837121a,0x6f005536121b,0x7a005e36121c,0x6d005235121c,0x79005c35121d,0x84006435121e,0x78005934121e,0x7f005d34111f,0x7f005b331120,0x8a0064331121,0x7e005a321121,0x8a0062321122,0x8a0061311123,0x8a0060301124,0x950068301125,0x8500592f1025,0x9100612f1026,0x9100602e1027,0x92005f2d1028,0x9d00672d1029,0x93005e2c1029,0x98005f2c0f2a,0x95005e2b102a,0xa000662b102b,0x9000562a0f2b,0x9b005e2a0f2c,0x9d005e290f2d,0x9e005d280f2e,0xa0005d270f2f,0x8e004e260e2f,0x9a0055260e30,0xa5005c260e31,0x9c0055250e31,0x92004e240e31,0x9e0055240e32,0xa00055230e33,0x97004e220e33,0xa30056220e34,0x99004f210e34,0x8f0045210d34,0x9b004d210d35,0x920046200d35,0x9e004d200d36,0x9400461f0d36,0xa0004d1f0d37,0x9700471e0d37,0x8000351d0c37,0x9900471d0d38]
  | 32 => #[0x8300361c0c38,0x90003e1c0c39,0x8500371b0c39,0x93003e1b0c3a,0x8800371a0c3a,0x8c0038190c3b,0x7c002d190b3b,0x700026180b3b,0x7f002e180b3c,0x730027170b3c,0x65001f160b3c,0x770028160b3d,0x690021150b3d,0x520014150a3d,0x560015140a3e,0x43000d130a3e,0x12093e,0x260004120a3e,0x48000f120a3f,0x12000012093f,0x11093f,0x10083f,0x10073f,0x10073e,0x10063e,0x10063d,0x11063d,0x11063c,0x12053c,0x12053b,0x13053b,0x13053a,0x13043a,0x140439,0x140438,0x150438,0x150437,0x160436,0x160336,0x160335,0x170335,0x170334,0x180334,0x180333,0x180233,0x190332,0x190232,0x190231,0x1a0231,0x1a0230,0x1b0230,0x1b022f,0x1c022e,0x1c012e,0x1c012d,0x1d012d,0x1d012c,0x1e012c,0x1e012b,0x1f012a,0x1f002a,0x1f0129,0x200129,0x200028]
  | 33 => #[0x210027,0x220026,0x230025,0x230024,0x240024,0x240023,0x250022,0x250021,0x260021,0x270020,0x27001f,0x28001e,0x29001e,0x29001d,0x29001c,0x2a001c,0x2b001b,0x2b001a,0x2c0019,0x2d0019,0x2d0018,0x2d0017,0x2e0017,0x2f0016,0x2f0015,0x300015,0x300014,0x310014,0x310013,0x320012,0x330011,0x330010,0x340010,0x34000f,0x35000e,0x35000d,0x36000d,0x36000c,0x37000c,0x37000b,0x38000a,0x390009,0x390008,0x3a0008,0x3a0007,0x3b0006,0x3b0005,0x3c0004,0x3d0003,0x3e0001,0x81007d45010d,0x8c008946010e,0x8d008946010f,0x8f0089460110,0x910089460111,0x980094470111,0x990094470112,0x9b0094470113,0x9c0094470114,0xa90094470214,0xab0094470215,0xb4009e480216,0xb7009e480217,0xb9009e480218]
  | 34 => #[0xbb009e480219,0xc7009e48031a,0xca009e48031b,0xc500a849021b,0xcd009e48031c,0xd500a849031d,0xd800a849031e,0xdb00a849031f,0xdd00a8490320,0xea00a8490421,0xed00a8490422,0xf000a8490423,0xeb009e480423,0xf300a8490424,0xf1009e480425,0xf4009e480426,0xf8009e480427,0x101009e480527,0x105009e480528,0x108009e480529,0x1040094470529,0x107009447052a,0x10b009447052b,0x114009447062b,0x117009447062c,0x11b009447062d,0x117008946062d,0x11b008946062e,0x11e008946062f,0x11a007d45062f,0x11e007d450630,0x122007d450631,0x1270070440731,0x12b0070440732,0x12b0063430733,0x12f0063430734,0x12b0063420734,0x1390071420835,0x1300063420735,0x1390071410836,0x13d0071410837,0x13a0071400837,0x13e0071400838,0x13a00713f0838,0x143007e3f0938,0x143007d3e0939,0x144007d3d093a,0x140007d3c093a,0x144007d3c093b,0x14d00893c0a3b,0x14900893b0a3b,0x140007c3b093b,0x14a00893a0a3c,0x1450088390a3c,0x14a0088390a3d,0x1460088380a3d,0x14a0093370b3d,0x1500093370b3e,0x14c0092360b3e,0x1470091350b3e,0x1430090340b3e,0x1490091340b3f,0x1450090330b3f,0x14d009b330c3f]
  | 35 => #[0x148009a320c3f,0x1440098310c3f,0x1400097300c3f,0x14700a2300d3f,0x13b00952f0c3f,0x14300a02f0d3f,0x13e009e2e0d3f,0x13a009c2d0d3f,0x135009a2c0d3f,0x13d00a42c0e3f,0x13800a22b0e3f,0x13100a02b0e3e,0x12c009e2a0e3e,0x127009c290e3e,0x1200099290e3d,0x12200a0280f3d,0x11d009d270f3d,0x115009a270f3c,0x1100097260f3c,0x117009f26103c,0x10f009c26103b,0x1080093260f3b,0x109009825103b,0x101009525103a,0xf80091251039,0xf2008d241039,0xf90095241139,0xf00090241138,0xe9008b231138,0xe7008b241137,0xd60081231136,0xcc007b231135,0xd30082231235,0xc8007c231234,0xbe0075231233,0xb3006e231232,0xad006d231331,0x9b005e231230,0xa10065231330,0x95005c23132f,0x87005223132e,0x84005124132d,0x7c004c24142c,0x6b004024142b,0x59003124142a,0x68003e25142a,0x55002f251429,0x3c001d251428,0x38001a261427,0x261426,0x1f000a261526,0x261525,0x271524,0x271523,0x281522,0x281521,0x291520,0x29161f,0x2a161e,0x2a161d,0x2b161c,0x2c161b,0x2c161a,0x2c171a]
  | 36 => #[0x2d1719,0x2d1618,0x2d1718,0x2e1717,0x2f1716,0x2f1715,0x301714,0x301713,0x311813,0x311812,0x321811,0x321810,0x33180f,0x34180f,0x34180e,0x34180d,0x35180d,0x36180c,0x36180b,0x36190b,0x37190a,0x381909,0x381908,0x391907,0x3a1907,0x3a1906,0x3a1905,0x3b1905,0x3c1904,0x3c1903,0x3c1a03,0x3d1a02,0x3e1a01,0x3e1a00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a01,0x380038411a02,0x50004f421a03,0x540054421b04,0x670066431b05,0x730072441b05,0x770076441b06,0x860084451b07,0x940091461b08,0x980095461b09,0xa500a1471b0a,0xaa00a5471b0b,0xb200ac481b0b,0xb700b0481c0c,0xc200bb491c0d,0xc700bf491c0e,0xce00c54a1c0e,0xd200c94a1c0f,0xd900cf4b1c0f,0xdd00d34b1c10,0xe800dc4c1c11,0xf200e54d1c12,0xf700e84d1c13,0xfc00ed4e1c13,0x10200f24e1d14,0x10700f54e1d15,0x10c00fa4f1d15]
  | 37 => #[0x11100fd4f1d16,0x1150102501d16,0x11a0105501d17,0x124010c511d18,0x129010f511d19,0x1320116521d1a,0x13b011d531d1b,0x13c011f531e1b,0x1410122531e1c,0x14a0128541e1d,0x14f012b541e1e,0x1580131551e1f,0x1610136561e20,0x1660139561e21,0x16f013e571e22,0x1760143571f23,0x1790146581f23,0x17e0148581f24,0x187014d591f25,0x18c014f591f26,0x19501535a1f27,0x19a01545a1f28,0x19d01565b1f28,0x1a201585b1f29,0x1a4015c5b2029,0x1a9015e5b202a,0x1ac01605c202a,0x1b201615c202b,0x1b701625c202c,0x1ba01645d202c,0x1bf01655d202d,0x1c501665d202e,0x1cd01685e202f,0x1cc016d5d212f,0x1d4016f5e2130,0x1da01705e2131,0x1e201725f2132,0x1e701735f2133,0x1ed01745f2134,0x1ef017a5f2234,0x1f4017b5f2235,0x1fa017b5f2236,0x1fc017c602236,0x202017d602237,0x1ff017c5f2237,0x207017d602238,0x20701835f2338,0x20d01845f2339,0x20f0185602339,0x21201845f233a,0x21801855f233b,0x21a018c5f243b,0x220018c5f243c,0x21e018c5e243c,0x223018c5e243d,0x221018b5d243d,0x227018c5d243e,0x22901935d253e,0x224018b5c243e,0x22701925c253e,0x22401915b253e,0x22a01925b253f,0x22801915a253f,0x226019059253f]
  | 38 => #[0x228019659263f,0x226019558263f,0x223019557263f,0x221019456263f,0x221019855273f,0x218019654273e,0x215019453273e,0x213019352273e,0x20a019051273d,0x20c019551283d,0x207018f50273d,0x20701924f283d,0x20101904f283c,0x1fe018e4e283c,0x1f5018a4d283b,0x1f201894c283b,0x1ec01864c283a,0x1eb01894b293a,0x1e101844a2939,0x1df0182492939,0x1d8017f492938,0x1d5017d482938,0x1ce017a482937,0x1cb0177472937,0x1c40174472936,0x1c30175462a36,0x1bb016e462935,0x1b9016f452a35,0x1b2016b452a34,0x1af0169442a34,0x1a80165442a33,0x19e015e432a32,0x19b015b422a32,0x1940157422a31,0x18d0153422a30,0x18b0153412b30,0x184014e412b2f,0x1790146402b2e,0x1720141402b2d,0x16e013e3f2b2d,0x16601383f2b2c,0x15f01333f2b2b,0x15b012f3e2b2b,0x153012a3e2b2a,0x14c01253e2b29,0x14901233d2c29,0x141011d3d2c28,0x13901173d2c27,0x13201113d2c26,0x12d010d3c2c26,0x12501063c2c25,0x11d01003c2c24,0x11500fa3c2c23,0x10d00f43c2c22,0x10800ee3b2c22,0x10000e83b2c21,0xf700e13b2c20,0xf900e23b2d20,0xf000db3b2d1f,0xe800d43b2d1e,0xd900c63a2d1d,0xd000bf3a2d1c,0xc700b73a2d1b,0xbe00af3a2d1a]
  | 39 => #[0xb400a73a2d19,0xab009e3a2d18,0xa100953a2d17,0x97008c3a2d16,0x98008d3a2e16,0x8d00843a2e15,0x8200793a2e14,0x77006f3a2e13,0x6a00633a2e12,0x7800703b2e12,0x6c00653b2e11,0x5f00593b2e10,0x52004c3b2e0f,0x42003d3b2e0e,0x2e002a3b2e0d,0x500023b2e0c,0x3b2e0b,0x3b2f0b,0x3c2f0a,0x3c2f09,0x3c2f08,0x3d2f07,0x3d2f06,0x3d2f05,0x3d2f04,0x3e2f03,0x3e2f02,0x3e2f01,0x3f2f01,0x390039412c02,0x5c005b422c05,0x750073432c07,0x850083442c08,0x8b0089442d09,0x9a0097452d0a,0xa0009d452d0b,0xae00aa462d0c,0xb400af462d0d,0xc100bc472d0e,0xc700c1472d0f,0xd300cd482d10,0xd900d2482d11,0xe500dd492d12,0xf100e74a2d13,0xf100e84a2e13,0xf700ed4a2e14,0x10200f74b2e15,0x10800fc4b2e16,0x10d01014c2e16,0x11301064c2e17,0x11e010f4d2e18,0x12401144d2e19,0x12801184e2e19,0x12e011d4e2e1a,0x13801264f2e1b,0x143012f502e1c,0x1480133502e1d,0x14c0137512e1d,0x153013d512f1e,0x1570140522f1e,0x15d0145522f1f,0x167014d532f20,0x16d0151532f21,0x1700154542f21]
  | 40 => #[0x1760159542f22,0x17a015c552f22,0x1800160552f23,0x1890167562f24,0x192016f572f25,0x19c0175582f26,0x1a3017b583027,0x1a6017e593027,0x1ac0182593028,0x1b501885a3029,0x1b8018b5b3029,0x1be018f5b302a,0x1c701955c302b,0x1cd01985c302c,0x1d0019b5d302c,0x1d6019e5d302d,0x1d901a05e302d,0x1e101a65f302e,0x1e701a95f302f,0x1eb01ae60312f,0x1f101b1603130,0x1f301b0613030,0x1f401b3613130,0x1fa01b6613131,0x20301bb623132,0x20c01c0633133,0x21401c4643134,0x21d01c8653135,0x22501cc663136,0x22d01d2663237,0x22f01d3673237,0x23501d6673238,0x23801d7683238,0x23e01d9683239,0x24001da693239,0x24601dc69323a,0x24901de6a323a,0x24f01df6a323b,0x25101e16b323b,0x25901e66b333c,0x25701e26b323c,0x25b01e76c333c,0x26101e96c333d,0x26901eb6d333e,0x27101f16d343f,0x26f01ed6d333f,0x26a01f36c353e,0x25001ec68363b,0x23a01e1643639,0x23201dc633638,0x22901d8623637,0x22001d3613636,0x21701ce603635,0x20e01c95f3634,0x20f01cb5f3734,0x20601c65e3733,0x1fd01c05d3732,0x1f401ba5c3731,0x1eb01b45b3730,0x1e201ad5a372f,0x1d901a759372e,0x1b6018e56372a,0x1ac0187553729,0x1a40181543828]
  | 41 => #[0x19a0179533827,0x1900171523826,0x18a016c523825,0x1800164513824,0x176015c503823,0x16c01534f3822,0x165014e4f3821,0x15b01454e3820,0x150013c4d381f,0x13f012e4c381d,0x13901284c381c,0x12e011f4b381b,0x12301154a381a,0x1110106493918,0xff00f4483816,0xff00f5483916,0xf300ea473915,0xec00e4473914,0xe000d8463913,0xd900d2463912,0xcc00c6453911,0xc500bf453910,0xb700b244390f,0x9a009743390c,0x270027403903,0x3f3a03,0x1800173e3a07,0x2f002d3e3a08,0x3f003d3e3a09,0x4c004a3e3a0a,0x5900563e3a0b,0x6400613e3a0c,0x6f006b3e3a0d,0x61005d3d3a0d,0x7900753e3a0e,0x7800733d3a0f,0x83007f3e3a0f,0x8d00883e3a10,0x9700913e3a11,0xa000993e3a12,0xa900a23e3a13,0xb200aa3e3a14,0xbb00b23e3a15,0xc400ba3e3a16,0xcd00c33e3b17,0xd500ca3e3a18,0xdc00d23f3b18,0xe500d93f3b19,0xed00e03f3b1a,0xf500e73f3b1b,0xfd00ef3f3b1c,0x10b00fb403b1d,0x1130102403b1e,0x11b0109403b1f,0x1230110403b20,0x1270114413b20,0x12f011b413b21,0x1360121413b22,0x142012b423b23,0x14a0132423b24,0x1520138423b25,0x15d0142433b26,0x168014b443b27,0x1700151443b28]
  | 42 => #[0x17b015b453b29,0x1820160453b2a,0x18d0169463b2b,0x194016f463b2c,0x1980172473b2c,0x19f0177473b2d,0x1a90180483b2e,0x1b40188493b2f,0x1bb018d493b30,0x1be01904a3b30,0x1c501954a3b31,0x1c801974b3b31,0x1d0019c4b3b32,0x1db01a64c3c33,0x1da01a44c3b33,0x1e401ab4d3b34,0x1e501ad4d3c34,0x1ef01b44e3c35,0x1ee01b24e3b35,0x1f901bb4f3c36,0x1fc01bd503c36,0x20301c2503c37,0x20601c4513c37,0x20d01c8513c38,0x20f01cb523c38,0x21601cf523c39,0x21901d1533c39,0x22301d7543c3a,0x22c01dd553c3b,0x22f01df563c3b,0x23801e4573c3c,0x23a01e6583c3c,0x24101ea583c3d,0x24401ec593c3d,0x24601ed5a3c3d,0x24f01f25b3c3e,0x25201f45c3c3e,0x25401f65d3c3e,0x26201fe603c3f,0x26401ff613c3f,0x2660201623c3f,0x2680202633c3f,0x26201ff633c3e,0x2640201643c3e,0x25f0200653c3d,0x25901fd653c3c,0x25201fa653c3b,0x24c01f7653c3a,0x24501f4653c39,0x23f01f1653c38,0x23801ed653c37,0x23601eb643c37,0x22f01e8643c36,0x22901e5643c35,0x22201e1643c34,0x22001df633c34,0x21901db633c33,0x21301d8633c32,0x21001d6623c32,0x20a01d2623c31,0x20301ce623c30,0x20101cc613c30,0x1fa01c8613c2f,0x1f101c1603c2e]
  | 43 => #[0x1eb01bd603c2d,0x1e201b75f3c2c,0x1dc01b25f3c2b,0x1d901b05e3c2b,0x1d301ac5e3c2a,0x1cc01a75e3c29,0x1c901a55d3c29,0x1c301a05d3c28,0x1ba01995c3c27,0x1b401945c3c26,0x1b101925b3c26,0x1aa018d5b3c25,0x1a101855a3c24,0x198017e593c23,0x1880171583c21,0x17f0169573c20,0x16f015c563c1e,0x1650154553c1d,0x15b014b543c1c,0x1550146543c1b,0x14b013d533c1a,0x10c01044e3c13,0xe500e04b3c0f,0xc700c4493c0c,0x3d3b03,0x3c3b04,0x3a3b07,0x383b0a,0x373b0c,0x363b0d,0x353b0e,0x40003353b0f,0xb0007343b10,0x170010333b12,0x1c0014323b13,0x220018323b14,0x27001b313b15,0x2b001e313b16,0x300022303b17,0x3d0034303b18,0x4200392f3b19,0x5a00502f3b1a,0x5f00532e3b1b,0x7200652e3b1c,0x8100732e3a1d,0x8700792d3b1e,0x9400852d3a1f,0x9900892c3a20,0xa700952c3a21,0xb400a12c3a22,0xb900a52b3a23,0xc500b02b3a24,0xd100bb2b3a25,0xdd00c62b3a26,0xe200c92a3a27,0xed00d32a3a28,0xf800dd2a3a29,0x10300e62a3a2a,0x10d00ef2a3a2b,0x11800f82a3a2c,0x12201012a3a2d,0x12c01092a3a2e,0x13601112a3a2f,0x14001192a3a30]
  | 44 => #[0x14901212a3a31,0x15101272a3932,0x15301292a3a32,0x15c01302a3a33,0x15b012e2a3933,0x16401352a3934,0x168013a2b3934,0x17201412b3935,0x17b01482b3936,0x17f014b2c3936,0x18801522c3937,0x19101592c3938,0x195015c2d3938,0x19e01632d3939,0x1aa016c2e393a,0x1b701762f393b,0x1c3017f30393c,0x1c1017c30383c,0x1c6018231393c,0x1cd018531383d,0x1d0018832383d,0x1d4018b33383d,0x1dc019033383e,0x1df019334383e,0x1e3019635383e,0x1ee019e36383f,0x1f101a037383f,0x1f501a338383f,0x1f801a639383f,0x1f901a53a373f,0x1fb01a83a383f,0x1fc01a83b373f,0x1ff01aa3c373f,0x20201ad3d373f,0x20501af3e373f,0x20101ad3f373e,0x20401b040373e,0x20601b241373e,0x20201b042373d,0x20401b243373d,0x1fd01ae43373c,0x1fe01ad44363c,0x20101af45363c,0x1f901ab45363b,0x1fc01ad46363b,0x1f501a946363a,0x1f701ab47363a,0x1f301aa483639,0x1eb01a5483638,0x1ee01a8493638,0x1e701a3493637,0x1ea01a64a3637,0x1e301a14a3636,0x1e1019f4a3536,0x1dd019d4b3535,0x1d601994b3534,0x1d201974c3533,0x1cb01924c3532,0x1c701914d3531,0x1c0018c4d3530,0x1b901884d352f,0x1b501864e352e,0x1ad017f4e342d,0x1af01814e352d]
  | 45 => #[0x1a8017d4e352c,0x1a7017b4e342c,0x1a001764e342b,0x19901724e342a,0x193016d4e3429,0x18c01684e3428,0x18501634e3427,0x17f015e4e3426,0x178015a4e3425,0x17201554e3424,0x16b01504e3423,0x16a014e4e3323,0x165014b4e3422,0x15d01454e3321,0x153013c4d3320,0x14d01374d331f,0x14601324d331e,0x140012d4d331d,0x13a01284d331c,0x12f011e4c331b,0x12901194c331a,0x12201144c3319,0x118010a4b3318,0x11101054b3317,0x10b01004b3316,0x10500fb4b3315,0xff00f54a3215,0xf900f04a3214,0xf300ea4a3213,0xe800e0493212,0xe100da493211,0xd500cf483210,0xcf00ca48320f,0xc900c448320e,0xbd00b847320d,0xb700b347320c,0xaa00a646320b,0x950093453109,0x342f0e,0x11100d4142a3a,0x11300d413293b,0x11f00dd13293c,0x12a00e513293d,0x13500ed13293e,0x13200e913283e,0x13700ee14283e,0x14200f514283f,0x14700f915283f,0x14300f515273f,0x14800f916273f,0x14d00fe17273f,0x152010218273f,0x14f00fd18263f,0x153010119263f,0x14900fb19263e,0x14e00ff1a263e,0x15301031b263e,0x14e01001c263d,0x14b00fc1c253d,0x14f01001d253d,0x14600fa1d253c,0x14b00fe1e253c,0x14f01021f253c,0x14600fc1f253b]
  | 46 => #[0x14b010020253b,0x14700fc20243b,0x14f010421253b,0x14600fd21253a,0x14800fe22243a,0x13e00f7222439,0x14300fb232439,0x1480100242439,0x13f00f9242438,0x13b00f7252437,0x13f00fc262437,0x13b00fa272436,0x13900f6272336,0x13400f4282335,0x13100f2292334,0x13600f72a2334,0x12d00f12a2333,0x13200f52b2333,0x12900ef2b2332,0x12500ed2c2331,0x12300ea2c2231,0x11f00e82d2230,0x11c00e72e222f,0x12100ec2f222f,0x11800e52f222e,0x11500e430222d,0x11200e331222c,0x11000e031212c,0x10700d931212b,0x10d00df32212b,0x10400d832212a,0x10100d7332129,0xff00d6342128,0xf600d0342127,0xf400cf352126,0xe900c6352025,0xf000cc362025,0xe700c5362024,0xed00cb372024,0xe500c5372023,0xe300c4382022,0xdb00be382021,0xd200b7382020,0xd900be392020,0xd100b739201f,0xcf00b5391f1f,0xce00b53a1f1e,0xc600ae3a1f1d,0xbd00a73a1f1c,0xc500af3b1f1c,0xbd00a83b1f1b,0xb400a13b1f1a,0xb400a23c1f19,0xac009b3c1f18,0xa300943c1f17,0xa200923c1e17,0xab009b3d1e17,0xa300943d1e16,0x9a008d3d1e15,0x9200853d1e14,0x9300883e1e13,0x8b00813e1e12,0x8200793e1e11,0x7900713e1e10]
  | 47 => #[0x7c00743f1d0f,0x74006d3f1d0e,0x6b00653f1d0d,0x62005d3f1d0c,0x5900553f1d0b,0x50004c3f1d0a,0x50004d401d08,0x470045401c07,0x3e003d401c06,0x360034401c05,0x2c002c401c04,0x230022401c03,0x190018401c02,0xe000e401c01,0x401c00,0x3e1b04,0x3e1b05,0x3d1a09,0x14000f3c1a0c,0x2e00283c1a0d,0x36002f3b1a0f,0x34002c3b190f,0x3e00343a1911,0x4d00433a1912,0x57004a391914,0x540046381915,0x610053381916,0x6e005d381917,0x5d004d371817,0x6a0058371818,0x690056361819,0x75006136181a,0x74005f35181b,0x80006834181d,0x81006733181e,0x89006d33171f,0x8a006c321720,0x8b006c311721,0x960075311722,0x8c006b301722,0x970075301723,0x940070301623,0x9900742f1724,0xa4007d2f1725,0x9700702e1625,0xa200792e1626,0xa400792d1627,0xa600792c1628,0xa8007a2b1629,0xa600752a152a,0xa8007529152b,0xb3007d29152c,0xab007628152c,0xb6007e28152d,0xad007727152d,0xb8007f27152e,0xbb007f26152f,0xb3007825152f,0xae007225142f,0xb9007a251430,0xb30074231431,0xbf007c231432,0xb70075221432,0xba0076211433]
  | 48 => #[0xbd0078201434,0xb70070201334,0xba00721f1335,0xbe00731e1336,0xc100741d1337,0xc500751c1338,0xb600671b1238,0xb900691a1239,0xbd006a19123a,0xc1006b18123b,0xb0005d17113b,0xac005815113c,0xb0005a14113d,0xa6005014103d,0x210728,0x210628,0x220627,0x230626,0x240625,0x250624,0x250623,0x260622,0x270521,0x280520,0x28051f,0x29051f,0x2a051e,0x2a051d,0x2b041c,0x2c041b,0x2c041a,0x2d041a,0x2e0419,0x2e0418,0x2f0417,0x300416,0x300415,0x310315,0x320314,0x320313,0x330312,0x340311,0x340310,0x350210,0x35030f,0x36030e,0x37020d,0x38020c,0x38020b,0x39020a,0x3a0208,0x3b0107,0x3c0105,0x380038410004,0x70007044000b,0x7d007d45000e,0x7d007d45000f,0x890089460012,0x890089460013,0x940094470016,0x940094470017,0x940094470018,0x940094470019,0x94009447001a]
  | 49 => #[0x94009447001b,0x9e009e48001d,0x9e009e48001e,0x9e009e48001f,0x9e009e480020,0x940094470021,0x940094470022,0x940094470023,0x940094470024,0x940094470025,0x940094470026,0x940094470027,0x890089460027,0x890089460028,0x890089460029,0x89008946002a,0x7d007d45002b,0x7d007d45002c,0x7d007d45002d,0x70007044002d,0x70007044002e,0x70007044002f,0x610061430030,0x610061430031,0xa8004f420132,0x4f004f420032,0xa8004f420133,0xa60038410133,0xa70038410134,0xa4000e400134,0xa5000e400135,0xa2000e3f0135,0xd1001d3f0236,0xcf001d3e0237,0xd1001d3e0238,0xcd001d3d0238,0xe9002b3c0339,0xc7001d3b0239,0xe7002b3b033a,0xe3002b3a033a,0xe6002b3a033b,0xe1002b39033b,0xdd002b38033b,0xf6003938043c,0xf2003837043c,0xf1003836043d,0xec003735043d,0xeb003734043e,0xf9004433053e,0xf4004332053e,0xf4004331053f,0xf5004c2e063f,0xf0004b2d063f,0xf400542b073f,0xee00522a073f,0xf6005d29083f,0xe2004f29073e,0xea005928083e,0xe3005627083e,0xd6005126083d,0xe2005d26093d,0xdc005a25093d,0xd4005725093c,0xcd005324093c]
  | 50 => #[0xd9005f240a3c,0xd0005b240a3b,0xc5005024093b,0xc90057230a3b,0xc00054230a3a,0xb70050230a39,0xc2005a230b39,0xba0055220b39,0xb00051220b38,0xa6004b220b37,0x9b0046220b36,0x8f003f220b35,0x9b0049220c35,0x8f0043220c34,0x82003b220c33,0x740033220c32,0x710034220d31,0x52001e220c30,0x600029220d30,0x4d001d220d2f,0x32000e220d2e,0x2f000d230d2d,0x210007230e2c,0x230e2b,0x240e29,0x240e28,0x250e27,0x250e26,0x250f26,0x260f24,0x270f22,0x281020,0x2b101b,0x2c1119,0x620061431504,0x81007e451506,0x9f009b471609,0xe000d34c1710,0x11000f6501716,0x1280107521819,0x13f011454181c,0x14e011e55191e,0x156012256191f,0x1640127571921,0x179012d591924,0x1b301435c1b2d,0x1c501445d1b30,0x1d5014d5e1c32,0x1da014d5e1c33,0x1df014d5e1c34,0x1e4014d5e1c35,0x1f701565e1d38,0x1fc01565e1d39,0x1fe015e5e1e39,0x204015f5e1e3a,0x209015f5e1e3b,0x207015e5d1e3b,0x20c015f5d1e3c,0x20f01675d1f3c,0x21201675c1f3d,0x21501665b1f3e,0x215016e5a203e,0x216016d58203f,0x214016d57203f]
  | 51 => #[0x212017355213f,0x20f017254213f,0x20f017853223f,0x20d017752223f,0x204017551223e,0x202017450223e,0x1ff01734f223e,0x1f901764e233d,0x1f601754d233d,0x1f001734d233c,0x1ed01724c233c,0x1ea01714b233c,0x1e4016f4b233b,0x1e601744b243b,0x1e401724a243b,0x1da016f49243a,0x1d8016d48243a,0x1d1016a482439,0x1ce0169472439,0x1c80166472438,0x1c50164462438,0x1c70168462538,0x1bd0163452537,0x1bb015f452437,0x1b60160452536,0x1b3015e442536,0x1ad015b442535,0x1a90158432535,0x1a30155432534,0x19f0153422534,0x198014f422533,0x195014c412533,0x18e0149412532,0x190014c412632,0x1860145402631,0x17f0141402630,0x17b013e3f2630,0x17401393f262f,0x16c01353f262e,0x16801313e262e,0x161012d3e262d,0x163012f3e272d,0x15701273d272c,0x15001223d272b,0x14401183c272a,0x13c01133c2729,0x135010e3c2728,0x12801033b2727,0x12000fe3b2726,0x12201003b2826,0x11a00fa3b2825,0x11100f23b2724,0x10d00ee3a2824,0x10500e83a2823,0xfd00e23a2822,0xf400db3a2821,0xec00d43a2820,0xe400cd3a281f,0xd400bf39281e,0xcd00ba39291d,0xc400b239291c,0xba00aa39291b,0xb100a139291a,0xa70099392919]
  | 52 => #[0x9d0090392918,0x930087392917,0x88007d392916,0x7e0074392a15,0x720069392a14,0x5900523a2a11,0x4a00433a2a10,0x3700323a2a0f,0x1c00183a2a0e,0x3b2b0a,0x3c2b07,0x570056422c04,0x6f006e432c06,0xa800a5462d0b,0xbb00b6472d0d,0xce00c7482d0f,0xda00d3492d10,0xdf00d8492d11,0xeb00e24a2d12,0xf700ed4b2e13,0xfc00f24b2e14,0x10700fc4c2e15,0x118010a4d2e17,0x12201144e2e18,0x12d011d4f2e19,0x13301214f2e1a,0x13d012a502e1b,0x1610148532f1f,0x16a0150542f20,0x1740158552f21,0x1830163562f23,0x18c016b572f24,0x1960172582f25,0x19f0178592f26,0x1a901815a3027,0x1af01855a3028,0x1c101915c302a,0x1ca01975d302b,0x1d3019d5e302c,0x1db01a35f302d,0x1e401a860302e,0x1ea01ab60302f,0x1fd01b8623131,0x20601bd633132,0x20e01c1643133,0x21701c6653134,0x21f01ca663135,0x22801ce673136,0x25b01ec68353d,0x25301e967353c,0x24d01e767353b,0x24c01e966363b,0x24301e565363a,0x23801df633639,0x22f01db623638,0x22601d6613637,0x21d01d1603636,0x21501cc5f3635,0x20c01c65e3634,0x20d01c95e3734,0x20401c35d3733,0x1fb01be5c3732,0x1f101b85b3731,0x1e801b15a3730]
  | 53 => #[0x1df01ab59372f,0x1d601a458372e,0x1cf01a058372d,0x1cc019e57372d,0x1c6019957372c,0x1c3019756372c,0x1bc019256372b,0x1b3018b55372a,0x1a90184543729,0x1a0017e533828,0x1960174523727,0x1970176523827,0x18d016e513826,0x1860169513825,0x17c0161503824,0x17201584f3823,0x16801504e3822,0x161014b4e3821,0x15701424d3820,0x14c01384c381f,0x14601334c381e,0x13b012a4b381d,0x13401244b381c,0x129011a4a381b,0x11e011049381a,0x118010b493819,0x10d0101483918,0x10600fb483917,0xfa00f0473916,0xe700de463914,0xd300cc453912,0xbe00b9443910,0xa800a443390e,0xa1009d43390d,0x8a008742390b,0x82007f42390a,0x670065413908,0x5f005e413907,0x320031403904,0x3f3a04,0x1b001a3f3a05,0xb200aa3f3a13,0xba00b23f3a14,0xc300ba3f3a15,0xcb00c23f3a16,0xd400ca3f3b17,0xdc00d13f3a18,0xe300d8403b18,0xeb00df403b19,0xf300e6403b1a,0xfb00ed403b1b,0x10300f4403b1c,0x10800f9413b1c,0x1100100413b1d,0x1180107413b1e,0x11f010d413b1f,0x1240112423b1f,0x12c0118423b20,0x133011f423b21,0x13f0129433b22,0x147012f433b23,0x1520139443b24,0x159013f443b25,0x1610145443b26]
  | 54 => #[0x1650149453b26,0x16c014f453b27,0x1770158463b28,0x17e015e463b29,0x1820161473b29,0x1890167473b2a,0x190016c473b2b,0x194016f483b2b,0x19b0175483b2c,0x19e0178493b2c,0x1a5017d493b2d,0x1b001854a3b2e,0x1ba018d4b3b2f,0x1c101924b3b30,0x1c401954c3b30,0x1cb019a4c3b31,0x1ce019d4d3b31,0x1d601a24d3b32,0x1e101ab4e3c33,0x1e001a94e3b33,0x1e901b04f3b34,0x1eb01b24f3c34,0x1f501b9503c35,0x1f301b7503b35,0x1fe01c0513c36,0x20101c2523c36,0x20801c6523c37,0x20b01c9533c37,0x21201cd533c38,0x21401cf543c38,0x21b01d3543c39,0x21e01d5553c39,0x22801db563c3a,0x23101e1573c3b,0x23301e3583c3b,0x23d01e8593c3c,0x23f01ea5a3c3c,0x24901ef5b3c3d,0x24b01f15c3c3d,0x25601f75e3c3e,0x25901f95f3c3e,0x26b0204643c3f,0x26d0205653c3f,0x2660202653c3e,0x2680204663c3e,0x2620201663c3d,0x25b01fe663c3c,0x25501fc663c3b,0x24e01f9663c3a,0x24701f6663c39,0x24101f2663c38,0x23201ea653c36,0x22b01e7653c35,0x21c01dd643c33,0x20c01d4633c31,0x1f401c4613c2e,0x1e501b9603c2c,0x393b09,0xb0007353b10,0x11000c343b11,0x170010343b12,0x1c0014333b13,0x220018333b14,0x27001b323b15]
  | 55 => #[0x390030313b17,0x56004c303b19,0x6e00622f3b1b,0x7e00722f3b1c,0x9200832e3b1e,0x9e008f2e3a1f,0xa300922d3a20,0xb0009e2d3a21,0xbc00aa2d3a22,0xc800b42d3a23,0xcd00b82c3a24,0xd800c22c3a25,0xe400cc2c3a26,0xef00d62c3a27,0xfa00df2c3a28,0x10400e82c3a29,0xfe00e32b3a29,0x10900ec2b3a2a,0x11300f52b3a2b,0x11d00fd2b3a2c,0x12701062b3a2d,0x131010e2b3a2e,0x13b01162b3a2f,0x140011b2c3a2f,0x14901222c3a30,0x153012a2c3a31,0x15a012f2c3932,0x15c01312c3a32,0x16501392c3a33,0x16401362c3933,0x17101422d3934,0x17a01482d3935,0x183014f2d3936,0x18701532e3936,0x19001592e3937,0x19901602e3938,0x19d01632f3938,0x1a5016a2f3939,0x1a9016d303939,0x1b2017330393a,0x1b5017631393a,0x1be017c31393b,0x1c1017f32393b,0x1ca018532393c,0x1c8018232383c,0x1cd018833393c,0x1d7018e34383d,0x1db019135383d,0x1e6019936383e,0x1e9019b37383e,0x1ec019e38383e,0x1fe01ab3b383f,0x20101ad3c383f,0x20401b03d383f,0x20801b23f373f,0x20b01b440373f,0x20e01b641373f,0x20901b442373e,0x20c01b643373e,0x20e01b844373e,0x20701b444373d,0x20a01b645373d,0x20c01b946373d,0x20501b446373c]
  | 56 => #[0x20301b246363c,0x20601b447363c,0x20101b248363b,0x20401b449363b,0x1fd01b049363a,0x1ff01b24a363a,0x1f801ae4a3639,0x1fb01b04b3639,0x1f401ac4b3638,0x1ef01aa4c3637,0x1e801a64c3636,0x1ea01a64d3536,0x1e301a24d3535,0x1dc019e4d3534,0x1df01a04e3534,0x1d8019c4e3533,0x1d101984e3532,0x1ca01934e3531,0x1cd01964f3531,0x1c601924f3530,0x1bf018d4f352f,0x1b901894f352e,0x1b101824f342d,0x1b201844f352d,0x1ab01804f352c,0x1aa017e4f342c,0x1a301794f342b,0x1a6017c50342b,0x1a0017850342a,0x1990173503429,0x193016e503428,0x18c016a503427,0x1860165503426,0x17c015d4f3425,0x17501584f3424,0x16f01534f3423,0x16e01524f3323,0x168014e4f3422,0x16101484f3321,0x15b01434f3320,0x151013b4e331f,0x14a01364e331e,0x14401314e331d,0x13e012c4e331c,0x13301234d331b,0x12d011e4d331a,0x12701194d3319,0x11c010f4c3318,0x116010a4c3317,0x11601094c3217,0x10500fa4b3215,0xfe00f54b3214,0xed00e54a3212,0xdc00d5493210,0xa400a146320a,0x90008e453108,0x7b007a443106,0x650064433104,0x3c3003,0x3a3006,0x383008,0x36300b,0x10b00d0152a39,0x11c00dd142a3b]
  | 57 => #[0x11900d914293b,0x12400e114293c,0x12f00ea14293d,0x13a00f214293e,0x13c00f215283e,0x14c00fe16283f,0x150010217283f,0x157010619273f,0x15b010a1a273f,0x15801051a263f,0x15d01091b263f,0x15801071c263e,0x15c010b1d263e,0x15701081e263d,0x15401041e253d,0x15901081f253d,0x154010620253c,0x159010a21253c,0x154010822253b,0x151010422243b,0x159010c23253b,0x14f010623253a,0x151010624243a,0x14d0104252439,0x1490102262438,0x1440100272437,0x1490104282437,0x1450102292436,0x14200fe292336,0x13e00fd2a2335,0x13b00fb2b2334,0x13700fa2c2333,0x13c00fe2d2333,0x13300f82d2332,0x13000f62e2331,0x12d00f32e2231,0x12a00f22f2230,0x12600f030222f,0x12300ef31222e,0x12000ee32222d,0x11800e832222c,0x11b00ea33212c,0x11200e433212b,0x11000e334212a,0x10d00e2352129,0x10500dc352128,0x10a00e1362128,0x10200db362127,0xfa00d5362126,0x10000da372126,0xf600d2372025,0xf400d1382024,0xec00cb382023,0xf200d1392023,0xea00cb392022,0xe200c4392021,0xe000c43a2020,0xd800be3a201f,0xdd00c23b1f1f,0xd500bc3b1f1e,0xcd00b53b1f1d,0xcd00b63c1f1c,0xc500b03c1f1b,0xbc00a93c1f1a]
  | 58 => #[0xc400b03d1f1a,0xbc00aa3d1f19,0xb400a33d1f18,0xac009c3d1f17,0xb300a33e1e17,0xab009d3e1e16,0xa400963e1e15,0x9b008f3e1e14,0x9d00913f1e13,0x95008b3f1e12,0x8d00843f1e11,0x85007d3f1e10,0x780072401d0d,0x70006b401d0c,0x680064401d0b,0x60005d401d0a,0x580055401d09,0x3d1a07,0x3d1a08,0x3c1a0b,0x20001a3b1a0e,0x3a190f,0x2a00223a1910,0x37002d391912,0x48003d391913,0x440038381914,0x400033371915,0x510043371916,0x5f0050371917,0x4b003c361817,0x5b004a361818,0x590047351819,0x68005435181a,0x67005234181b,0x74005d34181c,0x67005033181c,0x74005c33181d,0x74005b32181e,0x7e006232171f,0x71005731171f,0x7f0062311720,0x800061301721,0x8100612f1722,0x8d006b2f1723,0x7e005c2e1623,0x8f006b2e1724,0x90006b2d1725,0x8c00672d1625,0x8e00672c1626,0x9a00702c1627,0x9000672b1627,0x9c00712b1628,0x9200682a1628,0x9f00712a1629,0x950069291629,0x9c006d29152a,0x92006428152a,0x9f006d28152b,0xa1006e27152c,0xa4006f26152d,0xa7007025152e,0xaa007124152f,0xa5006b24142f,0xa8006c231430]
  | 59 => #[0xab006d221431,0xae006e211432,0xb2006f201433,0xb500711f1434,0xa500621e1334,0xb2006b1e1335,0xa900641d1335,0xb6006c1d1336,0xad00651c1336,0xb9006e1c1337,0xb100671b1337,0xa9005f1b1237,0xbd006f1b1338,0xb500691a1338,0xad00611a1238,0xb10062191239,0xb5006418123a,0xac005d17123a,0xb9006517123b,0xa7005616113b,0xa2005114113c,0xa7005313113d,0x9c004a13103d,0x97004511103e,0x8a003a110f3e,0xa6004d11103f,0x8f003c100f3f,0x1c082f,0x1f072b,0x20072a,0x210729,0x220628,0x230627,0x250625,0x260623,0x270622,0x280521,0x290520,0x2b051e,0x2b051d,0x2c041c,0x2d041b,0x2f0419,0x2f0418,0x300417,0x310415,0x330313,0x340312,0x350310,0x36030f,0x3a0209,0x3d0104,0x3e0002,0x4f004f420007,0x610061430009,0x61006143000a,0x70007044000c,0x70007044000d,0x7d007d450010,0x7d007d450011,0x7d007d450012,0x890089460014,0x890089460015,0x890089460016]
  | 60 => #[0x890089460017,0x890089460018,0x890089460019,0x89008946001a,0x89008946001b,0x89008946001c,0x89008946001d,0x89008946001e,0x89008946001f,0x890089460020,0x890089460021,0x890089460022,0x890089460023,0x890089460024,0x890089460025,0x7d007d450025,0x7d007d450026,0x7d007d450027,0x7d007d450028,0x700070440029,0x70007044002a,0x70007044002b,0x61006143002b,0x61006143002c,0x61006143002d,0x4f004f42002e,0x4f004f42002f,0x380038410030,0x380038410031,0xa2000e400132,0x400032,0xa0000e3f0133,0xa1000e3f0134,0x9d000e3e0134,0x9e000e3e0135,0x9b000e3d0135,0xc9001d3d0236,0xc4001d3c0236,0xc7001d3c0237,0xc2001d3b0237,0xc5001d3b0238,0xc0001d3a0238,0xdb002b390339,0xbe001c390239,0xde002b39033a,0xd9002a38033a,0xd4002a37033a,0xd8002a37033b,0xd3002a36033b,0xed003836043c,0xe8003735043c,0xe3003634043c,0xe2003633043d,0xdd003532043d,0xe1003532043e,0xdc003431043e,0xef004231053e,0xea004130053e,0xe500402f053e,0xea00402f053f,0xe5003f2e053f,0xeb00492c063f,0xe500472b063f,0xdf00462a063f]
  | 61 => #[0xe9005029073f,0xe3004e28073f,0xdd004c27073f,0xea005827083f,0xcf004726073e,0xdd005326083e,0xd7005025083e,0xd0004d24083e,0xc8004b24083d,0xd5005624093d,0xcf005323093d,0xc6005023093c,0xbf004c22093c,0xcb0057220a3c,0xc20053220a3b,0xb6004822093b,0xba004f210a3b,0xb1004a210a3a,0xa60046210a39,0xb20050210b39,0xaa004b200b39,0x9f0045200b38,0x93003f200b37,0x870038200b36,0x790031200b35,0x86003c200c35,0x780033200c34,0x69002a200c33,0x570020200c32,0x52001f200d31,0x63002a210d31,0x3d0012210c30,0x4f001e210d30,0x360010210d2f,0x210d2e,0x220d2d,0x220e2c,0x220e2b,0x230e2a,0x230e29,0x230e28,0x240e27,0x240e26,0x240f26,0x250f25,0x250f24,0x260f23,0x271021,0x280f20,0x28101f,0x29101e,0x29101d,0x2a101c,0x2b111a,0x2d1117,0x2e1116,0x301213,0x1570121551920,0x1650126561922,0x17c0133581a25,0x1810133581a26,0x18a0136591a27,0x18f0136591a28,0x19701385a1a29]
  | 62 => #[0x19c01385a1a2a,0x1a401395b1a2b,0x1a601415b1b2b,0x1ab01415b1b2c,0x1b801435c1b2e,0x1bd01435c1b2f,0x1c301435c1b30,0x1cd014c5d1c31,0x1d2014c5d1c32,0x1d7014d5d1c33,0x1dc014d5d1c34,0x1e2014d5d1c35,0x1e401555d1d35,0x1e901555d1d36,0x1ef01565d1d37,0x1f401565d1d38,0x1f901565d1d39,0x1fc015e5d1e39,0x1ff015e5c1e3a,0x204015e5c1e3b,0x207015e5b1e3c,0x20a01665b1f3c,0x20f01665b1f3d,0x20d01665a1f3d,0x2100166591f3e,0x210016d58203e,0x20e016c57203e,0x211016c56203f,0x20f016c55203f,0x20d017153213f,0x20a017052213f,0x208016f51213f,0x20a017651223f,0x208017550223f,0x1fc01724e223e,0x1fa01714d223e,0x1f301744c233d,0x1f101724b233d,0x1ee01714a233d,0x1e8016f4a233c,0x1e5016e49233c,0x1dc016a48233b,0x1de016f48243b,0x1db016d47243b,0x1d5016b47243a,0x1d2016946243a,0x1cb0167462439,0x1c80165452439,0x1bf0160442438,0x1be0162432538,0x1b7015f432537,0x1b5015b432437,0x1ad0159422536,0x1a30154412535,0x199014d402534,0x18e01473f2533,0x18701433f2532,0x18901463f2632,0x18501433e2632,0x17e013f3e2631,0x177013a3e2630,0x17301373d2630,0x16b01323d262f,0x164012e3d262e]
  | 63 => #[0x160012a3c262e,0x15801253c262d,0x15a01283c272d,0x14e011f3b272c,0x14701193b272b,0x13a01103a272a,0x132010a3a2729,0x12b01043a2728,0x12300ff3a2727,0x11600f4392726,0x11700f6392826,0x10f00ef392825,0x10600e7392724,0x10700e9392824,0xff00e2392823,0xf600dc392822,0xf000d6382822,0xe800cf382821,0xdf00c8382820,0xd600c038281f,0xcd00b838281e,0xc500b238291d,0xbc00aa38291c,0xb200a238291b,0xa8009938291a,0x9e0090382919,0x930086382918,0x88007c382917,0x7d0071382916,0x710067382a15,0x64005b392913,0x65005d392a13,0x57004f392a12,0x460040392a11,0x32002c392a10,0x3a2a0d,0x3a2a0c,0x3a2a0b,0x3b2b09,0x3b2b08,0x3c2b06,0x3d2b03,0x3a0039413002,0x5d005c423005,0x760074433007,0x860084443008,0x8c008a443009,0xa1009e45300b,0xa1009e45310b,0xaf00ab46310c,0xb500b146310d,0xc300bd47310e,0xc900c347310f,0xd500cf483110,0xdb00d4483111,0xe700df493112,0xf300ea4a3113,0xf900ef4a3114,0x10400f94b3115,0x10a00fe4b3116,0x11001044c3216,0x12001134d3218,0x12601184d3219,0x12b011c4e3219]
  | 64 => #[0x13101214e321a,0x13b012a4f321b,0x145013350321c,0x14b013850321d,0x155014051321e,0x15f014852321f,0x165014d523220,0x1690151533220,0x1700156533321,0x174015a543321,0x179015d543222,0x17a015e543322,0x1830166553323,0x189016a553324,0x18d016e563324,0x1960175573325,0x19c0179573326,0x19f017c583326,0x1a50180583327,0x1af0187593328,0x1b5018b593329,0x1b8018e5a3329,0x1c101955b332a,0x1c701985b332b,0x1d101a15c342c,0x1d901a55d332d,0x1da01a75d342d,0x1dd01a95e342d,0x1e301ad5e342e,0x1ec01b35f342f,0x1f501b8603430,0x1fe01be613431,0x20401c1613432,0x20701c3623432,0x20d01c6623433,0x21601cb633434,0x21701ce633534,0x22001d3643535,0x21e01d0643435,0x22801d7653536,0x23101dc663537,0x23a01e0673538,0x24201e4683539,0x24b01e869353a,0x27001fa6a373f,0x26901fb69383e,0x26701f769373e,0x26001f768383d,0x25e01f667383d,0x25801f367383c,0x25501f266383c,0x24f01ef66383b,0x24d01ee65383b,0x24601eb65383a,0x24401ea64383a,0x23b01e5633839,0x23201e0623838,0x23301e3623938,0x22a01de613937,0x22901db613837,0x22801dc603937,0x22101d9603936,0x21801d35f3935,0x21601d15e3935]
  | 65 => #[0x20f01ce5e3934,0x20d01cc5d3934,0x20601c85d3933,0x1fd01c25c3932,0x1f401bc5b3931,0x1f101b95a3931,0x1eb01b55a3930,0x1e801b3593930,0x1e101af59392f,0x1d801a858392e,0x1ce01a157392d,0x1c8019d57392c,0x1c5019a56392c,0x1bb019355392b,0x1b60190553a2a,0x1b3018d543a2a,0x1ab0187543929,0x1ac0188543a29,0x1a20181533a28,0x1980179523a27,0x1920174523a26,0x18f0171513a26,0x1850168503a25,0x17e0163503a24,0x174015b4f3a23,0x16d01554f3a22,0x16a01524e3a22,0x163014d4e3a21,0x15801444d3a20,0x152013e4d3a1f,0x14e013a4c3a1f,0x14701354c3a1e,0x14301314b3a1e,0x13c012b4b3a1d,0x13601264b3a1c,0x12b011c4a3a1b,0x12401164a3a1a,0x11f0112493a1a,0x119010c493a19,0x10d0101483a18,0x10600fc483a17,0xfa00f1473a16,0xf400eb473a15,0xe700df463a14,0xe000d9463a13,0xe100d9463b13,0xd400cd453b12,0xcc00c6453a11,0xcd00c7453b11,0xbf00ba443b10,0xb800b3443b0f,0xa900a5433b0e,0xa2009e433b0d,0x9a0097433b0c,0x8a0087423b0b,0x820080423b0a,0x5f005e413b07,0x320032403b04,0x3f3b03,0x1900183e3b07,0x2f002e3e3b08,0x3f003d3e3b09,0x4d004b3e3b0a,0x5900563e3b0b]
  | 66 => #[0x6500613e3b0c,0x6f006c3e3b0d,0x61005e3d3b0d,0x7a00763e3b0e,0x8400803e3c0f,0x8e00883e3b10,0x9800923e3c11,0xa1009b3e3c12,0xaa00a33e3b13,0xaa00a33e3c13,0xb300ac3e3c14,0xbc00b43e3c15,0xc500bc3e3c16,0xce00c43e3c17,0xd600cc3e3c18,0xdd00d23f3c18,0xe500da3f3c19,0xee00e13f3c1a,0xf600e83f3c1b,0xfe00f03f3c1c,0x10c00fc403c1d,0x1140103403c1e,0x11b010a403c1f,0x1280115413c20,0x130011c413c21,0x1370122413c22,0x143012d423c23,0x14b0133423c24,0x156013d433c25,0x15e0143433c26,0x169014d443c27,0x1710153443c28,0x17c015c453c29,0x1830162453c2a,0x18e016b463c2b,0x1950170463c2c,0x1990173473c2c,0x1a00179473c2d,0x1ab0181483c2e,0x1b50189493c2f,0x1bc018f493c30,0x1bf01914a3c30,0x1c701974a3c31,0x1d1019e4b3c32,0x1ec01b24d3c35,0x25d01fe643c3d,0x25701fb643c3c,0x25001f8643c3b,0x24901f5643c3a,0x24301f2643c39,0x23c01ef643c38,0x22d01e6633c36,0x22601e3633c35,0x21701d9623c33,0x20701d0613c31,0x1f801c5603c2f,0x1e801bb5f3c2d,0x1e701b95f3b2d,0x1d801ae5e3b2b,0x1c801a35d3b29,0x1bf019c5c3b28,0x1b001905b3b26,0x17e0168573b20,0x117010e4e3b15]
  | 67 => #[0xd300ce493b0e,0xb300b0473b0b,0x820081443a07,0x3d3a03,0x3c3a04,0x3a3a07,0x383a0a,0x373a0c,0x363a0d,0x353a0e,0x343910,0xa0007333912,0x10000b323913,0x15000e323914,0x1a0012313915,0x1f0015313916,0x230018303917,0x38002f303918,0x3e00342f3919,0x57004b2f391a,0x4300382e391a,0x5b004f2e391b,0x6f00622e391c,0x6000532d391c,0x7300652d391d,0x8400752d391e,0x8800792c391f,0x9700872c3920,0xa500942c3921,0xb1009e2c3822,0xaa00972b3922,0xb700a32b3923,0xc200ad2b3824,0xce00b82b3825,0xd300bb2a3826,0xde00c52a3827,0xea00cf2a3828,0xf500d92a3829,0x10000e22a382a,0x10a00eb2a382b,0x11400f42a382c,0x11f00fd2a382d,0x12901052a382e,0x133010d2a382f,0x13c01152a3830,0x13b01132a3730,0x146011d2a3831,0x144011b2a3731,0x14e01222a3732,0x157012a2a3733,0x16501352b3734,0x16e013c2b3735,0x17701432b3736,0x17b01472c3736,0x184014d2c3737,0x18d01542c3738,0x19101582d3738,0x19a015e2d3739,0x1a301642d373a,0x1a701672e373a,0x1a501652e363a,0x1ad016b2e363b,0x1b1016e2f363b,0x1ba01742f363c]
  | 68 => #[0x1bd017730363c,0x1c1017a31363c,0x1c9017f31363d,0x1cd018232363d,0x1d0018533363d,0x1d8018a33363e,0x1dc018d34363e,0x1df019035363e,0x1dd018d35353e,0x1f2019d39353f,0x1f5019f3a353f,0x1f801a23b353f,0x1fb01a43c353f,0x1fd01a43d343f,0x1ff01a73d353f,0x20001a63e343f,0x1fb01a43f343e,0x1fe01a740343e,0x20101a941343e,0x1fa01a541343d,0x1fc01a742343d,0x1ff01a943343d,0x1f801a543343c,0x1f901a444333c,0x1fa01a744343c,0x1fb01a645333c,0x1f401a345333b,0x1f701a546333b,0x1f201a347333a,0x1ee01a1483339,0x1ea01a0493338,0x1e2019b493337,0x1e4019b4a3237,0x1e5019e4a3337,0x1de019a4a3336,0x1dd01974a3236,0x1d901954b3235,0x1d201914b3234,0x1d501944c3234,0x1ce01904c3233,0x1c7018c4c3232,0x1c001874c3231,0x1c3018a4d3231,0x1bc01864d3230,0x1b501814d322f,0x1b4017f4d312f,0x1ad017b4d312e,0x1aa01794e312d,0x1a301754e312c,0x19c01714e312b,0x196016c4e312a,0x18f01684e3129,0x18901634e3128,0x181015d4e3027,0x182015e4e3127,0x17c015a4e3126,0x17401544e3025,0x16e014f4e3024,0x167014a4e3023,0x16101454e3022,0x157013d4d3021,0x15101384d3020,0x14a01334d301f,0x144012e4d301e]
  | 69 => #[0x13e012a4d301d,0x13301214c301c,0x132011f4c2f1c,0x12c011b4c2f1b,0x12601164c2f1a,0x12001114c2f19,0x11501074b2f18,0x10f01024b2f17,0x10900fd4b2f16,0xfe00f34a2f15,0xf800ee4a2f14,0xec00e3492f13,0xe600de492f12,0xe600dd492e12,0xe000d8492e11,0xd400cd482e10,0xce00c8482e0f,0xbc00b7472e0d,0xb600b2472e0c,0xa900a5462e0b,0x950092452e09,0x80007e442d07,0x3c2c03,0x3a2c06,0x382c08,0x362c0b,0x342b0e,0x11200ca12243d,0x11e00d212243e,0x12300d713243e,0x11f00d213233e,0x12a00da13233f,0x13000df14233f,0x13500e315233f,0x13100de15223f,0x13600e216223f,0x13b00e717223f,0x14000eb18223f,0x13c00e618213f,0x13800e419213e,0x13d00e81a213e,0x14200ec1b213e,0x13800e61b213d,0x13900e51c203d,0x13e00e91d203d,0x13400e31d203c,0x13a00e71e203c,0x13f00eb1f203c,0x13500e51f203b,0x13a00ea20203b,0x13700e5201f3b,0x13c00e9211f3b,0x13200e3211f3a,0x13700e7221f3a,0x12e00e1221f39,0x13300e6231f39,0x12f00e4241f38,0x12b00e2251f37,0x12800de251e37,0x12d00e2261e37,0x12400dc261e36,0x12900e1271e36,0x12500df281e35,0x11c00d9281e34]
  | 70 => #[0x12200de291e34,0x11e00dd2a1e33,0x11b00d82a1d33,0x12100dd2b1d33,0x11800d72b1d32,0x10f00d12b1d31,0x11500d62c1d31,0x11100d52d1d30,0x10e00d42e1d2f,0x10b00d32f1d2e,0x10800cf2f1c2e,0x10600cf301c2d,0xfd00c9301c2c,0x10300ce311c2c,0xfb00c8311c2b,0x10000cd321c2b,0xf800c7321c2a,0xf600c7331c29,0xf300c6341c28,0xf100c3341b28,0xe900bd341b27,0xe700bd351b26,0xde00b7351b25,0xe500bd361b25,0xdc00b7361b24,0xe300bd371b24,0xdb00b7371b23,0xd300b1371b22,0xd100b1381b21,0xcf00ae381a21,0xc700a8381a20,0xce00ae391a20,0xc600a8391a1f,0xc500a93a1a1e,0xbd00a33a1a1d,0xb5009c3a1a1c,0xbd00a43b1a1c,0xb5009d3b1a1b,0xac00973b1a1a,0xb3009c3c191a,0xab00963c1919,0xa300903c1918,0x9b00893c1917,0xa400923d1917,0x9c008b3d1916,0x9400843d1915,0x8b007d3d1914,0x8d00813e1913,0x85007a3e1912,0x8400783e1812,0x7c00713e1811,0x7300693e1810,0x77006f3f180f,0x6f00673f180e,0x6700603f180d,0x5e00583f180c,0x5500503f180b,0x4c00483f180a,0x4b00473f170a,0x4d004a401708,0x450042401707,0x3c003a401706,0x340032401705,0x2b002a401604]
  | 71 => #[0x2b002a401704,0x220021401703,0x180017401602,0xd000d401601,0x401600,0x3e1504,0x3e1505,0x3d1507,0x3d1508,0x3d1509,0x3d150a,0x3c140a,0x3c140b,0x3c140c,0x3b140d,0x3b140e,0x26001e3b140f,0x3a140f,0x13000b3a1410,0x3000253a1411,0x24001a391412,0x1f0014391312,0x37002a391313,0x2e0021381314,0x420032381315,0x250018371315,0x3c002c371316,0x4d003b371317,0x310021361217,0x490037361318,0x590044361319,0x41002d351219,0x52003c35121a,0x50003834121b,0x5f004534121c,0x4d003533121c,0x5d004233121d,0x6b004e33121e,0x5c004032121e,0x65004632111f,0x55003831111f,0x650044311120,0x640043301121,0x72004d301122,0x6400412f1122,0x6400402e1123,0x73004b2e1124,0x73004b2d1125,0x5e00382c1025,0x6e00432c1026,0x7b004d2c1027,0x6f00432b1027,0x7c004d2b1028,0x7000422a1028,0x7e004c2a1029,0x710042291029,0x780045290f2a,0x73004228102a,0x81004c28102b,0x6c003a270f2b,0x7b0044270f2c,0x7d0045260f2d,0x70003b250f2d,0x7f0045250f2e]
  | 72 => #[0x810045240f2f,0x6a0033230e2f,0x7a003d230e30,0x7c003d220e31,0x6f0034210e31,0x7f003e210e32,0x81003f200e33,0x7500361f0e33,0x84003f1f0e34,0x7800371e0e34,0x6b002d1e0d34,0x7b00361e0d35,0x6e002e1d0d35,0x72002f1c0d36,0x7500301b0d37,0x6600251b0c37,0x7900311a0d38,0x5a001d190c38,0x6d0027190c39,0x5e001f180c39,0x700029180c3a,0x620020170c3a,0x660022160c3b,0x510015160b3b,0x3c000c150b3b,0x550017150b3c,0x42000e140b3c,0x240004130b3c,0x480010130b3d,0x2e0007120b3d,0x120a3d,0x110a3e,0x100a3e,0x10093e,0x100a3f,0x10093f,0x220027,0x240025,0x250023,0x260022,0x270021,0x280020,0x28001f,0x2a001e,0x2a001d,0x2b001c,0x2c001b,0x2c001a,0x2e0019,0x2e0018,0x2f0017,0x300016,0x310015,0x320014,0x320013,0x330012,0x340011,0x350010,0x35000f,0x36000e,0x38000c,0x38000b,0x39000a,0x3b0007]
  | 73 => #[0x3c0005,0x78007044010d,0x83007d45010e,0x85007d45010f,0x87007d450110,0x89007d450111,0x8a007d450112,0x920089460112,0x940089460113,0x950089460114,0xa20089460214,0xa40089460215,0xa70089460216,0xa90089460217,0xac0089460218,0xae0089460219,0xbb008946031a,0xbe008946031b,0xb3008946021b,0xc1008946031c,0xc4008946031d,0xc7008946031e,0xca008946031f,0xcd0089460320,0xda0089460421,0xde0089460422,0xe10089460423,0xe40089460424,0xe3007d450425,0xe6007d450426,0xe9007d450427,0xf3007d450527,0xf7007d450528,0xfb007d450529,0xf60070440529,0xfa007044052a,0xfd007044052b,0xf9006143052b,0x102006143062b,0x106006143062c,0x10a006143062d,0x106005642062d,0x10a005642062e,0x10e005642062f,0x109005641062f,0x10d0056410630,0x1120056410631,0x1170063400731,0x11b0063400732,0x11600633f0732,0x11b00633f0733,0x11f00633f0734,0x11b00633e0734,0x12800703e0835,0x12400703d0835,0x11a00633d0735,0x12800703d0836,0x12400703c0836,0x12800703c0837,0x124006f3b0837,0x129006f3b0838,0x124006f3a0838,0x12d007b3a0938,0x132007c3a0939]
  | 74 => #[0x12e007b390939,0x12e007a38093a,0x12a007a37093a,0x12f007a37093b,0x1380086370a3b,0x1330085360a3b,0x12a007936093b,0x1340085350a3c,0x1300083340a3c,0x1350084340a3d,0x1310083330a3d,0x135008d320b3d,0x13b008e320b3e,0x136008c310b3e,0x131008b300b3e,0x12d00892f0b3e,0x133008a2f0b3f,0x12e00892e0b3f,0x13700942e0c3f,0x13200922d0c3f,0x12d00902c0c3f,0x129008e2b0c3f,0x13100982b0d3f,0x12c00962a0d3f,0x124008c2a0c3f,0x1270094290d3f,0x1220091280d3f,0x11d008f270d3f,0x1250099270e3f,0x1200096260e3f,0x1180093260e3e,0x1130090250e3e,0x10d008d240e3e,0x105008a240e3d,0x10d0093240f3d,0x1070090230f3d,0xff008c230f3c,0xf90088220f3c,0x100009122103c,0xf7008d22103b,0xea0080210f3b,0xf1008921103b,0xe8008421103a,0xdf007f211039,0xd8007a201039,0xdf0082201139,0xd5007c201138,0xcb0076201137,0xc00070201136,0xb50069201135,0xbc0071201235,0xb00069201234,0xa40061201233,0x970058201232,0x910056201331,0x7a0043201230,0x82004b201330,0x8d0055211330,0x7f004a21132f,0x6e003e21132e,0x5b002f21132d,0x4f002821142c,0x60003622142c,0x4a002522142b]
  | 75 => #[0x2b000f22142a,0x23000b231429,0x231428,0x241427,0x241426,0x241526,0x251525,0x251524,0x261523,0x261522,0x271521,0x271520,0x28161f,0x29161e,0x29161d,0x2a161c,0x2a161b,0x2b161a,0x2b171a,0x2c1719,0x2c1618,0x2c1718,0x2d1717,0x2e1716,0x2e1715,0x301813,0xed00df4c1c12,0x11f0108501d18,0x12e0112511d1a,0x1370119521d1b,0x138011b521e1b,0x1460125531e1d,0x155012e541e1f,0x15e0133551e20,0x16c013b561e22,0x1720141561f23,0x17b0146571f24,0x184014a581f25,0x189014c581f26,0x18e014e581f27,0x1910150591f27,0x1970152591f28,0x19c0154591f29,0x1a1015a5a2029,0x1a6015c5a202a,0x1ac015e5a202b,0x1b401615b202c,0x1b901625b202d,0x1bf01635b202e,0x1c201655c202e,0x1c701665c202f,0x1c9016c5c212f,0x1ce016d5c2130,0x1d4016e5c2131,0x1d9016f5c2132,0x1e201715d2133,0x1e701725d2134,0x1e901785d2234,0x1ef01795d2235,0x1f5017a5d2236,0x1fa017a5d2237,0x200017b5d2238,0x1fd017a5c2238,0x1ff01815c2338]
  | 76 => #[0x20501815c2339,0x20b01825c233a,0x21101835c233b,0x20e01825b233b,0x21001885b243b,0x21601895b243c,0x21401885a243c,0x21a01895a243d,0x217018859243d,0x21d018959243e,0x220018f59253e,0x21b018858243e,0x21d018e58253e,0x21b018e57253e,0x221018f57253f,0x21e018e56253f,0x21c018d55253f,0x21e019255263f,0x21c019154263f,0x219019053263f,0x217018f52263f,0x214018e51263f,0x217019351273f,0x214019250273f,0x20b018f4f273e,0x209018e4e273e,0x206018c4d273e,0x1fd01894c273d,0x1ff018d4c283d,0x1fa01874b273d,0x1fd018c4b283d,0x1f301884a283c,0x1f1018649283c,0x1e7018148283b,0x1e4018047283b,0x1de017d47283a,0x1dd017f46293a,0x1d30179452939,0x1c90174442938,0x1c60172432938,0x1bf016e432937,0x1bc016c422937,0x1b50168422936,0x1b7016b422a36,0x1ab0162412935,0x1ad0165412a35,0x1a2015e402a34,0x19b015a402a33,0x19701573f2a33,0x19001523f2a32,0x18c014f3e2a32,0x185014b3e2a31,0x17e01463e2a30,0x17b01453d2b30,0x17401403d2b2f,0x16801373c2b2e,0x16101323c2b2d,0x15c012e3b2b2d,0x15501293b2b2c,0x14d01233b2b2b,0x145011d3b2b2a,0x13901133a2b29,0x13a01153a2c29,0x132010f3a2c28]
  | 77 => #[0x12a01093a2c27,0x1250104392c27,0x11d00fe392c26,0x11500f7392c25,0x10d00f1392c24,0x10400ea392c23,0xf600dd382c22,0xed00d6382c21,0xe400ce382c20,0xe600d0382d20,0xdd00c8382d1f,0xd400c1382d1e,0xca00b8382d1d,0xc100b0382d1c,0xb700a8382d1b,0xad009f382d1a,0xa30095382d19,0x98008c382d18,0x8d0082382d17,0x810077382d16,0x830078382e16,0x76006d382e15,0x76006e392e14,0x6a0062392e13,0x5c0054392e12,0x4c0045392e11,0x380033392e10,0x3d00383a2e0f,0x2500213a2e0e,0x3a2e0d,0x3a2e0c,0x3a2e0b,0x3b2f0a,0x3b2f09,0x3b2f08,0x3c2f07,0x3c2f06,0x3d2f03]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (2/5) (151/200) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 4966 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4960 : ∀ i : Fin 6, validPacked (4960+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4966) : validPacked i := by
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
  have hh := validCert_4960 ⟨i-4960,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,73,512,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x180017001600150015001400130013001200110010000f000e000d000d000c,0x25002400230023002200210020001f001e001e001d001c001b001a001a0019,0x3200310030002f002e002d002d002d002c002b002a00290028002700270026,0x3f003e003d003c003b003a003a003900380037003600350034003400340033,0x49004800480048004700470046004500450044004400440043004200410040,0x520051005100510050004f004f004e004d004d004c004c004b004a00490049,0x59005900580058005800570057005700560056005500540054005300530053,0x5b005b005b005b005b005b005c005b005b005a005a005a005a005900590059,0x5f005f005e005d005d005b005b005b005b005b005b005b005b005b005b005b,0x640064006300620062006200610061006100600060005f005f005f005f005f,0x6b006b006b006a006a006a0069006800680068006700660066006600650064,0x73007300730072007200710070006f006f006f006e006d006d006c006c006c,0x7f007e007d007c007b007a0079007800770076007600750075007500740074,0x8b008a0089008800870087008600850084008300820081008100800080007f,0x980097009600950095009400940093009200910090008f008e008d008d008c,0xa400a300a200a200a100a000a0009f009e009e009d009c009c009b009a0099,0xb200b100b000af00af00ae00ad00ac00ab00aa00a900a800a700a700a600a5,0xbe00bd00bc00bc00bb00ba00ba00b900b800b700b700b700b600b500b400b3,0xc800c700c700c600c600c500c400c400c300c200c200c100c000bf00bf00be,0xd400d300d200d200d100d000cf00ce00ce00cd00cc00cc00cb00ca00ca00c9,0xde00dd00dd00dc00dc00db00db00da00d900d900d800d700d600d500d500d4,0xe700e600e500e500e400e400e300e300e200e200e100e100e000df00df00df,0xf300f200f100f000f000ef00ef00ee00ed00ec00eb00eb00ea00e900e800e8,0xfd00fd00fc00fc00fb00fb00fb00fa00fa00f900f800f800f700f600f500f4,0x10601050105010501040104010401030102010201010101010000ff00ff00fe,0x10d010d010d010c010c010b010a010a010a0109010901090108010701060106,0x11201110111011101110110011001100110010f010f010f010e010e010e010e,0x115011501150115011401140113011301130113011301130112011201120112,0x11a011a01190119011901190118011801180118011701170117011701160115,0x12001200120011f011e011e011d011d011c011c011c011b011b011b011b011a,0x128012801280127012601260126012501250124012401230123012201210121,0x13201310130012f012f012e012e012d012c012c012c012b012a012a012a0129,0x13b013b013a0139013901380138013701360136013501350134013301330132,0x14a01490148014701460145014501440143014201410140013f013e013d013c,0x15801570156015501540153015201510150014f014f014e014d014c014c014b,0x16501650164016301620161016101610160015f015e015d015c015b015a0159,0x1720171017101700170016f016e016e016d016c016b016a0169016801670166,0x17f017e017d017c017b017a017a017901780177017601760175017401740173,0x18901880187018701860185018501840184018301820182018101800180017f,0x193019201920191019101900190018f018f018e018e018d018c018b018b018a,0x19c019b019a019a019a01990199019801980197019701960195019401940194,0x1a401a401a301a301a301a201a201a201a101a101a101a001a0019f019e019d,0x1ad01ac01ab01ab01aa01a901a901a901a801a701a701a701a601a601a501a4,0x1b301b201b201b101b101b101b001b001b001af01af01af01af01ae01ae01ad,0x1bb01bb01ba01b901b901b801b701b701b601b601b501b501b501b401b401b4,0x1c201c201c101c101c101c001c001bf01be01be01bd01bd01bd01bc01bc01bb,0x1cb01ca01ca01ca01c901c801c701c701c701c701c601c501c401c401c401c3,0x1d201d101d001d001cf01cf01cf01ce01ce01ce01cd01cd01cd01cc01cb01cb,0x1db01db01da01d901d801d801d701d601d601d501d501d501d401d401d401d3,0x1e501e501e401e401e301e301e201e201e101e101e001df01de01dd01dc01dc,0x1ef01ef01ee01ee01ed01ec01ec01eb01eb01ea01e901e801e701e701e701e6,0x1fb01fb01fa01f901f801f701f601f501f401f401f301f301f201f101f101f0,0x208020702060205020402040203020202010200020001ff01fe01fd01fd01fc,0x2170216021502140213021202110210020f020e020e020d020c020b020a0209,0x224022302230222022102210220021f021e021d021c021b021a021902190218,0x23102300230022f022e022d022d022c022c022b022a02290228022702260225,0x23e023d023d023c023b023a023a023902380237023702360235023402330232,0x24d024c024b024a02490249024802470246024502440243024202410240023f,0x259025802570257025602550255025402540253025202510250024f024e024d,0x26402630263026302620262026102610260025f025f025e025d025c025b025a,0x26d026e026d026c026b026b026b026a02690269026902680267026602650265,0x274027402730273027302720272027102710271027002700270026f026f026d,0x279027702770278027802770276027602760276027602760276027502740275,0x27d027d027c027b027b027b027a027a027a027a027a02790279027902790279,0x2860285028402840284028302820282028102810280027f027e027e027d027d,0x292029102910290028f028e028d028d028c028b028b028a0289028802870287,0x29d029c029b029a029902980298029702960296029502950294029402930292,0x2a902a802a802a702a702a602a502a402a302a202a102a0029f029f029e029e,0x2b402b302b302b202b102b102b002b002af02ae02ad02ad02ac02ab02aa02a9,0x2c002bf02be02bd02bc02bb02bb02ba02b902b902b902b802b702b602b502b4,0x2cb02ca02ca02c902c802c802c702c602c602c502c502c402c302c202c202c1,0x2d602d502d502d402d302d302d202d102d002d002cf02cf02ce02cd02cd02cc,0x2e102e002df02de02dd02dc02dc02db02db02da02d902d902d802d802d702d7,0x2ee02ed02ed02ec02eb02ea02e902e802e802e702e602e602e502e402e302e2,0x2fb02fa02f902f802f702f702f602f502f402f302f202f102f002f002ef02ef,0x309030803070306030503040303030203020301030002ff02fe02fe02fd02fc,0x3140314031303130312031203110310030f030e030d030c030b030b030a030a,0x3210320031f031e031d031c031c031b031b031a031903180317031603150315,0x32d032d032c032b032a032a0329032803280327032603250324032403230322,0x33603360335033403340333033303320332033203310330032f032f032e032d,0x33d033d033d033d033c033c033c033b033a0339033803380338033703370337,0x33f033f033e033e033e033e033e033e033e033e033e033e033e033e033d033d,0x34403430343034303430342034203400340034103400340034003400340033f,0x34b034a03490349034803480348034803470346034603460345034503440344,0x3540354035403530352035103510350034e034f034e034d034d034d034c034b,0x360035f035f035e035d035c035b035a035a0359035803570357035603550355,0x36c036b036a0369036903680368036703670366036503640363036203620361,0x37903780378037703760375037403730372037103710370036f036e036d036d,0x388038703860385038403840383038203810380037f037e037d037c037b037a,0x3960395039503940393039203910390038f038f038e038d038c038b038a0389,0x3a0039f039f039e039d039c039c039b039a039a039a03990399039803970397,0x3ad03ac03ac03ab03aa03a903a903a803a703a703a603a503a403a303a203a1,0x3b803b703b703b603b603b503b403b403b303b203b203b103b003b003af03ae,0x3c403c303c203c103c003c003bf03bf03be03bd03bd03bc03bc03bb03ba03b9,0x3cd03cc03cc03cc03cb03ca03c903c903c803c703c703c603c603c503c503c4,0x3d803d803d703d603d603d503d403d303d303d203d103d103d003cf03ce03ce,0x3e103e003e003df03df03de03dd03dd03dc03dc03db03db03db03da03d903d9,0x3e903e803e703e703e703e703e603e603e503e503e403e303e303e303e203e1,0x3f203f203f103f003ef03ef03ee03ee03ed03ed03ec03ec03eb03eb03ea03ea,0x3f903f903f803f803f803f703f603f503f503f503f403f403f403f403f303f3,0x4010401040003ff03ff03ff03fe03fe03fe03fe03fd03fc03fb03fa03fa03f9,0x409040904090408040804080407040604050404040304030402040204010401,0x412041204110410041004100410040f040f040e040d040d040c040c040b040a,0x41a041a041a0419041804180417041604160415041504140414041404130413,0x4240424042304220421042104200420041f041e041d041d041c041c041b041b,0x42f042e042e042d042c042c042b042a04290428042804270427042604260425,0x43a04390438043704360436043504340434043304330432043104310430042f,0x448044704470446044504440443044204410440043f043e043d043c043c043b,0x4560455045404530452045204510450044f044e044e044d044c044b044a0449,0x4640463046204610460045f045e045d045c045b045b045a0459045804570457,0x4740473047204710470046f046e046d046c046b046a04690468046704660465,0x47f047e047e047d047d047c047b047a04790478047804770477047604760475,0x48a048904890488048704860486048504850484048304830482048104800480,0x4950495049404940494049304920491049104900490048f048e048d048c048b,0x49e049e049d049c049b049a0499049904990498049804970497049604960496,0x4a604a504a504a504a504a404a404a404a404a304a104a204a104a0049f049f,0x4ad04ad04ac04ab04ab04ab04ab04aa04aa04aa04a904a904a904a804a704a6,0x4b304b304b304b204b204b204b104b004b004b004b004af04af04af04ae04ad,0x4b904b904b804b804b704b704b704b604b604b604b504b504b504b504b404b4,0x4c104c004bf04be04be04be04bd04bd04bc04bc04bb04ba04ba04ba04b904b9,0x4cc04cb04ca04c904c804c704c604c604c504c404c404c304c304c304c204c1,0x4d704d704d604d504d404d304d204d104d104d004cf04cf04ce04ce04cd04cc,0x4e204e104e004e004df04de04dd04dc04dc04db04da04da04d904d904d804d8,0x4ee04ed04ed04ec04ec04eb04ea04e904e804e804e704e604e504e404e304e3,0x4f804f704f704f604f504f504f404f404f304f204f204f104f004f004ef04ef,0x506050505040503050205010501050004ff04ff04fe04fd04fc04fb04fa04f9,0x510050f050e050d050d050c050b050a050a05090508050805070506]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1024 : ∀ i : Fin 32, refOK localPhase0 refs0 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1056 : ∀ i : Fin 32, refOK localPhase0 refs0 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1088 : ∀ i : Fin 32, refOK localPhase0 refs0 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1120 : ∀ i : Fin 32, refOK localPhase0 refs0 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1152 : ∀ i : Fin 32, refOK localPhase0 refs0 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1184 : ∀ i : Fin 32, refOK localPhase0 refs0 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1216 : ∀ i : Fin 32, refOK localPhase0 refs0 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1248 : ∀ i : Fin 32, refOK localPhase0 refs0 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1280 : ∀ i : Fin 32, refOK localPhase0 refs0 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1312 : ∀ i : Fin 32, refOK localPhase0 refs0 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1344 : ∀ i : Fin 32, refOK localPhase0 refs0 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1376 : ∀ i : Fin 32, refOK localPhase0 refs0 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1408 : ∀ i : Fin 32, refOK localPhase0 refs0 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1440 : ∀ i : Fin 32, refOK localPhase0 refs0 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1472 : ∀ i : Fin 32, refOK localPhase0 refs0 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1504 : ∀ i : Fin 32, refOK localPhase0 refs0 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1536 : ∀ i : Fin 32, refOK localPhase0 refs0 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1568 : ∀ i : Fin 32, refOK localPhase0 refs0 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1600 : ∀ i : Fin 32, refOK localPhase0 refs0 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1632 : ∀ i : Fin 32, refOK localPhase0 refs0 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1664 : ∀ i : Fin 32, refOK localPhase0 refs0 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1696 : ∀ i : Fin 32, refOK localPhase0 refs0 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1728 : ∀ i : Fin 32, refOK localPhase0 refs0 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1760 : ∀ i : Fin 32, refOK localPhase0 refs0 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1792 : ∀ i : Fin 32, refOK localPhase0 refs0 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1824 : ∀ i : Fin 32, refOK localPhase0 refs0 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1856 : ∀ i : Fin 32, refOK localPhase0 refs0 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1888 : ∀ i : Fin 32, refOK localPhase0 refs0 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1920 : ∀ i : Fin 32, refOK localPhase0 refs0 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1952 : ∀ i : Fin 32, refOK localPhase0 refs0 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1984 : ∀ i : Fin 32, refOK localPhase0 refs0 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_2016 : ∀ i : Fin 32, refOK localPhase0 refs0 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 2048) : refOK localPhase0 refs0 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked0_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked0_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked0_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked0_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked0_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked0_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked0_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked0_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked0_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked0_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked0_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked0_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked0_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked0_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked0_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked0_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked0_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked0_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked0_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked0_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked0_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked0_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked0_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked0_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked0_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked0_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked0_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked0_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked0_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked0_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked0_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked0_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨293,73,576,64⟩
def refs1 : Array ℕ := #[0x51b051a05190519051805170517051605150514051405130512051205110216,0x52905280527052605260525052405240523052205210520051f051e051d051c,0x537053605350535053405330532053105300530052f052e052d052c052b052a,0x5440543054205410540053f053f053f053e053d053c053b053a053905390538,0x55205510550054f054e054d054c054b054a0549054805470546054605460545,0x55d055b055c055b055a05590558055705570556055605560555055405530553,0x6505650565056505640563056305620561056105600560055f055e055d055d,0x56c056c056b056b056b056a056a056a05690569056805680568056705660566,0x56f056f056f056f056f056f056e056e056e056d056d056d056d056c056c056c,0x57105710570056f056f056f056f056f056f056f056f056f056f056f056f056f,0x578057805770576057605760575057505750574057305720572057105710571,0x580057f057f057e057e057e057d057c057c057c057b057a057a057a05790578,0x588058805880587058705860586058505850585058405830583058105820581,0x5940593059205910590058f058e058d058c058b058b058a058a058a05890589,0x5a0059f059e059d059c059c059b059a05990598059805970597059605950594,0x5ad05ac05ab05aa05aa05a905a905a805a705a605a505a405a305a205a205a1,0x5ba05b905b805b805b705b605b505b405b305b205b105b005b005af05af05ae,0x5c805c705c605c505c505c405c305c205c105c005bf05be05bd05bd05bc05bb,0x5d005cf05ce05ce05cd05cc05cc05cb05ca0161016101610160015f015f05c9,0x5da05d905d905d805d805d705d605d605d505d405d405d305d205d105d105d0,0x5e605e505e405e405e305e205e205e105e105e005df05df05de05dd05dc05db,0x5f005ef05ef05ee05ee05ed05ed05ec05eb05eb05ea05e905e805e705e705e6,0x5f905f805f705f705f605f605f505f505f405f405f305f305f205f105f105f1,0xf300f300f000f000f006010601060005ff05fe05fd05fd05fc05fb05fa05fa,0xfd00fd00fc00fc00fb00fb00fb00fa00fa00f900f800f800f700f600f600f4,0x10601050105010501040104010401030102010201010101010000ff00ff00fe,0x10d010d010d010c010c010b010a010a010a0109010901090108010701060106,0x11201110111011101110110011001100110010f010f010f010e010e010e010e,0x115011501150115011401140113011301130113011301130112011201120112,0x11a011a01190119011901190118011801180118011701170117011701160115,0x12001200120011f011e011e011d011d011c011c011c011b011b011b011b011a,0x128060201280127012601260126012501250124012401230123012201210121,0x60a0609060806070607060606060605060406040604012b012a060306030129,0x613061306120611061106100610060f060e060e060d060d060c060b060b060a,0x62206210620061f061e061d061d061c061b061a061906180617061606150614,0x6300630062f062e062d062c062b062a06290628062706260625062406240623,0x63a063a06390638063700b700b700b700b600b5063606350634063306320631,0x6480647064606450645064406430643064206410640063f063e063d063c063b,0x655065406530652065106500650064f064e064d064c064c064b064a064a0649,0x65f065e065d065d065c065b065b065a065a0659065806580657065606560655,0x669066806680667066706660666066506650664066406630662066106610660,0x67306730672067106710670066f066e066e066d066d066c066b066a066a066a,0x67a067a06790679067906780678067806770677067706760676067506740674,0x6830682068206820681068006800680067f067e067d067d067c067c067b067a,0x68a068906880687068706870686068606860685068506850685068406840683,0x6900690068f068f068f068e068e068e068d068d068c068c068c068b068b068b,0x699069906980698069806970697069606950695069406930693069206910690,0x6a306a206a206a206a106a0069e069f069f069e069d069c069b069b069b069a,0x6ab06aa06aa06a906a706a806a706a606a606a606a506a506a506a406a306a3,0x6b406b406b306b206b106b106b006af06af06ae06ae06ae06ad06ad06ad06ac,0x6bd06bc06bb06bb06ba06ba06b906b906b806b806b706b706b606b606b506b5,0x6c606c606c506c506c406c306c306c206c206c106c106c006bf06bf06bf06be,0x6d106d106d006d006cf06ce06ce06cd06cc06cc06cb06cb06ca06c906c806c7,0x6de06dd06dd06dc06db06db06da06d906d806d706d706d606d506d406d306d2,0x6ec06eb06eb06ea06e906e806e706e606e506e406e406e306e206e106e006df,0x6fa06f906f906f806f706f706f606f506f406f306f206f106f006ef06ee06ed,0x707070607060705070407030703070207020701070006ff06fe06fd06fc06fb,0x715071407130712071107100710070f070e070d070d070c070b070a07090708,0x72407230722072107200720071f071e071d071c071b071a0719071807170716,0x7310730072f072e072d072c072b072a072a0729072807270726072507250724,0x73b073a073a073a073907390738073807370736073607350734073307330732,0x744074407440743074207420742074107400740073f073e073d073c073c073c,0x74b074b074b074b074b074a074a074907490749074807470747074607450744,0x7510750074f074f074f074f074e074e074e074e074e074e074e074d074b074c,0x755075507540753075307530752075207520752075207510751075107510751,0x75e075d075c075c075c075b075a075a07590759075807570756075607550755,0x76b076a076907680767076607650765076407630763076207610760075f075f,0x7760775077507740773077207710770076f076f076e076e076d076d076c076b,0x78107800780077f077f077e077e077d077c077b077a07790778077807770777,0x78d078c078b078a078907890788078807870786078507850784078307820781,0x799079807980797079607950794079307920792079207910790078f078e078d,0x7a507a407a407a307a207a207a107a007a0079f079e079d079c079b079b079a,0x7b207b107b107b007af07ae07ad07ac07ab07ab07aa07aa07a907a807a707a6,0x7ba07b907b907b807b707b607b607b507b507b407b207b207b307b307b307b3,0x7c707c607c507c407c307c207c207c107c107c007bf07bf07be07bd07bc07bb,0x7d407d307d207d107d007d007cf07ce07cd07cc07cb07ca07c907c907c807c8,0x7e007df07de07de07dd07dc07dc07db07db07da07d907d807d707d707d607d5,0x7eb07eb07ea07ea07e907e907e807e707e607e507e407e307e207e207e107e1,0x7f807f707f607f507f407f307f307f207f207f107f007ef07ee07ed07ec07ec,0x80408040803080208010801080007ff07ff07fe07fd07fc07fb07fb07fa07f9,0x80d080d080c080b080b080a080a080908090809080808070806080608050804,0x814081408140814081308130813081208110810080f080f080f080e080e080e,0x816081608160815081508160815081508150815081508150815081508140814,0x81b081a081a081a081a08190819081808180818081708170817081708170816,0x82208210821082108200820081f081f081e081d081d081d081c081c081b081b,0x82b082c082b082a082908280828082708260826082508240824082408230822,0x839083808380837083608350834083308330832083108300830082f082e082d,0x84508440843084208420841084108400840083f083f083e083d083c083b083a,0x852085108510850084f084e084d084c084b084a084a08490848084708460846,0x8610860085f085e085d085d085c085b085a0859085808570856085508540853,0x86f086e086e086d086c086b086a086908680868086708660865086408630862,0x3a0039f039f039e039d039c039c039b039a039a039a08710871039808700870,0x875087403ac0873087203a903a903a803a703a703a603a503a403a303a203a1,0x88108800880087f087f087e087d087d087c087b087a08790878087808770876,0x88d088c088b088a088908890888088808870886088608850885088408830882,0x8980897089608960895089408930893089208910890088f088f088e088e088d,0x8a208a208a108a108a108a0089f089e089e089d089c089c089b089a08990899,0x8ad08ac08ab08aa08aa08a908a808a808a708a708a608a508a508a408a308a3,0x8b608b508b408b408b408b408b308b208b108b008af08ae08ae08ae08ad08ad,0x8bf08bf08be08bd08bc08bc08bb08bb08ba08ba08b908b908b808b808b708b7,0x8c708c708c608c608c608c508c408c308c308c208c108c108c108c108c008c0,0x8cf08cf08ce08cd08cd08cd08cc08cc08cc08cc08cb08ca08c908c908c808c7,0x8d708d708d708d608d608d608d508d408d308d208d108d108d008d008cf08cf,0x8e008e008df08de08de08de08de08dd08dd08dc08db08db08da08da08d908d8,0x8e808e808e808e708e608e608e508e408e408e308e308e208e208e208e108e1,0x8f208f208f108f008ef08ef08ee08ee08ed08ec08eb08eb08ea08ea08e908e9,0x8fc08fb08fb08fa08f908f908f808f808f708f608f608f508f508f408f408f3,0x9090908090709060905090509040903090309020901090008ff08fe08fd08fc,0x91709160916091509140913091209110910090f090e090d090c090b090b090a,0x9260925092409230922092209210920091f091e091d091c091b091a09190918,0x933093209310930092f092e092e092d092c092b092b092a0929092809270927,0x94209410940093f093e093d093c093b093a0939093909380937093609350934,0x94d094c094c094b094b094a094a094909480947094609450945094409440943,0x959095809570956095509540954095309530952095109510950094f094e094e,0x963096309620962096209610960095f095f095e095e095d095c095b095b095a,0x96c096c096b096a096909680968096809680967096609650965096409640964,0x97409730972097209720971097109710971096f096f0970096f096e096d096d,0x97b097b097a0979097909780978097709770977097609760976097509750974,0x98109810981098009800980097f097e097e097e097e097d097d097d097c097b,0x987098709860986098509850985098409840984098309830983098309820982,0x98f098e098e098d098d098d098c098c098b098b098a09890989098809870987,0x99909980997099609950995099409940993099209920991099109910990098f,0x9a309a309a209a109a0099f099f099e099e099d099c099c099b099b099a0999,0x9ae09ad09ac09ac09ab09aa09a909a809a809a709a609a609a509a509a409a4,0x9ba09b909b809b709b709b609b509b409b309b309b309b209b109b009af09af,0x9c509c409c309c209c109c109c009c009bf09be09be09bd09bc09bc09bb09bb,0x9d209d109d009cf09ce09cd09cd09cc09cb09cb09ca09c909c809c709c709c6,0x216021609dc09db09da09d909d909d809d709d609d609d509d409d409d309d2]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1024 : ∀ i : Fin 32, refOK localPhase1 refs1 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1056 : ∀ i : Fin 32, refOK localPhase1 refs1 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1088 : ∀ i : Fin 32, refOK localPhase1 refs1 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1120 : ∀ i : Fin 32, refOK localPhase1 refs1 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1152 : ∀ i : Fin 32, refOK localPhase1 refs1 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1184 : ∀ i : Fin 32, refOK localPhase1 refs1 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1216 : ∀ i : Fin 32, refOK localPhase1 refs1 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1248 : ∀ i : Fin 32, refOK localPhase1 refs1 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1280 : ∀ i : Fin 32, refOK localPhase1 refs1 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1312 : ∀ i : Fin 32, refOK localPhase1 refs1 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1344 : ∀ i : Fin 32, refOK localPhase1 refs1 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1376 : ∀ i : Fin 32, refOK localPhase1 refs1 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1408 : ∀ i : Fin 32, refOK localPhase1 refs1 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1440 : ∀ i : Fin 32, refOK localPhase1 refs1 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1472 : ∀ i : Fin 32, refOK localPhase1 refs1 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1504 : ∀ i : Fin 32, refOK localPhase1 refs1 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1536 : ∀ i : Fin 32, refOK localPhase1 refs1 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1568 : ∀ i : Fin 32, refOK localPhase1 refs1 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1600 : ∀ i : Fin 32, refOK localPhase1 refs1 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1632 : ∀ i : Fin 32, refOK localPhase1 refs1 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1664 : ∀ i : Fin 32, refOK localPhase1 refs1 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1696 : ∀ i : Fin 32, refOK localPhase1 refs1 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1728 : ∀ i : Fin 32, refOK localPhase1 refs1 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1760 : ∀ i : Fin 32, refOK localPhase1 refs1 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1792 : ∀ i : Fin 32, refOK localPhase1 refs1 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1824 : ∀ i : Fin 32, refOK localPhase1 refs1 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1856 : ∀ i : Fin 32, refOK localPhase1 refs1 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1888 : ∀ i : Fin 32, refOK localPhase1 refs1 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1920 : ∀ i : Fin 32, refOK localPhase1 refs1 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1952 : ∀ i : Fin 32, refOK localPhase1 refs1 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1984 : ∀ i : Fin 32, refOK localPhase1 refs1 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_2016 : ∀ i : Fin 32, refOK localPhase1 refs1 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 2048) : refOK localPhase1 refs1 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked1_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked1_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked1_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked1_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked1_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked1_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked1_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked1_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked1_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked1_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked1_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked1_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked1_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked1_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked1_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked1_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked1_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked1_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked1_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked1_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked1_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked1_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked1_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked1_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked1_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked1_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked1_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked1_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked1_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked1_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked1_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked1_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨366,36,512,64⟩
def refs2 : Array ℕ := #[0xc09e109e0000909df0007000709de00050004000409dd0002000200010000,0x9ed09ec09eb09ea09ea09e909e809e809e709e6001109e509e409e309e309e2,0x9fb09fa09f909f809f709f609f609f509f409f309f209f209f109f009ef09ee,0xa070a060a050a050a040a030a030a030a020a010a0009ff09fe09fd09fd09fc,0xa130a120a110a110a100a100a0f0a0e0a0d0a0c0a0c0a0b0a0a0a090a090a08,0xa1c0a1b0a1b0a1b0a1a0a1a0a1a0a190a190a180a180a180a170a160a150a14,0xa250a240a240a230a230a220a220a210a200a200a200a1f0a1e0a1d0a1c0a1c,0xa2b0a2b0a2a0a2a0a2a0a2a0a2a0a2a0a290a270a280a270a270a260a260a25,0xa2c0a2c0a2c0a2c0a2c0a2c0a2d0a2c0a2c0a2b0a2b0a2b0a2b0a2b0a2b0a2b,0xa2e0a2e005b005d005d005b0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c,0x6400630063006200620061006100610061005f005f005f005f005f005f0a2e,0xa31006b006b0a30006a006a006a0068006800680067006600660a2f00650064,0xa38007300730a3700720a360a350a340a34006f006f0a33006d0a32006c006c,0xa3d007e007e007c007c007a007a0a3c00780a3b00760a3a007500750a390074,0xa45008b0a4400890a4300870a420a4100850a4000820a3f00810a3e0a3e0a3d,0xa4d009700970a4c00950a4b0a4b0a4a0a49009100910a48008f0a47008d0a46,0xa400a40a5600a20a550a5400a00a530a52009e0a510a50009c0a4f0a4e0099,0xb20a5800b000af00af00ae00ae00ac00ab00aa00aa00a800a700a70a5700a5,0xa5a00bd00bc00bc00bb0a590a5900b900b800b700b700b700b600b500b400b3,0xa660a650a650a640a630a620a610a600a5f0a5e0a5e0a5d0a5c0a5b0a5b0a5a,0xa720a710a700a700a6f0a6e0a6d0a6c0a6c0a6b0a6a0a6a0a690a680a680a67,0xa7c0a7b0a7b0a7a0a7a0a790a790a780a770a760a750a750a740a730a730a72,0xa850a850a840a830a820a820a810a810a800a800a7f0a7f0a7e0a7d0a7d0a7d,0xa900a8f0a8e0a8d0a8d0a8c0a8c0a8b0a8a0a890a890a880a870a860a860a86,0xa9a0a9a0a9a0a990a980a970a970a960a950a940a940a930a930a910a920a91,0xaa10aa10aa10aa00a9f0a9e0a9e0a9e0a9d0a9d0a9d0a9c0a9c0a9b0a9b0a9b,0x11101110111011101100aa50aa50aa40aa40aa40aa30aa30aa30aa20aa20aa2,0xaa80aa80aa80aa80aa80aa70aa70aa70aa70aa60aa60aa60aa6011201120112,0xaac0aac0aac0aac0aab0aab0aab0aab0aab0aab0aab0aaa0aa90aa90aa90aa9,0xab00ab00aaf0aaf0aaf0aaf0aae0aae0aae0aae0aad0aad0aad0aad0aad0aac,0xab70ab70ab60ab50ab50ab50ab40ab40ab30ab20ab20ab10ab10ab10ab10ab0,0xac00ac00ac00abf0abe0abe0abe0abd0abc0abb0abb0aba0aba0ab90ab80ab8,0xacc01300acb0aca0ac90ac80ac80ac70ac60ac60ac50ac40ac30ac20ac20ac1,0x13b0ad30ad20ad10ad10ad00ad001370acf0acf01350ace01340acd0acd0acc,0x1490149014801470ad5014501450144014201420141013f013f013d013d0ad4,0x15801570156015501540153015101510150014f0ad7014e014d014c0ad6014b,0x1650ad80164016201620161016101610160015e015e015d015c015b015a0159,0xade01710add01700adc016f016e0adb016d016b016b0ada0169016701670ad9,0xae80ae70ae60ae60ae50ae40ae40ae30ae30ae20ae10ae101750ae00ae00adf,0xaf10af10af00af00aef0aee0aee0aed0aed0aec0aeb0aeb0aea0ae90ae90ae8,0xafa0af90af90af80af80af70af70af60af60af50af50af40af40af30af30af2,0xb020b010b000b000b000aff0aff0afe0afe0afd0afd0afc0afc0afb0afb0afb,0xb0b0b0b0b0a0b0a0b0a0b090b080b080b070b070b070b060b050b040b040b03,0xb100b110b100b100b0f0b0f0b0f0b0f0b0e0b0e0b0e0b0e0b0d0b0d0b0d0b0c,0x1b90b180b180b180b170b170b170b160b160b150b140b140b130b130b130b12,0xb1f0b1f0b1f0b1e0b1e0b1d0b1c0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b19,0xb250b250b250b240b240b230b230b230b220b220b220b210b210b200b200b20,0xb2d0b2c0b2c0b2c0b2b0b2a0b2a0b290b290b290b280b270b260b260b260b26,0xb360b350b340b340b330b330b320b310b310b300b2f0b2f0b2f0b2e0b2e0b2e,0xb3c0b3c0b3c0b3b0b3a0b3a0b3a0b390b390b380b380b380b370b370b370b36,0xb460b460b450b450b440b440b430b430b420b420b410b400b3f0b3e0b3d0b3d,0xb500b500b4f0b4f0b4e0b4d0b4d0b4c0b4c0b4b0b4a0b490b480b480b480b47,0xb5b0b5b0b5a0b590b58052d0b570b560b550b550b540b540b530b520b520b51,0xb65020702060b6402040b630b6202010b610b600b600b5f0b5e0b5d0b5d0b5c,0x2170216021502140213021202110210020f020e020e020d020c020a020a0209,0x224022302230222022102210220021f021e021d021c021b021a021902190218,0x23102300230022f022e022d022d022c022c022b022a02290b66022702260225,0x23e023d023d023c023b023a023a023902380237023702360235023402330232,0x24d024c024b024a02490249024802470246024502440243024202410240023f,0x259025802570257025602550255025402540253025202510250024f024e024d,0x26402630263026302620262026102610260025f025f025e025d025c025b025a,0x26c0b68026c026c026b0b670b67026902690269026902680267026602650265,0xb6c0b6c0b6b0b6b0b6b0b6a0b6a0b6a0b6a0b6a0b690b690b690b690b69026c,0xb710b710b710b6f0b6f0b700b6f0b6f0b6e0b6e0b6e0b6e0b6e0b6d0b6d0b6c,0xb770b760b760b750b740b740b730b730b730b720b720b720b720b720b710b71,0xb7f0b7e0b7e0b7d0b7d0b7c0b7b0b7b0b7a0b7a0b790b780b780b780b770b77,0xb8a0b890b890b880b880b870b860b860b850b840b840b830b820b810b800b80,0xb940b940b930b920b910b900b900b8f0b8e0b8e0b8d0b8d0b8c0b8c0b8b0b8a,0xb9f0b9e0b9e0b9d0b9c0b9b0b9a0b990b990b980b980b970b960b960b950b95,0xbaa0ba90ba90ba80ba70ba70ba60ba50ba40ba30ba20ba20ba10ba00ba00b9f,0xbb80bb70bb60bb50bb40bb30bb30bb20bb10bb00bb00baf0bae0bad0bac0bab,0xbc30bc20bc20bc10bc00bc00bbf0bbe0bbe0bbd0bbd0bbc0bbb0bba0bba0bb9,0xbcd0bcc0bcc0bcb0bca0bca0bc90bc80bc70bc70bc60bc602ce0bc50bc50bc4,0x2e102e002df02de0bd00bcf02dc02db02db02da02d902d902d802d802d70bce,0x2ee0bd70bd70bd602eb0bd50bd402e802e80bd30bd20bd202e502e402e40bd1,0xbe102fa02fa0be00bdf0bdf0bde02f60bdd0bdc0bdb0bda0bd902f00bd80bd8,0xbed0bec0bec0beb0bea0be90be80be70be60be503010be40be30be30be202fd,0xbf70bf70bf60bf50bf40bf30bf20bf20bf1030f0bf00bf00bef0bef0bee0bee,0xc020c010c00031f0bff031d031d0bfe0bfd0bfc031a031a0bfb0bfa0bf90bf8,0xc080c08032d0c07032b032b0c060c050c0503270c040c040c030c030c030c02,0xc0d0c0d0c0c033503350c0b033303330333033203320c0a033003300c090c08,0x33d033d033d033d033d033d033c033b033a0339033a03380338033803380337,0x33f033f033e033e033e033e033e033e033e033e033e033e033e033e033d033d,0x34403430343034303430342034203400340034103400340034003400340033f,0x34b034a03490349034803480348034803470346034603460345034503440344,0x3540354035403530352035103510350034e034f034e034d034d034d034c034b,0x360035f035f035e035d035c035b035a035a0359035803570357035603550355,0xc140c130c130c1203690c110c110c100c100c0f0c0e03640364036203620361,0x37a0c1f0c1e0c1d0c1c0c1c0c1b0c1a03730c190c180c170c160c160c150c15,0xc2c0c2b0c2a0c290c280c280c270c2603820c250c240c230c220c220c210c20,0x3960c340c3403940c3303920c3203900c31038f0c300c2f038d0c2e038b0c2d,0x3a0039f0c35039e039d039c039c039b039a039a039a03990399039803970397,0x3ad0c380c380c3703aa03a903a90c3603a703a703a603a403a403a303a203a1,0xc3f0c3e0c3e0c3d0c3d0c3c0c3b0c3b03b303b203b20c3a0c390c3903ae03ae,0xc480c470c470c460c450c450c440c440c430c420c420c410c4103bb03b90c40,0xc510c500c500c500c4f0c4e0c4e0c4e0c4d0c4c0c4b0c4a0c4a0c490c490c48,0xc5b0c5a0c590c580c580c570c570c560c560c550c550c550c540c530c520c52,0xc640c630c630c630c620c610c610c610c600c600c5f0c5e0c5e0c5d0c5c0c5c,0xc6d0c6c0c6c0c6c0c6b0c6b0c6a0c690c690c680c670c670c660c660c650c64,0x3f503f40c720c720c710c710c710c700c7003ef0c6f0c6f0c6e0c6e0c6e0c6d,0xc750c750c7503fa03fa03fa0c740c740c740c730c730c7303f603f603f603f5,0xc7c0c7c0c7b0c7a0c7a0c7a0c790c790c790c790c780c770c770c760c760c76,0xc840c840c840c830c810c810c820c810c800c7f0c7e0c7e0c7d0c7d0c7d0c7c,0xc8c0c8c0c8b0c8a0c8a0c8a0c8a0c890c890c880c880c880c870c860c850c85,0x41a0c940c940c930c920c920c910c900c900c8f0c8f0c8e0c8e0c8e0c8d0c8d,0x4240c9c0c9b0c9a04210c990c980c98041e041e041d0c970c960c960c950c95,0x42f042e042e042d042c042c042b0c9f04290c9e0c9e042704270c9d0c9d0425,0x43a04390438043704360436043504340434043304330ca1043104310ca0042f,0x448044704470446044504440443044204410440043f043e043d043c043c043b,0x4560455045404530452045204510450044f044e044e044d044c044b044a0449,0x46404630462046204600ca4045e045d045c0ca3045b045a04590ca204570457,0x47404730ca604710471046f046e046d046c046b046a0ca50468046704660466,0xcab047e047e0caa047d0ca9047b047a0ca804780478047704770ca704760475,0x48a0489048904870487048604860485048504840cac04830482048104800480,0x4950495049404940cae049304930491049104900cad048e048e048d048c048a,0x49e049e049e049b049b049a04990cb204990cb10cb10cb00cb00caf0caf0caf,0xcb90cb80cb70cb70cb70cb60cb60cb60cb60cb50cb40cb40cb40cb304a004a0,0xcbd0cbd0cbc0cbc0cbc0cbc04ac0cbb0cbb0cbb0cbb0cbb04aa0cba0cb90cb9,0x4b504b504b504b504b404b40cbf0cbe0cbe0cbe04b104b104b104b10cbd0cbd,0xcc50cc50cc40cc404b904b904b90cc30cc20cc20cc10cc10cc10cc00cc00cc0,0xcce0ccd0ccc0ccb0cca0cca0cca0cc90cc80cc70cc70cc704bc04bc0cc60cc5,0xcd90cd80cd70cd60cd50cd40cd40cd30cd20cd10cd10cd00ccf0ccf0ccf0cce,0xce40ce30ce30ce20ce10ce10ce00cdf0cde0cdd0cdd0cdc0cdb0cdb0cda0cd9,0xcee0ced0ced0ced0cec0ceb0ceb0cea0cea0ce90ce80ce80ce70ce60ce50ce5,0xcf90cf80cf80cf70cf70cf60cf60cf50cf40cf40cf30cf20cf10cf00cef0cef,0xd030d020d020d010d000d000cff0cff0cfe0cfd0cfd0cfc0cfb0cfb0cfa0cfa,0xd0905050504050305020d080d080d070d060d060d0504fc04fc04fb04fa0d04,0x510050f050e050d050d050c050b050a050a0d0a0508050805070d09]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1024 : ∀ i : Fin 32, refOK localPhase2 refs2 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1056 : ∀ i : Fin 32, refOK localPhase2 refs2 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1088 : ∀ i : Fin 32, refOK localPhase2 refs2 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1120 : ∀ i : Fin 32, refOK localPhase2 refs2 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1152 : ∀ i : Fin 32, refOK localPhase2 refs2 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1184 : ∀ i : Fin 32, refOK localPhase2 refs2 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1216 : ∀ i : Fin 32, refOK localPhase2 refs2 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1248 : ∀ i : Fin 32, refOK localPhase2 refs2 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1280 : ∀ i : Fin 32, refOK localPhase2 refs2 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1312 : ∀ i : Fin 32, refOK localPhase2 refs2 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1344 : ∀ i : Fin 32, refOK localPhase2 refs2 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1376 : ∀ i : Fin 32, refOK localPhase2 refs2 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1408 : ∀ i : Fin 32, refOK localPhase2 refs2 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1440 : ∀ i : Fin 32, refOK localPhase2 refs2 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1472 : ∀ i : Fin 32, refOK localPhase2 refs2 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1504 : ∀ i : Fin 32, refOK localPhase2 refs2 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1536 : ∀ i : Fin 32, refOK localPhase2 refs2 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1568 : ∀ i : Fin 32, refOK localPhase2 refs2 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1600 : ∀ i : Fin 32, refOK localPhase2 refs2 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1632 : ∀ i : Fin 32, refOK localPhase2 refs2 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1664 : ∀ i : Fin 32, refOK localPhase2 refs2 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1696 : ∀ i : Fin 32, refOK localPhase2 refs2 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1728 : ∀ i : Fin 32, refOK localPhase2 refs2 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1760 : ∀ i : Fin 32, refOK localPhase2 refs2 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1792 : ∀ i : Fin 32, refOK localPhase2 refs2 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1824 : ∀ i : Fin 32, refOK localPhase2 refs2 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1856 : ∀ i : Fin 32, refOK localPhase2 refs2 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1888 : ∀ i : Fin 32, refOK localPhase2 refs2 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1920 : ∀ i : Fin 32, refOK localPhase2 refs2 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1952 : ∀ i : Fin 32, refOK localPhase2 refs2 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1984 : ∀ i : Fin 32, refOK localPhase2 refs2 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_2016 : ∀ i : Fin 32, refOK localPhase2 refs2 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 2048) : refOK localPhase2 refs2 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked2_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked2_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked2_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked2_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked2_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked2_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked2_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked2_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked2_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked2_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked2_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked2_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked2_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked2_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked2_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked2_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked2_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked2_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked2_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked2_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked2_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked2_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked2_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked2_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked2_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked2_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked2_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked2_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked2_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked2_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked2_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked2_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨402,37,512,64⟩
def refs3 : Array ℕ := #[0x9e209e109e0000909df0d0c000709de0d0b0004000409dd0002000200010000,0xd140d1309eb0d1209ea0d110d1009e80d0f09e609e60d0e09e40d0d09e309e2,0x9fb09fb09f909f909f70d1a0d1a0d190d1809f40d1709f20d1609f009f00d15,0xd220a070d210a050d200d1f0d1f0a030d1e0a010a010d1d09ff0d1c09fd0d1b,0xa130d290d280a110d270a100a100d260a0e0d250a0c0d240a0a0a0a0a0a0d23,0xa1c0d2e0d2e0a1b0d2d0a1a0a1a0d2c0a190d2b0d2b0a180d2a0a160a150a16,0xa250a240a240a240a230a220a220a220a200a200a200a200a1e0a1e0d2f0a1c,0xa2b005a0a2a0a2a0a2a0a2a0a2a0a2a0a290a270a280a270a270a260a260a26,0xa2c0a2c0a2c0a2c0a2c0a2c0a2d0a2c0a2c0a2b0a2b0a2b0a2b0a2b0a2b0a2b,0x5f005f005e005d005d005b005b005b005b005b005b005b005b0a2c0a2c0a2c,0xd31006400640d300d30006200620062006200600060006000600060005f005f,0xd360a310a310d350d350a300a300d340d340d3400680d330d3300660d320d31,0xd3d0d3d0a380d3c0d3c0d3b0d3a0d390d390a340a340d380a330d370d370a32,0xd470d460d460d450d440d430d420d410d410d400d400d3f0d3f0a3a0d3e0d3e,0xd500a450d4f0a440d4e0d4e0d4d0d4c0a410d4b0d4a0d490d490d480d480d47,0xd5a0d590d590d580a4c0d570d570d560d550d540d540d530a480d520d520d51,0xd6000a40a560a560d5f0a540a540d5e0a520a520d5d0a500a500d5c0a4e0d5b,0xb20a580d6600af00af00ae00ae0d650d6400aa00aa0d630d6200a70a570d61,0xa5a00bd00bc0d680d670a590a5900b900b800b700b700b700b600b500b400b3,0xa660a650a650a640a640a620a600a600a5f0a5e0a5e0a5d0a5c0a5b0a5b0a5a,0xd730d720d710d710d700d6f0d6e0d6d0d6d0d6c0d6b0d6b0d6a0d690d690a67,0xd7e0d7d0d7d0d7c0d7c0d7b0d7b0d7a0d790d790d780d770d760d750d750d74,0xd8a0d8a0d890d880d870d860d850d850d840d830d820d820d810d800d800d7f,0xd950d940d930d920d920d910d910d900d8f0d8e0d8d0d8d0d8c0d8b0d8b0d8b,0xd9f0d9f0d9f0d9e0d9d0d9c0d9c0d9b0d9a0d990d990d980d980d960d970d96,0xda50da50da50aa20da40da30da30da30da20da20da20da10da10da00da00da0,0xaa60aa60aa60aa601120da80da80da70da70da70aa50aa50aa50da60da60da6,0xda90da90da90da90aa90aa90aa90aa90aa90aa80aa80aa80aa80aa70aa70aa7,0xdad0dad0dad0dad0dac0dac0dac0dab0dab0dab0dab0dab0daa0daa0da90da9,0xdb10db10db00db00db00db00daf0daf0daf0daf0dae0dae0dae0dae0dae0dad,0xab60ab60ab60ab50db40db40db30db30ab20ab20ab20db20db20db20db20db1,0xac00ac00ac00db70abe0abe0abe0abc0abc0abb0db60ab90ab90ab90ab80db5,0xacc0acb0acb0aca0ac90ac80ac80ac70ac60ac50ac50ac40ac20ac20ac20db8,0x13b0ad30ad20ad10ad101380ad001370acf0acf0ace0ace01340acd0acd0acc,0x1490149014801470146014501450144014301420141013f013f013d013d0ad4,0x15801570156015501540153015201510150014f014f014e014d014c014c014b,0x1650ad80164016201620161016101610160015f015e015d015c015b015a0159,0xade0add0add0adc0adc016f0adb0adb0db9016b016b0ada0169016701670ad9,0xdc10ae70dc00dc00ae50dbf0dbf0ae30dbe0dbd0ae10dbc0dbb0ae00dba0adf,0xdc80dc80dc70dc70dc60dc50dc50dc40dc40aec0aeb0dc30dc20ae90ae90dc1,0xdd20dd10dd10dd00dcf0dce0dce0dcd0dcd0dcc0dcc0dcb0dcb0dca0dca0dc9,0xddb0dda0dd90dd90dd90dd80dd80dd70dd60dd50dd50dd40dd40dd30dd30dd3,0xde40de30de20de20de20de10de00de00ddf0ddf0ddf0dde0dde0ddd0ddd0ddc,0xded0dec0deb0deb0dea0de90de90de90de80de70de70de70de60de50de50de4,0xb1b0df20df20df10df10df00df00df00b180def0def0dee0dee0dee0dee0ded,0xb220b220b210df50df50b200df40df40df30df30b1e0b1e0b1e0b1c0b1c0b1c,0xdfb0dfa0dfa0dfa0df90df90df90b250df80df80df70df70df70df60df60b22,0xe040e030e020e020e020e010e010e010e010e000dff0dfe0dfd0dfd0dfd0dfc,0xe0c0e0b0e0a0e0a0e090e090e090e080e080e080e070e060e060e050e040e04,0xe140e140e140e130e120e120e110e100e100e0f0e0f0e0f0e0e0e0d0e0d0e0c,0xe1f0e1f0e1e0e1e0e1d0e1d0e1c0e1c0e1b0e1a0e190e180e170e160e150e15,0xe290e290e280e280e270e260e260e250e250e240e230e220e210e210e210e20,0xb5b0e330e320b590b580e310e300e2f0b550e2e0e2d0e2d0e2c0b520e2b0e2a,0xb6502070e360b640b630b630b620b610b610b600b600e350b5e0e340e340b5c,0x2170216021502140213021202110210020f020e0e39020d0e38020a020a0e37,0xe3d0223022302220e3c02210220021f0e3b021d021c021b0e3a021902190218,0x23102300230022f022e022d022d022c022c022b022a02290b66022702260225,0x23e023d023d023c023b023a023a023902380237023702360235023402330232,0x24d024c024b024a02490249024802470246024502440243024202410240023f,0x259025802570257025602550255025402540253025202510250024f024e024d,0x26402630263026302620262026102610260025f025f025e025d025c025b025a,0xe3f0e400e3f0e3f0b670b670b670e3e0e3e0e3e0e3e02670267026602650264,0xe440b6d0e430e430e430e420e420e420e420e420e410e410e410e410e410e3f,0xb720b720b720e460e460b710e450e450e450b6f0b6f0b6f0b6f0e440e440e44,0xe4b0b780b780e4a0e490e490e480e480e470e470e470e470b730b730b730b73,0xb820e510e500e500e500b7e0e4f0e4f0e4e0e4e0e4d0e4c0e4c0e4b0e4b0e4b,0xe5a0e590e590e580e580e570e570e570b870e560e560e550e540e530e520e52,0xe630e630e620e610e600e5f0e5f0e5e0e5e0b8f0e5d0e5d0e5c0e5c0e5b0e5a,0xe6c0e6b0e6b0e6a0e6a0e690e680e670e670e660e660e650e650b970e640e64,0xe780e770e770e760e750e740e730e730e720e720e710e700e6f0e6e0e6d0e6c,0xe840bb80e830e820e810e800e7f0e7e0e7d0e7d0bb10e7c0e7b0e7a0e790e78,0xe8d0e8c0e8c0bc10bc00bc00e8b0e8a0e8a0e890e890e880e870e860e860e85,0xbcd0bcc0bcc0bcb0bca0bca0bc90bc80bc70bc70bc60bc60e900e8f0e8f0e8e,0xe920e9102df02de0bd00bcf0bcf02db02db02da02d902d902d802d802d70bce,0xe980e970e970bd60e960e950bd40e940e940bd30bd20bd20e9302e402e40bd1,0xea40ea30ea20ea10ea00ea00e9f0bde0e9e0e9d0e9c0e9b0e9a0bd90e990e99,0xeb00eaf0eaf0eae0ead0eac0eab0eaa0be70ea90ea90ea80ea70ea60ea50be2,0xebc0ebc0ebb0ebb0eba0eba0eb90eb90eb80eb70eb60eb50eb40eb30eb20eb1,0xec50ec40ec30ec30ec20ec20ec20ec10ec10ec00ec00bfc0ebf0ebe0ebd0ebd,0xed00ed00ed00ecf0ecf0c070ece0ecd0ecc0ecb0eca0ec90ec80ec70ec70ec6,0xed60ed60ed50c0c0c0c0ed40ed40c0b0c0b0c0b03330ed30ed30c0a0ed20ed1,0xeda0eda0eda0eda0eda0eda033d0ed90ed70ed80ed7033a033a033a033a0338,0x33f033f033e033e033e033e033e033e033e033e033e033e033e033e0eda0eda,0x34403430343034303430342034203400340034103400340034003400340033f,0x34b034a03490349034803480348034803470346034603460345034503440344,0x3540354035403530352035103510350034e034f034e034d034d034d034c034b,0x36003600360035e035e035c035b0edb035a0359035803570357035603550355,0xee20c130c130ee10c120c110c110ee00c100edf0c0e0ede03640edd03620edc,0xc200c1f0c1f0ee90ee80c1c0ee70ee60c1a0c190c190ee50ee40c160ee30ee3,0xef10c2b0ef00c290eef0c280eee0c260c260c250eed0c230eec0c220eeb0eea,0xef30c340c3403940c3303920c320ef20c310c310c300c2f038d0c2e0c2e0c2d,0x3a00c350c35039e039d039c039c039b039a039a039a039903990ef403970397,0xefa0c380c380c370ef90ef80ef80c3603a70ef70ef603a403a40ef503a103a1,0xf030f020f020f010f010f000eff0eff0efe0efd0efd0c3a0c390efc0efb0efb,0xf0d0f0c0f0c0f0b0f0a0f0a0f090f090f080f070f070f060f060f050f040f04,0xf170f160f150f150f140f130f130f130f120f110f110f100f100f0f0f0e0f0d,0xf1f0f1f0f1e0f1d0f1d0f1c0f1c0f1b0f1b0f1a0f1a0f1a0f190f180f180f18,0xf2a0f290f290f280f280f270f260f260f250f240f230f230f220f210f210f20,0xf340f330f330f320f320f310f300f300f300f2f0f2e0f2d0f2d0f2c0f2b0f2a,0xc740c730f3c0f3b0f3a0f3a0f390f390f390f380f370f360f350f340f340f34,0xf410f400f400f400f400c760f3f0f3f0f3e0f3e0f3d0f3d0f3d0c740c740c74,0xf490f490f480f470f470f460f460f460f450f450f440f430f430f420f410f41,0xf510f510f510f500f500f4e0f4f0f4e0f4d0f4c0f4b0f4b0f4a0f4a0f4a0f4a,0xf590f590f580f570f570f570f570f560f560f550f550f550f540f530f520f52,0xf620f620f620f610f600f600f5f0f5e0f5d0f5c0f5c0f5b0f5b0f5b0f5a0f5a,0xc9c0f6b0f6a0f690c990f680f670f670f660f660c970f650f640f640f630f63,0xf74042e0f730f72042c0f710f700c9f0f6f0c9e0c9e0f6e0f6e0c9d0f6d0f6c,0x43a0f7804380437043604360f7704340f76043304330ca104310f750ca0042f,0x448044704470446044504440443044204410440043f043e043d043c043c043b,0x4560455045404530452045204510450044f044e044e044d044c044b044a0449,0x4640463046204620460045f045e045d045c0ca3045b045a04590ca204570457,0x4740473047204710470046f046e046d046c046b046a04690468046704660466,0x47f047e0f79047d047d047c047b047a04790478047804770477047604760475,0xf800f7f0f7f04870f7e0f7d0f7d04850f7c0f7b048304830481048104800f7a,0xf870f870cae0f860f860f850f850f840f840cad0cad0f830f830f820f81048a,0xf8e0f8e0f8e0f8d0f8d0f8c0f8b0f8b0f8b0f8a0f8a0f890f890f880f880f88,0xf940f930f930f930f930f920f920f920f920f910f900f900f900f8f0f8f0f8f,0xf990f990f980f980f980f980f980f970f970f970f970f970f960f950f940f94,0xf9d0cc10cc10cc10cc10cc00f9c0f9c0f9b0f9b0f9b0cbf0cbf0cbf0f9a0f99,0xfa30fa20fa20cc60cc60cc60cc50fa10fa10fa00f9f0f9f0f9e0f9e0f9d0f9d,0xfab0faa0fa90fa80fa80fa70fa70fa70fa60fa50fa50fa40fa40cc80fa30fa3,0xfb40fb40fb30fb20fb10fb00fb00fb00faf0faf0fae0fad0fad0fac0fac0fab,0xfbd0fbc0fbc0fbb0fba0fb90fb80fb70fb70fb60fb60fb60fb50fb50fb50fb4,0xfc70fc60fc60fc60fc50fc40fc40fc30fc30fc20fc10fc10fc00fbf0fbe0fbe,0xfd30fd20fd20fd10fd10fd00fcf0fce0fcd0fcd0fcc0fcb0fca0fc90fc80fc8,0xfdd0fdc0fdc0fdb0fda0fda0fd90fd90fd80fd70fd70fd60fd50fd50fd40fd4,0xd0905050fe50fe40fe30d080d080d070fe20fe20fe10fe00fe00fdf0fde0d04,0x510050f050e050d0fe9050c050b0fe80fe80d0a05080fe70fe60d09]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1024 : ∀ i : Fin 32, refOK localPhase3 refs3 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1056 : ∀ i : Fin 32, refOK localPhase3 refs3 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1088 : ∀ i : Fin 32, refOK localPhase3 refs3 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1120 : ∀ i : Fin 32, refOK localPhase3 refs3 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1152 : ∀ i : Fin 32, refOK localPhase3 refs3 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1184 : ∀ i : Fin 32, refOK localPhase3 refs3 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1216 : ∀ i : Fin 32, refOK localPhase3 refs3 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1248 : ∀ i : Fin 32, refOK localPhase3 refs3 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1280 : ∀ i : Fin 32, refOK localPhase3 refs3 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1312 : ∀ i : Fin 32, refOK localPhase3 refs3 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1344 : ∀ i : Fin 32, refOK localPhase3 refs3 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1376 : ∀ i : Fin 32, refOK localPhase3 refs3 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1408 : ∀ i : Fin 32, refOK localPhase3 refs3 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1440 : ∀ i : Fin 32, refOK localPhase3 refs3 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1472 : ∀ i : Fin 32, refOK localPhase3 refs3 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1504 : ∀ i : Fin 32, refOK localPhase3 refs3 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1536 : ∀ i : Fin 32, refOK localPhase3 refs3 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1568 : ∀ i : Fin 32, refOK localPhase3 refs3 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1600 : ∀ i : Fin 32, refOK localPhase3 refs3 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1632 : ∀ i : Fin 32, refOK localPhase3 refs3 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1664 : ∀ i : Fin 32, refOK localPhase3 refs3 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1696 : ∀ i : Fin 32, refOK localPhase3 refs3 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1728 : ∀ i : Fin 32, refOK localPhase3 refs3 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1760 : ∀ i : Fin 32, refOK localPhase3 refs3 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1792 : ∀ i : Fin 32, refOK localPhase3 refs3 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1824 : ∀ i : Fin 32, refOK localPhase3 refs3 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1856 : ∀ i : Fin 32, refOK localPhase3 refs3 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1888 : ∀ i : Fin 32, refOK localPhase3 refs3 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1920 : ∀ i : Fin 32, refOK localPhase3 refs3 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1952 : ∀ i : Fin 32, refOK localPhase3 refs3 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1984 : ∀ i : Fin 32, refOK localPhase3 refs3 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_2016 : ∀ i : Fin 32, refOK localPhase3 refs3 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 2048) : refOK localPhase3 refs3 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked3_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked3_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked3_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked3_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked3_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked3_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked3_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked3_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked3_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked3_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked3_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked3_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked3_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked3_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked3_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked3_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked3_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked3_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked3_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked3_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked3_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked3_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked3_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked3_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked3_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked3_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked3_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked3_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked3_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked3_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked3_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked3_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨366,73,576,64⟩
def refs4 : Array ℕ := #[0x51c0fee0fed05190fec051705170feb0515051405140fea0512051205110216,0xff90ff80ff80ff70ff70ff60ff50ff50ff40ff305220ff20ff10ff00fef0207,0x100410041003100310021001100110000fff0ffe0ffd052f0e310ffc0ffb0ffa,0x1012101210111010100f100e100e100d100c100b100a10091008100710061005,0x101d101d101c101c101b101a1019101810181017101710161015101510141013,0x102710251026102510241023102310221022102110201020101f101e101e0554,0x566102b056505650565102a102a056310291029056105611028102810271027,0x56c056c056b056b056b056b056b056b05690569056905690569056705660566,0x56f056f056f056f056f056f056e056e056e056d056d056d056d056c056c056c,0x5730573102c057005700570057005700570057005700570056f056f0570056f,0x1031103110311030102f102f102f102f0576102d102e102d102d057305730573,0x1039103810381037103710371037103610361035103510341033103310331032,0x1043104310431042104210411040103f103e103e103e103d103d103c103b103a,0x104e104d104d104c104b104a104a104910491048104810471046104610451044,0x105a10591058105810571057105610551054105310531052105210511050104f,0x1067106610661065106410631063106210611060105f105e105d105c105c105b,0x107305ba1072107210711070106f106e106d106c106b106a106a106910691068,0x5c805c8107905c505c505c405c4107805c105c005c01077107605bd10751074,0x107b05cf05ce05ce05cd107a107a05cb05ca0161016101610160015f015f05c9,0x108610851085108410841083108210811080107f107f107e107d107c107c107b,0x10931092109110911090108f108e108d108d108c108b108b108a108910881087,0x109c109b109b109a109a10991099109810971097109610961095109410941093,0x10a510a510a410a310a210a210a110a110a010a0109f109f109e109d109d109d,0xa900a900a8d0a8d0a8d10ab10ab10aa10aa10a910a810a810a710a610a610a6,0xa9a0a9a0a990a990a980a970a970a950a950a940a930a930a930a910a9110ac,0xaa10aa10aa00aa00a9f0a9e0a9e0a9e0a9d0a9d0a9c0a9c0a9c0a9b0a9b0a9b,0x11101110111011001100aa50aa40aa40aa40aa30aa30aa30aa30aa20aa20aa1,0xaa80aa80aa80aa70aa70aa70aa70aa60aa60aa60aa60aa60112011201120111,0x10ad10ad10ad10ad0aab0aab0aab0aaa0aaa0aaa0aaa0aaa0aa90aa90aa80aa8,0x10b110b110b010b00aaf0aaf10af10af0aae10af10ae10ae10ae10ae10ae10ad,0xab70ab70ab710b410b410b410b30ab40ab30ab30ab310b210b210b210b210b1,0x10b810b910b80abf10b710b710b70abd0abd10b610b601220aba0aba10b510b5,0x60a06080608060710bd0606060610bc060410bb10bb012b0ac310ba10ba0129,0x613061306120611061106100610060f060e10be060d060d060c060b060b060a,0x62206210620061f061e061d061d10bf061b061b061906180617061606150614,0x630063010c2062e062d062c062b062a10c106280627062610c0062406240623,0x63a10c306390638063700b700b700b700b600b5063606350634063306320631,0x10c9064710c8064510c70644064310c606420640064010c5063e063c063c10c4,0x10d210d110d010d010cf10ce10ce064e10cd10cc064c10cb064b10ca10ca0649,0x10de10dd10dc10dc10db10da10da10d910d910d810d710d610d510d410d310d2,0x10e710e610e610e510e510e410e410e310e310e210e210e110e110e010e010df,0x10f010f010ef10ee10ee10ed10ec10eb10eb10ea10ea10e910e910e810e810e8,0x10f710f710f610f610f610f510f410f410f310f310f310f210f210f110f110f1,0x11001100110010ff10fe10fe10fe10fd10fc10fc10fb10fa10f910f910f910f8,0x690110811071106110611061106110511051104110311031103110211021101,0x110b110b110b110a110a110a1109110911090693069306910691069106900690,0x11121112111211111111111011101110110f110f110f110e110e110d110c110c,0x111c111b111b111a111a11191119111811181117111611151115111411141113,0x112411231123112211211120111f111e111e111e111d111d111d111c111c111c,0x112d112d112c112b112a112a1129112811281127112711271126112511251124,0x113611351134113411331133113211321131113111301130112f112f112e112e,0x113f113f113e113e113d113c113c113b113b113a113a11391138113811381137,0x114a114a11491149114811471147114611451145114411441143114211411140,0x115406dd06dd115306db1152115106d806d811501150114f114e114d114c114b,0x6ec06eb06eb06ea06e906e806e706e606e506e406e406e306e2115506e006df,0x115906f906f906f8115806f706f606f5115706f306f206f1115606ef06ee06ed,0x707070607060705070407030703070207020701070006ff115a06fd06fc06fb,0x715071407130712071107100710070f070e070d070d070c070b070a07090708,0x72407230722072107200720071f071e071d071c071b071a0719071807170716,0x7310730072f072e072d072c072b072a072a0729072807270726072507250724,0x73b073a073a073a073907390738073807370736073607350734073307330732,0x744074407440743074207420742074107400740073f073e073d073c073c073c,0x115d115d115c115c115c115b115b115b115b115b074607450745074607450744,0x1162116211611161116111601160116011601160115f115f115f115e115d115d,0x1167116711671166116611661165116411641164116411631163116311631162,0x1170116f116e116e116d116d116c116b116b116b116a11691169116811681168,0x117b117a11791178117811771177117611761175117411741173117211711170,0x118611861185118411831182118111801180117f117e117e117d117d117c117b,0x119111901190118f118e118d118c118b118b118a118911881188118811871187,0x119e119d119c119b119a119a1199119811971196119511951194119311921191,0x11ab11aa11aa11a911a811a711a611a511a411a311a311a211a111a011a0119f,0x11b711b611b611b511b411b411b311b211b211b111b011af11ae11ad11ad11ac,0x11c311c211c211c111c011bf11be11bd11bc11bc11bb07aa07a911ba11b911b8,0x11c811c707b907b811c611c511c507b507b507b407b207b207b307b307b311c4,0x11d611d511d411d311d211d111d011cf11cf11ce11cd11cd11cc11cb11ca11c9,0x11e411e311e211e111e011e011df11de11dd11dc11db11da11d911d811d711d7,0x11f111f011ef11ef11ee11ed11ed11ec11eb11ea11ea11e911e811e711e611e5,0x11ff11ff11fe11fd11fc11fc11fb11fa11f911f811f711f611f511f411f311f2,0x120b120a12091208120712061206120512051204120312031202120112001200,0x121512151214121312121212121112101210120f120e120e120d120d120d120c,0x121e121e121d121c121c121b121a121a121a1219121912181217121712161215,0x12231223122312231223122312231222122012211220121f121f121f121f0811,0x816081608160815081508160815081508150815081508150815081512231223,0x81b081a081a081a081a08190819081808180818081708170817081708170816,0x82208210821082108200820081f081f081e081d081d081d081c081c081b081b,0x82b082c082b082a082908280828082708260826082508240824082408230822,0x839083808380837083608350834083308330832083108300830082f082e082d,0x122608440844122508420841084112240840083f083f083e083d083c083b083a,0x853122f122f122e122d084f122c122b084c122a122a12291228084812271227,0x123a1239086012381237123712361235085b1234085912331232123212311230,0x86f12401240086d123f086b086b0869123e0868123d123c086608640864123b,0x3a00c350c35039e039d039c039c039b039a039a039a08710871039808700870,0x124412430c38124212410ef80ef80c3603a70ef70ef603a403a40ef503a103a1,0x1250124f124f124e124e124d124c124c124b124a124912481247124612451245,0x125b125a125a1259125812581257125712561255125512541254125312521251,0x126712661265126412631262126212611260125f125e125d125d125c125c125b,0x12721272127112701270126f126e126d126d126c126b126b126a126912681268,0x127f127e127d127c127c127b127a127a12791278127712761275127412741273,0x1289128812881287128712871286128512841283128212811281128112801280,0x1292129212911290128f128f128f128e128d128d128d128c128b128b128a128a,0x129a129a129a1299129912971298129712961295129512941294129412931293,0x12a212a212a112a0129f129f129f129f129e129e129e129d129c129c129b129a,0x12aa12aa12aa12a912a912a912a812a712a612a512a512a412a312a312a312a3,0x12b212b212b112b012b012b012b012af12af12ae12ae12ae12ad12ad12ac12ab,0x12bb12bb12bb12ba12b912b812b712b612b612b512b512b412b412b412b312b3,0x12c512c512c412c312c212c212c112c112c012c012bf12bf12be12bd12bc12bc,0x12cf12ce12ce12cd12cc12cc12cb12cb12ca12c912c912c812c812c712c712c6,0x90912d909070906090512d812d7090312d612d512d412d312d212d112d012cf,0x91709160916091509140913091209110910090f090e090d090c090b090b090a,0x9260925092409230922092209210920091f091e091d091c091b091a09190918,0x933093209310930092f092e092e092d092c092b092b092a0929092809270927,0x94209400940093f093e093d093b093b12da0939093909380937093609350934,0x94d12e112e1094b12e0094a094a12df094812de12dd094512dc0944094412db,0x12ec12eb12ea12e912e912e812e712e612e612e512e412e4094f12e312e212e2,0x12f512f512f412f412f412f312f212f112f012ef12ef12ee12ee12ed12ed12ec,0x12fc12fc12fc12fb12fb12fa12fa12fa12fa12f912f812f712f712f612f612f6,0x130513041303130213021301130113011301130013001300130012ff12fe12fd,0x130c130c130b130a130a13091309130813071307130713071307130613051305,0x13131313131313121312131113101310130f130f130f130f130e130e130d130c,0x1319131913191318131813181318131713171316131513151314131413141313,0x132113211321132013201320131f131f131e131e131d131c131c131b131a131a,0x132b132a13291328132713261326132613251325132513241324132413231322,0x13351335133413331332133113311330132f132e132e132e132d132d132c132b,0x133f133e133d133d133c133b133b133a133a1339133813381337133713361336,0x134a134913481347134713461346134513441344134413431342134213411340,0x13551354135313521351135113501350134f134e134e134d134c134c134b134b,0x136009d1135f135e135d135c135c135b135a135a135913581358135713571356,0x216021609dc09db09da1365136509d809d713641364136309d4136213611360]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1024 : ∀ i : Fin 32, refOK localPhase4 refs4 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1056 : ∀ i : Fin 32, refOK localPhase4 refs4 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1088 : ∀ i : Fin 32, refOK localPhase4 refs4 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1120 : ∀ i : Fin 32, refOK localPhase4 refs4 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1152 : ∀ i : Fin 32, refOK localPhase4 refs4 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1184 : ∀ i : Fin 32, refOK localPhase4 refs4 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1216 : ∀ i : Fin 32, refOK localPhase4 refs4 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1248 : ∀ i : Fin 32, refOK localPhase4 refs4 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1280 : ∀ i : Fin 32, refOK localPhase4 refs4 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1312 : ∀ i : Fin 32, refOK localPhase4 refs4 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1344 : ∀ i : Fin 32, refOK localPhase4 refs4 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1376 : ∀ i : Fin 32, refOK localPhase4 refs4 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1408 : ∀ i : Fin 32, refOK localPhase4 refs4 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1440 : ∀ i : Fin 32, refOK localPhase4 refs4 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1472 : ∀ i : Fin 32, refOK localPhase4 refs4 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1504 : ∀ i : Fin 32, refOK localPhase4 refs4 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1536 : ∀ i : Fin 32, refOK localPhase4 refs4 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1568 : ∀ i : Fin 32, refOK localPhase4 refs4 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1600 : ∀ i : Fin 32, refOK localPhase4 refs4 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1632 : ∀ i : Fin 32, refOK localPhase4 refs4 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1664 : ∀ i : Fin 32, refOK localPhase4 refs4 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1696 : ∀ i : Fin 32, refOK localPhase4 refs4 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1728 : ∀ i : Fin 32, refOK localPhase4 refs4 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1760 : ∀ i : Fin 32, refOK localPhase4 refs4 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1792 : ∀ i : Fin 32, refOK localPhase4 refs4 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1824 : ∀ i : Fin 32, refOK localPhase4 refs4 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1856 : ∀ i : Fin 32, refOK localPhase4 refs4 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1888 : ∀ i : Fin 32, refOK localPhase4 refs4 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1920 : ∀ i : Fin 32, refOK localPhase4 refs4 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1952 : ∀ i : Fin 32, refOK localPhase4 refs4 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1984 : ∀ i : Fin 32, refOK localPhase4 refs4 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_2016 : ∀ i : Fin 32, refOK localPhase4 refs4 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 2048) : refOK localPhase4 refs4 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked4_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked4_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked4_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked4_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked4_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked4_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked4_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked4_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked4_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked4_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked4_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked4_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked4_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked4_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked4_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked4_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked4_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked4_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked4_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked4_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked4_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked4_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked4_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked4_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked4_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked4_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked4_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked4_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked4_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked4_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked4_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked4_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hlin : ((2/5:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((151/200:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : φ ≤ ((366:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((576:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0_p hL1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase0 localHeights0
        979956 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
    · have hR1_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0_p hR1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase1 localHeights1
        979956 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
  · have hR0_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((576:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((402:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2_p hL1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase2 localHeights2
          979956 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
      · have hR2_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2_p hL1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase3 localHeights3
          979956 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
    · have hR1_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR0_p hR1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase4 localHeights4
        979956 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
