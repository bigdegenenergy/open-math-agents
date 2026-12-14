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
  | 0 => #[0x3f3300,0x403300,0xf000f403301,0x1b001b403302,0x40003f413303,0x470046413404,0x4e004d413405,0x640063423306,0x640063423406,0x6b0069423407,0x7d007b433408,0x840081433409,0x8a008843340a,0x93009144340a,0x9a009744340b,0xa900a545340c,0xaf00ab45340d,0xb600b145340e,0xbd00b846340e,0xc300be46340f,0xd000ca473410,0xd600d0473411,0xe300dc483512,0xe900e1483413,0xef00e7493513,0xf500ec493514,0x10100f74a3515,0x10700fc4a3516,0x11201074b3517,0x119010c4b3518,0x11d01114c3518,0x12401164c3519,0x12e011f4d351a,0x13501254d351b,0x13901294e351b,0x13f012e4e351c,0x14a01374f351d,0x150013c4f351e,0x154014050351e,0x15a014450351f,0x164014d513520,0x165014e513620,0x16b0153513621,0x16f0156523621,0x175015b523622,0x178015f533622,0x17f0163533623,0x188016b543624,0x1920173553625,0x1980178553626,0x19c017b563626,0x1a2017f563627,0x1a50182573627,0x1ab0186573628,0x1b5018e583629,0x1be019559362a,0x1c4019959362b,0x1c7019b5a362b,0x1ce019f5a362c,0x1d101a25b362c,0x1d701a65b362d,0x1d801a85b372d,0x1db01aa5c372d,0x1e101ae5c372e]
  | 1 => #[0x1e401b15d372e,0x1ea01b55d372f,0x1ed01b75e372f,0x1f301bb5e3730,0x1f601bd5f3730,0x1fc01c15f3731,0x20501c6603732,0x20e01cc613733,0x21501cf613734,0x21701d1623734,0x22001d6633735,0x22901db643736,0x22f01de643737,0x23301e3653837,0x23901e6653838,0x23801e3653738,0x23c01e7663838,0x24201ea663839,0x24401ec673839,0x24b01ee67383a,0x24d01f068383a,0x25301f368383b,0x25601f469383b,0x25c01f669383c,0x25e01f86a383c,0x26501fa6a383d,0x26701fb6b383d,0x26d01fd6b383e,0x26f02016b393e,0x27102026c393e,0x27702046c393f,0x27502036b393f,0x27002046b3a3e,0x26e02036a3a3e,0x26802016a3a3d,0x26501ff693a3d,0x25f01fd693a3c,0x25d01fb683a3c,0x25601f9683a3b,0x25401f7673a3b,0x24e01f5673a3a,0x24b01f3663a3a,0x24501f0663a39,0x24201ee653a39,0x23a01ea643a38,0x23101e5633a37,0x22801df623a36,0x22101dc623a35,0x21f01da613a35,0x22001dc613b35,0x21601d4603a34,0x21701d7603b34,0x20e01d15f3b33,0x20501cb5e3b32,0x1fb01c45d3b31,0x1f201be5c3b30,0x1e901b75b3b2f,0x1e201b35b3b2e,0x1e001b15a3b2e,0x1d901ac5a3b2d,0x1d601aa593b2d,0x1d001a5593b2c,0x1cd01a3583b2c,0x1c6019e583b2b]
  | 2 => #[0x1c3019c573b2b,0x1bd0197573b2a,0x1b30190563b29,0x1aa0188553b28,0x1a00180543b27,0x199017b543b26,0x1960178533b26,0x1900173533b25,0x186016b523b24,0x17f0166523b23,0x17c0163513b23,0x175015e513b22,0x172015a503b22,0x16b0155503b21,0x161014c4f3b20,0x15a01474f3b1f,0x15601434e3b1f,0x150013e4e3b1e,0x14c013a4d3b1e,0x14501344d3b1d,0x13f012f4d3b1c,0x13401254c3b1b,0x12a011c4b3c1a,0x12301164b3b19,0x11e01114a3b19,0x118010c4a3c18,0x10c0102493c17,0x10500fb493b16,0x10600fc493c16,0xfa00f1483c15,0xf300eb483c14,0xe700e0473c13,0xe000d9473c12,0xd300cd463c11,0xcd00c7463c10,0xbf00ba453c0f,0xb800b4453c0e,0xb100ad443c0e,0xaa00a6443c0d,0xa300a0443c0c,0x940091433c0b,0x8c008a433c0a,0x850083433c09,0x7b0079423c09,0x740072423c08,0x6c006b423c07,0x650064423c06,0x570056413c06,0x4f004f413c05,0x480047413c04,0x400040413c03,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3f3c01,0x3f3c02,0x3e3c03,0x3e3c04,0x3e3c05,0x3e3c06,0x3d3c07,0x3d3c08]
  | 3 => #[0x2100203d3c09,0x3700353d3c0a,0x4700453d3c0b,0x42003f3c3c0c,0x51004e3c3c0d,0x5f005b3c3c0e,0x6c00673c3c0f,0x7700723c3c10,0x83007d3c3c11,0x8d00873c3c12,0x9800913c3c13,0xa2009a3c3c14,0xac00a33c3c15,0xb500ac3c3c16,0xbf00b53c3c17,0xc800bd3c3c18,0xd100c63c3c19,0xe100d43d3c1a,0xe900dc3d3c1b,0xf200e43d3c1c,0xfa00eb3d3c1d,0x10300f23d3c1e,0x10b00fa3d3c1f,0x11100ff3e3c1f,0x11901063e3c20,0x121010d3e3c21,0x12901143e3c22,0x13601203f3c23,0x13e01263f3c24,0x146012d3f3c25,0x1520138403c26,0x15a013e403c27,0x1660148413c28,0x16d014e413c29,0x1780158423c2a,0x180015e423c2b,0x18b0167433c2c,0x193016c433c2d,0x1960170443c2d,0x19e0175443c2e,0x1a10178453c2e,0x1a8017e453c2f,0x1b00183453c30,0x1b30186463c30,0x1ba018b463c31,0x1be018e473c31,0x1c50193473c32,0x1cf019b483c33,0x1da01a3493c34,0x1e101a8493c35,0x1e401aa4a3c35,0x1eb01af4a3c36,0x1ee01b24b3c36,0x1f101b44c3c36,0x1f801b94c3c37,0x20201bf4d3c38,0x20c01c64e3c39,0x20f01c84f3c39,0x21601cd4f3c3a,0x21801cf503c3a,0x22001d3503c3b,0x22201d5513c3b,0x22501d7523c3b,0x22c01db523c3c]
  | 4 => #[0x22e01dd533c3c,0x23801e2543c3d,0x23a01e4553c3d,0x23d01e6563c3d,0x24401ea563c3e,0x24601ec573c3e,0x24801ed583c3e,0x24b01ef593c3e,0x25201f2593c3f,0x25401f45a3c3f,0x25601f65b3c3f,0x25901f75c3c3f,0x25b01f95d3c3f,0x25d01fb5e3c3f,0x25c01f75e3b3f,0x25f01fc5f3c3f,0x25e01f95f3b3f,0x25b01fb603c3e,0x25901f8603b3e,0x25c01f9613b3e,0x25501f6613b3d,0x24e01f3613b3c,0x25101f5623b3c,0x24a01f2623b3b,0x24301ef623b3a,0x23d01ec623b39,0x23601e9623b38,0x22f01e5623b37,0x22901e2623b36,0x22201de623b35,0x21901d9613b34,0x21301d5613b33,0x20d01d1613b32,0x20a01cf603b32,0x20301cb603b31,0x20201c9603a31,0x1fd01c7603b30,0x1f301bf5f3a2f,0x1ed01bb5f3a2e,0x1e301b55e3a2d,0x1dd01b15e3a2c,0x1d401aa5d3a2b,0x1ce01a65d3a2a,0x1c5019f5c3a29,0x1bb01985b3a28,0x1b501935b3a27,0x1ac018c5a3a26,0x1a601885a3a25,0x1a30185593a25,0x19c0180593a24,0x1930178583a23,0x18d0174583a22,0x183016c573a21,0x17a0164563a20,0x174015f563a1f,0x16a0157553a1e,0x160014e543a1d,0x1560146533a1c,0x150014053391b,0x1500141533a1b,0x1460138523a1a,0x1400132523919,0x13c012e513919,0x1360129513918]
  | 5 => #[0x1310125503918,0x12c0120503917,0x126011b503916,0x12101174f3916,0x11b01114f3915,0x11101084e3914,0x10600fe4d3913,0x10000f94d3912,0xfb00f44c3912,0xf500ee4c3911,0xef00e94b3911,0xea00e44b3910,0xde00d94a390f,0xd800d44a390e,0xcc00c849390d,0xc000bc48390c,0xba00b748390b,0xad00ab47390a,0xa500a346390a,0x9f009d463909,0x9a0098463908,0x91008f453908,0x8b008a453907,0x7c007b443806,0x7c007b443906,0x6b006a433905,0x650065433804,0x580057423804,0x520052423803,0x3a003a413802,0x380038413801,0xf000f403801,0x403800,0x3f3800,0x3e3801,0x3d3801,0x3d3802,0x3c3803,0x3b3804,0x3b3805,0x3a3805,0x3a3806,0x393807,0x393808,0x383808,0x383809,0x37380a,0x37370b,0x36380c,0x35370d,0x34370e,0x34370f,0x333710,0x333711,0x323712,0x20001313713,0x70005313714,0x70005303714,0xd0008303715,0x11000c2f3716,0x16000f2f3717,0x16000f2e3717,0x1a00122e3718,0x1f00152e3719]
  | 6 => #[0x2300182d371a,0x4400382d371b,0x4a003d2c371c,0x5f00512c361d,0x6400552b361e,0x7700672b361f,0x7c006b2a3620,0x8c007b2a3621,0x9b00882a3622,0x91007f293622,0xa0008c293623,0xae0099293624,0xbb00a5293625,0xb3009d283625,0xc000a8283626,0xcd00b4283627,0xd200b7273628,0xde00c2273629,0xe900cc27362a,0xe700ca27352a,0xf300d427352b,0xfe00dd27352c,0x10900e627352d,0x10300e126352d,0x10d00ea26352e,0x11800f226352f,0x12200fb263530,0x12d0103263531,0x137010b263532,0x1410113263533,0x1440115273433,0x14f011f273534,0x1570124273435,0x160012c273436,0x16e0137283437,0x177013d283438,0x1800144283439,0x1850148293439,0x18e014e29343a,0x18c014b29333a,0x19201522a343a,0x19a01582a343b,0x19801552a333b,0x19c01582b333b,0x1a5015e2b333c,0x1a901622c333c,0x1b101672c333d,0x1b5016a2d333d,0x1c101732e333e,0x1c201732f323e,0x1c501762f333e,0x1c6017630323e,0x1ce017b30323f,0x1d2017e31323f,0x1d5018032323f,0x1d8018333323f,0x1dc018634323f,0x1df018935323f,0x1e0018836313f,0x1e4018b37313f,0x1e7018d38313f,0x1ea019039313f,0x1e2018c39313e,0x1e6018e3a313e]
  | 7 => #[0x1e901913b313e,0x1ea01903c303e,0x1ec01933c313e,0x1e4018f3c313d,0x1e6018e3d303d,0x1e901913e303d,0x1e1018d3e303c,0x1e5018f3f303c,0x1e8019240303c,0x1e0018e40303b,0x1e3019041303b,0x1df018f42303a,0x1e0018e432f3a,0x1d9018a432f39,0x1d40188442f38,0x1d00187452f37,0x1cc0185462f36,0x1c50181462f35,0x1c80183472f35,0x1c1017f472f34,0x1bf017c472e34,0x1bc017b482e33,0x1b50177482e32,0x1ae0173482e31,0x1b10175492e31,0x1aa0171492e30,0x1a3016d492e2f,0x1a601704a2e2f,0x1a0016c4a2e2e,0x19801654a2d2d,0x19101614a2d2c,0x18e015f4b2d2b,0x187015b4b2d2a,0x18001564b2d29,0x17a01524b2d28,0x173014d4b2d27,0x16d01494b2d26,0x16601444b2d25,0x16501434b2c25,0x15f013e4b2c24,0x15801394b2c23,0x15201354b2c22,0x14b01304b2c21,0x145012b4b2c20,0x13f01264b2c1f,0x13801224b2c1e,0x132011d4b2c1d,0x12c01184b2c1c,0x12b01174b2b1c,0x120010d4a2b1b,0x11a01084a2b1a,0x11401044a2b19,0x10e00ff4a2b18,0x10200f5492b17,0xfc00f0492b16,0xf600eb492b15,0xf000e5492b14,0xe500db482b13,0xde00d6482b12,0xde00d5482a12,0xd800d0482a11,0xcc00c5472a10,0xc600bf472a0f,0xc000ba472a0e]
  | 8 => #[0xb900b3462a0e,0xb300ae462a0d,0xad00a9462a0c,0x9f009c452a0b,0x9a0096452a0a,0x99009645290a,0x8b0088442a09,0x850083442a08,0x7f007d442907,0x740073432907,0x6f006d432906,0x690068432905,0x560056422904,0x510051422903,0x3f003f412903,0x390039412902,0x380038412901,0xf000e402901,0x402900,0x3f2900,0x3f2800,0x3e2800,0x3e2801,0x3d2802,0x3d2803,0x3c2804,0x3b2804,0x3b2805,0x3b2806,0x3a2807,0x392807,0x392708,0x392808,0x382809,0x37270a,0x37270b,0x36270c,0x35270d,0x35270e,0x34270f,0x33270f,0x332710,0x322711,0x312712,0x312612,0x302613,0x302614,0x2f2615,0x2e2616,0x2e2617,0x2d2617,0x2c2618,0x2c2619,0x2b261a,0x2b251a,0x2a251b,0x2a251c,0x29251c,0x29251d,0x28251e,0x27251f,0x272520,0x262520,0x262521]
  | 9 => #[0x252421,0x252522,0x2f001c252523,0x242423,0x31001d242424,0x232424,0x3b0024232425,0x150007222425,0x44002c222426,0x4c0032212427,0x650048212428,0x540039202428,0x6b004d202429,0x7200521f242a,0x6d004d1f232a,0x80005e1f232b,0x7400521e232b,0x8600621e232c,0x7a00571d232c,0x8c00671d232d,0x92006b1c232e,0xa200791c232f,0x9800701b232f,0xa400781b2230,0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xaf0080192232,0xbd008c192233,0xb50084182233,0xc3008f182234,0xbb0088172234,0xc4008e172135,0xca0092162136,0xd7009c162137,0xd00095152137,0xdd009f152138,0xd60099142138,0xe300a3142139,0xde009e142039,0xd70097132039,0xe400a113203a,0xf000aa13203b,0xe900a412203b,0xf600ad12203c,0xf100a8121f3c,0xea00a2111f3c,0xf700ab111f3d,0xf000a6101f3d,0xfc00ae101f3e,0xf700a9101e3e,0xfe00ae111e3e,0x10900b6111e3f,0x10a00b5121d3f,0x11000ba131d3f,0x11600bf141d3f,0x11100b9141c3f,0x11700be151c3f,0x10c00b7151c3e,0x11200bb161c3e,0x11300ba171b3e,0x11900bf181b3e,0x10e00b8181b3d,0x11400bd191b3d]
  | 10 => #[0x10a00b6191b3c,0x10f00bb1a1b3c,0x11100ba1b1a3c,0x10600b31b1a3b,0x10c00b81c1a3b,0x11200bd1d1a3b,0x10800b71d1a3a,0x10e00bb1e1a3a,0x10400b51e1a39,0x10a00ba1f1a39,0x10b00b9201939,0x10100b3201938,0x10700b7211938,0xfe00b1211937,0x10400b6221937,0xfa00b0221936,0x10000b5231936,0xfc00b4241935,0xf500ad251834,0xfb00b2261834,0xf200ac261833,0xf800b1271833,0xee00ab271832,0xeb00aa281831,0xf200b0291831,0xe800a9291830,0xe200a42a172f,0xe800a92b172f,0xdf00a32b172e,0xe600a92c172e,0xdc00a22c172d,0xe300a82d172d,0xda00a22d172c,0xd6009d2d162c,0xd800a22e172b,0xd2009d2f162a,0xd0009d301629,0xc70096301628,0xce009d311628,0xc50096311627,0xc40097321626,0xb7008c321525,0xbf0093331525,0xb6008c331524,0xb5008d341523,0xb4008e351522,0xab0087351521,0xab0088361520,0xa1008136151f,0xa8008637141f,0x9f007f37141e,0x95007837141d,0x96007a38141c,0x96007c39141b,0x8d007539141a,0x8f00773a1419,0x8600703a1418,0x7c00683a1417,0x7a00653a1317,0x8500703b1317,0x7c00693b1316,0x7300613b1315,0x7600663c1314,0x6d005e3c1313]
  | 11 => #[0x6300553c1312,0x6100533c1212,0x68005b3d1311,0x5c00513d1210,0x5200483d120f,0x5900503e120e,0x5000483e120d,0x46003f3e120c,0x3a00343e120b,0x2d00283e120a,0x2b00263e110a,0x3c00373f1109,0x31002d3f1108,0x2500223f1107,0x1300113f1106,0x3f1105,0x3f1104,0x3f1103,0x3f1102,0x3f1002,0x3f1001,0x3f1000,0x3f0f02,0x3f1003,0x3f0f04,0x3f0f05,0x3e0f06,0x3e0f07,0x3e0f08,0x13000f3e0f09,0x2800223e0f0a,0x3d0e0a,0x3d0e0b,0x2100193d0e0c,0x3200293d0e0d,0x2000173c0e0e,0x3300283c0e0f,0x2400193b0e10,0x3600293b0e11,0x4500363b0e12,0x4100323b0d12,0x3800283a0d13,0x4600343a0d14,0x3f002c390d15,0x4d0037390d16,0x590041390d17,0x41002b380c17,0x54003c380d18,0x600045380d19,0x4a0030370c19,0x57003a370c1a,0x530035360c1b,0x60003f360c1c,0x4f0031350c1c,0x5c003b350c1d,0x690043350c1e,0x590037340c1e,0x5f0039340b1f,0x5d0035330b20,0x69003e330b21,0x5a0032320b21,0x67003b320b22,0x650038310b23,0x640035300b24]
  | 12 => #[0x70003e300b25,0x58002a2f0a25,0x6600332f0a26,0x6500302e0a27,0x64002f2d0a28,0x7100362d0a29,0x63002d2c0a29,0x64002b2c092a,0x62002b2b0a2a,0x7000332b0a2b,0x53001f2a092b,0x6300282a092c,0x62002629092d,0x62002528092e,0x62002427092f,0x3b000e26082f,0x4f0017260830,0x5f001f260831,0x4f0016250831,0x3a000d240831,0x4f0016240832,0x4f0015230833,0x300008230733,0x3a000c220833,0x500015220834,0x210734,0x2f0007210735,0x200735,0x2f0007200736,0x1f0736,0x3000071f0737,0x1e0737,0x1d0637,0x1d0638,0x1c0638,0x1c0639,0x1b0639,0x1b063a,0x1a063a,0x19063b,0x19053b,0x18053b,0x18053c,0x17053c,0x16053c,0x16043c,0x16043d,0x15043d,0x14043e,0x13043e,0x12033e,0x12033f,0x11033f,0x11023f,0x10023f,0x10013f,0x10013e,0x10003e,0x10003d,0x11003d,0x11003c,0x12003c,0x12003b,0x13003b]
  | 13 => #[0x13003a,0x140039,0x140038,0x150038,0x150037,0x160036,0x160035,0x170035,0x170034,0x180034,0x180033,0x190032,0x190031,0x1a0031,0x1a0030,0x1b0030,0x1b002f,0x1c002e,0x1c002d,0x1d002d,0x1d002c,0x1e002c,0x1e002b,0x1f002a,0x1f0029,0x200029,0x200028,0x210027,0x220026,0x230025,0x230024,0x240024,0x240023,0x250022,0x250021,0x260021,0x270020,0x27001f,0x28001e,0x29001e,0x29001d,0x29001c,0x2a011c,0x2b011b,0x2b001a,0x2b011a,0x2c0119,0x2d0119,0x2d0118,0x2d0117,0x2e0117,0x2f0116,0x2f0115,0x300215,0x300214,0x310214,0x310213,0x320212,0x330211,0x330210,0x340210,0x34030f,0x35030e,0x35020d]
  | 14 => #[0x36030d,0x36030c,0x37030c,0x37030b,0x38030a,0x390309,0x390308,0x3a0408,0x3a0407,0x3b0406,0x3b0405,0x3c0404,0x3d0403,0x3d0402,0x3e0401,0x3f0400,0x3f0500,0x400500,0xa000a400501,0x380038410502,0x390038410503,0x4f004f420504,0x50004f420604,0x53004f420605,0x57004f420606,0x640061430606,0x680061430607,0x6b0061430608,0x770070440608,0x7a0070440609,0x7e007044060a,0x8b007d45060b,0x8e007d45060c,0x90007d45070c,0x94007d45070d,0xa0008946070e,0xa4008946070f,0xa70089460710,0xab0089460711,0xb30094470711,0xb60094470712,0xb90094470812,0xbd0094470813,0xbe0094470714,0xc10094470814,0xc50094470815,0xcf009e480816,0xd3009e480817,0xd7009e480818,0xdb009e480819,0xde009e480919,0xe2009e48091a,0xe7009e48091b,0xec00a849091b,0xeb009e48091c,0xf500a849091d,0xf900a849091e,0x10000a8490a1f,0x10500a8490a20,0x10100a8490920,0x10900a8490a21,0x10e00a8490a22,0x11200a8490a23,0x10d009e480a23]
  | 15 => #[0x11600a8490a24,0x116009e480a25,0x11a009e480b25,0x11f009e480b26,0x124009e480b27,0x128009e480b28,0x12d009e480b29,0x1290097470b29,0x12d0097470b2a,0x1320097470b2b,0x13700a4470c2b,0x13b00a4470c2c,0x14000a4470c2d,0x13c00a4460c2d,0x14100a4460c2e,0x14600a4460c2f,0x14200a4450c2f,0x14c00af450d30,0x14c00a4450c31,0x14d00af440d31,0x15200af440d32,0x15300af430d33,0x15800af430d34,0x15a00ba420e34,0x15f00ba420e35,0x16100ba410e36,0x16600ba410e37,0x16300ba400e37,0x16800ba400e38,0x16400b93f0e38,0x16900c43f0f38,0x16b00c43e0f39,0x16c00c33d0f3a,0x16800c23c0f3a,0x16e00c33c0f3b,0x17300cd3c103b,0x16f00cc3b103b,0x16a00c23b0f3b,0x17100cb3a103c,0x16d00ca39103c,0x17300cb39103d,0x16f00ca38103d,0x17100d237113d,0x17700d337113e,0x17300d236113e,0x16f00d035113e,0x16b00cf34113e,0x17100d034113f,0x16d00ce33113f,0x17300d733123f,0x16f00d632123f,0x16b00d431123f,0x16700d230123f,0x16c00da30133f,0x16200d02f123f,0x16800d82f133f,0x16400d62e133f,0x15f00d42d133f,0x15b00d22c133f,0x16000da2c143f,0x15c00d72b143f,0x15500d52b143e,0x15000d22a143e,0x14c00cf29143e]
  | 16 => #[0x14400cc29143d,0x14500d028153d,0x14000cd27153d,0x13800ca27153c,0x13300c626153c,0x12b00c226153b,0x12a00c525163b,0x12200c125163a,0x11900bc251639,0x11400b8241639,0x11900bf241739,0x11000b9241738,0x10b00b3241638,0x10a00b5231738,0x10700b4241737,0xf700a9231736,0xed00a3231735,0xf200a9231835,0xe800a2231834,0xde009b231833,0xd30094231832,0xc8008c231831,0xbd0084231830,0xc10089231930,0xb6008123192f,0xa9007723192e,0xa6007524192d,0x98006b24192c,0x8a006024192b,0x800059241a2a,0x8b0063251a2a,0x7c0057251a29,0x6b0048251a28,0x670046261a27,0x530035261a26,0x38001e261a25,0x32001a271a24,0x3b0022271b24,0x271b23,0x281b22,0x281b21,0x291b20,0x291b1f,0x2a1b1e,0x2a1b1d,0x2a1c1d,0x2b1c1c,0x2c1c1b,0x2c1c1a,0x2d1c19,0x2d1c18,0x2e1c17,0x2f1c16,0x2f1d15,0x301d14,0x301d13,0x311d13,0x311d12,0x321d11,0x321d10,0x331d0f,0x341d0f,0x341d0e,0x341e0d]
  | 17 => #[0x351e0d,0x361e0c,0x361e0b,0x371e0a,0x381e09,0x381e08,0x391e07,0x3a1e07,0x3a1e06,0x3a1f05,0x3b1f05,0x3c1f04,0x3c1f03,0x3d1f02,0x3e1f01,0x3e1f00,0x3f1f00,0x401f00,0xe000e401f01,0x380038412001,0x390039412002,0x500050422003,0x550054422004,0x680067432005,0x740073442005,0x780077442006,0x870085452007,0x950092462008,0x9a0097462009,0x9a0097462109,0xa700a347210a,0xac00a847210b,0xb400af48210b,0xb900b348210c,0xc400be49210d,0xc900c249210e,0xd000c94a210e,0xd500cd4a210f,0xdb00d34b210f,0xe000d74b2110,0xeb00e04c2111,0xeb00e14c2211,0xf600ea4d2212,0xfb00ee4d2213,0x10000f34e2213,0x10500f74e2214,0x10a00fb4e2215,0x10f01004f2215,0x11401044f2216,0x1190108502216,0x11e010c502217,0x1280114512218,0x12d0117512219,0x12e0119512319,0x137012152231a,0x141012853231b,0x146012b53231c,0x14f013254231d,0x155013654231e,0x15e013d55231f,0x1670143562320,0x1680145562420,0x16d0148562421,0x176014f572422]
  | 18 => #[0x17c0152572423,0x17f0154582423,0x1840157582424,0x18d015d592425,0x1930160592426,0x19b01655a2427,0x1a2016a5a2528,0x1a5016d5b2528,0x1aa016c5b2429,0x1ab016f5b2529,0x1b001725b252a,0x1b401745c252a,0x1b901765c252b,0x1bf01795c252c,0x1c2017b5d252c,0x1c7017d5d252d,0x1cd017f5d252e,0x1d501825e252f,0x1d401855d262f,0x1dd01885e2630,0x1e2018a5e2631,0x1eb018d5f2632,0x1f0018f5f2633,0x1f601905f2634,0x1f801955f2734,0x1fe01975f2735,0x20301985f2736,0x2060199602736,0x20c019b602737,0x20901995f2737,0x212019c602738,0x20f019b5f2738,0x21701a15f2839,0x21901a2602839,0x215019c5f2739,0x21d01a25f283a,0x22301a35f283b,0x22901a55f283c,0x22601a45e283c,0x22801a95e293c,0x22e01aa5e293d,0x22c01a95d293d,0x23201aa5d293e,0x23001a95c293e,0x23201af5c2a3e,0x22d01a85b293e,0x23601af5b2a3f,0x23301ae5a2a3f,0x23101ad592a3f,0x22f01ab582a3f,0x23101b0582b3f,0x22e01af572b3f,0x22c01ae562b3f,0x22901ad552b3f,0x22101a9542b3e,0x21e01a8532b3e,0x21e01ab522c3e,0x21501a7512c3d,0x21201a6502c3d,0x20f01a44f2c3d,0x20901a14f2c3c,0x20601a04e2c3c,0x1fd019b4d2c3b,0x1ff019f4d2d3b]
  | 19 => #[0x1fc019d4c2d3b,0x1f5019a4c2d3a,0x1f301984b2d3a,0x1e901934a2d39,0x1e60191492d39,0x1df018d492d38,0x1dc018b482d38,0x1d60187482d37,0x1d30185472d37,0x1cd0184472e36,0x1ca0182462e36,0x1c3017e462e35,0x1c0017b452e35,0x1b90177452e34,0x1b60175442e34,0x1af0170442e33,0x1a50169432e32,0x1a10166422e32,0x19a0162422e31,0x193015d422e30,0x191015d412f30,0x18a0158412f2f,0x17f0150402f2e,0x178014a402f2d,0x17401473f2f2d,0x16c01413f2f2c,0x165013c3f2f2b,0x16001383e2f2b,0x15901323e2f2a,0x151012d3e2f29,0x14e012a3d3029,0x14601253d3028,0x13f011f3d3027,0x13701183d3026,0x13201143c3026,0x12a010d3c3025,0x12201073c3024,0x11a01013c3023,0x11200fa3c3022,0x10d00f53b3022,0x10400ee3b3021,0xfc00e73b3020,0xf500e13b311f,0xec00da3b311e,0xeb00d93b301e,0xdd00cc3a311d,0xd400c43a311c,0xcb00bc3a311b,0xc200b43a311a,0xb800ab3a3119,0xaf00a33a3118,0xa5009a3a3117,0x9b00913a3116,0x9000873a3115,0x85007d3a3114,0x7a00723a3113,0x7b00733a3213,0x6e00673a3212,0x7b00743b3212,0x6f00693b3211,0x63005d3b3210,0x5500503b320f,0x4600413b320e,0x33002f3b320d]
  | 20 => #[0x1500113b320c,0x3b320b,0x3c320a,0x3c3209,0x3c3208,0x3c3308,0x3d3307,0x3d3206,0x3d3306,0x3d3305,0x3d3304,0x3e3303,0x3e3302,0x3e3301,0x3f3301,0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x400040413603,0x470047413604,0x4f004e413605,0x640063423606,0x640063423706,0x6b006a423707,0x7d007c433708,0x840082433709,0x8b008943370a,0x94009244370a,0x9b009844370b,0xa900a645370c,0xb000ac45370d,0xb700b245370e,0xbe00b946370e,0xc400bf46370f,0xd100cb473710,0xd800d1473711,0xe400dd483712,0xea00e2483713,0xf000e8493713,0xf600ee493714,0x10200f84a3715,0x10800fe4a3716,0x11401094b3817,0x11a010e4b3818,0x11f01124c3718,0x12501184c3819,0x13001224d381a,0x13701274d381b,0x13b012b4e381b,0x14101304e381c,0x14c013a4f381d,0x152013f4f381e,0x156014350381e,0x15c014850381f,0x1660150513820,0x16d0155513821,0x1700159523821,0x177015e523822,0x17a0161533822,0x1800166533823,0x18a016e543824,0x1940176553825,0x19a017a553826]
  | 21 => #[0x19d017d563826,0x1a40182563827,0x1a80186573927,0x1ae018b573928,0x1b70191583829,0x1b80192583929,0x1c1019959392a,0x1c7019e59392b,0x1ca01a05a392b,0x1d101a55a392c,0x1d401a75b392c,0x1da01ac5b392d,0x1dd01ae5c392d,0x1e301b25c392e,0x1e601b55d392e,0x1ec01b95d392f,0x1ef01bb5e392f,0x1f501bf5e3930,0x1f801c15f3930,0x1ff01c55f3931,0x20801cb603932,0x21101d1613933,0x21701d4613934,0x21a01d6623934,0x22201db633935,0x22d01e3643a36,0x22b01e1643936,0x23301e6643a37,0x23501e8653a37,0x23c01eb653a38,0x23e01ed663a38,0x24701f2673a39,0x25001f6683a3a,0x25901fa693a3b,0x26101fe6a3a3c,0x26a02026b3a3d,0x27202066c3a3e,0x27a020b6c3b3f,0x27902086c3a3f,0x278020a6b3b3f,0x27202086b3b3e,0x27002066a3b3e,0x26902046a3b3d,0x2670203693b3d,0x2600200693b3c,0x25e01ff683b3c,0x25801fc683b3b,0x25501fa673b3b,0x24f01f7673b3a,0x24d01f6663b3a,0x24601f3663b39,0x24401f1653b39,0x24501f4653c39,0x23b01ec643b38,0x23c01ef643c38,0x23301ea633c37,0x23201e7633b37,0x22a01e4623c36,0x22401e1623c35,0x22101df613c35,0x21801d9603c34,0x20f01d35f3c33,0x20601cd5e3c32,0x1fd01c65d3c31]
  | 22 => #[0x1f301c05c3c30,0x1ea01b95b3c2f,0x1e401b55b3c2e,0x1e101b25a3c2e,0x1da01ae5a3c2d,0x1d701ac593c2d,0x1d101a7593c2c,0x1ce01a4583c2c,0x1c701a0583c2b,0x1c4019d573c2b,0x1be0198573c2a,0x1b40191563c29,0x1ab0189553c28,0x1a10181543c27,0x19a017d543c26,0x1970179533c26,0x1900174533c25,0x187016c523c24,0x1800167523c23,0x17c0164513c23,0x176015f513c22,0x172015b503c22,0x16c0156503c21,0x162014d4f3c20,0x15b01484f3c1f,0x15701444e3c1f,0x151013f4e3c1e,0x14d013b4d3c1e,0x14601354d3c1d,0x13f01304d3c1c,0x13501264c3c1b,0x12301174b3c19,0x11f01124a3c19,0x1d801a1493b34,0x1e301a84a3b35,0x1ed01af4b3b36,0x1ef01b24c3b36,0x1f701b64c3b37,0x20101bd4d3b38,0x20a01c44e3b39,0x20d01c64f3b39,0x21401ca4f3b3a,0x21701cc503b3a,0x21e01d0503b3b,0x22101d2513b3b,0x22301d4523b3b,0x22a01d8523b3c,0x22d01da533b3c,0x23601e0543b3d,0x23901e2553b3d,0x23b01e3563b3d,0x24201e7563b3e,0x24501e9573b3e,0x24701ea583b3e,0x24901ec593b3e,0x25001ef593b3f,0x25301f15a3b3f,0x25501f35b3b3f,0x25701f45c3b3f,0x25601f15c3a3f,0x25901f65d3b3f,0x25801f35d3a3f,0x25a01f45e3a3f,0x25c01f65f3a3f]
  | 23 => #[0x25801f5603a3e,0x25a01f6613a3e,0x25301f3613a3d,0x24d01f0613a3c,0x24f01f2623a3c,0x24801ef623a3b,0x24201ec623a3a,0x23a01e6623939,0x23b01e9623a39,0x23301e3623938,0x22d01e0623937,0x22601dd623936,0x22001d9623935,0x21d01d7613935,0x20a01cd613932,0x20101c7603931,0x1fb01c3603930,0x1f201bd5f392f,0x1ec01b95f392e,0x1e201b35e392d,0x1e101b15e382d,0x1dc01af5e392c,0x1d201a75d382b,0x1cc01a35d382a,0x1c3019c5c3829,0x1ba01955b3828,0x1b301915b3827,0x1aa01895a3826,0x1a401855a3825,0x1a10182593825,0x19b017e593824,0x1910176583823,0x18b0171583822,0x182016a573821,0x1780162563820,0x172015d56381f,0x169015555381e,0x168015455371e,0x15f014c54381d,0x155014353371c,0x14f013e53371b,0x145013652371a,0x13f0131523719,0x13b012d513719,0x1350128513718,0x1300124503718,0x12b011f503717,0x125011a503716,0x12001154f3716,0x11a01104f3715,0x11001074e3714,0x10500fd4d3713,0xff00f84d3712,0xfa00f34c3712,0xf400ed4c3711,0xef00e84b3711,0xe900e34b3710,0xdd00d84a370f,0xd800d34a370e,0xcc00c749370d,0xbf00bc48370c,0xbf00bb48360c,0xb900b648360b,0xac00aa47360a]
  | 24 => #[0xa500a246360a,0x9f009d463609,0x990098463608,0x91008f453608,0x8b008a453607,0x7c007b443606,0x6b006a433605,0x650065433604,0x570057423604,0x520052423603,0x3a003a413602,0x380038413601,0x3e3601,0x3d3601,0x3d3602,0x3c3503,0x3b3504,0x3b3505,0x3a3505,0x3a3506,0x393507,0x393508,0x383508,0x383509,0x37350a,0x37350b,0x36350c,0x35350d,0x34350e,0x34350f,0x333510,0x333410,0x333511,0x323512,0x323412,0x313413,0x313414,0x303414,0x303415,0x2f3416,0x2f3417,0x2e3417,0x500032e3418,0x900062e3419,0xd00092d341a,0x3b002f2d341b,0x4100342c341c,0x5700492c331d,0x5f00502b341e,0x7000602b331f,0x7500642a3320,0x8600742a3321,0x9600822a3322,0x8b0078293322,0x9a0086293323,0xa90093293324,0xb6009f293325,0xad0096283325,0xbb00a2283326,0xc700ad283327,0xcc00b1273328,0xca00af273228,0xd800bb273329,0xe200c327322a]
  | 25 => #[0xed00cd27322b,0xf800d627322c,0x10300df27322d,0xfd00da26322d,0x10800e326322e,0x11200eb26322f,0x11d00f4263230,0x12700fc263231,0x12f0102263132,0x1390109263133,0x13e010e273133,0x1470115273134,0x151011d273135,0x15a0124273136,0x168012f283137,0x16f0132283038,0x1710135283138,0x1780139283039,0x17c013c293039,0x185014329303a,0x18901462a303a,0x192014c2a303b,0x19601502b303b,0x19f01552b303c,0x1a201592c303c,0x1ab015e2c303d,0x1a9015b2c2f3d,0x1ac015e2d2f3d,0x1b801662e2f3e,0x1bc01692f2f3e,0x1c0016c302f3e,0x1c80171302f3f,0x1cb0174312f3f,0x1c90170312e3f,0x1cc0173322e3f,0x1d00176332e3f,0x1d30178342e3f,0x1d7017b352e3f,0x1da017e362e3f,0x1dd0180372e3f,0x1db017d372d3f,0x1de017f382d3f,0x1e20182392d3f,0x1da017e392d3e,0x1dd01803a2d3e,0x1e001833b2d3e,0x1e401853c2d3e,0x1dc01813c2d3d,0x1e001843d2d3d,0x1dd01803d2c3d,0x1e101833e2c3d,0x1d9017f3e2c3c,0x1dd01823f2c3c,0x1e00184402c3c,0x1d90180402c3b,0x1dc0183412c3b,0x1d70181422c3a,0x1d80180432b3a,0x1d1017c432b39,0x1cd017b442b38,0x1c9017a452b37,0x1c50179462b36,0x1be0175462b35,0x1c10177472b35]
  | 26 => #[0x1ba0174472b34,0x1b90170472a34,0x1b5016f482a33,0x1ae016c482a32,0x1a70168482a31,0x1ab016a492a31,0x1a40167492a30,0x19d0163492a2f,0x19f01634a292f,0x1a001654a2a2f,0x19a01614a2a2e,0x198015f4a292e,0x192015b4a292d,0x18b01574a292c,0x18801564b292b,0x18201524b292a,0x17b014e4b2929,0x175014a4b2928,0x16d01434b2827,0x167013f4b2826,0x160013b4b2825,0x15a01374b2824,0x15401324b2823,0x14d012e4b2822,0x14701294b2821,0x14601284b2721,0x14101254b2820,0x13b01204b281f,0x13a011f4b271f,0x134011a4b271e,0x12e01164b271d,0x12801114b271c,0x11d01084a271b,0x11701044a271a,0x11100ff4a2719,0x10b00fa4a2718,0x10000f1492717,0xff00f0492617,0xf900eb492616,0xf300e6492615,0xed00e1492614,0xe200d7482613,0xdc00d2482612,0xd600cd482611,0xca00c2472610,0xc400bd47260f,0xc400bc47250f,0xbe00b847250e,0xb700b146250e,0xb100ac46250d,0xab00a746250c,0x9e009a45250b,0x98009545250a,0x890087442509,0x840081442508,0x7e007c442507,0x730071432407,0x6e006d432506,0x690068432505,0x560055422404,0x510050422403,0x3f003e412403,0x390039412402,0x380038412401]
  | 27 => #[0xe000e402401,0x402400,0x3f2400,0x3e2400,0x3e2401,0x3d2402,0x3d2302,0x3d2303,0x3c2304,0x3b2304,0x3b2305,0x3b2306,0x3a2307,0x392307,0x392308,0x382309,0x37230a,0x37220a,0x37220b,0x36220c,0x35220d,0x35220e,0x34220f,0x33220f,0x332210,0x322211,0x312212,0x312112,0x302113,0x302114,0x2f2115,0x2e2116,0x2e2117,0x2d2117,0x2c2118,0x2c2119,0x2b211a,0x2b201a,0x2a201b,0x2a201c,0x29201c,0x29201d,0x28201e,0x27201f,0x272020,0x262020,0x262021,0x251f21,0x251f22,0x251f23,0x241f23,0x241f24,0x231f24,0x231f25,0x221f25,0x221f26,0x1e000b211f27,0x47002b211f28,0x1e000b201e28,0x47002a201e29,0x4f00301f1e2a,0x6600431f1e2b,0x5600351e1e2b,0x6d00481e1e2c]
  | 28 => #[0x5e003b1d1e2c,0x73004c1d1e2d,0x7900511c1e2e,0x73004b1c1d2e,0x85005a1c1d2f,0x79004f1b1d2f,0x8b005e1b1d30,0x8000541a1d30,0x9100621a1d31,0x860058191d31,0x970066191d32,0xa60072191d33,0x9d0069181d33,0x970063181c33,0xa60070181c34,0x9d0067171c34,0xac0073171c35,0xb10076161c36,0xbf0081161c37,0xb7007a151c37,0xb10074151b37,0xbf007e151b38,0xb70077141b38,0xc50081141b39,0xbc007a131b39,0xca0084131b3a,0xd7008e131b3b,0xd00087121b3b,0xca0081121a3b,0xd7008a121a3c,0xcf0084111a3c,0xdc008d111a3d,0xd50087101a3d,0xce008010193d,0xdb008910193e,0xe2008f11193e,0xee009711193f,0xe8009011183f,0xef009512183f,0xf5009a13183f,0xef009313173f,0xf5009814173f,0xf5009615163f,0xfc009d15173f,0xeb008f15163e,0xf1009516163e,0xf7009a17163e,0xfe009e18163e,0xf3009818163d,0xed009118153d,0xf3009619153d,0xe9008f19153c,0xef00941a153c,0xf600991b153c,0xec00931b153b,0xf200981c153b,0xec00911c143b,0xf200961d143b,0xe800901d143a,0xef00951e143a,0xe5008f1e1439,0xeb00941f1439,0xf20099201439,0xe80093201438]
  | 29 => #[0xee0098211438,0xe50092211437,0xdf008b211337,0xe50090221337,0xdc008a221336,0xe2008f231336,0xdf008f241335,0xd70087251234,0xdd008e251334,0xe30094261334,0xd40087261233,0xdb008c271233,0xd20087271232,0xcf0087281231,0xd7008c291231,0xcd0086291230,0xc600802a112f,0xcd00862b112f,0xc400802b112e,0xcb00862c112e,0xc200802c112d,0xca00862d112d,0xc000802d112c,0xbf00812e112b,0xbd00812f112a,0xb9007b2f102a,0xb8007c301029,0xae0076301028,0xb7007d311028,0xad0077311027,0xad0078321026,0x9f006c320f25,0xac0079331025,0xa30073331024,0x9f006e330f24,0x9f006f340f23,0x9f0071350f22,0x96006b350f21,0x97006d360f20,0x8d0067360f1f,0x93006a370e1f,0x8a0064370e1e,0x81005d370e1d,0x830061380e1c,0x850064390e1b,0x7c005d390e1a,0x7e00613a0e19,0x75005b3a0e18,0x6c00533a0e17,0x68004f3a0d17,0x76005b3b0d17,0x6d00543b0d16,0x63004d3b0d15,0x6800533c0d14,0x5f004c3c0d13,0x5500443c0d12,0x5200403c0c12,0x5c004c3d0d11,0x4f00413d0c10,0x4500383d0c0f,0x4f00433e0c0e,0x45003b3e0c0d,0x3b00323e0c0c,0x2f00283e0c0b]
  | 30 => #[0x20001a3e0c0a,0x1d00173e0b0a,0x34002e3f0b09,0x2900243f0b08,0x1c00183f0b07,0x3f0b06,0x3f0b05,0x3f0b04,0x3f0b03,0x3f0b02,0x3f0a02,0x3f0a01,0x3f0a00,0x3f0902,0x3f0a03,0x3f0904,0x3f0905,0x3e0906,0x3e0907,0x3e0908,0x3e0909,0x14000e3e090a,0x3d080a,0x3d080b,0x3d080c,0x17000d3d080d,0x3c080e,0xc00043c080f,0x3c070f,0x3b0810,0x3b0811,0x1b000b3b0712,0x3a0713,0x1b000a3a0714,0x390715,0x1f000c390716,0x330019390717,0x380617,0xd0002380618,0x2a0010380619,0x370619,0x18000537061a,0x36061b,0x23000936061c,0x35061c,0xc000135061d,0x2c000d35061e,0x34061e,0x34051f,0x330520,0x330521,0x320521,0x320522,0x310523,0x310423,0x300424,0x300425,0x2f0425,0x2f0426,0x2e0427,0x2d0428,0x2d0429,0x2c0429,0x2c032a]
  | 31 => #[0x2b032a,0x2b032b,0x2a032b,0x2a032c,0x29032d,0x28022e,0x28032e,0x27032f,0x27022f,0x26022f,0x260230,0x260231,0x250231,0x240231,0x240232,0x230233,0x230133,0x220133,0x220134,0x210134,0x210135,0x200135,0x200136,0x1f0036,0x1f0136,0x1f0137,0x1e0037,0x1d0037,0x1d0038,0x1c0038,0x1c0039,0x1b0039,0x1b003a,0x1a003a,0x19003b,0x18003b,0x18003c,0x17003c,0x16003c,0x16003d,0x15003d,0x14003e,0x13003e,0x12003e,0x12003f,0x11003f,0x10003f,0x13013a,0x140139,0x140138,0x150138,0x150137,0x160136,0x160236,0x160235,0x170235,0x170234,0x180234,0x180233,0x180333,0x190332,0x190232,0x190331,0x1a0331]
  | 32 => #[0x1a0330,0x1b0330,0x1b032f,0x1c032e,0x1c042e,0x1c042d,0x1d042d,0x1d042c,0x1e042c,0x1e042b,0x1f042a,0x1f0429,0x200429,0x200428,0x200528,0x210527,0x220526,0x230525,0x230524,0x240624,0x240623,0x250622,0x250621,0x260621,0x270620,0x27061f,0x28061e,0x29061e,0x29061d,0x29071c,0x2a071c,0x2b071b,0x2b071a,0x2c0719,0x2d0719,0x2d0718,0x2d0717,0x2e0817,0x2f0816,0x2f0715,0x300815,0x300814,0x310814,0x310813,0x320812,0x330811,0x330810,0x340910,0x34090f,0x35090e,0x35090d,0x36090d,0x36090c,0x37090c,0x37090b,0x38090a,0x380a0a,0x390a09,0x390908,0x3a0a08,0x3a0a07,0x3b0a06,0x3b0a05,0x3c0a04]
  | 33 => #[0x3d0a03,0x3d0b02,0x3e0b01,0x3f0b00,0x400b00,0xc000b400b01,0x380038410b02,0x3b003a410b03,0x510050420b04,0x520050420c04,0x560053420c05,0x5a0057420c06,0x680064430c06,0x6c0067430c07,0x70006a430c08,0x7b0075440c08,0x7f0078440c09,0x83007a440c0a,0x84007c440d0a,0x920087450d0b,0x950088450c0c,0x96008a450d0c,0x9b008d450d0d,0xa70096460d0e,0xac0098460d0f,0xb0009a460d10,0xb5009c460d11,0xbc00a2470d11,0xc200a8470e12,0xc700aa470e13,0xcb00ab470e14,0xd000ad470e15,0xdb00b3480e16,0xe000b4480e17,0xe500b5480e18,0xe900b6480e19,0xeb00bc480f19,0xf000be480f1a,0xf500bf480f1b,0xfa00c2490f1b,0xfa00c0480f1c,0x10400c3490f1d,0x10900c4490f1e,0x11000cd49101f,0x11500cd491020,0x11300c5490f20,0x11a00ce491021,0x11f00cf491022,0x12400cf491023,0x12000ce481023,0x12900d0491024,0x12a00cf481025,0x12d00d8481125,0x13200d8481126,0x13700d9481127,0x13d00da481128,0x14200da481129,0x13e00d9471129,0x14300d947112a,0x14900da47112b,0x14c00e347122b,0x15100e447122c,0x15700e447122d,0x15300e346122d]
  | 34 => #[0x15800e446122e,0x15e00e446122f,0x15a00e345122f,0x16300ec451330,0x16500e4451231,0x16500ec441331,0x16b00ed441332,0x16d00ec431333,0x17300ed431334,0x17300f4421434,0x17800f5421435,0x17b00f5411436,0x18100f6411437,0x17d00f4401437,0x18300f5401438,0x17f00f43f1438,0x18300fc3f1538,0x18500fc3e1539,0x18800fb3d153a,0x18400fa3c153a,0x18a00fb3c153b,0x18600f93b153b,0x18d01013a163c,0x18900ff39163c,0x190010039163d,0x18c00ff38163d,0x18800fd37163d,0x18c010437173d,0x193010637173e,0x18f00fe37163e,0x18f010436173e,0x18b010235173e,0x187010034173e,0x18e010234173f,0x18a010033173f,0x18e010733183f,0x18b010532183f,0x187010331183f,0x183010130183f,0x17f00fe2f183f,0x18301052f193f,0x17f01032e193f,0x17b01002d193f,0x17700fe2c193f,0x17300fb2b193f,0x16b00f82b193e,0x16b00fb2a1a3e,0x16700f8291a3e,0x15f00f4291a3d,0x15b00f1281a3d,0x15a00f4271b3d,0x15200f0271b3c,0x14d00ec261b3c,0x14500e8261b3b,0x14000e4251b3b,0x13700df251b3a,0x13b00e4251c3a,0x13300df251c39,0x12d00db241c39,0x12400d5241c38,0x11f00d1231c38,0x11b00d0241c37,0x10c00c5231c36,0x11000ca231d36]
  | 35 => #[0x10600c3231d35,0xfc00bc231d34,0xf200b5231d33,0xe800ad231d32,0xeb00b2231e32,0xe100aa231e31,0xd600a2231e30,0xca0099231e2f,0xbe008f231e2e,0xba008d241e2d,0xb10088241f2c,0xa4007d241f2b,0x960071241f2a,0xa0007a251f2a,0x92006f251f29,0x830062251f28,0x7f005f261f27,0x6e0050261f26,0x720055262026,0x5f0044262025,0x5a0040272024,0x41002b272023,0x3b0026282022,0x282021,0x292020,0x29211f,0x2a211e,0x2a211d,0x2b211c,0x2c211b,0x2c211a,0x2d2119,0x2d2118,0x2d2218,0x2e2217,0x2f2216,0x2f2215,0x302214,0x302213,0x312213,0x322210,0x322310,0x33230f,0x34230f,0x34230e,0x34230d,0x35230d,0x36230c,0x36230b,0x382308,0x382408,0x392407,0x3a2407,0x3a2406,0x3a2405,0x3b2405,0x3c2404,0x3c2403,0x3f2500,0x402500,0x380038412501,0x390039412502,0x510050422503,0x560055422504]
  | 36 => #[0x740073442505,0x790078442506,0x880086452507,0x960094462508,0x9b0098462509,0x9b0099462609,0xa900a547260a,0xae00aa47260b,0xb500b148260b,0xba00b648260c,0xc600c149260d,0xcc00c549260e,0xd200cc4a260e,0xd700d04a260f,0xdd00d64b260f,0xe200da4b2610,0xed00e44c2611,0xee00e54c2711,0xf800ee4d2712,0xfe00f34d2713,0x10300f84e2713,0x10800fc4e2714,0x10d01004e2715,0x11201054f2715,0x11801094f2716,0x11c010d502716,0x1220112502717,0x12b011a512718,0x131011e512719,0x13b012752281a,0x144012e53271b,0x145012f53281b,0x14a013353281c,0x154013a54281d,0x159013e54281e,0x162014655281f,0x16c014d562820,0x1710150562821,0x17a0157572822,0x181015c572923,0x184015f582923,0x18a0163582924,0x1930169592925,0x199016c592926,0x1a101725a2927,0x1a701755a2928,0x1aa01785b2928,0x1b0017b5b2929,0x1b701815b2a2a,0x1ba01835c2a2a,0x1be01835c292b,0x1c001865c2a2b,0x1c601895c2a2c,0x1c8018b5d2a2c,0x1ce018e5d2a2d,0x1d401915d2a2e,0x1dd01955e2a2f,0x1da01935d2a2f,0x1e301985e2a30,0x1ea019d5e2b31,0x1f301a25f2b32,0x1f801a45f2b33,0x1fe01a65f2b34,0x20401a85f2b35]
  | 37 => #[0x20a01aa5f2b36,0x20d01ac602b36,0x21301ae602b37,0x21201b05f2c37,0x21b01b4602c38,0x21801b25f2c38,0x21e01b45f2c39,0x22101b5602c39,0x22401b65f2c3a,0x22b01b75f2c3b,0x22c01bc5f2d3b,0x23301be5f2d3c,0x23001bc5e2d3c,0x23601be5e2d3d,0x23401bd5d2d3d,0x23a01bf5d2d3e,0x23801bd5c2d3e,0x23a01c25c2e3e,0x23801c15b2e3e,0x23e01c25b2e3f,0x23c01c15a2e3f,0x23901c0592e3f,0x23701be582e3f,0x23901c3582f3f,0x23601c1572f3f,0x23401c0562f3f,0x23201be552f3f,0x22901bb542f3e,0x22601b9532f3e,0x22601bb52303e,0x21c01b751303d,0x21a01b550303d,0x21701b34f303d,0x21001b14f303c,0x20e01af4e303c,0x20401aa4d303b,0x20301ab4c313b,0x1fb01a44c303a,0x1fa01a54b313a,0x1f001a04a3139,0x1ed019e493139,0x1e6019a493138,0x1e30197483138,0x1dc0194483137,0x1d90191473137,0x1d2018d473136,0x1cf018b463136,0x1c80186463135,0x1c70186453235,0x1c00182453234,0x1bd017f443234,0x1b5017b443233,0x1ab0173433232,0x1a80170423232,0x1a0016c423231,0x1990167423230,0x1960164413230,0x18e015e41322f,0x183015640322e,0x185015840332e,0x17d015340332d,0x17c015140322d,0x179014f3f332d,0x17201493f332c]
  | 38 => #[0x16a01443f332b,0x16601403e332b,0x15e013a3e332a,0x15601343e3329,0x15201303d3329,0x14a012a3d3328,0x14201243d3327,0x13b011d3d3326,0x13601193c3326,0x12e01123c3325,0x126010c3c3324,0x127010d3c3424,0x11f01073c3423,0x11500fe3c3322,0x11100fa3b3422,0x10900f33b3421,0x10000ec3b3420,0xf800e53b341f,0xef00de3b341e,0xe000d03a341d,0xd700c83a341c,0xce00c03a341b,0xc500b73a341a,0xbb00af3a3419,0xb100a63a3418,0xb200a73a3518,0xa8009e3a3517,0x9d00943a3416,0x9e00953a3516,0x94008b3a3515,0x8900813a3514,0x7d00763a3513,0x71006a3a3512,0x7d00773b3512,0x72006c3b3511,0x6500603b3510,0x5800533b350f,0x4800443b350e,0x3600323b350d,0x1b00183b350c,0x3b350b,0x3c350a,0x3c3509,0x3c3608,0x3d3607,0x3d3606,0x3d3605,0x3d3604,0x3e3603,0x3e3602,0x3f3601,0x3a003a413302,0x5d005d423405,0x760075433407,0x870085443408,0x8d008b443409,0x9c009945340a,0xa2009f45340b,0xb000ad46340c,0xb600b246340d,0xc400bf47340e,0xca00c447340f,0xd600d0483410,0xdc00d6483411]
  | 39 => #[0xe900e1493512,0xf400ec4a3413,0xf500ec4a3513,0xfb00f24a3514,0x10600fc4b3515,0x10c01014b3516,0x11101064c3516,0x117010b4c3517,0x12201154d3518,0x128011a4d3519,0x12d011f4e3519,0x13301244e351a,0x13d012d4f351b,0x147013650351c,0x14e013b50351d,0x158014351351e,0x162014c52351f,0x1680151523520,0x16c0155533620,0x172015a533621,0x176015d543621,0x17c0162543622,0x186016a553623,0x18c016e553624,0x18f0172563624,0x1990179573625,0x19f017e573626,0x1a20181583626,0x1a80185583627,0x1b2018c593628,0x1b80190593629,0x1bb01935a3629,0x1c4019a5b362a,0x1ca019e5b362b,0x1d301a55c362c,0x1dd01ab5d362d,0x1de01ad5d372d,0x1e001af5e372d,0x1e701b35e372e,0x1f001b95f372f,0x1f901bf603730,0x20201c5613731,0x20801c8613732,0x20a01cb623732,0x21101ce623733,0x21a01d3633734,0x22201d8643735,0x22b01dd653736,0x23401e2663737,0x23501e5663837,0x23a01e4663738,0x23e01e9673838,0x24701ed683839,0x24f01f269383a,0x27302026a393f,0x26d02006a393e,0x26c0202693a3e,0x26301fe683a3d,0x26101fd673a3d,0x25a01fa673a3c,0x25801f8663a3c,0x25201f6663a3b,0x24f01f4653a3b,0x24901f1653a3a]
  | 40 => #[0x24701f0643a3a,0x23e01eb633a39,0x23501e6623a38,0x22c01e1613a37,0x22901df603a37,0x22301db603a36,0x21a01d65f3a35,0x21b01d85f3b35,0x21801d65e3b35,0x21101d05e3a34,0x20f01d05d3b34,0x20901cc5d3b33,0x1ff01c65c3b32,0x1f601c05b3b31,0x1f301bd5a3b31,0x1ed01b95a3b30,0x1ea01b7593b30,0x1e301b3593b2f,0x1da01ac583b2e,0x1d001a5573b2d,0x1ca01a0573b2c,0x1c7019d563b2c,0x1bd0196553b2b,0x1b70191553b2a,0x1b4018f543b2a,0x1ad018a543b29,0x1a30182533b28,0x199017a523b27,0x1930175523b26,0x18f0172513b26,0x185016a503b25,0x17f0164503b24,0x175015c4f3b23,0x16e01574f3b22,0x16a01534e3b22,0x164014e4e3b21,0x15901454d3b20,0x153013f4d3b1f,0x14f013b4c3b1f,0x14801364c3b1e,0x14401324b3b1e,0x13d012c4b3b1d,0x13601274b3b1c,0x12b011d4a3b1b,0x12501184a3c1a,0x1210113493c1a,0x119010d493b19,0x10e0103483c18,0x10700fd483c17,0xfb00f1473b16,0xfb00f2473c16,0xf500ec473c15,0xe800e0463c14,0xe100da463c13,0xd400ce453c12,0xcd00c7453c11,0xbf00ba443c10,0xb800b3443c0f,0xaa00a5433c0e,0xa2009e433c0d,0x9b0098433c0c,0x8a0088423c0b,0x830080423c0a,0x60005e413c07]
  | 41 => #[0x320032403c04,0x3f3c03,0x1a00183e3c07,0x30002e3e3c08,0x40003e3e3c09,0x4d004b3e3c0a,0x5a00573e3c0b,0x6500623e3c0c,0x70006c3e3c0d,0x62005e3d3c0d,0x7a00763e3c0e,0x8400803e3c0f,0x8e00893e3c10,0x9800923e3c11,0xa1009b3e3c12,0xaa00a33e3c13,0xb300ac3e3c14,0xbc00b43e3c15,0xc500bc3e3c16,0xce00c43e3c17,0xd600cc3e3c18,0xdd00d23f3c18,0xe500da3f3c19,0xee00e13f3c1a,0xf600e83f3c1b,0xfe00f03f3c1c,0x10c00fc403c1d,0x1140103403c1e,0x11b010a403c1f,0x1280115413c20,0x130011c413c21,0x1370122413c22,0x143012d423c23,0x14b0133423c24,0x156013d433c25,0x15e0143433c26,0x169014d443c27,0x1710153443c28,0x17c015c453c29,0x1830162453c2a,0x18e016b463c2b,0x1950170463c2c,0x1990173473c2c,0x1a00179473c2d,0x1ab0181483c2e,0x1b50189493c2f,0x1bc018f493c30,0x1bf01914a3c30,0x1c701974a3c31,0x1d1019e4b3c32,0x1db01a64c3c33,0x1e501ad4d3c34,0x1ec01b24d3c35,0x1ef01b44e3c35,0x1f901bb4f3c36,0x1fc01bd503c36,0x20301c2503c37,0x20d01c8513c38,0x20f01cb523c38,0x21601cf523c39,0x21901d1533c39,0x22301d7543c3a,0x22c01dd553c3b,0x22f01df563c3b]
  | 42 => #[0x23801e4573c3c,0x23a01e6583c3c,0x24101ea583c3d,0x24401ec593c3d,0x24601ed5a3c3d,0x24f01f25b3c3e,0x25201f45c3c3e,0x25401f65d3c3e,0x26201fe603c3f,0x26401ff613c3f,0x2660201623c3f,0x26501fe623b3f,0x26701ff633b3f,0x2680202633c3f,0x26201ff633c3e,0x26001fc633b3e,0x26201fe643b3e,0x25c01fb643b3d,0x25501f8643b3c,0x24f01f5643b3b,0x25101f7653b3b,0x24a01f4653b3a,0x24801f2643b3a,0x24101ef643b39,0x23401e9643b37,0x22e01e6643b36,0x22b01e4633b36,0x22501e0633b35,0x21e01dd633b34,0x21601d7623b33,0x20f01d3623b32,0x20601ce613b31,0x20501cb613a31,0x20001ca613b30,0x1f601c2603a2f,0x1ef01be603a2e,0x1e601b75f3a2d,0x1d701ad5e3a2b,0x1c801a25d3a29,0x1be019b5c3a28,0x1af018f5b3a26,0x17d0167573a20,0x117010d4e3915,0xd200cd49390e,0xb300b047390b,0x820080443907,0x3d3803,0x3c3804,0x3a3807,0x38380a,0x37380c,0x36370d,0x35370e,0x343710,0x333712,0x20001323713,0x70005323714,0xd0008313715,0x11000c313716,0x16000f303717,0x330029303718,0x38002e2f3719,0x5200472f371a,0x3e00332e371a]
  | 43 => #[0x57004b2e371b,0x6b005e2e371c,0x5c004f2d371c,0x6d005f2d361d,0x7f006f2d361e,0x8300732c361f,0x9200812c3620,0xa0008e2c3621,0xae009a2c3622,0xa500922b3622,0xb2009e2b3623,0xbf00a92b3624,0xcb00b42b3625,0xcf00b72a3626,0xdb00c22a3627,0xe700cc2a3628,0xf200d52a3629,0xfc00de2a362a,0xfb00dc2a352a,0x10500e52a352b,0x11000ee2a352c,0x11a00f62a352d,0x12400ff2a352e,0x12d01072a352f,0x137010f2a3530,0x14101162a3531,0x14a011e2a3532,0x15401252a3533,0x15201232a3433,0x16101302b3534,0x16901352b3435,0x172013c2b3436,0x176013f2c3436,0x17f01462c3437,0x188014c2c3438,0x18c01502d3438,0x19501562d3439,0x19d015c2d343a,0x1a1015f2e343a,0x19f015d2e333a,0x1aa01652e343b,0x1ab01662f333b,0x1b4016b2f333c,0x1b7016e30333c,0x1bb017131333c,0x1c3017731333d,0x1c7017a32333d,0x1ca017d33333d,0x1d2018233333e,0x1d6018434333e,0x1d4018134323e,0x1d7018435323e,0x1e2018b36323f,0x1e6018e37323f,0x1e9019138323f,0x1ec019339323f,0x1ef01963a323f,0x1f201983b323f,0x1f001953b313f,0x1f401973c313f,0x1f7019a3d313f,0x1fa019c3e313f,0x1f5019b3f313e,0x1f9019d40313e]
  | 44 => #[0x1fb019f41313e,0x1f9019c41303e,0x1f4019b41313d,0x1f5019a42303d,0x1f8019c43303d,0x1f0019943303c,0x1f3019b44303c,0x1f6019d45303c,0x1ef019945303b,0x1f1019b46303b,0x1ed019a47303a,0x1eb0196472f3a,0x1e70195482f39,0x1e30194492f38,0x1dc0190492f37,0x1df01924a2f37,0x1d8018f4a2f36,0x1d4018d4b2f35,0x1cd01894b2f34,0x1cb01864b2e34,0x1ce01894c2e34,0x1c801854c2e33,0x1c101814c2e32,0x1ba017d4c2e31,0x1bd01804d2e31,0x1b7017c4d2e30,0x1b001784d2e2f,0x1a901744d2e2e,0x1a501704e2d2d,0x19e016c4e2d2c,0x19801684e2d2b,0x19101644e2d2a,0x18b01604e2d29,0x184015c4e2d28,0x17e01574e2d27,0x17701534e2d26,0x171014f4e2d25,0x170014d4e2c25,0x16a01484e2c24,0x16401444e2c23,0x15d01404e2c22,0x15301374d2c21,0x14d01334d2c20,0x147012e4d2c1f,0x141012a4d2c1e,0x13b01254d2c1d,0x130011c4c2c1c,0x12f011b4c2b1c,0x12901164c2b1b,0x12301114c2b1a,0x11d010d4c2b19,0x11201034b2b18,0x10d00fe4b2b17,0x10700fa4b2b16,0xfc00f04a2b15,0xf600eb4a2b14,0xea00e0492b13,0xe400db492b12,0xe400db492a12,0xde00d6492a11,0xd200cb482a10,0xcc00c6482a0f,0xba00b5472a0d,0xb500b0472a0c]
  | 45 => #[0xa700a4462a0b,0x940091452a09,0x3c2803,0x3a2806,0x382808,0x36270b,0x34270e,0xfd00b1121f3d,0x10900b9121f3e,0x10a00b8131e3e,0x11500c0131e3f,0x11b00c5141e3f,0x11c00c3151d3f,0x12100c8161d3f,0x12700cc171d3f,0x12200c7171c3f,0x12700cb181c3f,0x12300c9191c3e,0x12800cd1a1c3e,0x12300c81a1b3e,0x12900cc1b1b3e,0x11f00c61b1b3d,0x12500ca1c1b3d,0x12a00cf1d1b3d,0x12000c91d1b3c,0x12600cd1e1b3c,0x12700cb1f1a3c,0x11d00c61f1a3b,0x12300ca201a3b,0x12800ce211a3b,0x11f00c9211a3a,0x12400cd221a3a,0x11b00c8221a39,0x12000cc231a39,0x11c00c6231939,0x11800c5241938,0x11500c4251937,0x11a00c9261937,0x11100c3261936,0x11700c8271936,0x11400c7281935,0x10700bc281834,0x10d00c1291834,0x10a00c02a1833,0x10f00c52b1833,0x10700bf2b1832,0xfe00ba2b1831,0x10400bf2c1831,0x10100be2d1830,0xfb00b92e172f,0xf900b92f172e,0xf600b830172d,0xee00b330172c,0xf100b331162c,0xec00b331172b,0xf200b832172b,0xe600ae32162a,0xe500ae331629,0xe300af341628,0xdb00a9341627,0xd900aa351626,0xce00a0351525,0xd500a6361525,0xcd00a1361524]
  | 46 => #[0xd400a7371524,0xcc00a2371523,0xc4009c371522,0xc3009d381521,0xbb0097381520,0xc3009e391520,0xbb009939151f,0xb8009539141f,0xb800973a141e,0xb100913a141d,0xa8008b3a141c,0xb100933b141c,0xa9008d3b141b,0xa100873b141a,0xaa008f3c141a,0xa200893c1419,0x9a00833c1418,0x92007d3c1417,0x90007a3c1317,0x9a00843d1317,0x92007e3d1316,0x8a00773d1315,0x8200713d1314,0x8500753e1313,0x7d006f3e1312,0x7c006d3e1212,0x7500683e1311,0x6b005f3e1210,0x7000663f120f,0x69005f3f120e,0x6100583f120d,0x5800513f120c,0x5000493f120b,0x4600413f120a,0x4500403f110a,0x490045401108,0x41003e401107,0x390037401106,0x31002f401105,0x290028401104,0x20001f401103,0x170016401102,0x160016401002,0xc000c401001,0x401000,0x3e0f04,0x3e0f05,0x3d0f07,0x3d0f08,0x3d0f09,0x3d0f0a,0x3c0e0a,0x3c0e0b,0x3c0e0c,0x3b0e0d,0x3b0e0e,0x3b0e0f,0x3a0e0f,0x3a0e10,0x700013a0e11,0x390e12,0x390d12,0xe0005390d13,0x380d14]
  | 47 => #[0x200011380d15,0x370d15,0x80001370d16,0x2e001b370d17,0x360c17,0x230011360d18,0x3a0023360d19,0x350c19,0x2a0014350c1a,0x20000d340c1b,0x39001f340c1c,0x140005330c1c,0x340019330c1d,0x470028330c1e,0x2e0014320c1e,0x39001b320b1f,0x120003310b1f,0x340016310b20,0x300012300b21,0x450021300b22,0x2b000f2f0b22,0x26000c2e0b23,0x40001b2e0b24,0x3e00192d0b25,0x2c0a25,0x28000b2c0a26,0x4100182c0a27,0x2500092b0a27,0x4000172b0a28,0x2200072a0a28,0x3e00152a0a29,0x1f0006290a29,0x24000729092a,0x1d0005280a2a,0x3d0013280a2b,0x27092b,0x20000527092c,0x1e000426092d,0x25092d,0x1d000425092e,0x1d000424092f,0x23082f,0x230830,0x220831,0x210831,0x210832,0x200833,0x200733,0x1f0833,0x1f0834,0x1e0734,0x1e0735,0x1d0735,0x1c0736,0x1b0737,0x1b0637,0x1a0638,0x190638,0x190639,0x180639,0x18063a,0x17063a,0x16063b,0x16053b]
  | 48 => #[0x15053b,0x15053c,0x14053c,0x13043c,0x13043d,0x12043d,0x12043e,0x11043e,0x10043e,0x10033e,0x10033f,0x220027,0x240025,0x250023,0x260022,0x270021,0x280020,0x28001f,0x2a001e,0x2a001d,0x2a001c,0x2b011c,0x2c011b,0x2c001a,0x2c011a,0x2e0119,0x2e0118,0x2f0117,0x300116,0x300115,0x310215,0x320214,0x320213,0x330212,0x340211,0x350210,0x35030f,0x36030e,0x36020d,0x38030c,0x38030b,0x39030a,0x3a0308,0x3b0407,0x3c0405,0x3d0039410504,0x3d003a410604,0x5a0050420607,0x6f0061430609,0x73006143060a,0x81007044060b,0x85007044060c,0x87007044070c,0x8b007044070d,0x98007d45070e,0x9c007d45070f,0xa0007d450710,0xa4007d450711,0xa8007d450712,0xb10089460812,0xb60089460813,0xb70089460714,0xba0089460814,0xbe0089460815]
  | 49 => #[0xc20089460816,0xc70089460817,0xcb0089460818,0xcf0089460819,0xd20089460919,0xd7008946091a,0xdb008946091b,0xe0008946091c,0xe4008946091d,0xe9008946091e,0xf1008b460a1f,0xf6008b460a20,0xf20089460920,0xfa008b460a21,0xff008b460a22,0x104008b460a23,0x108008b460a24,0x108008b450a25,0x10c0097450b25,0x1110097450b26,0x1160097450b27,0x11b0097450b28,0x1200097450b29,0x11c0097440b29,0x1210097440b2a,0x1250097440b2b,0x1210097430b2b,0x12600a2430c2b,0x12b00a3430c2c,0x13000a3430c2d,0x12c00a2420c2d,0x13100a2420c2e,0x13600a3420c2f,0x13200a2410c2f,0x13c00ae410d30,0x13c00a2410c31,0x13d00ad400d31,0x14300ad400d32,0x13e00ac3f0d32,0x14400ad3f0d33,0x14900ad3f0d34,0x14500ac3e0d34,0x14a00b73e0e34,0x14f00b73e0e35,0x14b00b63d0e35,0x15100b73d0e36,0x14c00b63c0e36,0x15200b63c0e37,0x14e00b53b0e37,0x15300b63b0e38,0x14f00b43a0e38,0x15500bf3a0f38,0x15a00bf3a0f39,0x15600be390f39,0x15800bd380f3a,0x15400bc370f3a,0x15a00bd370f3b,0x15f00c737103b,0x15b00c536103b,0x15600bb360f3b,0x15d00c435103c,0x15900c334103c,0x15f00c434103d,0x15b00c233103d]
  | 50 => #[0x15c00ca32113d,0x16300cb32113e,0x15f00c931113e,0x15a00c730113e,0x15600c52f113e,0x15d00c72f113f,0x15900c52e113f,0x15e00ce2e123f,0x15a00cb2d123f,0x15600c92c123f,0x15100c72b123f,0x15700cf2b133f,0x15200cd2a133f,0x14d00c42a123f,0x14e00ca29133f,0x14900c728133f,0x14500c427133f,0x14a00cc27143f,0x14600c926143f,0x13e00c626143e,0x13900c325143e,0x13400c024143e,0x12c00bc24143d,0x13100c324153d,0x12c00c023153d,0x12400bb23153c,0x11e00b822153c,0x11600b322153b,0x11000af21153b,0x11500b621163b,0x10c00b021163a,0x10300ab211639,0xfd00a6201639,0x10200ad201739,0xf800a7201738,0xf300a0201638,0xee00a0201737,0xe4009a201736,0xd90092201735,0xde0098201835,0xd30091201834,0xc80089201833,0xbc0080201832,0xb00077201831,0xa3006d201830,0xa80073201930,0xb1007b211930,0xa4007121192f,0x96006621192e,0x87005a21192d,0x77004d21192c,0x83005822192c,0x72004a22192b,0x660041221a2a,0x61003e231a29,0x4a002b231a28,0x440027241a27,0x1d000a241a26,0xc0002251a25,0x251a24,0x251b24,0x261b23,0x261b22,0x271b21]
  | 51 => #[0x271b20,0x281b1f,0x291b1e,0x291b1d,0x291c1d,0x2a1c1c,0x2a1c1b,0x2b1c1a,0x2c1c19,0x2c1c18,0x2d1c17,0x2e1c16,0x2e1d15,0xf000e54c2212,0x1230110502218,0x133011d51231a,0x13d012452231b,0x14b012f53231d,0x15a013954231f,0x1630140552320,0x1640142552420,0x173014b562422,0x178014f562423,0x1810155572424,0x18a015a582425,0x18f015d582426,0x1950160582427,0x1980162592427,0x19f0168592528,0x1a30167592429,0x1a8016d5a2529,0x1ad01705a252a,0x1b301725a252b,0x1bc01765b252c,0x1c101795b252d,0x1c7017b5b252e,0x1ca017d5c252e,0x1d0017f5c252f,0x1d101835c262f,0x1d701855c2630,0x1dd01875c2631,0x1e201885c2632,0x1eb018c5d2633,0x1f1018d5d2634,0x1f301925d2734,0x1f801945d2735,0x1fe01955d2736,0x20401975d2737,0x20a01985d2738,0x20801975c2738,0x20f019d5c2839,0x20d01985c2739,0x215019f5c283a,0x21b01a05c283b,0x219019f5b283b,0x21f01a05b283c,0x21f01a45a293c,0x22501a65a293d,0x22201a559293d,0x22901a659293e,0x22601a558293e,0x22801aa582a3e,0x22401a457293e,0x22c01aa572a3f]
  | 52 => #[0x22a01a9562a3f,0x22701a8552a3f,0x22501a7542a3f,0x22201a5532a3f,0x22501aa532b3f,0x22201a9522b3f,0x22001a7512b3f,0x21d01a6502b3f,0x21401a24f2b3e,0x21201a04e2b3e,0x21401a54e2c3e,0x21101a34d2c3e,0x208019f4c2c3d,0x205019d4b2c3d,0x1fc01984a2c3c,0x1f90196492c3c,0x1ef0191482c3b,0x1f10195482d3b,0x1ee0193472d3b,0x1e80190472d3a,0x1e5018e462d3a,0x1db0188452d39,0x1d10182442d38,0x1ce017f432d38,0x1c7017c432d37,0x1c40179422d37,0x1be0178422e36,0x1b40171412e35,0x1a9016a402e34,0x1a20165402e33,0x19e01623f2e33,0x197015d3f2e32,0x193015a3e2e32,0x18c01553e2e31,0x18401503e2e30,0x182014f3d2f30,0x17a014a3d2f2f,0x16f01413c2f2e,0x167013b3c2f2d,0x16301373b2f2d,0x15b01313b2f2c,0x153012c3b2f2b,0x14b01263b2f2a,0x13f011b3a2f29,0x140011d3a3029,0x13801173a3028,0x13001113a3027,0x12b010c393027,0x1230105393026,0x11a00fe393025,0x11200f8393024,0x10a00f1393023,0xfb00e4383022,0xf200dc383021,0xe900d5383020,0xe100ce38311f,0xd800c638311e,0xd700c538301e,0xcf00be38311d,0xc500b638311c,0xbc00ad38311b,0xb200a438311a,0xa7009b383119,0x9d0091383118]
  | 53 => #[0x920087383117,0x86007c383116,0x7a0071383115,0x790071393114,0x6d0065393113,0x6e0066393213,0x600059393212,0x50004a393211,0x3e0039393210,0x42003d3a320f,0x2c00273a320e,0x3a320d,0x3a320c,0x3a320b,0x3b320a,0x3b3209,0x3b3208,0x3c3307,0x3c3206,0x3c3306,0x3d3303,0x5e005d423605,0x770076433707,0x870086443708,0x8e008c443709,0x9d009a45370a,0xa300a045370b,0xb100ae46370c,0xb700b346370d,0xc400c047370e,0xcb00c647370f,0xd700d1483710,0xde00d7483711,0xea00e2493712,0xf500ed4a3713,0xfc00f34a3714,0x10700fd4b3715,0x10d01034b3716,0x11201074c3716,0x119010d4c3817,0x11f01134c3818,0x12301174d3718,0x12a011d4d3819,0x12e01214e3819,0x13501264e381a,0x13f012f4f381b,0x149013850381c,0x150013d50381d,0x15a014651381e,0x164014f52381f,0x16a0154523820,0x16e0157533820,0x174015c533821,0x1770160543821,0x17e0164543822,0x187016c553823,0x18e0171553824,0x1910174563824,0x19a017c573825,0x1a10180573826,0x1a40183583826,0x1aa0188583827,0x1ab0189583927,0x1b40191593928]
  | 54 => #[0x1ba0194593829,0x1be01985a3929,0x1c7019f5b392a,0x1cd01a35b392b,0x1d601aa5c392c,0x1e001b15d392d,0x1e901b75e392e,0x20401c9613931,0x20d01cf623932,0x21301d3623933,0x21c01d8633934,0x22501dd643935,0x22f01e5653a36,0x22e01e2653936,0x23801ea663a37,0x24101ef673a38,0x24901f3683a39,0x25201f8693a3a,0x27602096a3b3f,0x26d0205693b3e,0x2650201683b3d,0x2620200673b3d,0x25c01fd673b3c,0x25a01fb663b3c,0x25301f9663b3b,0x23f01ee633b39,0x24001f0633c39,0x23701eb623c38,0x22e01e6613c37,0x22d01e3613b37,0x22c01e4603c37,0x22501e0603c36,0x21c01da5f3c35,0x21a01d85e3c35,0x21301d55e3c34,0x21001d25d3c34,0x20a01ce5d3c33,0x20101c85c3c32,0x1f701c25b3c31,0x1f401bf5a3c31,0x1ee01bb5a3c30,0x1eb01b9593c30,0x1e401b4593c2f,0x1db01ad583c2e,0x1d101a6573c2d,0x1cb01a2573c2c,0x1c8019f563c2c,0x1be0198553c2b,0x1b80193553c2a,0x1b50190543c2a,0x1ae018b543c29,0x1a40183533c28,0x19a017b523c27,0x1940176523c26,0x1900173513c26,0x186016b503c25,0x1800166503c24,0x175015d4f3c23,0x16f01584f3c22,0x16b01544e3c22,0x164014f4e3c21,0x15a01464d3c20,0x15301404d3c1f,0x14f013c4c3c1f]
  | 55 => #[0x14901374c3c1e,0x14501334b3c1e,0x13e012d4b3c1d,0x13701284b3c1c,0x12c011e4a3c1b,0x11a010e493c19,0x1e401ab4d3b34,0x1ee01b24e3b35,0x1f801b94f3b36,0x1fa01bb503b36,0x20201c0503b37,0x20b01c6513b38,0x20e01c8523b38,0x21501cc523b39,0x21801ce533b39,0x22101d4543b3a,0x22b01da553b3b,0x22d01dc563b3b,0x23701e2573b3c,0x23901e4583b3c,0x24001e7583b3d,0x24201e9593b3d,0x24501eb5a3b3d,0x24e01f05b3b3e,0x25001f15c3b3e,0x25301f35d3b3e,0x26001fb603b3f,0x25f01f7603a3f,0x26101f9613a3f,0x26301fa623a3f,0x26501fc633a3f,0x25f01f9633a3e,0x26101fb643a3e,0x25a01f8643a3d,0x25401f5643a3c,0x24d01f2643a3b,0x23f01ea643939,0x24001ed643a39,0x23801e7643938,0x23201e4643937,0x22901df633936,0x1fe01c6613930,0x1f501c060392f,0x1ee01bc60392e,0x1e501b65f392d,0x1e401b45f382d,0x1d501a95e382b,0x1c6019f5d3829,0x1bd01985c3828,0x1ad018c5b3826,0x17c0165573820,0x116010c4e3715,0xd100cd49370e,0xb200af47360b,0x810080443607,0x3d3503,0x3c3504,0x3a3507,0x38350a,0x37350c,0x36350d,0x35350e,0x343510,0x343410]
  | 56 => #[0x333512,0x323413,0x323414,0x313415,0x313416,0x303417,0x29001f303418,0x2e00242f3419,0x4c00402f341a,0x3400292e341a,0x5000442e341b,0x6500582e341c,0x5500482d341c,0x6700592d331d,0x7b006b2d341e,0x7d006d2c331f,0x8d007b2c3320,0x9b00882c3321,0xa900952c3322,0xa0008c2b3322,0xad00982b3323,0xba00a32b3324,0xc600ae2b3325,0xca00b12a3326,0xd600bc2a3327,0xe100c62a3328,0xe000c32a3228,0xec00cf2a3329,0xf500d62a322a,0x10000df2a322b,0x10a00e82a322c,0x11400f02a322d,0x11e00f82a322e,0x12801002a322f,0x13201082a3230,0x13b010f2a3231,0x14301142a3132,0x14c011b2a3133,0x15a01262b3134,0x163012d2b3135,0x16c01342b3136,0x17001382c3136,0x179013e2c3137,0x18001412c3038,0x18201442c3138,0x18601482d3138,0x18d014b2d3039,0x19501512d303a,0x19901542e303a,0x1a101592e303b,0x1a5015d2f303b,0x1ae01622f303c,0x1b1016530303c,0x1b5016831303c,0x1bd016d31303d,0x1bb016a312f3d,0x1be016d322f3d,0x1c20170332f3d,0x1ca0175332f3e,0x1cd0177342f3e,0x1d1017a352f3e,0x1dc0181362f3f,0x1e00183382e3f,0x1e40185392e3f]
  | 57 => #[0x1e701883a2e3f,0x1ea018a3b2e3f,0x1ed018d3c2e3f,0x1ee018b3d2d3f,0x1f1018e3e2d3f,0x1ed018d3f2d3e,0x1f0018f402d3e,0x1f30191412d3e,0x1ec018d412d3d,0x1ef0190422d3d,0x1ed018c422c3d,0x1ef018e432c3d,0x1e8018a432c3c,0x1eb018d442c3c,0x1ee018f452c3c,0x1e7018b452c3b,0x1ea018d462c3b,0x1e6018c472c3a,0x1e40188472b3a,0x1e00187482b39,0x1dc0186492b38,0x1d50183492b37,0x1d801854a2b37,0x1d101824a2b36,0x1cd01814b2b35,0x1c7017d4b2b34,0x1c5017a4b2a34,0x1c8017c4c2a34,0x1c101794c2a33,0x1bb01764c2a32,0x1b401724c2a31,0x1b701754d2a31,0x1b101714d2a30,0x1aa016d4d2a2f,0x1a9016b4d292f,0x1a4016a4d2a2e,0x1a201674d292e,0x19f01664e292d,0x19901624e292c,0x192015f4e292b,0x18c015b4e292a,0x18601574e2929,0x17f01534e2928,0x178014d4e2827,0x17201494e2826,0x16c01454e2825,0x16501414e2824,0x15f013d4e2823,0x15901394e2822,0x14f01314d2821,0x14e012f4d2721,0x149012d4d2820,0x14301284d281f,0x14201274d271f,0x13c01224d271e,0x136011e4d271d,0x12c01164c271c,0x12601114c271b,0x120010d4c271a,0x11a01084c2719,0x11000ff4b2718,0x10a00fb4b2717,0x10900fa4b2617,0x10300f54b2616]
  | 58 => #[0xf800eb4a2615,0xf300e74a2614,0xe700dd492613,0xe200d8492612,0xdc00d3492611,0xd000c8482610,0xcb00c448260f,0xca00c348250f,0xb800b347250d,0xb300ae47250c,0xa600a246250b,0x930090452509,0x7e007c442407,0x3c2303,0x3a2306,0x36220b,0x34220e,0xe30093121a3d,0xdd008c12193d,0xe9009412193e,0xf0009a13193e,0xfb00a113193f,0xfb009f14183f,0x10200a415183f,0x10800a916183f,0x10200a216173f,0x10800a717173f,0x10e00ab18173f,0x10800a418163f,0x10400a319163e,0x10a00a71a163e,0x10f00ac1b163e,0x10600a61b163d,0x10600a41c153d,0x10c00a81d153d,0x10200a31d153c,0x10800a71e153c,0x10e00ab1f153c,0x10400a61f153b,0x10a00ab20153b,0x10500a320143b,0x10a00a821143b,0x10100a321143a,0x10700a722143a,0xfe00a2221439,0x10400a7231439,0x10100a6241438,0xfe00a5251437,0xf9009f251337,0xff00a3261337,0xf6009e261336,0xfc00a3271336,0xf900a3281335,0xeb0097281234,0xf700a2291334,0xef009b2a1233,0xf500a02b1233,0xed009c2b1232,0xe400972b1231,0xeb009c2c1231,0xe9009c2d1230,0xe200962e112f,0xe000962f112e,0xdf009730112d]
  | 59 => #[0xd6009230112c,0xdd009731112c,0xd5009331112b,0xdc009832112b,0xd4009332112a,0xcf008d32102a,0xce008e331029,0xce008f341028,0xc5008b341027,0xc5008c351026,0xb90081350f25,0xc4008d361025,0xbc0088361024,0xc00089370f24,0xb90085370f23,0xb10080370f22,0xb10082380f21,0xa9007d380f20,0xb20084390f20,0xaa007f390f1f,0xa6007a390e1f,0xa7007c3a0e1e,0xa000783a0e1d,0x9800733a0e1c,0xa1007b3b0e1c,0x9900763b0e1b,0x9200713b0e1a,0x9b00793c0e1a,0x9400743c0e19,0x8c006f3c0e18,0x84006a3c0e17,0x8100663c0d17,0x8c006f3d0d17,0x85006a3d0d16,0x7d00653d0d15,0x75005f3d0d14,0x7a00653e0d13,0x72005f3e0d12,0x70005c3e0c12,0x6a005a3e0d11,0x6000503e0c10,0x6700583f0c0f,0x6000533f0c0e,0x58004d3f0c0d,0x5000463f0c0c,0x4800403f0c0b,0x3f00383f0c0a,0x3d00363f0b0a,0x44003f400b08,0x3d0038400b07,0x350032400b06,0x2e002b400b05,0x260024400b04,0x1e001d400b03,0x150015400b02,0x150014400a02,0xb000b400a01,0x400a00,0x3e0904,0x3e0905,0x3d0907,0x3d0908,0x3d0909,0x3d090a]
  | 60 => #[0x3c080a,0x3c080b,0x3c080c,0x3b080d,0x3b080e,0x3b080f,0x3a070f,0x3a0810,0x3a0811,0x390712,0x390713,0x380714,0x380715,0x370715,0x370716,0x370717,0x360617,0x360618,0x360619,0x350619,0x35061a,0x34061b,0x34061c,0x33061c,0x33061d,0x33061e,0x32061e,0x32051f,0x31051f,0x310520,0x300521,0x300522,0x2f0522,0x2e0523,0x2e0423,0x2e0424,0x2d0425,0x2c0425,0x2c0426,0x2c0427,0x2b0427,0x2b0428,0x2a0428,0x2a0429,0x290429,0x29032a,0x28032a,0x28032b,0x27032b,0x27032c,0x26032d,0x25032d,0x25022e,0x25032e,0x24032f,0x24022f,0x23022f,0x230230,0x220231,0x210231,0x210232,0x200233,0x200133,0x1f0133]
  | 61 => #[0x1f0134,0x1e0134,0x1e0135,0x1d0135,0x1c0136,0x1c0036,0x1b0137,0x1b0037,0x1a0038,0x190038,0x190039,0x180039,0x18003a,0x17003a,0x16003b,0x15003b,0x15003c,0x14003c,0x13003c,0x13003d,0x12003d,0x11003e,0x220527,0x240525,0x240524,0x250623,0x260622,0x270621,0x280620,0x28061f,0x2a061e,0x2a061d,0x2b071c,0x2c071b,0x2c071a,0x2e0719,0x2e0718,0x2f0717,0x2f0817,0x300816,0x300715,0x310815,0x320814,0x320813,0x330812,0x340811,0x340810,0x350910,0x35090f,0x36090e,0x38090c,0x38090b,0x390a0a,0x3a0908,0x3b0a07,0x3c0a05,0x3f003e410b04,0x40003e410c04,0x5f005a420c07,0x74006d430c09,0x790070430c0a,0x89007f440d0b,0x8d0080440c0c,0x8d0082440d0c]
  | 62 => #[0x920085440d0d,0x9f008f450d0e,0xa40092450d0f,0xa90094450d10,0xae0096450d11,0xb4009c450e12,0xbb00a2460e12,0xc000a4460e13,0xc500a7460e14,0xca00a9460e15,0xcf00aa460e16,0xd400ac460e17,0xd900ae460e18,0xde00af460e19,0xe000b5460f19,0xe500b7460f1a,0xea00b8460f1b,0xef00ba460f1c,0xf500bb460f1d,0xfa00bd460f1e,0x10100c546101f,0x10700c6461020,0x10400bf460f20,0x10c00c7461021,0x11100c9461022,0x11700ca461023,0x11c00cb461024,0x11d00ca451025,0x12000d1451125,0x12500d3451126,0x12b00d4451127,0x13000d5451128,0x13600d6451129,0x13200d4441129,0x13700d544112a,0x13d00d644112b,0x13900d443112b,0x13c00dc43122b,0x14100dd43122c,0x14700de43122d,0x14300dd42122d,0x14900de42122e,0x14f00df42122f,0x14b00dd41122f,0x15400e6411330,0x15600df411231,0x15600e6401331,0x15c00e7401332,0x15800e53f1332,0x15e00e63f1333,0x16400e73f1334,0x16000e53e1334,0x16300ed3e1434,0x16900ef3e1435,0x16500ed3d1435,0x16b00ee3d1436,0x16700ec3c1436,0x16d00ee3c1437,0x16900ec3b1437,0x17000ed3b1438,0x16c00eb3a1438,0x17000f33a1538,0x17600f53a1539,0x17200f3391539]
  | 63 => #[0x17400f238153a,0x17000f037153a,0x17700f237153b,0x17300f036153b,0x17a00f735163c,0x17600f534163c,0x17c00f734163d,0x17800f533163d,0x17400f232163d,0x17900fa32173d,0x18000fc32173e,0x17700f231163e,0x17c00fa31173e,0x17800f730173e,0x17400f52f173e,0x17b00f72f173f,0x17700f52e173f,0x17b00fc2e183f,0x17700f92d183f,0x17300f72c183f,0x16f00f42b183f,0x16b00f22a183f,0x16f00f82a193f,0x16b00f529193f,0x16600f228193f,0x16200ef27193f,0x15e00ec26193f,0x15600e926193e,0x15a00ef261a3e,0x15500eb251a3e,0x15100e8241a3e,0x14800e4241a3d,0x14400e0231a3d,0x14800e6231b3d,0x13f00e1231b3c,0x13a00dd221b3c,0x13100d8221b3b,0x12c00d4211b3b,0x12300ce211b3a,0x12700d4211c3a,0x11e00ce211c39,0x11800c9201c39,0x10e00c3201c38,0x10400bc201c37,0xfa00b5201c36,0xfe00ba201d36,0xf400b3201d35,0xe900ab201d34,0xde00a3201d33,0xd3009b201d32,0xd700a0201e32,0xcb0097201e31,0xbf008d201e30,0xc70094211e30,0xba008a211e2f,0xad0080211e2e,0xa00075211e2d,0x95006e211f2c,0x9f0077221f2c,0x91006b221f2b,0x81005d221f2a,0x7c005a231f29,0x69004a231f28,0x640046241f27]
  | 64 => #[0x4d0032241f26,0x530038242026,0x4d0034252025,0x2d0019252024,0x230011262023,0x262022,0x272021,0x28211f,0x29211e,0x29211d,0x2a211c,0x2a211b,0x2c2218,0x2d2217,0x2e2216,0x2e2215,0xf300e94c2712,0x1270116502718,0x137012351281a,0x140012a52271b,0x141012b52281b,0x150013753281d,0x15f014254281f,0x1680149552820,0x1770154562822,0x17d0159562923,0x1870160572924,0x1900166582925,0x195016a582926,0x19b016d582927,0x19e0170592927,0x1a40173592928,0x1aa0176592929,0x1ad01795a2929,0x1b4017e5a2a2a,0x1b8017e5a292b,0x1ba01815a2a2b,0x1c301875b2a2c,0x1c801895b2a2d,0x1ce018c5b2a2e,0x1d1018e5c2a2e,0x1d701915c2a2f,0x1dd01945c2a30,0x1e4019a5c2b31,0x1ea019c5c2b32,0x1f301a05d2b33,0x1f901a35d2b34,0x1ff01a55d2b35,0x20501a75d2b36,0x20b01a95d2b37,0x20d01ad5d2c37,0x21301af5d2c38,0x21101ae5c2c38,0x21701b05c2c39,0x21d01b25c2c3a,0x22301b35c2c3b,0x22101b25b2c3b,0x22301b65b2d3b,0x22901b85b2d3c,0x22701b75a2d3c,0x22d01b95a2d3d,0x22a01b7592d3d,0x23101b9592d3e,0x22e01b8582d3e]
  | 65 => #[0x23001bc582e3e,0x22e01bb572e3e,0x23401bd572e3f,0x23201bc562e3f,0x23001ba552e3f,0x22d01b9542e3f,0x22b01b7532e3f,0x22d01bc532f3f,0x22a01ba522f3f,0x22801b8512f3f,0x22501b7502f3f,0x21c01b34f2f3e,0x21a01b14e2f3e,0x21c01b54e303e,0x21901b34d303e,0x21001ae4c303d,0x20d01ac4b303d,0x20301a74a303c,0x20101a549303c,0x1f7019f48303b,0x1f901a348313b,0x1f601a147313b,0x1ec019b46313a,0x1e20195453139,0x1d8018e443138,0x1d5018c433138,0x1ce0187433137,0x1cb0185423137,0x1c30181423136,0x1b90179413135,0x1bb017c413235,0x1b00174403234,0x1a90170403233,0x1a5016c3f3233,0x19d01673f3232,0x19a01643e3232,0x192015f3e3231,0x18a015a3e3230,0x18701563d3230,0x17f01503d322f,0x17301473c322e,0x17501493c332e,0x16d01433c332d,0x16b01413c322d,0x16801403b332d,0x161013a3b332c,0x15901343b332b,0x151012d3b332a,0x14401233a3329,0x13c011c3a3328,0x13401163a3327,0x12f0111393327,0x126010a393326,0x11e0103393325,0x11600fc393324,0x11700fe393424,0x10e00f7393423,0xff00e8383322,0x10000ea383422,0xf700e2383421,0xee00da383420,0xe500d238341f,0xdc00ca38341e,0xd200c238341d]
  | 66 => #[0xc900ba38341c,0xbf00b138341b,0xb500a838341a,0xaa009e383419,0xa00095383418,0xa10096383518,0x96008b383517,0x890080383416,0x8a0081383516,0x7e0075383515,0x7d0075393514,0x710069393513,0x63005c393512,0x54004e393511,0x42003d393510,0x4500403a350f,0x30002c3a350e,0x3a350d,0x3a350c,0x3a350b,0x3b350a,0x3b3509,0x3b3608,0x3c3607,0x3c3606,0x3d3603]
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
  k < 4250 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 26, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4250) : validPacked i := by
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
  have hh := validCert_4224 ⟨i-4224,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,73,640,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x1900180017001600160015001400140013001200110010000f000e000e000d,0x260025002400240023002200210020001f001f001e001d001c001b001b001a,0x340033003200310030002f002f002f002e002d002c002b002a002900280027,0x4200410040003f003e003d003c003b003a0039003800370036003600360035,0x4b004a004a004a004900490048004700470046004600460045004400430043,0x55005400540054005300520052005100500050004f004e004d004c004b004b,0x5c005b005a005a005a00590059005900580058005700570057005600560056,0x5e005e005e005e005e005e005e005e005e005d005d005d005d005c005b005c,0x60005c005f005e005e005e005e005e005e005e005e005e005e005e005e005e,0x650065006400630063006300620062006200610061006000600060005c0060,0x6c006c006c006b006b006b006a006900690069006800670067006700660065,0x75007500750074007400730072007100710070006f006e006e006d006d006d,0x810080007f007e007d007c007b007a00790078007800770077007700760076,0x8c008b008a0089008800880087008600850084008400830083008200820081,0x9900980097009600960095009500940093009200910090008f008e008e008d,0xa500a400a300a300a200a100a100a0009f009f009e009d009d009c009b009a,0xb300b200b100b000b000af00ae00ad00ac00ab00aa00a900a800a800a700a6,0xbe00bd00bc00bc00bb00ba00ba00b900b800b700b700b700b600b500b500b4,0xc800c700c700c600c600c500c400c400c300c200c200c100c000bf00bf00be,0xd300d200d100d100d000cf00cf00ce00ce00cd00cc00cc00cb00ca00ca00c9,0xdd00dc00dc00db00db00da00da00d900d800d800d700d600d500d400d400d3,0xe600e500e400e400e300e300e200e200e100e100e000e000df00de00de00de,0xf000f000ef00ef00ef00ee00ee00ed00ec00eb00ea00ea00e900e800e700e7,0xf900f900f800f800f700f700f700f600f600f500f400f400f300f200f200f1,0x10201010101010101000100010000ff00fe00fe00fd00fd00fc00fb00fb00fa,0x109010901090108010801070106010601060105010501050104010301020102,0x10f010e010d010d010d010c010c010c010c010b010b010b010a010a010a010a,0x11401140114011401130113011201120112011201120111010f01100110010f,0x119011901180118011801180117011701170117011601160116011601150114,0x11e011e011e0071011d011d011c011c011b011b011b011a011a011a011a0119,0x1270127012701260125012501250124012401230122012101210120011f011f,0x1310130012f012e012e012d012d012c012b012b012b012a0129012901290128,0x13b013a01390138013801370137013601350135013401340133013201320131,0x14a01490148014701460145014501440143014201410140013f013e013d013c,0x15801570156015501540153015201510150014f014f014e014d014c014c014b,0x16501650164016301620161016101610160015f015e015d015c015b015a0159,0x1720171017101700170016f016e016e016d016c016b016a0169016801670166,0x17f017e017d017c017b017a017a017901780177017601760175017401740173,0x18901880187018701860185018501840184018301820182018101800180017f,0x194019301920191019101900190018f018f018e018e018d018c018b018b018a,0x19c019c019b019b019b019a019a019901990198019801970196019501950195,0x1a301a301a201a201a201a101a101a101a001a001a0019f019f019e019d019d,0x1ad01ac01ac01ac01ab01aa01aa01a901a801a701a601a601a501a501a401a3,0x1b401b301b301b201b201b101b001b001b001af01af01af01af01ae01ae01ad,0x1ba01ba01b901b901b901b801b801b801b701b701b601b601b601b501b501b5,0x1c201c101c001c001c001bf01bf01be01bd01bd01bc01bc01bc01bb01bb01ba,0x1cb01ca01ca01ca01c901c801c701c701c701c701c601c501c401c401c401c3,0x1d101d001d001d001cf01cf01cf01ce01ce01ce01cd01cd01cd01cc01cb01cb,0x1db01db01da01d901d801d801d701d601d601d501d501d501d401d401d301d2,0x1e301e301e201e201e101e101e001e001df01df01de01de01dd01dd01dc01dc,0x1ed01ed01ec01ec01eb01ea01ea01e901e901e801e801e701e601e601e501e4,0x1f801f801f701f701f601f501f501f401f301f301f201f201f101f001ef01ee,0x206020502040203020202020201020001ff01fe01fe01fd01fc01fb01fa01f9,0x21502140213021202110210020f020e020d020c020c020b020a020902080207,0x2230222022202210220021f021e021d021c021b021a02190218021702170216,0x230022f022f022e022d022c022b022a022a0229022802270226022502250224,0x23d023c023c023b023a02390239023802370236023502340233023202320231,0x24c024b024a02490248024802470246024502440243024202410240023f023e,0x25802570256025602550254025402530253025202510250024f024e024d024c,0x26202610261026102600260025f025f025e025d025d025c025b025a025a0259,0x26b026b026b026a026902690269026802670267026602650264026302630263,0x272027202710271027102700270026f026f026f026e026e026e026d026c026b,0x276027502750275027502750274027402740274027402740274027302720273,0x27b027b027a0279027902790278027802780278027702760276027602760276,0x28302820281028102810280027f027f027e027e027e027d027c027c027b027b,0x28e028d028d028c028b028a0289028902880287028702860285028402840284,0x2980297029702960295029402940293029202920291029102900290028f028e,0x2a402a302a302a202a202a102a0029f029e029d029c029b029a029a02990299,0x2af02ae02ae02ad02ac02ac02ab02ab02aa02a902a802a802a702a602a502a4,0x2bb02ba02b902b802b702b602b602b502b402b402b402b302b202b102b002af,0x2c702c602c602c502c402c402c302c202c202c102c002bf02be02bd02bd02bc,0x2d402d302d202d102d002d002cf02ce02cd02cd02cc02cc02cb02ca02c902c8,0x2dc02db02db02da02d902d802d802d702d702d602d402d402d502d502d502d5,0x2e902e802e702e602e502e402e402e302e302e202e102e102e002df02de02dd,0x2f602f502f402f302f202f202f102f002ef02ee02ed02ec02eb02eb02ea02ea,0x30203010300030002ff02fe02fe02fd02fd02fc02fb02fa02f902f902f802f7,0x30d030d030c030c030b030b030a030903080307030603050304030403030303,0x31a031903190318031703160315031403140313031203110310030f030e030e,0x326032603250324032303230322032103210320031f031e031d031d031c031b,0x32f032f032f032e032e032d032c032b032b032b032a03290328032803270326,0x334033503340334033303330333033303320332033103310331033003300330,0x337033703370337033703370336033603360336033603360336033603350334,0x33c033b033b033b033b033a033a033903390339033903380338033903380337,0x3420341034103410340034003400340033f033e033e033e033d033d033c033c,0x34a034a034a0349034803470347034603450345034503440344034403430342,0x35503540354035303520351035103500350034f034e034d034d034c034b034b,0x360035f035e035d035d035c035c035b035b035a035a03590358035703570356,0x36e036d036c036b036a03690368036703660365036503640363036203610361,0x37d037c037b037a03790379037803770376037503740373037203710370036f,0x38b038a038a03890388038703860385038403840383038203810380037f037e,0x397039603950394039303920392039103900390038f038e038e038d038c038c,0x3a503a403a403a303a203a103a0039f039e039e039d039c039b039a03990398,0x3b303b203b103b003b003af03ae03ae03ad03ac03ab03aa03a903a803a703a6,0x3c003bf03be03bd03bc03bc03bb03ba03b903b803b803b703b703b603b503b4,0x3cb03ca03c903c903c803c703c603c603c503c403c403c303c303c203c103c0,0x3d503d503d403d403d403d303d203d103d103d003cf03cf03ce03cd03cc03cc,0x3df03de03dd03dc03dc03db03da03da03d903d903d803d803d803d703d603d6,0x3e803e703e603e603e603e603e503e403e303e203e103e003e003e003df03df,0x3f103f103f003ef03ee03ee03ed03ed03ec03ec03eb03eb03ea03ea03e903e9,0x3f903f903f803f803f803f703f603f503f503f403f303f303f303f303f203f2,0x4010401040003ff03ff03ff03fe03fe03fe03fe03fd03fc03fb03fb03fa03f9,0x407040704070406040604060405040504040404040304030402040204010401,0x41104110410040f040f040f040f040e040e040d040c040b040a040904090408,0x419041904190418041704170416041504150414041404130413041304120412,0x42204220422042104200420041f041f041e041d041c041c041b041b041a041a,0x42e042d042c042b042a042a0429042904280427042704260426042504240423,0x4390438043704360435043504340433043304320432043104300430042f042e,0x44604450445044404430442044204410440043f043e043d043c043b043b043a,0x45404530452045104500450044f044e044d044c044c044b044a044904480447,0x46204610460045f045e045d045c045b045a0459045904580457045604550455,0x47204710470046f046e046d046c046b046a0469046804670466046504640463,0x47e047d047c047b047b047a047a047904780477047704760476047504740473,0x48a0489048804870486048504850484048404830482048204810480047f047f,0x49404940493049304930492049104900490048f048f048e048d048c048c048b,0x49d049d049c049b049a04990499049904990498049704960496049504950495,0x4a504a404a404a404a404a304a304a304a304a004a204a104a0049f049e049e,0x4ac04ab04ab04aa04aa04aa04aa04a904a904a904a804a804a804a704a604a5,0x4b204b204b104b004b004b004b004af04af04af04af04ae04ae04ae04ad04ac,0x4b804b804b704b704b604b604b604b504b504b504b404b404b404b404b304b3,0x4c004bf04be04bd04bd04bd04bc04bc04bb04bb04ba04b904b904b904b804b8,0x4ca04c904c804c704c604c604c504c504c404c304c304c204c204c204c104c0,0x4d404d404d304d204d104d004d004cf04cf04ce04cd04cd04cc04cc04cb04ca,0x4df04de04dd04dd04dc04db04da04d904d904d804d704d704d604d604d504d5,0x4ea04e904e904e804e804e704e604e504e404e404e404e304e204e104e004e0,0x4f504f404f404f304f204f204f104f104f004ef04ef04ee04ed04ed04ec04eb,0x50205010501050004ff04fe04fe04fd04fc04fc04fb04fa04f904f804f704f6,0x50e050d050c050b050b050a05090508050705060505050405030502]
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

def localPhase1 : Phase := ⟨293,73,704,64⟩
def refs1 : Array ℕ := #[0x51b051a0519051905180517051605150514051305130512051105110510050f,0x5280527052605250525052405230523052205210520051f051e051d051d051c,0x535053405330533053205310530052f052e052e052d052c052b052a052a0529,0x54205410540053f053e053d053d053d053c053b053a05390538053705370536,0x550054f054e054d054c054b054b054a05490548054705460545054505440543,0x559055805580558055705570556055505550554055405540553055205510551,0x660560056005600068055f055f006a055e055e055d055d055c055b055a0559,0x60006005630563056300620062006205620562006400640064056105610561,0x565056505650565056505650566056505650564056405640564006000600060,0x568056805670565056505650565056505650565056505650565056505650565,0x56d056d056c056b056b056b056a056a056a0569056905680568056805680568,0x5760575057505740574057305720571057105710570056f056f056f056e056d,0x57e057e057e057d057d057c057c057b057b057b057a05790579057705780577,0x58a0589058805870586058505840583058205810581058005800580057f057f,0x595059405930592059105910590058f058e058d058d058c058c058b058b058a,0x9905a0059f00960096059e059e059d059c059b059a05990598059705970596,0xa500a400a300a300a200a100a100a0009f009f009e009d009d009c009c009a,0xb300b200b100b000b000af00ae00ad00ac00ab00aa00a900a800a800a700a6,0xbe00bd00bc00bc00bb00ba00ba00b900b800b700b700b700b600b500b500b4,0xc800c700c700c600c600c500c400c400c300c200c200c100c000bf00bf00be,0xd300d200d100d100d000cf00cf00ce00ce00cd00cc00cc00cb00ca00ca00c9,0xdd00dc00dc00db00db00da00da00d900d800d800d700d600d500d400d400d3,0xe600e500e400e400e300e300e200e200e100e100e000e000df00de00de00de,0xf005a100ef00ef00ef00ee00ee00ed00ec00eb00ea00ea00e900e800e700e7,0x5a805a805a705a705a605a605a605a505a505a405a300f400f305a205a200f1,0x5b105b005b005b005af05af05af05ae05ad05ad05ac05ac05ab05aa05aa05a9,0x5b805b805b805b705b705b605b505b505b505b405b405b405b305b205b105b1,0x5bf05be05be05be05be05bd05bd05bc05bc05bb05ba05ba05b905b905b905b9,0x5c205c205c205c205c105c105c005c005c005c005c005c005bf05bf05bf05bf,0x5c805c705c605c605c605c605c505c505c505c505c405c405c405c405c305c2,0x5560556055605cd05cc05cc05cb05cb05ca05ca05ca05c905c905c905c905c8,0x5d305d405d305d205d105d105d105d005d005cf05cf0554055405ce05550555,0x5de05dd05dc05db05db05da05da05d905d805d805d805d705d605d605d605d5,0x5e805e805e705e605e605e505e405e305e205e205e105e105e005df05df05de,0x5f705f605f505f405f305f205f205f105f005ef05ee05ed05ec05eb05ea05e9,0x60506050604060306020601060005ff05fe05fd05fc05fb05fa05f905f905f8,0x60f060f060e060d060c050f050f050f05100511060b060a0609060806070606,0x61c061b061b061a061a06190618061806170616061506140613061206110610,0x62b062a06290628062706260626062506240623062206210620061f061e061d,0x63506340633063306320631063106300630062f062e062e062d062c062c062b,0x640063f063f063e063e063d063c063b063b063a063a06390638063706370636,0x648064806470647064706460646064506450644064406430642064106410641,0x650064f064e064e064e064d064d064d064c064c064c064b064b064a06490649,0x658065706570657065606550655065506540653065306530652065206510650,0x65f065e065e065d065d065d065c065c065c065b065b065b065b065a06590658,0x666066606650665066506640664066406630663066206620662066106600660,0x66e066e066d066d066d066c066c066b066a066a066906690669066806670666,0x67806770677067706760675067406740674067406730672067106710670066f,0x67e067d067d067d067c067c067c067b067b067b067a067a067a067906780678,0x68906880687068606850685068406830683068206820682068106810680067f,0x69206920691069106900690068f068f068e068e068d068d068c068c068b068a,0x69d069d069c069b069a06990698069706970696069606950694069406940693,0x6a806a806a706a706a606a506a406a306a206a206a106a106a0069f069f069e,0x6b506b406b406b306b206b206b106b006af06ae06ad06ac06ab06aa06aa06a9,0x6c306c206c206c106c006bf06be06bd06bc06bb06bb06ba06b906b806b706b6,0x6d206d106d006cf06ce06ce06cd06cc06cb06ca06c906c806c706c606c506c4,0x6df06de06de06dd06dc06db06da06d906d906d806d706d606d506d406d406d3,0x6ec06eb06eb06ea06e906e806e806e706e606e506e406e306e206e106e106e0,0x6fb06fa06f906f806f706f706f606f506f406f306f206f106f006ef06ee06ed,0x70707060705070507040703070207010701070006ff06fe06fd06fc06fc06fb,0x71207110711071107100710070f070f070e070d070c070b070a070907090708,0x71c071c071b071a071907190719071807170717071707160715071407130713,0x722072207220722072207210720071f071f071f071e071e071e071d071d071c,0x727072607260726072607260725072507250725072407240724072307220723,0x72d072d072c072b072b072a0729072907290729072907280728072807270727,0x7360735073407340734073307320732073107310730072f072e072e072d072d,0x743074207410740073f073e073d073d073c073b073b073a0739073807370737,0x74e074d074d074c074b074a074a074907480747074607460745074507440743,0x75a0759075807570757075607560755075407530752075107500750074f074f,0x76607650765076407630763076207610760075f075e075e075d075c075b075a,0x77207710770076f076e076d076d076c076b076b076b076a0769076807670766,0x77e077d077d077c077b077b077a077907790778077707760775077407740773,0x78b078a0789078807870787078607850784078407830783078207810780077f,0x7930792079207910790078f078f078e078e078d078b078b078c078c078c078c,0x7a0079f079f079e079d079c079b079a079a0799079807980797079607950794,0x7ad07ac07ab07aa07a907a907a807a707a607a507a407a307a207a207a107a1,0x7ba07b907b807b807b707b607b507b407b407b307b207b107b007b007af07ae,0x7c607c507c407c407c307c307c207c107c007bf07be07bd07bc07bc07bb07bb,0x7d407d307d307d207d107d007cf07ce07ce07cd07cc07cb07ca07c907c807c7,0x7e107e107e007df07de07de07dd07dc07dc07db07da07d907d807d707d607d5,0x7e807e807e807e707e707e607e607e507e507e507e407e307e207e207e207e1,0x7ed07ed07ed07ed07ec07ec07ec07ec07eb07eb07ea07ea07ea07e907e907e9,0x7ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ed07ed,0x33c033b033b033b033b033a033a0339033903390339033903390339033907ee,0x7f107f0034107f007ef034003400340033f033e033e033e033d033d033c033c,0x7fb07fa07fa07f907f807f707f707f607f507f507f407f307f307f307f207f1,0x808080708070806080508040803080208020801080007ff07ff07fe07fd07fc,0x814081308120811081108100810080f080f080e080d080c080b080a080a0809,0x82108200820081f081e081d081c081b081a0819081908180817081608150815,0x830082f082e082d082c082c082b082a08290828082708260825082408230822,0x83f083e083e083d083c083b083a083908380837083608350834083308320831,0x84a084908480847084608450845084408430843084308420842084108400840,0x8590858085808570856085508540853085208510850084f084e084d084c084b,0x8650864086308620862086108600860085f085e085e085d085c085c085b085a,0x87208710870086f086e086e086d086c086b086a086a08690869086808670866,0x87d087c087b087b087a08790878087808770876087608750875087408730872,0x887088708860886088608850884088308830882088108810880087f087e087e,0x8910890088f088e088e088d088c088c088b088b088a088a088a088908880888,0x898089708960896089608960895089508940894089308920892089208910891,0x8a308a308a208a108a008a0089f089f089e089e089d089c089b089a08990899,0x8aa08aa08a908a908a908a808a708a608a608a608a508a508a508a508a408a4,0x8b108b108b008af08af08af08ae08ae08ae08ae08ad08ac08ab08ab08ab08aa,0x8b808b808b708b608b608b608b508b508b408b408b308b308b208b208b108b1,0x8c008c008c008bf08bf08bf08be08bd08bd08bc08bb08bb08ba08ba08ba08b9,0x8c808c808c808c708c608c608c608c508c508c408c308c208c208c208c108c1,0x8d208d208d108d008cf08cf08ce08ce08cd08cc08cb08cb08ca08ca08c908c9,0x8dc08db08db08da08d908d908d808d808d708d608d608d508d508d408d408d3,0x6da08e708e608e508e408e408e308e208e208e108e008df08de08de08dd08dc,0x8f308f208f106cf06d008f008f008ef08ee08ed08ec08eb08ea08e908e806d9,0x8fd08fc06c008fb08fa06c206c306c406c508f908f908f808f708f608f508f4,0x90a0909090809070906090509040903090209010901090006ba08ff08fe08fe,0x91a0919091809170916091509140913091209110910090f090e090d090c090b,0x92509240924092309230922092209210920091f091e091d091d091c091c091b,0x930092f092f092e092d092c092c092b092b092a092909290928092709260926,0x93b093b093a093a093a09390938093709370936093609350934093309320931,0x9430943094209410940093f093f093f093f093e093e093d093d093c093c093c,0x94b094a09490949094909480948094809480946094609470946094509440944,0x95109510950094f094f094f094f094e094e094e094d094d094d094c094c094b,0x957095709560955095509550955095409540954095409530953095309520951,0x95d095d095c095c095b095b095b095a095a095a095909590959095909580958,0x964096309630962096209620961096109600960095f095e095e095e095d095d,0x96e096d096c096b096a096a0969096909680967096709660966096609650964,0x9780978097709760975097409740973097309720971097109700970096f096e,0x985098409830983098209810980097f097f097e097d097c097b097a09790979,0x99109900990098f098f098e098d098c098b098a098a09890988098709860986,0x99d099c099b099a099909980997099709960995099509940993099309920992,0x9a909a809a809a709a609a509a509a409a309a309a209a109a0099f099f099e,0x50f050f09b2060c09b109b009b009af09ae09ad09ad09ac09ab09ab09aa09a9]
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

def localPhase2 : Phase := ⟨366,73,640,64⟩
def refs2 : Array ℕ := #[0xd09b709b6000a09b50008000709b400050004000409b30002000200010000,0x9c309c209c109c009c009bf09be09be09bd09bc001209bb09ba09b909b909b8,0x9cf09cf09ce09ce09cd09cc09cc09cb09ca09c909c8001e09c709c609c509c4,0x9dc09dc09db09da09d909d809d809d709d609d509d509d409d309d209d109d0,0x9e709e709e609e609e509e409e309e209e209e109e109e009df09df09de09dd,0x9ef09ee09ee09ee09ed09ed09ed09ec09ec09eb09ea09ea09e909e809e80044,0x5609f500540054005409f409f4005209f309f309f2005009f109f009ef09ef,0x5c005b005a005a005a005a005a005a00580058005800580058005600560056,0x5e005e005e005e005e005e005e005e005e005d005d005d005d005c005b005c,0x6109f709f6005f005f005f005f005f005f005f005f005f005e005e005f005e,0x9fb09fb09fb09fa09f909f909f909f9006309f809f809f809f8006109f70061,0xa020a020a020a010a010a010a010a000a0009ff09ff09fe09fd09fd09fd09fc,0xa0c0a0c0a0c0a0b0a0b0a0a0a090a080a070a060a060a050a050a040a030a03,0xa170a160a160a150a140a130a130a120a120a110a110a100a0f0a0f0a0e0a0d,0xa220a210a200a200a1f0a1f0a1e0a1d0a1c0a1b0a1b0a1a0a1a0a190a190a18,0xa2f0a2e0a2e0a2d0a2c0a2b0a2b0a2a0a290a280a270a260a250a240a240a23,0xa3a00a50a390a390a380a370a370a360a350a350a340a330a330a320a310a30,0xb300b30a4000b000b000af00af0a3f00ac00ab00ab0a3e0a3d00a80a3c0a3b,0xa4200bd00bc00bc00bb0a410a4100b900b800b700b700b700b600b500b500b4,0xa4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a460a460a450a440a430a430a42,0xa590a580a570a570a560a550a540a530a530a520a510a510a500a4f0a4f0a4e,0xa620a610a610a600a600a5f0a5f0a5e0a5d0a5d0a5c0a5c0a5b0a5a0a5a0a59,0xa6b0a6b0a6a0a690a680a680a670a670a660a660a650a650a640a630a630a63,0xa730a730a720a720a720a710a710a700a700a6f0a6e0a6e0a6d0a6c0a6c0a6c,0xa7c0a7c0a7b0a7b0a7a0a790a790a780a780a770a760a760a760a750a750a74,0xa830a830a820a820a810a800a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7d,0x10d010d010d010c010c0a870a860a860a860a850a850a850a850a840a840a83,0xa8a0a8b0a8a0a890a890a890a890a880a880a880a880a88010f010f010f010d,0xa910a910a910a910a900a900a900a8f0a8f0a8f0a8f0a8e0a8d0a8c0a8b0a8a,0xa970a970a960a960a950a950a930a930a940a930a920a920a920a920a920a91,0xa9c0a9c0a9c0a9b0a9b0a9b0a9a0a990a980a980a9805750575057505750a97,0xaa40aa40aa40aa30aa20aa20aa20aa10aa10aa00a9f01200a9e0a9e0a9d0a9d,0x131012f012f012e0aa8012d012d0aa7012b0aa60aa6012a0aa50aa50aa50128,0x13b013a01390138013801370137013601350aa9013401340133013201320131,0x14a0149014801470146014501450aaa0143014301410140013f013e013d013c,0x15801570aad015501540153015201510aac014f014f014e0aab014c014c014b,0x1650aae0164016301620161016101610160015f015e015d015c015b015a0159,0xab401710ab301700ab2016f016e0ab1016d016b016b0ab00169016701670aaf,0xabd0abc0abb0abb0aba0ab90ab901780ab80ab701760ab601750ab50ab50173,0xac90ac80ac70ac70ac60ac50ac50ac40ac40ac30ac20ac10ac00abf0abe0abd,0xad30ad20ad10ad00ad00acf0acf0ace0ace0acd0acd0acc0acc0acb0acb0aca,0xada0ada0ad90ad90ad90ad80ad80ad70ad70ad60ad60ad50ad50ad40ad40ad4,0xae20ae20ae10ae10ae10ae00adf0adf0ade0ade0ade0add0add0adc0adb0adb,0xaeb0aeb0aeb0aea0ae90ae90ae90ae80ae60ae70ae60ae50ae40ae40ae40ae3,0xaf40af30af30af10af10af20af10af00af00aef0aee0aee0aee0aed0aed0aec,0xafa0afa0af90af80af80af80af70af70af70af60af60af50af50af50af40af4,0xb000b010b000aff0aff0afe0afe0afe0afd0afd0afd0afc0afc0afc0afb0afb,0xb0a0b090b090b080b080b070b070b060b060b060b050b040b040b030b030b02,0xb110b100b100b100b0f0b0f0b0e0b0d0b0d0b0d0b0c0b0c0b0c0b0b0b0a0b0a,0xb1a0b1a0b1a0b190b180b180b170b160b160b150b150b150b140b130b120b11,0xb220b220b210b210b200b200b1f0b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b,0xb2c0b2c0b2b0b2b0b2a0b290b290b280b280b270b270b260b250b250b240b23,0xb370b370b360b360b350b340b340b330b320b320b310b310b300b2f0b2e0b2d,0xb41020502040b4002020b3f0b3e01ff01ff0b3d0b3d0b3c0b3b0b3a0b390b38,0x21502140213021202110210020f020e020d020c020c020b020a020802080207,0xb450222022202210b44021f021e021d0b43021b021a02190b42021702170216,0x230022f022f022e022d022c022b022a022a0229022802270b46022502250224,0x23d023c023c023b023a02390239023802370236023502340233023202320231,0x24c024b024a02490248024802470246024502440243024202410240023f023e,0x25802570256025602550254025402530253025202510250024f024e024d024c,0x26202610261026102600260025f025f025e025d025d025c025b025a025a0259,0x26b026b026b026a026902690269026802670267026602650264026302630263,0xb490b490b480b480b480b470b470b470b470b47026d026d026d026d026c026b,0xb4c0b4c0b4c0b4c0b4c02770b4b0b4b0b4b0b4b0b4a0b4a0b4a0b490b490b49,0xb510b510b510b500b500b500b500b4f0b4f0b4f0b4e0b4d0b4d0b4d0b4d0b4c,0xb5b0b5a0b590b590b580b580b570b560b560b560b550b540b540b530b520b52,0xb650b640b640b630b630b620b610b600b600b5f0b5e0b5e0b5d0b5c0b5c0b5b,0xb6f0b6f0b6e0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b680b670b670b660b65,0xb790b780b780b770b760b750b740b730b730b720b720b710b710b710b700b70,0xb840b830b830b820b810b810b800b7f0b7e0b7d0b7c0b7c0b7b0b7a0b7a0b79,0xb930b920b910b900b8f0b8e0b8d0b8c0b8b0b8a0b8a0b890b880b870b860b85,0xb9f0b9e0b9e0b9d0b9c0b9c0b9b0b9a0b9a0b990b980b970b960b950b950b94,0xbab0baa0ba90ba80ba70ba70ba60ba50ba40ba40ba302cc02cb0ba20ba10ba0,0xbb00baf02db02da0bae0bad0bad02d702d702d602d402d402d502d502d50bac,0xbbe0bbd0bbc0bbb0bba0bb90bb80bb70bb70bb60bb50bb50bb40bb30bb20bb1,0xbcc0bcb0bca0bc90bc80bc80bc70bc60bc50bc40bc30bc20bc10bc00bbf0bbf,0xbd90bd80bd70bd70bd60bd50bd50bd40bd30bd20bd20bd10bd00bcf0bce0bcd,0xbe70be70be60be50be40be40be30be20be10be00bdf0bde0bdd0bdc0bdb0bda,0xbf30bf20bf20bf10bf00bef0bee0bed0bed0bec0beb0beb0bea0be90be80be8,0xbfd0bfd0bfc0bfb0bfa0bfa0bf90bf80bf80bf70bf60bf60bf50bf50bf50bf4,0xc050c050c050c040c040c030c020c020c020c010c010c000bff0bff0bfe0bfd,0xc0a03360c0a0c0a0c0a0c0a0c0a0c0a0c090c090c080c070c070c070c070c06,0x337033703370337033703370336033603360336033603360336033603360c0a,0x33c033b033b033b033b033a033a033903390339033903380338033903380337,0x3420341034103410340034003400340033f033e033e033e033d033d033c033c,0x34a034a034a0349034803470347034603450345034503440344034403430342,0x35503540354035303520351035103500350034f034e034d034d034c034b034b,0xc0d035f035f0c0c035d035c035c0c0b035b035a035a03590358035703570356,0x36f0c180c170c160c150c140c130c1203670c110c110c100c0f03630c0e0c0e,0xc240c23037c0c220c210c210c200c1f03770c1e0c1d0c1c0c1b0c1b0c1a0c19,0x38b0c2c0c2c03890c2b03870c2a03850c2903840c280c27038203800c260c25,0x3970c2e0c2d0394039303920392039103900390038f038e038e038d038c038c,0xc380c370c370c360c350c340c330c32039e0c310c30039b039b0c2f03980398,0xc450c440c430c420c420c410c400c400c3f0c3e0c3d0c3c0c3b0c3a0c390c39,0xc500c4f0c4f0c4e0c4d0c4d0c4c0c4b0c4a0c490c490c480c480c470c460c46,0xc5c0c5b0c5a0c590c580c570c570c560c550c540c540c530c530c520c510c50,0xc670c670c660c650c650c640c630c620c620c610c600c600c5f0c5e0c5d0c5d,0xc740c730c720c710c710c700c6f0c6f0c6e0c6d0c6c0c6c0c6b0c6a0c690c68,0xc7e0c7d0c7d0c7c0c7c0c7c0c7b0c7a0c790c780c770c760c760c760c750c75,0xc870c870c860c850c840c840c840c830c820c820c820c810c800c800c7f0c7f,0xc8f0c8f0c8f0c8e0c8e0c8c0c8d0c8c0c8b0c8a0c8a0c890c890c890c880c88,0xc970c970c960c950c940c940c940c940c930c930c930c920c910c910c900c8f,0xc9e0c9e0c9e0c9d0c9d0c9d0c9c0c9b0c9a0c9a0c9a0c990c980c980c980c98,0xca70ca70ca60ca50ca50ca50ca50ca40ca40ca20ca30ca20ca10ca00ca00c9f,0xcb00cb00cb00caf0cae0cad0cac0cab0cab0caa0caa0ca90ca90ca90ca80ca8,0xcb90cb90cb90cb80cb70cb70cb60cb60cb50cb50cb40cb40cb30cb20cb10cb1,0xcc50cc40cc30cc20cc10cc10cc00cc00cbf0cbe0cbe0cbd0cbd0cbc0cbb0cba,0x43904370437043604350ccc0ccb04330cca0cc90cc90cc80cc70cc70cc60cc5,0x44604450445044404430442044204410440043f043e043d043c043b043b043a,0x45404530452045104500450044f044e044d044c044c044b044a044904480447,0x46204610460045f045e045d045c045b045a0459045904580457045604550455,0x47204700470046f046e046d046b046b0ccd0469046804670466046504640463,0x47e0cd40cd3047b0cd2047a047a0cd104780cd00cd004760ccf047504740cce,0xcdf0cde0cdd0cdc0cdc0cdb0cda0cd90cd90cd80cd70cd704800cd60cd50cd5,0xce80ce80ce70ce70ce70ce60ce50ce40ce30ce20ce20ce10ce10ce00ce00cdf,0xcef0cef0cef0cee0cee0ced0ced0ced0ced0cec0ceb0cea0cea0ce90ce90ce9,0xcf70cf60cf60cf50cf50cf40cf40cf40cf40cf20cf30cf20cf20cf10cf10cf0,0xcfd0cfc0cfc0cfb0cfb0cfb0cfb0cfa0cf90cf90cf90cf90cf90cf80cf70cf7,0xd040d040d030d020d020d010d010d010d000d000d000d000cff0cff0cfe0cfd,0xd0a0d0a0d090d080d080d080d080d070d070d060d060d060d050d050d050d04,0xd110d110d100d0f0d0f0d0f0d0e0d0e0d0d0d0d0d0d0d0c0d0c0d0c0d0b0d0b,0xd1a0d1a0d190d180d170d160d160d160d150d150d150d140d140d140d130d12,0xd230d230d220d210d200d1f0d1f0d1e0d1d0d1c0d1c0d1c0d1b0d1b0d1b0d1a,0xd2d0d2c0d2b0d2b0d2a0d290d290d280d280d270d260d260d250d250d240d24,0xd370d360d360d350d350d340d340d330d320d320d320d310d300d300d2f0d2e,0xd420d410d410d400d3f0d3f0d3e0d3e0d3d0d3c0d3c0d3b0d3a0d3a0d390d38,0xd4e05010d4d0d4c0d4b0d4a0d4a0d490d480d480d470d460d460d450d440d43,0x50e050d050c0d540d54050a05090d530d520d5105050d500d4f0d4e]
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

def localPhase3 : Phase := ⟨366,73,704,64⟩
def refs3 : Array ℕ := #[0x51c0d580d5705190d56051705160d55051405130513060a051105110510050f,0xd630d620d620d610d610d600d5f0d5f0d5e0d5d05210d5c0d5b0d5a0d5a0d59,0xd700d700d6f0d6f0d6e0d6d0d6d0d6c0d6b0d6a0d690d680d670d660d650d64,0xd7e0d7d0d7c0d7b0d7a0d790d790d780d770d760d760d750d740d730d720d71,0x5d105d10d860d8605d30d850d850d840d840d830d830d820d810d810d800d7f,0xd8c0d8b0d8b0d8b0d8a0d8a0d8a0d890d890d8805ce05ce0d8705d005d00552,0x5610d910560056005600d900d90055f0d8f0d8f055e055e0d8e0d8e0d8d0d8c,0x60006005630563056305630563056305620562056205620562056105610561,0x565056505650565056505650566056505650564056405640564006000600060,0x56905690d920567056705670567056705670567056705670565056505670565,0xd960d960d960d950d940d940d940d94056b0d930d930d930d93056905690569,0xd9b011a011a0d9a0d9a0d990d990a960a960a950a950a940d980d980d980d97,0xda50da50da50da40da40da30da20da10da00da00da00d9f0d9f0d9e0d9d0d9c,0xdb00daf0daf0dae0dad0dac0dac0dab0dab0daa0daa0da90da80da80da70da6,0xdbb0dba0db90db90db80db80db70db60db50db40db40db30db30db20db20db1,0xa2f0dc50dc50a2d0a2c0dc40dc40dc30dc20dc10dc00dbf0dbe0dbd0dbd0dbc,0xa3a00a50a390a390a380a370a370a360a350a350a340a330a330a320a320a30,0xb300b30a4000b000b000af00af0a3f00ac00ab00ab0a3e0a3d00a80a3c0a3b,0xa4200bd00bc00bc00bb0a410a4100b900b800b700b700b700b600b500b500b4,0xa4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a460a460a450a440a430a430a42,0xa590a580a570a570a560a550a540a530a530a520a510a510a500a4f0a4f0a4e,0xa620a610a610a600a600a5f0a5f0a5e0a5d0a5d0a5c0a5c0a5b0a5a0a5a0a59,0xa6b0a6b0a6a0a690a680a680a670a670a660a660a650a650a640a630a630a63,0xa730dc60a720a720a720a710a710a700a700a6f0a6e0a6e0a6d0a6c0a6c0a6c,0xdce0dce0dcd0dcd0dcc0dcb0dcb0dca0dca0dc90dc80a760a760dc70dc70a74,0xdd50dd50dd40dd40dd30dd20dd20dd20dd10dd10dd00dd00dd00dcf0dcf0dcf,0x10e010e010e05bc05bc0dd90dd80dd80dd80dd70dd70dd70dd70dd60dd60dd5,0xddd0ddd0ddd0ddc0ddc0ddc0ddc0dda0dda0ddb0dda0dda011001100110010e,0xde10de10de10de10de00de00de00ddf0ddf0ddf0ddf0ddf0dde0dde0ddd0ddd,0xde50de40a000a0009ff09ff0de30de309fe0de30de20de20de20de20de20de1,0xd8a0d8a0d8a0558055805580de8055a0de70de70de70de60de60de60de60de5,0xdec0ded0dec0deb0dea0dea0dea0de90de90d870d8705ce0d880d880d890d89,0x5de05dc05dc05db0df105da05da0df005d80def0def05d70dee0dee0dee05d5,0x5e805e805e705e605e605e505e405e305e20df205e105e105e005df05df05de,0x5f705f605f505f405f305f205f20df305f005f005ee05ed05ec05eb05ea05e9,0x60506050df6060306020601060005ff0df505fd05fc05fb0df405f905f905f8,0x60f0df7060e060d060c050f050f050f05100511060b060a0609060806070606,0xdfd061b0dfc061a0dfb061906180dfa0617061506150df90613061106110df8,0xe070e060e050e050e040e030e0306240e020e0106220e0006200dff0dfe061d,0xe130e120e110e110e100e0f0e0f0e0e0e0e0e0d0e0c0e0b0e0a0e090e080e07,0xe1d0e1c0e1c0e1b0e1b0e1a0e190e180e180e170e170e160e160e150e150e14,0xe240e240e230e230e230e220e220e210e210e200e200e1f0e1f0e1e0e1e0e1e,0xe2c0e2b0e2a0e2a0e2a0e290e280e280e270e270e270e260e260e250e250e25,0xe340e340e340e330e320e320e320e310e300e300e300e2f0e2e0e2e0e2e0e2d,0xe3d0e3c0e3c0e3b0e3b0e3b0e3b0e3a0e3a0e390e380e380e380e370e360e35,0xe410e410e410e400e400e400e3f0e3f0e3f0e3e0e3e0667066706670e3d0e3d,0xe470e470e470e460e460e450e450e450e440e440e440e430e430e430e420e42,0xe510e500e500e4f0e4f0e4e0e4e0e4d0e4d0e4d0e4c0e4b0e4b0e4a0e490e48,0xe580e570e570e570e560e560e550e540e540e540e530e530e530e520e510e51,0xe610e620e610e600e5f0e5f0e5e0e5d0e5d0e5c0e5c0e5c0e5b0e5a0e590e58,0xe6b0e6b0e6a0e6a0e690e690e680e680e670e670e660e660e650e650e640e63,0xe760e760e750e740e730e720e710e700e700e6f0e6f0e6e0e6d0e6d0e6d0e6c,0xe810e810e800e800e7f0e7e0e7d0e7c0e7b0e7b0e7a0e7a0e790e780e780e77,0xe8b06b406b40e8a06b20e890e8806af06af0e870e860e850e840e830e830e82,0x6c306c206c206c106c006bf06be06bd06bc06bb06bb06ba06b90e8c06b706b6,0xe8f06d106d006cf08f106ce06cd06cc0e8e06ca06c906c80e8d06c606c506c4,0x6df06de06de06dd06dc06db06da06d906d906d806d706d60e9006d406d406d3,0x6ec06eb06eb06ea06e906e806e806e706e606e506e406e306e206e106e106e0,0x6fb06fa06f906f806f706f706f606f506f406f306f206f106f006ef06ee06ed,0x70707060705070507040703070207010701070006ff06fe06fd06fc06fc06fb,0x71207110711071107100710070f070f070e070d070c070b070a070907090708,0x71c071c071b071a071907190719071807170717071707160715071407130713,0xe940e940e930e930e930e920e910e910e910e91071d071d071d071d071d071c,0xe970e970e970e970e970e960e960e960e960e960e950e950e950e940e940e94,0xe9d0e9d0e9d0e9b0e9b0e9c0e9b0e9a0e9a0e9a0e9a0e990e990e990e980e97,0xea60ea50ea40ea40ea30ea30ea20ea10ea10ea10ea00e9f0e9f0e9e0e9e0e9e,0xeb10eb00eaf0eae0eae0ead0ead0eac0eac0eab0eaa0eaa0ea90ea80ea70ea6,0xebb0ebb0eba0eb90eb80eb70eb70eb60eb60eb50eb40eb40eb30eb30eb20eb1,0xec60ec50ec40ec30ec20ec10ec00ebf0ebf0ebe0ebe0ebd0ebd0ebd0ebc0ebc,0xed10ed00ed00ecf0ece0ece0ecd0ecc0ecb0eca0ec90ec90ec80ec70ec70ec6,0xee00edf0ede0edd0edc0edb0eda0ed90ed80ed70ed70ed60ed50ed40ed30ed2,0xeec0eeb0eeb0eea0ee90ee90ee80ee70ee70ee60ee50ee40ee30ee20ee20ee1,0xef80ef70ef60ef50ef40ef40ef30ef20ef10ef10ef0078307820eef0eee0eed,0xefd0efc079207910efb0efa0efa078e078e078d078b078b078c078c078c0ef9,0xf0a0f090f090f080f070f060f050f040f040f030f020f020f010f000eff0efe,0xf180f170f160f150f140f140f130f120f110f100f0f0f0e0f0d0f0c0f0b0f0b,0xf260f250f240f240f230f220f210f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f19,0xf350f340f330f320f310f310f300f2f0f2e0f2d0f2c0f2b0f2a0f290f280f27,0xf420f410f410f400f3f0f3e0f3d0f3c0f3c0f3b0f3a0f3a0f390f380f370f36,0xf4d0f4d0f4c0f4b0f4a0f4a0f490f480f480f470f470f460f440f450f440f43,0xf540f540f540f530f530f520f510f510f510f500f500f4f0f4e0f4e0f4e0f4d,0x7ee07ee07ee07ee07ee07ee07ee07ee0339033903390f550f550f550f5507eb,0x7ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee07ee,0x33c033b033b033b033b033a033a0339033903390339033903390339033907ee,0x7f107f0034107f007ef034003400340033f033e033e033e033d033d033c033c,0x7fb07fa07fa07f907f807f707f707f607f507f507f407f307f307f307f207f1,0x808080708070806080508040803080208020801080007ff07ff07fe07fd07fc,0xf5908130f580f570811081008100f56080f080e080d080c080b080a080a0809,0x8220f620f620f610f60081e0f5f0f5e081b0f5d0f5d0f5c0f5b08170f5a0f5a,0xf700f6f0f6e0f6d0f6c0f6c0f6b0f6a082a0f690f680f670f660f650f640f63,0x83f0f770f77083d0f76083b0f7508390f7408370f730f720835083308330f71,0x84a0f790f780847084608450845084408430843084308420842084108400840,0xf830f820f820f810f800f7f0f7e0f7d08520f7c0f7b084e084e0f7a084b084b,0xf8f0f8e0f8d0f8c0f8c0f8b0f8a0f8a0f890f880f880f870f860f850f840f84,0xf9a0f990f990f980f970f970f960f950f940f930f930f920f920f910f900f90,0xfa60fa50fa40fa30fa20fa10fa10fa00f9f0f9e0f9e0f9d0f9d0f9c0f9b0f9a,0xfb10fb10fb00faf0faf0fae0fad0fac0fac0fab0faa0faa0fa90fa80fa70fa7,0xfbe0fbd0fbc0fbb0fbb0fba0fb90fb90fb80fb70fb60fb60fb50fb40fb30fb2,0xfc60fc50fc50fc40fc40fc40fc30fc30fc20fc20fc10fc00fc00fc00fbf0fbf,0xfd10fd10fd00fcf0fce0fce0fce0fcd0fcc0fcc0fcb0fca0fc90fc80fc70fc7,0xfd80fd80fd80fd70fd70fd60fd50fd50fd40fd40fd40fd30fd30fd30fd20fd2,0xfdf0fdf0fdf0fde0fdd0fdd0fdd0fdd0fdc0fdc0fdb0fda0fd90fd90fd90fd8,0xfe70fe70fe60fe50fe50fe50fe50fe40fe30fe30fe30fe20fe10fe10fe00fe0,0xfee0fee0fee0fed0fed0fed0fec0feb0feb0fea0fea0fea0fe90fe90fe90fe8,0xff70ff70ff70ff60ff50ff40ff40ff30ff30ff20ff10ff00ff00ff00fef0fef,0x1001100110000fff0ffe0ffe0ffd0ffd0ffc0ffc0ffb0ffb0ffa0ff90ff80ff8,0x100a1009100910081007100706ec06ec10061005100510041004100310031002,0x6da08e608e608e508e4100f100e08e2100d100c06e206e306e406e4100b100a,0x8f308f208f106cf06d008f008f008ef08ee08ed08ec08eb08ea08e908e806d9,0x8fd08fc06c008fb08fa06c206c306c406c508f908f908f808f708f608f508f4,0x90a0909090809070906090509040903090209010901090006ba08ff08fe08fe,0x91a0918091809170916091509130913101009110910090f090e090d090c090b,0x9251017101709231016092209221015092010141013091d1012091c091c1011,0x102210211020101f101f101e101d101c101c101b101a101a0927101910181018,0x102b102b102a102a102a10291029102810271026102610251025102410231022,0x10321032103110301030102f102f102f102f102e102e102d102d102c102c102c,0x103a103910381037103710361036103610361035103510351035103410341033,0x10401040103f103e103e103e103e103d103c103c103c103c103c103b103a103a,0x1047104710461045104510441044104410431043104310431042104210411040,0x104d104d104c104b104b104b104b104a104a1049104910491048104810481047,0x10541053105310521052105210511051105010501050104f104f104f104e104e,0x105c105c105b105a10591058105810581057105710571056105610560b0a1055,0x106610661065106410631062106210611060105f105f105f105e105e105d105c,0x1071107010701070106f106e106e106d106d106c106b106a1069106810671067,0x107d107c107c107b107b107a1079107810771076107610751074107410731072,0x108910881087108610851084108310831082108110811080107f107f107e107e,0x109409a810931092109110901090108f108e108e108d108c108c108b108b108a,0x50f050f09b2060c09b11099109909af09ae10981098109709ab109610951094]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/2048)) ((704:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((704:ℝ)*(Real.pi/2048)) ((768:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/2048)) ((704:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((704:ℝ)*(Real.pi/2048)) ((768:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR0_p hR1_g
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
