import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  | 0 => #[0x3f3c00,0x403c00,0x10000f403c01,0x1c001c403c02,0x280027403c03,0x320032403c04,0x4f004f413c05,0x570056413c06,0x60005e413c07,0x680066413c08,0x740072423c08,0x7b0079423c09,0x830080423c0a,0x8a0088423c0b,0x940091433c0b,0x9b0098433c0c,0xa2009e433c0d,0xaa00a5433c0e,0xb100ad443c0e,0xb800b3443c0f,0xbf00ba443c10,0xc600c1453c10,0xcd00c7453c11,0xd400ce453c12,0xe100da463c13,0xe800e0463c14,0xf500ec473c15,0xfb00f2473c16,0x10700fd483c17,0x10e0103483c18,0x11a010e493c19,0x1210113493c1a,0x12c011e4a3c1b,0x13301234a3c1c,0x13e012d4b3c1d,0x14901374c3c1e,0x14f013c4c3c1f,0x15a01464d3c20,0x164014f4e3c21,0x16b01544e3c22,0x16f01584f3c22,0x175015d4f3c23,0x1800166503c24,0x18a016e513c25,0x1900173513c26,0x1940176523c26,0x199017a523b27,0x19a017b523c27,0x1a40183533c28,0x1aa0187533b29,0x1ad018a543b29,0x1ae018b543c29,0x1b80193553c2a,0x1bd0196553b2b,0x1c7019d563b2c,0x1d001a5573b2d,0x1d301a7583b2d,0x1da01ac583b2e,0x1e301b3593b2f,0x1ed01b95a3b30,0x1f601c05b3b31,0x1fd01c45b3b32,0x1ff01c65c3b32,0x20601ca5c3b33]
  | 1 => #[0x20901cc5d3b33,0x20f01d05d3b34,0x21201d25e3b34,0x21801d65e3b35,0x21b01d85f3b35,0x22401de603b36,0x22d01e3613b37,0x23401e7613b38,0x23601e9623b38,0x23f01ee633b39,0x24801f2643b3a,0x24a01f4653b3a,0x25101f7653b3b,0x25301f9663b3b,0x25a01fb663b3c,0x25c01fd673b3c,0x25a01fa673a3c,0x2620200673b3d,0x26301fe683a3d,0x26501ff693a3d,0x26c0202693a3e,0x26e02036a3a3e,0x27702076b3a3f,0x27902086c3a3f,0x27102026c393e,0x27202066c3a3e,0x26f02016b393e,0x26801ff6b393d,0x26601fd6a393d,0x26001fb6a393c,0x25701f769393b,0x25101f569393a,0x24e01f368393a,0x24801f0683939,0x24601ef673939,0x23f01ec673938,0x23e01e9673838,0x23d01ea663938,0x23701e7663937,0x23501e5663837,0x22c01e0653836,0x22401db643835,0x21b01d6633834,0x21501d2633833,0x21201d0623833,0x20c01cd623832,0x20901cb613832,0x20301c7613831,0x20001c5603831,0x1fa01c1603830,0x1f701bf5f3830,0x1f101bb5f382f,0x1e801b55e382e,0x1df01af5d382d,0x1de01ad5d372d,0x1d801ab5d382c,0x1d501a85c382c,0x1cb01a05b372b,0x1c5019c5b372a,0x1c201995a372a,0x1bc01955a3729,0x1b3018e593728,0x1a90186583727,0x1a0017f573726]
  | 2 => #[0x1960178563725,0x1900173563724,0x186016b553723,0x1830168543723,0x17d0163543722,0x173015b533721,0x16d0156533720,0x1690153523720,0x163014e52371f,0x159014551371e,0x158014451361e,0x14e013c50361d,0x148013750361c,0x13e012e4f361b,0x13801294f361a,0x13301244e361a,0x129011b4d3619,0x12301164d3618,0x118010c4c3617,0x11201074c3616,0x10d01024b3616,0x10700fd4b3615,0xfb00f24a3614,0xf500ed4a3613,0xf000e7493613,0xe900e2493612,0xdd00d7483611,0xd700d1483610,0xca00c547360f,0xc400bf47350e,0xbd00b846350e,0xb700b346350d,0xa900a545350c,0xa3009f45350b,0x94009144350a,0x8d008b443509,0x7d007b433508,0x770075433507,0x70006f433506,0x640063423506,0x5e005d423505,0x470046413504,0x400040413503,0x1b001b403502,0xf000f403501,0xf000f403401,0x403500,0x3f3500,0x3f3400,0x3e3401,0x3e3402,0x3e3403,0x3d3404,0x3d3405,0x3c3406,0x3c3407,0x3c3408,0x3b3408,0x3b3409,0x3b340a,0x3b340b,0x3b330b,0x3a340c,0x3a340d]
  | 3 => #[0x3a330d,0x2d00293a330e,0x43003e3a330f,0x27002239330f,0x3f003a393310,0x52004c393311,0x61005a393312,0x6f0067393313,0x7b0073393314,0x7c0073383315,0x88007e383316,0x940089383317,0x9f0093383318,0x9e0092383218,0xa9009d383319,0xb400a638331a,0xb300a538321a,0xbd00ae38321b,0xc600b738321c,0xd000bf38321d,0xd900c838321e,0xe300d038321f,0xec00d8383220,0xf500df383221,0xfe00e7383222,0x10300ed393222,0x10c00f4393223,0x11400fb393224,0x11300f9393124,0x11c0100393125,0x1240107393126,0x13101123a3127,0x13901193a3128,0x141011f3a3129,0x14901253a312a,0x14e012a3b312a,0x15601303b312b,0x15e01363b312c,0x168013d3c302d,0x16a013f3c312d,0x17201453c312e,0x17001433c302e,0x17401473d302e,0x17c014c3d302f,0x18401513d3030,0x18701553e3030,0x18f015a3e3031,0x197015f3e3032,0x19a01633f3032,0x1a201673f3033,0x1a5016b403033,0x1ad016f403034,0x1b40174403035,0x1b70177413035,0x1b60174412f35,0x1c0017b422f36,0x1c3017d432f36,0x1ca0182432f37,0x1d40188442f38,0x1dc018c442f39,0x1de018e452f39,0x1e10191462f39,0x1e80194462f3a,0x1e90193472e3a]
  | 4 => #[0x1f00197472e3b,0x1f30199482e3b,0x1f6019b492e3b,0x1fd019e492e3c,0x20001a04a2e3c,0x20601a34a2e3d,0x20901a54b2e3d,0x20c01a74c2e3d,0x20c01a54d2d3d,0x21301a74d2d3e,0x21601a94e2d3e,0x21801ab4f2d3e,0x22101af502d3f,0x22401b0512d3f,0x22601b2522d3f,0x22401ad522c3f,0x22701af532c3f,0x22901b0542c3f,0x22c01b1552c3f,0x22e01b3562c3f,0x23001b4572c3f,0x22e01af572b3f,0x22a01af582b3e,0x22d01b0592b3e,0x22601ae592b3d,0x22901b05a2b3d,0x22301ae5a2b3c,0x22301ab5b2a3c,0x21d01a95b2a3b,0x21f01aa5c2a3b,0x21901a95c2a3a,0x21101a25c2939,0x21301a75c2a39,0x20b01a15c2938,0x20e01a25d2938,0x20801a05d2937,0x202019f5d2936,0x1fc019d5d2935,0x1f6019b5d2934,0x1f401975d2834,0x1ee01955d2833,0x1ec01935c2833,0x1e801935d2832,0x1e601915c2832,0x1e0018f5c2831,0x1da018d5c2830,0x1d4018a5c282f,0x1d301875c272f,0x1cb01865b282e,0x1c401805b272d,0x1bf017d5b272c,0x1b601795a272b,0x1b001765a272a,0x1aa01735a2729,0x1a70171592729,0x1a2016e592728,0x19c016b592727,0x19b0168592627,0x1920162582626,0x18c015f582625,0x1830159572624,0x17e0156572623,0x17a0153562623,0x1750150562622]
  | 5 => #[0x16f014c562621,0x16c0149552621,0x1650144552520,0x15c013d54251f,0x156013954251e,0x151013654251d,0x14d013253251d,0x148012f53251c,0x13e012752251b,0x139012352251a,0x12f011b512519,0x12f011a512419,0x1260113502518,0x11b010a4f2417,0x11601064f2416,0x10c00fd4e2415,0x10600f94e2414,0xfc00f04d2413,0xf700ec4d2412,0xf100e74c2412,0xec00e34c2411,0xe700dd4b2411,0xe100d94b2410,0xd600cf4a240f,0xd600ce4a230f,0xd100ca4a230e,0xc500bf49230d,0xb900b448230c,0xb400b048230b,0xa800a447230a,0x9b0098462309,0x960093462308,0x8d008a452308,0x880086452307,0x790077442206,0x680067432205,0x640063432204,0x550055422204,0x510050422203,0x390039412202,0x380038412201,0x402200,0x3f2200,0x3f2100,0x3e2101,0x3d2101,0x3d2102,0x3c2103,0x3b2104,0x3b2105,0x3a2105,0x3a2106,0x392107,0x392108,0x382008,0x382009,0x37200a,0x36200b,0x36200c,0x35200c,0x35200d,0x34200d,0x34200e,0x33200f]
  | 6 => #[0x332010,0x321f10,0x321f11,0x311f12,0x301f13,0x301f14,0x2f1f14,0x2f1f15,0x2e1f15,0x2e1f16,0x2d1f17,0x2c1e18,0x2c1e19,0x2b1e1a,0x2a1e1b,0x2a1e1c,0x291e1c,0x291e1d,0x291e1e,0x281e1e,0x281e1f,0x281d1f,0x271d20,0x271d21,0x261d22,0x261d23,0x251d24,0x380020251d25,0x3f0025241d26,0x36001d241c26,0x530035241c27,0x3e0023231c27,0x580039231c28,0x6d004a231c29,0x72004d221c2a,0x83005c221c2b,0x920068221c2c,0x87005f211c2c,0x820059211b2c,0x920066211b2d,0xa00071211b2e,0xad007c211b2f,0xb2007e201b30,0xbe0088201b31,0xc6008c201a32,0xd10094201a33,0xdc009c201a34,0xe700a4201a35,0xf200ab201a36,0xed00a5201936,0xf700ac201937,0x10100b3201938,0x10b00b9201939,0x11100bd211939,0x11a00c321193a,0x11600bd21183a,0x11f00c221183b,0x12400c722183b,0x12d00cb22183c,0x13b00d423183d,0x13600cd23173d,0x13b00d124173d,0x14300d524173e,0x14800d825173e]
  | 7 => #[0x14300d125163e,0x14800d526163e,0x15000d826163f,0x15400db27163f,0x15900de28163f,0x15800d929153f,0x15d00dc2a153f,0x16100df2b153f,0x16500e12c153f,0x16500dc2d143f,0x16900de2e143f,0x16600de2f143e,0x16a00e130143e,0x16e00e331143e,0x16900db31133e,0x16700db32133d,0x16b00dd33133d,0x16800dd34133c,0x16300d534123c,0x16c00df35133c,0x16800d735123c,0x16c00d936123c,0x16500d736123b,0x16900d937123b,0x16700d938123a,0x16700d239113a,0x16000d1391139,0x16500d33a1139,0x15f00d23a1138,0x16300d33b1138,0x15d00d23b1137,0x16100d43c1137,0x15b00d33c1136,0x15f00d43d1136,0x15b00cb3d1036,0x15500ca3d1035,0x15900cc3e1035,0x15300cb3e1034,0x15800cc3f1034,0x15200cc3f1033,0x14d00c23f0f33,0x15000cc401032,0x14700c2400f31,0x14b00c3410f31,0x14500c3410f30,0x13f00c2410f2f,0x14300c3420f2f,0x13e00c3420f2e,0x13900b9430e2d,0x13300b9430e2c,0x13200b9440e2b,0x12d00b9440e2a,0x12800b8440e29,0x12700b9450e28,0x11e00ae450d27,0x11900ae450d26,0x11400ae450d25,0x11800af460d25,0x11300ae460d24,0x10e00ae460d23,0x10b00a3460c23,0x10900ae460d22,0x10100a3460c21,0xfc00a3460c20]
  | 8 => #[0xf700a2460c1f,0xf200a2460c1e,0xed00a2460c1d,0xe800a2460c1c,0xe60097460b1c,0xe10097460b1b,0xdc0096460b1a,0xd70096460b19,0xd30096460b18,0xce0096460b17,0xc90095460b16,0xc50095460b15,0xbe008a460a14,0xba008a460a13,0xae0088450a12,0xa90087450a11,0xa50086450a10,0xa00085450a0f,0x9f007d45090f,0x9c0084450a0e,0x93007e440a0e,0x8e007744090d,0x89007644090c,0x85007544090b,0x76006a43090a,0x720068430909,0x6e0066430908,0x6a0063430907,0x5c0055420807,0x580053420806,0x540050420805,0x50004f420804,0x3e003c410804,0x3a0039410803,0x140013400802,0xb000b400701,0xb000b400801,0x400800,0x3f0700,0x3e0701,0x3e0702,0x3d0702,0x3d0703,0x3d0704,0x3c0704,0x3c0605,0x3b0606,0x3b0607,0x3a0607,0x3a0608,0x390609,0x39060a,0x38060a,0x38060b,0x37060c,0x37060d,0x36050d,0x36050e,0x35050f,0x340510,0x340511,0x330511,0x330512,0x320412]
  | 9 => #[0x320413,0x310414,0x310415,0x300415,0x300416,0x2f0417,0x2e0417,0x2e0418,0x2d0419,0x2d041a,0x2c031a,0x2c031b,0x2b031c,0x2a031c,0x2a031d,0x29031e,0x29031f,0x28021f,0x280320,0x270320,0x270221,0x260221,0x260222,0x250223,0x240224,0x230225,0x220126,0x210127,0x210128,0x200128,0x200129,0x1f012a,0x1f002a,0x1f012b,0x1e012b,0x1e002c,0x1d002c,0x1d002d,0x1c002e,0x1c002f,0x1b002f,0x1b0030,0x1a0030,0x1a0031,0x190031,0x190032,0x190033,0x180033,0x180034,0x170034,0x170035,0x160036,0x160037,0x150037,0x150038,0x140038,0x140039,0x130039,0x13003a,0x13003b,0x12003b,0x12003c,0x11003c,0x11003d]
  | 10 => #[0x10003d,0x10003e,0x10003f,0x10013f,0x10013e,0x11013e,0x12013e,0x12013d,0x12023d,0x13023d,0x14023c,0x15023c,0x15033b,0x16023b,0x16033b,0x17033b,0x17033a,0x18033a,0x180339,0x190339,0x190439,0x1a0438,0x1a0437,0x1b0437,0x1c0437,0x1c0436,0x1d0436,0x1d0435,0x1e0435,0x1e0534,0x1f0534,0x1f0533,0x200533,0x210532,0x210531,0x220631,0x230630,0x23062f,0x24062f,0x25062e,0x26062d,0x27062c,0x27072c,0x28072b,0x29072a,0x2a0729,0x2a0728,0x2b0728,0x2b0827,0x2c0826,0x2c0726,0x2d0825,0x2e0824,0x2e0823,0x2f0823,0x2f0822,0x300821,0x300921,0x310920,0x31091f,0x14000332091f,0x32091e,0x33091d,0x33091c]
  | 11 => #[0x20000b340a1c,0x340a1b,0x35091a,0x350a1a,0x350a19,0x360a18,0x360a17,0x370a17,0x370a16,0x380a15,0x380b15,0x380b14,0x390b13,0x390b12,0x3a0b11,0x3a0b10,0x3a0b0f,0x3b0b0f,0x3b0b0e,0x3b0b0d,0x3c0c0d,0x3c0c0c,0x3c0c0b,0x3c0c0a,0x3d0c0a,0x3d0c09,0x3d0c08,0x3d0c07,0x3e0d07,0x3e0d06,0x3e0c05,0x3e0d04,0x3f0d03,0x3f0d02,0x3f0d01,0x3f0d00,0x3f0e00,0x400e00,0xc000c400e01,0x160016400e02,0x1f001e400e03,0x270026400e04,0x30002e400e05,0x380035400e06,0x3f003c400e07,0x40003d400f07,0x470043400f08,0x3900353f0f09,0x43003d3f0f0a,0x4c00453f0f0b,0x55004c3f0f0c,0x5d00533f0f0d,0x66005c3f100e,0x6c00603f0f0f,0x5f00543e100f,0x68005b3e1010,0x7000623e1011,0x7800683e1012,0x80006e3e1013,0x8700743e1014,0x7c00693d1014,0x8600723d1115,0x8e00783d1116,0x8c00743c1117]
  | 12 => #[0x94007a3c1118,0x9c00803c1119,0x9a007d3b111a,0xa200833b111b,0xa100803a111c,0xa300843a121c,0xab008a3a121d,0xb3008f3a121e,0xab008739121e,0xb3008d39121f,0xbb0092391220,0xbb0091381221,0xc6009a381322,0xbe0094371322,0xc30094371223,0xc60099371323,0xc70098361324,0xcf009d361325,0xc80097351325,0xd0009c351326,0xd800a1351327,0xd1009b341327,0xdd00a5341428,0xd600a0331428,0xde00a5331429,0xd7009f321429,0xdf00a432142a,0xe800a932142b,0xe100a431142b,0xe900a931142c,0xe300a430142c,0xeb00a930142d,0xe500a32f142d,0xf100ae2f152e,0xf300ae2e152f,0xed00a92d152f,0xf600ae2d1530,0xfe00b32d1531,0xf800ae2c1531,0xfb00af2b1532,0xfd00af2a1533,0x10200b52a1633,0x10400b5291634,0xff00b1281634,0x10700b6281635,0x10100b1271635,0x10a00b6271636,0x10900b8261736,0x11200bd261737,0x10800b2251637,0x10c00b9251737,0x11500be251738,0x11000b9241738,0x10a00b5231738,0x11300ba231739,0x10d00b6221739,0x11700bb22173a,0x11900be20183b,0x11400ba1f183b,0x11d00bf1f183c,0x11800bb1e183c,0x11200b71d183c,0x11700bd1d193c,0x12100c31d193d]
  | 13 => #[0x11b00be1c193d,0x11600ba1b193d,0x11f00c01b193e,0x11a00bb1a193e,0x11400b719193e,0x11900bd191a3e,0x11e00bf181a3f,0x11800bb171a3f,0x11200b6161a3f,0x11800bc161b3f,0x11200b8151b3f,0x10c00b3141b3f,0x10600ae131b3f,0x10b00b4131c3f,0x10000ad131c3e,0xfa00a8121c3e,0xee009f121c3d,0xf300a5121d3d,0xe7009d121d3c,0xdb0094121d3b,0xe00099121e3b,0xe7009f131e3b,0xda0096131e3a,0xd50093141e39,0xc70089141e38,0xcf0090151e38,0xc7008b151f37,0xc10087161f36,0xb3007c161f35,0xbb0084171f35,0xad0078171f34,0xb60080181f34,0xa70075181f33,0xac007a182033,0xa60076192032,0x960069192031,0xa000721a2031,0x9000651a2030,0x9b006e1b2030,0x8a00601b202f,0x84005c1c202e,0x8900611c212e,0x7700521c212d,0x83005d1d212d,0x70004d1d212c,0x7d00591e212c,0x6900481e212b,0x6200431f212a,0x49002d1f2129,0x5b003d202129,0x400026202128,0x47002d202228,0x3e0025212227,0x35001e222226,0x2a0015232225,0x232224,0x1c000b242224,0x242223,0x252222,0x252321,0x262321,0x272320,0x27231f,0x28231e]
  | 14 => #[0x29231d,0x29231c,0x2a231c,0x2a231b,0x2b231a,0x2b241a,0x2b2419,0x2c2419,0x2c2418,0x2d2417,0x2e2416,0x2e2415,0x2f2415,0x2f2414,0x302414,0x302413,0x312412,0x312512,0x322511,0x322410,0x332510,0x33250f,0x34250e,0x34250d,0x35250d,0x35250c,0x36250c,0x36250b,0x37250a,0x382509,0x392508,0x392608,0x392607,0x3a2606,0x3b2605,0x3c2604,0x3c2603,0x3d2603,0x3d2602,0x3e2601,0x3f2600,0x3f2700,0x402700,0xe000e402701,0x380038412701,0x390039412702,0x510050422703,0x560055422704,0x690068432705,0x6e006d432706,0x7a0078442706,0x7f007d442707,0x840082442808,0x8e008c452808,0x930090452709,0x99009645280a,0xa1009e46280a,0xa700a346280b,0xac00a846280c,0xb900b447280d,0xbf00b947280e,0xcb00c548280f,0xd100ca482810,0xdd00d5492811]
  | 15 => #[0xe300da492912,0xef00e44a2913,0xf400e94a2914,0xfa00ee4a2915,0x10500f84b2916,0x10b00fd4b2917,0x11101014b2918,0x11c010b4c2919,0x12201104c2a1a,0x12801154c2a1b,0x12801144c291b,0x12e011a4c2a1c,0x13901224d2a1d,0x13f01274d2a1e,0x145012b4d2a1f,0x14b01304d2a20,0x15101344d2a21,0x15501384e2a21,0x15b013c4e2a22,0x16101414e2a23,0x16201424e2b23,0x16901474e2b24,0x16f014b4e2b25,0x175014f4e2b26,0x17c01534e2b27,0x18201574e2b28,0x188015c4e2b29,0x18f01604e2b2a,0x19501644e2b2b,0x19601664e2c2b,0x19d016a4e2c2c,0x1a3016e4e2c2d,0x1a0016b4d2c2d,0x1a7016f4d2c2e,0x1ad01734d2c2f,0x1b401774d2c30,0x1ba017a4d2c31,0x1b701784c2c31,0x1be017c4c2c32,0x1c601824c2d33,0x1cd01864c2d34,0x1ca01834b2d34,0x1d101874b2d35,0x1ce01854a2d35,0x1d401884a2d36,0x1db018c4a2d37,0x1d8018a492d37,0x1df018d492d38,0x1dc018b482d38,0x1de018e482e38,0x1e50192482e39,0x1e20190472e39,0x1e70191462e3a,0x1ee0195462e3b,0x1eb0192452e3b,0x1f20196452e3c,0x1ef0194442e3c,0x1ee0195432f3c,0x1f60199432f3d,0x1f30197422f3d,0x1f70198412f3e,0x1f50196402f3e,0x1f101943f2f3e,0x1f901973f2f3f]
  | 16 => #[0x1f601953e2f3f,0x1f801993e303f,0x1f501963d303f,0x1f201943c303f,0x1ee01913b303f,0x1eb018f3a303f,0x1e8018c39303f,0x1e5018a38303f,0x1e7018d38313f,0x1e4018b37313f,0x1e2018737303f,0x1e0018836313f,0x1d5018135313e,0x1d2017e34313e,0x1ce017b33313e,0x1c3017332313d,0x1bf017131313d,0x1c1017431323d,0x1b9016e31323c,0x1b5016b30323c,0x1a901632f323b,0x1a6015f2e323b,0x19d015a2e323a,0x19101512d3239,0x19301532d3339,0x18a014d2d3338,0x18401472c3238,0x186014a2c3338,0x17d01432c3337,0x17001392b3336,0x16701322b3335,0x15e012c2b3334,0x15901272a3334,0x15001202a3333,0x14701192a3332,0x13f01142a3431,0x134010a2a3330,0x135010c2a3430,0x12c01052a342f,0x11d00f729342e,0x12200fd2a342e,0x11800f42a342d,0x11200ef29342d,0x10800e629342c,0x10e00ec2a342c,0x10300e32a342b,0xf900da2a342a,0xee00d12a3429,0xe300c82a3428,0xe500ca2a3528,0xd900c02a3527,0xcc00b32a3426,0xce00b52a3526,0xd500bc2b3526,0xc900b22b3525,0xbd00a72b3524,0xb0009c2b3523,0xa300902b3522,0xac00992c3522,0x9f008c2c3521,0x91007f2c3520,0x8100712c351f,0x8c007c2d351f,0x7d006d2d351e]
  | 17 => #[0x6b005d2d351d,0x67005a2e351c,0x5200462e351b,0x3b00302e361a,0x5000452f361a,0x35002b2f3619,0x14000d2f3618,0xf000a303617,0xa0007313616,0x50004313615,0x323614,0x323613,0x333612,0x333611,0x333610,0x343610,0x34360f,0x35360f,0x35360e,0x35360d,0x36360d,0x36360c,0x37360b,0x37370b,0x38370a,0x383709,0x393708,0x393707,0x3a3707,0x3a3706,0x3b3705,0x3c3704,0x3c3703,0x3d3703,0x3d3702,0x3e3701,0x3e3700,0x3f3700,0x403700,0xf000f403701,0x3a003a413702,0x520052423703,0x580057423704,0x6b006a433805,0x7c007b443706,0x7c007b443806,0x8b008a453807,0x91008f453808,0x9f009d463809,0xad00aa47380a,0xb300b047380b,0xba00b748380b,0xc000bc48380c,0xcc00c849380d,0xd200cd49380e,0xd800d34a380e,0xde00d84a380f,0xe900e34b3810,0xef00e94b3811,0xf500ee4c3811,0xfa00f34c3812,0x10500fd4d3813,0x11001074e3814,0x116010c4e3815]
  | 18 => #[0x11b01114f3815,0x12101164f3816,0x12c0120503917,0x1360129513918,0x13b012d513819,0x13c012e513919,0x146013752391a,0x150014053391b,0x15a014954391c,0x160014d54391d,0x169015655391e,0x16f015b55391f,0x173015e56391f,0x1790163563920,0x17d0166573920,0x183016b573921,0x18c0173583922,0x1920177583923,0x195017a593923,0x19c017f593924,0x1a501865a3925,0x1ab018b5a3926,0x1ae018e5b3926,0x1b401925b3927,0x1be01995c3928,0x1c4019d5c3929,0x1c701a05d3929,0x1ce01a65d3a2a,0x1d601ab5e392b,0x1d701ad5e3a2b,0x1dd01b15e3a2c,0x1e001b35f3a2c,0x1e601b75f3a2d,0x1ed01bb5f3a2e,0x1ef01be603a2e,0x1f601c2603a2f,0x1ff01c8613a30,0x20501cb613a31,0x20e01d1623a32,0x21401d5623a33,0x21b01d8623a34,0x21d01da633a34,0x22401de633a35,0x22d01e3643a36,0x23301e6643a37,0x23a01ea643a38,0x24001ed643a39,0x24701f0643a3a,0x24f01f5643b3b,0x25701fa653b3c,0x25501f8643b3c,0x25c01fb643b3d,0x26201fe643b3e,0x26001fc633b3e,0x25e01fb623b3e,0x26501fe623b3f,0x26201fc613b3f,0x26001fb603b3f,0x25e01f95f3b3f,0x25c01f75e3b3f,0x25901f65d3b3f,0x25301f35d3b3e,0x25201f45c3c3e,0x24e01f05b3b3e]
  | 19 => #[0x24f01f25b3c3e,0x24c01ee5a3b3e,0x24601ed5a3c3d,0x24401ec593c3d,0x24101ea583c3d,0x23a01e6583c3c,0x23801e4573c3c,0x23601e3563c3c,0x22f01df563c3b,0x22c01dd553c3b,0x22301d7543c3a,0x22001d5533c3a,0x21901d1533c39,0x21601cf523c39,0x20f01cb523c38,0x20d01c8513c38,0x20301c2503c37,0x1fc01bd503c36,0x1f901bb4f3c36,0x1ef01b44e3c35,0x1e501ad4d3c34,0x1e201ab4c3c34,0x1db01a64c3c33,0x1d1019e4b3c32,0x1c701974a3c31,0x1bf01914a3c30,0x1bc018f493c30,0x1b50189493c2f,0x1b20187483c2f,0x1ab0181483c2e,0x1a3017c483c2d,0x1a00179473c2d,0x1990173473c2c,0x1950170463c2c,0x18e016b463c2b,0x1830162453c2a,0x17c015c453c29,0x1780159443c29,0x1710153443c28,0x169014d443c27,0x1650149433c27,0x15e0143433c26,0x156013d433c25,0x14b0133423c24,0x143012d423c23,0x1370122413c22,0x130011c413c21,0x1280115413c20,0x1230111403c20,0x11b010a403c1f,0x1140103403c1e,0x10c00fc403c1d,0xfe00f03f3c1c,0xf600e83f3c1b,0xee00e13f3c1a,0xe500da3f3c19,0xd600cc3e3c18,0xce00c43e3c17,0xc500bc3e3c16,0xbc00b43e3c15,0xb300ac3e3c14,0xaa00a33e3c13,0xa1009b3e3c12,0x9800923e3c11]
  | 20 => #[0x8e00893e3c10,0x8400803e3c0f,0x6e006a3d3c0e,0x70006c3e3c0d,0x6500623e3c0c,0x5a00573e3c0b,0x4d004b3e3c0a,0x40003e3e3c09,0x30002e3e3c08,0x1a00183e3c07,0x3e3c06,0x3e3c05,0x3e3c04,0x3e3c03,0x3f3c03,0x3f3c02,0x3f3c01,0x403b00,0xf000f403b01,0x270027403b03,0x320032403b04,0x4f004f413b05,0x570056413b06,0x5f005e413b07,0x680066413b08,0x730072423b08,0x7b0079423b09,0x820080423b0a,0x8a0087423b0b,0x930090433b0b,0x9a0097433b0c,0xa2009e433b0d,0xa900a5433b0e,0xb100ac443b0e,0xb800b3443b0f,0xbf00ba443b10,0xc600c0453b10,0xcd00c7453b11,0xd400cd453b12,0xe100d9463b13,0xe800df463b14,0xf400eb473b15,0xfb00f1473b16,0x10700fc483b17,0x10e0102483b18,0x119010d493b19,0x1200113493b1a,0x12b011d4a3b1b,0x13201234a3b1c,0x13d012c4b3b1d,0x14801364c3b1e,0x14f013b4c3b1f,0x15901454d3b20,0x164014e4e3b21,0x16a01534e3b22,0x16d01554f3a22,0x175015c4f3b23,0x17f0164503b24,0x17e0163503a24,0x188016c513a25,0x18f0171513a26,0x1920174523a26,0x1980179523a27,0x1a20181533a28]
  | 21 => #[0x1a90185533a29,0x1ac0188543a29,0x1b60190553a2a,0x1bc0194553a2b,0x1c6019c563a2c,0x1cf01a3573a2d,0x1d201a6583a2d,0x1d901aa583a2e,0x1e201b1593a2f,0x1ec01b75a3a30,0x1f501be5b3a31,0x1fc01c25b3a32,0x1fe01c45c3a32,0x20501c85c3a33,0x20701ca5d3a33,0x20e01ce5d3a34,0x21101d05e3a34,0x21701d45e3a35,0x21a01d65f3a35,0x21801d35f3935,0x22301db603a36,0x22101d9603936,0x22a01de613937,0x23101e1613938,0x23301e3623938,0x23c01e8633939,0x24501ed64393a,0x24701ee65393a,0x24e01f165393b,0x25001f366393b,0x25701f566393c,0x25901f767393c,0x25f01f967393d,0x26201fb68393d,0x26401fc69393d,0x26901fb69383e,0x26a01fe69393e,0x26b01fc6a383e,0x27301ff6b383f,0x27602016c383f,0x27401fd6c373f,0x26e01fb6c373e,0x26c01fa6b373e,0x26501f86b373d,0x26301f66a373d,0x25d01f46a373c,0x25401f169373b,0x24e01ee69373a,0x24c01eb69363a,0x24a01ea68363a,0x24401e7683639,0x24101e6673639,0x23b01e3673638,0x23901e1663638,0x23301df663637,0x22a01da653636,0x22101d5643635,0x21801d1633634,0x21201cd633633,0x21001cb623633,0x20901c8623632,0x20801c6623532,0x20501c4613532,0x1ff01c0613531]
  | 22 => #[0x1fd01be603531,0x1f601bb603530,0x1f401b95f3530,0x1ed01b55f352f,0x1e401af5e352e,0x1db01a95d352d,0x1d501a55d352c,0x1d201a35c352c,0x1c9019c5b352b,0x1c301985b352a,0x1c001965a352a,0x1ba01915a3529,0x1b901905a3429,0x1b1018b593528,0x1a60182583427,0x19d017b573426,0x1940173563425,0x18e016f563424,0x1840167553423,0x1810164543423,0x17a0160543422,0x1710158533421,0x16b0153533420,0x167014f523420,0x161014b52341f,0x157014251341e,0x156014151331e,0x14d013a50341d,0x147013550341c,0x13c012b4f331b,0x13601264f331a,0x13201224e331a,0x12701194d3319,0x12101134d3318,0x116010a4c3317,0x11001054c3316,0x10b01004b3316,0x10500fb4b3315,0xfa00f04a3314,0xf400eb4a3313,0xee00e6493313,0xe800e0493312,0xdc00d5483311,0xdc00d5483211,0xd600d0483310,0xc900c447330f,0xc900c347320f,0xc300be47320e,0xbc00b746320e,0xb600b146320d,0xa800a445320c,0xa2009f45320b,0x93009044320a,0x8d008a443209,0x7c007b433208,0x760075433207,0x70006f433206,0x640063423206,0x5d005c423205,0x470046413204,0x40003f413103,0x1b001b403102,0xf000f403101,0x403100]
  | 23 => #[0x3f3100,0x3e3101,0x3e3102,0x3e3103,0x3d3104,0x3d3105,0x3c3006,0x3c3107,0x3c3008,0x3b3008,0x3b3009,0x3b300a,0x3b300b,0x3a300c,0x3a300d,0x2900243a300e,0x3f003a3a300f,0x21001c39300f,0x3b0036393010,0x4e0048393011,0x5e0057393012,0x6c0064393013,0x6b0063392f13,0x77006f392f14,0x77006e382f15,0x84007a382f16,0x8f0084382f17,0x9a008e382f18,0xa50098382f19,0xaf00a1382f1a,0xb900aa382f1b,0xc300b3382f1c,0xcd00bb382f1d,0xcb00ba382e1d,0xd500c2382e1e,0xde00ca382e1f,0xe700d2382e20,0xf000d9382e21,0xf900e1382e22,0xff00e6392e22,0x10700ed392e23,0x10f00f4392e24,0x11800fb392e25,0x1200102392e26,0x11f0100392d26,0x12c010b3a2d27,0x13401113a2d28,0x13c01173a2d29,0x144011d3a2d2a,0x14801223b2d2a,0x15001273b2d2b,0x158012d3b2d2c,0x16401373c2d2d,0x16c013c3c2d2e,0x16e013d3d2c2e,0x17601433d2c2f,0x17d01483d2c30,0x181014b3e2c30,0x18901503e2c31,0x19001553e2c32,0x19401583f2c32,0x19b015d3f2c33,0x19f0160402c33,0x1a60164402c34]
  | 24 => #[0x1ad0169402c35,0x1b0016b412c35,0x1af0168412b35,0x1b9016f422b36,0x1bc0171432b36,0x1c30175432b37,0x1cd017b442b38,0x1d4017f442b39,0x1d70181452b39,0x1da0183462b39,0x1e10186462b3a,0x1e20185472a3a,0x1e80188472a3b,0x1eb018a482a3b,0x1ee018c492a3b,0x1f5018e492a3c,0x1f801904a2a3c,0x1fe01934a2a3d,0x20101954b2a3d,0x1ff01904b293d,0x20401964c2a3d,0x20101924c293d,0x20401944d293d,0x20b01964d293e,0x20d01974e293e,0x21001994f293e,0x219019c50293f,0x21b019e51293f,0x219019951283f,0x21c019a52283f,0x21e019b53283f,0x220019c54283f,0x221019855273f,0x223019e55283f,0x223019956273f,0x225019a57273f,0x222019a58273e,0x224019b59273e,0x222019559263e,0x21c019459263d,0x21e01955a263d,0x21801945a263c,0x21b01955b263c,0x213018e5b253b,0x215018f5c253b,0x20f018e5c253a,0x209018d5c2539,0x204018c5c2538,0x20401885d2438,0x206018d5d2538,0x1fe01875d2437,0x1f901865d2436,0x1f301845d2435,0x1ed01835d2434,0x1e701825d2433,0x1e501815c2433,0x1e0017b5d2332,0x1dd017a5c2332,0x1d801795c2331,0x1d201775c2330,0x1cc01765c232f,0x1c401725b232e,0x1be01705b232d,0x1bd016c5b222d]
  | 25 => #[0x1b7016a5b222c,0x1af01675a222b,0x1a901655a222a,0x1a401635a2229,0x1a10160592229,0x19b015e592228,0x196015c592227,0x1940158592127,0x18c0154582126,0x1860151582125,0x17d014c572124,0x178014a572123,0x1750147562123,0x16f0144562122,0x16a0141562121,0x166013e552121,0x1600139552020,0x157013354201f,0x152013054201e,0x14c012d54201d,0x148012953201d,0x143012653201c,0x13a011f52201b,0x135011c52201a,0x12b0114512019,0x12a0113511f19,0x121010b501f18,0x11701034f1f17,0x11201004f1f16,0x10800f84e1f15,0x10300f44e1f14,0xf900eb4d1f13,0xf400e84d1f12,0xef00e24c1f12,0xe900de4c1e11,0xe300d84b1e11,0xde00d44b1e10,0xd300cb4a1e0f,0xcf00c74a1e0e,0xc300bc491e0d,0xb700b2481e0c,0xb300ae481e0b,0xa600a2471e0a,0x990096461d09,0x940092461d08,0x8b0089451d08,0x870084451d07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0x380038411c01,0x401c00,0x3f1c00,0x3e1c01,0x3d1c01,0x3d1c02,0x3c1c03,0x3b1c04,0x3b1c05,0x3a1b05]
  | 26 => #[0x3a1b06,0x391b07,0x391b08,0x381b08,0x381b09,0x371b0a,0x361b0b,0x361b0c,0x351b0c,0x351b0d,0x341a0d,0x341a0e,0x331a0f,0x331a10,0x321a10,0x321a11,0x311a12,0x301a13,0x301a14,0x2f1a14,0x2f1a15,0x2e1915,0x2e1916,0x2d1917,0x2c1918,0x2c1919,0x2b191a,0x2a191b,0x2a191c,0x29191c,0x29181d,0x29181e,0x28181e,0x28181f,0x271820,0x271821,0x261822,0x261823,0x251824,0x251724,0x251725,0x241726,0x20000b241727,0x231727,0x290010231728,0x140004231628,0x4a0028231729,0x45002322162a,0x5d003622162b,0x70004522162c,0x62003821162c,0x74004721162d,0x84005421162e,0x7e004d21152e,0x8d005821152f,0x91005a201530,0x9e0064201531,0xab006e201532,0xb80076201533,0xb2006f201433,0xbd0078201434,0xc9007f201435,0xd30086201436,0xde008d201437]
  | 27 => #[0xe2008c201338,0xec0091201339,0xf20096211339,0xfc009b21133a,0xf5009421123a,0x10500a021133b,0xff009921123b,0x104009d22123b,0x10d00a122123c,0x11b00a923123d,0x11500a123113d,0x11a00a424113d,0x12200a824113e,0x12800ab25113e,0x12d00ae26113e,0x12600a626103e,0x12e00a826103f,0x13300ab27103f,0x13700ae28103f,0x13600a7290f3f,0x13c00b029103f,0x13a00aa2a0f3f,0x13f00ac2b0f3f,0x14300ae2c0f3f,0x14100a62d0e3f,0x14600a82e0e3f,0x14400a92f0e3e,0x14800ab300e3e,0x14c00ac310e3e,0x14500a2310d3e,0x14400a3320d3d,0x14800a4330d3d,0x14700a5340d3c,0x13f009a340c3c,0x14b00a6350d3c,0x144009b350c3c,0x148009d360c3c,0x142009c360c3b,0x147009d370c3b,0x146009e380c3a,0x1430093390b3a,0x13d0093390b39,0x14200943a0b39,0x13c00933a0b38,0x14100943b0b38,0x13c00943b0b37,0x14000953c0b37,0x13b00943c0b36,0x13f00953d0b36,0x13800893d0a36,0x13300893d0a35,0x138008a3e0a35,0x13300893e0a34,0x137008a3f0a34,0x132008a3f0a33,0x12b007d3f0933,0x132008a400a32,0x126007d400931,0x12a007e410931,0x126007e410930,0x121007e41092f,0x125007e42092f,0x120007e42092e,0x11a007143082d]
  | 28 => #[0x115007143082c,0x115007144082b,0x111007144082a,0x1060070440729,0x10c0071440829,0x10c007d450828,0x106007d450728,0x102007d450727,0xfe007d450726,0xf9007d450725,0xfe0089460725,0xfa0089460724,0xf60089460723,0xf00089460623,0xec0089460622,0xe80089460621,0xe40089460620,0xe0008946061f,0xdc008946061e,0xd8008946061d,0xd4008946061c,0xcf008946051c,0xcb008946051b,0xc8008946051a,0xc40089460519,0xc00089460518,0xbc0089460517,0xb80089460417,0xb40089460416,0xb10089460415,0xad0089460414,0xaa0089460413,0x9f007d450412,0x9b007d450411,0x98007d450410,0x95007d45040f,0x91007d45030f,0x8e007d45030e,0x85007044030e,0x82007044030d,0x7f007044030c,0x7c007044030b,0x6e006143030a,0x6b006143020a,0x6a0061430309,0x670061430308,0x630061430207,0x55004f420207,0x52004f420206,0x50004f420205,0x4f004f420204,0x3a0038410204,0x380038410203,0x10000e400202,0x80007400101,0x400100,0x3f0100,0x3e0101,0x3e0102,0x3d0002,0x3d0103,0x3d0104,0x3c0004,0x3c0005]
  | 29 => #[0x3b0006,0x3b0007,0x3a0007,0x3a0008,0x390009,0x39000a,0x38000a,0x38000b,0x37000c,0x37000d,0x36000d,0x36000e,0x35000f,0x340010,0x340011,0x330011,0x330012,0x320012,0x320013,0x310014,0x310015,0x300015,0x300016,0x2f0017,0x2e0017,0x2e0018,0x2d0019,0x2d001a,0x2c001a,0x2c001b,0x2b001c,0x2a001c,0x2a001d,0x29001e,0x29001f,0x28001f,0x280020,0x270020,0x270021,0x260021,0x260022,0x250023,0x240024,0x230025,0x220026,0x210027,0x210028,0x200028,0x200029,0x1f002b,0x1e002b,0x170135,0x160136,0x160137,0x150137,0x150138,0x140138,0x140139,0x140239,0x130239,0x13023a,0x13023b,0x12023b,0x12033b]
  | 30 => #[0x12023c,0x12033c,0x11033c,0x11033d,0x10033d,0x10043d,0x10043e,0x10043f,0x10053f,0x10063f,0x10073f,0x10073e,0x11073e,0x12083e,0x12073d,0x12083d,0x13083d,0x14083c,0x15093c,0x15093b,0x16093b,0x1f000317093b,0x17093a,0x16000118093a,0x230004180a39,0x90000190939,0x41000e190a39,0x3c000d1a0a38,0x1000011a0a37,0x38000b1b0a37,0x4e00151c0a37,0x34000a1c0a36,0x4f00171c0b36,0x6000211d0b36,0x4c00161d0b35,0x5e00201e0b35,0x4900151e0b34,0x5b001f1f0b34,0x4600141f0b33,0x59001f200b33,0x57001e210b32,0x410013210b31,0x640029220c31,0x620029230c30,0x50001e230c2f,0x600029240c2f,0x5f0029250c2e,0x690033260d2d,0x5c0029270c2c,0x680033270d2c,0x670033280d2b,0x660034290d2a,0x6500342a0d29,0x5500292a0d28,0x6e003d2b0e28,0x5e00332b0e27,0x5e00342c0e26,0x5e00352d0e25,0x5e00362e0e24,0x4e002a2e0e23,0x5f00382f0e23,0x4f002c2f0e22,0x50002e300e21,0x580035300f21]
  | 31 => #[0x590038310f20,0x48002b310f1f,0x5a003a320f1f,0x4a002d320f1e,0x4d0031330f1d,0x3a0022330f1c,0x55003a34101c,0x45002d34101b,0x42002b350f1a,0x48003135101a,0x350021351019,0x3b0027361018,0x230013361017,0x40002d371017,0x2c001c371016,0x350025381015,0x39002a381115,0x230016381114,0x2e0021391113,0xd0005391112,0x2300183a1111,0x3a1110,0x3a110f,0x1900103b110f,0x3b110e,0x3b110d,0x1700103c120d,0x3c120c,0x3c120b,0x3c120a,0x3d120a,0x3d1209,0x3d1208,0x3d1207,0x3e1307,0x3e1306,0x3e1205,0x3e1304,0x3f1303,0x3f1302,0x3f1301,0x3f1300,0x3f1400,0x401400,0xd000d401401,0x170017401402,0x210020401403,0x2a0029401404,0x330031401405,0x3b0039401406,0x430040401407,0x440041401507,0x4c0048401508,0x40003c3f1509,0x4900453f150a,0x53004d3f150b,0x5b00553f150c,0x64005c3f150d,0x6c00643f150e,0x74006a3f150f,0x68005f3e160f,0x7100663e1610,0x79006e3e1611,0x8100753e1612]
  | 32 => #[0x8a007b3e1613,0x9100823e1614,0x8700783d1614,0x8f007e3d1615,0x9100803d1715,0x9900873d1716,0x9600823c1617,0x9700843c1717,0xa0008b3c1718,0xa800913c1719,0xa7008f3b171a,0xaf00963b171b,0xaf00943a171c,0xb100973a181c,0xb9009d3a181d,0xc100a33a181e,0xba009c39181e,0xc200a239181f,0xca00a8391820,0xcb00a8381821,0xd300ad381822,0xcc00a7371822,0xd400ad371823,0xd600b0371923,0xd800b0361924,0xe000b6361925,0xd900b0351925,0xe200b6351926,0xea00bb351927,0xe300b6341927,0xec00bb341928,0xe500b6331928,0xee00bb331929,0xe700b6321929,0xf300c0321a2a,0xfb00c5321a2b,0xf500c0311a2b,0xfd00c6311a2c,0xf700c1301a2c,0x10000c6301a2d,0xfa00c12f1a2d,0x10200c72f1a2e,0x10500c72e1a2f,0x10200c72d1b2f,0x10b00cd2d1b30,0x11400d22d1b31,0x10e00cd2c1b31,0x11100ce2b1b32,0x11500cf2a1b33,0x11800d0291b34,0x11200cc281b34,0x11600d0281c34,0x11f00d6281c35,0x11900d2271c35,0x12200d7271c36,0x11d00d3261c36,0x12600d8261c37,0x12100d4251c37,0x12a00da251c38,0x12400d5241c38,0x11f00d1231c38,0x12c00dc231d39,0x12700d8221d39,0x13000dd221d3a]
  | 33 => #[0x12b00d9211d3a,0x12f00db201d3b,0x12a00d61f1d3b,0x13300dc1f1d3c,0x13200dd1e1e3c,0x12d00d91d1e3c,0x13600df1d1e3d,0x13100db1c1e3d,0x12c00d71b1e3d,0x13600dd1b1e3e,0x13100d91a1e3e,0x13500de1a1f3e,0x13000da191f3e,0x13400dc181f3f,0x12f00d7171f3f,0x13300dd17203f,0x12e00d816203f,0x12900d415203f,0x12300cf14203f,0x12800d514213f,0x12200d013213f,0x11700c813213e,0x11100c312213e,0x11600c912223e,0x11b00cd13223e,0x10a00c012223d,0xfe00b812223c,0x10300bd12233c,0xf700b412233b,0xfd00b913233b,0xf100b013233a,0xeb00ad142339,0xef00b1142439,0xe200a8142438,0xe900ae152438,0xdd00a4152437,0xd700a0162436,0xc90095162435,0xd1009c172435,0xc70096172534,0xcf009d182534,0xbd008d182433,0xc10092182533,0xbb008e192532,0xad0081192531,0xb600891a2531,0xa7007d1a2530,0xb000851b2530,0xa100791b252f,0x9b00741c252e,0x9e00781c262e,0x8e006a1c262d,0x9800741d262d,0x8800651d262c,0x9200701e262c,0x8100601e262b,0x7b005b1f262a,0x6600491f2629,0x740056202629,0x5f0043202628,0x640048202728,0x5c0042212727,0x55003c222726,0x4d0036232725]
  | 34 => #[0x2a0017232724,0x45002f242724,0x1a000b242723,0x252722,0x252721,0x262821,0x272820,0x27271f,0x27281f,0x28281e,0x29281d,0x29281c,0x2a281c,0x2a281b,0x2b281a,0x2b2819,0x2c2819,0x2c2818,0x2d2917,0x2e2916,0x2e2915,0x2f2915,0x2f2914,0x302914,0x302913,0x312912,0x322911,0x322910,0x332910,0x332a0f,0x342a0e,0x34290d,0x352a0d,0x352a0c,0x362a0c,0x362a0b,0x372a0a,0x382a09,0x392a08,0x392a07,0x3a2a06,0x3b2a05,0x3b2b05,0x3c2b04,0x3c2b03,0x3d2b03,0x3d2b02,0x3e2b01,0x3f2b00,0x402b00,0xf000f402b01,0x380038412b01,0x390039412b02,0x510051422b03,0x560056422b04,0x570056422c04,0x6a0069432c05,0x6f006e432c06,0x7a0079442c06,0x80007e442c07,0x850083442c08,0x8f008d452c08,0x940092452c09,0x9a0097452c0a]
  | 35 => #[0xa2009f462c0a,0xa800a4462c0b,0xae00aa462c0c,0xbb00b6472c0d,0xc100bb472c0e,0xcd00c7482c0f,0xce00c7482d0f,0xd300cd482d10,0xdf00d8492d11,0xe500dd492d12,0xf100e74a2d13,0xf700ec4a2d14,0xfd00f14a2d15,0x10800fb4b2d16,0x10e01004b2d17,0x11401054b2d18,0x11f010f4c2d19,0x11f01104c2e19,0x12501154c2e1a,0x12b01194c2e1b,0x132011e4c2e1c,0x13c01274d2e1d,0x142012c4d2e1e,0x14901314d2e1f,0x14f01364d2e20,0x155013a4d2e21,0x159013e4e2e21,0x15f01434e2e22,0x16601474e2e23,0x16601494e2f23,0x16d014d4e2f24,0x17301524e2f25,0x17a01564e2f26,0x180015b4e2f27,0x187015f4e2f28,0x18d01644e2f29,0x19401684e2f2a,0x19a016c4e2f2b,0x19b016f4e302b,0x1a201734e302c,0x1a901774e302d,0x1a501744d302d,0x1ac01794d302e,0x1b3017d4d302f,0x1b901814d3030,0x1c001854d3031,0x1bd01824c3031,0x1c401874c3032,0x1cb018b4c3033,0x1cc018d4c3133,0x1d301914c3134,0x1cf018c4b3034,0x1d0018f4b3134,0x1d701934b3135,0x1d401904a3135,0x1db01944a3136,0x1e201984a3137,0x1df0196493137,0x1e6019a493138,0x1e30197483138,0x1eb019b483139,0x1e80199473139,0x1f101a047323a,0x1ee019e46323a]
  | 36 => #[0x1f501a246323b,0x1f2019f45323b,0x1fa01a345323c,0x1f701a144323c,0x1f4019f43323c,0x1fb01a343323d,0x1f901a142323d,0x1fa01a442333d,0x1ff01a641333e,0x1fd01a341323e,0x1fc01a440333e,0x1f901a13f333e,0x20101a53f333f,0x1fe01a33e333f,0x1fb01a03d333f,0x1f8019e3c333f,0x1f4019b3b333f,0x1f6019f3b343f,0x1f3019c3a343f,0x1f101993a333f,0x1f0019a39343f,0x1ed019738343f,0x1ea019437343f,0x1e6019236343f,0x1db018a35343e,0x1d8018734343e,0x1d6018833353e,0x1c9017d32343d,0x1cb017f32353d,0x1c7017d31353d,0x1bf017731353c,0x1bb017430353c,0x1af016b2f353b,0x1ac01682e353b,0x1a301622e353a,0x19601592d3539,0x198015b2d3639,0x19001552d3638,0x18c01512c3638,0x183014b2c3637,0x17601412b3636,0x16c013a2b3635,0x16301332b3634,0x15f012f2a3634,0x15501272a3633,0x14c01202a3632,0x14301182a3631,0x13901112a3630,0x13b01132a3730,0x131010b2a372f,0x12200fe29372e,0x12701032a372e,0x11d00fb2a372d,0x11800f529372d,0x10d00ed29372c,0x11300f22a372c,0x10800e92a372b,0xfe00e02a372a,0xf300d72a3729,0xe800cd2a3728,0xdd00c42a3727,0xd100b92a3726,0xd800c02b3726,0xcd00b62b3725]
  | 37 => #[0xc000ab2b3724,0xb500a12b3823,0xa700942b3722,0xb1009e2c3822,0xa400922c3821,0x9600852c3820,0x8700772c381f,0x9100812d381f,0x8200732d381e,0x7100632d381d,0x6d00602e381c,0x59004d2e381b,0x4000362e381a,0x5500492f381a,0x3b00312f3819,0x2100172f3818,0x1d0014303817,0x180011313816,0x13000d313815,0xe000a323814,0x90006323813,0xa0007333912,0x40003333911,0x333810,0x343910,0x34390f,0x35390f,0x35390e,0x35390d,0x36390d,0x36390c,0x37390b,0x38390a,0x383909,0x393908,0x393907,0x3a3907,0x3a3906,0x3b3905,0x3c3904,0x3c3903,0x3d3903,0x3d3902,0x3e3901,0x3e3900,0x3f3900,0x403900,0xf000f403901,0x3a003a413a02,0x520052423a03,0x520052423903,0x580057423a04,0x6b006a433a05,0x7c007b443a06,0x8c008a453a07,0x910090453a08,0xa0009e463a09,0xad00ab473a0a,0xb300b0473a0b,0xba00b7483a0b,0xc000bd483a0c,0xcc00c8493a0d,0xd200ce493a0e,0xd800d44a3a0e]
  | 38 => #[0xde00d94a3a0f,0xea00e44b3a10,0xf000e94b3a11,0xf500ef4c3a11,0xfb00f44c3a12,0x10600fe4d3a13,0x11101084e3a14,0x117010d4e3a15,0x11c01124f3a15,0x12201174f3a16,0x12c0121503a17,0x136012a513a18,0x13c012f513a19,0x1460138523a1a,0x1500141533a1b,0x15b014a543b1c,0x161014f543b1d,0x16a0157553a1e,0x16b0158553b1e,0x171015c553b1f,0x1740160563b1f,0x17a0165563b20,0x17e0168573b20,0x184016d573b21,0x18e0175583b22,0x1940179583b23,0x197017d593b23,0x19d0181593b24,0x1a601895a3b25,0x1ad018d5a3b26,0x1b001905b3b26,0x1b601955b3b27,0x1bf019c5c3b28,0x1c501a05c3b29,0x1c801a35d3b29,0x1cf01a75d3b2a,0x1d801ae5e3b2b,0x1de01b25e3b2c,0x1e101b55f3b2c,0x1e701b95f3b2d,0x1ee01bd5f3b2e,0x1f001c0603b2e,0x1f701c3603b2f,0x20001ca613b30,0x20601ce613b31,0x20f01d3623b32,0x21601d7623b33,0x21c01db623b34,0x21e01dd633b34,0x22501e0633b35,0x22f01e8643c36,0x23401e9643b37,0x23601eb643c37,0x23c01ef643c38,0x23b01ec643b38,0x24301f2643c39,0x24c01f7653c3a,0x24901f5643c3a,0x25201fa653c3b,0x25001f8643c3b,0x25901fd653c3c,0x25701fb643c3c,0x25d01fe643c3d,0x2640201643c3e]
  | 39 => #[0x26201ff633c3e,0x25f01fe623c3e,0x2660201623c3f,0x26401ff613c3f,0x26201fe603c3f,0x25f01fc5f3c3f,0x25d01fb5e3c3f,0x25b01f95d3c3f,0x25401f65d3c3e,0x24d01f15a3c3e,0x3f3b00,0x400040413c03,0x480047413c04,0x6c006b423c07,0x8c008a433c0a,0x9c0099443c0b,0xa300a0443c0c,0xaa00a6443c0d,0xb800b4453c0e,0xbf00ba453c0f,0xcd00c7463c10,0xd300cd463c11,0xda00d4463c12,0xe000d9473c12,0xe700e0473c13,0xf300eb483c14,0xfa00f1483c15,0x10600fc493c16,0x10c0102493c17,0x118010c4a3c18,0x11f01124a3c19,0x12301174b3c19,0x12a011c4b3c1a,0x13501264c3c1b,0x13b012c4c3c1c,0x14601354d3c1d,0x14d013b4d3c1e,0x151013f4e3c1e,0x15701444e3c1f,0x162014d4f3c20,0x16c0156503c21,0x172015b503c22,0x176015f513c22,0x17c0164513c23,0x187016c523c24,0x1900174533c25,0x1970179533c26,0x19a017d543c26,0x1a00180543b27,0x1a40184553c27,0x1ab0189553c28,0x1b30190563b29,0x1b40191563c29,0x1be0198573c2a,0x1c3019c573b2b,0x1c6019e583b2b,0x1cd01a3583b2c,0x1d001a5593b2c,0x1d601aa593b2d,0x1d901ac5a3b2d,0x1e001b15a3b2e,0x1e201b35b3b2e,0x1e901b75b3b2f,0x1f201be5c3b30]
  | 40 => #[0x1f501c05d3b30,0x1fb01c45d3b31,0x20501cb5e3b32,0x20e01d15f3b33,0x21701d7603b34,0x22001dc613b35,0x22901e2623b36,0x23201e7633b37,0x23801ea633b38,0x24401f1653b39,0x24d01f6663b3a,0x25501fa673b3b,0x25801fc683b3b,0x25e01ff683b3c,0x25f01fd693a3c,0x2600200693b3c,0x2670203693b3d,0x26802016a3a3d,0x27002046b3a3e,0x25d01fa69393c,0x25501f668393b,0x24c01f267393a,0x24301ed663939,0x23c01e7663838,0x23b01e9653938,0x23401e6653937,0x23301e3653837,0x23001e1643837,0x22a01de643836,0x22101d9633835,0x21f01d7623835,0x21801d4623834,0x20f01ce613833,0x20601c9603832,0x1fd01c35f3831,0x1f401bd5e3830,0x1eb01b75d382f,0x1e501b35d382e,0x1e201b05c382e,0x1dc01ac5c382d,0x1d801a85b372d,0x1d301a65b382c,0x1d001a35a382c,0x1c8019d5a372b,0x1bf019659372a,0x1b6018f583729,0x1ac0188573728,0x1a30181563727,0x19d017c563726,0x1990179553726,0x1930174553725,0x189016d543724,0x1800165533723,0x1790160533722,0x176015c523722,0x16f0158523721,0x165014f513720,0x15b014750371f,0x151013e4f371e,0x150013d4f361e,0x14a01384f361d,0x140012f4e361c,0x13a012a4e361b,0x13501254d361b]
  | 41 => #[0x12f01204d361a,0x12401174c3619,0x119010d4b3618,0x11301074b3617,0x10800fd4a3616,0x10100f84a3615,0xfc00f3493615,0xf600ed493614,0xea00e2483613,0xe400dc483612,0xd700d1473611,0xd100cb473610,0xc400bf46360f,0xb600b145350e,0xaf00ab45350d,0x9a009744350b,0x840082433509,0x6b006a423507,0x4e004e413505,0x3f3401,0x3e3404,0x3d3406,0x3d3407,0x3c3409,0x3c340a,0x2700243c340b,0x2500233c330b,0x1900163b340c,0x3500313b340d,0x3400303b330d,0x4700423b330e,0x5600513b330f,0x64005e3b3310,0x62005c3a3311,0x6f00683a3312,0x7b00743a3313,0x87007f3a3314,0x9200893a3315,0x9c00933a3316,0xa7009c3a3317,0xb100a53a3318,0xb000a43a3218,0xba00ae3a3319,0xc400b63a331a,0xc300b53a321a,0xcc00bd3a321b,0xd500c53a321c,0xde00cd3a321d,0xe500d43b321d,0xed00db3b321e,0xf600e23b321f,0xfe00ea3b3220,0x10700f13b3221,0x10f00f83b3222,0x11700fe3b3223,0x11c01043c3223,0x124010a3c3224,0x12301093c3124,0x12b010f3c3125,0x13301153c3126,0x138011a3d3126,0x14001203d3127,0x14801263d3128,0x15401313e3129]
  | 42 => #[0x15c01363e312a,0x163013c3e312b,0x16701403f312b,0x16f01453f312c,0x17501493f302d,0x17b014f40312d,0x182015440312e,0x181015240302e,0x184015541302e,0x18b015a41302f,0x193015f413030,0x1960162423030,0x19d0167423031,0x1a8016e433032,0x1af0173433033,0x1b20176443033,0x1b9017a443034,0x1c40181453035,0x1c50181462f35,0x1cc0185462f36,0x1cf0187472f36,0x1d6018b472f37,0x1d9018e482f37,0x1e00191482f38,0x1e30194492f38,0x1ea0197492f39,0x1ed01994a2f39,0x1f6019f4b2f3a,0x1f4019b4b2e3a,0x1fe01a14c2e3b,0x20101a34d2e3b,0x20a01a74e2e3c,0x20d01a94f2e3c,0x21301ac4f2e3d,0x21601ae502e3d,0x21901af512e3d,0x21701ab512d3d,0x22001af522d3e,0x22201b1532d3e,0x22501b2542d3e,0x22b01b4542d3f,0x22e01b6552d3f,0x23001b7562d3f,0x23201b9572d3f,0x23301b5582c3f,0x23501b7592c3f,0x23801b85a2c3f,0x23a01b95b2c3f,0x23801b45b2b3f,0x23401b45c2b3e,0x23601b55d2b3e,0x23001b35d2b3d,0x23301b55e2b3d,0x22c01b35e2b3c,0x22a01ae5e2a3c,0x22d01af5f2a3c,0x22701ae5f2a3b,0x22101ac5f2a3a,0x21901a65f2939,0x21b01ab5f2a39,0x21301a55f2938,0x21501a6602938,0x20d01a35f2937,0x20701a25f2936]
  | 43 => #[0x20101a05f2935,0x1fb019e5f2934,0x1fa019a5f2834,0x1f401985f2833,0x1ee01965f2832,0x1eb01945e2832,0x1e501925e2831,0x1e001905e2830,0x1da018e5e282f,0x1d8018a5e272f,0x1d7018c5d282f,0x1d1018a5d282e,0x1ca01845d272d,0x1c201805c272c,0x1bc017d5c272b,0x1b301785b272a,0x1ae01765b2729,0x1a501705a2728,0x19f016d5a2727,0x19e016b5a2627,0x19801685a2626,0x1950165592626,0x1900162592625,0x187015c582624,0x1810159582623,0x1780153572622,0x1730150572621,0x1690147562520,0x160014055251f,0x15a013d55251e,0x142012b53251b,0x12a0118512518,0x120010e502417,0x11a010a502416,0x11001024f2415,0x311f13,0x2e1f17,0x2d1e18,0x2d1e19,0x2c1e1a,0x2b1e1b,0x2b1e1c,0x2a1e1d,0x2a1e1e,0x291e1f,0x291d1f,0x291d20,0x281d21,0x21000f281d22,0x290015271d23,0x490030271d24,0x4e0033261d25,0x640046261d26,0x5f0041261c26,0x710051261c27,0x630044251c27,0x760053251c28,0x860061251c29,0x8a0063241c2a,0x98006f241c2b,0xa6007a241c2c,0xa20075241b2c,0xae0080241b2d,0xb20081231b2e]
  | 44 => #[0xbe008b231b2f,0xca0094231b30,0xd5009c231b31,0xdc009f231a32,0xe600a6231a33,0xf100ad231a34,0xfb00b4231a35,0x10400ba231a36,0x10000b5231936,0x10a00bb231937,0x10f00c0241937,0x11800c5241938,0x12100cb241939,0x12f00d425193a,0x12b00ce25183a,0x13400d225183b,0x13900d626183b,0x14100da26183c,0x14600de27183c,0x14e00e227183d,0x14900db27173d,0x14e00de28173d,0x15a00e529173e,0x15a00e12a163e,0x15f00e82a173e,0x15e00e32b163e,0x16600e62b163f,0x16a00e92c163f,0x16e00eb2d163f,0x16900e42d153f,0x16e00e62e153f,0x17200e82f153f,0x17600eb30153f,0x17a00ed31153f,0x17900e732143f,0x17d00e933143f,0x17a00e934143e,0x17e00eb35143e,0x18200ec36143e,0x17d00e436133e,0x17b00e437133d,0x17f00e638133d,0x18200e739133d,0x17c00e639133c,0x17800dd39123c,0x18000e83a133c,0x17b00df3a123c,0x17f00e03b123c,0x17900df3b123b,0x17d00e03c123b,0x17700e03c123a,0x17b00e13d123a,0x17a00d83e113a,0x17500d83e1139,0x17800d93f1139,0x17300d83f1138,0x17700d9401138,0x17100d9401137,0x16f00d9411136,0x16a00cf411036,0x16900d0421035,0x16300cf421034,0x16700d0431034,0x16100d0431033]
  | 45 => #[0x16100c6440f33,0x15f00d0441032,0x15600c6440f31,0x15a00c6450f31,0x15400c6450f30,0x14f00c6450f2f,0x15300c6460f2f,0x14e00c6460f2e,0x14500bb460e2d,0x14400bb470e2c,0x13f00bb470e2b,0x13900bb470e2a,0x13900bb480e29,0x13400bb480e28,0x12b00b0480d27,0x12600b0480d26,0x12100b0480d25,0x12100b0490d24,0x11c00b0490d23,0x11900a8490c23,0x11700b0490d22,0x11000a8490c21,0x10b00a8490c20,0x10600a8490c1f,0x10200a8490c1e,0xfd00a8490c1d,0xf900a8490c1c,0xf600a8490b1c,0xec009e480b1b,0xe8009e480b1a,0xe3009e480b19,0xdf009e480b18,0xda009e480b17,0xd6009e480b16,0xd1009e480b15,0xcb0097470b15,0xc50094470a14,0xc00094470a13,0xbc0094470a12,0xb1008a460a11,0xad0089460a10,0xa80089460a0f,0xa7008946090f,0xa40089460a0e,0x97007d45090d,0x92007d45090c,0x8e007d45090b,0x81007344090a,0x7d0072440909,0x690062430807,0x660061430806,0x380038410802,0x3b0605,0x390608,0x37060b,0x36060d,0x35050e,0x34050f,0x320512,0x310413,0x300414,0x2f0416,0x2d0417,0x2d0418]
  | 46 => #[0x2c0419,0x2c041a,0x2b031a,0x2b031b,0x29031c,0x29031d,0x28031e,0x28031f,0x27021f,0x260320,0x250221,0x250222,0x240223,0x230224,0x220225,0x11003f,0x12003f,0x12013f,0x13003e,0x13013e,0x14013e,0x15013d,0x15023d,0x16023d,0x16023c,0x17023c,0x18023c,0x18033b,0x19023b,0x19033b,0x1a033a,0x1b0339,0x1c0339,0x1c0439,0x1c0438,0x1d0438,0x1d0437,0x1e0437,0x1f0437,0x1f0436,0x200436,0x200435,0x210435,0x210534,0x220534,0x230533,0x240532,0x240531,0x250631,0x260630,0x26062f,0x27062f,0x2d000728062f,0x28062e,0x29062d,0x1400012a062c,0x3d000f2a072c,0x4000112b072b,0x4300132c072a,0x2d000a2c0729,0x4600152d0729,0x32000c2d0728,0x4900182e0728,0x4b001b2e0827]
  | 47 => #[0x4e001e2f0826,0x3c00122f0726,0x3c00142f0825,0x510021300825,0x400018300824,0x540024310824,0x45001b310823,0x49001f320822,0x380015320821,0x58002d330921,0x4a0024330920,0x5c0031340920,0x4f002834091f,0x53002d35091e,0x45002335091d,0x34001735091c,0x4b002936091c,0x530031360a1c,0x450027360a1b,0x43002537091a,0x4b002d370a1a,0x3c0022370a19,0x430029380a18,0x33001d380a17,0x4a0030390a17,0x3d0026390a16,0x2b0018390a15,0x4a00343a0b15,0x3d002a3a0b14,0x2c001c3a0b13,0x3900283b0b12,0x28001a3b0b11,0x3600283c0b10,0x26001b3c0b0f,0x700023c0b0e,0x28001e3d0b0d,0x2c00223d0c0d,0x1800103d0c0c,0x3d0c0b,0x3e0c09,0x3e0c08,0x3e0c07,0x3f0c05,0x3f0d04,0x3f0e01,0x3f0e02,0x3f0e03,0x3f0e04,0x3f0e05,0xd000b3f0e06,0x21001d3f0e07,0x22001f3f0f07,0x2f002b3f0f08,0x2800223e0f0a,0x35002f3e0f0b,0x4100393e0f0c,0x4b00423e0f0d,0x56004c3e100e,0x43003a3d100e,0x4c00413d0f0f,0x4e00443d100f,0x59004c3d1010,0x6200543d1011,0x5c004e3c1012]
  | 48 => #[0x6600563c1013,0x70005d3c1014,0x6e005b3b1115,0x7800633b1116,0x81006a3b1117,0x75005f3a1117,0x7e00663a1118,0x87006d3a1119,0x7c0063391119,0x85006a39111a,0x84006738111b,0x8d006e38111c,0x90007238121c,0x99007938121d,0x99007737121e,0xa2007e37121f,0x98007536121f,0xa1007c361220,0xa1007a351221,0xae0085351322,0xa5007d341322,0xab007f341223,0xae0084341323,0xaf0083331324,0xb80089331325,0xb00082321325,0xb90089321326,0xba0088311327,0xc70093311428,0xbf008d301428,0xc90093301429,0xc1008c2f1429,0xca00932f142a,0xcc00922e142b,0xce00922d142c,0xd000922c142d,0xde009e2c152e,0xd700982b152e,0xe0009e2b152f,0xd900992a152f,0xdc0099291530,0xe5009f291531,0xde009a281531,0xe800a0281532,0xe1009a271532,0xeb00a0271533,0xe900a1261633,0xec00a2251634,0xef00a2241635,0xe9009d231635,0xf200a3231636,0xf100a4221736,0xfb00aa221737,0xef009f211637,0xf400a5211737,0xfe00ac211738,0xf800a7201738,0xfc00a81f1739,0xf500a31e1739,0xff00a91e173a,0x10400af1e183a,0xfe00ab1d183a,0x10200ac1c183b,0xfc00a71b183b]
  | 49 => #[0x10700ae1b183c,0x10100a91a183c,0x10000aa19193c,0x10a00b119193d,0x10400ac18193d,0x10900ae17193e,0x10300a916193e,0x10200ab151a3e,0x10d00b1151a3f,0x10700ad141a3f,0x10100a8131a3f,0x10000a9121b3f,0xfa00a4111b3f,0xff00aa111c3f,0xf300a2111c3e,0xed009d101c3e,0xe00094101c3d,0xe6009a101d3d,0xed00a0111d3d,0xe00097111d3c,0x312413,0x322512,0x332410,0x34250f,0x37250b,0x38250a,0x3a2607,0x3f003e412703,0x5c005b422705,0x740072432707,0x8a0087442709,0x9f009b45280b,0xb200ad46280d,0xb800b246280e,0xc500be47280f,0xcb00c3472810,0xd100c8472811,0xd700cf482811,0xdd00d4482912,0xe300d9482913,0xef00e4492914,0xf500e9492915,0xfb00ee492916,0x10100f3492917,0x10c00fd4a2918,0x11201014a2919,0x11901074a2a1a,0x11f010c4a2a1b,0x11f010b4a291b,0x12a01154b2a1c,0x130011a4b2a1d,0x136011f4b2a1e,0x13d01244b2a1f,0x14301284b2a20,0x149012d4b2a21,0x15001314b2a22,0x15601364b2a23,0x15701384b2b23,0x15d013c4b2b24,0x16401414b2b25,0x16a01454b2b26,0x171014a4b2b27,0x177014e4b2b28,0x17e01524b2b29]
  | 50 => #[0x18401574b2b2a,0x18b015b4b2b2b,0x189015a4a2c2b,0x18f015e4a2c2c,0x19601634a2c2d,0x19d01674a2c2e,0x1a4016b4a2c2f,0x1a00168492c2f,0x1a7016c492c30,0x1ae0170492c31,0x1b10171482c32,0x1ba0178482d33,0x1be017a472d34,0x1c5017e472d35,0x1c2017b462d35,0x1c9017f462d36,0x1cd0180452d37,0x1d40184452d38,0x1d10182442d38,0x1d30185442e38,0x1d70187432e39,0x1db0188422e3a,0x1d80186412e3a,0x1e0018a412e3b,0x1dd0187402e3b,0x1e4018b402e3c,0x1e101893f2e3c,0x1df018a3e2f3c,0x1e7018e3e2f3d,0x1e4018b3d2f3d,0x1e8018c3c2f3e,0x1e5018a3b2f3e,0x1e101873a2f3e,0x1e60189392f3f,0x1de018536303f,0x1db018235303f,0x1d8017f34303f,0x1d4017d33303f,0x1d3017d32313f,0x1cd017731303f,0x1d0017a31313f,0x1cc017830313f,0x1c4017330313e,0x1c001702f313e,0x1bd016d2e313e,0x1b401672e313d,0x1b101642d313d,0x1ad01612c313d,0x1af01642c323d,0x1a3015b2b323c,0x19601522a323b,0x192014f29323b,0x189014829323a,0x1810142293239,0x17c013e283239,0x17e0141283339,0x175013b283338,0x1730138283238,0x16c0134283337,0x1680130273337,0x15e0129273336,0x1550122273335,0x14b011a273334,0x13d010e263333]
  | 51 => #[0x1330107263332,0x12b0101263431,0x11f00f6263330,0x12100f9263430,0x11600f026342f,0x10c00e726342e,0x10100de26342d,0x10700e427342d,0xfc00db27342c,0xf100d127342b,0xe600c827342a,0xda00be273429,0xce00b3273428,0xd700bc283528,0xcb00b2283527,0xbc00a4283426,0xbe00a6283526,0xb1009b283525,0xac0097293524,0x9e008a293523,0x8f007c293522,0x9a00862a3522,0x8a00782a3521,0x7a00692a3520,0x7500652b351f,0x6200532b351e,0x5c004f2c351d,0x4400372c351c,0x3e00322d351b,0x1c00132d361a,0x1800102e3619,0x14000d2e3618,0xf000a2f3617,0xa0007303616,0x50004303615,0x313614,0x313613,0x323612,0x323611,0x34360e,0x36360b,0x37370a,0x383708,0x3a3705,0x760076443805,0xe300de4b380f,0x10000f84d3812,0x10a01024e3813,0x125011a503816,0x189016f573922,0x1a20183593925,0x1ba01965b3928,0x1cb01a35c3a2a,0x1d301a85d392b,0x1d401aa5d3a2b,0x1da01ae5d3a2c,0x1e301b55e3a2d,0x1ea01b95e3a2e,0x1f301bf5f3a2f,0x1f901c35f3a30,0x1fc01c5603a30,0x20201c9603a31,0x20901cd603a32,0x20b01cf613a32]
  | 52 => #[0x21201d3613a33,0x21801d6613a34,0x21f01da613a35,0x22101dc623a35,0x22801df623a36,0x22e01e3623a37,0x23501e6623a38,0x23b01e9623a39,0x24301ef623b3a,0x24201ec623a3a,0x24a01f2623b3b,0x25101f5623b3c,0x24e01f3613b3c,0x25501f6613b3d,0x25c01f9613b3e,0x25901f8603b3e,0x25701f65f3b3e,0x25701f45c3b3f,0x25501f35b3b3f,0x25301f15a3b3f,0x25001ef593b3f,0x24901ec593b3e,0x24701ea583b3e,0x24801ed583c3e,0x24501e9573b3e,0x24601ec573c3e,0x24401ea563c3e,0x24201e7563b3e,0x23d01e6563c3d,0x23a01e4553c3d,0x23801e2543c3d,0x22e01dd533c3c,0x22c01db523c3c,0x22501d7523c3b,0x22201d5513c3b,0x22001d3503c3b,0x21801cf503c3a,0x21601cd4f3c3a,0x20f01c84f3c39,0x20c01c64e3c39,0x20201bf4d3c38,0x1ff01bd4c3c38,0x1f801b94c3c37,0x1ee01b24b3c36,0x1eb01af4a3c36,0x1e401aa4a3c35,0x1da01a3493c34,0x1d701a0483c34,0x1cf019b483c33,0x1c50193473c32,0x1ba018b463c31,0x1b30186463c30,0x1b00183453c30,0x1a8017e453c2f,0x19e0175443c2e,0x1960170443c2d,0x193016c433c2d,0x18b0167433c2c,0x1880163423c2c,0x180015e423c2b,0x1780158423c2a,0x16d014e413c29,0x1660148413c28,0x15a013e403c27]
  | 53 => #[0x1520138403c26,0x146012d3f3c25,0x13e01263f3c24,0x13601203f3c23,0x12e01193f3c22,0x12901143e3c22,0x121010d3e3c21,0x11901063e3c20,0x11100ff3e3c1f,0x10300f23d3c1e,0xfa00eb3d3c1d,0xf200e43d3c1c,0xe900dc3d3c1b,0xe100d43d3c1a,0xd100c63c3c19,0xc800bd3c3c18,0xbf00b53c3c17,0xb500ac3c3c16,0xac00a33c3c15,0xa2009a3c3c14,0x9800913c3c13,0x8d00873c3c12,0x83007d3c3c11,0x7700723c3c10,0x6c00673c3c0f,0x5f005b3c3c0e,0x51004e3c3c0d,0x42003f3c3c0c,0x2e002c3c3c0b,0x4700453d3c0b,0x3700353d3c0a,0x2100203d3c09,0x3d3c08,0x3d3c07,0x3d3c06,0x3e3c02,0x400040413b03,0x480047413b04,0x6c006b423b07,0x8c008a433b0a,0x9c0099443b0b,0xa3009f443b0c,0xaa00a6443b0d,0xb800b4453b0e,0xbf00ba453b0f,0xcc00c7463b10,0xd300cd463b11,0xda00d3463b12,0xe000d9473b12,0xe700df473b13,0xf300ea483b14,0xf900f0483b15,0x10500fb493b16,0x10c0101493b17,0x117010c4a3b18,0x11e01114a3b19,0x12301164b3b19,0x129011c4b3b1a,0x13401254c3b1b,0x13b012b4c3b1c,0x14501344d3b1d,0x14c013a4d3b1e,0x150013e4e3b1e,0x15601434e3b1f]
  | 54 => #[0x161014c4f3b20,0x16b0155503b21,0x172015a503b22,0x174015c513a22,0x17c0163513b23,0x186016b523b24,0x185016a523a24,0x18f0172533a25,0x1950177533a26,0x199017a543a26,0x19f017f543a27,0x1a20182553a27,0x1a90187553a28,0x1b2018e563a29,0x1bc0195573a2a,0x1c2019a573a2b,0x1c5019d583a2b,0x1cc01a1583a2c,0x1cf01a4593a2c,0x1d501a8593a2d,0x1d801ab5a3a2d,0x1df01af5a3a2e,0x1e101b15b3a2e,0x1e801b65b3a2f,0x1f101bc5c3a30,0x1f401be5d3a30,0x1fa01c25d3a31,0x20401c95e3a32,0x20d01cf5f3a33,0x21601d4603a34,0x21d01d7613935,0x22601dd623936,0x22f01e2633937,0x23601e5633938,0x23801e7643938,0x24101eb653939,0x24a01f066393a,0x25301f467393b,0x25b01f868393c,0x26d02006a393e,0x26d01fd6b383e,0x25a01f369373c,0x25201ef68373b,0x24c01ed68373a,0x24801e867363a,0x23f01e4663639,0x23601e0653638,0x23001dd653637,0x22e01db643637,0x22701d8643636,0x21f01d4633635,0x21c01d2623635,0x21601cf623634,0x20d01c9613633,0x20401c4603632,0x20301c1603532,0x1fa01bc5f3531,0x1f101b65e3530,0x1e801b05d352f,0x1e201ad5d352e,0x1df01aa5c352e,0x1d901a65c352d,0x1d601a45b352d,0x1cf01a05b352c]
  | 55 => #[0x1cd019e5a352c,0x1c6019a5a352b,0x1bd019359352a,0x1b4018c583529,0x1b3018a583429,0x1aa0185573528,0x1a0017c563427,0x19a0178563426,0x1970175553426,0x1900170553425,0x1870169543424,0x17d0161533423,0x177015c533422,0x1730159523422,0x16d0154523421,0x163014c513420,0x159014350341f,0x14f013b4f341e,0x14e013a4f331e,0x14901364f341d,0x13e012d4e341c,0x13801274e331b,0x13301234d331b,0x12d011e4d331a,0x12201144c3319,0x118010a4b3318,0x11101054b3317,0x10600fb4a3316,0x10000f64a3315,0xfb00f1493315,0xf400eb493314,0xe900e0483313,0xe200db483312,0xd600cf473311,0xd600cf473211,0xd000c9473310,0xc300bd46330f,0xc200bd46320f,0xb500b045320e,0xae00aa45320d,0x99009644320b,0x830081433209,0x6a0069423207,0x4e004d413205,0x3f3101,0x3e3104,0x3d3006,0x3d3107,0x3c3009,0x3c300a,0x22001f3c300b,0xf000c3b300c,0x30002c3b300d,0x44003f3b300e,0x53004e3b300f,0x61005b3b3010,0x5f00593a3011,0x6c00653a3012,0x7900713a3013,0x7800703a2f13,0x83007b3a2f14,0x8e00853a2f15,0x99008e3a2f16,0xa300983a2f17]
  | 56 => #[0xad00a03a2f18,0xb600a93a2f19,0xc000b13a2f1a,0xc900ba3a2f1b,0xd200c13a2f1c,0xdb00c93a2f1d,0xe100ce3b2e1d,0xe900d63b2e1e,0xf100dd3b2e1f,0xfa00e43b2e20,0x10200eb3b2e21,0x10a00f23b2e22,0x11200f83b2e23,0x11800fd3c2e23,0x12001043c2e24,0x128010a3c2e25,0x12f01103c2e26,0x13401153d2e26,0x13301133d2d26,0x13b01193d2d27,0x142011f3d2d28,0x14f01293e2d29,0x156012e3e2d2a,0x15e01343e2d2b,0x16201383f2d2b,0x169013d3f2d2c,0x17101423f2d2d,0x1750146402d2d,0x17c014b402d2e,0x17e014c412c2e,0x1850150412c2f,0x18d0155412c30,0x1900158422c30,0x197015d422c31,0x1a10164432c32,0x1a90168432c33,0x1ac016b442c33,0x1b3016f442c34,0x1bd0176452c35,0x1be0175462b35,0x1c50179462b36,0x1c8017b472b36,0x1cf017e472b37,0x1d20181482b37,0x1d90184482b38,0x1dc0186492b38,0x1e20189492b39,0x1e5018c4a2b39,0x1ef01914b2b3a,0x1ed018d4b2a3a,0x1f601914c2a3b,0x1f901934d2a3b,0x20201974e2a3c,0x20501994f2a3c,0x20b019b4f2a3d,0x20e019d502a3d,0x20c019850293d,0x211019e512a3d,0x20e019a51293d,0x217019d52293e,0x21a019f53293e,0x21c01a054293e,0x22301a254293f,0x22501a355293f]
  | 57 => #[0x225019f56283f,0x22801a057283f,0x22a01a158283f,0x22d01a259283f,0x22a019c59273f,0x22f01a35a283f,0x22d019d5a273f,0x22f019e5b273f,0x22b019e5c273e,0x22e019f5d273e,0x22b01995d263e,0x22601985d263d,0x22801995e263d,0x22201985e263c,0x22401995f263c,0x21c01925f253b,0x21701915f253a,0x21101905f2539,0x20b018f5f2538,0x209018a5f2438,0x20e0190602538,0x20301895f2437,0x1fe01885f2436,0x1f801875f2435,0x1f201865f2434,0x1ed01855f2433,0x1e5017e5f2332,0x1e3017d5e2332,0x1dd017c5e2331,0x1d8017a5e2330,0x1d201795e232f,0x1cf01775d232f,0x1ca01765d232e,0x1c401745d232d,0x1c301705d222d,0x1ba016c5c222c,0x1b5016b5c222b,0x1ac01675b222a,0x1a701655b2229,0x19e01605a2228,0x199015e5a2227,0x198015b5a2127,0x19201595a2126,0x18f0156592126,0x18a0154592125,0x181014f582124,0x17c014c582123,0x1730147572122,0x16e0144572121,0x164013c562020,0x15b013655201f,0x155013355201e,0x13e012353201b,0x125010f511f18,0x11c0108501f17,0x1170104501f16,0x10d00fc4f1f15,0x311a13,0x2f1915,0x2e1917,0x2d1918,0x2d1919,0x2c191a,0x2b191b]
  | 58 => #[0x2b191c,0x2a181d,0x2a181e,0x29181f,0x291820,0x281821,0x281822,0x271823,0x160006271824,0x271724,0x261725,0x3a001e261726,0x540033261727,0x3f0022251727,0x580035251728,0x50002e251628,0x6b0045251729,0x68004024162a,0x79004e24162b,0x88005a24162c,0x96006424162d,0x9a006623162e,0x94006023152e,0xa1006923152f,0xad0072231530,0xb9007b231531,0xc40082231532,0xcf008a231533,0xca0083231433,0xd4008a231434,0xde0090231435,0xe80096231436,0xf2009c231437,0xf800a1241437,0xfb009f241338,0x10400a4241339,0x11300ac25133a,0x10d00a525123a,0x11b00b025133b,0x11500a925123b,0x11b00ac26123b,0x12300b026123c,0x12800b327123c,0x13000b627123d,0x12a00ae27113d,0x12f00b128113d,0x13b00b729113e,0x14000b92a113e,0x14400bc2b113e,0x13e00b32b103e,0x14500b52b103f,0x14a00b72c103f,0x14e00ba2d103f,0x14800b02d0f3f,0x15300bc2e103f,0x15100b42f0f3f,0x15500b6300f3f,0x15900b8310f3f,0x15700af320e3f,0x15b00b1330e3f,0x15900b1340e3e,0x15d00b2350e3e,0x16100b4360e3e,0x15b00a9360d3e]
  | 59 => #[0x15900a9370d3d,0x15d00aa380d3d,0x16100ab390d3d,0x15c00ab390d3c,0x15500a0390c3c,0x16000ac3a0d3c,0x15900a03a0c3c,0x15d00a13b0c3c,0x15800a13b0c3b,0x15c00a13c0c3b,0x15600a13c0c3a,0x15a00a23d0c3a,0x15700963e0b3a,0x15300963e0b39,0x15700973f0b39,0x15200963f0b38,0x1560097400b38,0x1510097400b37,0x1500097410b36,0x149008b410a36,0x148008b420a35,0x143008b420a34,0x147008b430a34,0x142008b430a33,0x13f007e440933,0x141008b440a32,0x136007e440931,0x13a007e450931,0x136007e450930,0x131007e45092f,0x135008946092f,0x131008946092e,0x126008946082d,0x126009447082c,0x122009447082b,0x11e009447082a,0x118009e480729,0x11e009e480829,0x11a009e480828,0x114009e480728,0x110009e480727,0x10c009e480726,0x108009e480725,0x10900a8490724,0x10500a8490723,0xff00a8490623,0xfb00a8490622,0xf800a8490621,0xf400a8490620,0xf000a849061f,0xed00a849061e,0xe900a849061d,0xe500a849061c,0xe000a849051c,0xd7009e48051b,0xd4009e48051a,0xd0009e480519,0xcd009e480518,0xc9009e480517,0xc5009e480417,0xc2009e480416,0xbe009e480415,0xb80094470415,0xb40094470414]
  | 60 => #[0xb10094470413,0xae0094470412,0xa30089460411,0xa00089460410,0x9d008946040f,0x9a008946030f,0x97008946030e,0x8b007d45030d,0x88007d45030c,0x86007d45030b,0x79007044030a,0x76007044020a,0x760070440309,0x610061430206,0x380038410202,0x3d0102,0x3c0104,0x3b0005,0x390008,0x37000b,0x35000e,0x34000f,0x310013,0x300014,0x2f0016,0x2d0017,0x2d0018,0x2c0019,0x2b001a,0x2b001b,0x29001c,0x29001d,0x28001e,0x27001f,0x260020,0x250021,0x250022,0x240023,0x230024,0x220025,0x11063f,0x12063f,0x12073f,0x13073e,0x14073e,0x14083e,0x15073d,0x15083d,0x6000016083d,0x16083c,0x17083c,0x56001518093c,0x3e000c18093b,0x53001419093b,0x5000131a093a,0x64001f1b0a39,0x5e001a1c0939,0x7200271c0a39,0x62001f1c0a38,0x7000261d0a38,0x5f001e1d0a37,0x6e00261e0a37,0x7a002d1f0a37,0x6c00261f0a36]
  | 61 => #[0x7b00311f0b36,0x870038200b36,0x790031200b35,0x850038210b35,0x770031210b34,0x830038220b34,0x810038230b33,0x800039240b32,0x720031240b31,0x8a0043250c31,0x880043260c30,0x7b003b260c2f,0x870043270c2f,0x91004b280c2f,0x860044280c2e,0x8d004d290d2d,0x8400452a0c2c,0x8c004e2a0d2c,0x8c004f2b0d2b,0x8b00502c0d2a,0x7f00482c0d29,0x8a00512d0d29,0x7f00492d0d28,0x91005a2e0e28,0x8500522e0e27,0x8500532f0e26,0x7a004b2f0e25,0x850055300e25,0x7a004d300e24,0x850056310e24,0x7a004f310e23,0x7b0051320e22,0x6f0048320e21,0x810059330f21,0x750050330f20,0x81005b340f20,0x760053340f1f,0x780055350f1e,0x6c004d350f1d,0x600043350f1c,0x6e0050360f1c,0x73005536101c,0x67004c36101b,0x65004b370f1a,0x69004f37101a,0x5d0046371019,0x61004a381018,0x540040381017,0x64004e391017,0x580045391016,0x4c003a391015,0x60004e3a1115,0x5400443a1114,0x4700393a1113,0x4e00403b1112,0x4000343b1111,0x49003d3c1110,0x3b00323c110f,0x2b00233c110e,0x3900313d110d,0x3b00333d120d,0x2c00253d120c,0x1600113d120b,0x1c00183e1209]
  | 62 => #[0x3e1208,0x3e1207,0x3f1205,0x3f1304,0x3f1401,0x3f1402,0x3f1403,0x3f1404,0x3f1405,0x1800163f1406,0x2800253f1407,0x2900263f1507,0x3500323f1508,0x32002d3e150a,0x3e00393e150b,0x4a00433e150c,0x54004d3e150d,0x5e00553e150e,0x4c00443d150e,0x57004e3d150f,0x5900503d160f,0x6300593d1610,0x6c00613d1611,0x68005c3c1612,0x7200653c1613,0x7b006d3c1614,0x7900693b1615,0x7b006b3b1715,0x8400733b1716,0x8b00783b1617,0x8200703a1717,0x8c00783a1718,0x9500803a1719,0x8b0076391719,0x94007e39171a,0x94007c38171b,0x9d008338171c,0x9f008638181c,0xa8008e38181d,0xa9008c37181e,0xb2009337181f,0xa9008b36181f,0xb20093361820,0xb30092351821,0xbc0099351822,0xb40092341822,0xbe0099341823,0xc0009c341923,0xc2009c331924,0xcb00a3331925,0xc3009c321925,0xcd00a3321926,0xcf00a3311927,0xd800aa311928,0xd100a3301928,0xda00aa301929,0xd300a42f1929,0xdf00ae2f1a2a,0xe200af2e1a2b,0xe400b02d1a2c,0xe700b12c1a2d,0xf000b72c1a2e,0xea00b12b1a2e,0xf300b82b1a2f]
  | 63 => #[0xed00b22a1a2f,0xf000b72a1b2f,0xf300b8291b30,0xfd00be291b31,0xf700b9281b31,0x10000bf281b32,0xfa00ba271b32,0x10300c1271b33,0xfd00bc261b33,0x10100bd251b34,0x10500c2251c34,0x10800c3241c35,0x10200be231c35,0x10c00c5231c36,0x10600c0221c36,0x11000c6221c37,0x10a00c1211c37,0x11400c8211c38,0x10e00c3201c38,0x11600ca1f1d39,0x11100c51e1d39,0x11b00cc1e1d3a,0x11500c71d1d3a,0x11a00c91c1d3b,0x11400c41b1d3b,0x11e00cb1b1d3c,0x12200d01b1e3c,0x11d00cc1a1e3c,0x11700c7191e3c,0x12100ce191e3d,0x11c00c9181e3d,0x12100cb171e3e,0x12500d1171f3e,0x12000cc161f3e,0x11a00c8151f3e,0x12500cf151f3f,0x11f00ca141f3f,0x11e00cb13203f,0x11800c612203f,0x11d00cb12213f,0x11700c611213f,0x10c00be11213e,0x10500b910213e,0x10a00be10223e,0xfe00b610223d,0x10400bb11223d,0xf800b211223c,0x312913,0x322912,0x342a0f,0x35290d,0x372a0b,0x382a0a,0x3a2a07,0x3f003f412b03,0x5c005b422c05,0x750073432c07,0x8b0089442c09,0xa0009c452c0b,0xb400af462c0d,0xba00b4462c0e,0xc700c0472c0f,0xc700c1472d0f,0xcd00c6472d10]
  | 64 => #[0xd300cc472d11,0xd900d2482d11,0xdf00d7482d12,0xe600dc482d13,0xf100e7492d14,0xf700ec492d15,0xfe00f1492d16,0x10400f7492d17,0x10f01004a2d18,0x11501064a2d19,0x11601074a2e19,0x11c010c4a2e1a,0x12301114a2e1b,0x12d011a4b2e1c,0x134011f4b2e1d,0x13a01244b2e1e,0x14001294b2e1f,0x147012e4b2e20,0x14d01334b2e21,0x15401384b2e22,0x15a013c4b2e23,0x15b013e4b2f23,0x16201434b2f24,0x16801484b2f25,0x16f014c4b2f26,0x17501514b2f27,0x17c01564b2f28,0x183015a4b2f29,0x189015f4b2f2a,0x19001644b2f2b,0x18e01634a302b,0x19501674a302c,0x19c016c4a302d,0x1a201704a302e,0x1a901754a302f,0x1a6017249302f,0x1ad0176493030,0x1b4017a493031,0x1b8017c483032,0x1bf0180483033,0x1c00183483133,0x1c40185473134,0x1c30182473034,0x1cb0189473135,0x1c80186463135,0x1cf018b463136,0x1d4018c453137,0x1db0190453138,0x1d8018e443138,0x1dc0190433139,0x1e3019542323a,0x1e0019241323a,0x1e7019641323b,0x1e4019440323b,0x1ec019840323c,0x1e801963f323c,0x1e501933e323c,0x1ed01973e323d,0x1ea01953d323d,0x1eb01983d333d,0x1f0019a3c333e,0x1ee01973c323e,0x1ed01973b333e,0x1ea01953a333e]
  | 65 => #[0x1ee019639333f,0x1eb019438333f,0x1e8019137333f,0x1e4018f36333f,0x1e3018f35343f,0x1de018934333f,0x1e0018c34343f,0x1dd018a33343f,0x1d9018732343f,0x1d6018431343f,0x1d2018130343f,0x1ca017c30343e,0x1c701792f343e,0x1c301762e343e,0x1c501792e353e,0x1bb01712e343d,0x1b901702d353d,0x1b5016d2c353d,0x1a901642b353c,0x19c015b2a353b,0x198015729353b,0x190015129353a,0x186014a293539,0x1840149283639,0x17b0143283638,0x172013c283637,0x16e0138273637,0x1640131273636,0x15b0129273635,0x1510122273634,0x1430116263633,0x139010e263632,0x12f0106263631,0x12400fd263630,0x12600ff263730,0x11c00f726372f,0x11100ee26372e,0x10600e526372d,0x10c00eb27372d,0x10100e127372c,0xf600d827372b,0xeb00ce27372a,0xdf00c4273729,0xd300b9273728,0xdb00c0283728,0xce00b6283727,0xc200aa283726,0xb5009f283725,0xb0009b293724,0xa40090293823,0x930081293722,0x9f008c2a3822,0x90007f2a3821,0x8000702a3820,0x7b006b2b381f,0x68005a2b381e,0x6300562c381d,0x4c00402c381c,0x46003b2d381b,0x29001c2d381a,0x25001a2e3819,0x2100172e3818,0x1d00142f3817,0x180011303816]
  | 66 => #[0x13000d303815,0xe000a313814,0x90006313813,0xa0007323912,0x40003323911,0x333910,0x34390e,0x36390b,0x37390a,0x383908,0x3a3905,0x770076443a05,0xe400df4b3a0f,0x10000f94d3a12,0x10b01034e3a13,0x126011c503a16,0x18a0172573b22,0x1a30186593b25,0x1bc01995b3b28,0x1cc01a55c3b2a,0x1d501ac5d3b2b,0x1db01b05d3b2c,0x1e401b75e3b2d,0x1eb01bb5e3b2e,0x1f401c15f3b2f,0x1fa01c55f3b30,0x1fd01c7603b30,0x20301cb603b31,0x20a01cf603b32,0x20d01d1613b32,0x21301d5613b33,0x21901d9613b34,0x22201de623b35,0x22a01e4623c36,0x22f01e5623b37,0x23101e8623c37,0x23701eb623c38,0x23e01ee623c39,0x24501f2623c3a,0x24b01f5623c3b,0x25201f8623c3c,0x25001f6613c3c,0x25601f9613c3d,0x25d01fc613c3e,0x25b01fb603c3e,0x25901f95f3c3e,0x25901f75c3c3f,0x25601f65b3c3f,0x25401f45a3c3f,0x25201f2593c3f,0x24b01ef593c3e]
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
  k < 4275 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 19, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4275) : validPacked i := by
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
  have hh := validCert_4256 ⟨i-4256,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,1024,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1900180018001700170016001500140013001200110010000f000e000d000c,0x23002300220022002100200020001f001e001e001d001d001c001b001b001a,0x2f002e002d002c002b002a002a002a00290028002700260026002500250024,0x3a003a00390039003800370037003600360035003500340033003200310030,0x450044004400430042004200410040003f003e003e003d003c003b003b003b,0x4c004b004a004a004a00490049004900480048004800470046004600450045,0x540054005300520052005200520051004f0050004f004e004e004d004d004c,0x56005600560056005600560056005600560055005500550055005500540054,0x59005800570057005700570057005700570057005700570057005700560056,0x5d005d005d005c005b005b005b005b005b005a005a005a0058005a005a0059,0x650064006300620061006100610060005f005f005f005e005e005e005e005d,0x6e006d006d006c006b006a006a006900690069006900680068006700670066,0x7a00790079007800770076007500740074007300730072007100710070006f,0x84008400830082008100810080007f007f007e007e007d007d007c007c007b,0x9100900090008f008e008d008d008c008b008a008900880088008700860085,0x9e009d009c009c009b009a009a009900980097009600950095009400930092,0xaa00aa00a900a800a800a700a600a500a400a300a300a200a100a100a0009f,0xb700b600b500b500b400b300b300b200b100b000b000af00ae00ad00ac00ab,0xc500c400c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b7,0xd200d100d000cf00ce00cd00cc00cb00cb00ca00c900c900c800c700c700c6,0xdd00dc00db00da00da00d900d800d700d600d600d500d500d400d300d300d2,0xe700e600e500e500e400e400e300e200e100e100e000e000df00de00de00de,0xf300f300f200f100f100f000ef00ee00ee00ed00ec00ec00eb00ea00e900e8,0xfd00fc00fc00fb00fa00fa00fa00f900f900f800f700f700f700f600f500f4,0x10601060106010501040104010301030102010101010100010000ff00fe00fe,0x10d010d010d010c010c010b010b010b010a010a010a01090109010801070107,0x113011301130112011201120111011101110111011001100110010f010e010d,0x119011901190118011701170117011701160116011601160115011501140113,0x120011f011e011e011e011e011d011d011d011c011b011b011b011b011a0119,0x127012701260125012501250124012401230123012301220122012201210120,0x131013101310130012e012f012e012d012d012c012c012b012b012a01290128,0x13c013b013b013a013a01390138013701360135013501340133013301330132,0x14801480147014601450144014401430142014201410140013f013e013d013c,0x155015401530152015101500150014f014e014e014d014c014c014b014a0149,0x162016201610160015f015e015d015d015c015b015b015a0159015801570156,0x16f016f016e016d016c016b016a016a01690168016801670166016501640163,0x17e017d017c017b017a01790178017801770176017501740173017201710170,0x18c018b018a018a01890188018701860185018401830183018201810180017f,0x1980198019701970196019501940193019201910190018f018e018d018d018c,0x1a301a201a201a101a101a001a0019f019e019d019c019b019b019a019a0199,0x1ac01ac01ab01ab01ab01aa01aa01a901a901a801a801a701a701a601a501a4,0x1b301b301b201b201b201b101b001b001af01af01af01ae01ae01ad01ad01ad,0x1ba01ba01ba01ba01b901b801b801b801b701b701b601b601b501b401b401b3,0x1c201c101c101bf01bf01c001bf01be01be01bd01bd01bc01bc01bc01bb01ba,0x1c801c701c701c601c601c601c601c501c501c501c401c401c401c301c301c2,0x1ce01ce01cd01cc01cc01cc01cb01cb01ca01ca01ca01c901c901c901c801c8,0x1d801d701d701d601d601d501d401d301d301d201d101d001d001d001cf01cf,0x1e301e201e101e001df01df01de01dd01dd01dc01db01da01da01d901d801d8,0x1ee01ee01ed01ec01eb01eb01ea01e901e901e801e701e701e601e501e501e4,0x1f601f601f501f501f401f401f301f301f201f201f101f101f001f001ef01ef,0x20102010200020001ff01fe01fe01fd01fd01fc01fb01fa01f901f801f801f7,0x20c020c020b020b020a02090209020802070207020602060205020402030202,0x21902180218021702160216021502140213021202110210020f020e020e020d,0x226022602260225022402230222022102210220021f021e021d021c021b021a,0x235023402330232023102310230022f022e022d022c022b022a022902280227,0x2440243024202410240023f023e023d023c023b023a023a0239023802370236,0x25202510250024f024e024d024c024c024b024a024902480247024602450245,0x25e025d025c025b025a025a0259025902580258025702570256025502540253,0x26a0269026802680267026602660265026502640263026202610260025f025e,0x27402730273027302720272027102710270026f026f026e026d026c026c026b,0x27c027c027c027b027a027a027a027902780278027802770276027502750275,0x281028102810281028102800280027f027f027f027e027e027e027d027d027c,0x282028202820282028202820282028202820282028202820282028102810281,0x285028402810283028302820282028202820282028202820282028202820282,0x28c028b028a028a028a028a0289028902890288028702860286028502850285,0x29702970296029502950294029302920292029102900290028f028e028d028c,0x2a302a302a202a102a002a0029f029e029e029d029c029b029a029902990298,0x2ad02ac02ac02ab02ab02aa02a902a802a802a702a702a602a602a502a402a4,0x2ba02b902b802b702b602b502b402b402b302b302b202b102b002af02ae02ad,0x2c702c602c602c502c402c302c202c102c002bf02bf02be02bd02bc02bb02ba,0x2d502d402d302d202d102d002cf02ce02ce02cd02cd02cc02cb02ca02c902c8,0x2e202e102e102e002df02df02de02dd02dc02db02da02da02d902d802d702d6,0x2ee02ed02ec02eb02ea02e902e902e802e802e702e602e602e502e402e302e3,0x2fa02f902f902f802f702f602f502f402f402f302f202f202f102f002f002ef,0x3060305030403030302030203010301030002ff02ff02fe02fd02fd02fc02fb,0x3130312031203110310030f030e030d030c030b030b030a0309030903080307,0x32103210320031f031e031d031c031b031a031a031903180317031603150314,0x32c032b032b032a032903290328032703270326032603250324032303220322,0x1b701b70338033703360336033503340333033203310330032f032e032e032d,0x341034103400340033f033e033d033c033c033c033b033a03390339033901b7,0x347034703470347034603460346034603450345034403430343034303430342,0x34d034d034c034b034b034b034b034a034a034a034a034a0349034903480348,0x352035103510351035103510350034f034e034f034f034e034e034e034e034d,0x358035703570357035603560356035603550354035303530352035203520352,0x36103610360035f035e035d035d035c035b035b035b035a035a035a03590358,0x36d036c036c036b036a03690368036703670366036503640364036303620362,0x379037803770376037603750375037403740373037203710370036f036f036e,0x386038503840383038203810380037f037f037e037e037d037c037b037a037a,0x39503940393039203910390038f038e038d038c038b038a0389038903880387,0x3a303a203a203a103a0039f039e039d039c039c039b039a0399039803970396,0x3b003af03af03ae03ad03ac03ab03aa03a903a903a803a703a703a603a503a4,0x3be03bd03bd03bc03bb03ba03ba03b903b803b703b603b503b403b303b203b1,0x3c803c703c703c603c603c503c403c403c303c203c203c103c003c003bf03bf,0x3d503d403d303d203d103d003cf03cf03ce03cd03cd03cc03cc03cb03ca03c9,0x3de03dd03dc03dc03db03da03da03da03d903d803d803d703d703d603d603d5,0x3e703e703e603e603e603e503e403e303e303e203e203e203e103e003e003df,0x3f203f103f003ef03ef03ee03ee03ed03ec03ec03eb03ea03ea03e903e903e8,0x3fa03f903f803f803f703f703f603f603f503f503f400ff00ff00ff03f303f2,0x4010401040003ff03fe03fe03fe03fd03fd03fc03fc03fc03fb03fb03fb03fa,0x408040704070406040604060405040504040404040404030403040304030402,0x40f040f040f040e040e040d040d040d040c040c040c040b040b040b040a0409,0x41604160416041504140414041404140413041304130412041104110410040f,0x41e041e041e041d041d041d041d041c041c041b041a04190418041704170417,0x42804270427042604250425042404230423042204220421042104210420041f,0x43504340433043204310430042f042f042e042e042d042d042c042b042a0429,0x44104400440043f043e043d043c043c043b043a043904380438043704370436,0x44c044b044b044a044904490448044704470446044604450444044304420441,0x45b045a045a0459045804570456045504540453045204510450044f044e044d,0x4680467046704660465046504640463046204610460045f045e045e045d045c,0x475047404730472047104700470046f046e046d046c046b046b046a04690469,0x482048104810480047f047e047d047d047c047b047a04790478047804770476,0x48f048e048d048c048b048a048a048904880487048704860486048504840483,0x49b049a04990498049804970497049604950494049304930492049104900490,0x4a504a504a404a404a404a304a304a204a104a004a0049f049e049d049c049b,0x4ac04ac04ac04ab04ab04aa04aa04aa04aa04a904a804a704a704a604a604a6,0x4b104b004b0004c004c004a04af004b004b04ae04ae04ae04ae04ad04ad04ad,0x4b504b504b504b504b404b404b404b304b304b304b304b304b304b204b204b2,0x4b904b904b904b904b804b804b804b804b704b704b704b704b704b704b604b5,0x4c004bf04bf04be04be04bd04bd04bc04bb04bb04bb04bb04ba04ba04ba04b9,0x4c904c804c804c704c604c604c604c504c404c304c304c304c204c204c104c0,0x4d204d104d004d004cf04cf04cf04ce04cd04cc04cc04cb04ca04ca04ca04c9,0x4da04d904d904d804d704d704d704d604d604d504d404d404d304d304d304d2,0x4e604e504e404e404e304e204e204e104e004df04df04de04dd04dd04dc04db,0x4f104f004ef04ee04ee04ed04ed04ec04eb04eb04eb04ea04e904e904e804e7,0x4fb04fa04fa04f904f804f804f704f704f604f504f504f404f304f304f204f2,0x50605050505050405030502050205010500050004ff04fe04fe04fd04fd04fc,0x5100510050f050e050d050c050b050a050a05090508050805070506]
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

def localPhase1 : Phase := ⟨146,73,1088,64⟩
def refs1 : Array ℕ := #[0x51b051a05190518051705160516051505140513051300030002051205110000,0x5280527052705260526052505240523052205210520051f051e051d051c051b,0x5320532053105310530052f052f052e052d052d052c052c052b052a052a0529,0x53e053e053d053c053b053a053a053905380537053605350535053405340533,0x54805480547054705460545054505440544054305430542054105410540053f,0x55405530552055105500550054f054e054d054c054c054b054a054905490549,0x55c055b055a055a055a05590559055905580558055805570556055605550554,0x5640563056205610561056105610560055f055f055f055e055e055d055d055c,0x566056605660566056605660566056605660565056505650565056505630564,0x569056905680567056705680567056705670567056705670567056705660566,0x56d056d056d056c056b056b056b056b056b056a056a056a0569056a056a0569,0x575057405740573057205720572057105700570056f056e056e056e056e056d,0x57e057d057c057b057a05790579057805780578057805770577057605760576,0x58905880588058705860585058505840584058305830582058105810580057f,0x594059405930592059105910590058f058f058e058e058d058d058c058b058a,0x5a105a005a0059f059e059d059d059c059b059a059905980598059705960595,0x5b005af05ae05ad05ac05ab05aa05a905a805a705a605a505a505a405a305a2,0x5bc05bc05bb05ba05ba05b905b805b705b605b505b505b405b305b305b205b1,0x5c705c605c505c505c405c305c305c205c105c005c005c005bf05be05be05bd,0x5d305d205d205d105d005cf05ce05ce05cd05cc05cc05cb05ca05c905c805c7,0x5df05de05dd05dd05dc05db05db05da05da05d905d805d805d705d605d505d4,0x5ea05e905e905e805e805e705e605e505e405e405e305e305e205e105e005df,0x5f405f405f305f305f205f205f105f005ef05ef05ee05ee05ed05ec05eb05eb,0x5ff05ff05fe05fd05fd05fc05fb05fa05fa05f905f805f805f705f605f505f5,0x609060806080607060606060606060506050604060306030603060206010600,0x61206130612061106100610060f060f060e060d060d060c060c060b060a060a,0x61c061c061b061a061a06190619061906180618061806170617061606150614,0x62206220622062106210620061f061f061f061f061e061e061e061d061d061c,0x628062806280627062606260625062506240624062406240623062306230622,0x62e062e062d062d062d062d062c062c062c062b062a062a062a062a06290628,0x6350635063506340634063406330633063206320632063106310630062f062e,0x63f063f063e063d063c063c063c063b063b063a063a06390639063806370636,0x64a064906490648064806470646064506440643064306420641064106410640,0x656065606550654065306520652065106500650064f064e064d064c064b064a,0x663066206610660065f065e065e065d065c065c065b065a065a065906580657,0x66f066f066e066d066c066b066a066a06690668066806670666066506650664,0x67c067c067b067a067906780678067806770676067506740673067206710670,0x68b068a06890688068706860685068506840683068206810680067f067e067d,0x69906980697069706960695069406930692069106900690068f068e068d068c,0x6a406a406a306a306a206a106a106a0069f069e069d069c069b069a069a0699,0x6b006af06af06ae06ae06ad06ac06ab06aa06a906a906a806a806a706a606a5,0x6b906b906b806b806b806b706b706b606b606b506b406b306b306b206b206b1,0x6c006c006bf06bf06bf06be06be06be06bd06bd06bd06bc06bc06bb06ba06ba,0x6c806c806c806c806c706c606c606c506c306c406c306c306c206c106c106c0,0x6d006cf06ce06cd06cd06cd06cd06cc06cc06cb06cb06ca06ca06ca06c906c8,0x6d706d606d606d506d506d506d506d406d406d306d206d206d206d106d106d0,0x6dd06dd06dc06db06db06db06da06da06d906d906d906d806d806d806d706d7,0x6e706e606e606e506e506e406e306e206e206e106e006df06df06df06de06de,0x6f206f106f006ef06ee06ee06ed06ec06ec06eb06ea06e906e906e806e706e7,0x6fd06fd06fc06fb06fa06fa06f906f806f806f706f606f606f506f406f406f3,0x7070707070607050704070307020702070107010700070006ff06ff06fe06fe,0x7120712071107110710070f070f070e070e070d070c070b070a070907090708,0x71e071e071d071d071c071b071a071907180718071707170716071507140713,0x72c072b072a072907280728072707260725072407230722072107200720071f,0x738073807380737073607360735073407340733073207310730072f072e072d,0x74707460745074407430743074207410740073f073e073d073c073b073a0739,0x756075507540753075207510750074f074e074d074c074c074b074a07490748,0x7640763076207610760075f075e075e075d075c075b075a0759075807570757,0x770076f076e076d076c076c076b076b076a076a076907690768076707660765,0x26a026902680268026702660266026502650264026307720771026002600770,0x77507740273077407730272027102710270026f026f026e026d026c026c026b,0x77f077e077e077d077c077c077c077b077a077a077907780777077607760776,0x78607860786078607860785078407830783078307820782078207810780077f,0x789078907880788078807880788078807880788078707870787078607860786,0x78c078b078b078a078a078a0789078907890789078907890789078907890789,0x79307920791079107910791079007900790078f078e078d078d078c078c078c,0x79d079d079c079b079b079a0799079807980797079607960795079407940793,0x7aa07aa07a907a807a707a707a607a507a507a407a307a207a107a0079f079e,0x7b407b307b307b207b207b107b007af07af07ae07ae07ad07ad07ac07ab07ab,0x7c007bf07be07bd07bc07bb07ba07ba07b907b907b807b807b707b607b507b4,0x7cd07cc07cc07cb07ca07c907c807c707c607c507c507c407c307c207c107c0,0x7db07da07d907d807d707d607d507d407d407d307d307d207d107d007cf07ce,0x7e807e707e707e607e507e507e407e307e207e107e007e007df07de07dd07dc,0x7f407f307f207f107f007ef07ef07ee07ee07ed07ec07ec07eb07ea07e907e9,0x80007ff07ff07fe07fd07fc07fb07fa07fa07f907f807f807f707f607f607f5,0x80e080d080c080b080a080a0809080908080807080608050804080308020801,0x81b081a081a081908180817081608150814081308130812081108110810080f,0x82908290828082708260825082408230822082208210820081f081e081d081c,0x834083308320831083008300830082f082f082e082e082d082c082b082a082a,0x8400840083f083e083d083d083c083b083a0839083908380837083608360835,0x848084808470847084608450845084408440844084308420841084108410840,0x84f084f084e084e084d084d084d084d084c084c084c084b084b084b084a0849,0x854085408540853085308530852085108510851085108510850085008500850,0x85a085908590859085908590859085708580857085608550855085508550854,0x8610860085f085f085e085e085e085e085d085c085c085c085b085b085a085a,0x86a086a08690868086708660866086508640864086408630863086308620861,0x87608750875087408730872087108700870086f086e086d086d086c086b086b,0x88208810880087f087f087e087e087d087d087c087b087a0879087808780877,0x88f088e088e088d088c088b088a088908890888088708860885088408830883,0x89d089c089b089a089908990898089708960895089408930892089208910890,0x8ab08aa08a908a808a708a608a608a508a408a408a308a208a108a0089f089e,0x8b808b708b608b508b408b308b208b108b008b008b008af08af08ae08ad08ac,0x8c708c608c508c408c308c208c208c108c008bf08be08bd08bc08bb08ba08b9,0x8d208d108d008cf08cf08ce08cd08cd08cc08cb08cb08ca08c908c908c808c8,0x8de08dd08dc08db08da08d908d808d808d708d608d608d508d508d408d308d3,0x8e708e608e508e508e408e308e308e308e208e108e108e008e008df08df08de,0x8f108f008ef08ef08ef08ee08ed08ec08ec08eb08eb08eb08ea08e908e908e8,0x8fc08fb08fb08fa08fa08f908f908f808f708f708f608f508f508f408f308f2,0x90509040903090309020902090109010900090008ff08fe08fe08fe08fd08fc,0x90d090d090d090c090b090b090b090a090a0908090909080907090609060905,0x9150915091509140914091409130912091109100910090f090f090f090f090e,0x91c091c091b091a091a09190919091909180918091809170917091709160916,0x9220922092209210920092009200920091f091f091f091e091d091d091d091c,0x929092909290928092809280928092709270926092609250924092409230923,0x93309320932093109300930092f092e092e092d092d092c092c092c092b092a,0x93e093d093d093c093b093b093a093a09390939093809380937093609350934,0x94a09490949094809470946094509450944094309420941094109400940093f,0x95509540954095309520952095109500950094f094f094e094d094c094b094a,0x9630962096209610960095f095f095e095d095c095b095a0959095809570956,0x970096f096f096e096d096d096c096b096a0969096809670966096609650964,0x97d097c097b097a097909780978097709760975097509740974097309720971,0x98a0989098909880987098609850985098409830982098109800980097f097e,0x9970996099509940993099209910990098f098e098e098d098d098c098c098b,0x9a309a209a109a009a0099f099f099e099d099c099b099b099a099909980998,0x9ac09ac09ab09ab09ab09aa09aa09a909a809a709a709a609a509a409a409a3,0x9b409b309b309b209b209b109b109b109b109b009af09ae09ae09ad09ad09ad,0x9bc09bb09bb09ba09ba09b909b909b809b809b709b709b709b709b509b609b5,0x9c009c009c009c009bf09bf09bf09be09be09be09be09be09be09bd09bd09bd,0x9c409c409c409c409c309c309c309c309c209c209c209c209c209c209c109c0,0x4c004c004c004be04be09c809c809c709c609c609c609c609c509c509c509c4,0x4c904c804c804c704c604c604c604c504c404c304c304c304c204c209c904c0,0x4d204d104d004d004cf04cf04cf04ce04cd04cc04cc04cb04ca04ca04ca04c9,0x4da04d904d904d804d704d704d704d604d604d504d404d404d304d304d304d2,0x4e604e504e404e404e304e204e204e104e004df04df04de04dd04dd04dc04db,0x4f104f004ef04ee04ee04ed04ed04ec04eb04eb04eb04ea04e904e904e804e7,0x4fb04fa04fa04f904f804f804f704f704f604f504f504f404f304f304f204f2,0x50605050505050405030502050205010500050004ff04fe04fe04fd04fd04fc,0x9ca05100510050f050e050d050c050b050a050a05090508050805070506]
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

def localPhase2 : Phase := ⟨219,74,1024,64⟩
def refs2 : Array ℕ := #[0x9ce000b000a000a09cd00070007000609cc09cb000400030002000200010000,0x9d909d809d809d709d609d509d4001509d309d209d209d109d009cf000e09ce,0x9e509e409e309e309e209e109e109e009df09de09dd09dd09dc09db09db09da,0x9f109f009ef09ee09ed09ec09ec09ec09eb09ea09e909e809e809e709e709e6,0x9fe09fe09fd09fc09fb09fa09fa09f909f809f709f609f509f409f309f309f2,0xa060a050a050a050a040a040a040a030a030a020a020a020a010a0009ff09ff,0xa0b0a0a0a0a0a0a0a0a0a090a090a0909b609b609b60a080a070a070a060a06,0x5500550a110a110a11005300530a100a0f0a0e0a0d0a0d0a0d0a0c0a0b0a0b,0x57005700570057005700570057005700560a120a120a120a120a120a120a12,0x59005800570057005700570057005700570057005700570057005700570057,0xa13005d005d005c005c005c005c005b005b005a005a005a005a005a005a0059,0xa180a1700650a160a16006200620a150060006000600a14005e005e005e0a13,0xa210a210a210a200a200a1f0a1f0a1e0a1d0a1d0a1d0a1c0a1c0a1b0a1a0a19,0xa2c0a2b0a2b0a2a0a290a280a270a260a250a240a240a230a2300720a220a22,0xa360a350a340a340a330a330a320a310a300a2f0a2f0a2e0a2e0a2d0a2d0a2c,0xa420a410a410a400a400a3f0a3e0a3d0a3c0a3b0a3a0a390a390a380a380a37,0xa4d009e0a4c0a4c0a4b0a4a0a4a0a490a4800980a470a460a450a440a440a43,0xaa00aa00a90a5200a800a700a70a5100a40a500a5000a20a4f0a4f00a00a4e,0xa560a5500b500b50a5400b300b300b20a5300b000b000af00ae00ad00ac00ab,0xa610a600a600a5f0a5f0a5e0a5d0a5c0a5b0a5a0a590a580a5700b800b80a56,0xa6e0a6d0a6c0a6b0a6a0a690a680a670a670a660a650a650a640a630a630a62,0xa7a0a790a780a770a760a750a750a740a730a730a720a720a710a700a6f0a6e,0xa850a840a830a830a820a810a800a800a7f0a7f0a7e0a7e0a7d0a7c0a7c0a7b,0xa900a900a8f0a8f0a8e0a8d0a8d0a8c0a8c0a8b0a8a0a8a0a890a880a870a86,0xa9a0a9a0a9a0a990a980a970a970a960a950a940a940a930a930a920a910a91,0xaa20aa20aa20aa10aa00a9f0a9f0a9f0a9e0a9e0a9e0a9d0a9d0a9c0a9b0a9b,0xaaa0aa90aa90aa90aa80aa70aa70aa70aa60aa60aa50aa50aa50aa40aa30aa3,0xaae0aae0aae0aae0aad0aad0aad0aad0aac0aac0aac0114011401140aab0aaa,0xab40ab40ab40ab30ab20ab20ab20ab20ab10ab10ab10ab10ab00ab00aaf0aaf,0xabb0aba0ab90ab90ab90ab90ab80ab80ab80ab80ab70ab70ab60ab60ab50ab4,0xac20ac20ac10ac00ac00ac00abf0abf0abe0abe0abe0abd0abc0abc0abc0abb,0xacc0acc0acc0acb0aca0ac90ac80ac70ac70ac60ac60ac50ac40ac40ac30ac3,0xad70ad60ad60ad50ad40ad30ad20ad10ad00ad00ad00acf0ace0ace0ace0acd,0x1480ade01470145014501440add0adc0adb0adb01400ada0ad9013d0ad80ad7,0x1550154015301520151015001500ae2014e0ae10ae0014c0adf014b014a0149,0x162016201610160015f015e015d015d015c015b015b015a0159015801570156,0x16f016f016e016d016c016b016a016a01690168016801670166016501640163,0x17e017d017c017b017a01790178017801770176017501740173017201710170,0xae60ae5018a0ae4018901870187018501850ae301830183018201810180017f,0xaf00af00aef0aef0aee0aed0aec0aeb0aeb0aea018f0ae90ae80ae70ae7018c,0xafb0afa0afa0af90af90af80af80af70af60af50af40af30af30af20af20af1,0xb030b030b020b020b020b010b010b000b000aff0aff0afe0afe0afd0afc0afc,0xb0b0b0b0b0a0b0a0b090b080b070b070b060b060b060b050b050b040b040b04,0xb120b110b110b110b100b100b0f0b0f0b0e0b0e0b0d0b0d0b0c0b0c0b0c0b0b,0xb1a0b190b190b180b180b170b160b160b160b150b150b150b150b140b130b12,0xb210b200b200b200b1f0b1f0b1f0b1e0b1e0b1d0b1c0b1c0b1b0b1b0b1b0b1a,0xb270b270b260b260b250b250b240b240b230b230b230b230b220b220b210b21,0xb320b310b310b310b300b2f0b2e0b2d0b2b0b2c0b2b0b2a0b290b290b280b28,0xb3c0b3b0b3a0b3a0b390b390b390b380b370b370b360b350b350b340b330b33,0xb460b460b450b440b430b430b420b410b410b400b3f0b3f0b3e0b3e0b3d0b3c,0xb4e0b4e0b4d0b4d0b4c0b4c0b4b0b4b0b4a0b4a0b490b490b480b480b470b47,0xb580b580b570b570b560b550b550b540b540b530b520b510b500b500b500b4f,0xb640b640b630b620b610b600b600b5f0b5e0b5e0b5d0b5d0b5c0b5b0b5a0b59,0xb700b6f0b6f0b6e0b6d0b6d0b6c02130b6b0b6a0b690b680b670b660b660b65,0x226022602260225022402230b7302210221021f021f021e0b720b71021b021a,0xb760234023402320b75023102300230022e0b74022c022c022a022902290227,0xb7d024302430b7c0b7b023f0b7a023d023d023b0b79023a0b7802380b770236,0x2530b880b870b860b850b84024d024d0b830b820b810b800b7f0b7e02460246,0x25e025d025c025b025a025a0b8e02590b8d02580b8c02570b8b0b8a02550b89,0x26a0269026802680267026602660265026502640263026202610260025f025e,0x27402730273027302720272027102710270026f026f026e026d026c026c026b,0x27c027c027c027b027a027a027a027902780278027802770276027502750275,0x281028102810281028102800280027f027f027f027e027e027e027d027d027c,0x282028202820282028202820282028202820282028202820282028102810281,0xb930b930b920b910b910b900b900b8f0b8f0b8f0b8f0b8f0b8f0b8f02820282,0xb9b0b9a0b990b990b980b980b970b970b960b960b950b940b940b940b940b93,0xba50ba50ba40ba30ba20ba10ba00b9f0b9f0b9e0b9e0b9e0b9d0b9d0b9c0b9b,0xbb00bb00baf0bae0bad0bad0bad0bac0bac0bab0baa0ba90ba80ba70ba70ba6,0xbbb0bba0bba0bb90bb90bb80bb70bb60bb60bb50bb50bb40bb30bb20bb10bb1,0xbca0bc90bc80bc70bc60bc60bc50bc40bc30bc20bc10bc00bbf0bbe0bbd0bbc,0xbd80bd70bd70bd60bd50bd40bd30bd20bd10bd00bcf0bce0bcd0bcc0bcc0bcb,0xbe50be40be30be20be10be10be00bdf0bdf0bde0bde0bdd0bdc0bdb0bda0bd9,0x2e202e102e102e00beb0beb0bea02dd02dc0be90be80be80be702d802d80be6,0xbf40bf30bf20bf10bf00bef0bef0bee0bee0bed0bec0bec02e402e402e302e3,0xc000bff0bff0bfe0bfd0bfc0bfb0bfa0bf90bf80bf70bf70bf60bf50bf502ef,0xc0d0c0c0c0b0c0a0c090c090c080c070c060c050c040c030c020c020c010c01,0xc1a0c190c190c180c170c160c150c140c130c120c120c110c100c0f0c0e0c0e,0xc250c240c230c230c220c220c210c210c200c200c1f0c1e0c1d0c1c0c1b0c1b,0xc300c2f0c2f0c2f0c2e0c2e0c2d0c2c0c2b0c2a0c2a0c290c280c270c270c26,0xc3d0c3c0c3b0c3a0c390c390c380c380c370c360c350c340c330c320c320c31,0xc440c440c440c440c430c420c410c410c410c400c400c3f0c3e0c3e0c3e0c3d,0xc4a0c490c490c490c490c490c480c480c470c470c460c460c460c450c450c45,0xc4d0c4d0c4c0c4c0c4c0c4b0c4b0c4b0c4b0c4b0c4b0c4b034c034c0c4a0c4a,0xc530c520c520c520c520c510c500c4f0c4f0c4f0c4f0c4f0c4f0c4f0c4e0c4d,0x35803570357035703560356035603560355035403530353035203520c530c53,0x36103610360035f035e035d035d035c035b035b035b035a035a035a03590358,0x36d036c036c036b036a03690368036703670366036503640364036303620362,0x379037803770376037603750375037403740373037203710370036f036f036e,0x386038503840383038203810380037f037f037e037e037d037c037b037a037a,0xc5703940c5603920c5503900c54038e038d038c038b038a0389038903880387,0x3a303a203a203a10c5a039f039e039d0c59039c0c58039a039a039803980396,0xc5c03af03af0c5b03ad03ac03ab03aa03a903a903a803a703a703a603a503a4,0xc630c620c620c610c6003ba03ba0c5f03b703b70c5e03b403b40c5d03b103b1,0xc6e0c6d0c6d0c6c0c6c0c6b0c6a0c6a0c690c680c680c670c660c660c650c64,0xc7a0c790c780c770c760c760c750c750c740c730c730c720c720c710c700c6f,0xc830c820c810c810c800c7f0c7f0c7f0c7e0c7d0c7d0c7c0c7c0c7b0c7b0c7a,0xc8b0c8b0c8a0c8a0c8a0c890c890c880c880c870c860c860c850c840c840c84,0xc940c930c920c920c910c900c900c900c8f0c8f0c8e0c8e0c8d0c8c0c8c0c8c,0xc9c0c9b0c9a0c9a0c9a0c990c980c980c970c970c960c950c950c950c940c94,0x40704070ca10ca10ca00ca00ca00ca00c9f0c9f0c9e0c9e0c9d0c9d0c9d0c9d,0xca60ca50ca50ca50ca40ca40ca40ca30ca30ca20ca20ca2040a040a040a040a,0xcae0cae0cad0cac0cac0cac0cab0cab0cab0caa0caa0ca90ca80ca80ca70ca6,0xcb40cb40cb40cb30cb20cb20cb20cb20cb10cb10cb10cb10cb00cb00caf0cae,0xcbd0cbd0cbd0cbc0cbc0cbc0cbc0cbb0cba0cb80cb90cb80cb70cb60cb50cb5,0xcc50cc50cc50cc40cc30cc30cc20cc10cc10cc00cc00cbf0cbf0cbf0cbe0cbe,0xcd00cd00ccf0cce0ccd0ccc0ccb0ccb0cca0cca0cc90cc90cc80cc80cc70cc6,0xcdb0cda0cda0cd90cd80cd80cd70cd70cd60cd50cd40cd30cd30cd20cd20cd1,0xce50ce40ce40ce30ce20ce20ce10ce00ce00cdf0cdf0cde0cdd0cdd0cdc0cdb,0x45b0cea0cea04590ce904570ce80455045304530ce704500450044e044e0ce6,0x4680467046704660465046504640463046204600460045f045e0ceb045d045c,0x475047404730472047104700470046f046e046d046c0cec046b046a04690469,0x4820cf004810480047f047e0cef047d0cee047b047b04790ced047804770476,0x48f048d048d048c048b048a048a048904880487048704860486048504840483,0xcf4049904990cf30cf304970497049504950cf2049304930491049104900cf1,0xcfd0cfd0cfc0cfc0cfb0cfa0cfa04a10cf90cf80cf8049e0cf70cf60cf5049b,0xd050d050d050d040d040d030d020d020d020d010d010d000d000cff0cfe0cfe,0xd0b0d0a0d0a0d0a0d0a0d080d090d080d080d070d070d070d070d060d060d06,0xd0f0d0f0d0f0d0f0d0f0d0f0d0e0d0d0d0d0d0d0d0d0d0d0d0d0d0c0d0b0d0b,0xd110d110d1104bc04bc04bc04bc04bb04bb04bb04bb04bb04ba04ba0d100d10,0xd190d180d180d170d170d160d150d140d140d130d130d130d120d120d120d12,0xd220d220d210d200d200d1f0d1f0d1f0d1e0d1e0d1d0d1d0d1d0d1c0d1b0d1a,0xd2b0d2b0d2a0d2a0d290d280d280d280d270d270d260d250d250d240d240d23,0xd340d330d330d320d310d310d310d300d300d2f0d2e0d2e0d2d0d2d0d2d0d2c,0xd3e0d3d0d3d0d3d0d3c0d3b0d3b0d3a0d390d380d380d370d360d360d350d35,0xd480d470d470d460d460d450d440d430d420d420d420d410d400d400d3f0d3f,0xd520d510d510d500d4f0d4f0d4e0d4e0d4d0d4c0d4c0d4b0d4a0d4a0d490d49,0xd5e0d5d0d5c0d5b0d5a0d590d590d580d570d570d560d550d550d540d540d53,0x51005100d63050d050d050c050b0d620d620d610d600d600d5f0d5e]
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

def localPhase3 : Phase := ⟨219,74,1088,64⟩
def refs3 : Array ℕ := #[0xd67051a051905190d660516051605150d650d64051300030002051205110000,0xd720d710d710d700d6f0d6e0d6d05240d6c0d6b0d6b0d6a0d690d68051d0d67,0xd7e0d7d0d7c0d7c0d7b0d7a0d7a0d790d780d770d760d760d750d740d740d73,0xd8b0d8a0d890d880d870d860d860d850d840d830d820d810d810d800d800d7f,0xd970d970d960d950d940d930d930d920d910d900d8f0d8e0d8d0d8d0d8d0d8c,0xd040d9e0d020d020d9d0d9d0d9d0d9c0d9c0d9b0d9b0d9b0d9a0d990d980d98,0xda50da40da40da40da40da30da30da30da20da20da20da10da00da00d9f0d04,0xda70565005c005c005c0562056205620a130a130da60da60da60a140da50da5,0x567056705670567056705670567056705660da80da80da80da80da80da8005a,0x569056905680567056705680567056705670567056705670567056705670567,0xda9056d056d056c056c056c056c056b056b056a056a056a056a056a056a0569,0xdae057505750dad0dad057305730dac057105710dab0daa056e056e056e0da9,0xdb70db70db60db50db50db40db40db30db20db20db20db10db10db00daf0daf,0xdc20dc10dc10dc00dbf0dbe0dbd0dbc0dbb0dba0dba0db90db905820db80db8,0xdcd0dcc0dcb0dcb0dca0dca0dc90dc80dc70dc60dc60dc50dc50dc40dc30dc2,0xdd90dd80dd80dd70dd70dd60dd50dd40dd30dd20dd10dd00dd00dcf0dcf0dce,0xde605b00de50de40de30de20de10de00ddf05a80dde0ddd0ddc0ddb0ddb0dda,0x5bc05bc05bb0deb05ba05b905b90dea05b60de90de905b40de80de805b20de7,0xdef0dee05c505c50ded05c305c305c20dec05c005c005c005bf05be05be05bd,0xdf80df70df70df60df60df50df40df40df30df20df20df10df005c805c80def,0xe040e030e020e020e010e000e000dff0dff0dfe0dfd0dfd0dfc0dfb0dfa0df9,0xe0f0e0e0e0e0e0d0e0c0e0b0e0b0e0a0e090e090e080e080e070e060e050e04,0xe1b0e1a0e190e190e180e170e160e160e150e150e140e140e130e120e110e10,0xe250e250e240e240e230e220e220e210e210e200e1f0e1f0e1e0e1d0e1c0e1c,0xe2f0e2f0e2f0e2e0e2d0e2c0e2c0e2b0e2a0e290e290e280e280e270e260e26,0xe370e380e370e360e350e340e340e340e330e330e330e320e320e310e300e30,0xe4006210e3f0e3f0e3e0e3d0e3d0e3d0e3c0e3c0e3b0e3b0e3b0e3a0e3a0e39,0xe460e460e460e450e430e440e430e430e420e420e420e410e410e410e410e40,0xe4c0e4c0e4c0e4b0e4a0e4a0e490e490e480e480e480e480e470e470e470e47,0xe510e510e500e500e500e500e4f0e4f0e4f0e4f0e4e0e4e0e4d0e4d0e4d0e4c,0xe580e580e580e570e570e570e560e560e550e550e550e540e520e530e520e51,0xe620e620e610e600e5f0e5e0e5e0e5d0e5d0e5c0e5c0e5b0e5a0e5a0e590e59,0xe6d0e6c0e6c0e6b0e6a0e690e680e670e660e660e660e650e640e640e640e63,0x6560e7406550653065306520e730e720e710e71064e0e700e6f064b0e6e0e6d,0x663066206610660065f065e065e0e78065c0e770e76065a0e75065906580657,0x66f066f066e066d066c066b066a066a06690668066806670666066506650664,0x67c067c067b067a067906780678067806770676067506740673067206710670,0x68b068a06890688068706860685068506840683068206810680067f067e067d,0xe7d0e7c06970e7b06960e7a0694069206920e7906900690068f068e068d068c,0xe860e860e850e850e840e830e830e820e820e81069c0e800e7f0e7e0e7e0699,0xe920e910e910e900e900e8f0e8e0e8d0e8c0e8b0e8b0e8a0e8a0e890e880e87,0xe9a0e9a0e990e990e990e980e980e970e970e960e950e940e940e930e930e93,0xea20ea20ea10ea10ea00e9f0e9f0e9f0e9e0e9e0e9e0e9d0e9d0e9c0e9b0e9b,0xeaa0ea90ea90ea90ea80ea80ea70ea60ea40ea50ea40ea40ea30ea30ea30ea2,0xeb20eb10eb00eaf0eaf0eaf0eae0eae0eae0ead0ead0ead0ead0eac0eab0eaa,0xeb90eb80eb80eb80eb70eb70eb70eb60eb60eb50eb40eb40eb30eb30eb30eb2,0xebf0ebf0ebe0ebe0ebd0ebd0ebc0ebc0ebb0ebb0ebb0ebb0eba0eba0eb90eb9,0xeca0ec90ec90ec90ec80ec70ec60ec50ec30ec40ec30ec20ec10ec10ec00ec0,0xed40ed30ed20ed20ed10ed10ed10ed00ecf0ecf0ece0ecd0ecd0ecc0ecb0ecb,0xede0ede0edd0edc0edb0edb0eda0ed90ed90ed80ed70ed70ed60ed60ed50ed4,0xee80ee80ee70ee60ee50ee40ee30ee30ee20ee20ee10ee10ee00ee00edf0edf,0xef20ef20ef10ef10ef00eef0eef0eee0eee0eed0eec0eeb0eea0eea0eea0ee9,0xeff0eff0efe0efd0efc0efb0efa0ef90ef80ef80ef70ef70ef60ef50ef40ef3,0xf0c0f0b0f0a0f090f080f080f0707250f060f050f040f030f020f010f010f00,0x738073807380737073607360f0e073407340732073207310f0d072e072e072d,0xf130746074607440f1207430742074207400f11073e0f10073c073b0f0f0739,0xf18075507550f170f1607510751074f074f074d0f15074c0f14074a074a0748,0x7650f2107630f200f1f0f1e075f075f0f1d0f1c075c0f1b0f1a0f1907580758,0x770076f076e076d076c076c0f27076b0f26076a0f2507690f240f2307670f22,0x26a026902680268026702660266026502650264026307720771026002600770,0x77507740273077407730272027102710270026f026f026e026d026c026c026b,0x77f077e077e077d077c077c077c077b077a077a077907780777077607760776,0x78607860786078607860785078407830783078307820782078207810780077f,0x789078907880788078807880788078807880788078707870787078607860786,0xf2b0f2b0f2b0f2a0f2a0f2a0f290f280f280f280f280f280f280f2807890789,0xf340f330f320f320f310f310f300f300f2f0f2f0f2e0f2d0f2d0f2c0f2c0f2b,0xf3d0f3d0f3c0f3b0f3a0f390f380f370f370f360f360f360f350f350f350f34,0xf490f490f480f470f460f460f460f450f450f440f430f420f410f400f3f0f3e,0xf540f530f530f520f520f510f500f4f0f4f0f4e0f4e0f4d0f4c0f4b0f4a0f4a,0xf620f610f600f5f0f5e0f5e0f5d0f5c0f5b0f5a0f590f590f580f570f560f55,0xf700f6f0f6f0f6e0f6d0f6c0f6b0f6a0f690f680f670f660f650f640f640f63,0xf7d0f7c0f7b0f7a0f790f790f780f770f770f760f760f750f740f730f720f71,0x7e807e707e707e60f830f830f8207e307e20f810f800f800f7f07de07de0f7e,0xf8c0f8b0f8a0f890f880f870f870f860f860f850f840f8407ea07ea07e907e9,0xf980f970f970f960f950f940f930f920f910f900f8f0f8f0f8e0f8d0f8d07f5,0xfa60fa50fa40fa30fa20fa20fa10fa00f9f0f9e0f9d0f9c0f9b0f9a0f990f99,0xfb30fb20fb20fb10fb00faf0fae0fad0fac0fab0fab0faa0fa90fa80fa70fa7,0xfbe0fbd0fbc0fbc0fbb0fbb0fba0fba0fb90fb90fb80fb70fb60fb50fb40fb4,0xfcb0fca0fc90fc90fc80fc80fc70fc60fc50fc40fc40fc30fc20fc10fc00fbf,0xfd60fd50fd50fd40fd30fd30fd20fd20fd10fd00fd00fcf0fce0fcd0fcd0fcc,0xfde0fde0fde0fde0fdd0fdc0fdb0fdb0fdb0fda0fd90fd80fd70fd70fd70fd6,0xfe508520fe40fe40fe40fe40fe30fe30fe20fe20fe10fe10fe10fe00fdf0fdf,0xfe80fe80fe80fe80fe80fe70fe60fe60fe60fe60fe60fe60fe50fe50fe50fe5,0xfee0fed0fed0fed0fed0fec0fec0feb0feb0feb0fea0fea0fea0fea0fe90fe8,0x8610860085f085f085e085e085e085e085d085c085c085c085b085b0fee0fee,0x86a086a08690868086708660866086508640864086408630863086308620861,0x87608750875087408730872087108700870086f086e086d086d086c086b086b,0x88208810880087f087f087e087e087d087d087c087b087a0879087808780877,0x88f088e088e088d088c088b088a088908890888088708860885088408830883,0xff1089c089c089a0ff008990fef089708960895089408930892089208910890,0x8ab08aa08a908a80ff508a608a608a50ff408a40ff308a208a208a00ff2089e,0xff708b708b60ff608b408b308b208b108b008b008b008af08af08ae08ad08ac,0xfff0ffe0ffd0ffc0ffb08c208c20ffa08bf08bf0ff908bc08bc0ff808b908b9,0x100b100a10091008100810071006100610051004100410031002100210011000,0x101610151014101310121012101110111010100f100f100e100e100d100c100c,0x101f101e101d101d101c101b101b101b101a1019101910181018101710171016,0x1028102710261026102610251025102410241023102210221021102010201020,0x1031103010301030102f102e102e102e102d102d102c102c102b1029102a1029,0x1039103810371037103710361035103510341034103310321032103210311031,0x1041104110401040103f103f103f103f103e103e103d103c103b103a103a103a,0x1048104710471047104610461045104410441043104310431042104210421042,0x10501050104f104e104e104d104c104c104c104b104b104a1049104910491048,0x1055105510551054105310531053105310521052105210521051105110511050,0x105c105c105c105b105b105b105b105a10591058105810581057105710561056,0x106410641064106310621062106110601060105f105f105e105e105e105d105d,0x106e106e106e106d106c106b106a106a10691069106810681067106710661065,0x107910781078107710761076107510751074107310721071107110701070106f,0x108310821082108110801080107f107e107e107d107d107c107b107b107a1079,0x9631089108909611088095f1087095e095c095c108609590959108509571084,0x970096f096f096e096d096d096c096b096a0968096809670966108a09650964,0x97d097c097b097a0979097809780977097609750975108b0974097309720971,0x98a108f0989098809870986108e0985108d098309830981108c0980097f097e,0x9970995099509940993099209910990098f098e098e098d098d098c098c098b,0x109309a109a110921092099f099f099d099d1091099b099b0999099909981090,0x109b109b109a109a10991098109809a810971096109609a510951094109409a3,0x10a310a210a210a110a110a00a050a050a05109f109f109e109e109d109c109c,0x10a810a710a710a710a710a610a610a610a610a510a510a510a510a4004810a4,0x10ac10ac10ac10ac10ac10ac10ab10aa10aa10aa10aa10aa10aa10a910a810a8,0x10ae10ae10ae09c709c709c709c709c609c609c609c609c609c509c510ad10ad,0xd190d190d190d170d170d1710b210b110b110b010b010b010af10af10af10af,0xd220d220d210d200d200d1f0d1f0d1f0d1e0d1e0d1d0d1d0d1d0d1c0d1a0d1a,0xd2b0d2b0d2a0d2a0d290d280d280d280d270d270d260d250d250d240d240d23,0xd340d330d330d320d310d310d310d300d300d2f0d2e0d2e0d2d0d2d0d2d0d2c,0xd3e0d3d0d3d0d3d0d3c0d3b0d3b0d3a0d390d380d380d370d360d360d350d35,0xd480d470d470d460d460d450d440d430d420d420d420d410d400d400d3f0d3f,0xd520d510d510d500d4f0d4f0d4e0d4e0d4d0d4c0d4c0d4b0d4a0d4a0d490d49,0xd5e0d5d0d5c0d5b0d5a0d590d590d580d570d570d560d550d550d540d540d53,0x9ca051005100d63050d050d050c050b0d620d620d610d600d600d5f0d5e]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  by_cases hcut0 : φ ≤ ((219:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((1088:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1024:ℝ)*(Real.pi/2048)) ((1088:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1088:ℝ)*(Real.pi/2048)) ((1152:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
  · have hR0_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1088:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1024:ℝ)*(Real.pi/2048)) ((1088:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1088:ℝ)*(Real.pi/2048)) ((1152:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
