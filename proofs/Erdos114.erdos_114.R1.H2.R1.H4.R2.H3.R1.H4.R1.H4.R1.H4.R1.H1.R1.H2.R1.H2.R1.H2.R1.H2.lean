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
  | 0 => #[0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x270027403603,0x320031403604,0x4f004e413605,0x560055413606,0x5e005d413607,0x660065413608,0x720071423608,0x790077423509,0x81007e42350a,0x92008f43350b,0x99009543350c,0xa0009c43350d,0xa700a243350e,0xaf00aa44350e,0xb600b044350f,0xbd00b7443510,0xc300bd453510,0xca00c4453511,0xd100ca453512,0xde00d6463513,0xe500dc463514,0xf100e7473515,0xf800ed473516,0xf700ec473416,0x10400f8483517,0x10a00fe483518,0x10a00fd483418,0x1150107493419,0x12001114a341a,0x12701174a341b,0x12d011c4a341c,0x13801264b341d,0x143012f4c341e,0x14d01384d341f,0x154013d4d3420,0x15e01464e3421,0x168014e4f3422,0x167014d4f3322,0x16f01534f3423,0x179015b503424,0x178015a503324,0x1820162513325,0x1880167513326,0x18c016a523326,0x192016e523327,0x1950171533327,0x19c0176533328,0x1a5017d543329,0x1af018455332a,0x1b5018855332b,0x1b8018b56332b,0x1be018f56332c,0x1c1019257332c,0x1c8019657332d,0x1c7019457322d,0x1cb019858332d,0x1d1019c58332e,0x1d3019c59322e,0x1d901a059322f,0x1e201a65a3230]
  | 1 => #[0x1e501a85b3230,0x1eb01ac5b3231,0x1f401b15c3232,0x1fd01b75d3233,0x20601bc5e3234,0x20f01c15f3235,0x21001bf603135,0x21601c2603136,0x21901c4613136,0x21f01c6613137,0x22201c8623137,0x22801ca623138,0x22a01cc633138,0x23001ce633139,0x23301d0643139,0x23901d264313a,0x23b01d365313a,0x23a01cf65303a,0x24401d666313b,0x24201d266303b,0x24401d367303b,0x24b01d567303c,0x24d01d668303c,0x25301d768303d,0x25501d869303d,0x25701d96a303d,0x25d01db6a303e,0x25e01d76b2f3e,0x26401d86b2f3f,0x26601d86c2f3f,0x26801d96d2f3f,0x26601d46d2e3f,0x26001d36d2e3e,0x25e01ce6d2d3e,0x25c01cd6c2d3e,0x25601cc6c2d3d,0x25001cb6c2d3c,0x24e01ca6b2d3c,0x24801c96b2d3b,0x24701c46b2c3b,0x24401c36a2c3b,0x23f01c26a2c3a,0x23601c0692c39,0x22e01be682c38,0x22601bb672c37,0x22401b7672b37,0x21e01b5672b36,0x21c01b4662b36,0x21601b3662b35,0x21401b1652b35,0x20e01b0652b34,0x20b01ae642b34,0x20601ac642b33,0x1fd01a9632b32,0x1f501a5622b31,0x1eb019d612a30,0x1e20199602a2f,0x1da01955f2a2e,0x1d401925f2a2d,0x1d101905e2a2d,0x1cb018d5e2a2c,0x1c8018b5d2a2c,0x1c301885d2a2b,0x1c101865d292b]
  | 2 => #[0x1ba01835c2a2a,0x1b0017b5b2929,0x1a701755a2928,0x19e0170592927,0x199016c592926,0x195016a582926,0x1900166582925,0x1870160572924,0x17d0159562923,0x1730150552822,0x16a014a542821,0x1640146542820,0x15b013f53281f,0x151013752281e,0x148012f51281d,0x142012b51281c,0x138012350281b,0x137012250271b,0x12e011b4f281a,0x12301114e2719,0x11e010d4e2718,0x11401044d2717,0x10e01004d2716,0x10900fb4c2716,0x10300f64c2715,0xfe00f14b2715,0xf900ed4b2714,0xf300e84b2713,0xee00e34a2713,0xe800de4a2712,0xdd00d4492711,0xdc00d3492611,0xd000c8482610,0xcb00c448260f,0xc400bd47260f,0xbe00b847260e,0xb100ac46260d,0xac00a746260c,0xa600a246260b,0x9e009a45260b,0x98009545260a,0x8a0087442609,0x890087442509,0x840081442508,0x740072432507,0x6e006d432506,0x5b005a422505,0x450044412504,0x3f003e412503,0x390039412502,0xe000e402501,0xe000e402401,0x402500,0x3f2500,0x3f2400,0x3e2401,0x3e2402,0x3e2403,0x3d2404,0x3d2405,0x3c2406,0x3c2407,0x3c2408,0x3b2308]
  | 3 => #[0x3b2309,0x3b230a,0x3b230b,0x3a230c,0x3a230d,0x3a230e,0x2b00253a230f,0x21001b392310,0x1e0018392210,0x380031392211,0x4b0042392212,0x5a0050392213,0x67005d392214,0x730068392215,0x66005a382215,0x730066382216,0x7e0071382217,0x8a007b382218,0x880079382118,0x930082382119,0x9d008b38211a,0xa7009438211b,0xb0009c38211c,0xb900a438211d,0xc300ab38211e,0xcb00b238211f,0xd200b7382020,0xdb00be382021,0xe300c4382022,0xea00cb392022,0xf200d1392023,0xfa00d7392024,0x10200dd392025,0x10a00e2392026,0x10800df391f26,0x10f00e5391f27,0x11c00ef3a1f28,0x12400f43a1f29,0x12b00f93a1f2a,0x13000fd3b1f2a,0x13801023b1f2b,0x13f01063b1f2c,0x148010b3c1e2d,0x14f010f3c1e2e,0x15401133d1e2e,0x15b01163d1e2f,0x162011a3d1e30,0x166011d3e1e30,0x16d01213e1e31,0x17401243e1e32,0x17501223f1d32,0x17c01253f1d33,0x1800128401d33,0x186012b401d34,0x1900130411d35,0x1970132411d36,0x19a0134421d36,0x197012f421c36,0x1a10132431c37,0x1aa0136441c38,0x1b40139451c39,0x1bd013c461c3a,0x1bd0137471b3a,0x1c30138471b3b]
  | 4 => #[0x1c60139481b3b,0x1cf013b491b3c,0x1d2013c4a1b3c,0x1d7013c4a1b3d,0x1da013d4b1b3d,0x1d701354b1a3d,0x1da01364c1a3d,0x1dc01374d1a3d,0x1e201374d1a3e,0x1e501384e1a3e,0x1e701384f1a3e,0x1e7013050193e,0x1ec013050193f,0x1ef013051193f,0x1f1013152193f,0x1f4013153193f,0x1f3012854183f,0x1f5012855183f,0x1f8012856183f,0x1fa012857183f,0x1f6011e57173f,0x1f4011e58173e,0x1f6011e59173e,0x1f3011859163e,0x1f4011e5a173d,0x1f0011d5a163d,0x1f301235b163d,0x1ee01235b163c,0x1e801285c153b,0x1e301285c153a,0x1e1012d5d1539,0x1dc012d5d1538,0x1d9012d5d1438,0x1d4012d5d1437,0x1d0012d5d1436,0x1cb012d5d1435,0x1c7012d5d1434,0x1c3012d5d1334,0x1bf012d5d1333,0x1ba012d5d1332,0x1b6012d5d1331,0x1b3012d5d1231,0x1ae01285c1330,0x1a701285c122f,0x1a201285c122e,0x19e01285c122d,0x19b01235b122d,0x19601235b122c,0x19201235b122b,0x18f01235b112b,0x188011d5a112a,0x183011d5a1129,0x17f011d5a1128,0x1770118591127,0x1730118591126,0x16b0112581125,0x1690112581025,0x1650112581024,0x161010c571024,0x15d010c571023,0x159010c571022,0x1510106561021,0x14a0106560f20,0x1490100551020]
  | 5 => #[0x144010055101f,0x13a00fa540f1e,0x13600fa540f1d,0x12e00f4530f1c,0x12a00f4530f1b,0x12500ed520f1b,0x12100ed520f1a,0x11800e7510f19,0x11700e7510e19,0x11300e7510e18,0x10e00e0500e18,0x10a00e0500e17,0x10600e0500e16,0x10100d94f0e16,0xfd00d94f0e15,0xf400d14e0e14,0xeb00ca4d0e13,0xe700ca4d0e12,0xe100c24c0e12,0xdc00c24c0d11,0xd200b94b0d10,0xce00b94b0d0f,0xc800b14a0d0f,0xc400b14a0d0e,0xb900a8490d0d,0xb600a8490d0c,0xae009e480c0c,0xab009e480d0b,0x9f0095470d0a,0x9e0094470c0a,0x92008a460c09,0x8f0089460c08,0x85007f450c08,0x82007d450c07,0x7e007d450c06,0x730070440c06,0x640061430c05,0x610061430c04,0x610061430b04,0x4f004f420b03,0x380038410b02,0x380038410b01,0x400b00,0x3f0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3c0a03,0x3b0a04,0x3b0a05,0x3a0a05,0x3a0a06,0x390a07,0x390a08,0x380908,0x380a09,0x370a0a,0x37090a,0x36090b,0x36090c,0x35090c,0x35090d,0x34090d,0x34090e]
  | 6 => #[0x33090f,0x330910,0x320810,0x320811,0x310812,0x300813,0x300814,0x2f0814,0x2f0815,0x2f0715,0x2e0816,0x2e0817,0x2d0717,0x2d0718,0x2c0719,0x2b071a,0x2b071b,0x2a071c,0x2a061d,0x29061e,0x28061f,0x280620,0x270621,0x270622,0x260622,0x260623,0x260624,0x260524,0x250525,0x250526,0x240526,0x240527,0x240528,0x230428,0x230429,0x23042a,0x22042b,0x22042c,0x22042d,0x21042e,0x21032e,0x21032f,0x210330,0x210331,0x200331,0x200232,0x200332,0x200333,0x200233,0x200234,0x200235,0x200236,0x200136,0x200137,0x200138,0x210138,0x210139,0x210039,0x21013a,0x21003a,0x21003b,0x22003b,0x22003c,0x23003c]
  | 7 => #[0x23003d,0x24003d,0x24003e,0x25003e,0x26003e,0x26003f,0x27003f,0x28003f,0x29003f,0x2a003f,0x2b003f,0x2c003f,0x2d003f,0x2e003f,0x2f003e,0x30003e,0x31003e,0x32003d,0x33003d,0x34003c,0x35003c,0x36003c,0x36003b,0x37003b,0x37003a,0x38003a,0x39003a,0x390039,0x3a0039,0x3a0038,0x3b0038,0x3b0037,0x3c0037,0x99000e3c0137,0x98000e3c0136,0x3d0036,0x9c000e3d0136,0x9b000e3d0135,0x9e000e3e0135,0x9d000e3e0134,0xa0000e3f0133,0xcb001d3f0233,0xcd001d400232,0xcb001d400231,0xcf0038410231,0xcd0038410230,0xcb003841022f,0xcf004f42022f,0xe6004f42032f,0xe3004f42032e,0xcd004f42022e,0xe5006143032d,0xe2006143032c,0xdf006143032b,0xe4007044032b,0xe1007044032a,0xeb0070440429,0xed007d450428,0xe9007d450427,0xe6007d450426,0xe3007d450425,0xe40089460424,0xe10089460423,0xe90089460523]
  | 8 => #[0xe60089460522,0xe20089460521,0xde0089460520,0xda008946051f,0xdc008946061e,0xd8008946061d,0xd4008946061c,0xd0008946061b,0xcc008946061a,0xc80089460619,0xc40089460618,0xc00089460617,0xc40089460717,0xbf0089460716,0xbb0089460715,0xb70089460714,0xb30089460713,0xaf0089460712,0xa8007d450712,0xa6007d450811,0xa1007d450810,0x9c007d45070f,0x9d007d45080f,0x99007d45080e,0x8c007044080d,0x88007044080c,0x84007044080b,0x80007044080a,0x76006a43090a,0x720068430909,0x6e0066430908,0x6a0063430907,0x5d0057420907,0x590054420906,0x550051420905,0x51004f420904,0x3f003d410904,0x3b003a410a03,0x140014400902,0xb000b400a01,0x400a00,0x3f0a00,0x3e0a01,0x3e0a02,0x3e0b02,0x3d0b03,0x3d0b04,0x3c0b04,0x3c0b05,0x3c0b06,0x3b0b07,0x3a0b08,0x390b09,0x390b0a,0x390c0a,0x380c0b,0x380c0c,0x370c0d,0x360c0e,0x360c0f,0x350c0f,0x350c10,0x350d11,0x340d11]
  | 9 => #[0x330c12,0x330d12,0x330d13,0x320d14,0x320d15,0x310d15,0x310d16,0x300d17,0x2f0e17,0x2f0e18,0x2e0e19,0x2e0e1a,0x2d0e1a,0x2d0e1b,0x2c0e1c,0x2b0e1c,0x2b0e1d,0x2a0e1e,0x2a0e1f,0x290f1f,0x290f20,0x280f20,0x280f21,0x270f21,0x270f22,0x260f23,0x250f24,0x251024,0x241025,0x240f25,0x231026,0x221027,0x221028,0x211029,0x20102a,0x20112a,0x1f112b,0x1e112c,0x1d112d,0x1c112e,0x1c112f,0x1b112f,0x1b1230,0x1a1230,0x1900041a1231,0x191231,0x28000a191232,0x4b001d191233,0x33000f181233,0x5f002b181334,0x4d001f171334,0x3c0014171234,0x65002f171335,0x6b0032161336,0x7e0040161337,0x710036151337,0x7c003f151437,0x8d004b151438,0x820042141438,0x92004e141439,0x870046131439,0x98005113143a,0xa7005b13143b,0x9d005412143b]
  | 10 => #[0xa6005c12153b,0xb4006612153c,0xab005f11153c,0xb9006911153d,0xb1006210153d,0xb9006a10163d,0xc6007310163e,0xda008310173f,0xd3007c10163f,0xe1008a10183f,0xee009711193f,0xe2008f11193e,0xe9009412193e,0xf0009a13193e,0xe4009213193d,0xea0098131a3d,0xf0009e141a3d,0xe50096141a3c,0xec009c151a3c,0xe70099161a3b,0xed009f171a3b,0xf200a5171b3b,0xee00a2181b3a,0xe900a0191b39,0xf000a61a1b39,0xe4009e1a1b38,0xeb00a41b1b38,0xe0009c1b1b37,0xe500a11b1c37,0xeb00a71c1c37,0xe700a51d1c36,0xe200a31e1c35,0xd7009a1e1c34,0xde00a11f1c34,0xda009e201c33,0xde00a3201d33,0xe500a9211d33,0xda00a1211d32,0xd6009f221d31,0xd2009d231d30,0xce009b241d2f,0xd500a2251d2f,0xca0099251d2e,0xd500a4261e2e,0xca009c261e2d,0xd100a2271e2d,0xc6009a271e2c,0xc30098281e2b,0xc00096291e2a,0xbc00952a1e29,0xb900932b1e28,0xbc00972b1f28,0xb1008e2b1f27,0xae008c2c1f26,0xab008b2d1f25,0xa8008a2e1f24,0x9d00802e1f23,0xa600882f1f23,0x9a007f2f1f22,0x98007e301f21,0x9a0081302021,0x980080312020,0x97007f32201f,0x8b007532201e]
  | 11 => #[0x89007533201d,0x7d006933201c,0x88007534201c,0x7c006a34201b,0x7b006a35201a,0x7d006c35211a,0x700061352119,0x700062362118,0x620055362117,0x700063372117,0x630057372116,0x640059382115,0x56004b382114,0x58004f392113,0x490040392112,0x4e00463a2211,0x3e00373a2210,0x2900233a220f,0x44003d3b220f,0x32002c3b220e,0x1600123b220d,0x3b00363c220d,0x2700233c220c,0x3c220b,0x3c220a,0x21001e3d230a,0x3d2309,0x3d2308,0x3d2307,0x3e2307,0x3e2306,0x3e2305,0x3e2304,0x3f2303,0x3f2302,0x3f2402,0x3f2401,0x402400,0x1a001a402402,0x240024402403,0x2e002e402404,0x380037402505,0x410040402506,0x4a0048402407,0x4a0049402507,0x530051402508,0x5c0059402509,0x64006140250a,0x6d006940250b,0x75007140250c,0x7d007840250d,0x85007f40250e,0x7a00743f250e,0x82007c3f250f,0x83007d3f260f,0x8b00843f2610,0x94008c3f2611,0x9c00933f2612,0xa4009a3f2613,0xa300993e2614,0xac00a03e2615,0xb400a73e2616,0xbc00ae3e2617,0xb500a83d2717]
  | 12 => #[0xbd00af3d2718,0xc600b63d2719,0xce00bd3d271a,0xc600b63c271a,0xcf00bd3c271b,0xd700c43c271c,0xd800c43b271d,0xe100cb3b271e,0xe900d23b271f,0xe400cd3a281f,0xec00d43a2820,0xf300d93a2721,0xee00d5392821,0xf600dc392822,0xf900dd382823,0x10100e3382824,0x10400e5372825,0x10c00eb372826,0x10f00ed362827,0x11900f5362928,0x11400f0352928,0x11c00f7352929,0x11700f2342929,0x11f00f834292a,0x12200fa33292b,0x12b010033292c,0x12600fc32292c,0x12e010232292d,0x12900fd31292d,0x132010431292e,0x1340107312a2e,0x1380108302a2f,0x136010630292f,0x13301042f2a2f,0x13b010a2f2a30,0x13f010c2e2a31,0x143010e2d2a32,0x14701112c2a33,0x14c01132b2a34,0x14901112a2b34,0x15201182a2b35,0x14d0114292b35,0x156011a292b36,0x1520116282b36,0x15b011d282b37,0x1560119272b37,0x15f011f272b38,0x15b011b262b38,0x160011d252b39,0x15b0119242b39,0x1640120242b3a,0x1670123242c3a,0x162011f232c3a,0x16c0126232c3b,0x1670122222c3b,0x163011e212c3b,0x16c0125212c3c,0x1680121202c3c,0x163011d1f2c3c,0x16d01231f2c3d,0x16901201e2c3d,0x16b01231e2d3d,0x167011f1d2d3d,0x17001261d2d3e]
  | 13 => #[0x16c01221c2d3e,0x168011e1b2d3e,0x16d01211a2d3f,0x169011d192d3f,0x16b0121192e3f,0x167011d182e3f,0x1620119172e3f,0x15e0115162e3f,0x1610119162f3f,0x15c0115152f3f,0x151010d152f3e,0x14d0109142f3e,0x1420100142f3d,0x145010414303d,0x13900fb14303c,0x12e00f314303b,0x12300ea14303a,0x12800ef15303a,0x11d00e6153039,0x11300df153138,0x11100dc153038,0x10700d6153137,0x10d00db163137,0x10100d1163136,0xf500c7163135,0xfb00cd173135,0xee00c2173134,0xf500c8183134,0xe800be183133,0xe200b9193132,0xd700b1193231,0xde00b71a3231,0xd100ac1a3230,0xd800b31b3230,0xca00a71b322f,0xc400a21c322e,0xb600951c322d,0xbe009d1d322d,0xaf00901d322c,0xb800991e322c,0xa9008b1e322b,0xa200861f322a,0x94007a1f3329,0x9f0084203329,0x8b0072203228,0x8e0075203328,0x87006f213327,0x80006a223326,0x7a0064233325,0x650051233324,0x73005e243324,0x5d004a243323,0x550043253322,0x360026253321,0x4d003c263321,0x450035273320,0x19001027331f,0x1c001328341e,0x11000b29331d,0x15000e29341c,0x15000e2a341c,0x11000b2a341b,0xd00092b341a,0x900062b3419]
  | 14 => #[0x900062c3419,0x500032c3418,0x2d3417,0x2e3416,0x2e3415,0x2f3415,0x2f3414,0x303414,0x303413,0x313412,0x313512,0x323511,0x323410,0x333510,0x33350f,0x34350e,0x35350d,0x35350c,0x36350c,0x37350b,0x37350a,0x38350a,0x383509,0x393508,0x3a3507,0x3a3506,0x3b3505,0x3c3504,0x3c3503,0x3d3503,0x3d3602,0x3e3601,0x380038413601,0x3a003a413602,0x520052423603,0x570057423604,0x6b006a433605,0x71006f433606,0x7c007b443606,0x810080443607,0x870086443608,0x91008f453608,0x960094453609,0xa500a246360a,0xab00a846360b,0xb800b447360c,0xb800b547370c,0xbe00ba47370d,0xcb00c648370e,0xd100cc48370f,0xdd00d7493710,0xe300dd493711,0xef00e84a3712,0xf500ed4a3713,0x10100f84b3714,0x10700fd4b3715,0x10d01034b3716,0x11201074c3716,0x118010d4c3717,0x11f01124c3718,0x129011c4d3719,0x13001214d371a,0x13601264d371b,0x13c012c4d371c]
  | 15 => #[0x14701364e381d,0x14d013a4e371e,0x14e013b4e381e,0x15401404e381f,0x15b01454e3820,0x15f01494f3820,0x165014e4f3821,0x16c01534f3822,0x17201584f3823,0x179015d4f3824,0x17f01624f3825,0x189016b503826,0x18601674f3826,0x1900170503827,0x1970174503828,0x19d0179503829,0x1a4017e50382a,0x1ab018350382b,0x1b3018950392c,0x1b6018b4f392d,0x1b5018a4f382d,0x1bd01904f392e,0x1c401954f392f,0x1cb019a4f3930,0x1d2019e4f3931,0x1d601a04e3932,0x1dd01a54e3933,0x1e401a94e3934,0x1e101a74d3934,0x1e801ab4d3935,0x1ef01b04d3936,0x1ed01ad4c3936,0x1f401b24c3937,0x1fb01b64c3938,0x1f801b44b3938,0x20101bb4b3a39,0x1fe01b84a3a39,0x1fd01b64a3939,0x20601bd4a3a3a,0x20301ba493a3a,0x20a01bf493a3b,0x20801bd483a3b,0x20c01bf473a3c,0x20a01bd463a3c,0x21101c1463a3d,0x20f01bf453a3d,0x20c01bd443a3d,0x21401c1443a3e,0x21101bf433a3e,0x20e01bd423a3e,0x21301bf413a3f,0x21101bd403a3f,0x20e01ba3f3a3f,0x20b01b83e3a3f,0x20901b83d3b3f,0x20501b33c3a3f,0x20601b63c3b3f,0x20301b33b3b3f,0x20001b03a3b3f,0x1fd01ae393b3f,0x1fa01ab383b3f,0x1f201a6383b3e,0x1ef01a3373b3e,0x1eb01a1363b3e]
  | 16 => #[0x1e00198353b3d,0x1dc0196343b3d,0x1d90193333b3d,0x1d1018d333b3c,0x1cd018a323b3c,0x1c50184323b3b,0x1c10181313b3b,0x1b9017b313b3a,0x1b50178303b3a,0x1ac0172303b39,0x1a9016e2f3b39,0x1a001682f3b38,0x19c01652e3b38,0x193015e2e3b37,0x18a01572e3b36,0x18c015a2e3c36,0x18801562d3c36,0x17d014d2d3b35,0x17f014f2d3c35,0x17601482d3c34,0x17401462d3b34,0x168013d2c3c33,0x15f01352c3c32,0x156012e2c3c31,0x14c01262c3c30,0x13e011a2b3c2f,0x13401122b3c2e,0x12a01092b3c2d,0x12001012b3c2c,0x11600f82b3c2b,0x10c00ef2b3c2a,0x10100e62b3c29,0x10700ec2c3c29,0xfc00e32c3c28,0xf200d92c3c27,0xe700d02c3c26,0xdb00c62c3c25,0xd000bb2c3c24,0xcb00b82d3c23,0xbf00ad2d3c22,0xb300a12d3c21,0xa500952d3c20,0xa100922e3c1f,0x9300852e3c1e,0x8400772e3c1d,0x8000732f3c1c,0x6f00642f3c1b,0x5c00512f3c1a,0x6b0060303c1a,0x58004e303c19,0x400037303c18,0x3b0033313c17,0x310023313c16,0x2d0020323c15,0x28001c323c14,0x230018333c13,0x1d0015333c12,0x170010343c11,0x11000c343c10,0xa0007353c0f,0x30002363c0e,0x363c0d,0x373c0c,0x373c0b]
  | 17 => #[0x383c0a,0x383c09,0x393c08,0x3a3c07,0x3b3c06,0x3b3c05,0x3c3c04,0x3c3c03,0x3d3c03,0x3d3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x3a003a413c02,0x520052423c03,0x580057423c04,0x6b006b433c05,0x7c007b443c06,0x8c008b453c07,0x920090453c08,0xa0009e463c09,0xae00ab473c0a,0xb400b1473c0b,0xbb00b8483c0b,0xc000bd483c0c,0xcd00c9493c0d,0xd300ce493c0e,0xd900d54a3c0e,0xdf00da4a3c0f,0xe500e04b3c0f,0xeb00e54b3c10,0xf600f04c3c11,0x10100fa4d3c12,0x10700ff4d3c13,0x10c01044e3c13,0x11201094e3c14,0x11c01134f3c15,0x127011d503c16,0x1310126513c17,0x137012b513c18,0x1410134523c19,0x1470139523c1a,0x14b013d533c1a,0x1510142533c1b,0x1550146543c1b,0x15b014b543c1c,0x1650154553c1d,0x16b0158553c1e,0x1750161563c1f,0x1790164573c1f,0x17f0169573c20,0x1880171583c21,0x18e0176583c22,0x1920179593c22,0x198017e593c23,0x1a101855a3c24,0x1aa018d5b3c25,0x1b101925b3c26,0x1ba01995c3c27,0x1c301a05d3c28,0x1c901a55d3c29,0x1cc01a75e3c29]
  | 18 => #[0x1d301ac5e3c2a,0x1dc01b25f3c2b,0x1e201b75f3c2c,0x1e501b9603c2c,0x1eb01bd603c2d,0x1f401c4613c2e,0x1fa01c8613c2f,0x20301ce623c30,0x20a01d2623c31,0x20c01d4633c31,0x21301d8633c32,0x21c01dd643c33,0x22201e1643c34,0x22901e5643c35,0x22b01e7653c35,0x23201ea653c36,0x23801ed653c37,0x23701eb653b37,0x23a01ef663c37,0x24101f2663c38,0x24001f0663b38,0x24701f6663c39,0x24601f3663b39,0x24d01f6663b3a,0x25301f9663b3b,0x25a01fb663b3c,0x26001fe663b3d,0x2670201663b3e,0x26501ff653b3e,0x26b0202653b3f,0x2690201643b3f,0x26701ff633b3f,0x26501fe623b3f,0x26201fc613b3f,0x26001fb603b3f,0x25f01f7603a3f,0x25e01f95f3b3f,0x25601f35f3a3e,0x25301f15e3a3e,0x25101f05d3a3e,0x24801eb5c3a3d,0x24601e95b3a3d,0x23c01e45a3a3c,0x23a01e3593a3c,0x23101dd583a3b,0x22e01db573a3b,0x22701d8573a3a,0x22501d6563a3a,0x21b01d0553a39,0x21201ca543a38,0x20f01c8533a38,0x20501c2523a37,0x1fd01bb523936,0x1fc01bb513a36,0x1f301b5513935,0x1f101b2503935,0x1e701ac4f3934,0x1d3019e4d3932,0x1c901964c3931,0x1c201914c3930,0x1bf018f4b3930,0x1b8018a4b392f,0x1b501874a392f,0x1ae01824a392e]
  | 19 => #[0x1a3017a49392d,0x199017248392c,0x192016c48392b,0x18e016947392b,0x187016447392a,0x180015e473929,0x17c015b463929,0x17b0159463829,0x1750155463928,0x16a014c453927,0x169014b453827,0x1620145453826,0x157013c443825,0x14f0136443824,0x144012c433823,0x13c0126433822,0x1350120433821,0x131011b423821,0x1290115423820,0x122010f42381f,0x115010441381e,0x10e00fd41381d,0x10100f240381c,0xf900eb40381b,0xf100e440381a,0xe900dd403819,0xe000d5403718,0xda00cf3f3818,0xd200c83f3817,0xc900bf3f3716,0xc100b83f3715,0xb800b03f3714,0xb000a83f3713,0xa700a03f3712,0x9e00973e3712,0x95008f3e3711,0x8b00863e3710,0x82007d3e370f,0x7800733e370e,0x6d006a3e370d,0x63005f3e370c,0x5700543e370b,0x4b00493e370a,0x3d003b3e3709,0x2d002c3e3708,0x1600143e3707,0x3e3706,0x3e3606,0x3e3605,0x3f3604,0x3f3603,0x3f3602,0x3f3601,0x470047413604,0x8b008843350a,0xa800a444350d,0xbd00b745350f,0xd700d0463512,0xe400dc473513,0xea00e1473514,0xf600ed483515,0xfd00f2483516,0xfc00f2483416,0x10900fd493517]
  | 20 => #[0x10f0103493518,0x10f0102493418,0x11a010c4a3419,0x12b011b4b341b,0x13601254c341c,0x13c012a4c341d,0x14701334d341e,0x151013c4e341f,0x15801414e3420,0x16201494f3421,0x16c0152503422,0x16b0151503322,0x1720157503423,0x17c015f513424,0x17b015d513324,0x17f0161523324,0x1850165523325,0x18f016d533326,0x1990174543327,0x19f0179543328,0x1a80180553329,0x1ac0183563329,0x1b2018756332a,0x1bb018e57332b,0x1c4019458332c,0x1ca019658322d,0x1ce019b59332d,0x1d701a15a332e,0x1d6019f5a322e,0x1dc01a25a322f,0x1df01a55b322f,0x1e801ab5c3230,0x1ee01ae5c3231,0x1f701b35d3232,0x1fa01b65e3232,0x20001b95e3233,0x20301bb5f3233,0x20901be5f3234,0x20b01c0603234,0x21201c2603235,0x21401c4613235,0x21301c1613135,0x21b01c5623136,0x22401ca633137,0x22d01cd643138,0x23501d1653139,0x23e01d466313a,0x23c01d066303a,0x24601d767313b,0x24701d468303b,0x24f01d769303c,0x26001dc6b303e,0x26001d86c2f3e,0x23c01c1692c3a,0x23401bf682c39,0x22c01bd672c38,0x22201b6662b37,0x21101b0642b35,0x20301ab632b33,0x1fb01a7622b32,0x1f201a3612b31,0x1e8019b602a30,0x1e001975f2a2f,0x1d701935e2a2e]
  | 21 => #[0x1c001865c2a2b,0x1be01835c292b,0x1b701815b2a2a,0x1ad01795a2929,0x1a40173592928,0x19b016d582927,0x1920167572926,0x18c0163572925,0x183015d562924,0x17a0156552923,0x170014d542822,0x1610142532820,0x157013b52281f,0x14d013351281e,0x144012b50281d,0x13e012750281c,0x134011f4f281b,0x133011e4f271b,0x12a01174e281a,0x11f010d4d2719,0x11901084d2718,0x10f00ff4c2717,0xf300e84a2714,0xe800dd492713,0xe200d9492712,0xd600cd482611,0xb700b146260e,0xa4009f45260c,0x90008c44260a,0x790077432508,0x610060422506,0x1a001a402502,0x3d2406,0x3c2308,0x3c2309,0x3b230c,0x1900153b230d,0x4000393a2310,0x5c00543a2212,0x69005f3a2213,0x7f0072392216,0x8a007c392217,0x940085392218,0x930083392118,0x9c008c392119,0xa6009439211a,0xaf009c39211b,0xb800a439211c,0xc100ab39211d,0xca00b239211e,0xd300b939211f,0xe000c43a2020,0xe800ca3a2021,0xf000d13a2022,0xf800d63a2023,0x10000dc3a2024,0x10d00e73b2025,0x11500ec3b2026,0x11300ea3b1f26,0x11a00ef3b1f27,0x12200f43b1f28,0x12700f83c1f28,0x12e00fd3c1f29,0x13501023c1f2a]
  | 22 => #[0x141010a3d1f2b,0x148010e3d1f2c,0x14d010f3d1e2d,0x15201123e1e2d,0x15801163e1e2e,0x15d011a3f1e2e,0x164011d3f1e2f,0x16a01213f1e30,0x16e0124401e30,0x1750127401e31,0x17f012d411e32,0x17d0128411d32,0x183012b411d33,0x187012d421d33,0x18d012f421d34,0x1970134431d35,0x1a10138441d36,0x1a10134451c36,0x1a70136451c37,0x1b10139461c38,0x1b4013b471c38,0x1ba013c471c39,0x1bd013e481c39,0x1c3013f481c3a,0x1c60140491c3a,0x1c30139491b3a,0x1c9013a491b3b,0x1cc013b4a1b3b,0x1cf013c4b1b3b,0x1d4013d4b1b3c,0x1d7013e4c1b3c,0x1e0013f4d1b3d,0x1df01374e1a3d,0x1e201384f1a3d,0x1ea0139501a3e,0x1ed0139511a3e,0x1ef0139521a3e,0x1ec013052193e,0x1f6013154193f,0x1f9013155193f,0x1fb013156193f,0x1fd012858183f,0x1ff012859183f,0x1fb011e59173f,0x1fe011e5a173f,0x1f9011e5a173e,0x1fb01235b173e,0x1f701235b163e,0x1fe01285c173e,0x1f901285c173d,0x1f501285c163d,0x1f8012d5d163d,0x1f3012d5d163c,0x1ea012d5d153b,0x1ed01325e153b,0x1e801325e153a,0x1e401325e1539,0x1df01325e1538,0x1db01325e1438,0x1de01385f1438,0x1da01385f1437,0x1d501385f1436,0x1d101385f1435,0x1c901325e1434]
  | 23 => #[0x1c601325e1334,0x1c201325e1333,0x1bd01325e1332,0x1b901325e1331,0x1b501325e1231,0x1b401325e1330,0x1b1012d5d1330,0x1aa012d5d122f,0x1a5012d5d122e,0x1a1012d5d122d,0x19a01285c122c,0x19501285c122b,0x19201285c112b,0x18b01235b112a,0x18701235b1129,0x17b011d5a1127,0x177011d5a1126,0x16f0118591125,0x16c0118591025,0x1610112581023,0x154010c571021,0x14c0106561020,0x13e0100550f1e,0x11d00ed520f19,0xf000d14e0e13,0x9b0094470c09,0x310813,0x2d0719,0x2c071a,0x2b071c,0x2a061e,0x29061f,0x280621,0x270623,0x260525,0x250527,0x240428,0x240429,0x24042a,0x23042b,0x23042c,0x23042d,0x22042e,0x22032e,0x22032f,0x220330,0x220331,0x220232,0x220332,0x220333,0x220233,0x220234,0x220235,0x220236,0x220136,0x220137,0x220138,0x220139,0x220039,0x230139,0x23013a,0x23003a,0x23003b,0x24003b]
  | 24 => #[0x24003c,0x25003c,0x25003d,0x26003d,0x27003e,0x28003e,0x2f003f,0x30003f,0x31003f,0x32003e,0x33003e,0x34003e,0x34003d,0x35003d,0x36003d,0x37003c,0x38003c,0x39003b,0x3a003b,0x3a003a,0x3b003a,0x3c0039,0x3c0038,0x3d0038,0x3e0037,0xa1000e3e0137,0xa3000e3f0136,0x3f0036,0xa5000e400135,0xa4000e400134,0xa70038410134,0xa60038410133,0xd30038410233,0xd5004f420232,0xd3004f420231,0xd60061430231,0xd50061430230,0xd3006143022f,0xd6007044022f,0xef007044032f,0xec007044032e,0xd5007044022e,0xe9007044032d,0xed007d45032d,0xeb007d45032c,0xe8007d45032b,0xea008946032a,0xf50089460429,0xf20089460428,0xee0089460427,0xf30094470427,0xf00094470426,0xed0094470425,0xe90094470424,0xe60094470423,0xee0094470523,0xeb0094470522,0xe70094470521,0xe9009e480520,0xe5009e48051f,0xe7009e48061e,0xe3009e48061d,0xe0009e48061c,0xda009447061c]
  | 25 => #[0xdc009e48061b,0xd2009447061a,0xce0094470619,0xcb0094470618,0xc70094470617,0xca0094470717,0xc60094470716,0xc20094470715,0xbe0094470714,0xad0089460811,0xa90089460810,0xa4008946070f,0x95007d45080d,0x91007d45080c,0x81007344090a,0x7d0072440909,0x380038410902,0x3b0b06,0x3a0b07,0x380c0a,0x370c0c,0x320d13,0x300d16,0x2f0d17,0x2e0e18,0x2c0e1b,0x2a0e1d,0x290e1f,0x260f22,0x250f23,0x241024,0x230f25,0x221026,0x211028,0x201029,0x1f102a,0x1f112a,0x1e112b,0x1d112c,0xe8009011183f,0xf5009c12193f,0xf6009f14193e,0xeb009714193d,0xf700a3151a3d,0xf200a1161a3c,0xf800a6171a3c,0xf400a4181a3b,0xf900aa181b3b,0xf400a8191b3a,0xf600ab1b1b39,0xf200a91c1b38,0xe700a21c1b37,0xf200ad1d1c37,0xf800b21e1c37,0xed00aa1e1c36,0xf400b01f1c36,0xe900a81f1c35,0xf000ae201c35,0xe500a6201c34,0xec00ac211c34,0xe100a5211c33,0xec00af221d33,0xe800ad231d32,0xdd00a5231d31]
  | 26 => #[0xe400ac241d31,0xd900a4241d30,0xe000aa251d30,0xdc00a8261d2f,0xd900a6271d2e,0xdc00ab271e2e,0xd900a9281e2d,0xce00a1281e2c,0xd500a7291e2c,0xcb009f291e2b,0xd200a62a1e2b,0xc7009e2a1e2a,0xc4009c2b1e29,0xcc00a32c1e29,0xc1009b2c1e28,0xc4009e2c1f28,0xc1009d2d1f27,0xb600942d1f26,0xbe009c2e1f26,0xb400932e1f25,0xbc009b2f1f25,0xb100922f1f24,0xaf0091301f23,0xad0090311f22,0xa20087311f21,0xa4008a312021,0xa20089322020,0xa0008933201f,0x95007f33201e,0x94007f34201d,0x93007f35201c,0x87007535201b,0x87007536201a,0x88007736211a,0x7d006d362119,0x7d006e372118,0x7d006f382117,0x710064382116,0x720066392115,0x66005b392114,0x5b00523a2112,0x5f00573b2211,0x52004b3b2210,0x4a00443c220e,0x3400303d220b,0x1f001c3d220a,0x1f001c3e2308,0x3f2304,0x4a00483f2509,0x5400513f250a,0x5e005a3f250b,0x6800633f250c,0x71006c3f250d,0x8000793e2610,0x8900823e2611,0x9200893e2612,0x9b00913e2613,0x9a00903d2614,0xa300973d2615,0xab009f3d2616,0xb400a63d2617,0xad009f3c2717,0xb500a73c2718,0xbe00af3c2719]
  | 27 => #[0xbf00ae3b271a,0xc700b63b271b,0xd000bd3b271c,0xc900b63a271c,0xd100bd3a271d,0xda00c43a271e,0xdc00c539271f,0xdd00c739281f,0xe600ce392820,0xe600cd382721,0xe800cf382821,0xf000d6382822,0xea00d0372822,0xf300d7372823,0xf500d8362824,0xfe00df362825,0xf800d9352825,0x10100e0352826,0x10900e7352827,0x10300e2342827,0x10e00eb342928,0x10800e6332928,0x11100ed332929,0x11400ee32292a,0x11800f031292b,0x12100f731292c,0x11b00f230292c,0x12400f930292d,0x12800fa2f292e,0x12a00fd2f2a2e,0x12e00ff2e2a2f,0x12b00fc2e292f,0x13101012d2a30,0x13a01082d2a31,0x13501032c2a31,0x13a01062b2a32,0x143010c2b2a33,0x13e01082a2a33,0x142010a292a34,0x13f0109282b34,0x1490110282b35,0x14d0112272b36,0x148010e262b36,0x1520114262b37,0x14d0110252b37,0x1560117252b38,0x1520113242b38,0x1560115232b39,0x15b0118222b3a,0x15e011b222c3a,0x1590117212c3a,0x15e011a202c3b,0x15a01161f2c3b,0x15f01191e2c3c,0x15a01151d2c3c,0x164011c1d2c3d,0x16001181c2c3d,0x162011b1c2d3d,0x15e01171b2d3d,0x163011a1a2d3e,0x15f0116192d3e,0x1640119182d3f,0x1590111152e3f,0x154010d142e3f]
  | 28 => #[0x1570110142f3f,0x1480104132f3e,0x13d00fc132f3d,0x14000ff13303d,0x13400f713303c,0x12900ee13303b,0x11d00e513303a,0x11700e0143039,0x10e00da143138,0x313413,0x323512,0x333410,0x34350f,0x9d009a45360a,0xb100ad46360c,0xc400c047370e,0xd700d1483710,0xea00e2493712,0xfc00f34a3714,0x10200f84a3715,0x11401084b3717,0x11a010d4b3718,0x12501174c3719,0x12b011d4c371a,0x13201224c371b,0x14301324d381d,0x14901364d371e,0x14a01374d381e,0x150013c4d381f,0x15701424d3820,0x161014b4e3821,0x16801504e3822,0x16f01554e3823,0x175015a4e3824,0x17c015f4e3825,0x18201644e3826,0x18901694e3827,0x190016e4e3828,0x19701734e3829,0x19e01784e382a,0x1a4017d4e382b,0x1ac01844e392c,0x1b301894e392d,0x1b201874e382d,0x1b7018b4d392e,0x1be018f4d392f,0x1c501944d3930,0x1cc01994d3931,0x1d0019b4c3932,0x1d701a04c3933,0x1de01a44c3934,0x1db01a24b3934,0x1e301a64b3935,0x1e701a94a3936,0x1ee01ad4a3937,0x1eb01ab493937,0x1f301af493938,0x1f001ad483938,0x1f901b4483a39,0x1f701b1483939,0x1fe01b6473a3a,0x1fb01b4463a3a,0x20201b8463a3b,0x20001b6453a3b]
  | 29 => #[0x20701ba453a3c,0x20401b8443a3c,0x20901ba433a3d,0x20701b8423a3d,0x20c01ba413a3e,0x20901b8403a3e,0x20601b63f3a3e,0x20801b53d3a3f,0x20201b03b3a3f,0x1fe01ae3a3a3f,0x1f701a9373b3f,0x1f401a6363b3f,0x1e8019e353b3e,0x1e5019b343b3e,0x1e10198333b3e,0x1d60190323b3d,0x1d2018d313b3d,0x1ca0187313b3c,0x1c60184303b3c,0x1ba017b2f3b3b,0x1b601782e3b3b,0x1ae01712e3b3a,0x1aa016e2d3b3a,0x1a101682d3b39,0x19801612d3b38,0x194015d2c3b38,0x18b01572c3b37,0x18201502c3b36,0x180014e2b3c36,0x17501452b3b35,0x17701472b3c35,0x16d01402b3c34,0x16c013e2b3b34,0x16001342a3c33,0x156012d2a3c32,0x14c01252a3c31,0x143011d2a3c30,0x13901152a3c2f,0x12f010d2a3c2e,0x12501042a3c2d,0x11b00fc2a3c2c,0x11000f32a3c2b,0x10600ea2a3c2a,0xfb00e02a3c29,0xf000d72a3c28,0xe500cd2a3c27,0xe000c92b3c26,0xd400bf2b3c25,0xc800b42b3c24,0xbc00a82b3c23,0xc400b02c3c23,0xb700a52c3c22,0xaa00992c3c21,0x9c008c2c3c20,0x9800882d3c1f,0x89007a2d3c1e,0x78006b2d3c1d,0x7400672e3c1c,0x6100552e3c1b,0x45003b2f3c19,0x360026303c17,0x2d0020313c15,0x230018323c13,0x170010333c11]
  | 30 => #[0xa0007343c0f,0x30002353c0e,0x353c0d,0x363c0c,0x393c07,0x3a3c06,0x380038413c01,0x770076443c05,0x9a0099463c08,0x16f015c563c1e,0x1a7018a5a3c25,0x1c0019d5c3c28,0x1d901b05e3c2b,0x1f101c1603c2e,0x20101cc613c30,0x21001d6623c32,0x21901db633c33,0x22001df633c34,0x22f01e8643c36,0x23401e9643b37,0x23f01f1653c38,0x23d01ee653b38,0x24501f4653c39,0x24401f1653b39,0x24a01f4653b3a,0x25101f7653b3b,0x25701fa653b3c,0x25e01fd653b3d,0x25c01fb643b3d,0x26201fe643b3e,0x26001fc633b3e,0x25c01f75e3b3f,0x25a01f45e3a3f,0x25901f65d3b3f,0x24f01ee5c3a3e,0x24c01ed5b3a3e,0x24301e85a3a3d,0x24101e6593a3d,0x23e01e4583a3d,0x23701e1583a3c,0x23501df573a3c,0x22c01da563a3b,0x22901d8553a3b,0x22201d4553a3a,0x22001d2543a3a,0x21601cc533a39,0x21401ca523a39,0x20c01c6523a38,0x20a01c4513a38,0x20001bd503a37,0x1f801b7503936,0x1f601b74f3a36,0x1ee01b04f3935,0x1eb01ae4e3935,0x1cd01984b3932,0x1c301914a3931,0x1bc018c4a3930,0x1b90189493930,0x1b2018449392f,0x1a7017c48392e,0x1a0017748392d,0x19d017447392d,0x192016b46392c,0x18b016646392b]
  | 31 => #[0x180015d45392a,0x1790158453929,0x1740153443829,0x16e014e443928,0x1660149443927,0x1650147443827,0x15a013e433826,0x1530138433825,0x14b0132433824,0x147012e423824,0x1400128423823,0x1380122423822,0x134011d413822,0x12c0117413821,0x1250111413820,0x120010c403820,0x118010640381f,0x11000ff40381e,0x10900f840381d,0x10300f33f381d,0xfb00ec3f381c,0xf300e53f381b,0xeb00de3f381a,0xe300d63f3819,0xd300c73e3718,0xd300c83e3818,0xcb00c13e3817,0xc200b83e3716,0xb900b03e3715,0xb000a83e3714,0xa700a03e3713,0x80007b3d3710,0x5f005b3d370d,0x3e3604,0x3e3603,0x3f3300,0x403300,0xf000f403301,0x1b001b403302,0x270026403303,0x310031403304,0x4e004d413305,0x560055413306,0x560055413206,0x5e005c413307,0x660064413308,0x720070423208,0x790076423209,0x80007d42320a,0x87008442320b,0x91008d43320b,0x98009443320c,0x9f009a43320d,0xa600a143320e,0xae00a944320e,0xb400af44320f,0xbb00b5443210,0xc200bc453210,0xc900c2453211,0xd000c8453212,0xdc00d4463213,0xdc00d3463113,0xe300d9463114,0xef00e4473115]
  | 32 => #[0xf500ea473116,0x10100f5483117,0x10800fa483118,0x1130105493119,0x11a010a49311a,0x12501144a311b,0x12b01194a311c,0x13601234b311d,0x140012b4c301e,0x141012c4c311e,0x14701314c311f,0x15101384d3020,0x15b01414e3021,0x16101454e3022,0x16501494f3022,0x16b014e4f3023,0x1750156503024,0x17f015d513025,0x1850162513026,0x1890165523026,0x18f0169523027,0x1980171533028,0x19f0175533029,0x1a10176542f29,0x1aa017c552f2a,0x1b00180552f2b,0x1ba0187562f2c,0x1c3018d572f2d,0x1c6018f582f2d,0x1cc0193582f2e,0x1d50199592f2f,0x1de019e5a2f30,0x1dd019c5a2e30,0x1e601a15b2e31,0x1ec01a45b2e32,0x1ef01a65c2e32,0x1f501a95c2e33,0x1f801ab5d2e33,0x1fe01ad5d2e34,0x20001af5e2e34,0x20701b25e2e35,0x20901b35f2e35,0x21201b8602e36,0x21901b7612d37,0x21f01b9612d38,0x22101bb622d38,0x22a01be632d39,0x23201c1642d3a,0x23501c2652d3a,0x23b01c3652d3b,0x23d01c4662d3b,0x23b01c0662c3b,0x24101c1662c3c,0x24301c2672c3c,0x24901c3672c3d,0x24c01c4682c3d,0x24e01c4692c3d,0x25401c5692c3e,0x25401c06a2b3e,0x25c01c16b2b3f,0x25c01bc6c2a3f,0x25401b56c293e,0x25601bb6c2a3e,0x25201b46b293e]
  | 33 => #[0x24c01b46b293d,0x24a01b46a293d,0x24401b36a293c,0x24201ad6a283c,0x23a01ac69283b,0x23501ab69283a,0x23201aa68283a,0x22d01aa682839,0x22b01a4682739,0x22a01a9672839,0x22301a2672738,0x22001a2662738,0x21b01a1662737,0x213019f652736,0x20b019d642735,0x202019b632734,0x2010195632634,0x1fb0194632633,0x1f80193622633,0x1f30192622632,0x1f00190612632,0x1ea018f612631,0x1e8018d602631,0x1e2018c602630,0x1df018a5f2630,0x1da01885f262f,0x1d801845f252f,0x1d001805e252e,0x1c7017d5d252d,0x1c2017b5d252c,0x1bf01795c252c,0x1b601745b252b,0x1b001725b252a,0x1ad01705a252a,0x1a8016d5a2529,0x1a6016a5a2429,0x19f0168592528,0x1950160582427,0x18c015a572426,0x1830155562425,0x17e0152562424,0x175014b552423,0x1710148542423,0x16b0145542422,0x162013e532421,0x15d013b532420,0x1580136522320,0x152013252231f,0x149012b51231e,0x13f012450231d,0x13a012050231c,0x13001184f231b,0x12a01144f231a,0x12601104e231a,0x11c01084d2319,0x11b01064d2219,0x11501024d2218,0x10b00fa4c2217,0x10600f64c2216,0x10100f14b2216,0xfb00ec4b2215,0xf000e34a2214,0xeb00df4a2213,0xe500d9492213]
  | 34 => #[0xdf00d5492212,0xd400ca482211,0xd300c9482111,0xce00c5482110,0xc200ba47210f,0xbc00b547210e,0xb500ae46210e,0xaf00a946210d,0xa2009d45210c,0x9c009845210b,0x8e008a44210a,0x880085442109,0x880085442009,0x780076432008,0x720070432007,0x6d006b432006,0x60005f422006,0x5b0059422005,0x440043412004,0x3e003e412003,0x190019402002,0xe000e402001,0xe000e401f01,0x401f00,0x3f1f00,0x3e1f01,0x3e1f02,0x3e1f03,0x3d1f04,0x3d1f05,0x3c1e06,0x3c1e07,0x3c1e08,0x3b1e08,0x3b1e09,0x3b1e0a,0x3b1e0b,0x3a1e0c,0x3a1e0d,0x3a1d0e,0x1a00133a1d0f,0x391d0f,0x391d10,0x2c0024391d11,0x410038391d12,0x510047391d13,0x5f0053391d14,0x5d0050381d15,0x68005a381c16,0x740065381c17,0x7f006f381c18,0x8a0078381c19,0x940081381c1a,0x9e0089381c1b,0xa70091381c1c,0xb10098381c1d,0xaf0096381b1d,0xb8009d381b1e,0xc000a4381b1f,0xc900aa381b20,0xd100b1381b21,0xda00b7381b22,0xe000bd391b22,0xe800c3391b23]
  | 35 => #[0xf000c8391b24,0xee00c5391a24,0xf600cb391a25,0xfd00d0391a26,0x10a00da3a1a27,0x11200de3a1a28,0x11900e33a1a29,0x12000e73a1a2a,0x12500eb3b1a2a,0x12a00eb3b192b,0x13100ef3b192c,0x13c00f63c192d,0x14300f93c192e,0x14800fd3d192e,0x14f01003d192f,0x15501033d1930,0x15701003e1830,0x15d01033e1831,0x16401053e1832,0x16801083f1832,0x16e010a3f1833,0x172010c401833,0x179010e401834,0x17f0110401835,0x1820112411835,0x17f010b411735,0x189010e421736,0x18c010f431736,0x1920111431737,0x19b0113441738,0x198010b441638,0x1a10114441739,0x1a1010d451639,0x1a4010e461639,0x1a9010e46163a,0x1ad010f47163a,0x1b2010f47163b,0x1b5011048163b,0x1b1010748153b,0x1b4010749153b,0x1ba010749153c,0x1bd01084a153c,0x1c201084a153d,0x1c501084b153d,0x1c801094c153d,0x1c600ff4d143d,0x1cb00ff4d143e,0x1ce00ff4e143e,0x1d100ff4f143e,0x1d800ff50143f,0x1db00ff51143f,0x1d600f551133f,0x1d900f552133f,0x1dc00f553133f,0x1d900fa54123f,0x1de00fa54133f,0x1dc010055123f,0x1de010656123f,0x1e1010c57123f,0x1dc010c57113f,0x1da011258113e,0x1dc011859113e,0x1d8011859113d,0x1db011d5a113d]
  | 36 => #[0x1d5011d5a103d,0x1d1011d5a103c,0x1d401235b103c,0x1cb01235b0f3b,0x1d201285c103b,0x1cd01285c0f3b,0x1c901285c0f3a,0x1c501285c0f39,0x1c101285c0f38,0x1bf012d5d0e38,0x1bb012d5d0e37,0x1b7012d5d0e36,0x1b3012d5d0e35,0x1af012d5d0e34,0x1ab012d5d0d34,0x1a7012d5d0d33,0x1a401285c0d33,0x1a3012d5d0d32,0x1a001285c0d32,0x19c01285c0d31,0x19801285c0c31,0x19901285c0d30,0x19001285c0c2f,0x18a01235b0c2e,0x18601235b0c2d,0x18201235b0c2c,0x17b011d5a0c2b,0x177011d5a0b2b,0x173011d5a0b2a,0x170011d5a0b29,0x16d0118590b29,0x1690118590b28,0x1650118590b27,0x15e0112580b26,0x15a0112580b25,0x1570112580a25,0x150010c570a24,0x14c010c570a23,0x1480106560a23,0x1450106560a22,0x1410106560a21,0x13d0100550a21,0x1360100550920,0x13a0100550a20,0x13200fa540a1f,0x12c00fa54091e,0x12800fa54091d,0x12400f453091d,0x12000f453091c,0x11900ed52091b,0x11500ed52091a,0x10d00e7510919,0x10a00e7510819,0x10200e0500818,0xfa00d94f0817,0xf700d94f0816,0xee00d14e0815,0xeb00d14e0814,0xe900d14e0714,0xe200ca4d0813,0xdf00ca4d0812,0xd700c24c0712,0xd400c24c0711,0xcd00b94b0711]
  | 37 => #[0xca00b94b0710,0xc100b14a070f,0xbd00b14a070e,0xb300a849070d,0xa9009e48070c,0xa7009e48060c,0xa5009e48060b,0x9a009447060a,0x8e0089460609,0x8b0089460608,0x81007d450608,0x7e007d450607,0x710070440606,0x610061430605,0x610061430604,0x4f004f420504,0x4f004f420503,0x380038410502,0x380038410501,0x400500,0x3f0500,0x3f0400,0x3e0401,0x3d0401,0x3d0402,0x3c0403,0x3b0404,0x3b0405,0x3a0405,0x3a0406,0x390407,0x390408,0x380308,0x380309,0x37030a,0x36030b,0x36030c,0x35030c,0x35030d,0x34020d,0x34030e,0x33030f,0x330210,0x320210,0x320211,0x310212,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0115,0x2e0116,0x2d0117,0x2c0118,0x2c0119,0x2b011a,0x2b001a,0x2a011b,0x2a011c,0x29001c,0x29001d,0x29001e,0x28001e,0x28001f]
  | 38 => #[0x270020,0x270021,0x260022,0x260023,0x250024,0x250025,0x240026,0x240027,0x230027,0x230028,0x230029,0x22002a,0x22002b,0x22002c,0x21002c,0x21002d,0x21002e,0x21002f,0x200030,0x200031,0x200032,0x200033,0x200034,0x200035,0x200036,0x200037,0x200038,0x200039,0x25013e,0x26013e,0x26013f,0x27013f,0x28013f,0x69000d29023f,0x73000f2a023f,0x7c00112b023f,0xaa00212c033f,0x8500122c023f,0xb100222d033f,0xb700232e033f,0xb800242f033e,0xd7003330043e,0xdc003431043e,0xdd003532043d,0xe2003633043d,0xe3003634043c,0xf5004434053c,0xfa004535053c,0xff004636053c,0xfb004536053b,0xff004637053b,0x10e005437063b,0x10e005438063a,0x113005439063a,0x10e0054390639,0x11300553a0639,0x10f00553a0638,0x11300553b0638,0x10f00553b0637,0x11f00633c0737,0x11a00633c0736,0x11f00633d0736,0x11a00633d0735,0x11f00633e0735]
  | 39 => #[0x11b00633e0734,0x12800703f0834,0x12300703f0833,0x11b00633f0733,0x1240071400832,0x11f0071400831,0x1230071410831,0x11f0071410830,0x11a007141082f,0x125007e42092f,0x120007e42092e,0x120007e43092d,0x11b007e43092c,0x11b007e44092b,0x121008b440a2b,0x11c008b440a2a,0x116007e44092a,0x117008b440a29,0x117008b450a28,0x112008b450a27,0x10d008b450a26,0x108008b450a25,0x10c0097450b25,0x1110097460b25,0x10c0097460b24,0x1080097460b23,0x1030097460b22,0xfe0097460b21,0xf90097460b20,0xf40097460b1f,0xf200a2460c1e,0xed00a2460c1d,0xe800a2460c1c,0xe300a1460c1b,0xdf00a1460c1a,0xda00a0460c19,0xdc00a8460d19,0xd700a7460d18,0xd0009f460c17,0xd200a6460d17,0xcd00a5460d16,0xc800a3460d15,0xc300a2460d14,0xbf00a0460d13,0xb30099450d12,0xb4009c450e12,0xaf009a450e11,0xaa0097450e10,0xa50094450e0f,0xa00092450e0e,0x98008a440e0e,0x930087440e0d,0x8e0084440e0c,0x8a0080440e0b,0x7b0073430e0a,0x7b0074430f0a,0x760071430f09,0x72006d430f08,0x6d0069430f07,0x60005d420f07,0x5b0059420f06,0x570055420f05,0x520051420f04,0x41003f410f04]
  | 40 => #[0x3c003b411003,0x160016400f02,0xc000c401001,0x401000,0x3f1000,0x3e1001,0x3e1002,0x3d1102,0x3d1103,0x3d1104,0x3c1104,0x3c1105,0x3b1106,0x3b1107,0x3a1107,0x3a1108,0x391109,0x39110a,0x38120a,0x38120b,0x37120c,0x37120d,0x36120d,0x36120e,0x35120f,0x341210,0x341311,0x331311,0x331212,0x321312,0x321313,0x311314,0x311315,0x301315,0x301316,0x2f1317,0x2e1417,0x2e1418,0x2d1419,0x2d141a,0x2c141a,0x2c141b,0x2b141c,0x2a141c,0x2a141d,0x29141e,0x29141f,0x28151f,0x281520,0x271520,0x271521,0x261521,0x261522,0x251523,0x241524,0x231525,0x221626,0x211627,0x211628,0x201628,0x201629,0x1f162a,0x21000a1f172b,0x1e172b]
  | 41 => #[0x1500041e162c,0x1d172c,0x3600161d172d,0x3f001c1c172e,0x5a00301c172f,0x4800211b172f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x610034191831,0x760044191832,0x880052191833,0x7c0048181833,0x8d0055181834,0x82004c171834,0x990060171935,0x9f0063161936,0xae006e161937,0xa50066151937,0xb30071151938,0xaa006a141938,0xb80074141939,0xbf007b141a39,0xb60074131a39,0xc4007e131a3a,0xd10087131a3b,0xca0081121a3b,0xd7008a121a3c,0xdc0091121b3c,0xd5008a111b3c,0xe20093111b3d,0xdb008e101b3d,0xe70096101b3e,0xed009d101c3e,0xf900a5101c3f,0xfe00ab101d3f,0x10300b1101e3f,0xf700a9101e3e,0xfe00ae111e3e,0x10200b4111f3e,0x10900b9121f3e,0xfd00b1121f3d,0x10300b6131f3d,0xfe00b3141f3c,0x10800be15203c,0xfd00b515203b,0x10300bb16203b,0x10900c017203b,0xfe00b817203a,0x10400bd18203a,0xf900b5182039,0xff00bb192039,0x10300bf192139,0xfe00bd1a2138,0xf300b41a2137,0xf900ba1b2137,0xff00bf1c2137,0xf400b71c2136,0xfb00bd1d2136,0xf000b51d2135,0xf600ba1e2135,0xee00b61e2234,0xf500bc1f2234,0xea00b41f2233]
  | 42 => #[0xf000ba202233,0xec00b7212232,0xe100ae212231,0xe700b5222231,0xe300b2232230,0xdb00ad23232f,0xe200b324232f,0xde00b125232e,0xda00af26232d,0xd600ac27232c,0xd200aa28232b,0xce00a829232a,0xd100ab29242a,0xcd00a92a2429,0xc200a02a2428,0xca00a72b2428,0xbe009e2b2427,0xbb009c2c2426,0xb8009a2d2425,0xb500982e2424,0xa9008e2e2423,0xb400992f2523,0xa900902f2522,0xa4008c302421,0xa6008e302521,0xa3008d312520,0x97008231251f,0xa1008c32251f,0x95008132251e,0x93008033251d,0x87007533251c,0x92008034251c,0x86007534251b,0x84007535251a,0x86007735261a,0x7a006b352619,0x79006b362618,0x6b005f362617,0x78006c372617,0x6b0060372616,0x6c0061382615,0x5e0055382614,0x600057392613,0x510049392612,0x53004b392712,0x55004e3a2711,0x46003f3a2710,0x33002d3a270f,0x4a00443b270f,0x3900343b270e,0x23001e3b270d,0x40003c3c270d,0x2e002a3c270c,0x11000e3c270b,0x3c270a,0x2600233d270a,0x3d2809,0x3d2808,0x3d2708,0x3d2807,0x3e2807,0x3e2806,0x3e2805,0x3e2804]
  | 43 => #[0x3f2803,0x3f2802,0x3f2801,0x3f2800,0x3f2900,0x402900,0xf000e402901,0x1a001a402902,0x250025402903,0x2f002f402904,0x390038402905,0x430041402906,0x4c004a402907,0x550053402a08,0x4d004a3f2a09,0x5700543f290a,0x5700543f2a0a,0x61005d3f2a0b,0x6a00663f2a0c,0x74006f3f2a0d,0x7d00773f2a0e,0x8600803f2a0f,0x7a00743e2a0f,0x83007d3e2a10,0x8c00853e2a11,0x95008d3e2a12,0x96008e3e2b12,0x9f00963e2b13,0xa8009e3e2b14,0x9e00953d2b14,0xa7009d3d2b15,0xb000a53d2b16,0xb100a43c2b17,0xb900ac3c2b18,0xc200b43c2b19,0xc300b43b2b1a,0xcc00bc3b2b1b,0xcd00bc3a2b1c,0xcf00bd3a2c1c,0xd700c53a2c1d,0xe000cc3a2c1e,0xd900c6392c1e,0xe200cd392c1f,0xeb00d5392c20,0xed00d6382c21,0xf600dd382c22,0xf000d7372c22,0xf800de372c23,0xfb00e0362c24,0x10400e7362c25,0xfe00e1352c25,0x10000e3352d25,0x10800eb352d26,0x11100f2352d27,0x10c00ec342d27,0x11500f4342d28,0x10f00ee332d28,0x11800f5332d29,0x11200f0322d29,0x11b00f7322d2a,0x12400fe322d2b,0x11f00fa312d2b,0x1280101312d2c,0x12300fc302d2c]
  | 44 => #[0x12c0103302d2d,0x12600fe2f2d2d,0x13101072f2e2e,0x135010a2e2e2f,0x13001052d2e2f,0x139010c2d2e30,0x14201132d2e31,0x13e010e2c2e31,0x14201112b2e32,0x14601132a2e33,0x14b0116292e34,0x1460112282e34,0x1480114282f34,0x151011b282f35,0x14d0117272f35,0x156011e272f36,0x151011a262f36,0x15b0121262f37,0x156011d252f37,0x1600123252f38,0x15b011f242f38,0x157011b232f38,0x1600122232f39,0x15c011e222f39,0x1650125222f3a,0x163012421303a,0x168012720303b,0x16401231f303b,0x16e012a1f303c,0x16901261e303c,0x16501221d303c,0x16f01291d303d,0x16a01261c303d,0x16601221b303d,0x16801251b313d,0x172012c1b313e,0x16b01251a303e,0x16e01281a313e,0x169012419313e,0x16f012818313f,0x16b012417313f,0x166012016313f,0x169012316323f,0x164011f15323f,0x160011b14323f,0x15b011713323f,0x150010f13323e,0x153011213333e,0x14b010a12323e,0x14e010e12333e,0x143010512333d,0x13700fc12333c,0x12c00f312333b,0x13400fb13343b,0x12800f213343a,0x12500ef13333a,0x12200ed143439,0x11600e4143438,0x11b00e9153438,0x10f00df153437,0x10900da163436,0xfd00d0163435,0x10300d6173435,0xf900ce173534]
  | 45 => #[0xff00d4183534,0xf000c7183433,0xf200ca183533,0xec00c5193532,0xdf00b9193531,0xe600c01a3531,0xd800b41a3530,0xdf00bb1b3530,0xd200b01b352f,0xcc00ab1c352e,0xbd009e1c352d,0xc500a61d352d,0xb700991d352c,0xbf00a11e352c,0xb000941e352b,0xaa008f1f352a,0xac00911f362a,0x9c00831f3629,0xa6008c203629,0x96007d203628,0x8f0078213627,0x880072223626,0x82006c233625,0x6e005a233624,0x7b0067243624,0x660054243623,0x5f004d253622,0x440034253621,0x570047263621,0x4f0040273620,0x2e002027361f,0x2a001d28361e,0x27001a29361d,0x2a001d29371c,0x2a001d2a371c,0x27001a2a371b,0x2300182b371a,0x1f00152b3719,0x1f00152c3719,0x1a00122c3718,0x16000f2d3717,0x11000c2e3716,0xd00082e3715,0xd00082f3715,0x700052f3714,0x70005303714,0x20001303713,0x313712,0x323711,0x323710,0x333710,0x33370f,0x34370e,0x34370d,0x35370d,0x35380c,0x36380c,0x36370b,0x37380a,0x383809,0x393808,0x393807,0x3a3806,0x3b3805]
  | 46 => #[0x3c3804,0x3c3803,0x3d3803,0x3d3802,0x3e3801,0x3f3800,0x403800,0xf000f403801,0x380038413801,0x3a003a413802,0x520052423803,0x580057423804,0x6b006a433905,0x710070433906,0x7c007b443806,0x820080443907,0x880086443908,0x91008f453908,0x970095453909,0x9d009b45390a,0xa500a346390a,0xab00a846390b,0xb200ae46390c,0xbf00bb47390d,0xc500c147390e,0xd200cd48390f,0xd800d2483910,0xe400de493911,0xeb00e3493912,0xf600ee4a3913,0xfd00f44a3914,0x10300f94a3915,0x10e01044b3916,0x11501094b3917,0x11b010f4b3918,0x12601194c3919,0x12d011f4c3a1a,0x13401254c3a1b,0x13301244c391b,0x13a012a4c3a1c,0x14501344d3a1d,0x14b01394d3a1e,0x152013e4d3a1f,0x15801444d3a20,0x15f01494d3a21,0x163014d4e3a21,0x16a01524e3a22,0x17001574e3a23,0x177015c4e3a24,0x17e01624e3a25,0x18401674e3a26,0x18b016c4e3a27,0x19201714e3a28,0x19901764e3a29,0x1a0017b4e3a2a,0x1a601804e3a2b,0x1ad01854e3a2c,0x1b4018a4e3a2d,0x1b101874d3a2d,0x1b8018c4d3a2e,0x1bf01914d3a2f,0x1c701984d3b30,0x1cd019b4d3a31,0x1cb019a4c3b31]
  | 47 => #[0x1d3019f4c3b32,0x1da01a44c3b33,0x1e101a94c3b34,0x1de01a64b3b34,0x1e501ab4b3b35,0x1e301a84a3b35,0x1ea01ad4a3b36,0x1f101b24a3b37,0x1ee01af493b37,0x1f601b4493b38,0x1f301b2483b38,0x1fa01b6483b39,0x1f801b4473b39,0x1ff01b8473b3a,0x1fc01b6463b3a,0x20401bb463b3b,0x20101b8453b3b,0x20901bd453b3c,0x20601bb443b3c,0x20301b8433b3c,0x20b01bd433b3d,0x20801bb423b3d,0x20d01bd413b3e,0x20b01bb403b3e,0x20801b83f3b3e,0x20901bb3f3c3e,0x21101c03f3c3f,0x20c01bb3e3b3f,0x20e01bd3e3c3f,0x20b01bb3d3c3f,0x20801b83c3c3f,0x20501b63b3c3f,0x20201b33a3c3f,0x1ff01b0393c3f,0x1fc01ae383c3f,0x1f801ab373c3f,0x1f501a9363c3f,0x1ea01a0353c3e,0x1e7019e343c3e,0x1e3019b333c3e,0x1d70192323c3d,0x1d4018f313c3d,0x1cc0189313c3c,0x1c80186303c3c,0x1bc017d2f3c3b,0x1b8017a2e3c3b,0x1af01742e3c3a,0x1a3016a2d3c39,0x19a01632d3c38,0x19601602c3c38,0x18d01592c3c37,0x169013c2a3c34,0x12a0108293c2e,0x12000ff293c2d,0x11500f6293c2c,0xd900c22a3c26,0xaf009c2b3c22,0x8d007e2c3c1f,0x4a00402e3c1a,0x3a00292f3c18,0x11000c333c10,0xf100ea4b3c11,0xfc00f54c3c12,0x118010f4e3c15]
  | 48 => #[0x12201184f3c16,0x12201184f3b16,0x12d0122503c17,0x13d0130513b19,0x1510142533b1b,0x15b014a543b1c,0x161014f543b1d,0x16b0158553b1e,0x171015c553b1f,0x1740160563b1f,0x17a0165563b20,0x17e0168573b20,0x184016d573b21,0x18e0175583b22,0x1940179583b23,0x197017d593b23,0x19d0181593b24,0x1a601895a3b25,0x1ad018d5a3b26,0x1b001905b3b26,0x1b601955b3b27,0x1bf019c5c3b28,0x1c501a05c3b29,0x1c801a35d3b29,0x1cf01a75d3b2a,0x1d801ae5e3b2b,0x1de01b25e3b2c,0x1e101b55f3b2c,0x1e701b95f3b2d,0x1ee01bd5f3b2e,0x1f001c0603b2e,0x1f701c3603b2f,0x20001ca613b30,0x20601ce613b31,0x20f01d3623b32,0x21601d7623b33,0x21c01db623b34,0x21d01da633a34,0x22501e0633b35,0x22401de633a35,0x22d01e3643a36,0x23301e6643a37,0x23a01ea643a38,0x24001ed643a39,0x24901f1653a3a,0x24701f0643a3a,0x24f01f4653a3b,0x24d01f2643a3b,0x25601f7653a3c,0x25401f5643a3c,0x25a01f8643a3d,0x26101fb643a3e,0x25f01f9633a3e,0x25d01f663393e,0x25b01f462393e,0x26101f762393f,0x25f01f661393f,0x25d01f460393f,0x25b01f35f393f,0x25801f15e393f,0x25601ef5d393f,0x24f01ed5d393e,0x24d01eb5c393e,0x24b01e95b393e]
  | 49 => #[0x24901e65b383e,0x24701e55a383e,0x24001e25a383d,0x23e01e059383d,0x23b01de58383d,0x23401db58383c,0x23201d957383c,0x23001d756383c,0x22901d456383b,0x22601d255383b,0x21d01cd54383a,0x21a01cb53383a,0x21301c7533839,0x21101c5523839,0x20a01c1523838,0x20701bf513838,0x20601bc513738,0x1fd01b8503837,0x1fc01b6503737,0x1f501b2503736,0x1f201b04f3736,0x1e801a94e3735,0x1df01a24d3734,0x1dc01a04c3734,0x1d5019b4c3733,0x1cb01944b3732,0x1c0018d4a3731,0x1b901884a3730,0x1b60185493730,0x1af018049372f,0x1ac017e48372f,0x1a5017848372e,0x19e017348372d,0x19a017047372d,0x199016f47362d,0x192016947362c,0x18f016646362c,0x187016146362b,0x17d015845362a,0x1750153453629,0x172014f443629,0x16a014a443628,0x1630144443627,0x15f0141433627,0x158013b433626,0x1510135433625,0x145012b423624,0x13e0125423623,0x132011b413622,0x12a0115413621,0x123010e413620,0x11d0109403520,0x116010240351f,0x10e00fc40351e,0x10600f540351d,0xf800e93f351c,0xf000e23f351b,0xe800db3f351a,0xe000d43f3519,0xd100c63e3518,0xc900be3e3517,0xc000b63e3516,0xb800ae3e3515,0xaf00a63e3514]
  | 50 => #[0xa6009e3e3513,0xa5009e3e3413,0x9d00963e3512,0x93008d3e3411,0x8a00843e3410,0x80007b3e340f,0x6900653d340e,0x6c00683e340d,0x61005e3e340c,0x5600533e340b,0x4a00473e340a,0x3c003a3e3409,0x2c002a3e3408,0x1300113e3407,0x3e3406,0x3e3306,0x3e3405,0x3e3404,0x3e3303,0x3f3303,0x3f3302,0x3f3301,0x400040413603,0x6b006a423607,0x9a009744350b,0xa1009d44350c,0xb600b145350e,0xca00c4463510,0xd100ca463511,0xdd00d6473512,0xf000e7483514,0x10200f7493516,0x10200f7493416,0x11401074a3518,0x11301074a3418,0x11f01104b3419,0x12501164b341a,0x130011f4c341b,0x141012e4d341d,0x14b01374e341e,0x15501404f341f,0x15c01454f3420,0x166014d503421,0x1700155513422,0x16f0154513322,0x17a015d523423,0x1800162523424,0x1820164533324,0x1890168533325,0x1920170543326,0x19c0177553327,0x1a5017f563328,0x1af0186573329,0x1b5018a57332a,0x1be019058332b,0x1c7019759332c,0x1cf019b5a322d,0x1d1019d5a332d,0x1da01a45b332e,0x1d901a15b322e,0x1e201a75c322f,0x1eb01ad5d3230,0x1f301b25e3231,0x1fc01b85f3232]
  | 51 => #[0x20501bd603233,0x20e01c1613234,0x21701c6623235,0x21501c3623135,0x21e01c7633136,0x22701cb643137,0x22f01cf653138,0x23801d2663139,0x24001d667313a,0x23e01d267303a,0x24801d968313b,0x25101d86a303c,0x25a01da6b303d,0x26201dd6c303e,0x26801d46e2e3f,0x24601c96a2d3b,0x22401ba662c37,0x21a01b3652b36,0x20901ad632b34,0x20001a9622b33,0x1f801a5612b32,0x1ef01a1602b31,0x1e5019a5f2a30,0x1dd01955e2a2f,0x1ce018e5d2a2d,0x1c601895c2a2c,0x1bd01845b2a2b,0x1bb01815b292b,0x1b4017e5a2a2a,0x1aa0176592929,0x1a10170582928,0x198016a572927,0x18f0164562926,0x1890160562925,0x180015a552924,0x1760153542923,0x16c014a532822,0x1660146532821,0x15d013f522820,0x153013751281f,0x149013050281e,0x13a01234f281c,0x12f011a4e271b,0x11401044c2718,0x10400f64b2716,0xf900ec4a2715,0xd600ce482711,0xca00c2472610,0xbd00b646260f,0xaa00a545260d,0x96009244260b,0x80007d432509,0x3e2404,0x3d2407,0x3c230a,0x3c230b,0x34002e3b230e,0x45003f3b230f,0x54004d3b2310,0x75006a3a2214,0x8000743a2215,0x8a007d3a2216,0x9400863a2217,0x9e008e3a2218]
  | 52 => #[0x9c008d3a2118,0xa600953a2119,0xaf009d3a211a,0xb800a43a211b,0xc000ab3a211c,0xc900b23a211d,0xd000b93b211d,0xd800c03b211e,0xe000c63b211f,0xe700ca3b2020,0xef00d03b2021,0xf600d63b2022,0x10400e13c2023,0x10b00e73c2024,0x11300ec3c2025,0x11a00f13c2026,0x11e00f33d1f26,0x12500f83d1f27,0x12c00fd3d1f28,0x13801063e1f29,0x13f010a3e1f2a,0x14a01123f1f2b,0x15101163f1f2c,0x15a011a401e2d,0x161011d401e2e,0x1650120411e2e,0x16b0123411e2f,0x1720127411e30,0x1760129421e30,0x17c012c421e31,0x1860132431e32,0x184012d431d32,0x18a012f431d33,0x18e0132441d33,0x1940134441d34,0x1970136451d34,0x19d0138451d35,0x1a1013a461d35,0x1a7013c461d36,0x1aa013e471d36,0x1a70138471c36,0x1ae0139471c37,0x1b1013b481c37,0x1b7013c481c38,0x1ba013e491c38,0x1c0013f491c39,0x1c301404a1c39,0x1cc01424b1c3a,0x1c9013b4b1b3a,0x1d1013d4c1b3b,0x1d4013e4d1b3b,0x1dd013f4e1b3c,0x1df01404f1b3c,0x1e501404f1b3d,0x1e80141501b3d,0x1e50138501a3d,0x1e70139511a3d,0x1f2013a531a3e,0x1f4013a541a3e,0x1f1013154193e,0x1fe013157193f,0x200013258193f,0x20101285a183f,0x20401285b183f]
  | 53 => #[0x20301285c173f,0x200012d5d173e,0x1fc012d5d163e,0x20201325e173e,0x1fe01325e173d,0x1fa01325e163d,0x1f501325e163c,0x1f801385f163c,0x1ef01385f153b,0x1ed013d60153a,0x1e9013d601539,0x1e4013d601538,0x1e1013d601438,0x1dc013d601437,0x1d8013d601436,0x1d3013d601435,0x1cf013d601434,0x1cb013d601334,0x1c7013d601333,0x1c401385f1333,0x1c001385f1332,0x1bb01385f1331,0x1b801385f1231,0x1b701385f1330,0x1ad01325e122f,0x1a801325e122e,0x19d012d5d122c,0x198012d5d122b,0x196012d5d112b,0x18e01285c112a,0x18a01285c1129,0x18201235b1128,0x17e01235b1127,0x1680118591024,0x15c0112581022,0x148010656101f,0x13a0100550f1d,0x13200fa540f1c,0x12600f4530f1a,0x11b00ed520e19,0x330810,0x320812,0x2f0816,0x2e0717,0x2e0718,0x2c071b,0x2b061d,0x290620,0x290621,0x280622,0x280623,0x270624,0x270524,0x270525,0x260526,0x260527,0x250528,0x250428,0x250429,0x25042a,0x25042b,0x24042c,0x24042d,0x24042e]
  | 54 => #[0x24032e,0x24032f,0x230330,0x230331,0x230232,0x230332,0x230333,0x230233,0x230234,0x230235,0x240235,0x240236,0x230236,0x240136,0x240137,0x240138,0x240139,0x250039,0x250139,0x25013a,0x25003a,0x26003b,0x26003c,0x27003c,0x27003d,0x28003d,0x29003d,0x29003e,0x2a003e,0x2b003e,0x32003f,0x33003f,0x34003f,0x35003e,0x36003e,0x37003e,0x37003d,0x38003d,0x39003d,0x39003c,0x3a003c,0x3b003c,0x3b003b,0x3c003b,0x3d003a,0x3e003a,0x3e0039,0x3f0039,0x3f0038,0x400038,0x400037,0xa90038410137,0xa80038410136,0x380038410036,0xaa004f420136,0xa9004f420135,0xa9004f420134,0xab0061430134,0xaa0061430133,0xdd0070440233,0xdc0070440232,0xda0070440231,0xdd007d450231,0xdc007d450230]
  | 55 => #[0xda007d45022f,0xdd008946022f,0xf6008946032f,0xf4008946032e,0xdc008946022e,0xf1008946032d,0xf5009447032d,0xf3009447032c,0xf1009447032b,0xee009447032a,0xfe009e480429,0xfb009e480428,0xf8009e480427,0xf4009e480426,0xf1009e480425,0xf600a8490425,0xf300a8490424,0xf000a8490423,0xf800a8490523,0xf500a8490522,0xf100a8490521,0xee00a8490520,0xeb00a849051f,0xed00a849061e,0xe900a849061d,0xe500a849061c,0xe200a849061b,0xd8009e48061a,0xd4009e480619,0xd1009e480618,0xcd009e480617,0xd0009e480717,0xcc009e480716,0xc9009e480715,0xba0094470713,0xb60094470712,0xb50094470811,0xa5008946080f,0xa1008946080e,0x8d007d45080b,0x790070440908,0x660061430906,0x390b08,0x380b0a,0x360c0d,0x340c10,0x330d11,0x320d12,0x310d14,0x300d15,0x2e0e17,0x2d0e19,0x2c0e1a,0x2a0e1c,0x290e1e,0x280e1f,0x280f1f,0x270f20,0x260f21,0x240f24,0x231025,0x211027,0x201028,0xe1008911173f]
  | 56 => #[0xef009512183f,0xfb00a113193f,0xfc00a415193e,0xf1009d15193d,0xfd00a8161a3d,0xff00ab181a3c,0xfa00a9191a3b,0xff00af191b3b,0x10500b41a1b3b,0xfb00ad1a1b3a,0x10100b21b1b3a,0xfc00b01c1b39,0x10200b61d1b39,0xf800af1d1b38,0xf400ad1e1b37,0xfe00b71f1c37,0xfa00b5201c36,0xf600b4211c35,0xf200b2221c34,0xee00b0231c33,0xf200b5231d33,0xf800ba241d33,0xee00b3241d32,0xea00b1251d31,0xf100b7261d31,0xe700b0261d30,0xe300ae271d2f,0xea00b4281d2f,0xe000ad281d2e,0xea00b7291e2e,0xe000af291e2d,0xe600b52a1e2d,0xdc00ae2a1e2c,0xd900ac2b1e2b,0xd600ab2c1e2a,0xd300aa2d1e29,0xc900a22d1e28,0xd300ac2e1f28,0xc900a42e1f27,0xc600a32f1f26,0xc400a2301f25,0xb9009a301f24,0xc100a1311f24,0xb70099311f23,0xbf00a0321f23,0xb50098321f22,0xab008f321f21,0xb5009a332021,0xab0092332020,0xb4009a342020,0xa9009134201f,0xa8009135201e,0x9e008835201d,0x9c008836201c,0x9c008937201b,0x91008037201a,0x93008237211a,0x88007a392117,0x7d0070392116,0x7e00723a2115,0x7300683a2114,0x68005e3a2113,0x6a00613b2112,0x6b00623b2212]
  | 57 => #[0x63005b3c2210,0x5700503c220f,0x50004b3d220d,0x43003e3d220c,0x31002e3e2309,0xd000c3f2305,0x3f2404,0xf000e3f2505,0x2500233f2506,0x3300313f2407,0x3300313f2507,0x3f003d3f2508,0x63005e3e250d,0x6d00673e250e,0x7600703e250f,0x7700713e260f,0x7e00763d2611,0x88007f3d2612,0x9100873d2613,0x9000863c2614,0x99008e3c2615,0xa300963c2616,0xab009e3c2617,0xa400973b2717,0xad009f3b2718,0xb600a73b2719,0xb700a73a271a,0xc000ae3a271b,0xc100af39271c,0xca00b639271d,0xd300be39271e,0xcc00b738271e,0xd500be38271f,0xd600c038281f,0xd800c1372820,0xe000c7372721,0xda00c2362821,0xe300c9362822,0xec00d1362823,0xe600cb352823,0xef00d2352824,0xf200d3342825,0xf400d5332826,0xfe00dc332827,0x10200e0322928,0x10600e2312929,0x10f00e931292a,0x10900e430292a,0x11200eb30292b,0x10c00e52f292b,0x11600ed2f292c,0x11900ef2e292d,0x11d00f12d292e,0x11f00f32d2a2e,0x12800fa2d2a2f,0x12100f32c292f,0x12300f62c2a2f,0x12700f82b2a30,0x13000ff2b2a31,0x12b00fa2a2a31,0x13501012a2a32,0x12f00fc292a32,0x1390103292a33,0x13400ff282a33]
  | 58 => #[0x1380101272a34,0x1350100262b34,0x13f0107262b35,0x1440109252b36,0x13f0105242b36,0x148010c242b37,0x1430108232b37,0x14d010f232b38,0x148010a222b38,0x14d010d212b39,0x1520110202b3a,0x1550113202c3a,0x150010f1f2c3a,0x15501121e2c3b,0x15601111c2c3c,0x151010d1b2c3c,0x15b01141b2c3d,0x15601101a2c3d,0x15901131a2d3d,0x15a0112182d3e,0x155010e172d3e,0x1600115172d3f,0x15b0111162d3f,0x1500109132e3f,0x153010c132f3f,0x1430100122f3e,0x13800f7122f3d,0x13a00fb12303d,0x12f00f212303c,0x12300e912303b,0x500032d3418,0x2e3417,0xb100ae46370c,0xcb00c647370f,0xde00d7483711,0xe400dd483712,0xf000e8493713,0xf600ee493714,0x10800fe4a3716,0x10f01034a3717,0x12001134b3719,0x12701184b371a,0x12d011e4b371b,0x13401234b371c,0x13f012e4c381d,0x14501324c371e,0x14601334c381e,0x14c01384c381f,0x153013e4c3820,0x15a01434c3821,0x164014c4d3822,0x16b01514d3823,0x167014e4c3823,0x17201574d3824,0x178015c4d3825,0x17f01614d3826,0x18601664d3827,0x18d016b4d3828,0x19301704d3829,0x190016d4c3829,0x19701724c382a,0x19e01774c382b,0x1a6017e4c392c,0x1ad01834c392d]
  | 59 => #[0x1ac01814c382d,0x1b401884c392e,0x1bb018d4c392f,0x1c601944b3931,0x1ca01964a3932,0x1d1019b4a3933,0x1d9019f4a3934,0x1d6019d493934,0x1dd01a1493935,0x1da019f483935,0x1e101a4483936,0x1e901a8483937,0x1e601a6473937,0x1ed01aa473938,0x1ea01a8463938,0x1f301af463a39,0x1f101ad453a39,0x1ef01aa453939,0x1f801b1453a3a,0x1f501af443a3a,0x1fa01b1433a3b,0x1ff01b4423a3c,0x1fc01b1413a3c,0x20101b4403a3d,0x1fe01b13f3a3d,0x20301b33e3a3e,0x20001b13d3a3e,0x1fd01ae3c3a3e,0x1fb01ab393a3f,0x1f801a8383a3f,0x1f501a6373a3f,0x1f001a3353b3f,0x1ed01a0343b3f,0x1ea019e333b3f,0x1de0195323b3e,0x1db0192313b3e,0x1cf018a303b3d,0x1cb01872f3b3d,0x1c801842e3b3d,0x1bf017e2e3b3c,0x1bc017a2d3b3c,0x1b301742d3b3b,0x1af01712c3b3b,0x1a6016b2c3b3a,0x1a201672b3b3a,0x19901612b3b39,0x18c01562a3b38,0x183014f2a3b37,0x17a01482a3b36,0x1760144293b36,0x1770147293c36,0x16c013d293b35,0x16e013f293c35,0x1650138293c34,0x1630136293b34,0x156012c283c33,0x14d0124283c32,0x143011c283c31,0x1390114283c30,0x12f010b283c2f,0x1240103283c2e,0x11a00fa283c2d,0x10f00f1283c2c,0x10500e8283c2b]
  | 60 => #[0xfa00de283c2a,0x10000e4293c2a,0xf500da293c29,0xe900d0293c28,0xde00c6293c27,0xd200bb293c26,0xcd00b72a3c25,0xc000ac2a3c24,0xb300a02a3c23,0xa100902b3c21,0x9200822b3c20,0x7d006f2c3c1e,0x66005a2d3c1c,0x310023303c16,0x2d0020303c15,0x28001c313c14,0x1d0015323c12,0x373c0a,0x383c08,0xf000ea4c3c10,0x1b701965b3c27,0x1d001a95d3c2a,0x1e801bb5f3c2d,0x1f801c5603c2f,0x20701d0613c31,0x21701d9623c33,0x21d01dd623c34,0x22601e3633c35,0x22d01e6633c36,0x23601eb643c37,0x23201e7633b37,0x23c01ef643c38,0x23b01ec643b38,0x24301f2643c39,0x24101ef643b39,0x24801f2643b3a,0x24f01f5643b3b,0x25501f8643b3c,0x25301f7633b3c,0x25901fa633b3d,0x25e01fb623b3e,0x25c01f9613b3e,0x25701f45c3b3f,0x25601f15c3a3f,0x24a01eb5a3a3e,0x24801e9593a3e,0x24501e7583a3e,0x23c01e2573a3d,0x23a01e1563a3d,0x23301dd563a3c,0x23001db553a3c,0x22701d6543a3b,0x22401d4533a3b,0x21d01d0533a3a,0x21b01ce523a3a,0x21801cc513a3a,0x21101c8513a39,0x20e01c6503a39,0x20701c1503a38,0x20501bf4f3a38,0x1fb01b94e3a37,0x1f101b24d3a36,0x1e601a94c3935,0x1c70193493932]
  | 61 => #[0x1bd018b483931,0x1b60186483930,0x1b30184473930,0x1ab017e47392f,0x1a1017646392e,0x199017146392d,0x196016e45392d,0x18f016845392c,0x18b016544392c,0x184015f44392b,0x179015643392a,0x1710151433929,0x170014f433829,0x1660147423928,0x15f0141423927,0x15e0140423827,0x156013a423826,0x1520136413826,0x14b0130413825,0x143012a413824,0x13f0126403824,0x1370120403823,0x12f0119403822,0x1280113403821,0x122010e3f3821,0x11b01073f3820,0x11301003f381f,0x10b00fa3f381e,0xfd00ed3e381d,0xf500e63e381c,0xed00df3e381b,0xe400d73e381a,0xdc00d03e3819,0xcb00c03d3718,0xcc00c13d3818,0xc300b93d3817,0xba00b03d3716,0xb100a83d3715,0xa7009f3d3714,0x9e00973d3713,0x94008e3d3712,0x8b00853d3711,0x7600713d370f,0x6b00663d370e,0x52004f3d370c,0x4400423d370b,0x3400313d370a,0x1d001b3d3709,0x3d3708,0x640063423606,0x7d007c433608,0x840082433509,0xaf00ab45350d,0xc300be46350f,0xd700d0473511,0xea00e1483513,0xf500ec493514,0xfc00f2493515,0x10700fc4a3416,0x10e01024a3517,0x119010c4b3518,0x118010b4b3418,0x12301154c3419,0x129011a4c341a]
  | 62 => #[0x13401244d341b,0x13a01294d341c,0x14501324e341d,0x14f013b4f341e,0x159014350341f,0x15f0148503420,0x1690151513421,0x1730159523422,0x1720157523322,0x17d0161533423,0x1830165533424,0x1860167543324,0x18c016c543325,0x1960173553326,0x19f017a563327,0x1a80182573328,0x1b20188583329,0x1b8018c58332a,0x1c1019359332b,0x1ca019a5a332c,0x1d301a05b332d,0x1d2019e5b322d,0x1dd01a65c332e,0x1db01a45c322e,0x1e401aa5d322f,0x1ed01af5e3230,0x1f601b45f3231,0x1ff01ba603232,0x20801bf613233,0x21001c3623234,0x21901c8633235,0x21801c5633135,0x22001c9643136,0x22901cd653137,0x23101d0663138,0x23a01d4673139,0x24201d768313a,0x24101d368303a,0x24b01da69313b,0x24901d669303b,0x25401d96b303c,0x25c01db6c303d,0x26201d86d2f3e,0x26a01da6e2f3f,0x25401cb6b2d3d,0x24c01ca6a2d3c,0x24201c3692c3b,0x23a01c0682c3a,0x23201be672c39,0x22901bc662c38,0x22101b9652c37,0x21f01b4652b37,0x21701b2642b36,0x20f01ae632b35,0x20601ab622b34,0x1fe01a7612b33,0x1f501a4602b32,0x1ed019f5f2b31,0x1e301985e2a30,0x1da01935d2a2f,0x1d401915d2a2e,0x1cb018c5c2a2d,0x1c301875b2a2c,0x1ba01815a2a2b]
  | 63 => #[0x1b8017e5a292b,0x1b1017c592a2a,0x1a70173582929,0x19e016d572928,0x1940167562927,0x185015d552925,0x17c0157542924,0x1730150532923,0x1680147522822,0x1620143522821,0x159013b512820,0x14f013450281f,0x145012c4f281e,0x14001284f281d,0x135011f4e281c,0x130011b4e281b,0x12501124d281a,0x11a01084c2719,0x10a00fb4b2717,0xff00f14a2716,0xf400e7492715,0xee00e2492714,0xe200d8482713,0xdc00d3482712,0xd000c8472711,0xd000c7472611,0xb000aa45260e,0x80007d432609,0x680066422507,0x4c004b412505,0x3e2405,0x3d2408,0x2900253c230c,0x3c00373c230d,0x4b00453c230e,0x5800513c230f,0x76006c3b2213,0x8100763b2214,0x8b007f3b2215,0x9400873b2216,0x9e00903b2217,0xa700973b2218,0xa600963b2118,0xae009d3b2119,0xb700a53b211a,0xc700b33c211b,0xcf00ba3c211c,0xd700c03c211d,0xdf00c73c211e,0xe700cd3c211f,0xed00d13c2020,0xf300d63d2020,0xfb00dc3d2021,0x10200e13d2022,0x10a00e73d2023,0x11100ec3d2024,0x11600f13e2024,0x11e00f63e2025,0x12500fb3e2026,0x12300f83e1f26,0x12f01013f1f27,0x13601053f1f28,0x13d010a3f1f29,0x141010e401f29]
  | 64 => #[0x1480112401f2a,0x14f0116401f2b,0x1530119411f2b,0x15a011d411f2c,0x15e011d411e2d,0x1620120421e2d,0x1690123421e2e,0x16c0126431e2e,0x1730129431e2f,0x179012c431e30,0x17d012f441e30,0x1830131441e31,0x18d0136451e32,0x18b0131451d32,0x1910134451d33,0x1940136461d33,0x19e013a471d34,0x1a4013c471d35,0x1a7013e481d35,0x1ad013f481d36,0x1b00141491d36,0x1ae013b491c36,0x1b7013e4a1c37,0x1bd013f4a1c38,0x1c001404b1c38,0x1c601414b1c39,0x1c901434c1c39,0x1cb01444d1c39,0x1d101454d1c3a,0x1d1013e4e1b3a,0x1d7013f4e1b3b,0x1da013f4f1b3b,0x1dc0140501b3b,0x1e20140501b3c,0x1e50141511b3c,0x1ed0142521b3d,0x1ea0139521a3d,0x1ec013a531a3d,0x1ef013a541a3d,0x1f7013a551a3e,0x1f9013b561a3e,0x1f9013157193e,0x203013259193f,0x20501325a193f,0x20601285c183f,0x209012d5d183f,0x20701325e173f,0x20501385f173e,0x20101385f163e,0x207013d60173e,0x203013d60173d,0x1ff013d60163d,0x1fa013d60163c,0x1fd014161163c,0x1f4014161153b,0x1f0014161153a,0x1eb0141611539,0x1e70141611538,0x1e30141611438,0x1df0141611437,0x1da0141611436,0x1d60141611435,0x1d10141611434,0x1ce0141611334]
  | 65 => #[0x1c3013d601332,0x1be013d601331,0x1bb013d601231,0x1ba013d601330,0x1b001385f122f,0x1ab01385f122e,0x1a401325e122d,0x1a001325e122c,0x191012d5d112a,0x17a01235b1126,0x172011d5a1125,0x170011d5a1025,0x14e010c570f20,0x12e00fa540f1b,0x37090b,0x34090f,0x310814,0x300815,0x300715,0x2f0817,0x2e0719,0x2d071a,0x2c071c,0x2b061e,0x2a061f,0x2a0620,0x290622,0x280624,0x280524,0x280525,0x270526,0x270527,0x270528,0x270428,0x260429,0x26042a,0x26042b,0x26042c,0x25042c,0x25042d,0x25042e,0x25032e,0x25032f,0x250330,0x250331,0x250232,0x250332,0x250333,0x250233,0x250234,0x250235,0x250236,0x260136,0x260137,0x260138,0x260139,0x270039,0x270139,0x27013a,0x27003a,0x28003a,0x28003b,0x28003c,0x29003c]
  | 66 => #[0x2a003d,0x2b003d,0x2c003e,0x2d003e,0x35003f,0x36003f,0x38003e,0x39003e,0x3a003d,0x3b003d,0x3c003c,0x3d003c,0x3e003b,0x3f003b,0x3f003a,0x40003a,0x400039,0x380038410039,0x380038410038,0x4f004f420038,0x4f004f420037,0x610061430037,0xac0061430137,0xac0061430136,0x700070440036,0xad0070440136,0xad0070440135,0xae007d450134,0xad007d450133,0xae0089460133,0xe30089460233,0xe20089460232,0xe30094470231,0xe20094470230,0xe1009447022f,0xe3009e48022f,0xfe009e48032f,0xfb009e48032e,0xe2009e48022e,0xf9009e48032d,0xfb00a849032c,0xf900a849032b,0xf600a849032a,0x10200a8490429,0xff00a8490428,0x10300b14a0428,0x10000b14a0427,0xfe00b14a0426,0xfb00b14a0425,0xf800b14a0424,0xf500b14a0423,0xfd00b14a0523,0xfa00b14a0522,0xf600b14a0521,0xf300b14a0520,0xf000b14a051f,0xf200b14a061e,0xee00b14a061d,0xeb00b14a061c,0xe700b14a061b,0xde00a849061a,0xda00a8490619,0xd700a8490618,0xd300a8490617]
  | 67 => #[0xd600a8490717,0xd300a8490716,0xc5009e480714,0xc1009e480713,0xb10094470810,0xab009447070f,0xad009447080f,0x9e008946080d,0x9a008946080c,0x8a007d45080a,0x630061430905,0x4f004f420a03,0x3b0b05,0x370c0b,0x350c0e,0x340c0f,0x320c12,0x310d13,0x2f0d16,0x2e0d17,0x2d0e18,0x2b0e1b,0x290e1d,0x250f22,0x240f23,0x231024,0x220f25,0xda008111163f,0xe8008e12173f,0xf5009a13183f,0xfb009f14183f,0x10100a614193f,0x10300a916193e,0xfe00a717193d,0x10300ad171a3d,0x10900b2181a3d,0x10500b0191a3c,0x10b00b51a1a3c,0x10000ae1a1a3b,0x10600b31b1a3b,0x10b00b91b1b3b,0x11100be1c1b3b,0x10700b71c1b3a,0x10d00bc1d1b3a,0x10800bb1e1b39,0x10400b91f1b38,0xfa00b21f1b37,0x10400bc201c37,0x10a00c1211c37,0x10000bb211c36,0x10600c0221c36,0xfc00b9221c35,0x10200be231c35,0xf800b7231c34,0xff00bd241c34,0xfb00bb251c33,0xfe00c0251d33,0xfb00be261d32,0xf700bd271d31,0xf400bb281d30,0xf000ba291d2f,0xed00b92a1d2e,0xf000bd2a1e2e,0xed00bb2b1e2d]
  | 68 => #[0xea00ba2c1e2c,0xe000b32c1e2b,0xe700b92d1e2b,0xdd00b12d1e2a,0xe400b82e1e2a,0xda00b02e1e29,0xd800af2f1e28,0xda00b32f1f28,0xd700b2301f27,0xce00aa301f26,0xd500b1311f26,0xcb00a9311f25,0xc900a8321f24,0xc700a8331f23,0xbd00a0331f22,0xbb009f341f21,0xbd00a2342021,0xbc00a2352020,0xb2009a35201f,0xb1009936201e,0xa7009136201d,0xa6009137201c,0xa5009238201b,0x9b008938201a,0x9300843a2117,0x89007c3a2116,0x8a007d3b2115,0x8000743b2114,0x75006b3b2113,0x78006f3c2212,0x6e00663c2211,0x6600603d220f,0x5c00563d220e,0x4b00473e220b,0x3f003b3e220a,0x3f003c3e230a,0x3200303f2307,0x2400223f2306,0x3f2403,0x41003e3e250a,0x4d00493e250b,0x5800543e250c,0x5e00593d250e,0x6900633d250f,0x6a00643d260f,0x74006d3d2610,0x7c00743c2612,0x86007d3c2613,0x85007b3b2614,0x8f00843b2615,0x99008d3b2616,0x99008c3a2617,0x9a008d3a2717,0xa400963a2718,0xad009e3a2719,0xa50096392719,0xae009e39271a,0xb800a739271b,0xb900a738271c,0xc200af38271d,0xc400af37271e,0xcd00b737271f,0xc800b236281f,0xd100ba362820]
  | 69 => #[0xd200b9352721,0xd300bb352821,0xdd00c3352822,0xdf00c4342823,0xe200c6332824,0xeb00cd332825,0xe500c7322825,0xee00cf322826,0xf100d0312827,0xfc00da312928,0xf600d5302928,0x10000dc302929,0xfa00d72f2929,0x10300de2f292a,0x10700e02e292b,0x10a00e22d292c,0x11400ea2d292d,0x10e00e42c292d,0x11800ec2c292e,0x11400e92b2a2e,0x11e00f12b2a2f,0x11600e92a292f,0x11800ec2a2a2f,0x12200f32a2a30,0x12600f5292a31,0x12100f0282a31,0x12a00f8282a32,0x12500f3272a32,0x12f00fa272a33,0x12900f5262a33,0x13300fd262a34,0x12e00f8252a34,0x13000fb252b34,0x13500fe242b35,0x13a0100232b36,0x13e0103222b37,0x13a00ff212b37,0x1430106212b38,0x13e0102202b38,0x1480109202b39,0x14301041f2b39,0x14901071e2b3a,0x14b010b1e2c3a,0x14601061d2c3a,0x150010e1d2c3b,0x14c01091c2c3b,0x14c01081a2c3c,0x152010b192c3d,0x14d0107182c3d,0x150010b182d3d,0x151010a162d3e,0x156010d152d3f,0x1520109142d3f,0x14b0104122e3f,0x14e0108122f3f,0x13e00fb112f3e,0x13200f2112f3d,0x13500f611303d,0x12a00ed11303c,0x11000b2b341b,0x900062d3419,0x2f3416,0x313414,0x333511]
  | 70 => #[0x343510,0x35350e,0x36350d,0x37350c,0x393509,0x3b3506,0x5e005d423605,0x770075433607,0x8e008b443609,0xa300a045360b,0xb700b346370d,0xd100cb473710,0xfd00f3493715,0x10300f9493716,0x10a00fe493717,0x11501094a3718,0x11c010e4a3719,0x12201144a371a,0x13b012a4b381d,0x141012e4b371e,0x142012f4b381e,0x14801354b381f,0x14f013a4b3820,0x156013f4b3821,0x15d01454b3822,0x163014a4b3823,0x16a01504b3824,0x17101554b3825,0x178015a4b3826,0x17f015f4b3827,0x18601654b3828,0x18d016a4b3829,0x194016f4b382a,0x19b01744b382b,0x19701714a382b,0x19f01784a392c,0x1a6017d4a392d,0x1a5017b4a382d,0x1c0018e493931,0x1c40190483932,0x1cb0195483933,0x1d00197473934,0x1d7019c473935,0x1d4019a463935,0x1dc019f463936,0x1e001a1453937,0x1e801a6453938,0x1e501a3443938,0x1eb01a8433a39,0x1e701a3423939,0x1f001aa423a3a,0x1ed01a8413a3a,0x1f501ad413a3b,0x1f201aa403a3b,0x1fa01af403a3c,0x1f601ac3f3a3c,0x1f301aa3e3a3c,0x1fb01af3e3a3d,0x1f801ac3d3a3d,0x1fa01ab3b3a3e,0x1f601a93a3a3e,0x1f201a3363a3f,0x1ef01a0353a3f,0x1eb019e343a3f]
  | 71 => #[0x1e7019b323b3f,0x1e30198313b3f,0x1d7018f303b3e,0x1d4018d2f3b3e,0x1d1018a2e3b3e,0x1c401812d3b3d,0x1c1017d2c3b3d,0x1b801772c3b3c,0x1b401742b3b3c,0x1ab016e2b3b3b,0x1a8016a2a3b3b,0x19b0160293b3a,0x1920159293b39,0x18e0156283b39,0x184014f283b38,0x17b0148283b37,0x16d013c273b36,0x16f013f273c36,0x1640135273b35,0x1650137273c35,0x15c012f273c34,0x15a012d273b34,0x1520128273c33,0x143011b263c32,0x13e0117273c31,0x12f010a263c30,0x134010f273c30,0x12a0106273c2f,0x11a00f8263c2e,0x11f00fe273c2e,0x11500f5273c2d,0x10a00eb273c2c,0xff00e2273c2b,0xf300d8273c2a,0xe800ce273c29,0xe300ca283c28,0xd700bf283c27,0xca00b4283c26,0xc500b0293c25,0xb800a4293c24,0xab0098293c23,0xa600942a3c22,0x9700862a3c21,0x8700782a3c20,0x8200732b3c1f,0x6b005e2c3c1d,0x56004a2c3c1c,0x5000452d3c1b,0x42002f2d3c1a,0x3e002c2e3c19,0x3a00292e3c18,0x3600262f3c17,0x230018313c13,0x363c0b,0x19e0182593c24,0x1ad018f5a3c26,0x1c601a25c3c29,0x1df01b45e3c2c,0x1ef01bf5f3c2e,0x1f501c35f3c2f,0x1fe01c9603c30,0x20501cd603c31,0x20e01d3613c32,0x21401d7613c33]
  | 72 => #[0x22401e1623c35,0x22a01e4623c36,0x23101e8623c37,0x22f01e5623b37,0x23301ea633c37,0x23a01ed633c38,0x23601e9623b38,0x23801ea633b38,0x24001f0633c39,0x23f01ee633b39,0x24601f1633b3a,0x24301ef623b3a,0x24c01f4633b3b,0x24a01f2623b3b,0x25101f5623b3c,0x25701f8623b3d,0x25501f6613b3d,0x25901f8603b3e,0x25701f65f3b3e,0x25501f35b3b3f,0x25301f15a3b3f,0x25101ee5a3a3f,0x25001ef593b3f,0x24301e6573a3e,0x24101e4563a3e,0x23701df553a3d,0x23501dd543a3d,0x22e01d9543a3c,0x22b01d7533a3c,0x22901d5523a3c,0x22201d2523a3b,0x21f01d0513a3b,0x21501ca503a3a,0x21301c84f3a3a,0x20c01c34f3a39,0x20901c14e3a39,0x20201bd4e3a38,0x1ff01bb4d3a38,0x1f501b44c3a37,0x1ea01ab4b3936,0x1eb01ad4b3a36,0x1e001a44a3935,0x1d3019a483934,0x1c1018e473932,0x1b70186463931,0x1af0181463930,0x1ac017e453930,0x1a5017845392f,0x19a017044392e,0x193016b44392d,0x18f016743392d,0x188016243392c,0x17d015942392b,0x175015342392a,0x16e014d423929,0x16a014a413929,0x1690148413829,0x1620144413928,0x15b013e413927,0x1560138403827,0x14e0132403826,0x146012c403825,0x13a01213f3824,0x132011b3f3823]
  | 73 => #[0x125010f3e3822,0x11d01093e3821,0x11501023e3820,0x10d00fb3e381f,0xff00ee3d381e,0xf700e73d381d,0xef00e03d381c,0xe600d83d381b,0xde00d13d381a,0xce00c23c3819,0xc400b93c3718,0xc500ba3c3818,0xbc00b13c3817,0xb200a83c3716,0xa8009f3c3715,0x9e00963c3714,0x94008d3c3713,0x8a00843c3712,0x7f00793c3711,0x74006f3c3710,0x6900643c370f,0x5c00583c370e,0x4e004a3c370d,0x3e003b3c370c,0x2a00273c370b,0x3d3707,0x3d3706,0x3d3606,0x3e3602,0x40003f413303,0x470046413304,0x6b0069423307,0x720070423308,0x8a008743320a,0x99009644320b,0xa0009c44320c,0xa700a244320d,0xb500b045320e,0xbb00b645320f,0xc900c3463210,0xcf00c8463211,0xd600ce463212,0xdc00d4473212,0xe200da473213,0xe200d9473113,0xee00e4483114,0xf400ea483115,0x10000f5493116,0x10600fa493117,0x11201044a3118,0x11801094a3119,0x11d010e4b3119,0x12301134b311a,0x12e011d4c311b,0x13401224c311c,0x13e012b4d311d,0x144012e4d301e,0x14901344e311e,0x14f01384e311f,0x15801404f3020,0x1620148503021,0x169014d503022,0x16c0150513022,0x1720154513023]
  | 74 => #[0x17c015c523024,0x1860164533025,0x18c0168533026,0x18f016b543026,0x196016f543027,0x1990172553027,0x19f0176553028,0x1a8017d563029,0x1a7017b562f29,0x1b10182572f2a,0x1b70186572f2b,0x1ba0188582f2b,0x1c0018c582f2c,0x1c3018e592f2c,0x1c90192592f2d,0x1cc01945a2f2d,0x1d201985a2f2e,0x1d5019a5b2f2e,0x1db019d5b2f2f,0x1e401a35c2f30,0x1e501a25d2e30,0x1eb01a55d2e31,0x1f401aa5e2e32,0x1fd01ae5f2e33,0x20601b3602e34,0x20e01b7612e35,0x21701bb622e36,0x21e01ba632d37,0x22401bc632d38,0x22601be642d38,0x22f01c0652d39,0x23701c3662d3a,0x23f01c6672d3b,0x24001c2682c3b,0x24601c3682c3c,0x24801c3692c3c,0x25001c56a2c3d,0x25601c66a2c3e,0x25801c76b2c3e,0x25601c16b2b3e,0x25e01c26c2b3f,0x24001ac69283c,0x23801ab68283b,0x23001aa67283a,0x22801a3672739,0x22801a8662839,0x21e01a1652738,0x21801a0652737,0x216019f642737,0x210019e642736,0x208019c632735,0x205019b622735,0x2000199622734,0x1fe0194622634,0x1f60192612633,0x1ed018f602632,0x1e5018c5f2631,0x1dd01885e2630,0x1d401855d262f,0x1d201805d252f,0x1cd017f5d252e,0x1ca017d5c252e,0x1c4017b5c252d,0x1c101795b252d]
  | 75 => #[0x1bc01765b252c,0x1b901745a252c,0x1b301725a252b,0x1aa016d59252a,0x1a10168582529,0x1a00165582429,0x1990163572528,0x18e015a562427,0x1890158562426,0x1850155552426,0x1800152552425,0x177014c542424,0x16d0145532423,0x1680142532422,0x164013f522422,0x15e013b522421,0x1550134512420,0x1540132512320,0x14a012b50231f,0x14101244f231e,0x13b01204f231d,0x13101184e231c,0x12b01144e231b,0x12701104d231b,0x121010c4d231a,0x11701034c2319,0x11601024c2219,0x10c00f94b2218,0x10600f54b2217,0xfb00ec4a2216,0xf600e74a2215,0xf000e2492215,0xeb00de492214,0xdf00d3482213,0xd900cf482212,0xcd00c4472211,0xcd00c3472111,0xc700be472110,0xbb00b346210f,0xae00a745210e,0xa800a245210d,0x94008f44210b,0x7e007b432109,0x7e007b432009,0x660064422007,0x4b004a412005,0x3f1f01,0x3e1f04,0x3d1e06,0x3d1e07,0x3c1e09,0x3c1e0a,0x3c1e0b,0x3b1e0c,0x3b1e0d,0x2800223b1d0e,0x3c00353b1d0f,0x4b00433b1d10,0x46003d3a1d11,0x55004b3a1d12,0x6200573a1d13,0x6d00623a1d14,0x78006b3a1d15,0x8100733a1c16]
  | 76 => #[0x8b007b3a1c17,0x9500833a1c18,0x9e008b3a1c19,0xa700933a1c1a,0xb0009a3a1c1b,0xb800a13a1c1c,0xc100a83a1c1d,0xc700ac3b1b1d,0xcf00b33b1b1e,0xd600b83b1b1f,0xde00be3b1b20,0xe600c43b1b21,0xed00c93b1b22,0xf500ce3b1b23,0xfb00d43c1b23,0x10200d93c1b24,0x10000d63c1a24,0x10700da3c1a25,0x10e00df3c1a26,0x11400e33d1a26,0x11b00e83d1a27,0x12200ec3d1a28,0x12e00f43e1a29,0x13400f73e1a2a,0x13900f73e192b,0x13d00fa3f192b,0x14400fd3f192c,0x14a01003f192d,0x14f010440192d,0x155010640192e,0x159010941192e,0x160010c41192f,0x166010e411930,0x167010b421830,0x16d010d421831,0x1770111431832,0x17d0112431833,0x1800114441833,0x1860116441834,0x1900119451835,0x1900113461735,0x1960114461736,0x1990115471736,0x19f0116471737,0x1a20117481737,0x1a80117481738,0x1a4010f481638,0x1ab0118491738,0x1b00119491739,0x1b001114a1639,0x1b801114b163a,0x1c101124c163b,0x1c401124d163b,0x1c001094d153b,0x1c801094e153c,0x1cb01094f153c,0x1d001094f153d,0x1d2010950153d,0x1d5010a51153d,0x1d100ff51143d,0x1d900ff52143e,0x1db00ff53143e,0x1de00ff54143e,0x1e300ff54143f]
  | 77 => #[0x1e5010055143f,0x1e1010055133f,0x1e3010656133f,0x1e6010c57133f,0x1e8011258133f,0x1e3011258123f,0x1ea011859133f,0x1e6011859123f,0x1e8011d5a123f,0x1ea01235b123f,0x1e501235b113f,0x1e401285c113e,0x1e6012d5d113e,0x1e2012d5d113d,0x1e401325e113d,0x1df01325e103d,0x1db01325e103c,0x1de01385f103c,0x1d401385f0f3b,0x1da01385f103b,0x1d101385f0f3a,0x1cd01385f0f39,0x1c901385f0f38,0x1c401385f0e38,0x1c6013d600e38,0x1c001385f0e37,0x1bc01385f0e36,0x1b901385f0e35,0x1b501385f0e34,0x1b001385f0d34,0x1ac01385f0d33,0x1a901385f0d32,0x1a601325e0d32,0x1a201325e0d31,0x19d01325e0c31,0x19e01325e0d30,0x19601325e0c2f,0x193012d5d0c2f,0x190012d5d0c2e,0x18c012d5d0c2d,0x18501285c0c2c,0x18201285c0c2b,0x17d01285c0b2b,0x17701235b0b2a,0x17301235b0b29,0x16c011d5a0b28,0x169011d5a0b27,0x165011d5a0b26,0x1620118590b26,0x15e0118590b25,0x15a0118590a25,0x1530112580a24,0x1500112580a23,0x149010c570a22,0x145010c570a21,0x13a0106560920,0x13e0106560a20,0x1360100550a1f,0x130010055091e,0x11d00f453091b,0x10700e7510818,0xff00e0500817,0xfc00e0500816,0xf300d94f0815]
  | 78 => #[0x310213,0x2f0115,0x2e0117,0x2d0118,0x2d0119,0x2c011a,0x2c001a,0x2b011b,0x2b011c,0x2a001c,0x2a001d,0x2a001e,0x29001f,0x290020,0x280021,0x280022,0x270023,0x270024,0x260025,0x260026,0x260027,0x250027,0x250028,0x250029,0x24002a,0x24002b,0x24002c,0x24002d,0x23002e,0x23002f,0x230030,0x230031,0x230032,0x230033,0x230034,0x230035,0x230036,0x230037,0x240037,0x240038,0x240039,0x25003b,0x2a013e,0x2100012b013e,0x2f00022b013f,0x4000032c013f,0x4d00052d013f,0x8c00142d023f,0x9300152e023f,0x9a00162f023f,0xa1001830023f,0xc8002731033f,0xa7001831023f,0xcd002832033f,0xd2002833033f,0xd4002934033e,0xf0003835043e,0xf5003836043e,0xf6003837043d,0xfa003938043d,0xfe003939043d,0xfb003939043c,0x10d004739053c,0x11100473a053c]
  | 79 => #[0x11500483b053c,0x11100483b053b,0x11600483c053b,0x12400553c063b,0x12000553c063a,0x12400563d063a,0x12800563e063a,0x12400563e0639,0x12900563f0639,0x12500563f0638,0x1290056400638,0x1250056400637,0x1300063400737,0x1300063410736,0x1300063420735,0x12b0063420734,0x12f0063430734,0x1380071430834,0x1340071430833,0x12b0063430733,0x1380071440833,0x1330071440832,0x12f0071440831,0x133007d450831,0x12f007d450830,0x12b007d45082f,0x135008946092f,0x131008946092e,0x12d008946092d,0x12c009447092c,0x128009447092b,0x12d0094470a2b,0x1290094470a2a,0x124009447092a,0x128009e480a29,0x124009e480a28,0x11f009e480a27,0x11b009e480a26,0x116009e480a25,0x11a009e480b25,0x11a00a8490b24,0x11600a8490b23,0x11100a8490b22,0x10d00a8490b21,0x10800a8490b20,0x10300a8490b1f,0x10200a8490c1e,0xfd00a8490c1d,0xf900a8490c1c,0xef00a3480c1b,0xea00a3480c1a,0xe500a3480c19,0xe700ad480d19,0xe300ad480d18,0xdc00a3480c17,0xde00ac480d17,0xd900ac480d16,0xd500ab480d15,0xcf00a7470d15,0xca00a6470d14,0xc500a5470d13,0xc100a3470d12,0xc200a8470e12,0xb600a0460e11]
  | 80 => #[0xb2009e460e10,0xad009b460e0f,0xa80099460e0e,0x9c008f450e0d,0x97008c450e0c,0x930089450e0b,0x85007d440e0a,0x86007e440f0a,0x81007b440f09,0x690066430f06,0x380038410f02,0x3d1002,0x3b1105,0x391108,0x38110a,0x37120b,0x35120e,0x34120f,0x321212,0x311313,0x301314,0x2f1316,0x2e1317,0x2d1417,0x2d1418,0x2c1419,0x2b141a,0x2b141b,0x29141c,0x29141d,0x28141e,0x28141f,0x27151f,0x261520,0x251521,0x251522,0x241523,0x231524,0x221525,0x10400b0111d3f,0x10900b6111e3f,0x10f00bb121e3f,0x10a00b8131e3e,0x11000bd141e3e,0x11400c3141f3e,0x10f00c0151f3d,0x11500c5161f3d,0x10a00be161f3c,0x11000c3171f3c,0x11a00cc18203c,0x10f00c518203b,0x11500ca19203b,0x11000c81a203a,0x10b00c51b2039,0x11100ca1c2039,0x11500cf1c2139,0x10a00c71c2138,0x11000cc1d2138,0x10500c51d2137,0x10b00ca1e2137,0x11100cf1f2137,0x10700c81f2136,0x10d00cd202136,0x10200c5202135]
  | 81 => #[0x10800cb212135,0x10100c7212234,0x10700cd222234,0x10300ca232233,0xff00c8242232,0xf400c0242231,0xfb00c6252231,0xf700c4262230,0xef00c026232f,0xf600c527232f,0xfc00cb28232f,0xf200c328232e,0xee00c129232d,0xea00bf2a232c,0xe700be2b232b,0xe300bc2c232a,0xe600bf2c242a,0xdb00b72c2429,0xe200bd2d2429,0xd800b52d2428,0xdf00bb2e2428,0xd500b32e2427,0xd200b22f2426,0xc800a92f2425,0xcf00b0302425,0xc500a8302424,0xcc00af312424,0xc200a6312423,0xc400a9312523,0xc200a8322522,0xb5009c322421,0xbf00a6332521,0xb5009e332520,0xbd00a5342520,0xb3009d34251f,0xb1009c35251e,0xa7009335251d,0x9c008a35251c,0xa5009336251c,0x9a008936251b,0x99008937251a,0x9b008b37261a,0x900081372619,0x8f0082382618,0x840078382617,0x8f0082392617,0x840078392616,0x79006e392615,0x85007a3a2615,0x7a00703a2614,0x6e00653a2613,0x7000673b2612,0x7100693b2712,0x65005e3b2711,0x6800613c2710,0x5c00563c270f,0x4f004a3c270e,0x54004f3d270d,0x4700433d270c,0x3900353d270b,0x3500323e2809,0x2300213e2808,0x2200203e2708,0x1200113f2805]
  | 82 => #[0x3f2804,0x3f2901,0x3f2902,0x3f2903,0x3f2904,0x1200113f2905,0x2700253f2906,0x3500333f2907,0x4200403f2a08,0x4300413e290a,0x4400413e2a0a,0x50004d3e2a0b,0x5c00583e2a0c,0x6600623e2a0d,0x70006b3e2a0e,0x62005d3d2a0e,0x6d00673d2a0f,0x7800713d2a10,0x81007a3d2a11,0x8000783c2a12,0x8100793c2b12,0x8b00823c2b13,0x95008b3c2b14,0x95008a3b2b15,0x9e00933b2b16,0xa8009c3b2b17,0x9f00933a2b17,0xa9009c3a2b18,0xb200a43a2b19,0xa9009c392b19,0xb300a4392b1a,0xb500a5382b1b,0xbe00ad382b1c,0xc000af382c1c,0xc900b7382c1d,0xcb00b8372c1e,0xd400c0372c1f,0xcd00b9362c1f,0xd700c1362c20,0xd900c3352c21,0xe300cb352c22,0xdc00c4342c22,0xe500cc342c23,0xe800ce332c24,0xf200d6332c25,0xeb00d0322c25,0xed00d2322d25,0xf700da322d26,0xfa00dc312d27,0x10300e3312d28,0xfd00de302d28,0x10700e5302d29,0x10100e02f2d29,0x10b00e82f2d2a,0x10e00ea2e2d2b,0x11200ec2d2d2c,0x11600ef2c2d2d,0x12200f92c2e2e,0x11c00f42b2e2e,0x12600fb2b2e2f,0x12100f62a2e2f,0x12500f9292e30,0x12f0100292e31,0x12900fc282e31]
  | 83 => #[0x1330103282e32,0x12e00fe272e32,0x1380106272e33,0x1320101262e33,0x1370104252e34,0x1390107252f34,0x13e010a242f35,0x1390105232f35,0x143010d232f36,0x13e0108222f36,0x1480110222f37,0x143010b212f37,0x14d0113212f38,0x148010e202f38,0x14e01121f2f39,0x149010d1e2f39,0x15301151e2f3a,0x15501181e303a,0x15101141d303a,0x15601171c303b,0x15101131b303b,0x15c011a1b303c,0x15701161a303c,0x152011219303c,0x15d011919303d,0x158011518303d,0x15a011918313d,0x160011c17313e,0x15e011917303e,0x15c011816313e,0x157011415313e,0x162011c15313f,0x15d011714313f,0x158011313313f,0x156011212323f,0x152010e11323f,0x146010611323e,0x141010110323e,0x144010510333e,0x13900fc10333d,0x13e010011333d,0x13200f711333c,0x20001313713,0x323712,0x34370f,0x37370b,0x38380a,0x3a3807,0x400040413803,0x5e005d423905,0x710070433806,0x770076433907,0x8e008c443909,0xa400a145390b,0xb800b446390d,0xbe00ba46390e,0xcb00c647390f,0xd200cc473910,0xd800d2473911,0xde00d8483911,0xe500de483912,0xeb00e4483913,0xf700ef493914,0xfe00f4493915]
  | 84 => #[0x10400fa493916,0x10b0100493917,0x116010a4a3918,0x11d01104a3919,0x12401164a3a1a,0x12b011c4a3a1b,0x12a011b4a391b,0x13601264b3a1c,0x13c012b4b3a1d,0x14301314b3a1e,0x14a01374b3a1f,0x151013c4b3a20,0x15701424b3a21,0x15e01474b3a22,0x165014d4b3a23,0x16c01524b3a24,0x17301574b3a25,0x17a015d4b3a26,0x18101624b3a27,0x18801684b3a28,0x18f016d4b3a29,0x19601724b3a2a,0x19d01774b3a2b,0x19901744a3a2b,0x1a001794a3a2c,0x1a8017f4a3a2d,0x1af01844a3a2e,0x1b601894a3a2f,0x1b30186493a2f,0x1bb018d493b30,0x1c10190493a31,0x1c20192493b31,0x1c70194483b32,0x1ce0199483b33,0x1d2019c473b34,0x1da01a1473b35,0x1d7019e463b35,0x1de01a3463b36,0x1e301a5453b37,0x1eb01aa453b38,0x1e801a8443b38,0x1ec01aa433b39,0x1f101ad423b3a,0x1ee01aa413b3a,0x1f601af413b3b,0x1f301ad403b3b,0x1fb01b2403b3c,0x1f801af3f3b3c,0x1f501ac3e3b3c,0x1fd01b13e3b3d,0x1fa01af3d3b3d,0x1fe01b13c3b3e,0x1fb01ae3b3b3e,0x1f801ab3a3b3e,0x1fa01ae3a3c3e,0x1f201a6353c3f,0x1ef01a3343c3f,0x1ec01a0333c3f,0x1e8019d323c3f,0x1e5019b313c3f,0x1e20198303c3f,0x1d90192303c3e,0x1d6018f2f3c3e,0x1d2018c2e3c3e]
  | 85 => #[0x1ca01862e3c3d,0x1c601832d3c3d,0x1c301802c3c3d,0x1b601762b3c3c,0x1a9016d2a3c3b,0x1a60169293c3b,0x19d0163293c3a,0x193015c293c39,0x18f0158283c39,0x1860151283c38,0x17d014a283c37,0x1780146273c37,0x14d0123263c33,0x1390113263c31,0x1240101263c2f,0x10f00ef263c2d,0xdc00c3273c28,0xbd00a8283c25,0x9c008a293c22,0x7000622b3c1e,0x170010323c11,0x30002343c0e,0x3a3c05,0x127011c503b16,0x18a0172573b22,0x1a30186593b25,0x1bc01995b3b28,0x1cc01a55c3b2a,0x1d501ac5d3b2b,0x1db01b05d3b2c,0x1e401b75e3b2d,0x1eb01bb5e3b2e,0x1f401c15f3b2f,0x1fa01c55f3b30,0x1fd01c7603b30,0x20301cb603b31,0x20a01cf603b32,0x20d01d1613b32,0x21301d5613b33,0x21901d9613b34,0x21801d6613a34,0x22001dc613b35,0x21f01da613a35,0x22101dc623a35,0x22801df623a36,0x22e01e3623a37,0x23501e6623a38,0x23b01e9623a39,0x24201ec623a3a,0x24801ef623a3b,0x24f01f2623a3c,0x24d01f0613a3c,0x25301f3613a3d,0x25a01f6613a3e,0x25801f5603a3e,0x25601f160393e,0x25401f05f393e,0x25401ee5c393f,0x25201ec5b393f,0x24f01eb5a393f,0x24d01e959393f,0x24601e659393e,0x24401e458393e,0x24101e357393e]
  | 86 => #[0x24001e057383e,0x23f01e156393e,0x23d01de56383e,0x23601db56383d,0x23401d955383d,0x23201d754383d,0x22801d253383c,0x22601d052383c,0x21f01cc52383b,0x21c01ca51383b,0x21a01c850383b,0x21201c450383a,0x21001c24f383a,0x20901be4f3839,0x20601bc4e3839,0x1fc01b64d3838,0x1fb01b34d3738,0x1fa01b44c3838,0x1f201af4c3837,0x1f101ad4c3737,0x1e701a64b3736,0x1e401a44a3736,0x1dd019f4a3735,0x1d30198493734,0x1d00196483734,0x1c90191483733,0x1be018a473732,0x1b40182463731,0x1ad017d463730,0x1aa017a453730,0x1a2017545372f,0x198016c44372e,0x190016744372d,0x18d016443372d,0x18c016243362d,0x184015d43362c,0x181015942362c,0x179015442362b,0x172014e42362a,0x1670145413629,0x15f013f413628,0x1540136403627,0x14c012f403626,0x14001253f3625,0x138011f3f3624,0x13001183f3623,0x12801123f3622,0x123010d3e3622,0x11b01063e3621,0x11300ff3e3620,0x11200fe3e3520,0x10a00f73e351f,0xfd00eb3d351e,0xf400e43d351d,0xec00dc3d351c,0xe400d53d351b,0xdb00ce3d351a,0xcb00bf3c3519,0xc200b73c3518,0xb900af3c3517,0xb000a63c3516,0xa7009e3c3515,0x9d00953c3514,0x93008c3c3513]
  | 87 => #[0x92008b3c3413,0x8900823c3512,0x7d00773c3411,0x72006d3c3410,0x6600623c340f,0x5a00553c340e,0x4c00483c340d,0x3c00383c340c,0x2700243c340b,0x4200403d340b,0x32002f3d340a,0x1a00183d3409,0x3d3408,0x3d3407,0x3d3406,0x3d3306,0x3e3302]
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
  k < 5585 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5568 : ∀ i : Fin 17, validPacked (5568+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5585) : validPacked i := by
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
  have hh := validCert_5568 ⟨i-5568,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,36,1280,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x180017001700160016001500140013001200110010000f000e000d000d000c,0x240024002300230022002100210020001f001f001e001d001c001b001a0019,0x310030002f002e002d002c002c002b002a0029002800270027002600260025,0x3e003e003d003c003b003a0039003800370036003500340033003300330032,0x470046004500450044004400440043004300420042004200410040003f003f,0x52005100500050004f004e004e004d004c004c004b004b004a004900480048,0x5a005a00590058005800580058005700560056005600550055005400530052,0x5d005d005d005d005d005d005d005d005c005b005b005b005b005b005a005a,0x600060005f005f005f005f005f005f005f005f005f005f005f005f005e005e,0x65006400640063006300630063006300630062006100610061006100600060,0x6b006b006b006a006a006a006a006900690069006900680067006700660065,0x750075007500740074007300720071007100700070006f006e006d006c006c,0x80007f007e007d007c007b007a007900790078007800770077007700760076,0x89008900880088008700870086008500840083008300820082008100810080,0x94009300930092009200910090008f008e008d008d008c008c008b008b008a,0xa300a300a200a100a0009f009e009d009c009b009a00990098009700960095,0xb000b000af00ae00ae00ad00ad00ac00ab00aa00a900a800a700a600a500a4,0xbd00bc00bb00bb00ba00b900b900b800b700b600b600b500b400b300b200b1,0xc900c800c700c600c600c500c400c400c300c200c200c100c000bf00be00bd,0xd600d500d400d400d300d200d100d000d000cf00ce00cd00cc00cb00cb00ca,0xe000df00df00de00de00dd00dc00db00da00da00d900d900d800d700d700d6,0xea00ea00e900e900e800e800e700e600e500e500e400e400e300e200e100e1,0xf500f500f400f300f300f200f100f000f000ef00ee00ee00ed00ec00eb00eb,0xfc00fc00fc00fc00fb00fb00fb00fa00fa00f900f800f800f700f600f600f6,0x105010501040103010201020101010101000100010000ff00ff00fe00fd00fd,0x10d010d010d010c010c010b010a010a01090109010901080108010701060106,0x112011201120112011101110111011001100110010f010f010f010e010e010e,0x119011901190118011601170116011601150115011501150114011401130113,0x11e011e011d011d011d011d011c011c011c011c011b011b011b011b011b011a,0x1250125012401230123012301220122012101210121012001200120011f011e,0x12e012d012d012c012b012b012b012a012a0129012801270127012701260126,0x13901380137013601360135013501340133013301330132013101310130012f,0x1450144014301420142014101410140013f013e013d013d013c013b013b013a,0x1530153015201510150014f014f014e014d014c014b014a0149014801470146,0x163016201610160015f015e015d015c015b015a015901580157015601550154,0x16f016f016e016d016c016b016b016b016a0169016901680167016601650164,0x17f017e017d017c017b017a0179017801770176017501740173017201710170,0x18e018d018c018b018a01890188018701860185018401840183018201810180,0x198019701960196019501940194019301930192019101910190018f018f018e,0x1a401a301a301a201a201a101a0019f019f019e019d019c019c019b019a0199,0x1ae01ad01ac01ab01ab01aa01aa01a901a901a801a701a601a601a501a501a5,0x1b601b601b501b501b501b401b301b301b201b201b201b101b101b001b001af,0x1be01be01be01be01bd01bd01bd01bc01bb01bb01bb01ba01b801b901b801b7,0x1c501c401c401c401c301c301c301c301c201c101c101c101c001c001c001bf,0x1cb01ca01ca01ca01c901c901c901c801c801c801c701c701c701c601c601c6,0x1d001d001d001cf01cf01cf01ce01ce01cd01cd01cd01cc01cc01cc01cb01cb,0x1d801d701d701d701d601d501d401d401d301d301d301d201d201d201d101d1,0x1e501e401e301e201e101e001df01de01dd01dd01dc01db01db01da01d901d9,0x1f001ef01ee01ed01ec01ec01eb01ea01ea01e901e801e801e701e701e701e6,0x1fa01fa01f901f901f801f801f701f701f601f501f401f401f301f301f201f1,0x2040204020302030202020102010200020001ff01fe01fd01fc01fc01fc01fb,0x20f020f020e020e020d020c020b020a02090209020802080207020602060205,0x21d021c021b021a021902190218021702170216021502140213021202110210,0x2290229022902280227022702260225022502240223022202210220021f021e,0x237023602350234023302330232023202310230022f022e022d022c022b022a,0x246024502440243024202410240023f023e023d023c023b023a023902390238,0x2540253025202510250024f024e024e024d024c024b024a0249024802470247,0x26102600260025f025e025e025d025c025b025a025902590258025702560255,0x26b026a02690269026802670267026602660265026502640264026302620261,0x2760275027502750274027402730272027102700270026f026e026d026d026c,0x2800280027f027e027d027d027d027c027b027b027b027a0279027802770277,0x286028602860286028602850284028302830283028202820282028102810280,0x289028902870287028702870287028702870287028802870287028602860286,0x28b028b028b028a028a028a0289028902890289028902890289028902890289,0x2930292029202920292029102900290028f028f028e028d028c028c028c028c,0x29d029c029b029a029902980297029702970296029602960295029502940293,0x2a602a602a602a502a402a302a202a102a102a0029f029f029e029e029e029d,0x2b102b002b002af02af02ae02ae02ad02ac02ab02aa02a902a802a802a702a7,0x2bd02bc02bb02ba02b902b802b702b702b602b602b502b502b402b302b202b1,0x2c902c902c802c702c602c502c402c302c202c102c102c002bf02be02be02bd,0x2d602d502d402d302d202d102d002cf02cf00ca02ce02cd02cc02cb02cb02ca,0x2e402e302e202e102e002e002df02de02dd02dc02db02db02da02d902d802d7,0x2ed02ec02eb02ea02e902e802e802e702e702e600b300b302e500b600b600b6,0x2fa02f902f902f802f702f602f502f402f302f202f102f102f002ef02ef02ee,0x3060305030503040303030203010301030002ff02fe02fd02fc02fc02fb02fb,0x311031003100310030f030e030e030d030d030c030b030a0309030803070307,0x31e031d031c031b031a03190318031803170317031603150314031303120312,0x32803270326032603250325032503240324032303230323032203210320031f,0x33403330332033103300330032f032f032e032d032d032c032b032a032a0329,0x33e033d033c033c033b033a033a033903390338033803370336033603350334,0x3440344034303430342034203420342034103410341034003400340033f033f,0x349034803470347034703470346034603460346034603450345034503450345,0x34e034d034c034c034c034c034c034b034b034b034a034a034a034a034a0349,0x3530352035203520351035003500350034f034f034f034f034e034e034e034e,0x35c035c035c035b035a03590359035803570357035703560355035503540353,0x3670366036603650364036303630362036203610360035f035f035e035d035d,0x3730372037103700370036f036f036e036e036d036c036b036a036903690368,0x37f037e037e037d037c037b037a037903790378037803770376037503740374,0x38e038d038c038b038a03890388038703860385038403830382038203810380,0x39b039a039a039903980397039703960395039403930392039103900390038f,0x3a403a303a303a203a103a000020001000000000000039f039f039e039d039c,0x3b203b103b103b003af03ae03ad03ac03ab03ab03aa03a903a803a703a603a5,0x3bd03bc03bc03bb03bb03ba03b903b803b703b603b603b503b403b403b303b3,0x3c903c803c803c703c603c603c503c403c303c203c103c003c003bf03be03be,0x3d203d103d103d103d003cf03cf03cf03ce03cd03cd03cc03cb03ca03ca03c9,0x3da03da03d903d903d903d803d803d703d703d603d603d603d503d303d403d3,0x3e303e203e203e203e103e003e003e003df03de03dd03dd03dd03dc03db03db,0x3ec03eb03eb03ea03ea03ea03e903e903e903e803e703e703e703e603e503e4,0x3f303f203f203f203f103f103f103f003f003f003ef03ef03ee03ed03ed03ed,0x3fa03f903f903f903f803f803f703f603f603f503f503f503f403f403f403f3,0x4000400040003ff03ff03ff03fe03fe03fe03fd03fd03fc03fb03fb03fa03fa,0x408040804070406040604060405040504040403040304030402040104010401,0x412041104110410040f040e040e040d040d040c040b040b040a040a04090409,0x41a041a041a0419041804180418041704170416041604150415041504140413,0x423042304230422042104210420041f041e041e041d041d041c041c041b041b,0x42d042c042c042b042a042a0429042904280427042704260426042504250424,0x438043704370436043504350434043304330432043204310430042f042e042d,0x4430442044204410440043f043f043e043d043d043c043b043b043a043a0439,0x44f044e044e044d044c044c044b044a04490448044704460445044504440443,0x45b045a04590458045704560456045504540453045304520452045104500450,0x46804670467046604660465046404630462046104610460045f045e045d045c,0x4750474047404730472047104710470046f046e046d046c046b046a046a0469,0x480047f047e047d047d047c047c047b047b047a047904790478047804770476,0x489048804870487048704860486048504850484048404830482048104810480,0x49204910490048f048f048e048e048e048d048c048c048b048b048a048a048a,0x499049804980498049804970497049704970496049604950495049404940493,0x49c049c049c049c049b049b049b049a049a049a049a049a049a049904990499,0x4a004a004a0049f049f049f049f049f049e049e049e049e049e049d049c049c,0x4a704a604a604a604a504a504a504a404a204a304a204a104a104a104a104a0,0x4ac04ac04ac04ab04ab04aa04aa04aa04a904a904a904a804a804a804a704a7,0x4b504b404b304b304b204b204b104b104b004b004b004af04af04ae04ae04ad,0x4bc04bb04bb04ba04b904b904b903da03da04b804b804b804b704b704b604b5,0x4c804c704c604c504c404c304c204c104c104c004c004c004bf04bf04be04bd,0x4d304d204d204d104d004cf04cf04ce04cd04cd04cd04cc04cb04cb04ca04c9,0x4de04dd04dd04dc04db04da04d904d904d804d704d704d604d504d504d404d4,0x4ea04e904e904e804e704e604e604e504e404e404e304e204e104e004e004df,0x4f404f404f304f204f204f104f004ef04ee04ed04ec04ec04eb04ea]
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

def localPhase1 : Phase := ⟨182,37,1280,64⟩
def refs1 : Array ℕ := #[0xc000b000a000a000800070007000604f50004000400030002000200010000,0x4fb04fa001704f904f900150014001404f80011001104f7000e000d000d04f6,0x5060506050505050504050305030020050205020501050004ff04fe04fd04fc,0x5120031051105110510050f050e050d050c050b050a05090509050805080507,0x51e051d051c051b051a0519003b051800380517051705160515051405140513,0x48052905280527052605250525052405230522052105210520051f051f0040,0x530052f052e052e0050052d052d052d052c052c052c004c052b004a052a052a,0x533005a00590059005900590058005805320532005600560056053100540530,0x5e005e005e005e005e005d005d005d005d053405340534005b005b05330533,0x600060005f005f005f005f005f005f005f005f005f005f005f005f005e005e,0x65006500650063006300630063006300630062006100610061006100600060,0x537006b006b05360536006a006a053505350069006900680068006700660065,0x53b053b0075053a053a007300730539007100710071006f006f0538006c006c,0x54205410540007d007d007b007b053f0079053e053e053d053d0077053c053c,0x54a008905490549054805480547054600850545008305440544054305430542,0x554055300930552009205510550054f054e054d054d054c054c054b054b008a,0x55a00a300a200a200a00559009e05580557009c055600990099009700970555,0xb000b000af00ae00ae055e00ad00ac055d00aa00a9055c00a700a7055b00a4,0xbd056000bb00bb00ba00b900b900b800b700b600b600b500b400b300b2055f,0x2cf02d0056500c600c600c500c40564056300c200c200c10562056100be00bd,0x56f056e056d056d056c056b056a05690569056800cd00cd00cc056705670566,0x57805770577057605760575057505740573057305720572057105700570056f,0x58305820581058105800580057f057f057e057e057d057c057b057a05790579,0x58e058e058d058d058c058b058a058905890588058705870586058505840584,0x596059505950595059405930593059205920591059005900590058f058f058f,0x5a00107059f059f059e059e059e059d059c059b059b059b059a059905980597,0x5a6010f010f010f010e05a505a405a305a305a205a205a2010a05a105a105a0,0x5aa05a905a905a905a90113011301130112011205a805a705a705a705a605a6,0x5b205b205b205b105b005af05ae05ae05ae05ad05ad05ad05ac05ab05aa05aa,0x5b805b805b705b705b705b705b605b605b605b505b405b405b405b405b405b3,0x5c005c005bf05be05be05be05bd05bd05bc05bc05bc05bb05bb05ba05b905b8,0x12d012d05c905c805c705c705c705c605c505c405c305c205c205c205c105c1,0x13905d205d1013605d005cf05cf013405ce05ce05ce05cd05cc05cc05cb05ca,0x144014401430142014205d605d6014005d5013e013d05d4013c013b05d30139,0x15301530151015105d8014f014f014e014d014c014b01490149014805d70146,0x163016201610160015f05d9015d015c015b015a015901580157015601550154,0x16f016f016e016d016c016b016b016b016a0169016901680167016601650164,0x17f017e017d017c017b017a0179017801770176017501740173017201710170,0x5db018d018c018b018a018901880186018605da018401840183018201810180,0x197019705e005e0019505df05df019305de0192019105dd019005dc05dc018e,0x5e705e605e605e505e505e401a005e305e3019d019d05e205e2019b019a05e1,0x5f005ef05ee05ee05ee05ed05ed05ec05ec05eb05ea05e905e905e805e805e8,0x5f805f805f705f705f705f605f505f505f405f405f405f305f305f205f205f1,0x60106000600060005ff05ff05ff05fe05fd05fd05fd05fc05fb05fa05f905f8,0x1c8060506050605060506040604060406040603060306030603060206020601,0x1cd01cd01cd01cc01cc01cb01cb01cb01ca01ca01ca01c901c901c901c801c8,0x60b060b060a060a060a0609060901d006080608060706070607060606060606,0x613061206110611061106100610060f060f060f01d5060e060e060d060d060c,0x61c061a061b061a061906180618061706170616061506150615061406140613,0x627062606250624062306230622062106210620061f061f061e061d061d061c,0x632063106300630062f062f062e062e062d062d062c062c062b062a06290628,0x63c063c063b063b063a06390639063806380637063606350634063406340633,0x648064806470647064606450644064306420642064106410640063f063e063d,0x64f064e021b021a0219064d064c021702170216064b064a0649021102110210,0x229022902290228022702270650022502250223022302220221021f021f021e,0x237065302350234023302330652023206510230022f022e022d016e022b022a,0x656024502450243065502410240023f023f023d023c023c023a023902390654,0x2550253065b0251065a024f024f024e0659024c024c024a0658024806570247,0x66206610661025f0660025e065f025c065e025a065d0259065c025702570255,0x26b026a02690269026802670267026602660666026506650264066406630662,0x2760275027502750274027402730272027102700270026f026e026d026d026c,0x2800280027f027e027d027d027d027c027b027b027b027a0279027802770277,0x286028602860286028602850284028302830283028202820282028102810280,0x289028902870287028702870287028702870287028802870287028602860286,0x28d028c028c06680668028a0667066706670667066706670667028902890289,0x294066d066c066c066c0292066b066b066b0290066a0669028d028d028d028d,0x674067406730672029a0671067102980298067006700670066f066f066e0294,0x680067f067f067e067d067d067c067b067a067a067906780677067606760675,0x68c068b068b068a06890688068706860686068506840683068302a906820681,0x69a069906980697069606960695069506940693069206910690068f068e068d,0x6a402c902c906a306a206a106a0069f069e069e02c2069d069c069b069b069a,0x2d602d502d506ab02d202d206aa06a902cf056606a802cd06a706a606a606a5,0x2e402e302e202e106af02e002df02de02dd02dd06ae02db02da02d906ad06ac,0x2ed02ec02eb02ea02e902e802e802e702e702e600b300b302e500b600b600b6,0x6b806b706b706b606b502f602f502f402f406b406b306b306b206b106b106b0,0x6c406c306c206c106c006c006bf06bf06be06bd06bc06bb06ba06ba06b902fb,0x6d106d006cf06cf06ce06cd06cd06cc06cb06ca06c906c806c706c606c506c5,0x6dd06dc06db06db06da06d906d806d806d706d706d606d606d506d406d306d2,0x6e806e706e606e606e506e506e406e306e306e206e206e106e006de06df06de,0x6f206f106f006ef06ef06ef06ee06ee06ed06ec06ec06eb06ea06e906e906e8,0x6fa06f906f806f806f706f606f506f506f5033a033a06f406f306f3033706f2,0x346034606fd06fd06fd06fd06fd034306fc06fc06fb06fb06fb034103410341,0x700070006ff06ff06ff06fe06fe06fe06fe0347034703470347034703460346,0x704070307020702070207020702070107010701070107010701034b034b0700,0x708070707070707035003500350070607050705070507050704070407040704,0x35c035c035c035b035a03590359035803570357035703550355035503540708,0x3670366036603650364036303630362036203610360035f035f035e035d035d,0x3730372037103700370036f036f036e036e036d036c036b036a036903690368,0x37f037e037e037d037c037b037a037903790378037803770376037503740374,0x70c038d070b038b070a03890709038703860385038503830382038203810380,0x39b039a039a039903980397039703960395039403930392039203900390038f,0x3a403a303a303a203a103a000020001000000000000039f039f039e039d039c,0x71003b103b1070f03af03ae070e03ac03ab070d03aa03a903a803a703a603a5,0x7170716071603bb0715071403b803b807130712071203b50711071103b303b3,0x72107200720071f071e071e03c4071d071c071b071a0719071903bf03be0718,0x729072807280728072707260726072607250724072407230723072207220721,0x7310731073007300730072f072f072e072e072d072d072d072c072a072b072a,0x73a073907380738073807370736073607350735073407340734073307330732,0x74207410741074107410740073f073f073e073e073d073c073c073c073b073a,0x74703f503f503f5074607460745074507450744074407440743074307420742,0x74a03fc03fc03fb03fb03fb074903fa03fa0748074803f703f703f707470747,0x74f074f0402074e074e074d074d074d074c074c074c074b074b074a074a074a,0x7560755075507540754075307530753075207520752075107500750074f074f,0x75e075d075d075c075c075b075b075a075a0759075907580757075707570757,0x76607660766076507640764076407630763076207620761076107610760075f,0x76e076e076e076d076c076c076b076b076a076a076907690768076807670767,0x779042c0778077707760776042907750774077307730772077107700770076f,0x438077e077e0436077d077d0434077c077c04320432077b042f042f077a0779,0x7840442044204410440043f043f0783043d07820781043b0780043a043a077f,0x44f0786044e044d044c044c044b044a04490448044704460445044507850443,0x45b045a04590458045704560456078804540453045307870452045104500450,0x46804670467046604660465046404630462046104610460045f045e045d045c,0x4750474047404730472078904710470046f046e046d046c046b046a046a0469,0x480047e047e047d078b047c047c047b047b078a047904790478047804770476,0x48804880487078e078e04860486078d078d04840484048204820481078c0480,0x4900793049007920792048d048d048d048d0791079107900790048a048a078f,0x79a079907990799079907980798079807980797079707960796079507950794,0x79e079d079d079d079d079d079d079c079c079b079b079b079b079a079a079a,0x4a204a204a104a104a104a104a004a004a004a004a0049f049f049f079e079e,0x7a307a207a207a207a204a704a707a1079f07a0079f04a404a404a404a204a2,0x7aa07a907a907a807a807a807a707a707a607a507a507a507a407a407a307a3,0x7b307b207b107b107b007b007af07af07ae07ad07ad07ac07ac07ac07ab07aa,0x7b907b807b807b707b607b607300731073103dc03dc03dc07b507b507b407b3,0x7c307c207c107c107c007bf07bf07be07be07bd07bd07bc07bb07bb07ba07ba,0x7d007cf07ce07cd07cd07cc07cb07ca07c907c907c807c707c607c607c507c4,0x7dc07db07db07da07d907d807d707d707d607d507d507d407d307d207d107d1,0x4ea04e904e904e807e004e604e604e507df04e404e304e204e207de07de07dd,0x4f404f404f304f207e207e104f004ef04ee04ed04ec04ec04eb04ea]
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

def localPhase2 : Phase := ⟨146,73,1344,64⟩
def refs2 : Array ℕ := #[0x7f007ef07ee07ed07ec07eb07ea07e907e807e707e707e607e507e507e407e3,0x7fe07fd07fc07fb07fb07fa07f907f807f707f607f507f407f307f207f107f0,0x8090808080708070806080508050804080308030802080208010800080007ff,0x8140814081308120811081008100810080f080e080d080c080c080b080b080a,0x81e081e081d081d081c081b081b081a081a0819081908180817081708160815,0x82a0829082908280827082708260825082408230823082208210820081f081f,0x8310830082f082f082f082e082e082e082d082d082d082c082b082b082a082a,0x839083908380837083708370837083608350835083508340834083308320831,0x83b083b083b083b083b083b083b083b083b083a083a083a083a083a08390839,0x83e083d083c083c083c083c083c083c083c083c083c083c083c083c083b083b,0x84308430842084108400840084008400840083f083f083f083d083f083f083e,0x84b084a084a0849084708480847084608450845084508440844084408440843,0x85408530853085208510850084f084e084e084e084e084d084d084c084c084c,0x860085f085f085e085d085c085c085b085b085a085908580857085708560855,0x86b086b086a0869086808680867086608660865086508640864086308620861,0x8780877087608750874087308730872087108700870086f086f086e086d086c,0x8860885088408840883088208810880087f087e087d087c087c087b087a0879,0x89308930892089108910890088f088e088d088c088b088a0889088908880887,0x89f089e089d089d089c089b089b089a08990898089808980897089608950894,0x8ab08aa08aa08a908a808a708a608a608a508a408a408a308a208a108a0089f,0x8b608b508b408b408b308b208b208b108b108b008af08af08ae08ad08ad08ac,0x8c208c108c008bf08bf08be08bd08bc08bb08bb08ba08ba08b908b808b708b6,0x8cb08cb08ca08ca08c908c908c808c708c608c608c508c508c408c308c308c3,0x8d608d608d508d408d408d308d208d108d108d008cf08cf08ce08cd08cc08cc,0x8e108e008e008df08dd08de08dd08dc08dc08db08da08da08da08d908d808d7,0x8eb08eb08eb08ea08e908e908e808e808e708e608e508e408e408e308e208e2,0x8f308f308f208f108f108f008f008f008ef08ef08ef08ee08ee08ed08ec08ec,0x8f908f908f908f808f808f808f608f708f708f608f508f508f508f408f408f3,0x900090008ff08fe08fd08fd08fd08fd08fc08fc08fc08fc08fb08fb08fa08f9,0x907090709060906090609060905090409040903090209020902090209010900,0x90e090e090d090c090c090c090b090b090a090a090a09090909090909080907,0x91809180918091709160916091609150915091409130912091209110910090f,0x924092309220921092109200920091f091e091d091d091c091b091b091a0919,0x93109310930092f092e092d092d092c092b092a092909280927092609250924,0x93f093e093d093c093b093a0939093809370937093609350935093409330932,0x94c094c094b094a094909480947094709460945094409430942094109410940,0x959095909580957095609550954095409530952095209510950094f094e094d,0x968096709660965096409630962096209610960095f095e095d095c095b095a,0x9760975097409740973097209710970096f096e096d096d096c096b096a0969,0x9820982098109810980097f097f097e097d097c097b097a0979097809770976,0x98c098b098b098a098a09890989098809870986098609850985098409840983,0x9940994099309930993099209920991099109900990098f098f098e098e098d,0x99a099a09990999099909980998099809970997099709960996099509950995,0x1be01be01be01be01bd01bc01bc01bc01bb01bb01bb01bb01b9099b099b099a,0x99e099d01c4099c099c01c301c301c201c201c101c101c001c001c001c001be,0x9a409a309a309a209a209a209a209a109a109a109a009a009a0099f099f099e,0x9aa09aa09aa09a909a909a909a809a809a709a709a709a609a609a609a509a4,0x9b409b309b209b109b109b009af09af09af09ae09ad09ac09ac09ac09ab09ab,0x9be09bd09bd09bc09bb09bb09ba09b909b909b809b709b609b609b509b409b4,0x9c909c909c809c709c609c609c509c409c409c209c309c209c109c009c009bf,0x9d309d309d209d209d109d109d009cf09ce09cd09cc09cc09cb09cb09ca09ca,0x9de09de09dd09dd09dc09db09db09da09da09d909d909d809d709d609d509d4,0x9ea09ea09e909e909e809e709e609e509e409e309e209e209e109e009e009df,0x9f809f709f609f509f409f409f309f209f109f009f009ef09ee09ed09ec09eb,0xa040a040a040a030a020a020a010a000a0009ff09fe09fd09fc09fb09fa09f9,0xa130a120a110a100a0f0a0f0a0e0a0d0a0c0a0b0a0a0a090a080a070a060a05,0xa220a210a200a1f0a1e0a1d0a1c0a1b0a1a0a190a180a180a170a160a150a14,0xa300a2f0a2e0a2d0a2c0a2b0a2a0a2a0a290a280a270a260a250a240a230a23,0xa3c0a3b0a3a0a390a380a380a370a370a360a360a350a350a340a330a320a31,0xa470a460a450a450a440a430a430a420a420a410a400a3f0a3e0a3d0a3d0a3c,0xa510a500a500a500a4f0a4f0a4e0a4e0a4d0a4c0a4c0a4b0a4a0a490a490a48,0xa5a0a5a0a5a0a590a580a580a580a570a560a560a550a540a530a520a520a52,0xa610a610a600a600a600a5f0a5f0a5e0a5e0a5e0a5d0a5d0a5d0a5c0a5b0a5a,0xa630a630a630a630a630a630a620a620a620a620a620a620a620a610a610a61,0xa660a650a650a640a640a640a640a640a640a640a630a630a630a630a630a63,0xa6d0a6c0a6b0a6b0a6b0a6b0a6a0a6a0a6a0a690a690a680a680a670a660a66,0xa770a770a760a750a750a740a730a720a720a710a700a700a6f0a6e0a6e0a6d,0xa830a830a820a810a800a800a7f0a7e0a7e0a7d0a7c0a7b0a7a0a790a790a78,0xa8d0a8c0a8b0a8a0a8a0a890a890a880a880a870a870a860a860a850a840a84,0xa990a980a970a960a950a940a930a930a920a920a910a910a900a8f0a8e0a8d,0xaa60aa50aa50aa40aa30aa20aa10aa00a9f0a9e0a9e0a9d0a9c0a9b0a9a0a99,0xab40ab30ab20ab10ab00aaf0aae0aad0aad0aac0aab0aaa0aa90aa80aa80aa7,0xac20ac10ac10ac00abf0abf0abe0abd0abc0abb0aba0ab90ab80ab70ab60ab5,0xacd0acc0acc0acb0aca0ac90ac90ac80ac80ac70ac60ac60ac50ac40ac30ac3,0xadb0ada0ad90ad80ad70ad60ad50ad40ad40ad30ad20ad20ad10ad00acf0ace,0xae70ae60ae50ae40ae30ae30ae20ae20ae10ae00ae00adf0ade0ade0add0adc,0xaf40af30af20af10af00aef0aef0aee0aed0aec0aec0aeb0aea0aea0ae90ae8,0xb020b020b010b000aff0afe0afd0afc0afb0afb0afa0af90af80af70af60af5,0xb0d0b0c0b0b0b0a0b090b090b090b080b080b070b070b060b050b040b030b03,0xb190b190b180b170b160b160b150b140b130b120b120b110b100b0f0b0f0b0e,0xb220b210b200b200b1f0b1e0b1e0b1d0b1d0b1d0b1c0b1b0b1a0b1a0b1a0b19,0xb280b280b280b280b270b270b270b270b260b260b260b250b250b250b240b23,0xb2d0b2d0b2d0b2c0b2c0b2c0b2c0b2b0b2b0b2b0b2b0b2b0b2a0b2a0b290b29,0xb330b320b320b320b320b320b320b310b2f0b310b300b2f0b2f0b2e0b2e0b2d,0xb390b380b380b380b360b360b370b360b350b340b340b340b330b330b330b33,0xb420b420b410b400b3f0b3e0b3e0b3d0b3c0b3c0b3c0b3b0b3b0b3b0b3a0b39,0xb4d0b4c0b4c0b4b0b4a0b490b490b480b480b470b460b450b450b440b430b43,0xb590b580b570b560b560b550b550b540b540b530b530b520b510b500b4f0b4e,0xb650b640b640b630b620b610b600b5f0b5f0b5e0b5e0b5d0b5c0b5b0b5a0b5a,0xb730b720b710b700b6f0b6f0b6e0b6d0b6c0b6b0b6a0b690b680b680b670b66,0xb800b7f0b7f0b7e0b7d0b7c0b7c0b7b0b7a0b7a0b790b780b770b760b750b74,0xb8c0b8b0b8b0b8a0b890b880b870b860b850b850b850b840b840b830b820b81,0xb9a0b990b990b980b970b960b960b950b940b930b920b910b900b8f0b8e0b8d,0xba40ba30ba30ba20ba20ba10ba00ba00b9f0b9e0b9e0b9d0b9c0b9c0b9b0b9b,0xbb00baf0baf0bae0bad0bac0bab0bab0baa0ba90ba90ba80ba80ba70ba60ba5,0xbb80bb70bb70bb70bb60bb50bb50bb50bb40bb30bb30bb20bb20bb10bb10bb0,0xbc10bc10bc00bc00bc00bbf0bbe0bbd0bbd0bbc0bbc0bbc0bbb0bba0bba0bb9,0xbcb0bca0bca0bc90bc90bc80bc80bc70bc60bc60bc50bc40bc40bc30bc30bc2,0xbd40bd30bd20bd20bd10bd10bd00bd00bcf0bcf0bce0bcd0bcd0bcd0bcc0bcb,0xbdc0bdb0bdb0bda0bd90bd80bd80bd70bd70bd60bd60bd60bd50bd50bd50bd4,0xbe20be20be20be10be10be10be00be00bdf0bdf0bdf0bde0bde0bde03f80bdd,0xbe80be80be80be70be70be60be60be60be50be50be50be40be40be40be30be3,0xbee0bee0bee0bed0bec0bec0bec0bec0beb0beb0beb0bea0be90be90be90be8,0x75e075e075e075c075c075c075c0bf20bf20bf10bf10bf00bef0bef0bef0bef,0x7660bf40bf4076507640764076407630763076207620761076107610bf3075f,0x76e0bf70bf7076d076c076c076b076b076a076a0769076907680bf60bf50767,0x77907780778077707760bf907750775077407730bf80771077107700770076f,0x438077e077e0436077d077d0434077c077c0bfb0bfb077b042f0bfa077a0779,0x7840442044204410440043f043f0783043d07820781043b0780043a0bfc077f,0x44f044e044e044d044c044c044b044a04490448044704460445044507850443,0x45b045a04590458045704560456045504540453045304520452045104500450,0xc020c010c0004660bff0465046304630bfe04610bfd0460045e045e045d045c,0xc0c0c0b0c0a0c090c080c070c070c060c050c040c04046b046b0c030c030469,0xc180c170c160c150c150c140c140c130c120c110c100c100c0f0c0e0c0d0c0d,0xc210c210c200c200c200c1f0c1f0c1e0c1d0c1c0c1c0c1b0c1a0c190c190c18,0xc290c290c290c280c280c270c270c260c260c250c240c230c230c220c220c22,0xc300c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2c0c2b0c2b0c2b0c2b0c2a0c2a0c2a,0xc340c350c340c340c330c330c330c320c320c320c320c320c320c310c310c31,0xc390c390c390c390c380c380c380c380c370c370c370c370c370c370c360c34,0xc3f0c400c3f0c3e0c3e0c3d0c3d0c3c0c3b0c3b0c3b0c3b0c3a0c3a0c3a0c39,0xc490c480c480c470c460c460c460c450c440c430c430c430c420c420c410c3f,0xc540c530c520c510c4f0c500c4f0c4e0c4d0c4c0c4c0c4b0c4a0c4a0c4a0c49,0xc5c0c5b0c5b0c5a0c590c590c590c580c580c570c560c560c550c550c550c54,0xc690c680c670c670c660c650c650c640c630c620c610c600c5f0c5f0c5e0c5d,0xc740c730c720c710c710c700c700c6f0c6e0c6e0c6e0c6d0c6c0c6c0c6b0c6a,0xc7e0c7d0c7d0c7c0c7b0c7b0c7a0c7a0c790c780c780c770c760c760c750c75,0xc8a0c890c890c880c870c860c860c850c840c840c830c820c820c810c800c7f,0x7e307e30c950c950c940c930c920c910c900c8f0c8e0c8d0c8c0c8c0c8b0c8a]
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

def localPhase3 : Phase := ⟨219,37,1280,64⟩
def refs3 : Array ℕ := #[0x4f6000b000a000a0c9700070007000604f50c96000400030002000200010000,0xc9e04fa04fa0c9d04f90c9c0c9b0c9b04f80c9a0c9a04f70c990c98000d04f6,0xca70ca70ca60ca605040ca50ca50ca40ca305020ca20ca104ff0ca00c9f04fc,0xcb205120cb10cb10cb00caf050f0cae0cad0cac0cab0caa0caa0ca90ca90ca8,0xcbc051e0cbb0cba0cb90cb8051a0cb70cb70cb60cb60cb50cb4051505150cb3,0x52a0cc30cc205280cc1052605260cc005240cbf052205220cbe0cbd0cbd051f,0xcca0cc90cc80cc8052e0cc70cc70cc70cc60cc6052c052c0cc5052b0cc40cc4,0x53305330ccc0ccc0ccc0059005900590ccb0532053205320532053105310cca,0x5e005e005e005e005e005e005e005e005e053405340534053405340ccd0ccd,0x600060005f005f005f005f005f0cce005f005f005f0cce005f005f005e005e,0x65006500650063006300630063006300630062006200610061006100600060,0x53705370537053605360536053605350535053505350068006800680ccf0065,0xcd40cd4053b0cd3053a0cd20cd205390539053900710cd1006f05380cd0006c,0xcdc0cdb0cda0cd90cd90cd80cd8053f053f0cd7053e0cd6053d053d0cd5053c,0xce4054a0ce305490ce20ce20ce10ce005460cdf05450cde05440cdd05430cdc,0xceb05530553055205520cea05500ce9054e0ce8054d0ce7054c0ce60ce60ce5,0x55a055a0cf000a20cef05590cee05580557055705560ced00990cec0cec0555,0xb000b000af00ae00ae055e055e00ac055d0cf300a9055c0cf200a7055b0cf1,0xcf5056000bb00bb0cf400b900b900b802e400b600b600b500b400b300b2055f,0x6a906aa0cfa0cf90cf90cf80564056405630cf70cf70cf60562056100be0cf5,0xd040d030d020d020d010d000cff0cfe0cfe0cfd0cfc0cfc0cfb056705670566,0xd0e0d0d0d0d0d0c0d0c0d0b0d0b0d0a0d090d090d080d080d070d060d050d04,0xd170d170d160d160d150d150d140d140d130d130d120d120d110d100d0f0d0f,0xd230d220d210d210d200d1f0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d190d180d18,0xd2e0d2e0d2e0d2d0d2c0d2c0d2b0d2a0d290d280d270d260d260d250d240d24,0xd370d370d360d350d340d330d330d330d320d320d320d310d310d300d2f0d2f,0x5a805a805a705a705a70d3b0d3a0d3a0d390d3905a405a405a40d380d380d38,0xd3f0d3f0d3e0d3e0d3e05aa05aa05aa05aa05a90d3d0d3d0d3c0d3c0d3c05a8,0xd450d450d450d440d430d420d410d410d410d4105b005b00d400d400d3f0d3f,0xd4a0d4a0d490d490d490d490d480d480d480d480d470d470d470d470d460d45,0xd510d510d500d4f0d4f0d4f0d4e0d4e0d4d0d4d0d4d0d4c0d4c0d4c0d4b0d4a,0x5c905c905c90d590d580d580d5805c50d570d560d550d540d540d540d530d52,0xd6105d205d105d005d005cf0d600d5f05ce0d5e0d5e0d5d05cc0d5c0d5b0d5a,0x14401440d6501420d6405d605d60d6305d5013e05d405d40d6205d305d30d61,0x15301530151015105d8014f014f014e014c014c014b014901490d6705d70d66,0x163016201610160015f015e015d015c015b015a015901580157015601550154,0x16f016f016e016d016c016b016b016b016a0169016901680167016601650164,0x17f017e017d017c017b017a0179017801770176017501740173017201710170,0x5db0d6c0d6b018b0d6a018901880186018605da01840d6901830d6801810180,0xd710d7105e00d700d6f05df05df05de05de0d6e05dd05dd0d6d05dc05dc05db,0xd7c0d7b0d7b0d7a0d7a0d790d780d770d770d760d760d750d750d740d730d72,0xd850d840d830d830d830d820d820d810d810d800d7f0d7e0d7e0d7d0d7d0d7d,0xd8f0d8f0d8e0d8e0d8e0d8d0d8c0d8b0d8a0d890d890d880d880d870d870d86,0xd970d970d960d960d950d950d950d950d940d940d940d930d920d910d900d8f,0x1ca0d9d0d9c0d9c0d9c0d9c0d9b0d9b0d9b0d9a0d990d990d990d990d980d97,0x60806070607060706060606060601cd01cd01cd01cc01cc01cc01cb01cb01cb,0xda30da20da20da20da10da1060b060b0da00d9f0d9f0d9f0d9e0d9e06080608,0xdac0dab0dab0dab0daa0da90da80da80da80da70da70da60da50da50da40da4,0xdb70db60db50db40db30db20db20db10db00db00daf0dae0dae0dad0dac0dac,0xdc20dc10dc00dbf0dbe0dbe0dbd0dbc0dbc0dbb0dba0dba0db90db90db80db7,0xdcc0dcc0dcb0dcb0dca0dca0dc90dc90dc80dc80dc70dc70dc60dc50dc40dc3,0xdd70dd70dd60dd60dd50dd40dd40dd30dd30dd20dd10dd00dcf0dce0dce0dcd,0x648064806470de10de00ddf0dde0ddd0ddc0ddc0ddb0ddb0dda0dd90dd90dd8,0x64f064e021b0de7064d064d064c0de60de60de5064b064a0de40de30de30de2,0x229022902290228022702270650022502250223022302220de9021f021f0de8,0x23706530deb02340dea02330652023206510230022f022f022d016e022b022a,0x6560df102450df006550def02400dee023f0ded023c023c023a0dec0dec0654,0x2550df80df70df6065a0df50df5024f06590df4024c0df306580df206570657,0x6620dfe06610dfd06600660065f0dfc065e0dfb065d065d065c0dfa02570df9,0x26b026a02690269026802670267026602660666026506650264066406630662,0x2760275027502750274027402730272027102700270026f026e026d026d026c,0x2800280027f027e027d027d027d027c027b027b027b027a0279027802770277,0x286028602860286028602850284028302830283028202820282028102810280,0x66706670dff0dff028702870287028702870287028802870287028602860286,0x669028d028d0e010e010e010e000e000e000e000e000e000e00066706670667,0xe060e050e050e05066d066d0e040e040e040e040e030e020e02066906690669,0xe0f06750e0e0e0d0e0d0e0c0e0b0e0b06710e0a0e0a0e090e080e070e060e06,0xe180e170e170e160e150e140e130e120e12067b0e110e110e100e1006770e0f,0xe230e220e220e210e210e200e200e1f0e1e0e1d0e1c0e1b0e1a0e1a0e190e19,0xe300e2f0e2e0e2d0e2c0e2b0e2a0e290e2806940e270e270e260e250e240e23,0xe3906a406a400d200d30e380e370e360e350e35069e0e340e330e320e320e31,0xe430e4202d506ab0e410e410e4006a906a90e3f0e3e0e3d0e3c0e3b06a60e3a,0x2e402e302e202e106af06af0e4502de02dd02dd06ae06ae0e4402d906ad06ac,0xe4b0e4a0e490e480e470e460e4602e702e702e600b300b302e500b600b600b6,0xe520e510e510e5006b50e4f0e4e0e4d0e4d0e4c06b306b306b206b106b106b0,0xe5d0e5c0e5c0e5b0e5a0e5a0e590e590e580e570e560e550e540e540e5306b9,0xe6a0e690e6906d00e680e670e660e650e650e640e630e620e610e600e5f0e5e,0xe750e740e730e730e720e720e710e700e6f0e6e0e6d0e6d0e6c0e6c0e6b0e6b,0xe820e810e800e800e7f0e7f0e7e0e7d0e7c0e7b0e7b0e7a0e790e780e770e76,0xe8c0e8b0e8a0e890e890e890e880e880e870e860e850e850e840e830e830e82,0xe920e920e910e900e900e8f0e8e0e8e0e8e06f606f60e8d0e8d0e8d06f40e8c,0x6fe03470e960e960e960e960e950e950e940e940e930e930e9306fc06fc06fc,0xe980e980e970e970e970e9706ff06ff06ff06ff06ff06fe06fe06fe06fe06fe,0xe9c0e9b0e9a0e9a0e9a0e9a0e9a0e990e990e990e990e990e990e990e990e98,0x708070707070707070607060706070607050e9d0e9d0e9d0e9c0e9c0e9c0e9c,0x35c035c035c035b035a03590359035803570357035703550355035503540708,0x3670366036603650364036303630362036203610360035f035f035e035d035d,0x3730372037103700370036f036f036e036e036d036c036b036a036903690368,0x380037e037e037d037c037b037a037903790378037803770376037503740374,0x70c038d070b038b070a03890709038703870385038503830e9f03820e9e0380,0x39b039a039a039903980397039703960395039403930392039203900390038f,0x3a403a303a303a203a103a000020001000000000000039f039f039e039d039c,0x7100ea10ea1070f03af0ea0070e03ac070d070d03aa03a803a803a703a503a5,0xea90ea80ea8071507150ea70ea60ea607130ea50ea50ea407110ea30ea20ea2,0xeb50eb40eb30eb20eb10eb10eb00eb00eaf0eae0ead0eac0eac0eab07180eaa,0xebe0ebd0ebd0ebd0ebc0ebb0eba0eba0eb90eb80eb80eb70eb70eb60eb60eb5,0xec50ec50ec40ec40ec407b70ec304bc04bc04bd0ec20ec20ec10ebf0ec00ebf,0xecf0ece0ece0ecd0ecd0ecc0ecc0ecb0eca0eca0ec90ec80ec80ec70ec70ec6,0xed70ed60ed60ed50ed50ed50ed40ed40ed40ed40ed30ed30ed30ed20ed10ed0,0x748074803f703f70edb0edb0eda0eda0ed90ed90ed907460ed80ed80ed70ed7,0xedf0edf074b074b074b074b0ede074a03fc0edd0edc0edc0edc0edc07490749,0xee50ee40ee40ee30ee30ee30ee30ee20ee20ee2074e0ee10ee10ee00ee00edf,0xeec0eec0eeb0eea0eea0eea0ee90ee90ee80ee80ee70ee70ee60ee60ee50ee5,0xef40ef30ef30ef20ef20ef10ef00eef0eef0eee0eee0eee0eed0eed0eed0eed,0xefc0efc0efc0efb0efa0efa0efa0ef90ef90ef80ef80ef70ef70ef70ef60ef5,0xbf70f050f050f040f030f030f020f020f010f000eff0eff0efe0efe0efd0efd,0xf0c077807780f0b0bf90bf907750f0a0f090bf80bf807710f080f070f070f06,0xf10077e077e0f0f077d0f0e0f0d077c077c0bfb0bfb077b0bfa0bfa077a0f0c,0x78404420f1204410f11043f043f0783043d07820781043b07800bfc0bfc077f,0x44f0786044e044d044c044c044b044a04490448044704460445044507850443,0x45b045a04590459045704560456078804540453045307870452045104500450,0x46804670467046604660465046404630462046104610f13045f045e045d045d,0x4750474047404730472047104710470046f046e046d046c046c046a046a0469,0xf15047e047e047d078b047c0f14047b047b078a047904790478047804770476,0xf180f18078e078e078e0f170f17078d078d0f160f1604820482078c078c0480,0xf1d0f1e0f1d0f1c0f1c0f1b0f1b0f1b0f1b0f1a07910f190f19078f078f078f,0xf250f240f240f240f240f230f230f230f230f220f220f210f210f200f200f1f,0xf280f280f280f280f280f28079e0f270f270f270f270f270f270f260f250f25,0x79f079f04a404a404a404a404a204a204a204a204a104a104a104a10f290f28,0xf2d0f2d0f2c0f2c0f2c07a307a30f2a0f2a0f2b0f2a07a107a107a1079f079f,0xf340f340f330f320f320f320f310f310f300f300f2f0f2f07a607a60f2e0f2d,0xf3d03de0f3c0f3c0f3b0f3b0f3b0f3a0f390f390f380f370f360f360f350f34,0xf420f410f410f400f3f0f3f0f3f0ec50ec50ec6073307330f3e0f3e0f3e0f3d,0xf4d0f4c0f4b0f4b0f4a0f490f490f480f470f460f460f450f440f440f430f43,0xf5a0f590f590f580f570f560f560f550f540f530f530f520f510f500f4f0f4e,0xf650f640f640f630f620f610f600f600f5f0f5e0f5e0f5d0f5c0f5c0f5b0f5b,0xf6e0f6d0f6d0f6c07e00f6b0f6b0f6a07df07df0f690f680f680f670f670f66,0x4f404f404f307e207e207e104f004ef04ee04ed0f700f700f6f0f6e]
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

def localPhase4 : Phase := ⟨256,37,1280,64⟩
def refs4 : Array ℕ := #[0x4f60f730f72000a0c970f710f71000604f50c960c9600030002000200010000,0xf780f770f770c9d0c9d0f760c9b0c9b0f750c9a0c9a0f740c990c980c9804f6,0xf830f830f820f820f810f800f800f7f0f7e0ca30f7d0f7c0f7b0f7a0c9f0f79,0xf8e0f8e0f8d0f8d0f8c0f8b0caf0f8a0f890f880f870f860f860f850f850f84,0xf980f980f970f960f940f950f940f930f930f920f920f910f900cb40cb40f8f,0xcc40f9f0f9e0cc20f9d0cc10cc10f9c0cc00f9b0f9b0cbf0f9a0f990f990cbd,0xfa60fa50fa40fa40cc80fa30fa30cc70fa20fa20cc60cc60fa10cc50fa00fa0,0xccd0ccd0fa90ccc0ccc0ccc0ccc0ccc0fa80ccb0ccb0ccb0ccb0fa70fa70fa6,0xfab005e005e005e005e005e005e005e005e0faa0faa0faa0faa05340ccd0ccd,0x600060005f005f005f005f005f005f0cce005f005f0cce0cce0cce005e0fab,0x65006500650fac0fac0fac0fac006300630062006200620061006100600060,0xfb10fb105370fb00fb0053605360faf0535053505350fae006800680ccf0fad,0xfb80cd40cd40fb70cd30fb60fb60fb50fb5053905390fb40cd10fb30fb20cd0,0xcdc0fc00fbf0fbe0fbe0fbd0fbd0fbc0fbc0fbb0cd70fba0cd60cd60fb90cd5,0xfc80ce40fc70ce30fc60ce20fc50ce00ce00fc40cdf0fc30cde0fc20fc20fc1,0xceb0fd10fd10fd00fd00cea0fcf0fce0fcd0fcc0ce80fcb0ce70fca0fca0fc9,0xfda055a0cf00cf00cef0fd90fd80fd70fd605570fd50fd40ced0fd30cec0fd2,0xb000b000af0fdd00ae055e055e0fdc055d0cf30fdb055c0cf20cf2055b0cf1,0xcf5056000bb0fde0cf400b900b900b802e400b600b600b500b400b300b2055f,0x6a906aa0cfa0cf90fe30fe20fe10fe10fe00cf70cf70cf6056202db0fdf0cf5,0xfee0fed0fec0fec0feb0fea0fe90fe80fe80fe70fe60fe60fe50fe40fe40e3f,0xff90ff80ff70ff60ff60ff50ff50ff40ff30ff20ff10ff10ff00fef0fef0fee,0x100510041003100310021001100010000fff0ffe0ffd0ffd0ffc0ffb0ffa0ffa,0x10101010100f100f100e100d100c100b100b100a100a10091008100710061006,0x101b101a101a1019101810181017101610161015101410141013101210121011,0x102510241023102310221022102210211020101f101f101f101e101d101c101c,0xd3d0d3d0d3d0d3c0d3c1029102810281028102710270d3a0d3a102610251025,0x102d102d102c102c102c102c0d3f0d3f0d3f0d3e102b102b102b102a102a102a,0x103310331033103210311030102f102f102f102f0d430d43102e102e102d102d,0x1038103810371037103710371036103610361036103510351035103410341033,0x103f103f103e103d103d103d103c103c103b103b103b103a103a103a10391038,0x10461046104610451044104410440d571043104210411040104010400d520d52,0xd61104b104a05d010490d600d600d5f0d5e0d5e0d5e10480d5c0d5c0d5b1047,0x144104d0d6501420d6405d605d60d6305d5104c05d405d40d6205d305d30d61,0x15301530151015105d8014f014f014e014c014c014b014901490d6705d70d66,0x163016201610160015f015e015d015c015b015a015901580157015601550154,0x16f016f016e016d016c016b016b016b016a0169016901680167016601650164,0x17f017d017d017b017b104e0179017801770176017501740173017201710170,0x10540d6c0d6b10530d6a105210510186105005da01840d6901830d680181104f,0x105a105a0d700d70105910581058105710570d6e05dd10560d6d1055105505db,0x1064106310631062106210611060105f105f105e105e105d105d105c105b0d72,0x106e106d106c106c106c106b106b106a106a1069106810671067106610661065,0x107610761075107510751074107310731072107210721071107110701070106f,0x107f107f107f107e107d107d107d107d107c107b107b107a1079107810771076,0x1cd10831083108310831082108210820d9d108110811080108010801080107f,0xd9f0d9f0d9f0d9e0d9e0d9e0608060806080607060706060606060601cd01cd,0x108710871087108610860da30da30da31085108510851084108410840da00da0,0x108e108d108c108c108c108b108b108b108a108a108a10891089108810881088,0x109a109910981097109610951094109310931092109110911090108f108f108e,0x10a410a310a210a110a010a010a0109f109f109e109d109c109b109b109b109a,0x10ae10ae10ad10ac10ab10ab10aa10aa10a910a910a810a810a710a710a610a5,0x10b810b810b710b710b610b510b510b410b410b310b210b110b010b010b010af,0x10c210c20de10de110c110c010bf10be10bd10bd10bc10bc10bb10ba10ba10b9,0x64f064e10c90de7064d10c810c70de60de610c610c510c40de40de30de310c3,0x229022902290228022702270650022510cb0223022310ca0de9021f021f0de8,0x10cd06530deb02340dea023306520232065110cc022f022f022d016e022b022a,0x10d20df10df10df010d10def10d00dee0dee0ded10cf023c10ce0dec0dec0654,0xdf90df80df70df610d60df50df5024f10d50df40df40df310d40df210d30657,0x6620dfe06610dfd0660066010da0dfc10d90dfb10d8065d10d70dfa0dfa0df9,0x26b026a02690269026802670267026602660666026506650264066406630662,0x2760275027502750274027402730272027102700270026f026e026d026d026c,0x2800280027f027e027d027d027d027c027b027b027b027a0279027802770277,0x286028602860286028602850284028302830283028202820282028102810280,0xe000e0010dc10dc0dff0dff0dff0dff0dff0dff10db0dff0dff028602860286,0xe020e02066910df10df10df10de10dd10dd10dd10dd10dd10dd0e000e000e00,0x10e610e510e410e410e40e0510e310e310e210e210e110e010e010e010e00e02,0x10ef10ef10ee10ed10ed10ec10ec0e0c0e0c10eb10ea10ea10e910e810e710e6,0x10fa10fa0e1810f910f810f810f710f610f610f510f410f310f210f110f110f0,0x110511041103110211011100110010ff10ff10fe10fd10fc10fc0e1b10fb10fb,0xe311110110f110e110d0e2c110c110c110b110b110a11091108110711061105,0x11180e390e39056b056c00d41117111611151115111511141113111211121111,0xe430e420e421120111f0e410e40111e111e111d0e3e111c111b111a0e3b1119,0x2e402e302e202e106af06af0e4511251124112406ae06ae0e44112311221121,0xe4b0e4a0e490e480e470e460e461126112602e302e402e400b600b600b600b6,0x112f112e112e0e50112d112c112b112a0e4d0e4c1129112911281127112706b0,0x113b113a113a1139113811381137113611351134113311321131113111300e53,0x11471146114611451144114311431142114211411140113f113e113d113c113c,0x1153115211511150114f114f114e114e114d114d114c114b114a114911481148,0x11611160115f115e115d115d115c115b115a1159115911581157115611551154,0x116a116a11691168116811671166116511651164116311631162116211621161,0x117111711170116f116f116e116e116e0e8f0e8f0e8f116d116d116c116c116b,0x6ff06ff117411731173117311730e961172117211720e940e940e940e940e93,0x11761176117511751175117511750e970e970e970e970e970e9706ff06ff06ff,0x117a117911781178117811781178117711771177117711771177117711771176,0x708070707070707070607060706070607050e9d0e9d0e9d0e9c0e9c117a117a,0x35c035c035c035b035a03590359035803570357035703550355035503540708,0x3670366036603650364036303630362036203610360035f035f035e035d035d,0x3730372037103700370036f036f036e036e036d036c036b036a036903690368,0x380037e037e117b037c037b037a037903790378037803770376037503740374,0x70c1180070b117f070a03890709117e038703850385117d0e9f03820e9e117c,0x39b039a039a1185039803970397118403950395039311830392118203901181,0x118603a303a30c9603a103a000020001000000000000039f039f039e039d039c,0x118b0ea10ea1070f118a0ea0070e1189070d070d118803a803a8118703a503a5,0x119111901190118f118f118e118d118d118c0ea50ea50ea40ea30ea30ea20ea2,0x119a1199119911981197119711961196119511941193119211920eab0eaa0eaa,0x11a311a211a211a111a0119f119f119f119e119d119d119c119c119b119b119a,0x11a811a811a711a70f3f11a611a607b907b907ba07ba04be04bf11a411a511a4,0x11b011af11af11af11ae11ad11ad11ad11ac11ac11ab11ab11aa11a911a911a9,0x11b911b811b811b711b711b611b511b511b411b411b311b211b211b211b111b0,0xedd0edd0edc0edc11bc11bc11bc11bb11bb11bb0edb0edb11ba11ba11ba11b9,0x11c00ee10ee10ee10ee00ee011bf0edf0edf11be11bd11bd0ede0ede0ede0edd,0x11c511c511c511c411c411c411c311c311c211c211c211c111c111c111c111c0,0x11cb11cb11cb11ca11ca11ca11ca11c911c811c811c811c711c611c611c611c5,0x11d311d211d211d111d111d011d011cf11cf11ce11ce11ce11cd11cd11cc11cc,0x11dd11dc11dc11db11da11d911d911d811d811d711d711d611d611d611d511d4,0xf0511e511e511e411e311e311e211e211e111e111e011e011df11df11de11de,0x11ee11ed11ed0f0b11ec11ec0f0a11eb11ea11e911e90f0811e811e711e711e6,0xf10077e11f40f0f0f0e0f0e0f0d11f311f311f211f211f10bfa11f011ef0f0c,0x78404420f1204410f11043f11f50783078207820781078007800bfc0bfc077f,0x44f0786044e044d044c044c044b044a04490448044704460445044507850443,0x45b045a04590459045704560456078804540453045307870452045104500450,0x46804670467046604660465046404630462046104610f13045f045e045d045d,0x4750474047404720472047104710470046f046e046d046c046c046a046a0469,0xf15047e11f8078b078b0f140f14047b11f7078a047911f60478047804760476,0xf1811fd11fc11fc11fc0f1711fb11fa11fa0f160f1611f911f9078c078c0f15,0x1204120312021201120112001200120012000f1a0f1a0f1911ff11fe11fe11fe,0x120e120d120d120c120c120b120b120a120a1209120912081208120712061205,0x1211121112110f290f290f290f291210121012101210120f120f120e120e120e,0xf2a0f2a0f2a07a107a107a1079f079f079f079f04a404a404a404a412121211,0x1217121712170f2e0f2e0f2d0f2d121612141215121412131213121312130f2a,0x121f121f121e121d121c121c121c121b121a121a121912190f300f3012181217,0x122812271226122612251225122512241223122312221221122012201220121f,0x122e122d122d122c122b122b122b11a811a8122a0ec70ec71229122912291228,0x12391238123712361235123412341233123312321232123112301230122f122f,0x1243124212421241124112401240123f123e123e123e123d123c123c123b123a,0x124e124d124d124c124b124a1249124912481247124712461245124512441244,0xf6e12581258125712561255125512541253125312521251125112501250124f,0x4f404f4125c07e207e207e104f0125b125a12590f700f700f6f0f6e]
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

def localPhase5 : Phase := ⟨219,74,1344,64⟩
def refs5 : Array ℕ := #[0x126107ef07ee1260125f07eb07ea07e9125e125d07e707e607e507e507e407e3,0x126d126c126b126a12691268126707f912661265126512641263126207f21261,0x1279127812771277127612751275127412731272127112711270126f126f126e,0x12851284128312821281128012801280127f127e127d127c127c127b127b127a,0x1292129212911290128f128e128e128d128c128b128a12891288128812871286,0x129a129912991299129812981298129712971296129612961295129412931293,0x12a0129f129f129f129f129e129e129e129d129d129d129c129b129b129a129a,0x12a512a512a412a412a408380838083812a312a312a212a212a212a112a012a0,0x12a812a812a812a812a812a812a812a8083b12a712a712a712a712a712a612a6,0x83e083d083c083c083c083c083c083c083c083c083c083c083c083c12a812a8,0x12a908430842084108410841084108400840083f083f083f083f083f083f083e,0x12ae084b084b12ad12ad12ac084912ab08460846084612aa08440844084412a9,0x12b712b712b712b612b612b512b412b312b212b212b212b112b112b012af12af,0x12c312c212c212c112c012bf12be12bd12bc12bb12ba12b912b9085812b812b8,0x12ce12cd12cc12cc12cb12cb12ca12c912c812c712c712c612c612c512c412c3,0x12db12da12d912d812d812d712d612d512d412d312d312d212d212d112d012cf,0x12e7088612e612e612e512e412e312e212e1087f12e012df12de12dd12dd12dc,0x8930893089212ed08910890089012ec088d12eb12ea088a12e912e9088812e8,0x12f112f0089d089d12ef089b089b089a12ee0898089808980897089608950894,0x12fa12f912f912f812f812f712f612f612f512f412f412f312f208a008a012f1,0x13051304130313031302130113011300130012ff12fe12fe12fd12fc12fc12fb,0x13111310130f130e130d130c130c130b130a130a130913091308130713061305,0x131c131b131a131a131913181317131713161316131513151314131313131312,0x132613261325132513241323132313221322132113201320131f131e131d131d,0x1331133113311330132f132e132d132c132b132a132a13291329132813271327,0x1339133913391338133713361336133613351335133413331333133213321332,0x1342134113401340133f133e133e133e133d133d133c133c133c133b133a133a,0x1348134813481348134713471347134613441345134413431343134313431342,0x134f134f134e134d134c134c134c134c134b134b134b134b134a134a13491349,0x135513551354135413541354135213531353135213511351135013501350134f,0x135d135d135c135b135b135b135a135a13591359135913581357135713561355,0x136713671367136613651364136413631363136213611360135f135f135e135e,0x1373137213711370136f136e136e136d136c136c136c136b136a136a13691368,0x931137b0930092e092e092d137a137913781377092813761375092513741373,0x93f093e093d093c093b093a0939137f0937137e137d0935137c093409330932,0x94c094c094b094a094909480947094709460945094409430942094109410940,0x959095909580957095609550954095409530952095209510950094f094e094d,0x968096709660965096409630962096209610960095f095e095d095c095b095a,0x1384138309741382097313810971096f096f1380096d096d096c096b096a0969,0x138f138f138e138e138d138c138c138b138b138a138913881387138613850976,0x1399139813981397139713961396139513941393139313921392139113911390,0x13a013a0139f139f139f139e139e139d139d139c139c139b139b139a139a139a,0x13a713a713a613a613a513a413a413a413a313a313a313a213a213a113a113a1,0xd970d960d960d960d950d9513a913a90d940d940d940d9413a813a813a813a7,0x13ac13ab0d9d13aa13aa0d9c0d9b0d9b0d9b0d990d990d990d990d980d980d97,0x13b313b213b213b213b113b113b113b013b013af13ae13ae13ad13ad13ad13ac,0x13b913b913b913b913b813b813b713b713b613b613b613b613b513b513b413b3,0x13c413c313c213c213c113c013bf13bf13be13be13bd13bc13bb13bb13ba13ba,0x13ce13cd13cd13cd13cc13cc13cb13ca13c913c913c813c713c713c613c513c5,0x13da13da13d913d813d713d713d613d513d513d413d313d213d113d013cf13ce,0x13e413e413e313e313e213e213e113e013df13de13dd13dd13dc13dc13db13db,0x13ee13ee13ed13ed13ec13eb13eb13ea13ea13e913e913e813e713e713e613e5,0x13fb13fb13fa13f913f813f713f613f513f413f313f213f213f113f013f013ef,0x140814071406140514041404140309f1140214011401140013ff13fe13fd13fc,0xa040a040a040a030a020a02140a0a000a0009fe09fe09fd140909fa09fa09f9,0x140f0a12140e0a10140d0a0f0a0e0a0e0a0c140c0a0a0a0a0a080a07140b0a05,0x14150a210a21141414130a1d14120a1b0a1b0a1914110a1814100a160a160a14,0xa311420141f141e141d141c0a2b0a2b141b141a0a2814191418141714161416,0xa3c0a3b0a3a0a390a380a3814260a3714250a3614240a35142314220a331421,0xa470a460a450a450a440a430a430a420a420a410a400a3f0a3e0a3d0a3d0a3c,0xa510a500a500a500a4f0a4f0a4e0a4e0a4d0a4c0a4c0a4b0a4a0a490a490a48,0xa5a0a5a0a5a0a590a580a580a580a570a560a560a550a540a530a520a520a52,0xa610a610a600a600a600a5f0a5f0a5e0a5e0a5e0a5d0a5d0a5d0a5c0a5b0a5a,0xa630a630a630a630a630a630a620a620a620a620a620a620a620a610a610a61,0x142a142a142a142914291429142914281428142814271427142714270a630a63,0x1432143114301430142f142f142e142e142d142d142d142c142c142c142b142a,0x143b143b143a1439143814371436143514351434143414341433143314331432,0x14461446144514441443144314431442144214411440143f143e143d143d143c,0x14511450144f144e144e144d144d144c144c144b144b144a1449144814471447,0x1460145f145e145d145c145b145a145914581457145614561455145414531452,0x146d146c146c146b146a14691468146714661466146514641463146214621461,0x147a1479147914781477147714761475147514741473147214711470146f146e,0xac20ac10ac10ac014801480147f0abd0abc0abc147e147d147c0ab70ab7147b,0x1488148714871486148514841484148314831482148114810ac40ac40ac30ac3,0x1495149414931492149114901490148f148e148d148c148c148b148a14890ace,0x14a214a114a0149f149e149e149d149c149b149a149914981497149714961496,0x14af14ae14ad14ac14ab14aa14aa14a914a814a714a714a614a514a414a314a3,0x14ba14b914b814b814b714b714b614b614b514b514b414b314b214b114b014b0,0x14c614c514c414c414c314c314c214c114c014bf14bf14be14bd14bc14bc14bb,0x14d214d114d014cf14ce14ce14cd14cd14cc14cb14cb14ca14c914c814c814c7,0x14da14d914d914d914d814d714d614d614d614d514d514d414d314d314d314d2,0x14e114e014e014e014e014e014df14df14de14de14dd14dd14dd14db14dc14db,0x14e314e314e314e314e314e214e214e214e214e214e214e20b2d0b2d14e114e1,0x14e914e814e814e814e814e714e714e614e614e614e514e614e614e514e414e3,0xb390b380b380b380b360b360b370b360b350b340b340b340b330b3314e914e9,0xb420b420b410b400b3f0b3e0b3e0b3d0b3c0b3c0b3c0b3b0b3b0b3b0b3a0b39,0xb4d0b4c0b4c0b4b0b4a0b490b490b480b480b470b460b450b450b440b430b43,0xb590b580b570b560b560b550b550b540b540b530b530b520b510b500b4f0b4e,0xb650b640b640b630b620b610b600b5f0b5f0b5e0b5e0b5d0b5c0b5b0b5a0b5a,0x14ec0b720b720b7014eb0b6f14ea0b6d0b6c0b6b0b6a0b690b680b680b670b66,0xb800b7f0b7f0b7e14ef0b7c0b7c0b7b14ee0b7a14ed0b780b780b760b760b74,0x14f10b8b0b8b14f00b890b880b870b860b850b850b850b840b840b830b820b81,0x14f914f814f814f714f60b960b9614f50b930b9314f40b900b9014f314f20b8d,0x1504150315031502150215011500150014ff14fe14fe14fd14fc14fc14fb14fa,0x150f150e150e150d150c150c150b150b150a1509150915081508150715061505,0x151815171516151615151514151415141513151215121511151115101510150f,0x15211521152015201520151f151e151d151d151c151b151b151a151915191519,0x1529152815281528152715261526152615251525152415241523152215221522,0x15311530152f152f152f152e152d152d152c152c152b152a152a152a15291529,0xbe203fc03fb0be1153615351535153515341534153315331532153215321532,0x153a153915391539153815381538153715370be40be40be40be30be3074a0be3,0x154115411540153f153f153f153e153e153e153d153d153c153b153b153b153a,0x1546154615461545154415441544154415431543154315431542154215421541,0x11d311d311d311d111d111d111d1154b154a1549154915491548154815471547,0x11dc11dc11dc154e11d911d911d9154d154d11d711d7154c154c154c11d411d4,0x11e511e511e511e411e3155011e211e211e111e111e011e011df11df11de154f,0x11ee11ed11ed155311ec11ec11eb11eb11ea11e9155211e811e811e711e71551,0xf1011f411f40f0f0f0e0f0e0f0d11f311f311f211f211f111f011f011ef11ee,0x7840f120f1204410f11043f11f50783078207821555078007800bfc0bfc1554,0x44f044e044e044d044c044c044b044a04490447044704460445155607850443,0x45b045a04590458045704560456045504540453045307870452045104500450,0xc0215570c0004660bff0465046404630462046104610460045f045e045d045c,0xc0c0c0a0c0a0c090c080c070c070c060c050c040c04046b046b0c030c030469,0x155b0c160c16155a155a0c140c140c120c1215590c100c100c0e0c0e0c0d1558,0x15631563156215621561156015600c1d155f155e155e0c1a155d155c155c0c18,0x156d156d156d156c156c156b156a156915691568156715661566156515641564,0x157215711571157115711570157015701570156f156f156f156f156e156e156e,0x1576157715761576157615761575157415741574157415741574157315721572,0x1579157915790c3c0c3c0c3c0c3c0c3b0c3b0c3b0c3b0c3b0c3a0c3a157804a5,0x157f1580157f157e157e157e157d157c157c157b157b157b157a157a157a157a,0x1589158915881587158715861586158615851585158415841584158315821581,0x159415941593159215911590158f158f158e158e158d158c158c158b158b158a,0x159d159c159c159b159a159a159a159915991598159715971596159615961595,0x15a815a715a715a715a615a515a515a415a315a215a115a0159f159f159e159e,0x15b315b215b115b015b015af15ae15ad15ac15ac15ac15ab15aa15aa15a915a9,0x15bd15bc15bc15bb15ba15ba15b915b915b815b715b715b615b515b515b415b4,0x15ca15c915c815c715c615c515c515c415c315c315c215c115c115c015bf15be,0x7e307e30c950c9515d00c920c920c910c9015cf15ce15cd15cc15cc15cb15ca]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1024 : ∀ i : Fin 32, refOK localPhase5 refs5 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1056 : ∀ i : Fin 32, refOK localPhase5 refs5 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1088 : ∀ i : Fin 32, refOK localPhase5 refs5 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1120 : ∀ i : Fin 32, refOK localPhase5 refs5 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1152 : ∀ i : Fin 32, refOK localPhase5 refs5 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1184 : ∀ i : Fin 32, refOK localPhase5 refs5 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1216 : ∀ i : Fin 32, refOK localPhase5 refs5 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1248 : ∀ i : Fin 32, refOK localPhase5 refs5 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1280 : ∀ i : Fin 32, refOK localPhase5 refs5 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1312 : ∀ i : Fin 32, refOK localPhase5 refs5 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1344 : ∀ i : Fin 32, refOK localPhase5 refs5 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1376 : ∀ i : Fin 32, refOK localPhase5 refs5 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1408 : ∀ i : Fin 32, refOK localPhase5 refs5 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1440 : ∀ i : Fin 32, refOK localPhase5 refs5 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1472 : ∀ i : Fin 32, refOK localPhase5 refs5 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1504 : ∀ i : Fin 32, refOK localPhase5 refs5 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1536 : ∀ i : Fin 32, refOK localPhase5 refs5 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1568 : ∀ i : Fin 32, refOK localPhase5 refs5 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1600 : ∀ i : Fin 32, refOK localPhase5 refs5 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1632 : ∀ i : Fin 32, refOK localPhase5 refs5 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1664 : ∀ i : Fin 32, refOK localPhase5 refs5 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1696 : ∀ i : Fin 32, refOK localPhase5 refs5 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1728 : ∀ i : Fin 32, refOK localPhase5 refs5 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1760 : ∀ i : Fin 32, refOK localPhase5 refs5 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1792 : ∀ i : Fin 32, refOK localPhase5 refs5 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1824 : ∀ i : Fin 32, refOK localPhase5 refs5 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1856 : ∀ i : Fin 32, refOK localPhase5 refs5 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1888 : ∀ i : Fin 32, refOK localPhase5 refs5 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1920 : ∀ i : Fin 32, refOK localPhase5 refs5 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1952 : ∀ i : Fin 32, refOK localPhase5 refs5 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1984 : ∀ i : Fin 32, refOK localPhase5 refs5 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_2016 : ∀ i : Fin 32, refOK localPhase5 refs5 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 2048) : refOK localPhase5 refs5 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked5_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked5_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked5_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked5_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked5_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked5_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked5_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked5_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked5_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked5_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked5_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked5_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked5_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked5_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked5_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked5_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked5_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked5_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked5_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked5_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked5_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked5_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked5_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked5_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked5_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked5_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked5_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked5_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked5_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked5_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked5_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked5_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((182:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((182:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR2_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1344:ℝ)*(Real.pi/2048)) ((1408:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1344:ℝ)*(Real.pi/2048)) ((1408:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR0_p hR1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase5 localHeights5
        979956 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
