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
  | 0 => #[0x3f3a00,0x403a00,0xf000f403a01,0x1c001c403a02,0x270027403a03,0x320032403a04,0x4f004e413a05,0x570056413a06,0x5f005e413a07,0x670066413a08,0x730072423a08,0x7b0079423a09,0x820080423a0a,0x8a0087423a0b,0x930090433a0b,0x9a0097433a0c,0xa1009e433a0d,0xa900a4433a0e,0xb000ac443a0e,0xb700b3443a0f,0xbf00b9443a10,0xc500c0453a10,0xcc00c6453a11,0xd300cc453a12,0xe000d9463a13,0xe000d8463913,0xe700df463a14,0xf400eb473a15,0xfa00f0473916,0x10600fb483917,0x10d0101483918,0x118010b493919,0x11f011149391a,0x12a011b4a391b,0x13101214a391c,0x13c012b4b391d,0x14701344c391e,0x14d01394c391f,0x15801434d3920,0x162014c4e3921,0x16901514e3922,0x16c01544f3922,0x17301594f3923,0x17d0162503924,0x187016a513925,0x18e016f513926,0x1910172523926,0x1970176523827,0x1980177523927,0x1a1017f533928,0x1a70182533829,0x1aa0185543829,0x1b4018d55382a,0x1ba019155382b,0x1c4019856382c,0x1cd019f57382d,0x1d001a258382d,0x1d701a658382e,0x1e001ad59382f,0x1e901b35a3830,0x1f301ba5b3831,0x1f901be5b3832,0x1fc01c05c3832,0x20201c45c3833]
  | 1 => #[0x20501c65d3833,0x20b01c95d3834,0x20d01c95e3734,0x20e01cb5e3834,0x21501cf5e3835,0x21601ce5f3735,0x21f01d4603736,0x22801d9613737,0x22e01dc613738,0x23101de623738,0x23901e2633739,0x24201e764373a,0x24501e865373a,0x24b01eb65373b,0x24d01ec66373b,0x25401ef66373c,0x25601f067373c,0x25401ed67363c,0x25b01ef67363d,0x25d01f068363d,0x25f01f169363d,0x26601f369363e,0x26801f56a363e,0x27001f86b363f,0x26f01f36b353f,0x27101f56c353f,0x26a01f36c353e,0x26801f26b353e,0x26701ee6b343e,0x26001ec6b343d,0x25e01eb6a343d,0x25801e96a343c,0x25001e669343b,0x24901e469343a,0x24801e069333a,0x24701e368343a,0x23f01dd683339,0x23d01db673339,0x23701d9673338,0x23401d8663338,0x22e01d5663337,0x22601d1653336,0x21d01cd643335,0x21401c8633334,0x21301c5633234,0x20e01c5633333,0x20c01c3623333,0x20401be623232,0x20201bc613232,0x1fb01b9613231,0x1f901b7603231,0x1f301b3603230,0x1f001b15f3230,0x1ea01ae5f322f,0x1e101a85e322e,0x1d801a35d322d,0x1d2019f5d322c,0x1cf019d5c322c,0x1c601965b322b,0x1c501945b312b,0x1bf01915b312a,0x1bc018e5a312a,0x1b6018a5a3129,0x1ad0184593128]
  | 2 => #[0x1a4017d583127,0x19a0176573126,0x191016f563125,0x18b016b563124,0x1810163553123,0x17e0160543123,0x177015a543022,0x178015c543122,0x16e0154533121,0x167014e533020,0x164014b523020,0x15e014652301f,0x154013e51301e,0x14a013550301d,0x144013150301c,0x13a01284f301b,0x13401234f301a,0x130011f4e301a,0x12501164d3019,0x11f01114d3018,0x11401074c3017,0x10e01034c3016,0x10900fd4b2f16,0x10300f84b2f15,0xf800ee4a2f14,0xf200e94a2f13,0xec00e3492f13,0xe600de492f12,0xda00d3482f11,0xd400ce482f10,0xc800c2472f0f,0xc200bd472f0e,0xbb00b6462f0e,0xb500b0462f0d,0xa700a3452f0c,0xa1009d452e0b,0x92008f442e0a,0x8c0089442e09,0x7c007a432e08,0x750074432e07,0x6f006e432e06,0x630062422e06,0x5d005c422e05,0x460046412e04,0x3f003f412e03,0x1b001b402e02,0xf000f402e01,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d01,0x3e2d02,0x3e2d03,0x3d2d04,0x3d2d05,0x3c2d06,0x3c2d07,0x3c2d08,0x3b2c08,0x3b2c09,0x3b2c0a,0x3b2c0b,0x3a2c0c,0x3a2c0d]
  | 3 => #[0x21001d3a2c0e,0x3a00353a2c0f,0x150010392c0f,0x35002f392c10,0x490042392c11,0x590052392c12,0x67005f392c13,0x66005e392b13,0x73006a392b14,0x730069382b15,0x7f0074382b16,0x8b007f382b17,0x960089382b18,0xa00093382b19,0xab009c382b1a,0xb500a5382b1b,0xbe00ad382b1c,0xc800b5382b1d,0xc600b4382a1d,0xd000bc382a1e,0xd900c4382a1f,0xe200cb382a20,0xea00d2382a21,0xf300da382a22,0xf900df392a22,0x10200e6392a23,0x10a00ed392a24,0x10800eb392924,0x11200f3392a25,0x11a00fa392a26,0x11900f8392926,0x12601033a2927,0x12e01093a2928,0x136010f3a2929,0x13d01143a292a,0x14201193b292a,0x14a011e3b292b,0x15201243b292c,0x15c012a3c282d,0x163012f3c282e,0x16801333d282e,0x16f01383d282f,0x176013d3d2830,0x17a01403e2830,0x18201453e2831,0x18901493e2832,0x18b01493f2732,0x19401513f2833,0x1960151402733,0x19d0154402734,0x1a40158402735,0x1a7015b412735,0x1b10161422736,0x1b40163432736,0x1bb0167432737,0x1c5016c442738,0x1c30168442638,0x1ca016b442639,0x1cd016d452639,0x1d0016f462639,0x1d6017246263a,0x1d9017447263a,0x1e0017747263b,0x1e3017948263b]
  | 4 => #[0x1e0017448253b,0x1e3017649253b,0x1ea017849253c,0x1ec01794a253c,0x1f3017c4a253d,0x1f6017d4b253d,0x1f8017f4c253d,0x1f9017b4d243d,0x20101824d253e,0x202017e4e243e,0x204017f4f243e,0x20d018150243f,0x20f018251243f,0x212018452243f,0x20f017d52233f,0x212017e53233f,0x214017f54233f,0x217018055233f,0x219018156233f,0x217017a56223f,0x219017b57223f,0x216017b58223e,0x218017c59223e,0x216017559213e,0x210017459213d,0x21201755a213d,0x20d01745a213c,0x20f01755b213c,0x207016d5b203b,0x209016e5c203b,0x204016d5c203a,0x1fe016d5c2039,0x1f9016d5c2038,0x1f901665d1f38,0x1f301655d1f37,0x1ee01655d1f36,0x1e901655d1f35,0x1e301645d1f34,0x1e1015d5d1e34,0x1dc015c5d1e33,0x1d9015c5c1e33,0x1d6015c5d1e32,0x1d3015b5c1e32,0x1ce015b5c1e31,0x1c9015a5c1e30,0x1c301595c1e2f,0x1c201535c1d2f,0x1b901515b1d2e,0x1b401505b1d2d,0x1af01505b1d2c,0x1a6014d5a1d2b,0x1a1014c5a1d2a,0x19c014b5a1d29,0x19a01455a1c29,0x1970144591c29,0x1920143591c28,0x18d0142591c27,0x184013f581c26,0x17f013d581c25,0x177013a571c24,0x1720138571c23,0x16d0131561b23,0x1680130561b22,0x163012e561b21]
  | 5 => #[0x15f012b551b21,0x15a0129551b20,0x1510124541b1f,0x14c0122541b1e,0x1470120541b1d,0x143011d531b1d,0x13e011a531b1c,0x1340112521a1b,0x12f010f521a1a,0x1260109511a19,0x11d0102501a18,0x11300fb4f1a17,0x10e00f84f1a16,0x10400f14e1a15,0x10000ee4e1a14,0xff00ec4e1914,0xf500e44d1913,0xf000e14d1912,0xeb00dc4c1912,0xe600d84c1911,0xe000d34b1911,0xdc00d04b1910,0xd100c64a190f,0xcc00c34a190e,0xc100b949190d,0xb500ae48190c,0xb500ae48180c,0xb000aa48180b,0xa4009f47180a,0x970093461809,0x930090461808,0x8a0087451808,0x850083451807,0x770075441806,0x670065431805,0x620061431804,0x540053421704,0x50004f421703,0x380038411702,0x380038411701,0x401700,0x3f1700,0x3f1600,0x3e1701,0x3d1701,0x3d1602,0x3c1603,0x3b1604,0x3b1605,0x3a1605,0x3a1606,0x391607,0x391608,0x381508,0x381509,0x37150a,0x36150b,0x36150c,0x35150c,0x35150d,0x34150d,0x34150e,0x33150f,0x331510]
  | 6 => #[0x321410,0x321411,0x311412,0x301413,0x301414,0x2f1414,0x2f1415,0x2e1415,0x2e1416,0x2d1417,0x2c1318,0x2c1319,0x2b131a,0x2a131b,0x2a131c,0x29131c,0x29121d,0x29131e,0x28131e,0x28121f,0x271220,0x271221,0x261222,0x261223,0x251224,0x251124,0x251125,0x241126,0x241127,0x231127,0x231128,0x231129,0x22112a,0x22102a,0x22102b,0x2e000e22102c,0x21102c,0x33001121102d,0x4f002221102e,0x400017210f2e,0x63003021102f,0x5b0028200f30,0x6d0034200f31,0x7d003f200f32,0x8b0048200f33,0x81003f200e33,0x8f0047200e34,0x9c004f200e35,0xa80056200e36,0xb3005d200e37,0xb4005a200d38,0xbf005f200d39,0xc60064210d39,0xd00069210d3a,0xc7005f210c3a,0xd9006e210d3b,0xd00064210c3b,0xd70068220c3b,0xe0006c220c3c,0xef0073230c3d,0xe50069230b3d,0xeb006c240b3d,0xf3006f240b3e,0xf90072250b3e]
  | 7 => #[0xff0075260b3e,0xf5006a260a3e,0xfc006c260a3f,0x102006f270a3f,0x1070071280a3f,0x102006829093f,0x10c0074290a3f,0x107006a2a093f,0x10c006c2b093f,0x111006e2c093f,0x10b00642d083f,0x11000662e083f,0x10f00662f083e,0x108005b30073e,0x114006830083e,0x10d005c31073e,0x10d005d32073d,0x112005e33073d,0x111005f34073c,0x104005134063c,0x109005235063c,0x10e005336063c,0x109005336063b,0x10e005437063b,0x10e005438063a,0x105004739053a,0x1000047390539,0x10500473a0539,0x10100473a0538,0x10600473b0538,0x10200473b0537,0xf7003a3c0437,0xf3003a3c0436,0xf8003a3d0436,0xf4003a3d0435,0xf9003a3e0435,0xf6003a3e0434,0xfa003a3f0434,0xf7003a3f0433,0xe5002c3f0333,0xe6002c400332,0xe3002c400331,0xe80038410331,0xe50038410330,0xe2003841032f,0xcf004f42022f,0xe6004f42032f,0xe3004f42032e,0xcd004f42022e,0xcf006143022d,0xcc006143022c,0xcf007044022b,0xcd007044022a,0xa60070440129,0xa8007d450128,0xa7007d450127,0xa7007d450126,0xa6007d450125,0x7d007d450025,0xa90089460125,0xa80089460124,0x890089460023,0x890089460022,0x890089460021]
  | 8 => #[0x890089460020,0x89008946001f,0x89008946001e,0x89008946001d,0x89008946001c,0x89008946001b,0x89008946001a,0x890089460019,0x890089460018,0x890089460017,0x890089460016,0x890089460015,0x890089460014,0x890089460013,0x7d007d450012,0x7d007d450011,0x7d007d450010,0x7d007d45000f,0x7d007d45000e,0x70007044000e,0x70007044000d,0x70007044000c,0x70007044000b,0x61006143000a,0x610061430009,0x610061430008,0x610061430007,0x4f004f420007,0x4f004f420006,0x4f004f420005,0x4f004f420004,0x380038410004,0x380038410003,0x400002,0x400001,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3d0002,0x3d0003,0x3d0004,0x3c0004,0x3c0005,0x3b0006,0x3b0007,0x3a0007,0x3a0008,0x390009,0x39000a,0x38000a,0x38000b,0x37000c,0x37000d,0x36000d,0x36000e,0x35000f,0x340010,0x340011,0x330011,0x330012,0x320012,0x320113,0x310114]
  | 9 => #[0x310015,0x300115,0x300116,0x2f0117,0x2e0117,0x2e0118,0x2d0119,0x2d011a,0x2c021a,0x2c021b,0x2b021c,0x2a021c,0x2a021d,0x29021e,0x29021f,0x28021f,0x280320,0x270320,0x270221,0x260321,0x260322,0x250323,0x240324,0x230325,0x220426,0x210427,0x210428,0x200428,0x200429,0x1f042a,0x1f042b,0x1e042b,0x1e042c,0x1d052c,0x1d052d,0x1c052e,0x1c052f,0x1b052f,0x1b0630,0x1a0630,0x1a0631,0x190631,0x190632,0x190633,0x180633,0x180634,0x170634,0x170735,0x160736,0x160737,0x150737,0x150838,0x140838,0x140739,0x140839,0x130839,0x13083a,0x13083b,0x12083b,0x12093b,0x12093c,0x11093c,0x11093d,0x110a3d]
  | 10 => #[0x10093d,0x100a3d,0x100a3e,0x30000100b3e,0x3e000c100b3f,0x5b0019100c3f,0x700026100d3f,0x5b001b100d3e,0x6b0023110d3e,0x7c002f110e3e,0x880037120e3e,0x77002d120e3d,0x830035130e3d,0x7e0033140e3c,0x960045150f3c,0x87003c150f3b,0x920043160f3b,0x9c004a170f3b,0x8e0041170f3a,0x980049180f3a,0x950049181039,0x950047190f39,0x9f0051191039,0x9b004f1a1038,0x8d00461a1037,0x98004e1b1037,0xa100551c1037,0x94004c1c1036,0x9d00551c1136,0xa6005c1d1136,0x9900541d1135,0xa3005b1e1135,0x9600521e1134,0xa0005a1f1134,0x9200511f1133,0x9c0059201133,0x990058211132,0x8c004f211131,0x9e005f221231,0x9b005e231230,0x8e005523122f,0x98005d24122f,0x95005c25122e,0x99006226132d,0x90005b27122c,0x96006227132c,0x94006128132b,0x92006129132a,0x9000602a1329,0x8300572a1328,0x9300662b1428,0x87005c2b1427,0x85005c2c1426,0x83005c2d1425,0x82005d2e1424,0x7500522e1423,0x81005d2f1423,0x7400532f1422,0x730053301421,0x780058301521,0x770059311520,0x6a004e31151f,0x77005a32151f,0x6a004f32151e]
  | 11 => #[0x6a005033151d,0x5b004433151c,0x6a005234151c,0x5c004634151b,0x5e004935151a,0x61004d35161a,0x520040351619,0x550043361618,0x440034361617,0x570046371617,0x480039371616,0x4c003d381615,0x3e0031381714,0x430038391713,0x2d0023391612,0x310026391712,0x39002f3a1711,0x23001b3a1710,0x3a170f,0x2f00273b170f,0x14000e3b170e,0x3b170d,0x2a00243c180d,0x900053c180c,0x3c180b,0x3c180a,0x3d180a,0x3d1809,0x3d1808,0x3d1807,0x3e1807,0x3e1806,0x3e1805,0x3e1904,0x3f1903,0x3f1902,0x3f1901,0x3f1900,0x401900,0xd000d401901,0x180018401a02,0x220022401a03,0x2c002b401a04,0x350034401a05,0x3e003c401a06,0x460044401a07,0x4e004c401a08,0x4400403f1a09,0x4e00493f1a0a,0x4e004a3f1b0a,0x5800533f1b0b,0x61005b3f1b0c,0x6900633f1b0d,0x72006b3f1b0e,0x7a00723f1b0f,0x6e00663e1b0f,0x76006e3e1b10,0x7f00753e1b11,0x88007d3e1b12,0x89007e3e1c12,0x9100853e1c13,0x99008c3e1c14,0x8f00823d1c14,0x98008a3d1c15]
  | 12 => #[0xa000913d1c16,0x9f008f3c1c17,0xa800963c1c18,0xb0009c3c1c19,0xb1009d3b1d1a,0xba00a43b1d1b,0xba00a33a1d1c,0xc300aa3a1d1d,0xcb00b13a1d1e,0xc300a9391d1e,0xcc00b0391d1f,0xd400b7391d20,0xd500b6381d21,0xd700b9381e21,0xe000bf381e22,0xd900b9371e22,0xe100c0371e23,0xe300c0361e24,0xeb00c6361e25,0xe500c0351e25,0xee00c6351e26,0xf600cd351e27,0xf000c7341e27,0xfa00d0341f28,0xf400cb331f28,0xfd00d1331f29,0xf700cc321f29,0x10000d2321f2a,0x10800d8321f2b,0x10200d3311f2b,0x10b00d9311f2c,0x10500d4301f2c,0x10e00da301f2d,0x10800d52f1f2d,0x11300df2f202e,0x11700e02e202f,0x11100db2d202f,0x11a00e12d2030,0x12300e72d2031,0x11d00e22c2031,0x12100e42b2032,0x12400e52a2033,0x12700e92a2133,0x12b00eb292134,0x12600e6282134,0x12f00ec282135,0x12a00e8272135,0x13300ee272136,0x12e00e9262136,0x13700ef262137,0x13200eb252137,0x13500ef252237,0x13e00f5252238,0x13900f1242238,0x13400ed232238,0x13d00f3232239,0x13800ef222239,0x14100f522223a,0x13d00f121223a,0x14100f320223b,0x14400f720233b,0x13f00f31f233b,0x14900f91f233c,0x14400f51e233c]
  | 13 => #[0x13f00f11d233c,0x14900f71d233d,0x14400f31c233d,0x14200f41b243d,0x14c00fa1b243e,0x14700f61a243e,0x14300f219243e,0x14800f418243f,0x14b00f918253f,0x14600f517253f,0x14300f017243f,0x14100f116253f,0x13c00ec15253f,0x13700e814253f,0x13b00ec14263f,0x13600e813263f,0x12b00e013263e,0x12500dc12263e,0x12900e012273e,0x12e00e513273e,0x11e00d812273d,0x11200cf12273c,0x11600d312283c,0x10a00ca12283b,0x10600c612273b,0x11000d013283b,0x10400c713283a,0xfe00c3142839,0xf100b9142838,0xf800bf152838,0xef00b9152937,0xe900b5162936,0xdc00aa162935,0xe300b1172935,0xd600a6172934,0xdd00ad182934,0xd000a2182933,0xd300a6182a33,0xcd00a1192a32,0xca009e192932,0xbf0096192a31,0xc7009d1a2a31,0xb900911a2a30,0xc100991b2a30,0xb3008d1b2a2f,0xad00881c2a2e,0x9d007a1c2a2d,0xa700841d2a2d,0x9700761d2a2c,0x9a00791d2b2c,0xa400831e2b2c,0x9400741e2b2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26,0x5f0048232b25,0x450030232b24,0x5c0046242c24,0x40002d242c23,0x370025252c22,0x252c21]
  | 14 => #[0x2c001b262c21,0x1e0010272c20,0x272c1f,0x282c1e,0x292c1d,0x292c1c,0x2a2c1c,0x2a2c1b,0x2b2c1a,0x2b2d1a,0x2b2d19,0x2c2d19,0x2c2d18,0x2d2d17,0x2e2d16,0x2e2d15,0x2f2d15,0x2f2d14,0x302d14,0x302d13,0x312d12,0x322d11,0x322d10,0x332e10,0x332e0f,0x342e0e,0x342e0d,0x352e0d,0x352e0c,0x362e0c,0x362e0b,0x372e0a,0x382e09,0x392e08,0x392e07,0x3a2e06,0x3b2e05,0x3b2f05,0x3c2f04,0x3c2f03,0x3d2f03,0x3d2f02,0x3e2f01,0x3f2f00,0x402f00,0xf000f402f01,0x380038412f01,0x3a0039412f02,0x510051422f03,0x570056422f04,0x570056423004,0x6a0069433005,0x70006f433006,0x7b007a443006,0x80007f443007,0x860084443008,0x90008e453008,0x950093453009,0x9b009845300a,0xa300a046300a,0xa900a646300b,0xaf00ab46300c,0xbc00b847300d,0xc200bd47300e]
  | 15 => #[0xcf00c948300f,0xd500cf483110,0xe100da493111,0xe100d9493011,0xe700df493112,0xf300ea4a3113,0xf900ef4a3114,0xff00f44a3115,0x10a00fe4b3116,0x11001044b3117,0x11601094b3118,0x12101124c3119,0x12701174c311a,0x12e011d4c311b,0x13501234c321c,0x13f012c4d321d,0x14501314d321e,0x14c01364d321f,0x152013b4d3220,0x15901404d3221,0x15c01434e3221,0x16301484e3222,0x169014d4e3223,0x17001524e3224,0x17601574e3225,0x17e015d4e3326,0x18301604e3227,0x18401624e3327,0x18b01664e3328,0x192016b4e3329,0x19801704e332a,0x19f01744e332b,0x1a601794e332c,0x1ac017d4e332d,0x1a9017b4d332d,0x1b0017f4d332e,0x1b701834d332f,0x1bf018a4d3430,0x1c4018c4d3331,0x1c3018c4c3431,0x1ca01904c3432,0x1d101954c3433,0x1d701994c3434,0x1d501964b3434,0x1dc019b4b3435,0x1d901984a3435,0x1e0019c4a3436,0x1e701a14a3437,0x1e4019e493437,0x1ed01a5493538,0x1e801a0483438,0x1ea01a3483538,0x1f101a7483539,0x1ee01a5473539,0x1f601a947353a,0x1f301a646353a,0x1fa01ab46353b,0x1f701a845353b,0x1ff01ac45353c,0x1fc01aa44353c,0x1f901a843353c,0x20101ac43353d,0x1fe01aa42353d,0x20001ad42363d]
  | 16 => #[0x20501af41363e,0x20201ad40363e,0x1ff01aa3f363e,0x20701af3f363f,0x20401ac3e363f,0x20001aa3d363f,0x1fd01a73c363f,0x1fa01a53b363f,0x1f701a23a363f,0x1f601a339373f,0x1f301a038373f,0x1ef019d37373f,0x1ec019b36373f,0x1e1019335373e,0x1de019034373e,0x1da018d33373e,0x1ce018532373d,0x1cb018231373d,0x1cd018531383d,0x1c4017f31383c,0x1bf017a30373c,0x1c1017c30383c,0x1b501732f383b,0x1b101702e383b,0x1a8016a2e383a,0x19c01602d3839,0x193015a2d3838,0x18f01562c3838,0x18601502c3837,0x17901452b3836,0x170013e2b3835,0x17201412b3935,0x168013a2b3934,0x16201332a3834,0x15b012e2a3933,0x15101272a3932,0x148011f2a3931,0x13e01172a3930,0x134010f2a392f,0x125010229392e,0x12a01072a392e,0x12000ff2a392d,0x11b00f929392d,0x11000f129392c,0x11600f62a392c,0x10c00ed2a392b,0x10100e42a392a,0xf600db2a3929,0xeb00d12a3928,0xe000c72a3927,0xd400bd2a3926,0xdd00c62b3a26,0xd100bb2b3a25,0xc400af2b3924,0xc500b02b3a24,0xb900a52b3a23,0xab00992b3a22,0xb400a12c3a22,0xa700952c3a21,0x9900892c3a20,0x8a007b2c3a1f,0x9400852d3a1f,0x8500772d3a1e,0x7500672d3a1d]
  | 17 => #[0x7000642e3a1c,0x5d00512e3a1b,0x46003b2e3a1a,0x58004e2f3a1a,0x4000362f3a19,0x2e00202f3a18,0x2a001d303a17,0x25001a313a16,0x200017313a15,0x1b0013323a14,0x16000f323a13,0x11000b333a12,0xb0007333a11,0x40003333a10,0x40003343a10,0x343a0f,0x353a0f,0x353a0e,0x353a0d,0x363b0d,0x363b0c,0x373a0b,0x373b0b,0x383b0a,0x383b09,0x393b08,0x393b07,0x3a3b07,0x3a3b06,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x3a003a413b02,0x520052423b03,0x580057423b04,0x6b006a433b05,0x7c007b443b06,0x8c008a453b07,0x910090453b08,0xa0009e463b09,0xad00ab473b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xcd00c9493b0d,0xd300ce493b0e,0xd900d44a3b0e,0xdf00da4a3b0f,0xea00e54b3b10,0xf000ea4b3b11,0xf600ef4c3b11,0xfc00f44c3b12,0x10700ff4d3b13,0x11101094e3b14,0x118010f4e3c15,0x11c01134f3c15,0x12201184f3b16]
  | 18 => #[0x12d0122503c17,0x137012b513c18,0x13d0130513b19,0x13d0130513c19,0x1470139523c1a,0x1510142533c1b,0x15b014b543c1c,0x1610150543c1d,0x16b0158553c1e,0x171015d553c1f,0x1750161563c1f,0x17b0166563c20,0x17f0169573c20,0x185016e573c21,0x18e0176583c22,0x194017b583c23,0x198017e593c23,0x19e0182593c24,0x1a7018a5a3c25,0x1ad018f5a3c26,0x1b101925b3c26,0x1b701965b3c27,0x1c0019d5c3c28,0x1c601a25c3c29,0x1c901a55d3c29,0x1d001a95d3c2a,0x1d901b05e3c2b,0x1df01b45e3c2c,0x1e201b75f3c2c,0x1e801bb5f3c2d,0x1ef01bf5f3c2e,0x1f101c1603c2e,0x1f801c5603c2f,0x20101cc613c30,0x20701d0613c31,0x21001d6623c32,0x21701d9623c33,0x21d01dd623c34,0x22001df633c34,0x22601e3633c35,0x22f01e8643c36,0x23601eb643c37,0x23c01ef643c38,0x24301f2643c39,0x24c01f7653c3a,0x24901f5643c3a,0x25201fa653c3b,0x25001f8643c3b,0x25901fd653c3c,0x25701fb643c3c,0x25d01fe643c3d,0x2640201643c3e,0x26201ff633c3e,0x25f01fe623c3e,0x2660201623c3f,0x26401ff613c3f,0x26201fe603c3f,0x25f01fc5f3c3f,0x25d01fb5e3c3f,0x25b01f95d3c3f,0x25401f65d3c3e,0x25201f45c3c3e,0x24f01f25b3c3e,0x24d01f15a3c3e]
  | 19 => #[0x24601ed5a3c3d,0x24401ec593c3d,0x24101ea583c3d,0x23a01e6583c3c,0x23801e4573c3c,0x23601e3563c3c,0x22f01df563c3b,0x22c01dd553c3b,0x22301d7543c3a,0x22001d5533c3a,0x21901d1533c39,0x21601cf523c39,0x20f01cb523c38,0x20d01c8513c38,0x20301c2503c37,0x1fc01bd503c36,0x1f901bb4f3c36,0x1ef01b44e3c35,0x1e501ad4d3c34,0x1e201ab4c3c34,0x1db01a64c3c33,0x1d1019e4b3c32,0x1c701974a3c31,0x1bf01914a3c30,0x1bc018f493c30,0x1b50189493c2f,0x1b20187483c2f,0x1ab0181483c2e,0x1a3017c483c2d,0x1a00179473c2d,0x1990173473c2c,0x1950170463c2c,0x18e016b463c2b,0x1830162453c2a,0x17c015c453c29,0x1770157443b29,0x1710153443c28,0x169014d443c27,0x1640148433b27,0x15d0142433b26,0x15e0143433c26,0x156013d433c25,0x14a0132423b24,0x142012b423b23,0x1360121413b22,0x12f011b413b21,0x1270114413b20,0x1230110403b20,0x11b0109403b1f,0x1130102403b1e,0x10b00fb403b1d,0xfd00ef3f3b1c,0xf500e73f3b1b,0xed00e03f3b1a,0xe500d93f3b19,0xd600cb3e3b18,0xcd00c33e3b17,0xc400bb3e3b16,0xbc00b33e3b15,0xb300ab3e3b14,0xaa00a33e3b13,0xa0009a3e3b12,0x9700913e3b11,0x8e00883e3b10]
  | 20 => #[0x84007f3e3b0f,0x6d00693d3b0e,0x6f006c3e3b0d,0x6500613e3b0c,0x5900563e3b0b,0x4d004b3e3b0a,0x3f003d3e3b09,0x2f002e3e3b08,0x1900183e3b07,0x3e3b06,0x3e3a06,0x3e3b05,0x3e3b04,0x3e3a03,0x3f3a03,0x3f3a02,0x3f3a01,0x12301164a391a,0x151013d4d391f,0x17c0161503824,0x1860169513825,0x18d016e513826,0x1900171523826,0x19a0179533827,0x1a0017e533828,0x1bd019456382b,0x1c7019b57382c,0x1da01a959382e,0x1eb01b45b3730,0x1fb01be5c3732,0x20401c35d3733,0x21801d0603735,0x22101d6613736,0x22a01db623737,0x23301df633738,0x23c01e4643739,0x23a01e1643639,0x24101e364363a,0x24301e565363a,0x24c01e966363b,0x24e01ea67363b,0x25701ee68363c,0x26101f36a363d,0x26601f16a353e,0x27301f66d353f,0x27101f16d343f,0x26b01f06d343e,0x26701ea6c333e,0x26101e96c333d,0x25b01e76c333c,0x25901e66b333c,0x25301e56b333b,0x25001e36a333b,0x24a01e26a333a,0x24201de693339,0x24001da693239,0x23801d7683238,0x22f01d3673237,0x22901d1673236,0x22701d0663236,0x22101cd663235,0x21e01cb653235,0x21801c9653234,0x21401c4643134]
  | 21 => #[0x20e01c1643133,0x20601bd633132,0x1fd01b8623131,0x1f401b3613130,0x1eb01ae60312f,0x1e301a85f312e,0x1dd01a55f312d,0x1d901a05e302d,0x1d4019f5e312c,0x1d1019d5d312c,0x1ca01975d302b,0x1c101915c302a,0x1b8018b5b3029,0x1af01855a3028,0x1a6017e593027,0x1a0017a593026,0x19d0177583026,0x1970173583025,0x18c016b572f24,0x18d016c573024,0x1840165563023,0x1830163562f23,0x17a015c552f22,0x1700154542f21,0x16a0150542f20,0x1610148532f1f,0x1570140522f1e,0x14d0138512f1d,0x1470134512f1c,0x13d012b502f1b,0x13d012a502e1b,0x13301224f2f1a,0x12801184e2e19,0x12201144e2e18,0x118010a4d2e17,0x11201064d2e16,0x10d01014c2e16,0x10700fc4c2e15,0x10200f74b2e15,0xfc00f24b2e14,0xf700ed4b2e13,0xf100e84a2e13,0xeb00e34a2e12,0xe000d8492e11,0xdf00d8492d11,0xd400cd482e10,0xce00c8482e0f,0xc700c1472d0f,0xc100bc472d0e,0xb400af462d0d,0xae00aa462d0c,0xa800a5462d0b,0xa0009d452d0b,0x9a0097452d0a,0x8b0089442d09,0x860084442d08,0x750074432d07,0x6f006e432d06,0x6f006e432c06,0x5c005b422c05,0x460045412c04,0x3f003f412c03,0x390039412c02,0xf000f402c01]
  | 22 => #[0x402c00,0x3f2c00,0x3e2c01,0x3e2c02,0x3e2c03,0x3e2b03,0x3d2b04,0x3d2b05,0x3c2b06,0x3c2b07,0x3c2b08,0x3b2b08,0x3b2b09,0x3b2b0a,0x3b2b0b,0x3b2a0b,0x3a2b0c,0x3a2b0d,0x3a2a0d,0x1c00183a2a0e,0x3700323a2a0f,0x32002c392a10,0x460040392a11,0x57004f392a12,0x65005d392a13,0x720069392a14,0x7e0074392a15,0x710067382a15,0x7d0071382916,0x88007c382917,0x930086382918,0x9e0090382919,0xa8009938291a,0xb200a238291b,0xbc00aa38291c,0xc500b238291d,0xc400b138281d,0xce00ba38291e,0xd700c238291f,0xd600c038281f,0xdf00c8382820,0xe800cf382821,0xf000d6382822,0xf600dc392822,0xff00e2392823,0x10700e9392824,0x10f00ef392825,0x11700f6392826,0x11600f4392726,0x11e00fa392727,0x12b01043a2728,0x132010a3a2729,0x13a01103a272a,0x13f01143b272a,0x14701193b272b,0x14e011f3b272c,0x15801253c262d,0x160012a3c262e,0x164012e3d262e,0x16b01323d262f,0x17301373d2630,0x177013a3e2630,0x17e013f3e2631,0x18501433e2632]
  | 23 => #[0x18701433f2532,0x190014a3f2633,0x192014a402533,0x199014d402534,0x1a30154412535,0x1aa0157412536,0x1ad0159422536,0x1ab0155422436,0x1b7015f432537,0x1bf0160442438,0x1c80165452439,0x1d2016946243a,0x1d5016b47243a,0x1db016d47243b,0x1de016f48243b,0x1dc016a48233b,0x1e5016e49233c,0x1e8016f4a233c,0x1ee01714a233d,0x1f101724b233d,0x1f301744c233d,0x1f4016f4d223d,0x1fa01714d223e,0x1fc01724e223e,0x1ff01734f223e,0x202017450223e,0x208017550223f,0x20a017651223f,0x208016f51213f,0x20a017052213f,0x20d017153213f,0x20f017254213f,0x212017355213f,0x20f016c55203f,0x211016c56203f,0x214016d57203f,0x210016d58203e,0x20e0165581f3e,0x2100166591f3e,0x20d01665a1f3d,0x20f01665b1f3d,0x20a01665b1f3c,0x207015e5b1e3c,0x204015e5c1e3b,0x1ff015e5c1e3a,0x1f901565d1d39,0x1f401565d1d38,0x1ef01565d1d37,0x1e901555d1d36,0x1e2014d5d1c35,0x1dc014d5d1c34,0x1d7014d5d1c33,0x1d2014c5d1c32,0x1cd014c5d1c31,0x1cb01445d1b31,0x1c301435c1b30,0x1bd01435c1b2f,0x1b801435c1b2e,0x1b301435c1b2d,0x1b001425b1b2d,0x1ab01415b1b2c,0x1a601415b1b2b,0x1a401395b1a2b,0x19c01385a1a2a]
  | 24 => #[0x19701385a1a29,0x19201375a1a28,0x18a0136591a27,0x188012e591927,0x1850135591a26,0x17b012c581925,0x176012b581924,0x172012a571924,0x16d0129571923,0x1680128571922,0x1600125561921,0x15a011e561820,0x156011c551820,0x151011b55181f,0x148011754181e,0x144011554181d,0x13b011153181c,0x136010f53181b,0x132010c52181b,0x12d010952181a,0x1240104511819,0x1230101511719,0x11e00ff511718,0x11a00fb501718,0x11500f9501717,0x11000f6501716,0x10b00f24f1716,0x10700f04f1715,0xfd00e84e1714,0xf300e14d1713,0xef00de4d1712,0xe900d94c1712,0xe400d44c1611,0xda00cc4b1610,0xd500c94b160f,0xcf00c34a160f,0xca00c04a160e,0xbf00b649160d,0xbb00b349160c,0xb300ab48150c,0xaf00a948160b,0xa3009e47160a,0xa3009d47150a,0x960092461509,0x92008e461508,0x890085451508,0x850082451507,0x81007e451506,0x760074441506,0x660064431505,0x620061431504,0x620061431404,0x4f004f421403,0x380038411402,0x380038411401,0x401400,0x3f1400,0x3e1401,0x3d1401,0x3d1402,0x3c1303,0x3b1304,0x3b1305,0x3a1305]
  | 25 => #[0x3a1306,0x391307,0x391308,0x381308,0x381309,0x37130a,0x36120b,0x36120c,0x35120c,0x35120d,0x34120d,0x34120e,0x33120f,0x331210,0x321110,0x321211,0x311212,0x311112,0x301113,0x301114,0x2f1114,0x2f1115,0x2e1116,0x2e1117,0x2d1117,0x2d1018,0x2c1019,0x2b101a,0x2b101b,0x2a101c,0x2a101d,0x29101e,0x28101f,0x280f1f,0x280f20,0x270f21,0x270f22,0x260f22,0x260f23,0x260f24,0x260e24,0x250f25,0x250e26,0x240e26,0x240e27,0x240e28,0x230e28,0x230e29,0x230e2a,0x230d2a,0x220d2b,0x220d2c,0x220d2d,0x210d2e,0x360010210d2f,0x4f001e210d30,0x3d0012210c30,0x54001f210c31,0x400013200c31,0x570020200c32,0x69002a200c33,0x59001f200b33,0x6a0028200b34,0x790031200b35]
  | 26 => #[0x870038200b36,0x93003f200b37,0x92003b200a38,0x9c0040210a38,0xa60046210a39,0xb1004a210a3a,0xa4003f21093a,0xba004f210a3b,0xb6004822093b,0xbf004c22093c,0xc6005023093c,0xcf005323093d,0xc1004723083d,0xc8004b24083d,0xd0004d24083e,0xd7005025083e,0xdd005326083e,0xcf004726073e,0xd6004926073f,0xdd004c27073f,0xe3004e28073f,0xd9004429063f,0xdf00462a063f,0xe500472b063f,0xeb00492c063f,0xdf003e2d053f,0xe5003f2e053f,0xe500402f053e,0xd7003330043e,0xdc003431043e,0xdd003532043d,0xe2003633043d,0xe3003634043c,0xcc002834033c,0xd1002935033c,0xd6002a36033c,0xd3002a36033b,0xd8002a37033b,0xba001c37023b,0xd4002a37033a,0xd9002a38033a,0xbc001c38023a,0xc0001c39023a,0xbe001c390239,0xc2001d3a0239,0xc0001d3a0238,0xc5001d3b0238,0xc2001d3b0237,0x99000e3c0137,0x98000e3c0136,0x9c000e3d0136,0x9b000e3d0135,0x9e000e3e0135,0x9d000e3e0134,0x3e0034,0xa0000e3f0133,0x3f0033,0x400032,0x400031,0x380038410031,0x380038410030,0x38003841002f,0x4f004f42002f,0x4f004f42002e]
  | 27 => #[0x61006143002d,0x61006143002c,0x61006143002b,0x70007044002b,0x70007044002a,0x700070440029,0x7d007d450028,0x7d007d450027,0x7d007d450026,0x890089460024,0x980089460116,0x970089460115,0x950089460114,0x940089460113,0x920089460112,0x8a007d450112,0x89007d450111,0x87007d450110,0x85007d45010f,0x8d007d45020f,0x8a007d45020e,0x7e007044020d,0x7b007044020c,0x79007044020b,0x76007044020a,0x6b006143020a,0x6a0061430309,0x670061430308,0x630061430207,0x57004f420307,0x54004f420306,0x51004f420305,0x4f004f420304,0x3b0038410304,0x380038410303,0x110010400302,0xa0009400401,0x400400,0x3f0400,0x3e0401,0x3e0402,0x3d0403,0x3d0404,0x3c0404,0x3c0505,0x3c0506,0x3b0507,0x3a0508,0x390509,0x39050a,0x39060a,0x38060b,0x38060c,0x37060d,0x36060e,0x36060f,0x35060f,0x350610,0x350611,0x340611,0x330612,0x330712,0x330713,0x320714]
  | 28 => #[0x320715,0x310715,0x310716,0x300717,0x2f0817,0x2f0818,0x2e0819,0x2e081a,0x2d081a,0x2d081b,0x2c081c,0x2b081c,0x2b081d,0x2a081e,0x2a081f,0x29091f,0x290920,0x280920,0x280921,0x270921,0x270922,0x260923,0x250924,0x250a24,0x240a25,0x240925,0x230a26,0x220a27,0x220a28,0x210a29,0x200a2a,0x200b2a,0x1f0b2b,0x1e0b2c,0x1d0b2d,0x1c0b2e,0x1c0b2f,0x1b0b2f,0x1b0c30,0x1a0c30,0x1a0c31,0x190c31,0x190c32,0x190c33,0x180c33,0x180d33,0x180d34,0x170d34,0x170d35,0x160d36,0x160d37,0x150d37,0x150e37,0x34000c150e38,0x140e38,0x3d000f140e39,0x190003130e39,0x440012130e3a,0x59001f130f3a,0x6f002b130f3b,0x4c0016120e3b,0x600022120f3b,0x74002e120f3c,0x660025110f3c]
  | 29 => #[0x87003b11103d,0x7b003310103d,0x8c003d10103e,0x98004710113e,0xa7005110113f,0xb1005a10123f,0xbb006310133f,0xc3006911133f,0xb6006111133e,0xbe006712133e,0xc7006f12143e,0xce007513143e,0xc2006d13143d,0xca007314143d,0xbd006b14143c,0xc5007115143c,0xcd007915153c,0xc8007716153b,0xd0007d17153b,0xcb007b18153a,0xcd0081191639,0xc70079191539,0xd500871a1639,0xc9007f1a1638,0xd100851b1638,0xc5007d1b1637,0xcd00831c1637,0xc900811d1636,0xce00881d1736,0xca00861e1735,0xbf007e1e1734,0xc600851f1734,0xc30083201733,0xca0089211733,0xbf0081211732,0xbb0080221731,0xc00086221831,0xbd0084231830,0xb9008324182f,0xc1008a25182f,0xb6008125182e,0xbe008826182e,0xb3008026182d,0xbb008727182d,0xb0007f27182c,0xb4008427192c,0xb1008228192b,0xae008129192a,0xab00802a1929,0xa8007f2b1928,0xa0007a2b1a27,0x9e00792c1a26,0x9a00752c1926,0x9c00782d1a25,0x9900782e1a24,0x8d006e2e1a23,0x9700772f1a23,0x8b006d2f1a22,0x8a006d301a21,0x8d0071301b21,0x8b0070311b20,0x8a0071321b1f,0x7e0066321b1e,0x7d0066331b1d]
  | 30 => #[0x70005b331b1c,0x7c0067341b1c,0x70005c341b1b,0x70005d351b1a,0x720060351c1a,0x650054351c19,0x650055361c18,0x570048361c17,0x660058371c17,0x58004b371c16,0x5b004e381c15,0x4c0040381c14,0x4f0044391c13,0x3f0035391c12,0x410038391d12,0x46003d3a1d11,0x34002d3a1d10,0x1a00133a1d0f,0x3c00353b1d0f,0x2800223b1d0e,0x3b1d0d,0x33002e3c1d0d,0x1d00193c1d0c,0x3c1d0b,0x3c1d0a,0x1800153d1e0a,0x3d1e09,0x3d1e08,0x3d1e07,0x3e1e07,0x3e1e06,0x3e1e05,0x3e1e04,0x3f1e03,0x3f1e02,0x3f1f02,0x3f1f01,0x3f1f00,0x401f00,0xe000e401f01,0x190019401f02,0x230023401f03,0x2d002c401f04,0x2d002d402004,0x370036402005,0x40003e402006,0x490047402007,0x51004f402008,0x5a0057402009,0x62005e40200a,0x6a006640200b,0x72006d40200c,0x7b007540210d,0x83007c40210e,0x7700713f210e,0x7f00783f210f,0x8800803f2110,0x9000873f2111,0x98008e3f2112,0xa000953f2113,0x9f00933e2114,0xa8009b3e2215,0xb000a23e2216,0xb800a93e2217]
  | 31 => #[0xb000a13d2217,0xb800a83d2218,0xc000af3d2219,0xc800b53d221a,0xc000ae3c221a,0xc900b53c221b,0xd100bc3c221c,0xd200bd3c231c,0xd300bd3b231d,0xdb00c43b231e,0xe300ca3b231f,0xdd00c43a231f,0xe500cb3a2320,0xed00d13a2321,0xe700cb392321,0xef00d2392322,0xf100d2382323,0xf300d4382423,0xfb00db382424,0xfd00dc372425,0x10500e2372426,0x10800e3362427,0x11000e9362428,0x10b00e4352428,0x11300ea352429,0x10d00e5342429,0x11600eb34242a,0x11800ee34252a,0x11b00ef33252b,0x11900ed33242b,0x12300f633252c,0x11e00f132252c,0x12600f732252d,0x12100f231252d,0x12a00f931252e,0x12d00fa30252f,0x12800f52f252f,0x13300ff2f2630,0x13701002e2631,0x13400fd2e2531,0x13a01022d2632,0x13e01042c2633,0x14201062b2634,0x13d01012a2634,0x14601082a2635,0x1410103292635,0x14a010a292636,0x14d010d292736,0x1480109282736,0x151010f282737,0x14c010b272737,0x1550111272738,0x151010d262738,0x155010f252739,0x151010b242739,0x15a011124273a,0x15d011524283a,0x158011123283a,0x161011723283b,0x15d011422283b,0x158011021283b,0x161011621283c,0x15d011220283c,0x158010e1f283c]
  | 32 => #[0x16501181f293d,0x16001141e293d,0x15d01111e283d,0x15c01111d293d,0x16501171d293e,0x16101131c293e,0x15c010f1b293e,0x16101121a293f,0x16401161a2a3f,0x1600112192a3f,0x15b010e182a3f,0x157010a172a3f,0x15a010e172b3f,0x155010a162b3f,0x1500106152b3f,0x14600fe152b3e,0x14400fe142c3e,0x13900f5142c3d,0x12e00ed142c3c,0x12200e5142c3b,0x12600e8142d3b,0x11a00df142d3a,0x12000e4152d3a,0x11400db152d39,0x10800d2152d38,0xfc00c8152d37,0xff00cc152e37,0x10500d1162e37,0xf600c4162d36,0xf900c7162e36,0xec00bd162e35,0xf300c3172e35,0xe600b8172e34,0xec00bf182e34,0xe000b4182e33,0xd900af192e32,0xcc00a4192e31,0xd600ae1a2f31,0xc6009f1a2e30,0xd000aa1b2f30,0xc2009e1b2f2f,0xbc00991c2f2e,0xad008c1c2f2d,0xb600941d2f2d,0xa700871d2f2c,0xb000901e2f2c,0xa000821e2f2b,0x9a007d1f2f2a,0x8c00711f3029,0x96007b203029,0x820068202f28,0x85006b203028,0x7e0066213027,0x770060223026,0x71005b233025,0x5a0046233024,0x6a0055243024,0x52003f243023,0x4a0038253022,0x230015253021,0x450035263121,0x3d002d273120,0x27301f,0x8000527311f]
  | 33 => #[0x5000328311e,0x1000129311d,0x29311c,0x2a311c,0x2a311b,0x2b311a,0x2b3119,0x2c3119,0x2c3118,0x2d3117,0x2e3116,0x2e3115,0x2f3215,0x2f3214,0x303214,0x303213,0x313212,0x323211,0x323210,0x333210,0x33320f,0x34320e,0x35320d,0x35320c,0x36320c,0x37320b,0x37330a,0x38330a,0x383309,0x393308,0x3a3307,0x3a3306,0x3b3305,0x3c3304,0x3c3303,0x3d3303,0x3d3302,0x3e3301,0x3f3300,0x403300,0xf000f403301,0x380038413401,0x3a003a413402,0x520051423403,0x570057423404,0x6a006a433405,0x70006f433406,0x7b007a443406,0x810080443407,0x870085443408,0x90008e453408,0x960094453409,0xa400a246340a,0xaa00a746340b,0xb700b447340c,0xbe00ba47350d,0xca00c648350e,0xd000cb48340f,0xd000cb48350f,0xdd00d7493510,0xe300dc493511,0xee00e74a3512,0xf500ec4a3513,0x10000f74b3514]
  | 34 => #[0x10600fc4b3515,0x10c01014b3516,0x11101064c3516,0x117010b4c3517,0x11d01114c3518,0x128011a4d3519,0x12f01204d361a,0x13501254d361b,0x13501254d351b,0x13c012b4d361c,0x14601344e361d,0x14c01394e361e,0x153013e4e361f,0x15901434e3620,0x15d01474f3620,0x164014c4f3621,0x16a01514f3622,0x17001564f3623,0x177015b4f3624,0x17e01604f3625,0x1880168503626,0x18401654f3626,0x18e016d503627,0x18f016e503727,0x1960173503728,0x19c0178503729,0x1a3017d50372a,0x1aa018150372b,0x1b0018650372c,0x1b401884f372d,0x1bb018c4f372e,0x1c201914f372f,0x1c901964f3730,0x1cf019a4f3731,0x1d5019e4e3832,0x1d3019c4e3732,0x1dc01a34e3833,0x1e301a74e3834,0x1e001a54d3834,0x1e701a94d3835,0x1ee01ad4d3836,0x1eb01ab4c3836,0x1f201af4c3837,0x1fa01b44c3838,0x1f701b14b3838,0x1fe01b64b3839,0x1fb01b34a3839,0x20301b84a383a,0x20001b549383a,0x20901bc49393b,0x20601ba48393b,0x20b01bc47393c,0x20801ba46393c,0x21001be46393d,0x20d01bc45393d,0x20a01ba44393d,0x21201be44393e,0x20f01bc43393e,0x20d01ba42393e,0x21201bc41393f,0x21101bd403a3f,0x20c01b83f393f,0x20e01ba3f3a3f,0x20b01b83e3a3f]
  | 35 => #[0x20801b53d3a3f,0x20501b33c3a3f,0x20201b03b3a3f,0x1fe01ae3a3a3f,0x1fb01ab393a3f,0x1f801a8383a3f,0x1f001a3383a3e,0x1ed01a1373a3e,0x1ea019e363a3e,0x1de0196353a3d,0x1e00198353b3d,0x1dc0196343b3d,0x1db0193343a3d,0x1d90193333b3d,0x1d1018d333b3c,0x1cd018a323b3c,0x1c50184323b3b,0x1c10181313b3b,0x1b9017b313b3a,0x1b50178303b3a,0x1ac0172303b39,0x1a9016e2f3b39,0x1a001682f3b38,0x19c01652e3b38,0x193015e2e3b37,0x18a01572e3b36,0x18601542d3b36,0x17d014d2d3b35,0x17f014f2d3c35,0x17601482d3c34,0x17401462d3b34,0x168013d2c3c33,0x15f01352c3c32,0x156012e2c3c31,0x14c01262c3c30,0x13e011a2b3c2f,0x13401122b3c2e,0x12a01092b3c2d,0x12001012b3c2c,0x11600f82b3c2b,0x10c00ef2b3c2a,0x10100e62b3c29,0x10700ec2c3c29,0xfc00e32c3c28,0xf200d92c3c27,0xe700d02c3c26,0xdb00c62c3c25,0xd000bb2c3c24,0xcb00b82d3c23,0xbf00ad2d3c22,0xb300a12d3c21,0xa500952d3c20,0xa100922e3c1f,0xa300932e3d1f,0x9500862e3d1e,0x8400772e3c1d,0x8100752f3d1c,0x6f00642f3c1b,0x5e00532f3d1a,0x6d0062303d1a,0x5a0050303d19,0x420039303d18,0x3d0035313d17,0x370027313d16]
  | 36 => #[0x320024323d15,0x2e0021323d14,0x28001d333d13,0x230019333d12,0x1d0015343d11,0x170010343d10,0x11000c353d0f,0x90007363d0e,0x20001363d0d,0x373d0c,0x373d0b,0x383d0a,0x383d09,0x393d08,0x3a3d07,0x3b3d06,0x3b3d05,0x3c3d04,0x3c3d03,0x3d3d03,0x3d3d02,0x3e3d01,0x3e3d00,0x3f3d00,0x403d00,0x100010403d01,0x3a003a413d02,0x520052423d03,0x580058423d04,0x6b006b433d05,0x7c007b443d06,0x8c008b453d07,0x920090453d08,0xa0009e463d09,0xae00ab473d0a,0xb400b1473d0b,0xbb00b8483d0b,0xc100bd483d0c,0xcd00ca493e0d,0xd300cf493e0e,0xd900d54a3d0e,0xdf00da4a3d0f,0xe500e04b3e0f,0xeb00e64b3e10,0xf600f04c3d11,0x10200fb4d3e12,0x10801004d3e13,0x10c01054e3d13,0x113010a4e3e14,0x11d01144f3e15,0x128011e503e16,0x1320127513e17,0x138012c513e18,0x1420136523e19,0x148013b523e1a,0x14c013f533e1a,0x1530144533e1b,0x1560148543e1b,0x15c014d543e1c,0x1660155553e1d,0x16c015a553e1e,0x1760163563e1f,0x17a0166573e1f,0x180016b573e20]
  | 37 => #[0x1890173583e21,0x1900178583e22,0x193017b593e22,0x1990180593e23,0x1a301885a3e24,0x1ac018f5b3e25,0x1b201945b3e26,0x1bb019b5c3e27,0x1c501a35d3e28,0x1cb01a75d3e29,0x1ce01aa5e3e29,0x1d401ae5e3e2a,0x1dd01b55f3e2b,0x1e401ba5f3e2c,0x1e701bc603e2c,0x1ed01c0603e2d,0x1f601c7613e2e,0x1fc01cb613e2f,0x20501d2623e30,0x20c01d6623e31,0x20f01d8633e31,0x21501dc633e32,0x21e01e2643e33,0x22401e5643e34,0x22b01e9643e35,0x22d01eb653e35,0x23401ef653e36,0x23a01f2653e37,0x23d01f4663e37,0x24301f7663e38,0x24a01fb663e39,0x25101fe663e3a,0x2570201663e3b,0x25e0204663e3c,0x2650207663e3d,0x26b020a663e3e,0x2690209653e3e,0x270020b653e3f,0x26e020a643e3f,0x26c0207643d3f,0x26b0208633e3f,0x26a0205633d3f,0x2680204623d3f,0x2690207623e3f,0x2650202613d3f,0x2630201603d3f,0x26101ff5f3d3f,0x25a01fc5f3d3e,0x25801fa5e3d3e,0x25601f95d3d3e,0x24c01f45c3d3d,0x24a01f25b3d3d,0x24101ed5a3d3c,0x23e01eb593d3c,0x23501e5583d3b,0x23201e3573d3b,0x22b01e0573d3a,0x22901dd563d3a,0x21f01d7553d39,0x21601d1543d38,0x21301cf533d38,0x20901c9523d37,0x20201c4523d36,0x20001c2513d36]
  | 38 => #[0x1f901bd513d35,0x1f601bb503d35,0x1ec01b44f3d34,0x1e201ad4e3d33,0x1d801a54d3d32,0x1ce019e4c3d31,0x1c701994c3d30,0x1c601974c3c30,0x1c401964b3d30,0x1bc01914b3d2f,0x1b8018c4a3c2f,0x1b101874a3c2e,0x1b201894a3d2e,0x1a80181493d2d,0x1a7017f493c2d,0x19c0176483c2c,0x1950171483c2b,0x191016e473c2b,0x18a0168473c2a,0x1830163473c29,0x17f015f463c29,0x178015a463c28,0x16d0150453c27,0x166014a453c26,0x15a0141443c25,0x153013b443c24,0x1470131433c23,0x140012a433c22,0x1380124433c21,0x1340120423c21,0x12c0119423c20,0x1250113423c1f,0x1180108413c1e,0x1110101413c1d,0x10400f5403c1c,0xfc00ee403c1b,0xf400e7403c1a,0xec00e0403c19,0xe400d9403c18,0xdd00d23f3c18,0xd500cb3f3c17,0xcc00c33f3c16,0xcc00c23f3b16,0xc400bb3f3c15,0xbb00b43f3c14,0xb200ab3f3b13,0xa900a33f3b12,0x7a00763e3b0e,0x3f3b04,0x3f3b03,0x3f3b02,0x3f3b01,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x4f004e413905,0x570056413906,0x5f005e413907,0x670065413908,0x730071423908,0x7a0078423909,0x82007f42390a]
  | 39 => #[0x93009043390b,0x9a009743390c,0xa1009d43390d,0xa800a443390e,0xb000ac44390e,0xb700b244390f,0xbe00b9443910,0xc500bf453910,0xcb00c5453811,0xd200cb453812,0xdf00d8463813,0xe600de463814,0xf300e9473815,0xf900ef473816,0x10500fa483817,0x10c0100483818,0x118010b493819,0x12301154a381a,0x129011a4a381b,0x13001204a381c,0x13b012a4b381d,0x14601334c381e,0x150013c4d381f,0x15701424d3820,0x15601404d3720,0x161014b4e3821,0x16b01524f3722,0x17101574f3723,0x17b015f503724,0x1850168513725,0x18c016c513726,0x18f0170523726,0x1960174523727,0x1990177533727,0x1a0017c533728,0x1a90184543729,0x1b3018b55372a,0x1b9019055372b,0x1bc019256372b,0x1c3019756372c,0x1c6019957372c,0x1cc019e57372d,0x1cb019c57362d,0x1ce019e58362d,0x1d501a258362e,0x1d701a559362e,0x1de01a959362f,0x1e701af5a3630,0x1ea01b25b3630,0x1f001b55b3631,0x1f901bb5c3632,0x20201c15d3633,0x20c01c65e3634,0x21501cc5f3635,0x21601cb603535,0x21d01d1603636,0x22001d3613636,0x21f01d0613536,0x22501d3613537,0x22701d5623537,0x22e01d8623538,0x23001d9633538,0x23701dc633539,0x23901de643539]
  | 40 => #[0x23f01e064353a,0x24201e265353a,0x24a01e566353b,0x24b01e367343b,0x25301e967353c,0x25401e768343c,0x25a01e868343d,0x25c01ea69343d,0x26401ed6a343e,0x26501e96b333e,0x26b01eb6b333f,0x26d01ec6c333f,0x26f01ed6d333f,0x26e01e86d323f,0x26801e76d323e,0x26501e66c323e,0x25f01e56c323d,0x25e01e06c313d,0x25801df6c313c,0x25501de6b313c,0x24f01dc6b313b,0x24d01db6a313b,0x24701da6a313a,0x23f01d7693139,0x23d01d2693039,0x23501cf683038,0x22c01cc673037,0x22601ca673036,0x22401c9663036,0x21e01c6663035,0x21b01c5653035,0x21501c2653034,0x21101bd642f34,0x20d01be643033,0x20301b7632f32,0x1fa01b2622f31,0x1f201ad612f30,0x1e901a9602f2f,0x1e001a35f2f2e,0x1da01a05f2f2d,0x1d6019b5e2e2d,0x1d1019b5e2f2c,0x1cf01985d2f2c,0x1c701935d2e2b,0x1bf018d5c2e2a,0x1b601875b2e29,0x1ad01815a2e28,0x1a4017a592e27,0x19e0177592e26,0x19b0174582e26,0x1950170582e25,0x18b0167572d24,0x18b0169572e24,0x1820162562e23,0x1810160562d23,0x1780159552d22,0x16f0152542d21,0x169014d542d20,0x15f0146532d1f,0x156013e522d1e,0x14c0136512d1d,0x1460131512d1c,0x13c0129502d1b,0x13b0128502c1b]
  | 41 => #[0x131011f4f2c1a,0x12701174e2c19,0x12101124e2c18,0x11701094d2c17,0x11101044d2c16,0x10c00ff4c2c16,0x10600fb4c2c15,0x10100f64b2c15,0xfb00f14b2c14,0xf600ec4b2c13,0xf000e74a2c13,0xea00e24a2c12,0xdf00d7492c11,0xde00d6492b11,0xd300cb482b10,0xcd00c6482b0f,0xc600c0472b0f,0xc000bb472b0e,0xb300ae462b0d,0xad00a9462b0c,0xa800a4462b0b,0xa0009c452b0b,0x9a0097452b0a,0x8b0088442b09,0x8b0088442a09,0x850083442b08,0x750073432b07,0x6f006e432a06,0x5c005b422a05,0x460045412a04,0x3f003f412a03,0x390039412a02,0xf000f402a01,0x402a00,0x3f2a00,0x3f2900,0x3e2901,0x3e2902,0x3e2903,0x3d2904,0x3d2905,0x3c2906,0x3c2907,0x3c2908,0x3b2808,0x3b2909,0x3b290a,0x3b280b,0x3a280c,0x3a280d,0x1700123a280e,0x34002f3a280f,0x2e0028392810,0x43003c392811,0x54004c392812,0x62005a392813,0x610058392713,0x6e0064392714,0x7a0070392715,0x6d0063382715,0x7a006e382716,0x860079382717,0x910083382718,0x9b008d382719]
  | 42 => #[0xa6009638271a,0xae009d38261b,0xb800a538261c,0xc100ad38261d,0xca00b538261e,0xd300bc38261f,0xdc00c4382620,0xe500cb382621,0xed00d2382622,0xf200d6392522,0xfc00de392623,0x10200e3392524,0x10a00e9392525,0x11200ef392526,0x11a00f5392527,0x12701003a2528,0x12d01023a2429,0x12f01053a2529,0x137010b3a252a,0x13a010c3b242a,0x14101113b242b,0x14901163b242c,0x155011f3c242d,0x15c01243c242e,0x16001283d242e,0x167012c3d242f,0x16f01303d2430,0x17101303e2330,0x17801343e2331,0x17f01383e2332,0x183013c3f2332,0x18a013f3f2333,0x18e0142402333,0x1940146402334,0x19f014c412335,0x19c0147412235,0x1a3014a412236,0x1a6014d422236,0x1b00152432237,0x1ba0157442238,0x1c4015b452239,0x1c10156452139,0x1cb015a46213a,0x1cd015c47213a,0x1d4015e47213b,0x1d7015f48213b,0x1e0016249213c,0x1e0015e4a203c,0x1e6015f4a203d,0x1e901614b203d,0x1ec01624c203d,0x1ee01634d203d,0x1f401644d203e,0x1f701654e203e,0x1f4015e4e1f3e,0x1f7015f4f1f3e,0x1f90160501f3e,0x1ff0161501f3f,0x2020161511f3f,0x2040162521f3f,0x202015b521e3f,0x204015b531e3f,0x207015c541e3f,0x209015c551e3f]
  | 43 => #[0x20b015d561e3f,0x2080155561d3f,0x20b0155571d3f,0x2080155581d3e,0x20a0155591d3e,0x207014d591c3e,0x204014d5a1c3d,0x207014d5b1c3d,0x202014d5b1c3c,0x1fc01445c1b3b,0x1f701445c1b3a,0x1f401445d1b39,0x1ef01445d1b38,0x1ec013b5d1a38,0x1e7013b5d1a37,0x1e2013b5d1a36,0x1da01325d1935,0x1dd013b5d1a35,0x1d501325d1934,0x1d001325d1933,0x1cb01325d1932,0x1c601325d1931,0x1c4012d5d1831,0x1bc01285c1830,0x1b701285c182f,0x1b201285c182e,0x1ad01285c182d,0x1aa01285b182d,0x1a501285b182c,0x1a001285b182b,0x19e01235b172b,0x196011e5a172a,0x191011e5a1729,0x18c011e5a1728,0x184011d591727,0x180011d591726,0x177011d581725,0x1750114581625,0x1710113581624,0x16d0113571624,0x1690113571623,0x1640113571622,0x15b0111561621,0x1550109561520,0x1530110551620,0x14e010f55161f,0x144010654151e,0x140010554151d,0x137010253151c,0x132010153151b,0x12e00ff52151b,0x12a00fe52151a,0x12100f9511519,0x11f00f5511419,0x11b00f3511418,0x11600f0501418,0x11200ef501417,0x10d00ed501416,0x10800e94f1416,0x10400e84f1415,0xfb00e14e1414,0xf100db4d1413,0xec00d84d1412,0xe700d34c1412]
  | 44 => #[0xe200cf4c1311,0xd700c74b1310,0xd300c54b130f,0xcd00bf4a130f,0xc900bc4a130e,0xbe00b349130d,0xb900b049130c,0xb200a948130c,0xae00a648130b,0xa2009c47130a,0x950090461209,0x91008d461208,0x880084451208,0x840080451207,0x80007d451206,0x750073441206,0x650064431205,0x610061431204,0x610061431104,0x4f004f421203,0x380038411202,0x380038411101,0x401100,0x3f1100,0x3e1101,0x3d1101,0x3d1102,0x3c1003,0x3b1004,0x3b1005,0x3a1005,0x3a1006,0x391007,0x391008,0x381008,0x381009,0x37100a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x330f0f,0x330f10,0x320e10,0x320f11,0x310f12,0x310e12,0x300e13,0x300e14,0x2f0e14,0x2f0e15,0x2e0e16,0x2e0e17,0x2d0e17,0x2d0d18,0x2c0d19,0x2b0d1a,0x2b0d1b,0x2a0d1c,0x2a0d1d,0x290d1e,0x280d1f]
  | 45 => #[0x280c1f,0x280c20,0x270c21,0x270c22,0x260c22,0x260c23,0x260c24,0x260b24,0x250b25,0x250b26,0x240b26,0x240b27,0x240b28,0x230b28,0x230b29,0x230b2a,0x230a2a,0x220a2b,0x220a2c,0x220a2d,0x210a2e,0x21092e,0x210a2f,0x210930,0x210931,0x200931,0x200932,0x230005200933,0x200833,0x180002200834,0x3c000c200835,0x510015200836,0x62001c200837,0x5a0016200738,0x69001d210738,0x760022210739,0x82002721073a,0x6b001a21063a,0x77001f21063b,0x83002322063b,0x8d002722063c,0x96002b23063c,0xa0002e23063d,0x89002123053d,0x92002524053d,0x9b002724053e,0xa3002b25053e,0x8a001d25043e,0x93002026043e,0x9a002226043f,0xa2002427043f,0xaa002728043f,0x94001b29033f,0x9c001d2a033f,0xa3001f2b033f,0x7c00112b023f,0xaa00212c033f,0x8500122c023f,0x8c00142d023f,0x9300152e023f,0x9600162f023e,0x65000830013e,0x6d000931013e,0x71000a32013d]
  | 46 => #[0x33003d,0x78000b33013d,0x34003c,0x35003c,0x36003c,0x36003b,0x37003b,0x37003a,0x38003a,0x39003a,0x390039,0x3a0039,0x3a0038,0x3b0038,0x3b0037,0x3c0037,0x3c0036,0x3d0036,0x3d0035,0x3e0035,0xa80089460123,0xc70089460223,0xc40089460222,0xc20089460221,0xc00089460220,0xbd008946021f,0xbb008946021e,0xc7008946031e,0xc4008946031d,0xb6008946021c,0xc1008946031c,0xbe008946031b,0xbb008946031a,0xb80089460319,0xb50089460318,0xb20089460317,0xb80089460417,0xb40089460416,0xb10089460415,0xad0089460414,0xaa0089460413,0xa70089460412,0x9f007d450412,0x9b007d450411,0x98007d450410,0x95007d45040f,0x97007d45050f,0x94007d45050e,0x87007044050d,0x83007044050c,0x80007044050b,0x7c007044050a,0x73006143060a,0x6f0061430609,0x6b0061430608,0x680061430607,0x5a0050420607,0x57004f420606,0x53004f420605,0x50004f420604,0x3d003a410604,0x390038410603,0x130012400602,0xb000b400701]
  | 47 => #[0x400700,0x3f0700,0x3e0701,0x3e0702,0x3e0802,0x3d0803,0x3d0804,0x3c0804,0x3c0805,0x3c0806,0x3b0807,0x3a0808,0x390809,0x39080a,0x39090a,0x38090b,0x38090c,0x37090d,0x36090e,0x36090f,0x35090f,0x350910,0x350a11,0x340a11,0x330912,0x330a12,0x330a13,0x320a14,0x320a15,0x310a15,0x310a16,0x300a17,0x2f0b17,0x2f0b18,0x2e0b19,0x2e0b1a,0x2d0b1a,0x2d0b1b,0x2c0b1c,0x2b0b1c,0x2b0b1d,0x2a0b1e,0x2a0b1f,0x290c1f,0x290c20,0x280c21,0x250d24,0x240d25,0x230d26,0x220d27,0x220d28,0x210d29,0x200d2a,0x200e2a,0x1f0e2b,0x1e0e2c,0x1d0e2d,0x1c0e2e,0x1c0f2f,0x1b0f2f,0x1b0e2f,0x1b0f30,0x1a0f30,0x1a0f31]
  | 48 => #[0x190f31,0x190f32,0x190f33,0x180f33,0x181033,0x290009181034,0x171034,0x33000d171035,0x3c0011161036,0x580021161037,0x440015151037,0x560021151137,0x6c002f151138,0x5d0025141138,0x720032141139,0x640028131139,0x78003513113a,0x84003f13123a,0x94004a13123b,0x7d003812113b,0x89004212123b,0x99004c12123c,0x8f004411123c,0xa8005811133d,0x9e005110133d,0xad005a10133e,0xb6006310143e,0xc4006c10143f,0xcc007410153f,0xd3007c10163f,0xda008111163f,0xce007911163e,0xd6007f12163e,0xdc008612173e,0xe3008c13173e,0xd8008413173d,0xdf008a14173d,0xd3008214173c,0xda008815173c,0xe0008f15183c,0xdb008c16183b,0xe2009217183b,0xde009018183a,0xd9008e191839,0xe6009a1a1939,0xda00921a1938,0xe100981b1938,0xd600901b1937,0xdd00961c1937,0xd900941d1936,0xde009a1d1a36,0xd900981e1a35,0xd500921e1935,0xce00901e1a34,0xd500961f1a34,0xd10094201a33,0xd9009a211a33,0xcd0092211a32,0xca0090221a31,0xce0096221b31,0xca0094231b30,0xc60092241b2f,0xce0099251b2f,0xc30090251b2e]
  | 49 => #[0xca0097261b2e,0xbf008f261b2d,0xc70096271b2d,0xbc008d271b2c,0xbf0091271c2c,0xbc0090281c2b,0xb9008e291c2a,0xb6008d2a1c29,0xb3008c2b1c28,0xa700822b1c27,0xa500812c1c26,0xa500842d1d25,0xa300832e1d24,0x9700792e1d23,0xa000822f1d23,0x9500782f1d22,0x930077301d21,0x910077311d20,0x8f0077321d1f,0x92007a321e1f,0x86006f321e1e,0x85006f331e1d,0x780064331e1c,0x84006f341e1c,0x770064341e1b,0x770065351e1a,0x6a0059351e19,0x6a005b361e18,0x5c004e361e17,0x6d005e371f17,0x5f0052371f16,0x610055381f15,0x520047381f14,0x55004b391f13,0x45003c391f12,0x4a00413a1f11,0x3800313a1f10,0x24001d3a200f,0x41003a3b200f,0x2e00293b200e,0xe000a3b200d,0x3800333c200d,0x24001f3c200c,0x3c200b,0x3c200a,0x1c00193d200a,0x3d2009,0x3d2008,0x3d2107,0x3e2107,0x3e2106,0x3e2105,0x3e2104,0x3f2103,0x3f2102,0x3f2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x1a0019402202,0x240024402203,0x2e002d402204,0x370036402205]
  | 50 => #[0x40003f402206,0x490048402207,0x4a0048402307,0x520050402308,0x5b0058402309,0x63006040230a,0x6c006840230b,0x74006f40230c,0x7c007740230d,0x84007e40230e,0x7800723f230e,0x81007a3f230f,0x82007b3f240f,0x8a00833f2410,0x92008a3f2411,0x9a00913f2412,0xa200983f2413,0xa200973e2414,0xaa009e3e2415,0xb200a53e2416,0xba00ac3e2417,0xb200a43d2417,0xbb00ac3d2518,0xc300b33d2519,0xc200b23d2419,0xcc00ba3d251a,0xc400b33c251a,0xcc00ba3c251b,0xd500c13c251c,0xd600c13b251d,0xde00c83b251e,0xe600ce3b251f,0xe100ca3a261f,0xe900d13a2620,0xf000d53a2521,0xeb00d1392621,0xf400d8392622,0xf600d9382623,0xfe00df382624,0x10100e0372625,0x10900e7372626,0x10c00e8362627,0x11600f1362728,0x11000ec352728,0x11900f2352729,0x11300ed342729,0x11c00f334272a,0x11f00f533272b,0x12700fb33272c,0x12200f632272c,0x12b00fd32272d,0x12500f831272d,0x130010131282e,0x134010330282f,0x12f00fe2f282f,0x13701052f2830,0x13b01072e2831,0x13f01082d2832,0x143010a2c2833,0x145010e2c2933,0x14901102b2934,0x147010c2b2834,0x145010b2a2934,0x14d01122a2935]
  | 51 => #[0x149010e292935,0x1520114292936,0x14d0110282936,0x1560116282937,0x1510112272937,0x15b0118272938,0x1560114262938,0x15d011a252a39,0x1590116242a39,0x162011c242a3a,0x15d0118232a3a,0x167011f232a3b,0x162011b222a3b,0x15e0117212a3b,0x167011d212a3c,0x165011d202b3c,0x15e01161f2a3c,0x16101191f2b3c,0x16a01201f2b3d,0x166011c1e2b3d,0x16101181d2b3d,0x16b011f1d2b3e,0x167011b1c2b3e,0x16201171b2b3e,0x165011b1b2c3e,0x16a011e1a2c3f,0x166011a192c3f,0x1610116182c3f,0x15d0112172c3f,0x1600115172d3f,0x15b0111162d3f,0x156010d152d3f,0x14c0106152d3e,0x14f0109152e3e,0x14a0105142e3e,0x13f00fd142e3d,0x13400f4142e3c,0x13700f8142f3c,0x12b00ef142f3b,0x12800ec142e3b,0x12000e6142f3a,0x12500eb152f3a,0x11a00e2152f39,0x10e00d9152f38,0x10200cf152f37,0x10500d2153037,0x10b00d8163037,0xfc00cb162f36,0xfe00ce163036,0xf200c4163035,0xf800ca173035,0xeb00bf173034,0xf200c5183034,0xe500ba183033,0xdf00b6193032,0xd200aa193031,0xdc00b41a3131,0xcb00a61a3030,0xd500b01b3130,0xc800a41b312f,0xc1009f1c312e,0xb300921c312d,0xbb009a1d312d,0xac008d1d312c]
  | 52 => #[0xb500961e312c,0xa600881e312b,0xa000831f312a,0x8f00741f3129,0x99007e203129,0x88006f203128,0x8b0072203228,0x84006c213227,0x7d0067223226,0x770061233225,0x61004d233224,0x70005b243224,0x5a0047243223,0x520040253222,0x310021253221,0x490039263221,0x410031273220,0x10000b27321f,0x19001027331f,0x15000e28331e,0x11000b29331d,0xe000929331c,0xe00092a331c,0xa00062a331b,0x600032b331a,0x100012b3319,0x100012c3319,0x2c3318,0x2d3317,0x2e3316,0x2e3315,0x2f3315,0x2f3314,0x303314,0x303313,0x313412,0x323411,0x323410,0x333410,0x33340f,0x34340e,0x35340d,0x35340c,0x36340c,0x37340b,0x37340a,0x38340a,0x383409,0x393408,0x3a3507,0x3a3506,0x3b3405,0x3b3505,0x3c3504,0x3c3503,0x3d3503,0x3d3502,0x3e3501,0x3f3500,0x403500,0xf000f403501,0x380038413501,0x3a003a413502,0x520051423503]
  | 53 => #[0x570057423504,0x6b006a433605,0x71006f433606,0x7b007a443506,0x810080443607,0x870086443608,0x91008f453608,0x960094453609,0xa500a246360a,0xab00a846360b,0xb800b447360c,0xbe00ba47360d,0xcb00c648360e,0xd100cb48360f,0xdd00d7493610,0xe300dc493611,0xef00e74a3612,0xf500ed4a3613,0x10000f74b3614,0x10100f84b3714,0x10700fd4b3715,0x10d01034b3716,0x11201074c3716,0x118010d4c3717,0x11f01124c3718,0x129011c4d3719,0x13001214d371a,0x13601264d371b,0x13c012c4d371c,0x14701354e371d,0x14d013a4e371e,0x154013f4e371f,0x15a01444e3720,0x15e01484f3720,0x164014d4f3721,0x165014e4f3821,0x16c01534f3822,0x17201584f3823,0x179015d4f3824,0x17f01624f3825,0x189016b503826,0x18601674f3826,0x1900170503827,0x1970174503828,0x19d0179503829,0x1a4017e50382a,0x1ab018350382b,0x1b1018850382c,0x1b5018a4f382d,0x1bc018e4f382e,0x1c301934f382f,0x1c401954f392f,0x1cb019a4f3930,0x1d2019e4f3931,0x1d601a04e3932,0x1dd01a54e3933,0x1e401a94e3934,0x1e101a74d3934,0x1e801ab4d3935,0x1ef01b04d3936,0x1ed01ad4c3936,0x1f401b24c3937,0x1fb01b64c3938,0x1f801b44b3938]
  | 54 => #[0x20101bb4b3a39,0x1fe01b84a3a39,0x1fd01b64a3939,0x20601bd4a3a3a,0x20301ba493a3a,0x20a01bf493a3b,0x20801bd483a3b,0x20c01bf473a3c,0x20a01bd463a3c,0x21101c1463a3d,0x20f01bf453a3d,0x20c01bd443a3d,0x21401c1443a3e,0x21101bf433a3e,0x20e01bd423a3e,0x21301bf413a3f,0x21201c0403b3f,0x20f01bd3f3b3f,0x20c01bb3e3b3f,0x20901b83d3b3f,0x20601b63c3b3f,0x20301b33b3b3f,0x20001b03a3b3f,0x1fd01ae393b3f,0x1fa01ab383b3f,0x1f201a6383b3e,0x1ef01a3373b3e,0x1eb01a1363b3e,0x1e2019b353c3d,0x1de0198343c3d,0x1db0195333c3d,0x1d20190333c3c,0x1cf018c323c3c,0x1c60187323c3b,0x1c30184313c3b,0x1ba017d313c3a,0x1b7017a303c3a,0x1ae0174303c39,0x1aa01712f3c39,0x1a2016a2f3c38,0x19e01672e3c38,0x19501602e3c37,0x18c015a2e3c36,0x18801562d3c36,0x14e01282c3d30,0x13f011c2b3d2f,0x13601132b3d2e,0x12c010b2b3d2d,0x12201032b3d2c,0x11700fa2b3d2b,0x10d00f12b3d2a,0x10200e82b3d29,0x10800ee2c3d29,0xfe00e42c3d28,0xf300db2c3d27,0xe800d12c3d26,0xdd00c72c3d25,0xd100bd2c3d24,0xcd00b92d3d23,0xc100ae2d3d22,0xb400a32d3d21,0xa700972d3d20,0x8600782e3d1d,0x7100652f3d1b]
  | 55 => #[0x3a3e07,0x3b3e05,0x3c3e04,0x3d3e02,0x3e3e01,0x3f3e00,0x403e00,0x100010403e01,0x3a003a413e02,0x520052423e03,0x580058423e04,0x6b006b433e05,0x7d007c443e06,0x8c008b453e07,0x920090453e08,0xa0009e463e09,0xae00ac473e0a,0xb400b1473e0b,0xbb00b8483e0b,0xc100be483e0c,0xda00d54a3e0e,0xdf00db4a3e0f,0xf700f04c3e11,0x10d01054e3e13,0x24901f8663d39,0x24f01fb663d3a,0x25601fe663d3b,0x25d0201663d3c,0x2630204663d3d,0x26a0207663d3e,0x2680206653d3e,0x26e0208653d3f,0x23301e3583c3b,0x22a01dd573c3a,0x21e01d5553c39,0x21401cf543c38,0x21201cd533c38,0x20801c6523c37,0x20101c2523c36,0x1fe01c0513c36,0x1f701bb513c35,0x1f501b9503c35,0x1eb01b24f3c34,0x1e101ab4e3c33,0x1d701a44d3c32,0x1cd019c4c3c31,0x1c201944b3c30,0x1bb018f4b3c2f,0x17e015e463b29,0x16c014f453b27,0x1650149453b26,0x159013f443b25,0x1520139443b24,0x147012f433b23,0x13f0129433b22,0x1380123433b21,0x133011f423b21,0x12c0118423b20,0x1240112423b1f,0x1180107413b1e,0x1100100413b1d,0x10300f4403b1c,0xfb00ed403b1b,0xf300e6403b1a]
  | 56 => #[0xeb00df403b19,0xe300d8403b18,0xdc00d23f3b18,0xd400ca3f3b17,0xcb00c23f3a16,0xc300bb3f3b15,0xbb00b33f3b14,0xb200aa3f3a13,0xa900a23f3a12,0xa000993e3a12,0x9700913e3a11,0x8d00883e3a10,0x83007f3e3a0f,0x7900753e3a0e,0x6f006b3e3a0d,0x6400613e3a0c,0x5900563e3a0b,0x4c004a3e3a0a,0x3f003d3e3a09,0x2f002d3e3a08,0x1800173e3a07,0x3e3a05,0x3f3a04,0x3f3900,0x403800,0xf000f403801,0x1c001c403802,0x270027403803,0x470047413804,0x4f004e413805,0x570056413806,0x5f005d413807,0x730071423808,0x7a0078423809,0x82007f42380a,0x8b008943380a,0x92009043380b,0x9a009643380c,0xa900a544380d,0xb000ab44380e,0xbe00b945380f,0xc500bf453810,0xcb00c5453711,0xd900d2463812,0xdf00d7463713,0xe500dd473713,0xeb00e3473714,0xf700ee483715,0xfe00f4483716,0x10a00fe493717,0x1100104493718,0x11c010e4a3719,0x12201144a371a,0x12d011e4b371b,0x13801274c371c,0x13f012d4c371d,0x14901364d371e,0x16e0156503722,0x16e0154503622,0x1740159503623,0x17e0161513624,0x1820165523624,0x188016a523625,0x1920171533626]
  | 57 => #[0x1980176533627,0x19b0179543627,0x1a2017e543628,0x1ab0185553629,0x1af0188563629,0x1b5018c56362a,0x1be019357362b,0x1c5019857362c,0x1c8019a58362c,0x1d101a159362d,0x1da01a75a362e,0x1e001a95a352f,0x1e201ac5b352f,0x1e901af5b3530,0x1eb01b25c3530,0x1f201b55c3531,0x1fb01bb5d3532,0x1fe01bd5e3532,0x20401c15e3533,0x20601c35f3533,0x20d01c65f3534,0x20f01c8603534,0x21801cd613535,0x22101d2623536,0x22601d2623437,0x22a01d7633537,0x23101d8643438,0x23a01dc653439,0x24001de65343a,0x24201e066343a,0x24d01e568343b,0x25401e469333c,0x25601e869343c,0x25a01e669333d,0x25d01e76a333d,0x26301e86a333e,0x26b01e76c323f,0x26601e26d313e,0x26401e16c313e,0x25401d96b303c,0x24e01d86b303b,0x24b01d76a303b,0x24501d56a303a,0x24301d469303a,0x23b01d1683039,0x23201ce673038,0x22801c7662f37,0x22201c5662f36,0x21a01c1652f35,0x21701c0642f35,0x20901b9632f33,0x20001b5622f32,0x1f801b0612f31,0x1f001ab612e30,0x1ee01a8602e30,0x1e501a45f2e2f,0x1df01a15f2e2e,0x1dc019e5e2e2e,0x1cd01965d2e2c,0x1c501905c2e2b,0x1bc018a5b2e2a,0x1b301845a2e29,0x1b201825a2d29,0x1a9017c592d28]
  | 58 => #[0x1a30178592d27,0x19f0175582d27,0x19a0172582d26,0x196016f572d26,0x190016b572d25,0x1870164562d24,0x17e015d552d23,0x1740156542d22,0x165014a532d20,0x1640149532c20,0x15b0141522c1f,0x1510139512c1e,0x1470131502c1d,0x141012c502c1c,0x13701244f2c1b,0x12d011b4e2c1a,0x12201124d2c19,0x11d010d4d2c18,0x11201044c2c17,0x10c00fe4c2b16,0x10100f54b2b15,0xf600eb4a2b14,0xf000e64a2b13,0xea00e0492b13,0xe400db492b12,0xd800d1482b11,0xb900b4462b0e,0xa600a2452b0c,0x9f009c452a0b,0x91008e442a0a,0x7b0079432a08,0x750073432a07,0x620061422a06,0x3f003f412903,0x1a001a402a02,0xf000e402901,0x402900,0x3d2806,0x3c2807,0x3c2808,0x3c2809,0x3b280a,0x3b280c,0x2500203b280d,0x13000f3a270e,0x46003f3a2710,0x55004e3a2711,0x63005b3a2712,0x6f00663a2713,0x86007a392716,0x900084392717,0x9b008d392718,0x99008b392618,0xa30094392619,0xad009d39261a,0xb600a539261b,0xc000ad39261c,0xc900b539261d,0xd200bc39261e,0xda00c339261f,0xe800cf3a2520,0xf800dc3a2522,0x10000e23a2523,0x10800e83a2524]
  | 59 => #[0x11600f33b2525,0x11d00f93b2526,0x11c00f73b2426,0x12500ff3b2527,0x12d01043b2528,0x13001063c2428,0x137010b3c2429,0x13f01113c242a,0x14b011a3d242b,0x152011e3d242c,0x15901233d242d,0x15d01273e242d,0x165012b3e242e,0x167012c3f232e,0x16e01303f232f,0x17501343f2330,0x1790137402330,0x180013b402331,0x18a0141412332,0x1910145412333,0x1940147422333,0x1990147422234,0x1a3014c432235,0x1ad0151442236,0x1b00153452236,0x1b60156452237,0x1c0015b462238,0x1be0156462138,0x1c10158472138,0x1c7015a472139,0x1ca015b482139,0x1d0015d48213a,0x1d3015f49213a,0x1da016149213b,0x1dc01624a213b,0x1da015c4a203b,0x1dd015e4b203b,0x1e3015f4b203c,0x1e501604c203c,0x1f101644e203d,0x1f401654f203d,0x1f1015e4f1f3d,0x1fc0161511f3e,0x1ff0162521f3e,0x2070163531f3f,0x20e015d571e3f,0x20d0155581d3f,0x2100156591d3f,0x21201565a1d3f,0x20d01565a1d3e,0x20a014d5a1c3e,0x20c014d5b1c3e,0x20f014d5c1c3e,0x209014d5c1c3d,0x20c014d5d1c3d,0x207014d5d1c3c,0x20401445d1b3c,0x1fe01445d1b3b,0x20101445e1b3b,0x1fc01445e1b3a,0x1f4013b5e1a39,0x1ef013b5e1a38,0x1f1013b5f1a38,0x1ec013b5f1a37]
  | 60 => #[0x1e7013b5f1a36,0x1df01385f1935,0x1d801325e1934,0x1d301325e1933,0x1ce01325e1932,0x1c901325e1931,0x1c601325e1831,0x1c201325e1830,0x1bf012d5d1830,0x1ba012d5d182f,0x1b5012d5d182e,0x1b0012d5d182d,0x1a801285c182c,0x1a301285c182b,0x1a101285c172b,0x19901235b172a,0x19401235b1729,0x188011e5a1727,0x186011d5a1627,0x183011e5a1726,0x1790118591625,0x16c0113581623,0x15f0112571621,0x14d010755151f,0x148010755151e,0x12500fc521519,0xf600df4e1413,0xb200a848120c,0xa2009b47120a,0x9e0098471209,0x4f004f421103,0x380038411102,0x380f08,0x370f0a,0x320e11,0x310e13,0x2d0d19,0x2c0d1a,0x2b0d1c,0x2a0c1d,0x2a0d1e,0x270c23,0x260b25,0x250b27,0x240b29,0x240b2a,0x240a2a,0x230a2b,0x230a2c,0x230a2d,0x220a2e,0x22092e,0x220a2f,0x220930,0x1f0004220931,0x3f000f220932,0x540019220933,0x3a000c220833,0x500015220834,0x61001d220835,0x6f0024220836,0x590017220736,0x7c002a220837,0x68001d220737]
  | 61 => #[0x750023220738,0x810028220739,0x8c002d230739,0x96003123073a,0x82002423063a,0x8d002823063b,0x96002c24063b,0x9f002f24063c,0xa8003325063c,0xb0003525063d,0x9b002825053d,0xa4002b26053d,0xb3003027053e,0x9b002327043e,0xa3002528043e,0xb1002929043f,0xb8002b2a043f,0xbe002d2b043f,0xb100222d033f,0xb700232e033f,0xbd00252f033f,0x9a00162f023f,0xa1001830023f,0xa7001831023f,0xa3001831023e,0xa9001932023e,0x74000a32013e,0x7b000b33013e,0x81000c34013e,0x7e000c34013d,0x84000c35013d,0x35003d,0x89000d36013d,0x37003c,0x38003c,0x39003b,0x3a003b,0x3a003a,0x3b003a,0x3c0039,0x3c0038,0x3d0038,0x3e0037,0x3f0036,0x400035,0x400034,0x380038410034,0x380038410033,0x4f004f420032,0x4f004f420031,0x610061430031,0x610061430030,0x61006143002f,0x70007044002f,0x70007044002e,0x70007044002d,0x7d007d45002d,0x7d007d45002c,0x7d007d45002b,0x89008946002a,0x890089460029,0x890089460028,0x890089460027,0x940094470027]
  | 62 => #[0x940094470026,0x940094470025,0x940094470024,0x940094470023,0x940094470022,0x940094470021,0x9e009e480020,0x9e009e48001f,0x9e009e48001e,0x9e009e48001d,0x9e009e48001c,0x94009447001c,0x9e009e48001b,0x94009447001a,0x940094470019,0x940094470018,0x940094470017,0x9f0094470116,0x9d0094470115,0x940094470015,0x9c0094470114,0x910089460111,0x8f0089460110,0x8d008946010f,0x88007d45020d,0x85007d45020c,0x760070440309,0x650061430307,0x380038410302,0x3d0402,0x3b0506,0x3a0507,0x38060a,0x37060c,0x320713,0x300716,0x2f0717,0x2e0818,0x2d071a,0x2c081b,0x2a081d,0x29081f,0x260922,0x250923,0x240a24,0x230925,0x220a26,0x210a28,0x200a29,0x1f0a2a,0x1f0b2a,0x1e0b2b,0x1d0b2c,0x170c34,0x5e001f130e3b,0x790030110f3d,0x6c0028100f3d,0xba006011123f,0xcb006f12133f,0xc6006d13133e,0xd6007b14143e,0xd1007915143d,0xcd007716143c,0xdb008517153c]
  | 63 => #[0xd7008318153b,0xd3008119153a,0xcf00801a1539,0xd600851b1539,0xdc008c1b1639,0xd8008b1c1638,0xd400891d1637,0xdb008f1e1637,0xd000881e1636,0xdd00941f1736,0xd2008c1f1735,0xd4008c201635,0xce008b201734,0xd50091211734,0xd20090221733,0xce008e231732,0xc30087231731,0xc8008c231831,0xd00093241831,0xc5008b241830,0xcc0091251830,0xc9009026182f,0xc6008f27182e,0xc3008e28182d,0xb8008628182c,0xc4009229192c,0xb9008a29192b,0xc100912a192b,0xb600892a192a,0xb400882b1929,0xbc008f2c1929,0xb100872c1928,0xaf00862d1927,0xa4007e2d1926,0xad00862e1926,0xa500812e1a25,0xae00892f1a25,0xa300812f1a24,0xa10080301a23,0x9f0080311a22,0x940077311a21,0x930077321a20,0x920077331a1f,0x95007a331b1f,0x890071331b1e,0x880071341b1d,0x880072351b1c,0x7c0068351b1b,0x7c0069361b1a,0x70005e361b19,0x710060371b18,0x640055371b17,0x740065381c17,0x68005a381c16,0x6a005d391c15,0x5d0051391c14,0x5300493a1c12,0x44003b3a1c11,0x57004e3b1c11,0x4a00423b1c10,0x43003d3c1d0e,0x2e00293d1d0b,0x1600133d1d0a,0x3d1d09]
  | 64 => #[0x3d1d08,0x1700153e1d08,0x3f1e04,0x3f1e01,0x3f1e00,0x360035401f05,0x3f003e401f06,0x480046401f07,0x4700453f2009,0x52004e3f200a,0x5b00573f200b,0x6400603f200c,0x6d00683f200d,0x7600703f200e,0x7e00773f200f,0x7c00743e2110,0x85007c3e2111,0x8e00843e2112,0x96008c3e2113,0x9500893d2114,0x9e00913d2115,0xa600983d2116,0xae00a03d2117,0xa700983c2217,0xb000a03c2218,0xb800a73c2219,0xb800a63b221a,0xc100ae3b221b,0xc900b53b221c,0xc200ad3a221c,0xca00b43a221d,0xd300bb3a221e,0xd600bd39231f,0xde00c4392320,0xe000c5382321,0xe800cc382322,0xe200c5372322,0xeb00cc372323,0xed00cd362324,0xf500d4362325,0xf100d0352425,0xfa00d7352426,0x10200de352427,0xfc00d8342427,0x10500df342428,0xff00d9332428,0x10800e0332429,0x10b00e132242a,0x10e00e231242b,0x11600e931242c,0x11300e730252c,0x11c00ed30252d,0x11a00ea30242d,0x11f00ef2f252e,0x12300f12e252f,0x12600f22d2530,0x12f00f92d2531,0x12a00f42c2531,0x12e00f62b2532,0x13700fc2b2533,0x13400fb2a2633,0x13800fd292634,0x13300f9282634,0x13d00ff282635]
  | 65 => #[0x1410101272636,0x13c00fd262636,0x1450103262637,0x14000ff252637,0x1430103252737,0x14c0109252738,0x1470105242738,0x14c0107232739,0x151010922273a,0x14c010521273a,0x155010c21273b,0x151010820273b,0x153010c20283b,0x14f01071f283b,0x155010a1f273c,0x154010a1e283c,0x14f01061d283c,0x159010d1d283d,0x15401091c283d,0x14f01041b283d,0x159010b1b283e,0x158010b1a293e,0x153010719293e,0x15d010e19293f,0x158010a18293f,0x154010617293f,0x1520106162a3f,0x14d0102152a3f,0x14800fd142a3f,0x14b0101142b3f,0x14100fa142b3e,0x13c00f5132b3e,0x13100ed132b3d,0x13400f1132c3d,0x12800e8132c3c,0x11d00df132c3b,0x11100d6132c3a,0x11700dc142c3a,0x10b00d2142c39,0x10e00d6142d39,0x10200cc142d38,0xe900b9162d35,0xf000c0172d35,0xe300b5172d34,0xea00bb182d34,0xdd00b0182d33,0xd300ab1a2e31,0xcd00a71b2e30,0xbf009b1b2e2f,0xb900961c2e2e,0xaa00891c2e2d,0xb300911d2e2d,0xa400841d2e2c,0x89006e1f2f29,0x940078202f29,0x7b0063212f27,0x74005d222f26,0x6d0057232f25,0x570042232f24,0x410030263021,0x380028273020,0x28301e,0x29301d,0x29301c]
  | 66 => #[0x2a301c,0x2a301b,0x2b301a,0x2c3018,0x2f3115,0x2f3114,0x303114,0x313113,0x313112,0x323112,0x323111,0x333110,0x34310f,0x34310e,0x35310d,0x37320a,0x38320a,0x383209,0x393208,0x3a3207,0x3a3206,0x3b3205,0x3c3204,0x3c3203,0x3d3203,0x3d3202,0x3f3200,0x380038413301,0x3a003a413302,0x520051423303,0x570057423304,0x6a006a433305,0x70006f433306,0x7b007a443306,0x81007f443307,0x870085443308,0x90008e453308,0x960094453309,0x9c009945330a,0xb000ac46330c,0xbd00b947340d,0xc400bf47340e,0xd600d0483410,0xe200db493411,0xe800e1493412,0xf400ec4a3413,0xfa00f14a3414,0x10000f64a3415,0x10c01014b3416,0x11201064b3417,0x119010c4b3518,0x12301154c3419,0x12401164c3519,0x12a011b4c351a,0x13001204c351b,0x13b012a4d351c,0x141012f4d351d,0x14801344d351e,0x14e01394d351f,0x155013e4d3520,0x15901424e3520,0x15f01474e3521,0x165014c4e3522,0x16c01514e3523]
  | 67 => #[0x17301564e3524,0x179015b4e3525,0x17a015c4e3625,0x18101614e3626,0x18701664e3627,0x18e016b4e3628,0x19501704e3629,0x19b01754e362a,0x1a2017a4e362b,0x1a9017e4e362c,0x1b001834e362d,0x1b401854d362e,0x1ba018a4d362f,0x1c1018e4d3630,0x1c801934d3631,0x1ca01954d3731,0x1ce01974c3732,0x1d5019b4c3733,0x1dc01a04c3734,0x1d9019d4b3734,0x1e001a24b3735,0x1e401a44a3736,0x1eb01a84a3737,0x1e901a6493737,0x1f001aa493738,0x1ed01a8483738,0x1f401ac483739,0x1f901ae47373a,0x1fa01b147383a,0x1f601ac46373a,0x1ff01b346383b,0x1fc01b145383b,0x20401b545383c,0x20101b344383c,0x20601b543383d,0x20301b342383d,0x20801b541383e,0x20601b340383e,0x20201b03f383e,0x20701b23e383f,0x20601b33d393f,0x20401b03d383f,0x20301b03c393f,0x20001ae3b393f,0x1fd01ab3a393f,0x1f901a839393f,0x1f601a638393f,0x1f301a337393f,0x1f001a036393f,0x1e5019935393e,0x1e1019634393e,0x1de019333393e,0x1d6018d33393d,0x1d2018b32393d,0x1d4018d323a3d,0x1d1018a313a3d,0x1c80184313a3c,0x1c50181303a3c,0x1b801782f3a3b,0x1b501752e3a3b,0x1ac016f2e3a3a,0x1a8016c2d3a3a,0x19f01652d3a39,0x197015f2d3a38]
  | 68 => #[0x193015b2c3a38,0x18a01542c3a37,0x181014e2c3a36,0x17d014a2b3a36,0x17301432b3a35,0x16a013c2b3a34,0x15c01302a3a33,0x15301292a3a32,0x14b01232a3b31,0x14001192a3a30,0x141011b2a3b30,0x13701132a3b2f,0x12d010b2a3b2e,0x12301022a3b2d,0x11900fa2a3b2c,0x10f00f12a3b2b,0x10400e82a3b2a,0xf900de2a3b29,0xee00d52a3b28,0xe300cb2a3b27,0xde00c72b3b26,0xd300bd2b3b25,0xc700b22b3b24,0xba00a72b3b23,0xc200af2c3b23,0xb600a32c3b22,0xa800972c3b21,0x9b008a2c3b20,0xa400942d3b20,0x9600872d3b1f,0x8700792d3b1e,0x7600692d3b1d,0x8300752e3b1d,0x7200652e3b1c,0x5f00532e3b1b,0x5a00502f3b1a,0x4200392f3b19,0x3d0034303b18,0x300022303b17,0x2b001e313b16,0x27001b313b15,0x2d0020313c15,0x28001c323c14,0x1c0014323b13,0x1d0015333c12,0x170010333c11,0xb0007343b10,0x11000c343c10,0xa0007343c0f,0xa0007353c0f,0x30002353c0e,0x353c0d,0x363c0d,0x363c0c,0x373c0b,0x383c0a,0x383c09,0x393c08,0x393c07,0x3a3c07,0x3a3c06,0x3b3c05,0x3c3c04,0x3c3c03]
  | 69 => #[0x3d3c03,0x3d3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x580057423c04,0x6b006b433c05,0x770076443c05,0x7c007b443c06,0x8c008b453c07,0x9a0099463c08,0xa0009e463c09,0xae00ab473c0a,0xb400b1473c0b,0xbb00b8483c0b,0xc000bd483c0c,0xcd00c9493c0d,0xd300ce493c0e,0xd900d54a3c0e,0xdf00da4a3c0f,0xe500e04b3c0f,0xeb00e54b3c10,0xf600f04c3c11,0x10100fa4d3c12,0x10700ff4d3c13,0x10c01044e3c13,0x11201094e3c14,0x127011d503c16,0x1310126513c17,0x1410134523c19,0x14b013d533c1a,0x1550146543c1b,0x1650154553c1d,0x16f015c563c1e,0x1790164573c1f,0x1880171583c21,0x1920179593c22,0x1a101855a3c24,0x1ba01995c3c27,0x1c301a05d3c28,0x1d301ac5e3c2a,0x1dc01b25f3c2b,0x1eb01bd603c2d,0x1fa01c8613c2f,0x20301ce623c30,0x20a01d2623c31,0x21301d8633c32,0x21901db633c33,0x22901e5643c35,0x23801ed653c37,0x23f01f1653c38,0x24501f4653c39,0x25f0200653c3d,0x2680202633c3f,0x25001f15c3b3e,0x24e01f05b3b3e,0x24501eb5a3b3d,0x24201e9593b3d,0x24001e7583b3d]
  | 70 => #[0x23901e4583b3c,0x23701e2573b3c,0x22d01dc563b3b,0x22b01da553b3b,0x22401d6553b3a,0x22101d4543b3a,0x21801ce533b39,0x21501cc523b39,0x20e01c8523b38,0x20b01c6513b38,0x20201c0503b37,0x1fa01bb503b36,0x1f801b94f3b36,0x1f101b44f3b35,0x1ee01b24e3b35,0x1e401ab4d3b34,0x1da01a44c3b33,0x1d3019f4c3b32,0x1d0019c4b3b32,0x1c501954a3b31,0x1be01904a3b30,0x1bb018d493b30,0x1b40188493b2f,0x1a90180483b2e,0x1a2017a483b2d,0x19f0177473b2d,0x19e0176473a2d,0x194016f463b2c,0x18c0168463a2b,0x181015f453a2a,0x17a0159453a29,0x1760156443a29,0x16f0150443a28,0x167014a443a27,0x15c0140433a26,0x155013a433a25,0x14d0134433a24,0x1490130423a24,0x141012a423a23,0x13a0124423a22,0x1360120413a22,0x12e0119413a21,0x1260113413a20,0x122010e403a20,0x11a0108403a1f,0x1120101403a1e,0x10a00fa403a1d,0x10400f53f3a1d,0xfc00ee3f3a1c,0xf400e73f3a1b,0xec00df3f3a1a,0xe400d83f3a19,0xd500ca3e3a18,0xcc00c23e3a17,0xc400ba3e3a16,0xc300ba3e3916,0xbb00b23e3a15,0xb200aa3e3a14,0xa800a13e3913,0x9f00993e3912,0x9600903e3911,0x8d00873e3910,0x82007c3d3910,0x83007e3e390f]
  | 71 => #[0x7900753e390e,0x60005d3d390d,0x6400603e390c,0x5800553e390b,0x4c004a3e390a,0x3e003c3e3909,0x2e002d3e3908,0x1700163e3907,0x3e3906,0x3e3905,0x3e3904,0x3e3903,0x3f3903,0x3f3902,0x3f3901,0x3f3800,0x400040413a03,0x470047413a04,0x6c006b423a07,0x8c0089433a0a,0x9c0099443a0b,0xa2009f443a0c,0xa900a6443a0d,0xb800b3453a0e,0xbe00ba453a0f,0xcc00c6463a10,0xd300cc463a11,0xd900d3463a12,0xdf00d9473a12,0xe600de473a13,0xe600de473913,0xf200ea483a14,0xf900f0483a15,0x10400fa493916,0x10b0100493917,0x116010a4a3918,0x11d01104a3919,0x12101144b3919,0x128011a4b391a,0x13301244c391b,0x13901294c391c,0x14401334d391d,0x14b01384d391e,0x14f013c4e391e,0x15501414e391f,0x15f014a4f3920,0x16a0153503921,0x1700158503922,0x174015b513922,0x17a0160513923,0x1840169523924,0x18e0171533925,0x1940176533926,0x1980179543926,0x19d017c543827,0x1a10180553927,0x1a80185553928,0x1b0018b563829,0x1ba019257382a,0x1c0019757382b,0x1c3019958382b,0x1ca019e58382c,0x1cd01a059382c,0x1d301a559382d]
  | 72 => #[0x1d601a75a382d,0x1dc01ab5a382e,0x1df01ae5b382e,0x1e601b25b382f,0x1ef01b85c3830,0x1f201ba5d3830,0x1f801be5d3831,0x20101c45e3832,0x20a01ca5f3833,0x21301d0603834,0x21201cd603734,0x21c01d5613835,0x21b01d2613735,0x22401d8623736,0x22d01dc633737,0x23501e1643738,0x23e01e6653739,0x24701ea66373a,0x25001ee67373b,0x25201ef68373b,0x25801f268373c,0x25901ef69363c,0x26a01f66b363e,0x27201f96c363f,0x24601df68333a,0x24501e167343a,0x23b01da663339,0x23201d6653338,0x22c01d4653337,0x22901d2643337,0x22301cf643336,0x21b01cb633335,0x21801c9623335,0x21201c6623334,0x21001c3623234,0x20901c1613333,0x1ff01ba603232,0x1f601b45f3231,0x1ed01af5e3230,0x1e401aa5d322f,0x1de01a65d322e,0x1db01a45c322e,0x1d501a05c322d,0x1d2019e5b322d,0x1cc019a5b322c,0x1c901985a322c,0x1c301945a322b,0x1c201925a312b,0x1b9018b59312a,0x1b00185583129,0x1a6017e573128,0x19d0177563127,0x1970173563126,0x1940170553126,0x18e016c553125,0x1840164543124,0x17a015d533123,0x1730157533022,0x1710155523122,0x16b0150523121,0x1600147513020,0x156013f50301f,0x14c01364f301e,0x14601324f301d]
  | 73 => #[0x13c01294e301c,0x13601244e301b,0x13101204d301b,0x12b011b4d301a,0x12101124c3019,0x11601084b3018,0x11001034b3017,0x10400f94a3016,0x10400f84a2f16,0xfe00f34a2f15,0xf900ee492f15,0xf200e8492f14,0xe700de482f13,0xe000d8482f12,0xd400cd472f11,0xce00c7472f10,0xc100bb462f0f,0xb400af452f0e,0xad00a9452f0d,0x980095442e0b,0x820080432e09,0x6a0068422e07,0x4d004d412e05,0x3f2d01,0x3e2d04,0x3d2d06,0x3d2d07,0x3c2c08,0x3c2c09,0x3c2c0a,0x1c00193c2c0b,0x3b2c0c,0x2b00273b2c0d,0x40003b3b2c0e,0x50004a3b2c0f,0x5d00573b2c10,0x5b00543a2c11,0x6800613a2c12,0x75006c3a2c13,0x74006b3a2b13,0x7f00763a2b14,0x8a00803a2b15,0x95008a3a2b16,0x9f00933a2b17,0xa9009c3a2b18,0xb200a43a2b19,0xbb00ac3a2b1a,0xc500b43a2b1b,0xcd00bc3a2b1c,0xd600c43a2b1d,0xdc00c93b2a1d,0xe400d03b2a1e,0xed00d73b2a1f,0xf500de3b2a20,0xfd00e43b2a21,0x10500eb3b2a22,0x10d00f13b2a23,0x11300f73c2a23,0x11a00fd3c2a24,0x11900fb3c2924,0x12201033c2a25,0x12a01093c2a26,0x12e010b3d2926,0x13501113d2927]
  | 74 => #[0x13d01173d2928,0x14901203e2929,0x15001263e292a,0x158012b3e292b,0x15c012f3f292b,0x16301343f292c,0x16901363f282d,0x16d013a40282d,0x174013e40282e,0x178014141282e,0x17f014641282f,0x186014a412830,0x189014d422830,0x1900151422831,0x19b0158432832,0x1990155432732,0x1a1015c432833,0x1a5015f442833,0x1a3015b442733,0x1aa015f442734,0x1b40165452735,0x1b70167462735,0x1be016a462736,0x1c1016d472736,0x1c70170472737,0x1ca0172482737,0x1d10175482738,0x1cf0171482638,0x1d20173492638,0x1d80175492639,0x1db01774a2639,0x1e4017c4b263a,0x1ee01804c263b,0x1f001814d263b,0x1ee017c4d253b,0x1f701804e253c,0x1fa01814f253c,0x20001834f253d,0x203018450253d,0x205018551253d,0x203018051243d,0x20e018852253e,0x20c018252243e,0x20e018353243e,0x211018454243e,0x217018654243f,0x219018755243f,0x21c018756243f,0x21e018857243f,0x21c018257233f,0x21e018358233f,0x221018359233f,0x22301845a233f,0x220017d5a223f,0x223017e5b223f,0x21f017e5c223e,0x222017e5d223e,0x21f01775d213e,0x21a01765d213d,0x21c01775e213d,0x21601775e213c,0x21901775f213c,0x211016f5f203b,0x20b016f5f203a]
  | 75 => #[0x206016f5f2039,0x200016e5f2038,0x1fe01675f1f38,0x2010167601f38,0x1f901665f1f37,0x1f301665f1f36,0x1ee01665f1f35,0x1e901655f1f34,0x1e6015e5f1e34,0x1e1015e5f1e33,0x1dc015d5f1e32,0x1d9015d5e1e32,0x1d4015c5e1e31,0x1cf015c5e1e30,0x1c9015b5e1e2f,0x1c701545e1d2f,0x1c401535d1d2f,0x1bf01535d1d2e,0x1ba01525d1d2d,0x1b201515c1d2c,0x1ad01505c1d2b,0x1a4014e5b1d2a,0x19f014d5b1d29,0x19e01475b1c29,0x19501455a1c28,0x19001445a1c27,0x18b01435a1c26,0x1880141591c26,0x183013f591c25,0x17a013c581c24,0x175013a581c23,0x1700134571b23,0x16b0132571b22,0x1660130571b21,0x15e012c561b20,0x1550127551b1f,0x1500125551b1e,0x1380115531a1b,0x1210106511a18,0x11800ff501a17,0x11300fd501a16,0x10900f54f1a15,0x311413,0x2e1417,0x2d1318,0x2d1319,0x2c131a,0x2b131b,0x2b131c,0x2a121d,0x2a131e,0x29121f,0x291220,0x281221,0x281222,0x271223,0x271224,0x271124,0x261125,0x261126,0x261127,0x251127,0x251128,0x320013251129]
  | 76 => #[0x36001524112a,0x23000924102a,0x44001d24102b,0x5a002c24102c,0x6c003924102d,0x6e003a23102e,0x640031230f2e,0x7e004523102f,0x830046230f30,0x91004f230f31,0x9d0057230f32,0xa9005e230f33,0xa00055230e33,0xac005c230e34,0xb60062230e35,0xc00068230e36,0xca006d230e37,0xd20072240e37,0xd3006e240d38,0xdc0072240d39,0xeb007a250d3a,0xe20070250c3a,0xf3007e250d3b,0xeb0074250c3b,0xf10077260c3b,0xf9007a260c3c,0xfe007d270c3c,0x1060080270c3d,0xfd0076270b3d,0x1030078280b3d,0x10f007d290b3e,0x114007f2a0b3e,0x11900822b0b3e,0x11000772b0a3e,0x11700782b0a3f,0x11c007a2c0a3f,0x120007c2d0a3f,0x11600702d093f,0x125007d2e0a3f,0x12000732f093f,0x125007430093f,0x129007631093f,0x123006b32083f,0x128006c33083f,0x127006c34083e,0x120006035073e,0x12b006d35083e,0x130006e36083e,0x124006136073e,0x124006137073d,0x128006238073d,0x12c006239073d,0x128006239073c,0x11b005539063c,0x12000553a063c,0x12400553b063c,0x12000553b063b,0x12400553c063b,0x12000553c063a,0x12400563d063a,0x11a00483e053a,0x11700483e0539,0x11b00483f0539,0x11800483f0538]
  | 77 => #[0x11c0048400538,0x1180048400537,0x108003a400437,0x109003a410436,0x10a004f420435,0x107004f420434,0x10a0061430434,0x1070061430433,0xf80070440333,0xf60070440332,0xf40070440331,0xf7007d450331,0xf5007d450330,0xf2007d45032f,0xdd008946022f,0xf6008946032f,0xf4008946032e,0xdc008946022e,0xda008946022d,0xdc009447022c,0xda009447022b,0xd9009447022a,0xaf009e480129,0xae009e480128,0xae009e480127,0xae009e480126,0xae009e480125,0x9e009e480025,0xaf00a8490124,0xa800a8490023,0xa800a8490022,0xa800a8490021,0xa800a8490020,0xa800a849001f,0xa800a849001e,0xa800a849001d,0xa800a849001c,0x9e009e48001a,0x9e009e480019,0x9e009e480018,0x9e009e480017,0x9e009e480016,0x9e009e480015,0x940094470014,0x940094470013,0x940094470012,0x890089460011,0x890089460010,0x89008946000f,0x89008946000e,0x7d007d45000d,0x7d007d45000c,0x7d007d45000b,0x70007044000a,0x700070440009,0x610061430006,0x380038410002,0x3b0005,0x390008,0x37000b,0x35000e,0x34000f,0x310113,0x300114]
  | 78 => #[0x300015,0x2f0116,0x2d0117,0x2d0118,0x2c0119,0x2c011a,0x2b021a,0x2b021b,0x29021c,0x29021d,0x28021e,0x27021f,0x260320,0x260221,0x250321,0x250322,0x240323,0x230324,0x220325,0x6a0021110c3f,0x7d002d110d3f,0x780029120c3f,0x880034120d3f,0x840033130d3e,0x8f0039140d3e,0x9c0044140e3e,0x980043150e3d,0xa20049160e3d,0x950041160e3c,0x9e0048170e3c,0xb20058180f3c,0xa60051180f3b,0xaf0057190f3b,0xab00561a0f3a,0xb1005e1b1039,0xb1005b1c0f39,0xb900641c1039,0xae005d1c1038,0xb600631d1038,0xaa005c1d1037,0xb300621e1037,0xbb00681f1037,0xb000611f1036,0xb8006a1f1136,0xc00070201136,0xb50069201135,0xbd006f211135,0xb20068211134,0xba006e221134,0xb7006e231133,0xb5006d241132,0xa90066241131,0xb80074251231,0xb60074261230,0xab006c26122f,0xb3007327122f,0xbc007a28122f,0xb1007328122e,0xb4007929132d,0xad00732a122c,0xb200792a132c,0xb000792b132b,0xae00792c132a,0xa300712c1329]
  | 79 => #[0xac00792d1329,0xa200712d1328,0xaf007e2e1428,0xa500772e1427,0xa300772f1426,0x98006f2f1425,0xa20078301425,0x970070301424,0xa10078311424,0x960070311423,0x960071321422,0x8b0069321421,0x990076331521,0x8e006e331520,0x980077341520,0x8e006f34151f,0x8e007035151e,0x83006835151d,0x78005e35151c,0x83006a36151c,0x78006036151b,0x79006337151a,0x7c006637161a,0x71005c371619,0x72005f381618,0x670055381617,0x740062391617,0x690059391616,0x5d004e391615,0x6c005c3a1615,0x6300553a1714,0x56004a3a1713,0x59004d3b1612,0x5b004f3b1712,0x4e00443b1711,0x54004b3c1710,0x4800403c170f,0x3a00323c170e,0x43003c3d170d,0x44003e3d180d,0x3700313d180c,0x2500213d180b,0x2600223e1809,0xc00093e1808,0x3f1805,0x3f1904,0x3f1a02,0x3f1a03,0x3f1a04,0x3f1a05,0x1e001c3f1a06,0x2d002a3f1a07,0x3900363f1a08,0x3700333e1a0a,0x3800353e1b0a,0x4500403e1b0b,0x50004b3e1b0c,0x5a00543e1b0d,0x64005d3e1b0e,0x54004d3d1b0e,0x5f00573d1b0f,0x6900613d1b10,0x7300693d1b11,0x7000653c1b12]
  | 80 => #[0x7100673c1c12,0x7b006f3c1c13,0x8400783c1c14,0x8300753b1c15,0x8c007d3b1c16,0x9600853b1c17,0x8b007b3a1c17,0x9500833a1c18,0x9e008b3a1c19,0x940082391c19,0xa0008c391d1a,0xa0008b381d1b,0xa90093381d1c,0xb3009b381d1d,0xb3009a371d1e,0xbd00a2371d1f,0xb4009a361d1f,0xbe00a1361d20,0xbf00a1351d21,0xc100a4351e21,0xca00ac351e22,0xc300a4341e22,0xcc00ac341e23,0xce00ac331e24,0xd700b4331e25,0xd000ad321e25,0xda00b4321e26,0xdc00b5311e27,0xe800bf311f28,0xe100b9301f28,0xea00c0301f29,0xe400ba2f1f29,0xed00c12f1f2a,0xf000c22e1f2b,0xf300c32d1f2c,0xf600c52c1f2d,0x10200cf2c202e,0xfc00ca2b202e,0x10500d12b202f,0x10000cb2a202f,0x10300cd292030,0x10d00d4292031,0x10700ce282031,0x11000d5282032,0x10a00d0272032,0x11400d7272033,0x11100d6262133,0x11500d8252134,0x11900da242135,0x11400d5232135,0x11e00dc232136,0x11800d7222136,0x12200de222137,0x11c00d9212137,0x12000dd212237,0x12900e4212238,0x12400df202238,0x12900e21f2239,0x12300dd1e2239,0x12d00e41e223a,0x12800df1d223a,0x12d00e21c223b,0x13000e61c233b,0x12b00e21b233b]
  | 81 => #[0x13500e81b233c,0x13000e41a233c,0x12b00df19233c,0x13500e719233d,0x13000e218233d,0x13300e718243d,0x13800e917243e,0x13300e516243e,0x12e00e015243e,0x13900e815243f,0x13300e314243f,0x13200e313253f,0x12d00df12253f,0x13000e312263f,0x12b00df11263f,0x12000d711263e,0x11a00d210263e,0x11e00d610273e,0x11200ce10273d,0x11800d311273d,0x10c00ca11273c,0x312d13,0x322d12,0x332d10,0x342e0f,0x372e0b,0x382e0a,0x3a2e07,0x40003f412f03,0x5d005c423005,0x760074433007,0x8c008a443009,0xa1009e45300b,0xb500b146300d,0xbb00b646300e,0xc800c247300f,0xcf00c8473110,0xd500ce473111,0xdb00d3483011,0xe100d9483112,0xe800df483113,0xf300ea493114,0xfa00ef493115,0x10000f5493116,0x10600fa493117,0x11201044a3118,0x11801094a3119,0x11e010f4a311a,0x12501144a311b,0x130011e4b321c,0x13701244b321d,0x13d01294b321e,0x144012e4b321f,0x14a01334b3220,0x15101384b3221,0x157013d4b3222,0x15e01424b3223,0x16501474b3224,0x16b014c4b3225,0x17301534b3326,0x17901564b3227,0x17a01584b3327,0x181015d4b3328,0x18701624b3329]
  | 82 => #[0x18e01674b332a,0x195016b4b332b,0x19201684a332b,0x198016d4a332c,0x19f01724a332d,0x1a601774a332e,0x1ad017b4a332f,0x1aa017849332f,0x1b2017f493430,0x1b80182493331,0x1b90184493431,0x1bd0186483432,0x1c5018a483433,0x1c9018c473434,0x1d00191473435,0x1cd018e463435,0x1d40193463436,0x1d90195453437,0x1e1019c453538,0x1df0199443538,0x1dd0196443438,0x1e3019b433539,0x1e8019d42353a,0x1e5019b41353a,0x1ec019f41353b,0x1ea019d40353b,0x1f101a140353c,0x1ee019f3f353c,0x1eb019c3e353c,0x1f201a13e353d,0x1ef019e3d353d,0x1f101a13d363d,0x1f601a33c363e,0x1f201a03b363e,0x1ef019e3a363e,0x1f401a039363f,0x1f1019d38363f,0x1ee019a37363f,0x1ea019836363f,0x1e7019535363f,0x1e4019234363f,0x1e6019534373f,0x1e2019333373f,0x1df019032373f,0x1dc018d31373f,0x1d8018a30373f,0x1d0018530373e,0x1cd01822f373e,0x1c9017f2e373e,0x1c001792e373d,0x1bd01762d373d,0x1b901732c373d,0x1bb01762c383d,0x1af016c2b383c,0x1ad016a2b373c,0x1a201632a383b,0x19e015f29383b,0x195015929383a,0x18c0152293839,0x188014e283839,0x17f0148283838,0x1760141283837,0x171013d273837,0x1680135273836]
  | 83 => #[0x15e012e273835,0x1600130273935,0x1560129273934,0x1550127273834,0x148011d263933,0x13e0115263932,0x134010c263931,0x12a0104263930,0x11f00fb26392f,0x11500f226392e,0x10a00e926392d,0x11000ef27392d,0x10500e527392c,0xfa00dc27392b,0xee00d227392a,0xe300c8273929,0xd700bd273928,0xde00c4283928,0xd200ba283927,0xc500ae283926,0xc700b0283a26,0xba00a5283a25,0xb3009f293924,0xb500a1293a24,0xa70094293a23,0x990087293a22,0xa200902a3a22,0x9400832a3a21,0x8400742a3a20,0x7f006f2b3a1f,0x6c005e2b3a1e,0x67005a2c3a1d,0x5100452c3a1c,0x4b00402d3a1b,0x3600262d3a1a,0x3200232e3a19,0x2e00202e3a18,0x2a001d2f3a17,0x25001a303a16,0x200017303a15,0x1b0013313a14,0x16000f313a13,0x11000b323a12,0xb0007323a11,0x343a0e,0x353b0d,0x363a0b,0x373b0a,0x383b08,0x3a3b05,0x770076443b05,0xe400df4b3b0f,0x10100fa4d3b12,0x10c01044e3b13,0x127011c503b16,0x18b0173573c22,0x1a40187593c25,0x1bd019b5b3c28,0x1cd01a65c3c2a,0x1d601ad5d3c2b,0x1dc01b15d3c2c,0x1e501b85e3c2d,0x1ec01bc5e3c2e,0x1f501c35f3c2f]
  | 84 => #[0x1fb01c75f3c30,0x1fe01c9603c30,0x20501cd603c31,0x20b01d1603c32,0x20e01d3613c32,0x21401d7613c33,0x21b01db613c34,0x22101df613c35,0x22401e1623c35,0x22a01e4623c36,0x23101e8623c37,0x23701eb623c38,0x23e01ee623c39,0x24501f2623c3a,0x24b01f5623c3b,0x25201f8623c3c,0x25001f6613c3c,0x25601f9613c3d,0x25d01fc613c3e,0x25b01fb603c3e,0x25901f95f3c3e,0x25901f75c3c3f,0x25601f65b3c3f,0x25401f45a3c3f,0x25201f2593c3f,0x24b01ef593c3e,0x24801ed583c3e,0x24601ec573c3e,0x24401ea563c3e,0x23d01e6563c3d,0x23a01e4553c3d,0x23801e2543c3d,0x22e01dd533c3c,0x22c01db523c3c,0x22501d7523c3b,0x22201d5513c3b,0x22001d3503c3b,0x21801cf503c3a,0x21601cd4f3c3a,0x20f01c84f3c39,0x20c01c64e3c39,0x20201bf4d3c38,0x1ff01bd4c3c38,0x1f801b94c3c37,0x1ee01b24b3c36,0x1eb01af4a3c36,0x1e401aa4a3c35,0x1da01a3493c34,0x1d701a0483c34,0x1cf019b483c33,0x1c50193473c32,0x1ba018b463c31,0x1b30186463c30,0x1b00183453c30,0x1a8017e453c2f,0x19e0175443c2e,0x1960170443c2d,0x193016c433c2d,0x18b0167433c2c,0x1880163423c2c,0x180015e423c2b,0x1780158423c2a,0x16d014e413c29,0x16c014d413b29]
  | 85 => #[0x1660148413c28,0x15a013e403c27,0x159013d403b27,0x1510136403b26,0x1520138403c26,0x146012d3f3c25,0x13d01253f3b24,0x135011f3f3b23,0x12d01183f3b22,0x12801133e3b22,0x120010c3e3b21,0x11801053e3b20,0x11000fe3e3b1f,0x10200f13d3b1e,0xf900ea3d3b1d,0xf100e33d3b1c,0xe800db3d3b1b,0xe000d33d3b1a,0xd000c53c3b19,0xc700bc3c3b18,0xbe00b43c3b17,0xb400ab3c3b16,0xab00a33c3b15,0xa1009a3c3b14,0x9700903c3b13,0x8d00863c3b12,0x82007c3c3b11,0x7700723c3b10,0x6b00673c3b0f,0x5e005a3c3b0e,0x51004d3c3b0d,0x41003e3c3b0c,0x2d002b3c3b0b,0x4700443d3b0b,0x3600343d3b0a,0x21001f3d3b09,0x3d3b08,0x3d3b07,0x3d3b06,0x3d3a06,0x3e3a02,0x400040413803,0x6c006a423807,0x9b009844380b,0xa2009e44380c,0xb700b345380e,0xcb00c5463810,0xd100cb463711,0xdf00d7473812,0xf100e8483714,0x10300f9493716,0x11501094a3718,0x12001134b3719,0x12701184b371a,0x13201224c371b,0x14301314d371d,0x15801434f371f,0x1680151503721,0x1720159513722,0x1710158513622,0x17b0160523623,0x1850168533624,0x18b016d533625,0x1950175543626]
  | 86 => #[0x19f017c553627,0x1a80183563628,0x1b2018b573629,0x1b8018f57362a,0x1c1019658362b,0x1cb019d59362c,0x1d401a35a362d,0x1dd01aa5b362e,0x1e501ae5c352f,0x1ee01b45d3530,0x1f701ba5e3531,0x20001bf5f3532,0x20901c5603533,0x21201ca613534,0x21b01cf623535,0x22401d4633536,0x22801d3633437,0x22c01d8643537,0x23301db643538,0x23401d9653438,0x23c01dd663439,0x25f01e86b333d,0x27001e96e323f,0x22a01cb663037,0x22001c3652f36,0x20f01bc632f34,0x20601b7622f33,0x1fe01b3612f32,0x1f501ae602f31,0x1eb01a65f2e30,0x1e201a15e2e2f,0x1d301995d2e2d,0x1ca01945c2e2c,0x1c2018e5b2e2b,0x1b901885a2e2a,0x1ae017f592d29,0x1a50179582d28,0x19c0173572d27,0x193016c562d26,0x18d0168562d25,0x1840161552d24,0x17a015a542d23,0x1710152532d22,0x16b014e532d21,0x1610146522d20,0x1600145522c20,0x157013d512c1f,0x14d0135502c1e,0x13d01284f2c1c,0x13301204e2c1b,0x11801094c2c18,0x10700fa4b2c16,0x10700fa4b2b16,0xfc00f04a2b15,0xcc00c5472b10,0xbf00b9462b0f,0xac00a7452b0d,0x970093442a0b,0x81007e432a09,0x3f2901,0x3e2904,0x3d2807,0x3c280a,0x1400103c280b]
  | 87 => #[0x3900343b270e,0x4b00463b280f,0x5800523b2710,0x65005e3b2711,0x7b00713a2714,0x86007b3a2715,0x9000843a2716,0x9a008d3a2717,0xa400963a2718,0xa300953a2618,0xac009d3a2619,0xb500a53a261a,0xbe00ad3a261b,0xc700b43a261c,0xd000bc3a261d,0xd700c23b261d,0xdf00c93b261e,0xe800d03b261f,0xee00d53b2520,0xf600db3b2521,0xfe00e13b2522,0x10c00ed3c2523,0x11300f33c2524,0x11b00f83c2525,0x12300fe3c2526,0x12601003d2426,0x12f01083d2527,0x136010d3d2528,0x135010b3d2428,0x14101143e2429,0x14801193e242a,0x15401223f242b,0x15b01263f242c,0x166012e40242d,0x16d013240242e,0x16f013241232e,0x176013641232f,0x17d013a412330,0x180013d422330,0x1870141422331,0x1910147432332,0x198014a432333,0x19b014d442333,0x1a0014c442234,0x1a3014e452234,0x1a90151452235,0x1ac0153462235,0x1b30156462236,0x1b60158472236,0x1bd015a472237,0x1c0015c482237,0x1c6015e482238,0x1c7015b492138,0x1cd015d492139,0x1d0015f4a2139,0x1d901624b213a,0x1e201654c213b,0x1e501664d213b,0x1e201604d203b,0x1eb01634e203c,0x1ee01644f203c,0x1f6016650203d,0x1f9016751203d,0x1f60160511f3d]
  | 88 => #[0x2010162531f3e,0x2040163541f3e,0x20c0164551f3f,0x210015e581e3f,0x213015e591e3f,0x21501565b1d3f,0x21701565c1d3f,0x21201565c1d3e,0x211014e5d1c3e,0x213014e5e1c3e,0x20e014e5e1c3d,0x209014e5e1c3c,0x20801455f1b3c,0x20301445f1b3b,0x2010145601b3a,0x1f9013d601a39,0x1f4013d601a38,0x1ef013d601a37,0x1ea013d601a36,0x1e2013d601935,0x1dd013d601934,0x1d8013d601933,0x1d601385f1933,0x1d101385f1932,0x1cc01385f1931,0x1c901385f1831,0x1c401385f1830,0x1bd01325e182f,0x1b801325e182e,0x1ab012d5d182c,0x1a6012d5d182b,0x1a4012d5d172b,0x19c01285c172a,0x19801285c1729,0x19001235b1728,0x18b01235b1727,0x1740118591624,0x1670113581622,0x151010856151f,0x144010755151d,0x13b010454151c,0x12e010053151a,0x12400f7521419,0x330e10,0x320e12,0x2f0e16,0x2e0d18,0x2c0d1b,0x2b0c1d,0x290c21,0x280c22,0x280c23,0x270c24,0x270b24,0x270b25,0x260b26,0x260b27,0x250b28,0x250b29,0x250b2a,0x250a2a,0x250a2b,0x240a2c,0x240a2d]
  | 89 => #[0x1c0004240a2e,0x24092e,0x3e0011240a2f,0x1e0004230930,0x3e0010230931,0x530019230932,0x640022230933,0x4f0015230833,0x60001d230834,0x6f0024230835,0x7b002b240835,0x870030240836,0x7c002a230836,0x750024240736,0x920035240837,0x810029240737,0x8c002d240738,0x960032240739,0x9f0036250739,0xa8003925073a,0x96002d25063a,0xa8003426063b,0xb0003626063c,0xb7003927063c,0xbf003b27063d,0xb3003128053d,0xba003429053d,0xc1003529053e,0xb2002a2a043e,0xb8002c2b043e,0xc5002e2c043f,0xcb00302d043f,0xc3002630033f,0xc8002731033f,0xac001932023f,0xb2001a33023f,0xb7001b34023f,0xb4001b34023e,0x86000c35013e,0x8c000d36013e,0x90000d37013e,0x8e000d37013d,0x38003d,0x93000e38013d,0x97000e39013d,0x39003c,0x3a003c,0x3b003c,0x3b003b,0x3c003b,0x3d003a,0x3e003a,0x3e0039,0x3f0039,0x3f0038,0x400038,0x400037,0x380038410037,0x380038410036,0x4f004f420036,0x4f004f420035,0x4f004f420034,0x610061430034,0x610061430033]
  | 90 => #[0x700070440033,0x700070440032,0x700070440031,0x7d007d450031,0x7d007d450030,0x7d007d45002f,0x89008946002f,0x89008946002e,0x89008946002d,0x94009447002d,0x94009447002c,0x94009447002b,0x94009447002a,0x9e009e480029,0x9e009e480028,0x9e009e480027,0x9e009e480026,0xa800a8490025,0xa800a8490024,0xa800a849001b,0xa4009e480116,0xa3009e480115,0x9b0094470113,0x990094470112,0x980094470111,0x95008946020f,0x93008946020e,0x83007d45020b,0x730070440308,0x620061430306,0x390508,0x38050a,0x36060d,0x340610,0x330611,0x320712,0x310714,0x300715,0x2e0717,0x2d0819,0x2c081a,0x2a081c,0x29081e,0x28081f,0x28091f,0x270920,0x260921,0x240924,0x230a25,0x210a27,0x200a28,0xb0005711113f,0xc2006612123f,0xd2007413133f,0xce007314133e,0xdd008015143e,0xd9007f16143d,0xd4007d17143c,0xdb008318143c,0xe2008a18153c,0xde008819153b,0xe5008e1a153b,0xda00871a153a,0xe1008c1b153a]
  | 91 => #[0xdd008b1c1539,0xea00971d1639,0xdf00901d1638,0xe200951f1637,0xd7008e1f1636,0xdf0093201636,0xe4009a201736,0xe00098211735,0xdb0092211635,0xdc0097221734,0xd90096231733,0xe0009c241733,0xd60095241732,0xd20093251731,0xd70099251831,0xde009f261831,0xd40098261830,0xd1009727182f,0xd8009d28182f,0xce009628182e,0xd5009c29182e,0xcb009529182d,0xd2009b2a182d,0xc800942a182c,0xcc00992a192c,0xc900982b192b,0xc600972c192a,0xc400962d1929,0xba008f2d1928,0xc200962e1928,0xb7008e2e1927,0xb5008e2f1926,0xb60091301a25,0xac0089301a24,0xb40091311a24,0xaa0089311a23,0xb30091321a23,0xa90089321a22,0x9e0080321a21,0xa70089331a21,0x9d0080331a20,0xa60089341a20,0x9c0081341a1f,0x9e0084341b1f,0x9d0084351b1e,0x93007b351b1d,0x92007c361b1c,0x92007d371b1b,0x880074371b1a,0x880076381b19,0x7d006c381b18,0x720062381b17,0x800071391c17,0x750067391c16,0x7700693a1c15,0x6c00603a1c14,0x6000553a1c13,0x6300593b1c12,0x5c00533c1c10,0x51004a3c1d0f,0x4b00453d1d0d,0x3d00393d1d0c,0x2c00293e1d09,0x500043f1e05]
  | 92 => #[0x3f1f04,0x700063f1f05,0x2100203f1f06,0x30002e3f1f07,0x30002e3f2007,0x3d003a3f2008,0x5f00593e200d,0x6900633e200e,0x72006b3e200f,0x73006c3e210f,0x7a00713d2111,0x8300793d2112,0x8c00823d2113,0x8b007f3c2114,0x9400873c2115,0x9d008f3c2116,0xa600973c2117,0x9e00903b2217,0xa700973b2218,0xb0009f3b2219,0xb0009e3a221a,0xb900a63a221b,0xba00a639221c,0xc300ad39221d,0xcc00b439221e,0xc400ad38221e,0xcf00b738231f,0xd000b7372320,0xd900be372321,0xd200b8362321,0xdb00bf362322,0xe400c6362323,0xdd00c0352323,0xe600c7352324,0xef00ce352325,0xe900c8342325,0xea00ca342425,0xed00cb332426,0xf600d2332427,0xf900d4322428,0xfc00d5312429,0x10500dc31242a,0xff00d630242a,0x10800dd30242b,0x10200d82f242b,0x10b00df2f242c,0x10d00e22f252c,0x11100e32e252d,0x10f00e02e242d,0x11400e52d252e,0x11d00ec2d252f,0x11800e72c252f,0x11c00e92b2530,0x12500ef2b2531,0x12000eb2a2531,0x12900f12a2532,0x12300ed292532,0x12d00f3292533,0x12a00f2282633,0x12e00f4272634,0x12900ef262634,0x13200f6262635,0x13700f8252636,0x13200f4242636]
  | 93 => #[0x13b00fb242637,0x13900fa232737,0x1430101232738,0x13e00fc222738,0x14200ff212739,0x147010120273a,0x14200fd1f273a,0x14c01041f273b,0x14700ff1e273b,0x14a01031e283b,0x14c01021d273c,0x14a01021c283c,0x14500fe1b283c,0x14b01001a283d,0x150010319283e,0x14e010318293e,0x14900ff17293e,0x14f010216293f,0x14a00fe15293f,0x14300f9132a3f,0x14700fd132b3f,0x13700f1122b3e,0x12b00e8122b3d,0x12e00ec122c3d,0x12300e3122c3c,0x11700da122c3b,0x2d3018,0x2e3117,0x9c009945340a,0xb000ad46340c,0xca00c447340f,0xdc00d6483411,0xe300db483412,0xef00e6493413,0xf500ec493414,0x10700fc4a3416,0x10d01014a3417,0x11f01104b3419,0x11f01114b3519,0x12601174b351a,0x12c011c4b351b,0x13201214b351c,0x13d012b4c351d,0x14401304c351e,0x14a01354c351f,0x151013a4c3520,0x15701404c3521,0x16201484d3522,0x168014e4d3523,0x165014a4c3523,0x16f01534d3524,0x17601584d3525,0x17601594d3625,0x17d015e4d3626,0x18401634d3627,0x18b01684d3628,0x191016d4d3629,0x18e016a4c3629,0x195016f4c362a,0x19c01744c362b,0x1a301794c362c,0x1a9017d4c362d,0x1b001824c362e,0x1b701874c362f]
  | 94 => #[0x1b401844b362f,0x1bb01894b3630,0x1c2018d4b3631,0x1c0018d4a3731,0x1c801924a3732,0x1cf01964a3733,0x1d6019b4a3734,0x1d30198493734,0x1da019d493735,0x1d7019a483735,0x1de019f483736,0x1e601a3483737,0x1e301a1473737,0x1ea01a5473738,0x1e701a3463738,0x1ef01a8463739,0x1ec01a5453739,0x1f301aa45373a,0x1f201aa44383a,0x1f101a744373a,0x1f701ac43383b,0x1fc01ae42383c,0x1f901ac41383c,0x1fe01ae40383d,0x1fb01ac3f383d,0x1ff01ae3e383e,0x1fc01ab3d383e,0x1f901a93c383e,0x20101ad3c383f,0x1fe01ab3b383f,0x1fb01a83a383f,0x1ed019e35393f,0x1e9019b34393f,0x1e6019833393f,0x1db019032393e,0x1d7018d31393e,0x1cb018530393d,0x1ca01842f3a3d,0x1c801822f393d,0x1c601812e3a3d,0x1bd017b2e3a3c,0x1ba01782d3a3c,0x1b101722d3a3b,0x1ad016e2c3a3b,0x1a401682c3a3a,0x1a101652b3a3a,0x198015e2b3a39,0x18b01542a3a38,0x182014d2a3a37,0x17801462a3a36,0x1740142293a36,0x16b013b293a35,0x1610133293a34,0x1530128283a33,0x1490120283a32,0x141011a283b31,0x1360110283a30,0x1370112283b30,0x12d0109283b2f,0x1230101283b2e,0x11800f8283b2d,0x10e00ef283b2c,0x10300e6283b2b,0xf800dc283b2a]
  | 95 => #[0xfe00e2293b2a,0xf300d8293b29,0xe800cf293b28,0xdc00c4293b27,0xd000b9293b26,0xd700c12a3b26,0xcb00b62a3b25,0xbf00aa2a3b24,0xb2009f2a3b23,0xad009b2b3b22,0x9f008e2b3b21,0x9000802b3b20,0x8c007c2c3b1f,0x7b006d2c3b1e,0x6400582d3b1c,0x48003d2e3b1a,0x3400252f3b18,0x2b001e303b16,0x27001b303b15,0x28001c313c14,0x1d0015323c12,0xb0007333b10,0x11000c333c10,0x373c0a,0x383c08,0xf000ea4c3c10,0x22d01e6633c36,0x23301ea633c37,0x25401fa633c3c,0x25b01fd633c3d,0x24901ec593b3e,0x24701ea583b3e,0x23f01e8573c3d,0x23e01e5573b3d,0x23b01e3563b3d,0x23401e0563b3c,0x23201de553b3c,0x22801d8543b3b,0x22601d6533b3b,0x21f01d2533b3a,0x21c01d0523b3a,0x21901ce513b3a,0x21201ca513b39,0x21001c8503b39,0x20901c4503b38,0x20601c24f3b38,0x1fc01bb4e3b37,0x1f201b44d3b36,0x1e801ad4c3b35,0x1de01a64b3b34,0x1db01a34a3b34,0x1d4019f4a3b33,0x1ca0197493b32,0x1bf018f483b31,0x1b8018a483b30,0x1b50187473b30,0x1ae0182473b2f,0x1a3017a463b2e,0x19c0174463b2d,0x1980171453b2d,0x197016f453a2d,0x191016c453b2c,0x18e0168443b2c,0x1850161443a2b]
  | 96 => #[0x17a0158433a2a,0x1720152433a29,0x1670149423a28,0x1600143423a27,0x158013d423a26,0x1540139413a26,0x14d0133413a25,0x145012c413a24,0x1410128403a24,0x1390122403a23,0x131011c403a22,0x1290115403a21,0x12401103f3a21,0x11c01093f3a20,0x11401033f3a1f,0x10c00fc3f3a1e,0xff00ef3e3a1d,0xf600e83e3a1c,0xee00e03e3a1b,0xe600d93e3a1a,0xdd00d23e3a19,0xce00c33d3a18,0xc500bb3d3a17,0xbc00b33d3a16,0xbb00b23d3916,0xb300aa3d3a15,0xa900a23d3a14,0x9f00983d3913,0x96008f3d3912,0x8c00863d3911,0x7700723d390f,0x6c00683d390e,0x5400503d390c,0x4600433d390b,0x3500333d390a,0x1f001d3d3909,0x3d3908,0x650064423806,0x7e007c433808,0x840082433809,0xb000ac45380d,0xc500bf46380f,0xd800d1473711,0xea00e2483713,0xf600ee493714,0xfd00f3493715,0x10800fe4a3716,0x10f01034a3717,0x11a010d4b3718,0x12501174c3719,0x12b011d4c371a,0x151013e4f371e,0x15b014750371f,0x162014c503720,0x16c0154513721,0x176015c523722,0x175015b523622,0x17f0163533623,0x188016b543624,0x18f0170543625,0x1980178553626,0x1a2017f563627,0x1ab0186573628,0x1b5018e583629]
  | 97 => #[0x1bb019258362a,0x1c4019959362b,0x1ce019f5a362c,0x1d701a65b362d,0x1e001ac5c362e,0x1e801b05d352f,0x1f101b65e3530,0x1fa01bc5f3531,0x20301c1603532,0x20c01c7613533,0x21501cc623534,0x21d01d1633535,0x22601d6643536,0x22b01d5643437,0x22f01da653537,0x23501dd653538,0x23601db663438,0x23f01df673439,0x25601e56a333c,0x25a01ea6b343c,0x26901eb6d333e,0x25b01df6b313d,0x25301dd6a313c,0x24901d669303b,0x24101d368303a,0x23801d0673039,0x23001cd663038,0x22701c9653037,0x22601c5652f37,0x21d01c2642f36,0x21501be632f35,0x20c01ba622f34,0x20401b5612f33,0x1fb01b1602f32,0x1f201ac5f2f31,0x1e801a45e2e30,0x1df019f5d2e2f,0x1d9019c5d2e2e,0x1d001975c2e2d,0x1c801915b2e2c,0x1bf018b5a2e2b,0x1b60185592e2a,0x1ac017f582e29,0x1ab017d582d29,0x1a20176572d28,0x1990170562d27,0x18a0165552d25,0x180015e542d24,0x1770157532d23,0x16d014f522d22,0x167014b522d21,0x15d0143512d20,0x15d0142512c20,0x153013a502c1f,0x14901314f2c1e,0x143012d4f2c1d,0x13901244e2c1c,0x12801174d2c1a,0x11e010e4c2c19,0x10d00ff4b2c17,0x10200f54a2b16,0xf600eb492b15,0xf000e5492b14,0xe500db482b13]
  | 98 => #[0xde00d6482b12,0xd200ca472b11,0xb200ad452b0e,0x690067422a07,0x4d004c412a05,0x3e2905,0x3d2808,0x30002c3c280c,0x41003d3c280d,0x4f004a3c270e,0x5d00573c280f,0x7100693b2712,0x7c00733b2713,0x86007c3b2714,0x9000863b2715,0x9a008e3b2716,0xa400973b2717,0xad009f3b2718,0xac009d3b2618,0xb500a53b2619,0xbe00ad3b261a,0xce00bb3c261b,0xd600c23c261c,0xde00c93c261d,0xe600d03c261e,0xee00d63c261f,0xf400db3c2520,0xfb00e03d2520,0x10200e63d2521,0x10a00ec3d2522,0x11100f23d2523,0x11900f83d2524,0x11e00fd3e2524,0x12501023e2525,0x12d01073e2526,0x12b01053e2426,0x13901113f2527,0x14001163f2528,0x13e01143f2428,0x14601183f2429,0x14a011c402429,0x151012140242a,0x158012640242b,0x15c012941242b,0x163012d41242c,0x16a013141242d,0x16e013542242d,0x174013942242e,0x176013843232e,0x17d013c43232f,0x1840140432330,0x1870143442330,0x18e0146442331,0x198014c452332,0x19e014f452333,0x1a20151462333,0x1a90152472234,0x1b00155472235,0x1b30157482235,0x1b9015a482236,0x1bc015c492236,0x1c501604a2237,0x1cc01624a2238,0x1cc015f4b2138]
  | 99 => #[0x1d301604b2139,0x1d601624c2139,0x1d801634d2139,0x1df01654d213a,0x1e101664e213a,0x1e701684e213b,0x1ea01694f213b,0x1e801634f203b,0x1ea016450203b,0x1f0016550203c,0x1f3016651203c,0x1fb016852203d,0x1fe016953203d,0x1fe0162541f3d,0x2060164551f3e,0x2090164561f3e,0x20b0165571f3e,0x2110165571f3f,0x2130166581f3f,0x215015e5a1e3f,0x218015f5b1e3f,0x21901565d1d3f,0x21c01565e1d3f,0x21601565e1d3e,0x216014e5f1c3e,0x218014e601c3e,0x213014e601c3d,0x20e014e601c3c,0x20b0145601b3c,0x20d0145611b3c,0x2080145611b3b,0x2030145611b3a,0x1fb0141611a39,0x1f60141611a38,0x1f10141611a37,0x1ec0141611a36,0x1e50141611935,0x1e00141611934,0x1d3013d601932,0x1ce013d601931,0x1cc013d601831,0x1c7013d601830,0x1c001385f182f,0x1bb01385f182e,0x1b301325e182d,0x1ae01325e182c,0x1a0012d5d172a,0x18901235b1627,0x18601235b1726,0x17c011d5a1625,0x159010c571520,0x137010454151b,0x370f0b,0x340f0f,0x310e14,0x300e15,0x2f0e17,0x2e0d19,0x2d0d1a,0x2c0d1c,0x2b0d1e,0x2a0c1f,0x2a0c20,0x290c22]
  | 100 => #[0x280c24,0x280b24,0x280b25,0x270b26,0x270b27,0x270b28,0x260b29,0x260b2a,0x260a2a,0x260a2b,0x1b0004260a2c,0x250a2c,0x1b0004250a2d,0x3d0011250a2e,0x1d000425092e,0x52001d250a2f,0x52001a250930,0x620023250931,0x71002a250932,0x7e0031250933,0x6e0025250833,0x7a002b250834,0x860031250835,0x910036250836,0x8b002f260736,0xa4003f260837,0x950033260737,0x9e0037260738,0xa7003a260739,0xb0003e270739,0xb8004127073a,0xa7003427063a,0xaf003828063a,0xb7003a28063b,0xbe003c28063c,0xc5003f29063c,0xd300432a063d,0xc100362a053d,0xc800382b053d,0xce00392b053e,0xd4003b2c053e,0xbf002e2c043e,0xc5002f2d043e,0xd000312e043f,0xd600332f043f,0xdb003430043f,0xcd002832033f,0xd2002833033f,0xd7002934033f,0xbc001b35023f,0xc0001c36023f,0xc2001c37023e,0x94000e38013e,0x98000e39013e,0x9b000e3a013d,0x3a003d,0x9e000e3b013d,0x3c003c,0x3d003c,0x3e003b,0x3f003b,0x3f003a,0x40003a,0x400039]
  | 101 => #[0x380038410039,0x380038410038,0x4f004f420038,0x4f004f420037,0x610061430037,0x610061430036,0x700070440036,0x700070440035,0x7d007d450034,0x7d007d450033,0x890089460033,0x890089460032,0x940094470031,0x940094470030,0x94009447002f,0x9e009e48002f,0x9e009e48002e,0x9e009e48002d,0xa800a849002c,0xa800a849002b,0xa800a849002a,0xa800a8490029,0xa800a8490028,0xb100b14a0028,0xb100b14a0027,0xb100b14a0026,0xb100b14a0025,0xb100b14a0024,0xb100b14a0023,0xb100b14a0022,0xb100b14a0021,0xb100b14a0020,0xb100b14a001f,0xb100b14a001e,0xb100b14a001d,0xb100b14a001c,0xb100b14a001b,0xa800a849001a,0xa800a8490019,0xa800a8490018,0xa800a8490017,0xa900a8490116,0xa2009e480114,0xa1009e480113,0x970094470110,0x95009447010f,0x9d009447020f,0x91008946020d,0x8e008946020c,0x80007d45020a,0x610061430305,0x4f004f420303,0x3b0505,0x37060b,0x35060e,0x34060f,0x320612,0x310713,0x2f0716,0x2d0818,0x2c071a,0x2b081b,0x29081d,0x250922]
  | 102 => #[0x240923,0x230a24,0x220925,0xb9005d12113f,0xca006c13123f,0xd1007114123f,0xda007a14133f,0xd5007815133e,0xdc007e16133e,0xe4008616143e,0xe0008417143d,0xe6008918143d,0xe2008819143c,0xef00941a153c,0xec00931b153b,0xf200981c153b,0xe800921c153a,0xee00971d153a,0xe400901d1539,0xeb00961e1539,0xf0009c1e1639,0xec009b1f1638,0xe9009a201637,0xef009f211637,0xe50099211636,0xf100a4221736,0xe7009e221735,0xe9009d231635,0xe3009d231734,0xea00a2241734,0xe700a1251733,0xe400a0261732,0xda0099261731,0xe500a5271831,0xe200a4281830,0xdf00a329182f,0xdc00a22a182e,0xd900a12b182d,0xd700a12c182c,0xda00a52c192c,0xd0009e2c192b,0xd700a52d192b,0xce009e2d192a,0xd500a42e192a,0xcb009d2e1929,0xc9009d2f1928,0xc7009c301927,0xbd0095301926,0xc5009c311926,0xbe0099311a25,0xbd0098321a24,0xbb0098331a23,0xb10091331a22,0xb00091341a21,0xaf0091351a20,0xa50089351a1f,0xa7008c351b1f,0xa7008d361b1e,0x9d0085361b1d,0x9c0085371b1c,0x9c0086381b1b,0x92007e381b1a,0x930080391b19,0x890077391b18]
  | 103 => #[0x7e006e391b17,0x8100733a1c16,0x79006c3b1c14,0x6e00633b1c13,0x67005d3c1c11,0x61005a3d1d0f,0x5600503d1d0e,0x4700423e1d0b,0x3a00373e1d0a,0x2f002d3f1e07,0x20001f3f1e06,0x3f1f03,0x3d003a3e200a,0x4900453e200b,0x5400503e200c,0x5a00533d200e,0x64005e3d200f,0x65005f3d210f,0x7000683d2110,0x77006e3c2112,0x8100773c2113,0x8000743b2114,0x8a007d3b2115,0x9300863b2116,0x9300843a2117,0x9400863a2217,0x9e008e3a2218,0xa700973a2219,0x9e008e392219,0xa8009639221a,0xb1009e39221b,0xb2009e38221c,0xbb00a638221d,0xbc00a637221e,0xc700b037231f,0xc000a836231f,0xc900b0362320,0xcb00b1352321,0xd400b8352322,0xd600b9342323,0xd900ba332324,0xe200c1332325,0xdb00bb322325,0xdd00be322425,0xe700c5322426,0xe900c6312427,0xf300ce312428,0xec00c8302428,0xf600cf302429,0xef00c92f2429,0xf900d12f242a,0xfc00d22e242b,0xff00d42d242c,0x10200d72d252c,0x10b00de2d252d,0x10300d62c242d,0x10f00e02c252e,0x10900db2b252e,0x11200e22b252f,0x10d00dd2a252f,0x11600e42a2530,0x11a00e6292531,0x11500e1282531,0x11e00e8282532]
  | 104 => #[0x11900e3272532,0x12200ea272533,0x11f00e8262633,0x12400eb252634,0x12800ed242635,0x12d00ef232636,0x13100f2222637,0x12f00f1212737,0x13900f8212738,0x13400f3202738,0x13d00fa202739,0x13800f61f2739,0x13d00f91e273a,0x13800f41d273a,0x14200fb1d273b,0x14000fb1c283b,0x14200fa1b273c,0x14000f91a283c,0x14600fc19283d,0x14100f818283d,0x14b00ff18283e,0x14600fb17283e,0x14400fa16293e,0x14500f914293f,0x13e00f5122a3f,0x14200f9122b3f,0x13100ec112b3e,0x12600e3112b3d,0x12900e7112c3d,0x11d00de112c3c,0x2b301b,0x2d3119,0x2f3116,0x313114,0x333111,0x343110,0x35310e,0x36320d,0x37320c,0x393209,0x3b3206,0x40003f413303,0x5d005d423305,0x760075433307,0x8d008b443309,0xa2009f45340b,0xb600b246340d,0xd000ca473410,0xfb00f1493415,0x10200f7493416,0x10800fc493417,0x11401074a3518,0x11a010c4a3419,0x11a010d4a3519,0x12101124a351a,0x13901274b351d,0x140012c4b351e,0x14601314b351f,0x14d01374b3520,0x153013c4b3521,0x15a01414b3522,0x16101464b3523,0x167014c4b3524,0x16e01514b3525]
  | 105 => #[0x16f01524b3625,0x17601574b3626,0x17d015c4b3627,0x18401624b3628,0x18b01674b3629,0x191016c4b362a,0x19801714b362b,0x195016e4a362b,0x19c01734a362c,0x1a301784a362d,0x1aa017c4a362e,0x1b101814a362f,0x1ae017e49362f,0x1b50183493630,0x1bc0188493631,0x1bd018a493731,0x1c5018f493732,0x1c2018c483732,0x1c90191483733,0x1cd0193473734,0x1d40198473735,0x1d10195463735,0x1d9019a463736,0x1dd019c453737,0x1e501a1453738,0x1e2019e443738,0x1e601a0433739,0x1e3019e423739,0x1eb01a342373a,0x1ed01a542383a,0x1e801a041373a,0x1f101a741383b,0x1ef01a540383b,0x1f601aa40383c,0x1f301a73f383c,0x1f001a43e383c,0x1f801a93e383d,0x1f501a73d383d,0x1f601a63b383e,0x1f301a33a383e,0x1f801a639383f,0x1f501a338383f,0x1f101a037383f,0x1e3019532393f,0x1e0019331393f,0x1d4018a30393e,0x1d001872f393e,0x1cd01842e393e,0x1c1017b2d393d,0x1c3017e2d3a3d,0x1bd01782c393d,0x1bf017b2c3a3d,0x1b601752c3a3c,0x1b301712b3a3c,0x1aa016b2b3a3b,0x1a601682a3a3b,0x199015e293a3a,0x1900157293a39,0x18c0153283a39,0x183014c283a38,0x1790145283a37,0x16b013a273a36,0x1620133273a35,0x158012b273a34]
  | 106 => #[0x14e0123273a33,0x1400117263a32,0x13c0115273b31,0x12b0106263a30,0x12d0108263b30,0x132010d273b30,0x1280104273b2f,0x11800f6263b2e,0x11d00fc273b2e,0x11300f3273b2d,0x10800e9273b2c,0xfd00e0273b2b,0xf200d6273b2a,0xe600cc273b29,0xe100c8283b28,0xd500bd283b27,0xc900b2283b26,0xc400ae293b25,0xb700a2293b24,0xa90096293b23,0xa400922a3b22,0x9500842a3b21,0x8500762a3b20,0x8000712b3b1f,0x69005c2c3b1d,0x5400472c3b1c,0x4e00422d3b1b,0x3c002a2d3b1a,0x3800282e3b19,0x3400252e3b18,0x3000222f3b17,0x2d0020303c15,0x1c0014313b13,0x363c0b,0x23a01ed633c38,0x24001f0633c39,0x24701f3633c3a,0x24e01f7633c3b,0x25901fb623c3d,0x24501e9573b3e,0x24201e7563b3e,0x23901e2553b3d,0x23601e0543b3d,0x22f01dc543b3c,0x22d01da533b3c,0x22a01d8523b3c,0x22301d4523b3b,0x22101d2513b3b,0x21701cc503b3a,0x21401ca4f3b3a,0x20d01c64f3b39,0x20a01c44e3b39,0x20301bf4e3b38,0x20101bd4d3b38,0x1f701b64c3b37,0x1ed01af4b3b36,0x1e301a84a3b35,0x1d801a1493b34,0x1d5019e483b34,0x1ce0199483b33,0x1c40192473b32,0x1b9018a463b31,0x1b20184463b30,0x1af0181453b30]
  | 107 => #[0x1a7017c453b2f,0x19c0174443b2e,0x195016e443b2d,0x192016b433b2d,0x1900169433a2d,0x18a0165433b2c,0x17e015a423a2b,0x1760155423a2a,0x16f014f423a29,0x16b014b413a29,0x1630145413a28,0x15c013f413a27,0x158013b403a27,0x1500135403a26,0x148012f403a25,0x13c01243f3a24,0x134011d3f3a23,0x12701123e3a22,0x11f010b3e3a21,0x11701043e3a20,0x10f00fd3e3a1f,0x10100f03d3a1e,0xf900e93d3a1d,0xf000e23d3a1c,0xe800da3d3a1b,0xdf00d23d3a1a,0xcf00c43c3a19,0xc600bc3c3a18,0xbd00b33c3a17,0xb400ab3c3a16,0xb300aa3c3916,0xaa00a23c3a15,0xa000993c3a14,0x96008f3c3913,0x8b00853c3912,0x81007b3c3911,0x7600703c3910,0x6a00653c390f,0x5d00593c390e,0x4f004c3c390d,0x3f003c3c390c,0x2c00293c390b,0x3d3907,0x3d3906,0x3e3902]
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
  k < 6893 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6880 : ∀ i : Fin 13, validPacked (6880+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6893) : validPacked i := by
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
  have hh := validCert_6880 ⟨i-6880,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,1152,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1a00190018001700170016001500140013001200110010000f000e000d000c,0x240024002300230022002100210020001f001f001e001e001d001c001c001b,0x30002f002e002d002c002b002b002b002a0029002800270027002600260025,0x3a003a00390039003800370037003600360035003500340033003300320031,0x460045004500440043004200410040003f003e003e003d003c003b003b003b,0x4d004c004b004b004b004a004a004a00490049004900480047004700460046,0x550055005400530053005300530052005100510050004f004f004e004e004d,0x58005800570057005700570057005700570056005600560056005600550055,0x5a005a00590059005900590059005900590059005900590059005900580058,0x5f005f005f005e005d005d005d005d005d005c005c005b005a005c005b005a,0x6700660066006500640064006400630061006200610060006000600060005f,0x70006f006f006e006d006c006b006a006a006a006a00690069006800680068,0x7c007b007a0079007800770077007600760075007500740073007300720071,0x870086008500840083008300820081008100800080007f007f007e007e007d,0x930092009200910090008f008f008e008d008c008c008b008b008a00890088,0xa0009f009e009e009d009c009c009b009a0099009800970097009600950094,0xac00ac00ab00aa00aa00a900a800a700a600a500a500a400a300a300a200a1,0xb800b700b600b600b500b400b400b300b200b100b100b100b000af00ae00ad,0xc400c300c300c200c100c000bf00bf00be00bd00bd00bc00bb00ba00b900b8,0xd000cf00ce00ce00cd00cc00cc00cb00cb00ca00c900c900c800c700c600c5,0xdc00db00da00d900d900d800d700d600d500d500d400d400d300d200d100d0,0xe600e600e500e500e400e400e300e200e100e100e000e000df00de00de00dd,0xf100f100f000ef00ef00ee00ed00ec00ec00eb00ea00ea00e900e800e700e7,0xfb00fa00fa00f900f800f800f700f600f600f500f400f400f400f300f300f2,0x10501050105010401030103010201020101010000ff00fe00fe00fd00fc00fc,0x10c010c010c010b010b010a010a010a01090109010901080108010701060106,0x113011301120111011101110110011001100110010f010f010f010e010d010c,0x119011901190118011701170116011601150115011501150114011401140113,0x11f011f011e011e011e011e011d011d011d011c011b011b011b011b011a0119,0x12601260125012401240124012301230122012201220121012101210120011f,0x13001300130012f012e012e012d012c012c012b012b012a012a012901280127,0x13b013a013a0139013901380138013701360135013401330132013201320131,0x1470147014601450144014301430142014101410140013f013e013d013c013b,0x1540153015201510150014f014e014d014c014c014b014a014a014901490148,0x16101610160015f015e015d015c015c015b015a015901580157015601560155,0x16e016e016d016c016b016a0169016901680167016701660165016401630162,0x17d017c017b017a01790178017701770176017501740173017201710170016f,0x18b018a018901890188018701860185018401830182018201810180017f017e,0x196019601950195019401930193019201910190018f018e018d018c018c018b,0x1a201a101a0019f019f019e019e019d019c019b019b019a019a019901980197,0x1ab01ab01aa01aa01aa01a901a901a801a801a701a601a501a501a401a401a3,0x1b201b201b101b101b101b001b001b001af01af01af01ae01ae01ad01ac01ac,0x1ba01ba01ba01ba01b901b801b801b701b501b601b501b501b401b301b301b2,0x1c201c101c001bf01bf01bf01bf01be01be01bd01bd01bc01bc01bc01bb01ba,0x1c901c801c801c701c701c701c701c601c601c501c401c401c401c301c301c2,0x1cf01cf01cf01ce01ce01cd01cc01cc01cb01cb01cb01ca01ca01ca01c901c9,0x1d801d701d701d601d601d501d401d401d401d301d201d101d101d101d001d0,0x1e201e101e101e001df01df01de01dd01dd01dc01db01da01da01d901d801d8,0x1ee01ed01ec01eb01ea01ea01e901e801e801e701e601e601e501e401e401e3,0x1f701f701f601f601f501f501f401f401f301f301f201f201f101f101f001ef,0x202020202010201020001ff01ff01fe01fe01fd01fd01fc01fb01fa01f901f8,0x20c020c020b020b020a02090209020802070207020602060205020402040203,0x21802170217021602150215021402130212021102110210020f020e020e020d,0x22402240224022302220222022102200220021f021e021d021c021b021a0219,0x233023202310230022f022f022e022d022c022b022a02290228022702260225,0x24202410240023f023e023d023c023b023a0239023802380237023602350234,0x250024f024e024d024c024b024a024a02490248024702460245024402430243,0x25c025b025a0259025802580257025702560256025502550254025302520251,0x2670266026502650264026302630262026202610260025f025e025d025d025c,0x271027002700270026f026f026e026e026d026c026c026b026a026902690268,0x27b027b027a0279027802780278027702760276027502740273027202720272,0x282028202820282028202810280027f027f027e027d027d027d027c027c027b,0x285028502840284028402840284028402840284028402840284028302820282,0x288028702870286028602860285028602860285028502850285028502850285,0x28f028e028d028d028d028d028c028c028c028b028b028a028a028902880288,0x29902990298029702970296029502940294029302920292029102900290028f,0x2a602a602a502a402a302a302a202a102a102a0029f029e029d029c029b029a,0x2b002af02af02ae02ae02ad02ac02ab02ab02aa02aa02a902a902a802a702a7,0x2bc02bb02ba02b902b802b702b602b602b502b502b402b402b302b202b102b0,0x2c902c802c802c702c602c502c402c302c202c102c102c002bf02be02bd02bc,0x2d702d602d502d402d302d202d102d002d002cf02ce02cd02cc02cb02cb02ca,0x2e402e302e302e202e102e102e002df02de02dd02dc02dc02db02da02d902d8,0x2ee02ed02ed02ec02eb02ea02ea02e902e902e802e702e702e602e502e502e5,0x2fc02fb02fa02f902f802f702f602f502f502f402f302f302f202f102f002ef,0x3070306030603050304030403030303030203010301030002ff02ff02fe02fd,0x314031303130312031103100310030f030e030d030c030b030a030a03090308,0x322032203210320031f031e031d031c031b031b031a03190318031703160315,0x32d032c032c032b032a032a0329032803280327032703260325032403230323,0x33a033a03390338033703370336033503340333033203310330032f032f032e,0x343034303420342034103400340033f033f033f033e033d033c033c033b033a,0x3490349034a0349034803470347034703460346034603450345034503450344,0x34f034f034f034e034e034e034d034c034c034c034c034c034b034b034b034b,0x35503540354035403540354035403520353035203510350035003500350034f,0x35c035b035b035b035a035a035a035a03590357035803570356035503550355,0x3650364036403630362036103610360035f035f035f035e035e035e035d035c,0x37203710370036f036e036d036d036c036c036b036a03690369036803670366,0x37d037c037b037a037a03790379037803780377037703760375037403740373,0x38a038903880387038603850384038303830382038203810380037f037e037e,0x398039703960395039403940393039203910390038f038e038d038d038c038b,0x3a603a503a403a303a203a103a103a0039f039f039e039d039c039b039a0399,0x3b303b203b103b003af03ae03ad03ac03ab03ab03ab03aa03aa03a903a803a7,0x3c103c003c003bf03be03bd03bd03bc03bb03ba03b903b803b703b603b503b4,0x3cc03cb03cb03ca03ca03c903c803c803c703c603c603c503c403c403c303c2,0x3d703d603d603d503d403d303d203d203d103d003d003cf03cf03ce03cd03cd,0x3e003df03df03df03de03dd03dd03dd03dc03db03da03d903d903d803d803d7,0x3e903e903e803e803e803e703e603e503e503e403e403e403e303e203e203e1,0x3f403f303f203f103f103f003f003ef03ee03ee03ed03ec03ec03eb03eb03ea,0x3fd03fc03fb03fb03fa03fa03f903f903f803f803f703f603f603f603f503f4,0x4040404040404030402040204020401040104000400040003ff03ff03fe03fd,0x40a040a040a0409040904090408040804070407040704060406040604060405,0x41004100410040f040f040e040e040e040d040d040d040c040c040c040b040b,0x418041804180417041604160416041604150415041404130412041104110410,0x41f041e041e041d041d041d041d041c041c041b041b041a0419041904190419,0x428042704270426042504250425042404240423042304220422042204210420,0x43304320432043104300430042f042f042e042e042d042d042c042b042a0429,0x440043f043f043e043d043c043b043b043a0439043804370437043604350434,0x44b044a044a0449044804480447044604460445044504440443044204410440,0x45a04590459045804570456045504540453045204510450044f044e044d044c,0x467046604660465046404640463046204610460045f045e045d045d045c045b,0x473047204710470046f046e046e046d046c046b046b046a046a046904680468,0x480047f047f047e047d047c047b047b047a0479047804770476047604750474,0x48d048c048b048a048904880488048704860485048504840484048304820481,0x499049804970496049604950495049404930492049104910490048f048e048e,0x4a204a204a104a104a104a004a0049f049e049d049d049c049b049a049a0499,0x4a904a904a904a804a804a704a704a704a704a604a504a404a404a304a304a3,0x4b004af04af04ae04ae04ad04ad04ac04ac04ab04ab04ab04ab04aa04aa04aa,0x4b404b404b404b404b304b304b304b204b204b204b204b204b204b104b104b1,0x4b804b804b804b804b704b704b704b704b604b604b604b604b604b604b504b4,0x4be04be04be04bd04bd04bc04bc04bb04ba04ba04ba04ba04b904b904b904b8,0x4c704c604c604c504c404c404c404c304c204c104c104c104c004c004bf04be,0x4d004cf04ce04ce04cd04cd04cd04cc04cb04ca04ca04c904c804c804c804c7,0x4d804d704d704d604d504d504d504d404d404d304d204d204d104d104d104d0,0x4e404e304e204e204e104e004e004df04de04dd04dd04dc04db04db04da04d9,0x4f004ef04ee04ed04ed04ec04ec04eb04ea04ea04ea04e904e804e704e604e5,0x4fa04f904f904f804f704f704f604f604f504f404f404f304f204f204f104f1,0x505050405040503050205010501050004ff04ff04fe04fd04fd04fc04fc04fb,0x5100510050f050e050d050c050b050a050905080507050705060505]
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

def localPhase1 : Phase := ⟨146,36,1216,32⟩
def refs1 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010464,0x1a00190018001700170016001500140013001200110010000f000e000e000c,0x240024002300230022002100210511001f001f001e001e001d001c001c001b,0x517002f0516051505140513002b002b002a0029002900270027002600260512,0x3a003a051b0039003800370037051a00360519003500340033003300330518,0x46051f00450045004200420042051e051e051d051d003e003c051c003b003b,0x527052605260526052505240523004a05220522004900490521004705200520,0x56052b052a0054005400540054005305290529052900510051052805270527,0x5900590059005900590059005900590058005b005b005b005b005b052b0056,0x52e052e052d052d052d052d052d052d052d052d052d052c052c052d052c052c,0x53205310531053005300530053005300530052f052e052e052e052e052e052e,0x538053805380537053705370536053505350535053505340533053305330532,0x5410541054105400540053f053e053d053d053c053c053b053a053905390539,0x54b054a054a0549054805470546054505450544054405430543054305420542,0x5560556055505540553055205510550054f054e054e054d054d054c054c054b,0x56105600560055f055f055e055d055c055b055a055a05590559055805580557,0x5700570056f056e056d056c056b056a05690568056705660565056405630562,0x57d057d057c057b057b057a0579057805770576057605750574057305720571,0x589058805870587058605850584058305820581058105810580057f057f057e,0x59605950595059405940593059205910590058f058e058d058c058b058a0589,0x5a205a105a005a0059f059e059e059d059d059c059b059a0599059805980597,0x5ae05ad05ad05ac05ac05ab05aa05a905a805a805a705a605a505a405a305a2,0x5b805b805b705b705b605b605b505b405b305b305b205b205b105b005af05af,0x5c305c305c205c105c105c005bf05be05be05bd05bc05bc05bb05ba05b905b9,0x5ca05ca05ca05ca05c905c905c905c805c805c705c605c605c505c405c405c4,0x5d305d305d305d205d105d105d005d005cf05cf05ce05cd05cd05cc05cb05cb,0x5dc05dc05db05da05da05d905d805d805d705d705d705d605d605d505d405d4,0x5e205e205e205e205e105e105e005df05df05df05de05de05de05dd05dd05dd,0x5e705e705e705e705e605e605e605e605e505e505e405e405e305e305e305e3,0x5ed05ed05ec05ec05ec05ec05eb05eb05eb05eb05ea05ea05ea05ea05e905e8,0x5f205f205f205f105f105f105f005f005ef05ef05ef05ee05ee05ee05ee05ed,0x5fb05fa05fa05f905f805f805f805f705f705f605f505f405f405f405f305f3,0x606060506050604060406030602060106000600060005ff05fe05fe05fd05fc,0x61206110610060f060f060e060e060d060c060b060a060a0609060806080607,0x6200620061f061e061d061c061c061b061a0619061806170616061506140613,0x630062f062e062d062c062b062a062906280627062606250624062306220621,0x63c063c063b063a063906380638063806370636063606350634063306320631,0x64b064a06490648064706460645064506440643064206410640063f063e063d,0x65a06590658065706560655065506540653065206510650064f064e064d064c,0x665066406630663066206610660065f065f065e065d065d065c065b065b065a,0x67206710670066f066f066e066d066c066c066b066a06690669066806670666,0x67b067b067a0679067906780677067606760675067506740674067306730673,0x6820682068106810681068006800680067f067f067f067e067e067d067c067c,0x689068906890689068806880688068706850686068506850684068406840683,0x692069106900690068f068f068f068f068e068d068d068d068c068c068b068a,0x698069706970697069606960696069506950695069406940694069306930693,0x69d069d069d069c069c069c069b069b069a069a069a06990699069906980698,0x6a706a606a506a506a406a306a206a206a106a106a0069f069f069f069e069e,0x6b306b206b206b106b006b006af06ae06ad06ad06ac06ab06ab06aa06a906a8,0x6be06be06bd06bc06bb06bb06ba06b906b906b806b806b706b506b606b506b4,0x6c706c706c606c606c506c506c406c406c306c206c106c106c006c006bf06bf,0x202020202010201020001ff01ff01fe01fe01fd01fd06c901fa01fa01fa06c8,0x6cc06cc020b06cb06ca02090209020802070207020602060205020402040203,0x6da06d906d806d706d606d606d506d406d406d306d206d106d006cf06ce06cd,0x6e606e606e606e506e406e406e306e206e206e106e006df06de06dd06dc06db,0x6f306f206f106f006ef06ef06ee06ee06ed06ec06eb06ea06e906e806e806e7,0x7020701070006ff06fe06fd06fc06fb06fa06f906f806f706f606f506f506f4,0x710070f070e070d070c070b070a070a07090708070707060705070407030703,0x71d071c071c071b071a071a0719071807170716071507150714071307120711,0x727072607250725072407230723072207220721072107200720071f071e071d,0x73207310731073107300730072f072f072e072d072c072b072a072907290728,0x73d073d073c073b073a07390739073807370737073707360735073407330733,0x742074207420742074207410741074007400740073f073f073f073e073e073d,0x745074507440745074507440744074407440744074407440744074307420742,0x748074807480747074707470746074607460746074507450745074507450745,0x7510750074f074f074f074e074d074d074c074c074c074b074a074a07490749,0x75a075907590758075707560755075407540753075307530752075207520751,0x764076407630762076107600760075f075f075e075d075d075c075c075b075a,0x770076f076f076e076e076d076c076b076a0769076807670766076607650765,0x77c077b077a0779077807770776077607750775077407730772077107710770,0x7880788078707860785078407830782078107800780077f077e077d077d077c,0x796079507940793079207910790078f078f078e078d078c078b078a078a0789,0x7a407a307a207a107a007a0079f079e079d079c079b079b079a079907980797,0x7af07ae07ae07ad07ac07ab07aa07a907a907a807a707a707a607a507a507a5,0x7bb07ba07ba07b907b807b707b707b607b507b407b307b307b207b107b107b0,0x7c807c707c607c507c407c307c207c207c107c007bf07be07bd07bd07bc07bc,0x7d407d307d307d307d207d107d007cf07cf07ce07cd07cc07cb07ca07c907c9,0x7e207e207e107e007df07de07dd07dc07db07da07d907d807d707d607d507d5,0x7ec07eb07ea07ea07e907e907e907e807e807e607e707e607e507e407e307e3,0x7f907f807f707f607f507f507f407f407f307f207f207f107f007ef07ee07ed,0x803080108020801080007ff07ff07fe07fe07fd07fd07fc07fb07fb07fa07f9,0x809080908090809080808080807080708060806080608050805080508040804,0x80e080d080d080d080d080d080b080c080c080b080b080a080a080a080a080a,0x812081108110811081108110811081008100810080f080f080f080f080f080e,0x818081708170817081608150815081508140814081308130812081208120812,0x8220822082208210820081f081f081e081d081d081c081b081a081908180818,0x82d082c082c082b082a08290829082808280827082608250825082408230823,0x839083808370836083608350835083408340833083208310830082f082f082e,0x84608450845084408430842084108400840083f083e083d083c083b083a083a,0x85408530852085108500850084f084e084d084c084b084a0849084908480847,0x86108600860085f085e085d085d085c085b085a085908580857085608560855,0x86d086c086c086b086a08690868086708660866086608650865086408630862,0x87b087a087908780877087608760875087408740873087208710870086f086e,0x88608850885088408840883088208810880087f087f087e087d087d087c087c,0x892089108910890088f088f088e088d088c088b088b088a088a088908880887,0x89c089b089b089b089a08990899089908980897089608950894089308930892,0x8a408a408a308a208a208a108a108a008a0089f089f089f089e089d089d089d,0x8ad08ac08ac08ac08ab08aa08aa08aa08a908a808a708a708a708a608a508a5,0x8b508b408b408b308b308b308b208b208b208b108b008b008b008af08ae08ae,0x8bc08bb08bb08bb08ba08ba08ba08b908b908b908b808b808b708b608b608b6,0x8c308c208c208c208c108c108c108c008c008bf08bf08bf08be08be08bd08bc,0x8ca08c908c908c808c808c808c708c708c708c608c608c508c408c408c308c3,0x8d308d308d208d108d108d108d008d008cf08ce08ce08ce08cd08cb08cc08cb,0x8dc08db08db08da08d908d908d908d808d808d708d608d608d508d508d408d4,0x8e408e408e408e308e208e208e208e108e108e008e008df08df08df08de08dd,0x8ed08ed08ed08ec08eb08eb08ea08e908e808e808e708e708e608e608e508e5,0x8f808f708f708f608f508f408f308f308f208f108f108f008f008ef08ef08ee,0x9030902090209010900090008ff08fe08fe08fd08fd08fc08fb08fa08f908f8,0x90e090d090d090c090b090a090a090909080908090709060906090509050904,0x91a0919091909180917091709160915091409130912091109100910090f090e,0x9260925092409230922092109210920091f091e091e091d091d091c091b091b,0x93309320932093109310930092f092e092d092c092c092b092a092909280927,0x940093f093f093e093d093c093c093b093a0939093809370936093509350934,0x94b094a09490948094809470947094609460945094409440943094309420941,0x95409530952095209520951095109500950094f094f094e094d094c094c094b,0x95c095b095b095a095a09590959095909580957095709560956095509550955,0x9610960096009600960095f095f095f095f095e095e095e095e095d095d095d,0x964096409640964096309630963096209620962096209620962096109610961,0x96b096a096a0968096809690969096809660967096609660966096509640964,0x971097009700970096f096f096f096e096d096d096d096c096c096c096c096b,0x976097609760975097509740974097409730973097309720972097209710971,0x97f097e097d097d097c097c097b097b097a097a097a09790979097809780977,0x98809870986098509840984098409830983098209820982098109810980097f,0x995099409940993099209910990098f098f098e098e098d098c098b098a0989,0x99f099e099e099d099c099b099b099a09990999099909980997099709960996,0x9ab09aa09a909a809a709a609a509a509a409a309a309a209a109a109a009a0,0x505050405040503050209af09af050004ff04ff04fe04fd09ae09ad09ad09ac,0x464000009b309b309b209b109b109b0050b0509050905080507050705060505]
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

def localPhase2 : Phase := ⟨146,36,1248,32⟩
def refs2 : Array ℕ := #[0x9bf09be09bd09bc09bb09ba09ba09b909b809b709b709b609b509b509b40000,0x9cb09ca09ca09c909c909c809c709c609c509c409c309c209c109c009c009bf,0x9d509d509d409d409d309d209d209d109d009d009cf09cf09ce09cd09cd09cc,0x9e109e009df09de09dd09dc09dc09dc09db09da09da09d909d909d809d709d6,0x9ee09ee09ed09ec09eb09ea09e909e809e709e609e509e409e309e309e309e2,0x9f709f609f509f509f409f409f409f309f309f209f209f209f109f009ef09ef,0xa020a010a010a010a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09f909f8,0xa080a08005e0a070a070a070a070a060a050a050a050a040a040a030a020a02,0xa0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0a0a09005c005c005c005c0a080a08,0xa0e0a0e0a0d0a0d0a0d0a0d0a0c0a0c0a0c0a0c0a0c0a0c0a0c0a0c0a0c0a0c,0xa130a120a120a110a110a110a100a100a100a0f0a0e0a0e0a0e0a0e0a0e0a0e,0xa190a190a190a170a170a180a170a160a160a160a160a150a140a140a140a13,0xa220a220a220a210a210a200a1f0a1e0a1e0a1d0a1d0a1c0a1b0a1a0a1a0a1a,0xa2c0a2b0a2b0a2a0a290a280a270a260a260a250a250a240a240a240a230a23,0xa370a370a360a350a340a330a320a310a300a2f0a2f0a2e0a2e0a2d0a2d0a2c,0xa420a410a410a400a400a3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a0a390a390a38,0xa510a510a500a4f0a4e0a4d0a4c0a4b0a4a0a490a480a470a460a450a440a43,0xa5e0a5e0a5d0a5c0a5c0a5b0a5b0a5a0a590a580a570a560a550a540a530a52,0xa6a0a690a680a680a670a660a660a650a640a630a620a620a610a600a600a5f,0xa750a740a740a730a730a720a710a710a700a6f0a6f0a6e0a6d0a6c0a6b0a6a,0xa820a810a800a800a7f0a7e0a7e0a7d0a7d0a7c0a7b0a7a0a790a780a770a76,0xa8c0a8b0a8b0a8a0a8a0a890a880a870a860a860a850a850a840a830a830a82,0xa960a960a950a950a940a940a930a920a910a900a8f0a8f0a8e0a8d0a8d0a8d,0xaa10aa10aa00a9f0a9f0a9e0a9d0a9c0a9c0a9b0a9a0a9a0a990a980a970a97,0xaa90aa90aa80aa80aa70aa70aa70aa60aa60aa50aa50aa50aa40aa30aa20aa2,0xab10ab10ab10ab00aaf0aaf0aae0aae0aad0aad0aad0aac0aac0aab0aaa0aaa,0xaba0aba0aba0ab90ab90ab80ab70ab70ab60ab60ab50ab40ab40ab30ab20ab2,0xac10ac10ac00ac00abf0abf0abf0abe0abe0abe0abd0abd0abd0abc0abb0abb,0xac60ac60ac60ac60ac50ac50ac40ac40ac30ac30ac30ac30ac20ac20ac20ac2,0xacb0acb0aca0aca0aca0aca0ac90ac90ac90ac90ac80ac80ac80ac80ac80ac7,0xad20ad20ad20ad10ad10ad00acf0acf0ace0ace0ace0acd0acd0acd0acc0acb,0xadb0ada0ada0ad90ad80ad80ad80ad70ad70ad60ad50ad40ad40ad40ad30ad3,0xae60ae50ae40ae30ae30ae20ae20ae10ae00ae00ae00adf0ade0ade0add0adc,0xaf20af10af00aef0aef0aee0aee0aed0aec0aeb0aea0aea0ae90ae80ae80ae7,0xb000b000aff0afe0afd0afc0afc0afb0afa0af90af80af70af60af50af40af3,0xb0f0b0e0b0d0b0c0b0b0b0a0b090b090b080b070b060b050b040b030b020b01,0xb1b0b1b0b1a0b190b180b170b170b170b160b150b150b140b130b120b110b10,0xb2a0b290b280b270b260b250b240b240b230b220b210b200b1f0b1e0b1d0b1c,0xb390b380b370b360b350b340b340b330b320b310b300b2f0b2e0b2d0b2c0b2b,0xb440b430b420b420b410b400b3f0b3e0b3e0b3d0b3c0b3c0b3b0b3a0b3a0b39,0xb510b500b4f0b4e0b4e0b4d0b4c0b4b0b4b0b4a0b490b480b480b470b460b45,0xb5a0b5a0b590b580b580b570b570b560b560b550b540b530b530b520b520b52,0xb610b610b600b600b600b5f0b5f0b5f0b5e0b5e0b5e0b5d0b5d0b5c0b5b0b5b,0xb680b680b680b680b670b670b670b660b650b650b640b640b630b630b630b62,0xb710b700b700b700b6f0b6f0b6e0b6e0b6d0b6c0b6c0b6c0b6b0b6b0b6a0b69,0xb780b770b760b760b750b750b750b740b740b740b730b730b730b720b720b72,0xb7e0b7e0b7e0b7d0b7d0b7d0b7c0b7c0b7b0b7b0b7b0b7a0b7a0b7a0b790b78,0xb870b860b860b860b850b840b830b830b820b820b820b810b810b800b7f0b7f,0xb920b910b910b900b8f0b8f0b8e0b8d0b8c0b8c0b8b0b8a0b8a0b890b880b88,0x6be06be06bd06bc06bb06bb06ba06b906b906b806b806b806b606b606b60b93,0x1f701f706c601f601f506c506c406c406c306c206c106c106c006c006bf06bf,0xb9b0b9a0b990b990b980b970b970b960b960b950b9401fc01f901f901f901f8,0xba70ba70ba60ba60ba50ba40ba30ba20ba10ba10ba00ba00b9f0b9e0b9d0b9c,0xbb50bb40bb30bb20bb10bb10bb00baf0baf0bae0bad0bac0bab0baa0ba90ba8,0xbc10bc10bc10bc00bbf0bbf0bbe0bbd0bbd0bbc0bbb0bba0bb90bb80bb70bb6,0xbcf0bce0bcd0bcc0bcb0bcb0bca0bca0bc90bc80bc70bc60bc50bc40bc30bc2,0xbde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd30bd20bd10bd10bd0,0xbec0beb0bea0be90be80be70be60be60be50be40be30be20be10be00bdf0bdf,0xbf30bf20bf20bf10bf00bf00bef0bef0bee0bee0b450b450b430b420bed0b41,0xbfe0bfd0bfc0bfb0bfa0bf90bf90bf80bf80bf70bf70bf60bf60bf50bf40bf3,0xc090c080c080c080c070c070c060c060c050c040c030c020c010c000c000bff,0xc140c140c130c120c110c100c100c0f0c0e0c0e0c0e0c0d0c0c0c0b0c0a0c0a,0xc190c190c190c190c190c180c180c170c170c170c160c160c160c150c150c14,0xc1c0c1c0c1b0c1b0c1b0c1b0c1b0c1b0c1b0c1b0c1b0c1b0c1b0c1a0c190c19,0xc1f0c1f0c1f0c1e0c1e0c1e0c1c0c1d0c1d0c1c0c1c0c1c0c1c0c1c0c1c0c1c,0xc280c270c260c260c260c250c240c240c230c230c230c220c210c210c200c20,0xc300c2f0c2f0c2e0c2d0c2c0c2b0c2b0c2b0c2a0c2a0c2a0c290c290c290c28,0xc3b0c3b0c3a0c390c380c370c370c360c360c350c340c330c320c310c310c30,0xc470c460c460c450c450c440c430c420c410c400c3f0c3e0c3d0c3d0c3c0c3c,0xc510c500c500c4f0c4e0c4d0c4c0c4c0c4b0c4b0c4a0c4a0c490c480c480c47,0xc5d0c5d0c5c0c5b0c5a0c590c590c580c570c560c560c550c540c530c520c51,0xc6a0c690c680c670c660c650c640c630c630c620c620c610c600c5f0c5f0c5e,0xc770c760c760c750c740c740c730c720c710c700c6f0c6f0c6e0c6d0c6c0c6b,0xc830c820c810c800c7f0c7e0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c790c780c78,0xc900c8f0c8f0c8e0c8d0c8c0c8b0c8a0c890c880c870c870c860c850c850c84,0xc9d0c9c0c9c0c9b0c9a0c990c980c970c960c950c940c930c920c920c910c91,0xca80ca70ca70ca70ca60ca50ca50ca40ca40ca30ca20ca10ca00c9f0c9e0c9e,0xcb40cb40cb30cb20cb10cb00caf0caf0cae0cae0cad0cac0cab0caa0ca90ca9,0xcbf0cbe0cbd0cbc0cbb0cba0cba0cb90cb90cb80cb80cb80cb70cb60cb50cb5,0xcca0cc90cc90cc80cc70cc70cc60cc60cc50cc40cc40cc30cc20cc10cc10cc0,0xcd40cd30cd30cd30cd20cd10cd00ccf0ccf0cce0cce0ccd0ccc0ccc0ccb0cca,0xcda0cda0cda0cda0cd90cd90cd90cd90cd80cd80cd70cd60cd60cd60cd50cd5,0xcdf0cde0cde0cde0cde0cde0cdd0cdd0cdd0cdd0cdc0cdb0cdb0cdb0cdb0cdb,0xce40ce30ce30ce30ce30ce30ce30ce20ce20ce20ce00ce10ce10ce00ce00cdf,0xceb0cea0cea0cea0ce90ce80ce80ce80ce60ce60ce70ce60ce50ce40ce40ce4,0xcf50cf50cf50cf40cf30cf20cf20cf10cf00cf00cef0cee0ced0cec0ceb0ceb,0xd000cff0cff0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cf90cf80cf80cf70cf60cf6,0xd0c0d0b0d0a0d090d090d080d080d070d070d060d050d040d030d020d020d01,0xd190d180d180d170d160d150d140d130d130d120d110d100d0f0d0e0d0d0d0d,0xd270d260d250d240d230d230d220d210d200d1f0d1e0d1d0d1c0d1c0d1b0d1a,0xd350d340d330d320d310d300d300d2f0d2e0d2d0d2c0d2b0d2a0d290d290d28,0xd410d400d400d3f0d3e0d3d0d3c0d3b0d3a0d3a0d3a0d390d390d380d370d36,0xd4e0d4d0d4d0d4c0d4b0d4a0d4a0d490d480d480d470d460d450d440d430d42,0xd5a0d590d590d580d580d570d560d550d540d530d520d510d500d500d4f0d4f,0xd660d6509db0d640d630d620d610d600d5f0d5e0d5e0d5d0d5d0d5c0d5b0d5b,0xd6f0d6e0d6e0d6e0d6d0d6c0d6c0d6c0d6b0d6a0d6a0d690d680d670d670d66,0xd770d770d760d760d760d750d750d740d740d730d720d720d710d700d700d70,0xd800d7f0d7f0d7f0d7e0d7d0d7d0d7d0d7c0d7b0d7a0d7a0d7a0d790d780d78,0xd890d880d880d870d870d870d860d860d860d850d840d840d840d830d820d81,0xd900d8f0d8f0d8f0d8e0d8e0d8e0d8d0d8d0d8d0d8c0d8c0d8b0d8a0d8a0d8a,0xd960d950d950d950d940d940d940d930d930d920d920d920d910d9108be0d90,0xd9c08ca08ca0d9b0d9b0d9b0d9a0d9a0d9a0d990d990d980d970d970d960d96,0xda40da40da30da20da20da20da10da10da00d9f0d9f0d9f0d9e0d9d08cb0d9d,0x8dc08dc08dc0dab0daa0daa0daa0da90da90da80da70da70da60da60da50da5,0xdae08e408e40dad0dac08e208e208e108e108e008e008df08df08df08dd08dd,0xdb70db70db70db60db50db50db40db30db20db20db10db10db00db008e50daf,0x8f80dbe0dbe08f608f508f50dbd0dbd0dbc0dbb0dbb0dba0dba0db90db90db8,0x9030902090209010900090008ff08fe08fe08fd08fd08fc08fb08fa0dbf08f8,0xdc0090d090d090c090b090a090a090909080908090709060906090509050904,0xdc80dc70dc70dc60dc50dc509160dc40dc3091309120dc20dc10910090f0dc0,0x9260dd30dd20dd10dd00dcf0dcf0dce0dcd0dcc0dcc0dcb0dcb0dca0dc90dc9,0x933093209320931093109300dd7092e092d0dd60dd6092b092a0dd50dd40927,0x940093f093f093e093d093c093c093b093a0939093809370936093509350934,0x94b094a09490948094809470947094609460945094409440943094309420941,0x95409530952095209520951095109500950094f094f094e094d094c094c094b,0x95c095b095b095a095a09590959095909580957095709560956095509550955,0x9610dda0dda096009600dd90dd9095f095f0dd8095e095e095e095d095d095d,0xdde0dde0dde0dde0ddd0ddd0ddd0ddc0ddc0ddc0ddc0ddc0ddc0ddb0ddb0961,0x96a096a096a09690969096909690969096709670967096709670ddf0dde0dde,0x971097009700970096f096f096f096e096d096d096d096c096c096c096c096a,0x9760de009760975097509740974097409730973097309720972097209710971,0xde70de60de50de50de40de40de30de30de20de20de2097909790de10de10977,0xdee098709870ded0dec0dec0dec0deb0deb0dea0dea0dea0de90de90de80de7,0x9950df009940993099209910990098f098f098e098e098e098b098b098a0def,0xdfa0df90df90df80df70df60df60df50df40df40df40df30df20df20df10996,0xe050e0409aa0e030e020e010e000e000dff0dfe0dfe0dfd0dfc0dfc0dfb0dfb,0xe110e100e100e0f0e0e0e0d0e0d0e0c0e0b0e0b0e0a0e090e080e070e070e06,0xe1705100510050f050e050e0e160e15050a050a0e140e130e130e120e11]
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

def localPhase3 : Phase := ⟨182,37,1216,64⟩
def refs3 : Array ℕ := #[0xe220e210e200e200e1f0e1e0e1e0e1d0e1c0e1b0e1b0e1a0e190e190e180e17,0xe2e0e2d0e2c0e2b0e2b0e2a0e290e290e280e270e270e260e250e240e240e23,0xe380e380e370e370e360e350e350e340e330e330e320e320e310e300e300e2f,0xe410e400e3f0e3f0e3e0e3d0e3c0e3c0e3b0e3a0e390d620d620d600d600d5f,0xe4c0e4b0e4a0e4a0e4909eb09eb0e480e470e460e460e450e440e430e430e42,0x9f90e560e5609f60e550e540e540e530e520e510e500e500e4f0e4e0e4e0e4d,0xa030e5d0e5d0e5d0e5c0e5b0e5b0e5b0e5a0e5a0e5a09fd0e590e580e570e57,0xa090e630e620e620e620e620e610a070e600e5f0a050a050a050e5e0a030a03,0xa0d0a0d0a0d0a0c0a0c0e640a0b0a0b0a0b052f052f052f0a090a090a090a09,0xe650e650a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d0a0d,0xa130e670a130a110a110a110a110a110a110e660e650e650e650e650e650e65,0xe6d0a190a190e6c0e6c0a180a180e6b0e6b0e6a0e6a0e690e690e680e680a13,0xe730e730a220e720e720a200a200e710e700e700e700e6f0e6f0e6e0a1a0a1a,0xe7c0e7b0e7b0e7a0e7a0a280a280e790e780e770e770e760e760e750e740e74,0xe870a370e860e860e850e850e840e830e820e810e800e7f0e7f0e7e0e7d0e7c,0xe910e900a410e8f0a400e8e0e8e0e8d0e8c0e8b0e8b0e8a0e8a0e890e880a38,0xe9a0a510a500a500a4e0e990a4d0e980e970e960e950e940e940e930a450e92,0xa5e0ea10a5d0a5c0a5c0ea00a5b0e9f0e9e0a580a580e9d0e9c0e9c0e9b0a52,0xea60ea50a680a680a670a660a660a650a640a630a630a630ea40ea30ea30ea2,0xeae0ead0ead0a730a730eac0a710eab0eaa0a6f0a6f0ea90ea80ea70ea70ea6,0xeb80eb70eb60eb60eb50eb40eb30eb20eb20eb10a7a0a7a0a790eb00eb00eaf,0xec00ebf0ebf0ebe0ebe0ebd0ebd0ca20ebc0ebc0ebb0ebb0eba0eb90eb90eb8,0xecb0eca0ec90ec90ec80ec80ec70ec70ec60ec60ec50ec40ec30ec20ec10ec1,0xed50ed50ed40ed40ed30ed20ed20ed10ed10ed00ecf0ecf0ece0ecd0ecc0ecc,0xede0edd0edd0edd0edc0edb0eda0ed90ed90ed80ed70ed70ed70ed60ed60ed6,0xee70ab30ab30ab30ee60ee60ee60ee50ee40ee30ee20ee20ee10ee00ee00edf,0xabe0abd0eec0eec0abb0eeb0eeb0eea0eea0ab80ab80ab80ab70ee90ee80ee7,0xeef0eee0eee0eee0eee0ac20eed0eed0ac00ac00ac00abf0abf0abf0abe0abe,0xef50ef50ef50ef50ef40ef30ef30ef30ef30ef20ef10ef10ef00eef0eef0eef,0xefc0efc0efb0efb0efb0efb0efa0efa0efa0ef90ef80ef80ef80ef80ef70ef6,0xf020f020f020f010f010f010f000f000eff0eff0eff0efe0efe0efd0efd0efc,0xada0ada0f0b0f0a0f090f090f090f080f070f060f050f040f040f040f030f03,0xae60f140f140ae30f130f120f110ae10f100f100f100f0f0f0e0f0e0f0d0f0c,0xaf10af10af00aef0aef0f180f180f170aeb0aeb0aea0f160ae90ae80f150ae6,0xb000b000afe0afe0f1a0afc0afc0afb0afa0af90af80af60af60af50f190af3,0xb0f0b0e0b0d0b0c0b0b0f1d0f1c0b090b080f1b0b060b050b040b030b020b01,0xb1b0b1b0b1a0b190b180b170b170b170b160b150b150f1f0f1e0b120b110b10,0xb2a0b290b280b270b260b250f210b240b230f200b210b200b1f0b1e0b1d0b1c,0xf240b380b370b360b350b340b340b320b320f230b300b300f220b2d0b2c0b2b,0xb430b430bed0bed0b410beb0beb0b3e0f280f270b3c0f260b3b0f250f250b39,0xf2f0f2e0f2d0f2c0f2c0b4c0b4c0f2b0f2b0b490b490f2a0f2a0b470b460f29,0xf370f370f360f360f360f350f350f340f340f330f320f310f310f300f300f30,0xf400f400f3f0f3e0f3e0f3d0f3c0f3c0f3b0f3b0f3b0f3a0f3a0f390f380f38,0xf480f470f470f470f460f460f460f450f440f440f430f430f420f410f410f40,0xf4f0f4e0f4e0f4e0f4e0f4d0f4c0f4c0f4c0f4b0f4b0f4b0f4b0f4a0f490f48,0xf530b7b0f530f520f520b780b780b780b760b760f510f500f500f500f4f0f4f,0xf5c0f5c0f5b0f5b0f5b0f5a0f590f580f570f570f560f560f560f550f550f54,0xf650f640f630f630f630f620f620f610f610f610b840f600f600f5f0f5e0f5d,0xf6c0f6b0f6b0f6b0f6a0f6a0f6a0f690f690f680f670f670f670f660f660f65,0xf750f750f740f730f720f720f710f700f700f6f0f6f0f6f0f6e0f6d0f6d0f6c,0xf7f0f7e0f7d0f7d0f7c0f7c0f7b0f7b0f7a0f7a0f790f790f780f770f760f76,0xf880f880f870f870f860f850f850f840f840f830f830f820f810f810f810f80,0xf940f940f930f920f910f900f900f8f0f8e0f8e0f8d0f8d0f8c0f8b0f8a0f89,0xf9a06d806d806d706d60f990f9806d406d406d30f970f960f9506ce06ce06cd,0x6e606e606e606e506e406e40f9c06e206e206e006e006df06de0f9b06dc06db,0x6f30fa006f106f006ef06ef0f9f06ee0f9e06ec06eb06ea06e90f9d06e806e7,0xfa30701070106ff0fa206fd06fc06fb06fb06f906f806f806f606f506f50fa1,0x711070f0fa9070d0fa8070b070b070a0fa707080fa607060fa50fa40fa40703,0xfb00faf0faf071b0fae071a0fad07180fac07160fab07150faa071307130711,0x727072607250725072407230723072207220fb407210fb307200fb20fb10fb0,0x732073107310731073007300fb5072f072e072c072c072b072a072907290728,0x73d073d073c0fb6073907390739073807370737073707360735073407330733,0x742074207420742074207410fb8074007400fb7073f073f073f073e073e073d,0x745074507440744074407440744074407440744074407440744074307420742,0xfbb074907490fba0fba07470fb9074707470fb90fb90fb90fb9074507450745,0x7520fbf0fbe0fbe0fbe074f0fbd0fbd0fbd074d074d0fbc074b074b0fbb0fbb,0xfc60fc6075a0fc507580fc40fc30fc20fc20fc10fc10fc10fc00fc00fc00752,0xfd20fd10fd00fcf0fce0fce07610fcd0fcc0fcc0fcb0fca0fc90fc80fc80fc7,0xfdd0fdc0fdc0fdb0fda0fd90fd80fd70fd70fd60fd60fd50fd507670fd40fd3,0xfe90fe80fe80fe70fe60fe60fe50fe50fe40fe30fe20fe10fe00fdf0fdf0fde,0xff407880ff30ff20ff10ff00ff00fef0fee0fee07810fed0fec0feb0fea0fe9,0x796079507950ffc079207920ffb0ffa0ff90ff80ff8078c0ff70ff60ff60ff5,0x100307a207a207a1100207a0079f079e079d079d100110000fff0ffe0ffe0ffd,0x7af07ae10071006100507aa07aa07a907a907a807a707a707a607a510041004,0x1012101110111010100f07b7100e100d100d100c100b100b100a100910091008,0x101e101d101c101b101a101a10191019101810171016101510141014101307bc,0x10291028102710271026102510251024102310221022102110201020101f101f,0x10351035103410331032103110301030102f102f102e102e102d102c102b102a,0x103f103e103d103d103c103c103b103a103a1039103910381037103610361036,0x104910481048104710471047104610461045104410431042104110401040103f,0x105310521052105210511050104f104f104f07ff104e104d104c104b104a1049,0x80b105910581058105810581058105710561056105510551055080610541054,0x105d105d105c105c105c105b105b105b105b105a105a105a105a105a1059080b,0x1062106110601060106010601060105f105f105f105f105f105f105e105e105d,0x1068106710661066106510651065106410631063106310631062106210621062,0x8220822106d106c106b106a106a1069081c081c081c08190819081908181068,0x82d082c1074107310721071107110701070106f0826106e106e082408230823,0x8390838107a1079107910781078107710770832083210761075082f082f082e,0x8461082108210811080107f107e107d107d083e083e107c107b083b083a083a,0x108c108b108b108a1089108810871086108510841084084a0849084910830847,0x109610951095109410931092109210911090108f0859085808580856108e108d,0x109f109e109e109d109c109b0868086708660866109a08650865109910981097,0x10aa0879087910a910a8087610a70875087410a610a510a410a310a210a110a0,0x10b510b410b3088410b210b110b010b010af10ae10ae10ad10ac10ac10ab10ab,0x10c010bf10bf10be10bd10bd10bc10bb10ba10b910b910b810b810b7088810b6,0x10c910c810c810c810c710c610c610c610c510c410c410c310c310c210c110c0,0x10d110d110d010d010d010cf10ce10cd10cd10cc10cc10cc10cb10ca10ca10ca,0x10da10d910d810d810d810d710d610d610d510d510d410d410d410d310d310d2,0x10e210e110e110e110e110e010df10df10de10de10dd10dc10dc10db10da10da,0x10e810e710e710e710e610e610e510e510e510e410e410e410e310e310e210e2,0x10ef10ee10ee10ed10ed10ed10ec10ec10ec10eb10eb10ea10ea10ea10e910e8,0x10f610f510f410f310f310f210f210f210f110f110f110f010f010ef10ef10ef,0x10fd10fc10fc10fb10fb10fa10fa10fa10f910f910f910f810f710f710f510f6,0x1104110411041103110311021102110111011100110010ff10fe10fe10fe10fe,0x110c110c110c110b110a110a1109110811081107110711061106110611051105,0x1114111411141113111211121111111111101110110f110f110e110e110d110d,0x11211120111f111e111d111d111c111b111a1119111911181117111611161115,0x112c112b112b112a112911281127112611261125112511241123112311221121,0x113a113911391138113711361136113511341133113211311130112f112e112d,0x1148114711461145114411441143114211411140113f113e113d113d113c113b,0x1155115411531152115111501150114f114e114d114d114c114b114a11491149,0x116111601160047e047e115f115e115d115c115b115b115a1159115811571156,0x1168048c048c1167048a11660488116504861164048511630484116211620481,0x116d04980498116c0496116b116b049404940492116a116a049004901169048e,0x11721172117104a104a111701170049f049f116f116f049c049c116e049a116d,0x117604a9117604a804a8117511751175117504a604a6117411741173117304a3,0x4b004ae04ae04ae04ae04ac04ac04ac04ac1178117811781178117711771177,0x4b404b304b304b304b304b304b304b204b2117911791179117904b004b004b0,0x4b804b804b704b704b704b704b604b604b604b604b6117a117a117a04b404b4,0x4be117b04bd04bd04bd04bc04bc04bb04ba04ba04ba04b904b904b904b804b8,0x11831182118211811181118111801180117f117e117e04c104c0117d117c04be,0x118c118b118a118a118911891188118811871186118611851185118511841183,0x119511941194119311921192119111901190118f118f118f118e118e118d118c,0x11a0119f119e119e119d119c119c119b119b119a119911981197119711961196,0x11ac11ab11aa11a911a911a811a711a611a511a511a411a311a211a211a111a1,0x11b811b711b611b511b411b411b311b311b211b111b111b011af11ae11ad11ad,0x11c411c311c311c211c111c011c011bf11be11bd11bc11bb11bb11ba11ba11b9,0xe1711cf11ce11ce11cd11cc11cb11ca11c911c811c811c711c611c611c511c4]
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

def localPhase4 : Phase := ⟨219,74,1152,64⟩
def refs4 : Array ℕ := #[0x11d3000b000a000a11d200070007000611d111d0000400030002000200010000,0x11df11de11dd11dc11db11da11d9001511d811d711d711d611d511d4000e11d3,0x11eb11ea11e911e911e811e711e711e611e511e411e311e311e211e111e111e0,0x11f711f611f511f411f311f211f211f211f111f011ef11ee11ee11ed11ed11ec,0x1203120312021201120011ff11ff11fe11fd11fc11fb11fa11f911f911f911f8,0x120d120c120c120b1209120a1209120812081207120712071206120512041204,0x12121211121112111211121012101210120f120f120f0522120e120e120d120d,0x560056052a052a052a00540054005412151215121412141214121312121212,0x59005912171217121712171217121700571216121612161216121612161216,0x5a005a00590059005900590059005900590059005900590059005900590059,0xe60005f005f005e005e005e005e005d005d005c005c005b005b005c005b005a,0x121b00670067121a121a0065006512190063121800630e5e0060006000600e60,0x12241224122412231223122212211220121f121f121f121e121e121d121c121c,0x1230122f122e122d122c122b122a122912281227122712261226007412251225,0x123a123912381238123712371236123512341233123312321232123112311230,0x12451244124412431243124212411240123f123e123e123d123d123c123c123b,0x125100a012501250124f124e124e124d124c009a124b124a1249124812471246,0xac00ac00ab125600aa00a900a9125500a61254125400a41253125300a21252,0x125a125900b600b6125800b400b400b3125700b100b100b100b000af00ae00ad,0x12641263126312621262126112601260125f125e125e125d125c125b00b9125a,0x1270126f126e126e126d126c126c126b126b126a126912691268126712661265,0x127c127b127a1279127812771277127612751275127412741273127212711270,0x128712861285128512841283128212821281128112801280127f127e127e127d,0x12931293129212911290128f128e128d128d128c128b128b128a128912881288,0x129e129e129e129d129c129b129a129912981297129712961296129512941294,0x12a612a612a612a512a412a312a312a312a212a212a112a012a0129f129f129f,0x12af12ae12ae12ae12ad12ac12ac12ac12ab12ab12aa12a912a912a812a712a7,0x12b512b512b412b412b312b312b312b312b212b212b212b112b112b112b012af,0x12bb12bb12bb12ba12b912b912b812b812b712b712b712b712b612b612b612b6,0x12c012c012bf12bf12bf12bf12be12be12be12be12bd12bd12bc12bc12bc12bb,0x12c812c812c712c612c612c612c512c512c412c412c412c312c212c212c112c0,0x12d212d212d212d112d012cf12ce12cd12cd12cc12cc12cb12ca12ca12c912c9,0x12dd12dc12dc12db12da12d912d912d812d712d712d612d512d412d412d412d3,0x14712e5014601440144014312e412e312e212e2013f12e112e012df12de12dd,0x1540153015201510150014f014e12e9014c12e812e7014a12e6014901490148,0x16101610160015f015e015d015c015c015b015a015901580157015601560155,0x16e016e016d016c016b016a0169016901680167016701660165016401630162,0x17d017c017b017a01790178017701770176017501740173017201710170016f,0x12ed12ec018912eb0188018601860184018412ea0182018201810180017f017e,0x12f612f612f512f512f412f312f312f212f212f1018e12f012ef12ee12ee018b,0x13021301130012ff12ff12fe12fe12fd12fc12fb12fb12fa12fa12f912f812f7,0x130a130a13091309130913081308130713071306130513041304130313031303,0x13121312131113111310130f130f130f130e130e130e130d130d130c130b130b,0x131a131913191319131813181317131613141315131413141313131313131312,0x132213211320131f131f131f131e131e131e131d131d131d131d131c131b131a,0x1329132813281328132713271327132613261325132413241323132313231322,0x133013301330132f132e132d132c132c132b132b132b132b132a132a13291329,0x133a133913391339133813371336133613351335133413331332133213311331,0x13441343134313431342134213411340133f133f133e133d133d133c133b133b,0x134f134e134d134c134b134b134a134913491348134713471346134613451344,0x1358135813571357135613561355135513541354135313531352135213511350,0x13621362136113611360135f135f135e135e135d135d135c135a135b135a1359,0x136b136b0f93136a136913681368136713661366136513650f8c136413641363,0x13761375137513741373137313720212137113701370136f136e136d136d136c,0x22402240224022302220222137802200220021e021e021d1377021a021a0219,0x137b023202320230137a022f022e022e022c1379022a022a0228022702270225,0x138102411380137f137e023d023d023b023b0239137d0238137c023602360234,0x251138b024f138a13891388024b024b13871386138513841383138202440244,0x25c025b025a025902580258139202571391025613900255138f138e138d138c,0x2670266026502650264026302630262026202610260025f025e025d025d025c,0x271027002700270026f026f026e026e026d026c026c026b026a026902690268,0x27b027b027a0279027802780278027702760276027502740273027202720272,0x282028202820282028202810280027f027f027e027d027d027d027c027c027b,0x285028502840284028402840284028402840284028402840284028302820282,0x1397139713971396139613961395139413941393139313931393139302850285,0x139f139e139d139d139c139c139b139b139a139a139a13991399139913981397,0x13a813a813a713a613a513a413a313a213a213a113a113a113a013a013a0139f,0x13b413b413b313b213b113b113b113b013b013af13ae13ad13ac13ab13aa13a9,0x13bf13be13be13bd13bd13bc13bb13ba13ba13b913b913b813b713b613b513b5,0x13cd13cc13cb13ca13c913c913c813c713c613c513c413c413c313c213c113c0,0x13da13d913d913d813d713d613d513d413d313d313d213d113d013cf13cf13ce,0x13e813e713e613e513e413e413e313e213e213e113e013df13de13dd13dc13db,0x2e402e302e302e213ed13ed13ec02df02de02de13eb13eb13ea02da02da13e9,0x13f413f313f313f213f113f013f013ef13ef13ee02e402e402e502e502e502e5,0x1401140013ff13fe13fd13fc13fc13fb13fa13f913f813f813f713f613f502ef,0x140d140c140c140b140a140a1409140814071406140514041403140314021402,0x141a141914191418141714161416141514141413141214111410140f140e140e,0x1425142414231423142214221421142114201420141f141e141d141c141b141b,0x1430142f142f142f142e142e142d142c142b142a142a14291428142714271426,0x143c143b143b143a143914391438143814371436143514341433143214321431,0x14451445144414441443144214411441144114401440143f143e143e143d143c,0x144b034d144a034d034d144a1449144914481448144714471447144614461446,0x144e144e144e144e144e144d144c144c144c144c144c144c144b144b144b144b,0x14541453145314531453145214521451145114511450145014501450144f144e,0x35c035b035b035b035a035a035a035a03590357035803570356035514541454,0x3650364036403630362036103610360035f035f035f035e035e035e035d035c,0x37203710370036f036e036d036d036c036c036b036a03690369036803670366,0x37d037c037b037a037a03790379037803780377037703760375037403740373,0x38a038903880387038603850384038303830382038203810380037f037e037e,0x1458039714570395145603941455039203910390038f038e038d038d038c038b,0x3a603a503a403a3145b03a103a103a0145a039f1459039d039d039b039b0399,0x145d03b203b1145c03af03ae03ad03ac03ab03ab03ab03aa03aa03a903a803a7,0x1464146314631462146103bd03bd146003ba03ba145f03b703b7145e03b403b4,0x146f146e146e146d146d146c146b146b146a1469146914681467146714661465,0x1479147814781477147614761475147514741473147314721472147114701470,0x14831482148114811480147f147f147f147e147d147c147b147b147a147a1479,0x148c148c148b148b148b148a1489148814881487148614861485148414841484,0x1495149314941493149214911491149114901490148f148f148e148d148d148d,0x149d149c149b149b149b149a1499149914981498149714961496149614951495,0x14a414a414a314a314a214a214a214a214a114a114a014a0149f149f149e149e,0x14ab14aa14aa14aa14a914a914a814a714a714a614a614a614a514a514a514a5,0x14b214b214b114b014b014b014af14af14af14ae14ae14ad14ac14ac14ac14ab,0x14b914b914b914b814b714b714b714b714b514b514b614b514b414b314b314b2,0x14c114c014c014bf14bf14bf14bf14be14bd14bc14bc14bc14bb14bb14ba14ba,0x14c914c914c914c814c714c714c714c614c614c514c514c414c414c414c314c2,0x14d414d314d314d214d114d014cf14cf14ce14ce14cd14cd14cc14cc14cb14ca,0x14e014df14df14de14dd14dd14dc14dc14db14da14d914d814d814d714d614d5,0x14ea14e914e914e814e714e714e614e514e514e414e414e314e214e214e114e0,0x45a14f014f0045814ef045614ee045414ed045214ec044f044f044d044d14eb,0x46704660466046504640464046304620461045f045f045e045d14f1045c045b,0x473047204710470046f046e046e046d046c046b046b14f2046a046904680468,0x48014f6047f047e047d047c14f5047b14f404790479047714f3047604750474,0x48d048b048b048a048904880488048704860485048504840484048304820481,0x14fa0497049714f914f9049504950493049314f804910491048f048f048e14f7,0x1502150215011501150014ff14ff049e14fe14fd14fd049b14fc14fb14fb0499,0x150a150a150a1509150915081507150715071506150615051505150415031503,0x150f150e150e150e150e150d150d150d150d150c150c150c150c150b150b150b,0x15131513151315131513151315121511151115111511151115111510150f150f,0x15151515151504bb04bb04bb04bb04ba04ba04ba04ba04ba04b904b915141514,0x151b151b151b151a151a151a1519151815181517151715171516151615161516,0x15231523152215211521152015201520151f151f151e151e151e151d151c151c,0x152c152c152b152b152a15291529152915281528152715261526152515251524,0x1535153415341533153215321532153115311530152f152f152e152e152e152d,0x1540153f153e153e153d153c153c153b153a1539153915381537153715361536,0x154c154b154b154a154a15491548154715461546154615451544154315421541,0x15561555155515541553155315521552155115501550154f154e154e154d154d,0x156215611560155f155e155d155d155c155b155b155a15591559155815581557,0x51005101568050d050d050c050b1567156615651564156415631562]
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

def localPhase5 : Phase := ⟨219,37,1216,64⟩
def refs5 : Array ℕ := #[0xe230e210e200e20156a0e1e0e1e0e1d0e1c15690e1b0e1a0e190e190e180e17,0x15710e2d0e2d15700e2b156f156e156e0e28156d156d0e26156c156b0e240e23,0xd5e0d5e157715770e3615761576157515740e33157315730e31157215720e2f,0x15800e41157f157f157e157d0e3d0e3d157c157b157a157915790d610d611578,0x15880e4c15871587158615860e491585158515841584158315820e440e441581,0xe57158e158e0e56158d0e550e55158c0e53158b0e510e51158a158915890e4e,0xe5e1219121912190e5d159415941594159315930e5a159215911590158f158f,0xa090a091595159515950e620e62005e005f0e5f0e600e600e600e5e0e5e0e5e,0xa0d0a0d0a0d0a0c0a0c0a0d0a0c0a0c0a0c052f052f052f052f052f052f052f,0xe650e650a0d0a0d0a0d0a0d0a0d15960a0d0a0d0a0d15960a0d0a0d0a0d0a0d,0xa130e670a130a110a110a110a110a110a110e660e660e650e650e650e650e65,0xe6d0e6d0e6d0e6c0e6c0e6c0e6c0e6b0e6b0e6b0e6b0e690e690e690e690a13,0x159b159b0e73159a0e72159915990e710e710e710e7015980e6f0e6e15970a1a,0x15a215a115a115a015a0159f159f0e790e79159e0e77159d0e760e76159c0e74,0x15aa0e8715a90e8615a815a815a715a60e8315a50e8115a40e7f15a30e7d15a2,0x15b20e900e900e8f0e8f15b10e8e15b00e8c15af0e8b15ae0e8a15ad15ac15ab,0xe9a0e9a15b70a5015b60e990e990e980e970e970e9515b50e9415b415b30e92,0xa5e0ea10a5d0a5c0a5c0ea00ea00e9f0e9e15ba0a580e9d15b90e9c0e9b15b8,0x15bd0ea50a680a6815bc0a660a660a6515bb0a630a630a630ea40ea30ea30ea2,0x15c315c215c215c115c115c00eab0eab0eaa15bf15bf15be0ea80ea70ea715bd,0x15cd15cc15cb15cb15ca15c915c815c715c715c615c515c515c40eb00eb00eaf,0x15d715d615d615d515d515d415d415d315d215d215d115d115d015cf15ce15cd,0x15e115e115e015e015df15df15de15de15dd15dd15dc15db15da15d915d815d8,0x15ec15eb15ea15ea15e915e815e815e715e715e615e515e515e415e315e215e2,0x15f615f615f615f515f415f415f315f215f115f015f015ef15ef15ee15ed15ed,0x15fd15fd15fd0ee815fc15fb15fb15fb15fa15fa15f915f815f815f715f715f7,0xac00ac0160216021602160116011601160016000eeb0eeb0eeb15ff15fe15fe,0x160516050ef00ef00ef00eef1604160416041603160316030eed0eed0eed0ac0,0x160a160a160a160a160916081608160816081608160716071606160616051605,0x160f160f160e160e160e160e160d160d160d160d160c160c160c160c160b160a,0x161416141614161316131613161216121611161116111610161016101610160f,0xf0b0f0b0f0b161c161b161b161b0f07161a1619161816171617161716161615,0x16240f140f140f130f130f12162316220f101621162116200f0e161f161e161d,0xaf10af116280aef16270f180f1816260aeb0aeb0f160f1616250f150f151624,0xb000b000afe0afe0f1a0afc0afc0afb0af90af90af80af60af6162a0f191629,0xb0f0b0e0b0d0b0c0b0b0b0a0f1c0b090b080f1b0b060b050b040b030b020b01,0xb1b0b1b0b1a0b190b180b170b170b170b160b150b150f1f0f1e0b120b110b10,0xb2a0b290b280b270b260b250f210b240b230f200b210b200b1f0b1e0b1d0b1c,0xf24162e0b360b36162d0b340b340b320b320f230b30162c0f22162b0b2c0b2b,0x163216320bed16310bec0beb0beb0f280f2816300f260f26162f0f250f250f24,0x163d163c163b163a163a16391639163816381637163716361636163516341633,0x16451645164416441644164316431642164216411640163f163f163e163e163e,0x16501650164f164e164e164d164c164b164a1649164916481648164716461646,0x1657165716561656165516551655165516541654165316531652165216511650,0xf51165d165c165c165c165c165b165b165b165a165916591659165916581657,0x16610f56166016600f540f540f540f530f530f53165f165f165f165e165e165e,0x166816671667166716661666166516651664166316631663166216620f571661,0x16721671167116711670166f166e166e166e166d166d166c166b166a16691669,0x167c167b167a167a167916781678167716761676167516741674167316721672,0x1686168616851684168316831682168116811680167f167f167e167e167d167c,0x168f168f168e168e168d168d168c168c168b168b168a168a1689168816871687,0x13621362136113611360135f135f135e135e135d135d16921691135b135b1690,0xf940f940f931695169413681368136713661366136513651693136413641363,0xf9a06d806d8169b0f990f990f98169a169a16990f970f961698169716971696,0x6e606e606e606e506e406e40f9c06e206e206e006e006df169d0f9b06dc169c,0x6f30fa0169f06f0169e06ef0f9f06ee0f9e06ec06eb06eb06e90f9d06e806e7,0xfa316a5070116a40fa216a306fc16a206fb16a106f806f806f616a016a00fa1,0x71116ac16ab16aa0fa816a916a9070b0fa716a80fa616a70fa516a60fa40fa4,0xfb016b20faf16b10fae0fae0fad16b00fac16af0fab0fab0faa16ae071316ad,0x727072607250725072407230723072207220fb407210fb307200fb20fb10fb0,0x732073107310731073007300fb5072f072e072c072c072b072a072907290728,0x73d073d073c0fb6073907390739073807370737073707360735073407330733,0x742074207420742074207410fb8074007400fb7073f073f073f073e073e073d,0xfb90fb916b316b3074407440744074407440744074407440744074307420742,0x16b60fbb0fbb16b516b516b516b40fba0fba16b416b416b416b40fb90fb90fb9,0x16bc16bb16ba16ba16b916b916b816b816b816b80fbd16b716b70fbc16b616b6,0x16c30fc70fc716c216c216c116c016c00fc316bf16bf16be16bd16bc16bc16bc,0x16cf16ce16cd16cc16cb16ca16ca16c916c90fcd16c816c716c616c516c416c3,0x16db16da16da16d916d916d816d716d616d516d416d316d216d116d116d016d0,0x16e816e716e616e516e416e316e216e116e00fe416df16df16de16dd16dc16db,0x16f40ff416f316f216f116f016f016ef16ee16ee0fee16ed16ec16eb16ea16e9,0x16fd16fc07950ffc16fb16fb16fa0ffa0ffa16f916f916f816f716f60ff616f5,0x100307a207a207a11002100216ff079e079d079d1001100116fe0ffe0ffe0ffd,0x170517041703170217011700170007a907a907a807a707a707a607a510041004,0x170c170b170b170a100f17091708170717071706100b100b100a100910091008,0x17171716171617151714171417131713171217111710170f170e170e170d1013,0x172517241723172217211720171f171e171e171d171c171b171a171a17191718,0x173117311730172f172e172d172c172b172a1729172817281727172717261726,0x173d173c173b173b173a173a1739173817371736173617351734173317331732,0x174617451745174417441744174317431742174117401740173f173e173e173d,0x174d174d174d10531053174c174b174b174b1050174a17491749174817471746,0x105b175117511751175117511059105917501750174f174f174f1056174e174e,0x175417541753175317531753105c105c105c105c105c105b105b105b1752105b,0x1758175717561756175617561756175517551755175517551755175517551754,0x1068106710661066106410641064106410631759175917591758175817581758,0x8220822106d106c106b106a106a1069081c081c081c08190819081908181068,0x82d082c1074107310721071107110701070106f0826106e106e082408230823,0x8390838107a1079107910781078107710770832083210761075082f082f082e,0x8471082108210811080107f107e107d107d083e083e107c107b083b083a083a,0x108c108b108b108a1089108810871086108610841084084a175b0849175a0847,0x109610951095109410931092109210911090108f0859085808580856108e108d,0x109f109e109e109d109c109b0868086708660866109a08650865109910981097,0x10aa175e175e10a910a8175d10a70875175c10a610a510a310a310a210a010a0,0x17671766176510b210b217641763176310af17621762176110ac1760175f175f,0x177217711770176f176e176e176d176d176c176b176b176a176a176910b61768,0x177c177b177b177b177a17791778177817771776177617751775177417731772,0x1785178517841784178417831782178117811780177f177f177e177d177d177d,0x178f178e178e178d178d178c178c178b178a178a178917881788178717871786,0x1797179617961795179517951794179417941794179317921792179117901790,0x10eb179d179c179c179b179b179a179a17991799179910e61798179817971797,0x179f179f10f010f010f010f010ef10ef10ee10ee10ed10ed10ed10ed179e10ec,0x17a517a417a417a317a317a317a317a217a217a210f317a117a117a017a0179f,0x17ad17ad17ac17ab17ab17ab17aa17aa17a917a917a817a817a717a717a617a5,0x17b317b317b317b217b217b217b117b017b017af17af17af17ae17ae17ae17ae,0x17bb17bb17bb17ba17b917b917b817b717b717b617b617b517b517b517b417b4,0x17c517c417c417c317c217c217c117c117c017bf17be17be17bd17bd17bc17bc,0x17ce111f111f17cd17cc17cc111b17cb17ca17c917c9111717c817c717c717c6,0x17d4112b112b17d3112917d217d11126112617d017d0112417cf17cf112217ce,0x113a113917d8113817d71136113611351134113311321131113017d617d5112d,0x1148114711461145114411441143114211411140113f113e113d113d113c113b,0x1155115411531153115111501150114f114e114d114d114c114b114a11491149,0x116111601160047e047e115f115e115d115c115b115b17d91159115811571157,0x1168048c048c1167048a04880488116504861164048511631163116211620481,0x49904980498116c0496116b0495049404940492116a116a049004901169048e,0x4a204a204a104a104a104a004a0049f049f049d049d049c049c049a049a116d,0x4a917db04a917da17da04a704a704a704a704a504a604a404a404a304a304a3,0x4b104af04af04af04af04ad04ad04ad04ad04ab04ab04ab04ab04aa04aa04aa,0x4b504b504b504b504b504b504b417dd17dd17dd17dd17dd17dd17dc04b104b1,0x4ba04ba04b904b904b904b904b804b804b804b804b704b704b704b7151204b5,0x151917de04bf04bf04bf04be04be151515151515151504bb04bb04bb04ba04ba,0x17e617e617e517e417e417e417e317e317e217e217e117e004c2117f17df1519,0x17ef17ef17ee17ee17ed17ed17ed17ec17eb17eb17ea17e917e817e817e717e6,0x17f717f617f617f517f417f417f417f317f317f217f117f117f017f017f017ef,0x1802180118011801180017ff17ff17fe17fd17fc17fb17fa17f917f917f817f8,0x180e180d180d180c180b180a180a180918081807180718061805180418031803,0x18191818181718161815181518141814181318121812181118101810180f180f,0x182218211821182011c1181f181f181e11be11be181d181c181c181b181b181a,0xe1711cf11ce11ce11cd11cb11cb11ca11c911c811c811c71824182418231822]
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

def localPhase6 : Phase := ⟨256,37,1216,64⟩
def refs6 : Array ℕ := #[0xe23182718260e20156a182518250e1d0e1c156915690e1a0e190e190e180e17,0x182c182b182b15701570182a156e156e1829156d156d1828156c156b156b0e23,0x183318330d5d0d5d0d5c0d5b0d5b18321831157418301830182f182e1572182d,0x183d183d183c183c183b183a157d157d18391838183718361836183518351834,0x184518451844184418431843184318421842184118411840183f15821582183e,0x158f184b184b158e184a158d158d1849158c18481848158b1847184618461589,0x600063006300631219185118511594185018501593184f184e184d184c184c,0x52f052f05301595159515951595005d18531852005f005f005f006000600060,0x15960a0d0a0d0a0c0a0c0a0d0a0c0a0c0a0c1854185418541854052f052f052f,0xe650e650a0d0a0d0a0d0a0d0a0d0a0d15960a0d0a0d1596159615960a0d1596,0xa130e670a1318551855185518550a110a110e660e660e660e650e650e650e65,0x185a185a0e6d185918590e6c0e6c18580e6b0e6b0e6b18570e690e690e691856,0x1861159b159b1860159a185f185f185e185e0e710e71185d1598185c185b1597,0x15a2186818681867186718661866186518651864159e1863159d159d1862159c,0x187115aa187015a9186f15a8186e15a615a6186d15a5186c15a4186b186a1869,0x15b2187a187a1879187915b115b118781877187615af187515ae187418731872,0x18820e9a15b715b715b6188118811880187f0e97187e187d15b5187c15b3187b,0xa5e0ea10a5d18840a5c0ea00ea018830e9e15ba15ba0e9d15b915b90e9b15b8,0x15bd0ea50a68188515bc0a660a660a6515bb0a630a630a630ea40ea30ea30ea2,0x15c315c215c215c1188a188918881888188715bf15bf15be0ea81886188615bd,0x189618951894189418931892189118901890188f188e188e188d188c188c188b,0x18a118a0189f189e189e189d189d189c189b189a189918991898189718971896,0x18ae18ad18ac18ac18ab18aa18a918a918a818a718a618a518a418a318a218a2,0x18b818b818b718b718b618b518b518b418b418b318b318b218b118b018af18af,0x18c218c118c118c018bf18bf18be18bd18bd18bc18bc18bc18bb18ba18ba18b9,0x18cc18cb18cb18cb18ca18ca18ca18c918c818c718c618c618c518c418c318c3,0x1603160318d218d118d118d018cf18cf18cf18ce18ce1601160118cd18cc18cc,0x18d518d5160616061606160618d418d418d418d318d318d318d3160416041604,0x18da18da18da18da18d918d818d818d818d818d818d718d718d618d618d518d5,0x18e018e018df18df18df18df18de18de18de18de18dd18dd18dd18dc18db18da,0x18e518e518e518e418e418e418e318e318e218e218e218e118e118e118e118e0,0x18ec18ec18ec18eb18ea18ea18ea161a18e918e818e718e618e618e616151615,0x162418f118f10f1318f018ef1623162216211621162118ee161f161f161e18ed,0xaf118f316280aef16270f180f1816260aeb18f20f160f1616250f150f151624,0xb000b000afe0afe0f1a0afc0afc0afb0af90af90af80af60af6162a0f191629,0xb0f0b0e0b0d0b0c0b0b0b0a0f1c0b090b080f1b0b060b050b040b030b020b01,0xb1b0b1b0b1a0b190b180b170b170b170b160b150b150f1f0f1e0b120b110b10,0xb2a0b280b280b260b2618f40f210b240b230f200b210b200b1f0b1e0b1d0b1c,0x18f9162e0b3618f8162d18f718f70b3218f60f230b30162c0f22162b0b2c18f5,0x18ff18ff1631163118fe18fd18fd18fc18fc16300f2618fb162f18fa18fa0f24,0x1909190819071906190619051905190419041903190319021902190119001633,0x1912191219111911191119101910190f190f190e190d190c190c190b190b190a,0x191b191b191a1919191919181917191719161916191619151915191419131913,0x192319231923192219211921192119211920191f191e191e191d191d191c191b,0x192b192a192a192a192a19291928192819271926192619251925192519241923,0x192f1663192f192e192e192e1661166116611660192d192c192c192c192b192b,0x1935193519351934193416681933193319321932193219311931193116641930,0x193d193c193b193b193b193a193a193a19391939193919381938193719361936,0x194719461946194519441944194319421942194119401940193f193e193e193d,0x194f194f194e194d194c194c194c194b194b194a194a19491948194819481947,0x1958195819571956195519551954195419531953195219521951195119501950,0x1961196119601960195f195e195e195d195d195c195c195b195a195a195a1959,0x196a196a136a1695196919681968196719661966196519651964196319631962,0xf9a06d81971169b0f991970196f169a169a196e196d196c169816971697196b,0x6e606e606e606e506e406e40f9c06e2197306e006e01972169d0f9b06dc169c,0x19750fa0169f06f0169e06ef0f9f06ee0f9e197406eb06eb06e90f9d06e806e7,0x197a16a516a516a4197916a3197816a216a216a1197706f8197616a016a00fa1,0x16ad16ac16ab16aa197e16a916a9070b197d16a8197c16a7197b16a616a60fa4,0xfb016b20faf16b10fae0fae198216b0198116af19800fab197f16ae16ae16ad,0x727072607250725072407230723072207220fb407210fb307200fb20fb10fb0,0x732073107310731073007300fb5072f072e072c072c072b072a072907290728,0x73d073d073c0fb6073907390739073807370737073707360735073407330733,0x742074207420742074207410fb8074007400fb7073f073f073f073e073e073d,0x16b416b41983198316b316b316b316b316b316b316b316b316b3074307420742,0x1987198716b6198619861986198516b516b5198419841984198416b416b416b4,0x16bd198d198c198c198c16ba198b198b198a198a198a19891989198919881987,0x1996199616c3199519951994199319921992199119901990198f198e198e16bd,0x19a119a119a0199f199e199e199e199d199d199c199b199a1999199819981997,0x19ac19ab19aa19a919a819a719a619a519a519a419a419a319a316d219a219a2,0x16e919b519b519b419b316e419b219b219b119b119b019af19ae19ad19ad19ac,0x140616f419c019bf19be19bd19bd19bc19bb19bb19bb19ba19b919b819b719b6,0x16fd16fc16fc19c619c516fb16fa19c419c4140016f919c319c2140316f619c1,0x100307a207a207a11002100216ff19ca19c919c91001100116fe19c819c819c7,0x170517041703170217011700170019cb19cb07a307a407a407a507a510041004,0x19d419d319d3170a19d219d119d019cf1707170619ce19ce19cd19cc19cc1008,0x19e019df19df19de19dd19dd19dc19db19da19d919d819d719d619d619d5170d,0x19ec19eb19ea19e919e819e719e719e619e619e519e519e419e319e219e119e1,0x19f919f819f719f619f519f419f319f319f219f219f119f019ef19ee19ed19ed,0x1a041a031a03173c1a021a021a011a0019ff19fe19fe19fd19fc19fb19fb19fa,0x1a0c1a0c1a0c1a0b1a0b1a0a1a091a081a081a071a061a061a051a051a051a04,0x1a131a131a131a121a121a111a111a11174c174c1a101a0f1a0f1a0e1a0e1a0d,0x105c1a171a17175217521752175217511a161a161a161750175017501a151a14,0x1a191a191a181a181a181a181a18175317531753175317531753105c1a17105c,0x1a1d1a1c1a1b1a1b1a1b1a1b1a1b1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a19,0x106810671066106610641064106410641063175917591759175817581a1d1a1d,0x8220822106d106c106b106a106a1069081c081c081c08190819081908181068,0x82d082c1074107310721071107110701070106f0826106e106e082408230823,0x8390838107a1079107910781078107710770832083210761075082f082f082e,0x847108210821a1e1080107f107e107d107d083e083e107c107b083b083a083a,0x108c1a23108b1a221089108810871a211086108410841a20175b0849175a1a1f,0x1096109510951a281093109210921a271090109008591a2608581a25108e1a24,0x1a2a109e109e1a29109c109b0868086708660866109a08650865109910981097,0x1a2f175e175e10a91a2e175d10a71a2d175c10a61a2c10a310a31a2b10a010a0,0x1a361a351a341a331a331a321a311a311a3017621762176117601760175f175f,0x1a3e1a3d1a3d1a3c1a3b1a3b1a3a1a3a1a391a381a381a371a37176917681768,0x1a481a471a471a461a451a441a441a441a431a421a421a411a411a401a3f1a3e,0x1a521a521a511a511a501a4f1a4e1a4d1a4d1a4c1a4c1a4b1a4a1a491a491a49,0x1a5a1a591a591a591a581a571a571a571a561a561a551a551a541a531a531a53,0x1a641a631a631a621a621a611a601a601a5f1a5f1a5e1a5d1a5d1a5c1a5b1a5a,0x10ee1a691a681a681a671a671a671a661a661a66179b179b1a651a651a651a64,0x1a6b17a117a117a117a017a017a0179f179f179f10f010f010ef10ef1a6a10ee,0x1a711a701a701a6f1a6f1a6f1a6e1a6e1a6d1a6d1a6d1a6c1a6c1a6c1a6c1a6b,0x1a781a781a781a771a771a771a771a761a751a751a751a741a731a731a721a71,0x1a7e1a7e1a7e1a7d1a7d1a7d1a7d1a7c1a7c1a7b1a7b1a7b1a7a1a7a1a791a79,0x1a881a871a871a861a851a841a831a821a821a811a811a801a801a801a7f1a7f,0x17c41a901a901a8f1a8e1a8e1a8d1a8d1a8c1a8c1a8b1a8b1a8a1a8a1a891a89,0x1a991a981a9817cd1a971a9717cb1a961a951a941a9417c81a931a921a921a91,0x17d4112b1aa017d31a9f17d217d11a9e1a9e1a9d1a9d1a9c17cf1a9b1a9a17ce,0x113a113917d8113817d711361aa111351133113311321130113017d617d5112d,0x1148114711461145114411441143114211411140113f113e113d113d113c113b,0x1155115411531153115111501150114f114e114d114d114c114b114a11491149,0x116111601160047e047e115f115e115d115c115b115b17d91159115811571157,0x1168048c048c048a048a04880488116504861164048511631163116211620481,0x499049804970496049604950495049404930492116a049104900490048e048e,0x4a2150215011501150104a014ff049e049e049d049d049b049b049a049a0499,0x17db150a150a15091509150815081508150804a504a504a41505150415041504,0x150f150e150e1aa51aa5150d150d1aa41aa41aa31aa31aa31aa31aa2150b1aa2,0x151315131513151215121512151215111511151115111aa61aa6150f150f150f,0x15151515151504bb04bb04bb04ba04ba04ba04ba04b904b904b904b915141513,0x151b1aa7151b151a151a15191519151815171517151715161516151615161515,0x1aaf1aaf1aae1aad1aac1aac1aac1aab1aaa1aaa1aa9151e151d17e21aa8151b,0x1ab71ab71ab61ab61ab51ab51ab51ab41ab31ab31ab21ab11ab01ab01ab01aaf,0x1abf1abe1abe1abd1abc1abc1abc1abb1abb1aba1ab91ab91ab81ab81ab81ab7,0x1aca1ac91ac91ac81ac71ac61ac61ac51ac51ac41ac31ac21ac11ac11ac01ac0,0x1ad41ad31ad31ad21ad21ad11ad11ad01acf1acf1acf1ace1acd1acd1acc1acb,0x1adf1ade1add1adc1adb1adb1ada1ada1ad91ad81ad81ad71ad61ad61ad51ad5,0x18221ae91ae91ae81ae71ae61ae61ae51ae41ae41ae31ae21ae21ae11ae11ae0,0xe1711cf11ce11ce1aec11cb11cb11ca11c91aeb1aeb1aea1824182418231822]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1024 : ∀ i : Fin 32, refOK localPhase6 refs6 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1056 : ∀ i : Fin 32, refOK localPhase6 refs6 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1088 : ∀ i : Fin 32, refOK localPhase6 refs6 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1120 : ∀ i : Fin 32, refOK localPhase6 refs6 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1152 : ∀ i : Fin 32, refOK localPhase6 refs6 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1184 : ∀ i : Fin 32, refOK localPhase6 refs6 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1216 : ∀ i : Fin 32, refOK localPhase6 refs6 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1248 : ∀ i : Fin 32, refOK localPhase6 refs6 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1280 : ∀ i : Fin 32, refOK localPhase6 refs6 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1312 : ∀ i : Fin 32, refOK localPhase6 refs6 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1344 : ∀ i : Fin 32, refOK localPhase6 refs6 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1376 : ∀ i : Fin 32, refOK localPhase6 refs6 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1408 : ∀ i : Fin 32, refOK localPhase6 refs6 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1440 : ∀ i : Fin 32, refOK localPhase6 refs6 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1472 : ∀ i : Fin 32, refOK localPhase6 refs6 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1504 : ∀ i : Fin 32, refOK localPhase6 refs6 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1536 : ∀ i : Fin 32, refOK localPhase6 refs6 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1568 : ∀ i : Fin 32, refOK localPhase6 refs6 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1600 : ∀ i : Fin 32, refOK localPhase6 refs6 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1632 : ∀ i : Fin 32, refOK localPhase6 refs6 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1664 : ∀ i : Fin 32, refOK localPhase6 refs6 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1696 : ∀ i : Fin 32, refOK localPhase6 refs6 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1728 : ∀ i : Fin 32, refOK localPhase6 refs6 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1760 : ∀ i : Fin 32, refOK localPhase6 refs6 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1792 : ∀ i : Fin 32, refOK localPhase6 refs6 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1824 : ∀ i : Fin 32, refOK localPhase6 refs6 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1856 : ∀ i : Fin 32, refOK localPhase6 refs6 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1888 : ∀ i : Fin 32, refOK localPhase6 refs6 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1920 : ∀ i : Fin 32, refOK localPhase6 refs6 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1952 : ∀ i : Fin 32, refOK localPhase6 refs6 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_1984 : ∀ i : Fin 32, refOK localPhase6 refs6 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_2016 : ∀ i : Fin 32, refOK localPhase6 refs6 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 2048) : refOK localPhase6 refs6 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked6_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked6_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked6_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked6_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked6_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked6_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked6_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked6_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked6_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked6_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked6_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked6_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked6_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked6_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked6_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked6_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked6_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked6_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked6_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked6_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked6_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked6_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked6_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked6_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked6_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked6_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked6_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked6_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked6_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked6_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked6_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked6_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
    by_cases hcut1 : γ ≤ ((1216:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1152:ℝ)*(Real.pi/2048)) ((1216:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((182:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((1248:ℝ)*(Real.pi/2048))
        · have hL3_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1248:ℝ)*(Real.pi/2048)) := ⟨hR1_g.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2_p hL3_g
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
        · have hR3_g : γ ∈ Icc ((1248:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut3).le,hR1_g.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2_p hR3_g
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
      · have hR2_p : φ ∈ Icc ((182:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1216:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1152:ℝ)*(Real.pi/2048)) ((1216:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2_p hR1_g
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
      · have hR2_p : φ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR2_p hR1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase6 localHeights6
          979956 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
