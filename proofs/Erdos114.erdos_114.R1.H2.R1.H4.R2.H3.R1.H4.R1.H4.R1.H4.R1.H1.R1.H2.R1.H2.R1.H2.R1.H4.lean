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
  | 0 => #[0x3f3000,0x403000,0xf000f402f01,0x1b001b402f02,0x260026402f03,0x300030402f04,0x4e004d412f05,0x550054412f06,0x5d005b412f07,0x650063412f08,0x71006f422f08,0x780076422f09,0x7f007c422f0a,0x860083422f0b,0x8f008c432e0b,0x960092432e0c,0x9d0099432e0d,0xa4009f432e0e,0xac00a7442e0e,0xb300ad442e0f,0xb900b3442e10,0xc000ba452e10,0xc700c0452e11,0xce00c5452e12,0xda00d1462e13,0xe100d7462e14,0xed00e2472e15,0xf400e8472e16,0xf300e7472d16,0xff00f1482d17,0x10500f7482d18,0x1100101492d19,0x1170106492d1a,0x12201104a2d1b,0x12801154a2d1c,0x133011e4b2d1d,0x13d01274c2d1e,0x144012c4c2d1f,0x14e01344d2d20,0x14d01334d2c20,0x157013b4e2c21,0x15d01404e2c22,0x16101434f2c22,0x16701474f2c23,0x171014f502c24,0x17b0157512c25,0x181015b512c26,0x184015e522c26,0x18b0162522c27,0x1940169532c28,0x19a016d532c29,0x19c016d542b29,0x1a50174552b2a,0x1ac0177552b2b,0x1b5017d562b2c,0x1be0183572b2d,0x1c10185582b2d,0x1c70188582b2e,0x1d0018e592b2f,0x1d901935a2b30,0x1d7018f5a2a30,0x1e001945b2a31,0x1e601975b2a32,0x1e901985c2a32]
  | 1 => #[0x1ef019b5c2a33,0x1f2019d5d2a33,0x1f8019f5d2a34,0x1fa01a05e2a34,0x20001a25e2a35,0x20301a45f2a35,0x20101a05f2935,0x20b01a7602a36,0x20a01a3602936,0x21201a6612937,0x21801a7612938,0x21a01a8622938,0x22301ab632939,0x22b01ad64293a,0x22b01a865283a,0x23101a965283b,0x23301aa66283b,0x23901aa66283c,0x23b01ab67283c,0x24101ac67283d,0x24301ac68283d,0x24101a668273d,0x24401a669273d,0x24901a669273e,0x24b01a76a273e,0x25301a76b273f,0x25101a06b263f,0x25301a06c263f,0x25101996c253f,0x24b01996c253e,0x24901996b253e,0x24701916b243e,0x24101916b243d,0x23f01916a243d,0x23a01916a243c,0x232019169243b,0x230018969233b,0x22a018969233a,0x228018968233a,0x2230188682339,0x2200188672339,0x21b0188672338,0x2190180672238,0x2160180662238,0x2110180662237,0x209017f652236,0x201017e642235,0x1f9017d632234,0x1f70176632134,0x1f20176632133,0x1ef0175622133,0x1ea0175622132,0x1e70174612132,0x1e20173612131,0x1df0172602131,0x1da0172602130,0x1d701715f2130,0x1d201705f212f,0x1d0016a5f202f,0x1c801685e202e,0x1bf01655d202d,0x1ba01645d202c,0x1b701625c202c,0x1af015f5b202b]
  | 2 => #[0x1a9015e5b202a,0x1a6015c5a202a,0x1a1015a5a2029,0x19f01565a1f29,0x1970152591f28,0x18e014e581f27,0x185014a571f26,0x17d0145561f25,0x1770143561f24,0x16f013e551f23,0x16b013b541f23,0x1640135541e22,0x15b0130531e21,0x156012d531e20,0x152012a521e20,0x14d0127521e1f,0x1430121511e1e,0x13a011a501e1d,0x1350117501e1c,0x12b010f4f1e1b,0x12a010d4f1d1b,0x125010a4f1d1a,0x12001064e1d1a,0x11600fe4d1d19,0x11100fb4d1d18,0x10700f34c1d17,0x10200ef4c1d16,0xfd00ea4b1d16,0xf700e64b1d15,0xed00dd4a1d14,0xe700d84a1c13,0xe100d3491c13,0xdc00cf491c12,0xd000c5481c11,0xcb00c1481c10,0xbf00b6471c0f,0xba00b2471c0e,0xb200ab461c0e,0xad00a6461c0d,0xa0009a451c0c,0x9a0095451b0b,0x8c0087441b0a,0x860083441b09,0x770074431b08,0x71006f431b07,0x6c006a431b06,0x5f005d421b06,0x5a0058421b05,0x430042411b04,0x3d003d411a03,0x180018401a02,0xd000d401a01,0x401a00,0x3f1a00,0x3e1a01,0x3e1a02,0x3e1a03,0x3e1903,0x3d1904,0x3d1905,0x3c1906,0x3c1907,0x3c1908,0x3b1908]
  | 3 => #[0x3b1909,0x3b190a,0x3b190b,0x3b180b,0x3a180c,0x3a180d,0x3a180e,0x3a180f,0x39180f,0x391810,0x180010391811,0x34002a391812,0x46003a391813,0x430038391713,0x520045391714,0x4f0040381715,0x5d004d381716,0x690058381717,0x750062381718,0x72005f381618,0x80006b381719,0x8a007438171a,0x88007138161a,0x91007938161b,0x9b008038161c,0xa4008738161d,0xad008e38161e,0xb5009538161f,0xbb0097381520,0xc3009d381521,0xcb00a3381522,0xd300a9391522,0xda00ae391523,0xe200b3391524,0xe900b7391525,0xf100bc391526,0xee00b7391426,0xfb00c03a1427,0x10200c43a1428,0x10900c73a1429,0x11000cb3a142a,0x11500cf3b142a,0x11c00d23b142b,0x12300d53b142c,0x12b00d43c132d,0x13100d73c132e,0x13600da3d132e,0x13c00db3d132f,0x14300dd3d1330,0x14400d83e1230,0x14d00e13e1331,0x15000db3e1232,0x15400dd3f1232,0x15a00de3f1233,0x15e00df401233,0x16400e0401234,0x16a00e1401235,0x16d00e2411235,0x16900d9411135,0x17200da421136,0x17600db431136,0x17b00db431137,0x18400dc441138,0x18900dc441139]
  | 4 => #[0x18d00dd451139,0x18800d2451039,0x18b00d2461039,0x19000d346103a,0x19300d347103a,0x19800d347103b,0x19b00d348103b,0x19600c8480f3b,0x19e00d349103b,0x1a300d349103c,0x19e00c8490f3c,0x1a100c84a0f3c,0x1a600c84a0f3d,0x1a900c84b0f3d,0x1ab00c84c0f3d,0x1a800ca4d0e3d,0x1ad00ca4d0e3e,0x1af00d14e0e3e,0x1b200d94f0e3e,0x1b900e0500e3f,0x1bc00e7510e3f,0x1b500e7510d3f,0x1b800ed520d3f,0x1ba00f4530d3f,0x1b500fa540c3f,0x1bd00fa540d3f,0x1b80100550c3f,0x1ba0106560c3f,0x1bd010c570c3f,0x1b5010c570b3f,0x1b40112580b3e,0x1b60118590b3e,0x1b30118590b3d,0x1b5011d5a0b3d,0x1ad011d5a0a3d,0x1aa011d5a0a3c,0x1ac01235b0a3c,0x1a001235b093b,0x1ac01285c0a3b,0x1a201285c093b,0x1a001285c093a,0x19d01285c0939,0x19a01285c0938,0x193012d5d0838,0x191012d5d0837,0x18e012d5d0836,0x181012d5d0735,0x18c012d5d0835,0x17f012d5d0734,0x17d012d5d0733,0x17a01285c0733,0x17b012d5d0732,0x17801285c0732,0x17601285c0731,0x16b01285c0631,0x16901285c0630,0x16701285c062f,0x16201235b062e,0x16001235b062d,0x15d01235b062c,0x158011d5a062b,0x14e011d5a052b,0x14c011d5a052a,0x14a011d5a0529]
  | 5 => #[0x1470118590529,0x1450118590528,0x1420118590527,0x1360118590427,0x1320112580426,0x1300112580425,0x12b010c570424,0x129010c570423,0x1260106560423,0x1240106560422,0x1220106560421,0x11e0100550421,0x1110100550320,0x10b00fa54031f,0x10a00fa54031e,0x10800fa54031d,0x10400f453031d,0x10300f453031c,0xed00ed52021b,0xfd00ed52031b,0xfb00ed52031a,0xe800e7510219,0xe300e0500218,0xdd00d94f0217,0xdc00d94f0216,0xd500d14e0215,0xd400d14e0214,0xd100d14e0114,0xca00ca4d0113,0xca00ca4d0112,0xc200c24c0112,0xc200c24c0111,0xb900b94b0111,0xb900b94b0110,0xb100b14a010f,0xb100b14a000f,0xb100b14a010e,0xa800a849010d,0x9e009e48000c,0x9e009e48000b,0x94009447000a,0x890089460009,0x890089460008,0x7d007d450008,0x7d007d450007,0x700070440006,0x610061430005,0x610061430004,0x4f004f420004,0x4f004f420003,0x380038410002,0x380038410001,0x400000,0x3f0000,0x3e0001,0x3d0001,0x3d0002,0x3c0003,0x3b0004,0x3b0005,0x3a0005,0x3a0006,0x390007,0x390008]
  | 6 => #[0x380008,0x380009,0x37000a,0x36000b,0x36000c,0x35000c,0x35000d,0x34000d,0x34000e,0x33000f,0x330010,0x320010,0x320011,0x310012,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0015,0x2e0016,0x2d0017,0x2c0018,0x2c0019,0x2b001a,0x2a001b,0x2a001c,0x29001c,0x29001d,0x29001e,0x28001e,0x28001f,0x270020,0x270021,0x260022,0x260023,0x250024,0x250025,0x240026,0x240027,0x230027,0x230028,0x230129,0x22002a,0x22012a,0x22012b,0x22012c,0x21012c,0x21012d,0x21012e,0x21022e,0x21022f,0x200230,0x200231,0x200232,0x200332,0x200333,0x200233,0x200334,0x200335,0x200336,0x200436,0x200437,0x200438,0x200439]
  | 7 => #[0x210439,0x21043a,0x4a000c21053a,0x5a001121053b,0x68001622053b,0x74001a22053c,0x8d002722063c,0xa0002e23063d,0xa8003224063d,0xb0003524063e,0xb8003825063e,0xc8004425073e,0xcf004726073e,0xd6004926073f,0xdd004c27073f,0xf0005a28083f,0xe3004e28073f,0xf6005d29083f,0xfb005f2a083f,0x10100612b083f,0x10c006c2b093f,0x111006e2c093f,0x11600702d093f,0x11b00722e093f,0x125007d2e0a3f,0x124007e2f0a3e,0x11a00722f093e,0x129007f300a3e,0x12d0081310a3e,0x12c0082320a3d,0x139008e330b3d,0x138008f340b3c,0x13c0090350b3c,0x1410091360b3c,0x13b0091360b3b,0x1400092370b3b,0x147009d370c3b,0x146009e380c3a,0x14a009f390c3a,0x144009e390c39,0x149009f3a0c39,0x143009f3a0c38,0x14e00ab3b0d38,0x142009f3b0c37,0x14c00ab3c0d37,0x14700ab3c0d36,0x14b00ac3d0d36,0x14600ac3d0d35,0x14a00ad3e0d35,0x14500ac3e0d34,0x14a00b73e0e34,0x14e00b83f0e34,0x14900b83f0e33,0x14800b8400e32,0x14200b8400e31,0x14600b9410e31,0x14100b8410e30,0x13b00b8410e2f,0x14300c3420f2f,0x13e00c3420f2e,0x13d00c3430f2d,0x13700c3430f2c,0x13600c3440f2b,0x13900cd44102b]
  | 8 => #[0x13400cc44102a,0x13100c3440f2a,0x12e00cb441029,0x12d00cc451028,0x12800cb451027,0x12200cb451026,0x11d00ca451025,0x12000d1451125,0x12400d4461125,0x11f00d2461124,0x11900d1461123,0x11400d0461122,0x10e00ce461121,0x10900cd461120,0x10400cb46111f,0x10000ce46121e,0xfb00cc46121d,0xf500ca46121c,0xf000c746121b,0xea00c546121a,0xe500c2461219,0xe600c6461319,0xe100c3461318,0xda00bd461217,0xdc00c0461317,0xd600bd461316,0xd100b9461315,0xcb00b6461314,0xc600b3461313,0xba00a9451312,0xbb00ab451412,0xb600a7451411,0xb000a3451410,0xab009f45140f,0xa6009b45140e,0x9e009344140e,0x98008f44140d,0x93008b44140c,0x8e008744140b,0x7f007943140a,0x7f007a43150a,0x7a0075431509,0x740071431508,0x6f006c431507,0x630060421507,0x5d005b421506,0x580057421505,0x540052421504,0x420041411504,0x3d003c411503,0x170017401502,0xd000d401601,0x401600,0x3f1600,0x3e1601,0x3e1602,0x3d1602,0x3d1703,0x3d1704,0x3c1604,0x3c1705,0x3b1706,0x3b1707,0x3a1707]
  | 9 => #[0x3a1708,0x391709,0x39170a,0x38180a,0x38180b,0x37180c,0x37180d,0x36180d,0x36180e,0x35180f,0x341810,0x341811,0x331811,0x331812,0x321912,0x321913,0x311914,0x311915,0x301915,0x301916,0x2f1917,0x2e1917,0x2e1918,0x2d1919,0x2d191a,0x2c1a1a,0x2c1a1b,0x2b1a1c,0x2a1a1c,0x2a1a1d,0x291a1e,0x291a1f,0x281a1f,0x281a20,0x271a20,0x271a21,0x261b21,0x261b22,0x251b23,0x241b24,0x231b25,0x221b26,0x211b27,0x180006211b28,0x201c28,0x340019201c29,0x3d00201f1c2a,0x5900371f1c2b,0x4600261e1c2b,0x60003b1e1c2c,0x4e002c1d1c2c,0x6600401d1c2d,0x6d00441c1c2e,0x73004b1c1d2e,0x85005a1c1d2f,0x79004f1b1d2f,0x8b005e1b1d30,0x8000541a1d30,0x9100621a1d31,0x860058191d31,0x970066191d32,0xa60072191d33,0x9d0069181d33,0xa2006f181e33]
  | 10 => #[0xb1007b181e34,0xa80073171e34,0xb6007e171e35,0xbc0082161e36,0xca008c161e37,0xc20085151e37,0xc7008b151f37,0xd40095151f38,0xcc008e141f38,0xd90098141f39,0xd20092131f39,0xdf009c131f3a,0xeb00a5131f3b,0xe5009f121f3b,0xe900a412203b,0xf600ad12203c,0xef00a811203c,0xfb00b111203d,0xf500ab10203d,0xf900b110213d,0x10500b910213e,0x11100c110213f,0x11600c710223f,0x11a00cc10233f,0x10e00c310233e,0x11200c810243e,0x11800cd11243e,0x11e00d212243e,0x11200ca12243d,0x11800cf13243d,0x11300cc14243c,0x11600d014253c,0x11c00d515253c,0x11100cd15253b,0x11700d216253b,0x11c00d717253b,0x11100cf17253a,0x11700d418253a,0x10c00cc182539,0x11200d1192539,0x11500d5192639,0x11000d21a2638,0x10500ca1a2637,0x10b00cf1b2637,0x11000d51c2637,0x10500cc1c2636,0x10b00d21d2636,0x10000c91d2635,0x10600cf1e2635,0xfe00ca1e2734,0x10500cf1f2734,0xfa00c71f2733,0x10000cd202733,0xfb00ca212732,0xf000c1212731,0xf600c7222731,0xf200c4232730,0xe700bb23272f,0xf000c424282f,0xe900be25272e,0xeb00c225282e,0xe700bf26282d,0xe300bc27282c,0xdf00ba28282b]
  | 11 => #[0xdb00b729282a,0xd700b52a2829,0xcb00ab2a2828,0xd500b52b2928,0xca00ac2b2927,0xc600a92c2926,0xc300a72d2925,0xbf00a52e2924,0xb4009b2e2923,0xbc00a32f2923,0xb100992f2922,0xae0097302921,0xad0098312a20,0x9f008b31291f,0xaa0096322a1f,0x9e008c322a1e,0x9c008b332a1d,0x900080332a1c,0x9a008a342a1c,0x8e007f342a1b,0x8d007e352a1a,0x800073352a19,0x7f0072362a18,0x720066362a17,0x730068362b17,0x800074372b17,0x730068372b16,0x730069382b15,0x65005c382b14,0x66005e392b13,0x580050392b12,0x5a00533a2b11,0x4b00453a2b10,0x3900333a2b0f,0x4f00493b2b0f,0x3e003a3b2b0e,0x2a00253b2b0d,0x4500413c2c0d,0x3400313c2c0c,0x1c00193c2c0b,0x3c2c0a,0x2b00283d2c0a,0xc000a3d2c09,0x3d2c08,0x3d2c07,0x500043e2c07,0x3e2c06,0x3e2c05,0x3e2c04,0x3f2c03,0x3f2c02,0x3f2d02,0x3f2d01,0x3f2d00,0x402d00,0xf000f402d01,0x1b001b402d02,0x260025402d03,0x30002f402d04,0x3a0039402d05,0x440042402d06,0x4d004b402d07,0x4d004c402e07,0x560054402e08]
  | 12 => #[0x4e004c3f2e09,0x5900563f2e0a,0x6300603f2e0b,0x6d00693f2e0c,0x7600723f2e0d,0x7f007a3f2e0e,0x8800823f2e0f,0x7d00773e2e0f,0x8600803e2e10,0x8f00883e2e11,0x9800913e2e12,0x9900923e2f12,0xa2009a3e2f13,0xab00a23e2f14,0xa200993d2f14,0xab00a13d2f15,0xb400a93d2f16,0xb400a93c2f17,0xbd00b13c2f18,0xc600b93c2f19,0xc700b93b2f1a,0xd000c13b2f1b,0xd200c13a2f1c,0xd300c33a301c,0xdc00cb3a301d,0xe500d23a301e,0xde00cc39301e,0xe700d339301f,0xf000db393020,0xf200dc383021,0xfb00e4383022,0xf500de373022,0xfe00e5373023,0x10100e7363024,0x10a00ee363025,0x10400e9353025,0x10e00f2353126,0x11700f9353127,0x11000f2343027,0x11b00fc343128,0x11500f6333128,0x11e00fe333129,0x11900f8323129,0x122010032312a,0x12b010732312b,0x126010231312b,0x12f010931312c,0x129010530312c,0x133010c30312d,0x12d01072f312d,0x137010e2f312e,0x13b01112e312f,0x138010e2d322f,0x14101162d3230,0x14a011d2d3231,0x14501182c3231,0x14a011b2b3232,0x14e011e2a3233,0x1530121293234,0x14e011c283234,0x1580123283235,0x153011f273235,0x15c0126273236,0x15a0125263336]
  | 13 => #[0x163012c263337,0x15d0125253237,0x15f0128253337,0x168012f253338,0x164012b243338,0x15f0127233338,0x169012e233339,0x165012a223339,0x16e013122333a,0x16a012d21333a,0x16f013020333b,0x16b012c1f333b,0x17501341f333c,0x17001301e333c,0x17301331e343c,0x16c012c1d333c,0x16e012f1d343c,0x17801361d343d,0x17401321c343d,0x16f012e1b343d,0x17901361b343e,0x17501321a343e,0x171012e19343e,0x177013118343f,0x179013518353f,0x175013117353f,0x172012d17343f,0x170012d16353f,0x16c012915353f,0x167012514353f,0x163012113353f,0x158011813353e,0x15b011b13363e,0x156011712363e,0x14b010e12363d,0x13f010612363c,0x13400fc12363b,0x139010113363b,0x12d00f813363a,0x13000fb13373a,0x12900f6143739,0x11d00ec143738,0x12300f2153738,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0x10400da183734,0xf700cf183733,0xf100ca193732,0xe400bf193731,0xed00c81a3831,0xdd00ba1a3730,0xe600c31b3830,0xd900b81b382f,0xd300b31c382e,0xc500a61c382d,0xcc00ae1d382d,0xbe00a11d382c,0xc600a91e382c,0xb7009c1e382b,0xb100961f382a,0xa100881f3829]
  | 14 => #[0xab0091203829,0x9b0083203828,0x94007d213827,0x8d0077223826,0x860072233825,0x730060233824,0x80006c243824,0x6f005c243923,0x670056253922,0x640053253822,0x4e003f253921,0x60004f263921,0x580049273920,0x41002d27391f,0x3e002b28391e,0x3b002929391d,0x37002629391c,0x3700262a391c,0x3400242a391b,0x3000212b391a,0x2c001e2b3919,0x2c001e2c3919,0x28001b2c3918,0x2300182d3917,0x1f00152e3916,0x1a00122e3915,0x1a00122f3915,0x15000e2f3914,0x15000e303914,0x10000b303913,0xa0007313912,0x40003323911,0x323910,0x333910,0x333a0f,0x343a0e,0x34390d,0x353a0d,0x353a0c,0x363a0c,0x363a0b,0x373a0a,0x383a09,0x393a08,0x393a07,0x3a3a06,0x3b3a05,0x3c3a04,0x3c3a03,0x3d3a03,0x3d3a02,0x3e3a01,0x3f3a00,0x403a00,0xf000f403a01,0x380038413a01,0x3a003a413a02,0x520052423a03,0x580057423a04,0x6b006a433a05,0x710070433a06,0x7c007b443a06,0x820081443a07,0x880086443a08]
  | 15 => #[0x910090453a08,0x970095453a09,0x9d009b453a0a,0xa600a3463b0a,0xac00a9463b0b,0xb200ae463a0c,0xb200af463b0c,0xbf00bc473b0d,0xc600c1473b0e,0xd200cd483b0f,0xd900d3483b10,0xe500df493b11,0xeb00e4493b12,0xf700ef4a3b13,0xfd00f54a3b14,0x10400fb4a3b15,0x10f01054b3b16,0x116010b4b3b17,0x11c01104b3b18,0x127011a4c3b19,0x12e01204c3b1a,0x13401254c3b1b,0x13b012b4c3b1c,0x14501344d3b1d,0x14c013a4d3b1e,0x153013f4d3b1f,0x15901454d3b20,0x160014a4d3b21,0x164014e4e3b21,0x16a01534e3b22,0x17101584e3b23,0x178015e4e3b24,0x17e01634e3b25,0x18501684e3b26,0x18c016d4e3b27,0x19301734e3b28,0x19a01784e3b29,0x1a2017e4e3c2a,0x1a801834e3c2b,0x1a701824e3b2b,0x1af01884e3c2c,0x1b6018e4e3c2d,0x1b201894d3b2d,0x1b3018b4d3c2d,0x1ba01904d3c2e,0x1c101954d3c2f,0x1c9019a4d3c30,0x1d0019f4d3c31,0x1cd019c4c3c31,0x1d401a14c3c32,0x1db01a64c3c33,0x1e201ab4c3c34,0x1df01a84b3c34,0x1e701ad4b3c35,0x1e401aa4a3c35,0x1eb01af4a3c36,0x1f201b44a3c37,0x1f001b1493c37,0x1f701b6493c38,0x1f401b4483c38,0x1fc01b8483c39,0x1f901b6473c39,0x20101bb473c3a,0x1fe01b8463c3a]
  | 16 => #[0x20501bd463c3b,0x20301bb453c3b,0x20a01bf453c3c,0x20801bd443c3c,0x20501bb433c3c,0x20d01c0433c3d,0x20a01bd423c3d,0x20f01c0413c3e,0x20c01be403c3e,0x20901bb3f3c3e,0x21101c03f3c3f,0x20e01bd3e3c3f,0x20b01bb3d3c3f,0x20801b83c3c3f,0x20501b63b3c3f,0x20201b33a3c3f,0x1ff01b0393c3f,0x1fc01ae383c3f,0x1f801ab373c3f,0x1f501a9363c3f,0x1ea01a0353c3e,0x1e7019e343c3e,0x1e3019b333c3e,0x1d70192323c3d,0x1d4018f313c3d,0x1cc0189313c3c,0x1c80186303c3c,0x1bc017d2f3c3b,0x1b8017a2e3c3b,0x1af01742e3c3a,0x1a3016a2d3c39,0x19a01632d3c38,0x19601602c3c38,0x18d01592c3c37,0x180014e2b3c36,0x17701472b3c35,0x16d01402b3c34,0x169013c2a3c34,0x16001342a3c33,0x156012d2a3c32,0x14c01252a3c31,0x143011d2a3c30,0x13901152a3c2f,0x12a0108293c2e,0x12f010d2a3c2e,0x12501042a3c2d,0x12000ff293c2d,0x11500f6293c2c,0x11b00fc2a3c2c,0x11000f32a3c2b,0x10600ea2a3c2a,0xfb00e02a3c29,0xf000d72a3c28,0xe500cd2a3c27,0xd900c22a3c26,0xe000c92b3c26,0xd400bf2b3c25,0xc800b42b3c24,0xbc00a82b3c23,0xaf009c2b3c22,0xb700a52c3c22,0xaa00992c3c21,0x9c008c2c3c20,0x8d007e2c3c1f]
  | 17 => #[0x9800882d3c1f,0x89007a2d3c1e,0x78006b2d3c1d,0x7400672e3c1c,0x6100552e3c1b,0x4a00402e3c1a,0x5c00512f3c1a,0x45003b2f3c19,0x3a00292f3c18,0x360026303c17,0x310023313c16,0x2d0020313c15,0x28001c323c14,0x230018323c13,0x1c0014323b13,0x1d0015333c12,0x170010333c11,0xb0007333b10,0xb0007343b10,0xa0007343c0f,0xa0007353c0f,0x353b0e,0x353b0d,0x363b0d,0x363b0c,0x373b0b,0x383b0a,0x383b09,0x393b08,0x393b07,0x3a3b07,0x3a3b06,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x3a003a413b02,0x520052423b03,0x580057423b04,0x6b006a433b05,0x7c007b443b06,0x8c008a453b07,0x910090453b08,0xa0009e463b09,0xad00ab473b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xcd00c9493b0d,0xd300ce493b0e,0xd900d44a3b0e,0xdf00da4a3b0f,0xea00e54b3b10,0xf000ea4b3b11,0xf500ef4c3a11,0xfc00f44c3b12,0x10700ff4d3b13,0x10600fe4d3a13]
  | 18 => #[0x11101084e3a14,0x117010d4e3a15,0x11c01124f3a15,0x12201174f3a16,0x12c0121503a17,0x136012a513a18,0x13c012f513a19,0x1460138523a1a,0x1500141533a1b,0x15a0149543a1c,0x160014e543a1d,0x16a0157553a1e,0x170015c553a1f,0x174015f563a1f,0x17a0164563a20,0x17d0167573a20,0x183016c573a21,0x18d0174583a22,0x1930178583a23,0x196017b593a23,0x19c0180593a24,0x1a601885a3a25,0x1ac018c5a3a26,0x1af018f5b3a26,0x1b501935b3a27,0x1be019b5c3a28,0x1c5019f5c3a29,0x1c701a05d3929,0x1ce01a65d3a2a,0x1d601ab5e392b,0x1dc01af5e392c,0x1df01b25f392c,0x1e501b65f392d,0x1ec01b95f392e,0x1ee01bc60392e,0x1f501c060392f,0x1fe01c6613930,0x20401c9613931,0x20d01cf623932,0x21301d3623933,0x21a01d6623934,0x21c01d8633934,0x22201db633935,0x22b01e1643936,0x23201e4643937,0x23001e1643837,0x23801e7643938,0x23701e4643838,0x23d01e7643839,0x24601eb65383a,0x24401ea64383a,0x24d01ee65383b,0x24a01ec64383b,0x25301f165383c,0x25101ef64383c,0x25701f264383d,0x25e01f464383e,0x25c01f064373e,0x25b01f363383e,0x25a01ef63373e,0x25801ee62373e,0x25e01f062373f,0x25c01ef61373f,0x25a01ed60373f]
  | 19 => #[0x25701ec5f373f,0x25501ea5e373f,0x25301e75e363f,0x25101e55d363f,0x24b01e35d363e,0x24801e15c363e,0x24601e05b363e,0x24401de5a363e,0x23d01db5a363d,0x23a01da59363d,0x23801d858363d,0x23101d558363c,0x22f01d357363c,0x22c01d156363c,0x22601ce56363b,0x22401cb56353b,0x22101c955353b,0x21801c454353a,0x21601c253353a,0x20f01be533539,0x20c01bc523539,0x20501b9523538,0x20301b7513538,0x1f901b1503537,0x1f201ad503536,0x1ef01ab4f3536,0x1e601a44e3535,0x1e401a24e3435,0x1dc019e4d3534,0x1da019b4d3434,0x1d701994c3434,0x1d101954c3433,0x1c7018e4b3432,0x1bd01864a3431,0x1b601824a3430,0x1b2017f493430,0x1ab017a49342f,0x1a8017848342f,0x1a1017348342e,0x19a016e48342d,0x197016b47342d,0x195016947332d,0x190016647342c,0x18c016346342c,0x184015c46332b,0x179015345332a,0x172014e453329,0x16e014b443329,0x1670145443328,0x1600140443327,0x15c013c433327,0x1550136433326,0x14d0131433325,0x1420127423324,0x13b0121423323,0x12f0117413322,0x12e0116413222,0x1270111413321,0x11f0109413220,0x11a0105403220,0x11300ff40321f,0x10b00f840321e,0x10300f240321d,0xf600e53f321c]
  | 20 => #[0xee00df3f321b,0xe600d83f321a,0xde00d13f3219,0xcf00c33e3218,0xc600bb3e3217,0xbe00b43e3216,0xbd00b33e3116,0xb500ab3e3115,0xac00a33e3114,0xa3009b3e3113,0x9a00933e3112,0x91008b3e3111,0x8800823e3110,0x7e00793e310f,0x6700623d310e,0x6a00663e310d,0x60005c3e310c,0x5400513e310b,0x5400513e300b,0x4800453e310a,0x3a00383e3009,0x2900273e3008,0xe000c3e3007,0x3e3006,0x3e3005,0x3e3004,0x3e3003,0x3f3003,0x3f3002,0x3f3001,0x3f2c00,0x402c00,0xf000f402b01,0x1b001a402b02,0x250025402b03,0x30002f402b04,0x4d004c412b05,0x540053412b06,0x5c005a412b07,0x630061412b08,0x70006e422b08,0x770074422b09,0x7e007b422b0a,0x850081422b0b,0x8e008a432a0b,0x950091432a0c,0x9c0097432a0d,0xa2009d432a0e,0xaa00a5442a0e,0xb100ab442a0f,0xb700b0442a10,0xbe00b7452a10,0xc500bd452a11,0xcb00c3452a12,0xd800ce462a13,0xd800ce462913,0xdf00d4462a14,0xeb00df472a15,0xf000e3472916,0xfc00ee482917,0x10200f3482918,0x10d00fd492919,0x114010249291a,0x11f010b4a291b]
  | 21 => #[0x12501104a291c,0x12f01194b291d,0x13901204c281e,0x13f01244c281f,0x149012d4d2820,0x15301354e2821,0x15901394e2822,0x15d013c4f2822,0x16301404f2823,0x16d0148502824,0x16c0146502724,0x176014f512825,0x17c0153512826,0x17f0153522726,0x1850157522727,0x18e015d532728,0x1940161532729,0x1970163542729,0x1a0016955272a,0x1a6016c55272b,0x1af017256272c,0x1b8017757272d,0x1b7017457262d,0x1ba017658262d,0x1c0017858262e,0x1c8017d59262f,0x1d101815a2630,0x1da01855b2631,0x1e001875b2632,0x1e201885c2632,0x1e101845c2532,0x1e601865c2533,0x1e901875d2533,0x1ef01885d2534,0x1f2018a5e2534,0x1f7018b5e2535,0x1fa018c5f2535,0x202018f602536,0x209018b612437,0x20b0191612537,0x2100191612538,0x211018c622438,0x219018d632439,0x221018e64243a,0x223018f65243a,0x229018f65243b,0x22b019066243b,0x229018866233b,0x22e018866233c,0x231018967233c,0x236018967233d,0x238018968233d,0x23a018969233d,0x23d018169223e,0x24001816a223e,0x24701826b223f,0x24401796b213f,0x24701796c213f,0x24401736c203f,0x23f01736c203e,0x23d01716b203e,0x23a016f6b1f3e,0x23c01736c1f3e,0x235016f6b1f3d]
  | 22 => #[0x233016b6a1f3d,0x22e016b6a1f3c,0x22b016b6a1e3c,0x2240166691e3b,0x21f0166691e3a,0x21c0162681e3a,0x2170162681e39,0x2150162681d39,0x212015e671d39,0x20d015e671d38,0x20b0159661d38,0x2060159661d37,0x1fe0157651d36,0x1f60157641d35,0x1f40150641c35,0x1ed014e631c34,0x1e7014e631c33,0x1e5014e621c33,0x1e0014e621c32,0x1dd014d611c32,0x1d8014d611c31,0x1d5014d601c31,0x1ce0144601b30,0x1cb01445f1b30,0x1c601445f1b2f,0x1be01445e1b2e,0x1b601435d1b2d,0x1b101435d1b2c,0x1ae01425c1b2c,0x1a601415b1b2b,0x1a401395b1a2b,0x19f01395b1a2a,0x19c01385a1a2a,0x19701385a1a29,0x18f0136591a28,0x1860134581a27,0x17e0132571a26,0x175012f561a25,0x16f0128561924,0x1660125551923,0x1620123541923,0x15d0121541922,0x155011d531921,0x150011c531920,0x14c0119521920,0x147011752191f,0x13d011251191e,0x13c010e51181e,0x133010950181d,0x12e010750181c,0x12501014f181b,0x12000fe4f181a,0x11b00fb4e181a,0x11100f44d1819,0x10c00f14d1818,0x10200ea4c1817,0xfd00e74c1816,0xf700e04b1716,0xf200dd4b1715,0xe800d44a1714,0xe300d14a1713,0xdd00cc491713,0xd800c8491712,0xcc00bf481711]
  | 23 => #[0xcc00bd481611,0xc700bb481710,0xbc00b147170f,0xbb00b047160f,0xb600ac47160e,0xaf00a546160e,0xaa00a146160d,0x9d009545160c,0x98009145160b,0x89008444160a,0x840080441609,0x84007f441509,0x6a0068431506,0xd000d401501,0xd000d401401,0x401400,0x3f1400,0x3e1401,0x3e1402,0x3e1403,0x3d1404,0x3d1405,0x3c1306,0x3c1307,0x3c1308,0x3b1308,0x3b1309,0x3b130a,0x3b130b,0x3b120b,0x3a130c,0x3a130d,0x3a120d,0x3a120e,0x3a120f,0x39120f,0x391210,0x391211,0x18000e391212,0x330026391213,0x2e0021391113,0x400031391114,0x39002a381115,0x4a0038381116,0x580044381117,0x64004e381118,0x6f0057381119,0x7a006038111a,0x80006338101b,0x8a006a38101c,0x93007138101d,0x9c007738101e,0xa4007c38101f,0xa9007d380f20,0xac0082381020,0xb40087381021,0xb90086380f22,0xc1008d390f22,0xc80091390f23,0xcf0095390f24,0xd60098390f25,0xdd009b390f26,0xd90095390e26,0xe7009c3a0e27]
  | 24 => #[0xed009e3a0e28,0xf400a13a0e29,0xfa00a33a0e2a,0x10000a63b0e2a,0x10600a83b0e2b,0x10d00aa3b0e2c,0x11300a43c0d2d,0x11900a63c0d2e,0x11e00a73d0d2e,0x12400a83d0d2f,0x12a00a93d0d30,0x12a00a03e0c30,0x13400ab3e0d31,0x13400a03e0c32,0x13900a13f0c32,0x13e00a23f0c33,0x14300a2400c33,0x14800a2400c34,0x14d00a3400c35,0x15100a3410c35,0x14b0097410b35,0x1530097420b36,0x1570097430b36,0x15b0097430b37,0x1640097440b38,0x1680097440b39,0x16b0097450b39,0x164008b450a39,0x167008b460a39,0x16c008b460a3a,0x16f0094470a3a,0x1730094470a3b,0x176009e480a3b,0x16e009e48093b,0x17900a8490a3b,0x17d00a8490a3c,0x17400a849093c,0x17700b14a093c,0x17b00b14a093d,0x17e00b94b093d,0x18000c24c093d,0x17900ca4d083d,0x17c00ca4d083e,0x17f00d14e083e,0x18100d94f083e,0x17500d94f073e,0x18700e050083f,0x17d00e751073f,0x17f00ed52073f,0x18100f453073f,0x17400fa54063f,0x176010055063f,0x177010656063f,0x179010c57063f,0x165010c57053f,0x165011258053e,0x167011859053e,0x14c011859043e,0x14b011859043d,0x14c011d5a043d,0x14c011d5a043c,0x14d01235b043c,0x12601235b033b,0x12801285c033b]
  | 25 => #[0x12801285c033a,0x12801285c0239,0x12801285c0339,0x12801285c0238,0x12d012d5d0238,0x12d012d5d0237,0x12d012d5d0236,0x12d012d5d0135,0x12d012d5d0134,0x12d012d5d0133,0x12801285c0133,0x12d012d5d0032,0x12801285c0132,0x12801285c0031,0x12801285c0030,0x12801285c002f,0x12301235b002e,0x12301235b002d,0x12301235b002c,0x11d011d5a002b,0x11d011d5a002a,0x11d011d5a0029,0x1180118590029,0x1180118590028,0x1180118590027,0x1120112580026,0x1120112580025,0x10c010c570024,0x10c010c570023,0x1060106560023,0x1060106560022,0x1060106560021,0x1000100550021,0x1000100550020,0xfa00fa54001f,0xfa00fa54001e,0xfa00fa54001d,0xf400f453001d,0xf400f453001c,0xed00ed52001b,0xed00ed52001a,0xe700e7510019,0xe000e0500018,0xd900d94f0017,0xd900d94f0016,0xd100d14e0015,0xd100d14e0014,0xca00ca4d0013,0xca00ca4d0012,0xc200c24c0012,0xc200c24c0011,0xb900b94b0011,0xb900b94b0010,0xb100b14a000e,0xa800a849000d,0x3e0101,0x3d0101,0x3c0103,0x3b0104,0x3b0105,0x3a0105,0x3a0106,0x390107,0x390108]
  | 26 => #[0x380208,0x380209,0x37020a,0x36020b,0x36020c,0x35020c,0x35020d,0x34020d,0x34030e,0x33030f,0x330210,0x320310,0x320311,0x310312,0x300313,0x300314,0x2f0314,0x2f0315,0x2e0415,0x2e0416,0x2d0417,0x2c0418,0x2c0419,0x2b041a,0x2a041b,0x2a041c,0x29041c,0x29051d,0x29051e,0x28051e,0x28051f,0x270520,0x270521,0x260622,0x260623,0x250624,0x250625,0x240626,0x240627,0x230627,0x230628,0x230728,0x230729,0x22072a,0x22072b,0x22072c,0x21072c,0x21082d,0x21072e,0x21082e,0x21082f,0x200830,0x200831,0x200932,0x230005200933,0x420010200934,0x560019200935,0x6a0025200a35,0x78002d200a36,0x670021200936,0x860034200a37,0x92003b200a38,0x9d0040200a39,0xaa004b200b39]
  | 27 => #[0xb20050210b39,0xbc0055210b3a,0xc6005a210b3b,0xcd005e220b3b,0xd60062220b3c,0xe0006c220c3c,0xef0073230c3d,0xf50077240c3d,0x1050084240d3e,0x102007d250c3e,0x10b0087250d3e,0x110008a260d3e,0x118008c260d3f,0x11d008f270d3f,0x1250099270e3f,0x12a009b280e3f,0x12e009e290e3f,0x13300a02a0e3f,0x13800a22b0e3f,0x13f00ac2b0f3f,0x14300ae2c0f3f,0x14800b02d0f3f,0x14c00b22e0f3f,0x15300bc2e103f,0x15000bc2f103e,0x14a00b32f0f3e,0x15500be30103e,0x15900c031103e,0x15700c032103d,0x16100cc33113d,0x15e00cc34113c,0x16200ce35113c,0x16700cf36113c,0x16000ce36113b,0x16400d037113b,0x16900d937123b,0x16700d938123a,0x16b00db39123a,0x16500da391239,0x16900dc3a1239,0x16300db3a1238,0x16c00e53b1338,0x16100db3b1237,0x16900e53c1337,0x16300e43c1336,0x16700e63d1336,0x16100e53d1335,0x16600e73e1335,0x16000e53e1334,0x16300ed3e1434,0x16700ef3f1434,0x16100ee3f1433,0x16000ef401432,0x15900ed401431,0x15d00ef411431,0x15700ee411430,0x15100ec41142f,0x15800f642152f,0x15200f442152e,0x15000f443152d,0x14a00f343152c,0x14800f344152b,0x14200f244152a,0x13f00f5441629]
  | 28 => #[0x13d00f6451628,0x13700f4451627,0x13100f1451626,0x12c00ef451625,0x13200f7461725,0x12c00f4461724,0x12400ed461623,0x12600f2461723,0x12000ef461722,0x11b00ec461721,0x11500e9461720,0x10f00e646171f,0x10b00e646181e,0x10500e246181d,0xff00df46181c,0xf900db46181b,0xf300d746181a,0xed00d3461819,0xe800d0461818,0xe200cc461817,0xe300ce461917,0xdd00ca461916,0xd700c5461915,0xd200c1461914,0xcc00bd461913,0xc000b2451912,0xba00ae451911,0xb400aa451910,0xaf00a545190f,0xaf00a6451a0f,0xaa00a1451a0e,0xa2009a441a0e,0x9c0095441a0d,0x960090441a0c,0x91008b441a0b,0x81007d431a0a,0x7c0078431a09,0x760073431a08,0x71006e431a07,0x650063421b07,0x540054421b04,0x3e003d411b03,0x190018401b02,0xe000d401b01,0x401b00,0x3f1b00,0x3f1c00,0x3e1c01,0x3e1c02,0x3d1c02,0x3d1c03,0x3d1c04,0x3c1c04,0x3c1c05,0x3b1c06,0x3b1c07,0x3a1c07,0x3a1d08,0x391d09,0x391d0a,0x381d0a,0x381d0b,0x371d0c,0x371d0d]
  | 29 => #[0x361d0d,0x361d0e,0x351d0f,0x341e10,0x341e11,0x331e11,0x331e12,0x321e12,0x321e13,0x311e14,0x311e15,0x301e15,0x301e16,0x2f1e17,0x2e1f17,0x2e1f18,0x2d1f19,0x2d1f1a,0x2c1f1a,0x2c1f1b,0x2b1f1c,0x2a1f1c,0x2a1f1d,0x291f1e,0x291f1f,0x28201f,0x282020,0x272020,0x272021,0x262021,0x262022,0x252023,0x242024,0x232025,0x2b0016222126,0x36001e212127,0x540038212128,0x400026202128,0x5b003d202129,0x6200431f212a,0x7700541f212b,0x6900481e212b,0x7d00591e212c,0x7500521d222c,0x8800621d222d,0x8e00661c222e,0x9e00741c222f,0x94006b1b222f,0xa400781b2230,0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xa40078192331,0xb30085192332,0xc20090192333,0xb90089182333,0xc70094182334,0xbf008d172334,0xcd0098172335,0xd3009b162336,0xd700a0162436,0xe400aa162437,0xdd00a4152437,0xe900ae152438]
  | 30 => #[0xe200a8142438,0xef00b1142439,0xe800ab132439,0xf500b513243a,0xf900ba13253a,0x10500c313253b,0xfb00b912243b,0xff00bd12253b,0x10b00c612253c,0x10500c111253c,0x11000ca11253d,0x10a00c410253d,0x10e00c910263d,0x11a00d210263e,0x12600da10263f,0x12900df10273f,0x12d00e310283f,0x12200db10283e,0x12700e011283e,0x12b00e411293e,0x13000e812293e,0x12500e012293d,0x12a00e513293d,0x12400e114293c,0x12a00e615293c,0x12200e2152a3b,0x12400e316293b,0x12700e7162a3b,0x12d00ec172a3b,0x12200e3172a3a,0x12700e8182a3a,0x11c00e0182a39,0x12200e5192a39,0x11c00e21a2a38,0x11100d91a2a37,0x11a00e21b2b37,0x11f00e71c2b37,0x11400de1c2b36,0x11a00e41d2b36,0x10f00db1d2b35,0x11500e01e2b35,0x10a00d81e2b34,0x11000dd1f2b34,0x10500d41f2b33,0x10b00da202b33,0x10600d7212b32,0xfb00ce212b31,0x10300d7222c31,0xfe00d4232c30,0xf300cb232c2f,0xfa00d0242c2f,0xf500cd252c2e,0xf000ca262c2d,0xec00c7272c2c,0xe800c5282c2b,0xe300c2292c2a,0xe500c4292d2a,0xe100c22a2d29,0xd600b82a2d28,0xdd00bf2b2d28,0xd200b52b2d27,0xce00b32c2d26,0xca00b02d2d25,0xc700ae2e2d24]
  | 31 => #[0xbb00a42e2d23,0xc300ac2f2d23,0xb800a22f2d22,0xb500a0302d21,0xb700a2302e21,0xb300a0312e20,0xa80095312e1f,0xb1009e322e1f,0xa50093322e1e,0xa20092332e1d,0x960087332e1c,0xa00090342e1c,0x940086342e1b,0x920085352e1a,0x860079352e19,0x840079362e18,0x78006d362e17,0x79006e362f17,0x85007a372f17,0x78006e372f16,0x77006e382f15,0x6a0062382f14,0x6b0063392f13,0x5d0056392f12,0x5e00583a2f11,0x4f004a3a2f10,0x3e00393a2f0f,0x52004d3b2f0f,0x43003e3b2f0e,0x2f002b3b2f0d,0x4900453c300d,0x3800353c300c,0x22001f3c300b,0x3c300a,0x2f002c3d300a,0x1400123d3009,0x3d3008,0x3d3007,0x3f3101,0x3f3100,0x403100,0xf000f403101,0x1b001b403102,0x260026403103,0x310030403104,0x3b003a403105,0x450043403106,0x4e004d403107,0x570055403108,0x50004d3f3109,0x5a00583f310a,0x5b00583f320a,0x6500623f320b,0x6e006b3f320c,0x7800743f320d,0x81007c3f320e,0x8a00853f320f,0x7f007a3e320f,0x8900833e3210,0x92008b3e3211,0x9b00943e3212,0xa4009c3e3213,0xad00a43e3214,0xa4009b3d3214]
  | 32 => #[0xad00a43d3215,0xae00a53d3315,0xb700ad3d3316,0xb700ac3c3217,0xb800ad3c3317,0xc100b53c3318,0xca00bd3c3319,0xcb00be3b331a,0xd400c63b331b,0xd600c73a331c,0xdf00ce3a331d,0xe800d63a331e,0xe100d039331e,0xea00d839331f,0xf300df393320,0xf600e1383321,0x10000ea383422,0xfa00e4373422,0x10200ea373323,0x10300ec373423,0x10600ee363424,0x10f00f5363425,0x10900f0353425,0x11200f7353426,0x11b00ff353427,0x11600f9343427,0x11f0101343428,0x11900fc333428,0x1220103333429,0x11d00fe323429,0x126010632342a,0x12f010d32342b,0x12a010831342b,0x133011031342c,0x130010d30352c,0x139011430352d,0x132010d2f342d,0x13d01172f352e,0x141011a2e352f,0x13d01152d352f,0x146011c2d3530,0x14f01242d3531,0x14a011f2c3531,0x14f01222b3532,0x15401252a3533,0x1580128293534,0x1540124283534,0x15d012b283535,0x1590127273535,0x162012e273536,0x1640131273636,0x160012d263636,0x1690134263637,0x1650130253637,0x16e0137253638,0x16a0133243638,0x166012f233638,0x16f0136233639,0x16b0132223639,0x175013a22363a,0x170013621363a,0x176013920363b,0x17101351f363b,0x17b013c1f363c]
  | 33 => #[0x17701381e363c,0x17301351d363c,0x17501371d373c,0x17f013f1d373d,0x17b013b1c373d,0x17601371b373d,0x180013f1b373e,0x17c013b1a373e,0x178013719373e,0x17e013b18373f,0x17a013717373f,0x175013316373f,0x178013616383f,0x173013215383f,0x171012f15373f,0x16f012e14383f,0x16a012a13383f,0x15f012213383e,0x15b011d12383e,0x150011512383d,0x147010e12393c,0x144010c12383c,0x13b010512393b,0x140010a13393b,0x134010113393a,0x12e00fc143939,0x12200f2143938,0x12800f7153938,0x11c00ed153937,0x11500e9163936,0x10900de163935,0x10f00e4173935,0x10200d9173934,0x10800df183934,0xfc00d4183933,0xfe00d7183a33,0xf800d2193a32,0xf500d0193932,0xea00c7193a31,0xf100cd1a3a31,0xe400c21a3a30,0xeb00c81b3a30,0xdd00bd1b3a2f,0xd700b81c3a2e,0xc900ab1c3a2d,0xd100b21d3a2d,0xc200a61d3a2c,0xca00ad1e3a2c,0xbc00a11e3a2b,0xb5009b1f3a2a,0xa6008d1f3a29,0xaf0096203a29,0x9f0088203a28,0x980082213a27,0x92007c223a26,0x8b0077233a25,0x780065233a24,0x840071243a24,0x71005f243a23,0x6a0059253a22,0x520042253a21,0x620052263a21,0x5b004c273a20,0x470032273a1f]
  | 34 => #[0x4a0034283b1e,0x41002d293a1d,0x430030293b1c,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282b3b19,0x3800282c3b19,0x3400252c3b18,0x3000222d3b17,0x2b001e2e3b16,0x27001b2e3b15,0x27001b2f3b15,0x2200182f3b14,0x220018303b14,0x1c0014303b13,0x170010313b12,0x11000c323b11,0xb0007323b10,0x40003333b0f,0x343b0e,0x343b0d,0x353b0c,0x363b0b,0x373b0a,0x380038413b01,0x3a003a413c02,0x520052423c03,0x6b006b433c05,0x710070433c06,0x820081443c07,0x880087443c08,0x920090453c08,0x980096453c09,0x9e009b453c0a,0xa600a4463c0a,0xac00a9463c0b,0xb200af463c0c,0xc000bc473c0d,0xc600c2473c0e,0xd300ce483c0f,0xd900d4483c10,0xe500df493c11,0xec00e5493c12,0xf700f04a3c13,0xfe00f64a3c14,0x10400fb4a3c15,0x11001064b3c16,0x116010b4b3c17,0x11d01114b3c18,0x128011b4c3c19,0x12e01214c3c1a,0x13501264c3c1b,0x13b012c4c3c1c,0x14601354d3c1d,0x14d013b4d3c1e,0x15301404d3c1f,0x15a01464d3c20,0x161014b4d3c21,0x164014f4e3c21,0x16b01544e3c22,0x17201594e3c23,0x178015f4e3c24,0x17f01644e3c25]
  | 35 => #[0x18601694e3c26,0x18d016f4e3c27,0x19401744e3c28,0x19b01794e3c29,0x17501452b3b35,0x167013a2a3b34,0x15e01322a3b33,0x154012b2a3b32,0x14b01232a3b31,0x141011b2a3b30,0x13701132a3b2f,0x1280106293b2e,0x12d010b2a3b2e,0x12301022a3b2d,0x11e00fd293b2d,0x11400f4293b2c,0x11900fa2a3b2c,0x10f00f12a3b2b,0x10400e82a3b2a,0xf900de2a3b29,0xee00d52a3b28,0xe300cb2a3b27,0xd700c12a3b26,0xde00c72b3b26,0xd300bd2b3b25,0xc700b22b3b24,0xba00a72b3b23,0xad009b2b3b22,0xb600a32c3b22,0xa800972c3b21,0x9b008a2c3b20,0x8c007c2c3b1f,0x9600872d3b1f,0x8700792d3b1e,0x7600692d3b1d,0x7200652e3b1c,0x5f00532e3b1b,0x48003d2e3b1a,0x5a00502f3b1a,0x4200392f3b19,0x3400252f3b18,0x2e00202f3a18,0x300022303b17,0x25001a313a16,0x200017313a15,0x1b0013323a14,0x16000f323a13,0x11000b333a12,0xb0007333a11,0x40003333a10,0x40003343a10,0x343a0f,0x353a0f,0x353a0e,0x363a0d,0x373a0b,0x383a0a,0x3a3a07,0x3e3a00,0xf000f403901,0x520052423903,0x580057423904,0x6b006a433905,0x7c007b443906]
  | 36 => #[0x8b008a453907,0x91008f453908,0x9f009d463909,0xad00ab47390a,0xb300b047390b,0xba00b748390b,0xc000bc48390c,0xcc00c849390d,0xd200cd49390e,0xd800d44a390e,0xde00d94a390f,0xea00e44b3910,0xef00e94b3911,0xf500ee4c3911,0xfb00f44c3912,0x10600fe4d3913,0x11101084e3914,0x117010d4e3915,0x11b01114f3915,0x12101174f3916,0x12101164f3816,0x12c0120503917,0x1360129513918,0x13b012d513819,0x145013652381a,0x14f013f53381b,0x159014854381c,0x15f014c54381d,0x169015555381e,0x16f015a55381f,0x172015d56381f,0x1780162563820,0x17c0165573820,0x182016a573821,0x18b0171583822,0x1910176583823,0x1950179593823,0x19b017e593824,0x1a401855a3825,0x1aa01895a3826,0x1ad018c5b3826,0x1b301915b3827,0x1b3018f5b3727,0x1bd01985c3828,0x1c2019a5c3729,0x1c5019d5d3729,0x1cb01a15d372a,0x1d401a85e372b,0x1da01ab5e372c,0x1dd01ae5f372c,0x1e301b25f372d,0x1e901b65f372e,0x1ec01b860372e,0x1f201bc60372f,0x1fb01c1613730,0x20201c5613731,0x20a01cb623732,0x21101ce623733,0x21701d1623734,0x21801d1633634,0x21f01d4633635,0x22701d8643636,0x22e01db643637,0x23401de643638]
  | 37 => #[0x23a01e1643639,0x24301e565363a,0x24101e364363a,0x24a01e765363b,0x24701e664363b,0x24601e264353b,0x24e01e665353c,0x24c01e564353c,0x25201e764353d,0x25901e964353e,0x25701e863353e,0x25401e662353e,0x25901e562343f,0x25b01e962353f,0x25701e361343f,0x25501e260343f,0x25201e15f343f,0x25001df5e343f,0x24e01db5e333f,0x24e01de5d343f,0x24501d85d333e,0x24301d65c333e,0x24101d55b333e,0x23e01d35a333e,0x23801d15a333d,0x23501cf59333d,0x23301ce58333d,0x22c01cb58333c,0x22a01c957333c,0x22801c657323c,0x22701c756333c,0x21f01c156323b,0x21d01bf55323b,0x21301bb54323a,0x21101b953323a,0x20a01b5533239,0x20701b3523239,0x20101b0523238,0x1fe01ae513238,0x1f401a8503237,0x1ec01a2503136,0x1e901a04f3136,0x1e0019a4e3135,0x1d601944d3134,0x1d301914c3134,0x1cc018d4c3133,0x1c201864b3132,0x1b801804a3131,0x1b1017b4a3130,0x1b001794a3030,0x1ae0178493130,0x1a7017449312f,0x1a3016f48302f,0x19c016a48302e,0x195016648302d,0x192016347302d,0x18b015e47302c,0x187015b46302c,0x180015646302b,0x175014e45302a,0x16e0149453029,0x16b0145443029,0x1640140443028,0x15c013b443027]
  | 38 => #[0x1590137433027,0x1500130432f26,0x149012a432f25,0x13e0121422f24,0x136011b422f23,0x12b0111412f22,0x123010b412f21,0x11c0105412f20,0x1170101402f20,0x11000fb402f1f,0x10800f4402f1e,0x10000ed402e1d,0xf200e13f2e1c,0xea00da3f2e1b,0xe300d33f2e1a,0xdb00cd3f2e19,0xcc00bf3e2e18,0xc300b73e2e17,0xbb00b03e2e16,0xb200a83e2e15,0xaa00a13e2e14,0xa100993e2e13,0xa000983e2d13,0x9800903e2d12,0x8f00883e2d11,0x85007f3e2d10,0x7c00763e2d0f,0x6400603d2d0e,0x6800643e2d0d,0x5d005a3e2d0c,0x52004f3e2d0b,0x4600433e2d0a,0x3800363e2d09,0x2600253e2c08,0x3e2c03,0x3f2c01,0x40003f412f03,0x460046412f04,0x6a0068422f07,0x890086432f0a,0x90008c432f0b,0x980095442e0b,0x9f009b442e0c,0xa500a1442e0d,0xb300ae452e0e,0xba00b4452e0f,0xc700c0462e10,0xcd00c6462e11,0xd400cc462e12,0xda00d2472e12,0xe000d7472e13,0xec00e2482e14,0xf300e8482e15,0xfe00f2492e16,0xfe00f1492d16,0x10400f7492d17,0x10f01004a2d18,0x11501064a2d19,0x11a010a4b2d19,0x120010f4b2d1a,0x12b01184c2d1b,0x131011d4c2d1c,0x13b01264d2d1d,0x141012b4d2d1e]
  | 39 => #[0x146012f4e2d1e,0x14c01334e2d1f,0x156013c4f2d20,0x155013a4f2c20,0x15f0142502c21,0x1650147502c22,0x169014a512c22,0x16f014e512c23,0x1780156522c24,0x182015d532c25,0x1880161532c26,0x18b0164542c26,0x1910168542c27,0x195016b552c27,0x19b016f552c28,0x1a40175562c29,0x1a30173562b29,0x1ac0179572b2a,0x1b2017c572b2b,0x1b5017f582b2b,0x1bb0182582b2c,0x1be0185592b2c,0x1c40188592b2d,0x1c7018a5a2b2d,0x1cd018d5a2b2e,0x1d0018f5b2b2e,0x1d601925b2b2f,0x1de01975c2b30,0x1e001965d2a30,0x1e601985d2a31,0x1ee019c5e2a32,0x1f701a05f2a33,0x1ff01a4602a34,0x20801a7612a35,0x20601a3612935,0x21001aa622a36,0x20f01a6622936,0x21701a8632937,0x21d01aa632938,0x21f01ab642938,0x22701ad652939,0x23001af66293a,0x22e01a966283a,0x23601aa67283b,0x23801ab68283b,0x23e01ac68283c,0x24001ac69283c,0x24601ad69283d,0x24801ad6a283d,0x24601a76a273d,0x24e01a76b273e,0x25501a86c273f,0x237019169243c,0x22d018968233b,0x226018867233a,0x21e0188662339,0x2180188662338,0x2140180652238,0x20e0180652237,0x20c017f642237,0x207017f642236,0x1ff017e632235,0x1fc017d622235,0x1f7017d622234]
  | 40 => #[0x1f50176622134,0x1ed0175612133,0x1e40173602132,0x1dc01715f2131,0x1d4016f5e2130,0x1cc016d5d212f,0x1ca01675d202f,0x1c501665d202e,0x1c201655c202e,0x1bc01645c202d,0x1b901625b202d,0x1b401615b202c,0x1b1015f5a202c,0x1ac015e5a202b,0x1a3015a59202a,0x19a0156582029,0x1990152581f29,0x190014e571f28,0x187014a561f27,0x1820147561f26,0x17f0145551f26,0x1790143551f25,0x170013d541f24,0x1670138531f23,0x1610132531e22,0x15d012f521e22,0x157012d521e21,0x14e0126511e20,0x1450120501e1f,0x13b01194f1e1e,0x13601164f1e1d,0x12c010f4e1e1c,0x127010b4e1e1b,0x12101054d1d1b,0x11c01024d1d1a,0x11200fa4c1d19,0x10700f24b1d18,0x10200ee4b1d17,0xf700e54a1d16,0xf200e14a1d15,0xec00dc491d15,0xe700d8491d14,0xdb00cd481c13,0xd500c9481c12,0xca00be471c11,0xc400ba471c10,0xb800af461c0f,0xab00a3451c0e,0xa5009e451c0d,0x91008c441b0b,0x7c0079431b09,0x4a0048411b05,0x3f1a01,0x3e1904,0x3d1906,0x3d1907,0x3c1909,0x3c190a,0x3c190b,0x3c180b,0x3b180c,0x3b180d,0x1900123b180e,0x32002a3b180f]
  | 41 => #[0x42003a3b1810,0x3b00323a1811,0x4b00403a1812,0x59004d3a1813,0x56004a3a1713,0x6300553a1714,0x6e005f3a1715,0x7800683a1716,0x8200703a1717,0x8c00783a1718,0x8a00763a1618,0x9500803a1719,0x9e00873a171a,0x9c00843a161a,0xa4008b3a161b,0xad00913a161c,0xb500973a161d,0xbd009f3b161d,0xc500a43b161e,0xcc00aa3b161f,0xd200ab3b1520,0xd900b03b1521,0xe000b53b1522,0xe800b93b1523,0xee00bf3c1523,0xf500c33c1524,0xfc00c73c1525,0x10300cb3c1526,0x10800cf3d1526,0x10600ca3d1426,0x10c00ce3d1427,0x11300d13d1428,0x11f00d73e1429,0x12500da3e142a,0x12b00dc3e142b,0x13000e03f142b,0x13600e23f142c,0x13900dd3f132d,0x13e00e040132d,0x14400e140132e,0x14800e441132e,0x14e00e541132f,0x15400e6411330,0x15400e0421230,0x15e00e9421331,0x16400e3431232,0x16900e3431233,0x16d00e4441233,0x17200e5441234,0x17b00e6451235,0x17b00dd461135,0x18000dd461136,0x18300dd471136,0x18800dd471137,0x18c00de481137,0x19100de481138,0x19400de491138,0x19900de491139,0x19c00de4a1139,0x19800d34a1039,0x19f00d34b103a,0x1a700d34c103b,0x1aa00d34d103b,0x1a500ca4d0f3b]
  | 42 => #[0x1b200d34e103c,0x1ac00d14e0f3c,0x1af00d94f0f3c,0x1b400d94f0f3d,0x1b600e0500f3d,0x1b900e7510f3d,0x1b300e7510e3d,0x1ba00ed520e3e,0x1bd00f4530e3e,0x1bf00fa540e3e,0x1c300fa540e3f,0x1c60100550e3f,0x1bf0100550d3f,0x1c10106560d3f,0x1c4010c570d3f,0x1c60112580d3f,0x1bf0112580c3f,0x1c90118590d3f,0x1c10118590c3f,0x1c4011d5a0c3f,0x1c601235b0c3f,0x1be01235b0b3f,0x1bd01285c0b3e,0x1bf012d5d0b3e,0x1bc012d5d0b3d,0x1be01325e0b3d,0x1b601325e0a3d,0x1b301325e0a3c,0x1b501385f0a3c,0x1a901385f093b,0x1b201385f0a3b,0x1a701385f093a,0x1a401385f0939,0x1a201385f0938,0x19801385f0838,0x19a013d600838,0x19501385f0837,0x19301385f0836,0x18601385f0735,0x19101385f0835,0x18401385f0734,0x18201385f0733,0x18001385f0732,0x17d01325e0732,0x17b01325e0731,0x17001325e0631,0x16e01325e0630,0x16c01325e062f,0x169012d5d062f,0x167012d5d062e,0x165012d5d062d,0x16001285c062c,0x15e01285c062b,0x15301285c052b,0x14e01235b052a,0x14d01235b0529,0x148011d5a0528,0x146011d5a0527,0x139011d5a0427,0x138011d5a0426,0x1350118590426,0x1330118590425,0x12e0112580424,0x12d0112580423]
  | 43 => #[0x127010c570422,0x126010c570421,0x1140106560320,0x10f010055031f,0x10e010055031e,0xf400f453021b,0xe700e7510218,0xe200e0500217,0xe100e0500216,0xdb00d94f0215,0x310013,0x2e0017,0x2d0018,0x2d0019,0x2c001a,0x2b001b,0x2b001c,0x2a001d,0x2a001e,0x29001f,0x290020,0x280021,0x280022,0x270023,0x270024,0x260025,0x260026,0x260027,0x250027,0x250028,0x250129,0x24002a,0x24012a,0x24012b,0x24012c,0x24012d,0x23012e,0x23022e,0x23022f,0x230230,0x230231,0x230232,0x230332,0x230333,0x230233,0x230334,0x230335,0x230336,0x230436,0x230437,0xd0000240437,0x310005240438,0x450009240439,0x62001225043a,0x80002025053a,0x8a002325053b,0x93002726053b,0x9c002926053c,0xb0003626063c,0xb7003927063c,0xbf003b27063d,0xc6003e28063d,0xd3004229063e,0xe800512a073e]
  | 44 => #[0xee00532b073e,0xf400542b073f,0xf900562c073f,0x10600622c083f,0x10b00642d083f,0xff00582d073f,0x11000662e083f,0x11500672f083f,0x11a006830083f,0x125007430093f,0x129007631093f,0x12e007732093f,0x132007833093f,0x13c0084330a3f,0x13b0084340a3e,0x131007834093e,0x13f0085350a3e,0x1430086360a3e,0x1420087370a3d,0x14f0094380b3d,0x1530094390b3d,0x14d0094390b3c,0x15100953a0b3c,0x15600953b0b3c,0x15000953b0b3b,0x15400963c0b3b,0x15c00a13c0c3b,0x15600a13c0c3a,0x15a00a23d0c3a,0x15e00a23e0c3a,0x15900a23e0c39,0x15d00a33f0c39,0x15800a23f0c38,0x15e00ae3f0d38,0x16200af400d38,0x15700a3400c37,0x15d00ae400d37,0x15b00af410d36,0x15a00af420d35,0x15500af420d34,0x15e00bb430e34,0x15800ba430e33,0x15c00bb440e33,0x15700bb440e32,0x15200bb440e31,0x15500bb450e31,0x15000bb450e30,0x14b00bb450e2f,0x15300c6460f2f,0x14e00c6460f2e,0x14900c6460f2d,0x14700c6470f2c,0x14200c6470f2b,0x14600d047102b,0x14000d047102a,0x13d00c6470f2a,0x13f00d1481029,0x13a00d0481028,0x13500d0481027,0x12f00cf481026,0x12a00cf481025,0x12d00d8481125,0x12c00d8491124,0x12700d8491123]
  | 45 => #[0x12200d7491122,0x11d00d6491121,0x11700d5491120,0x11200d449111f,0x10f00d949121e,0x10a00d749121d,0x10500d549121c,0xfa00d048121b,0xf500ce48121a,0xf000cb481219,0xf200cf481319,0xec00cd481318,0xe600c7481217,0xe700ca481317,0xe200c7481316,0xdd00c4481315,0xd700bf471315,0xd200bc471314,0xcd00b9471313,0xc800b6471312,0xc900b7471412,0xbd00ae461411,0xb700aa461410,0xb200a646140f,0xad00a346140e,0xa0009745140d,0x9b009445140c,0x96009045140b,0x88008344140a,0x89008444150a,0x380038411502,0x3c1704,0x3b1705,0x391708,0x38170a,0x37180b,0x35180e,0x34180f,0x321812,0x311913,0x301914,0x2f1916,0x2d1917,0x2d1918,0x2c1919,0x2c191a,0x2b1a1a,0x2b1a1b,0x291a1c,0x291a1d,0x281a1e,0x271a1f,0x261a20,0x261a21,0x251b21,0x251b22,0x241b23,0x231b24,0x221b25,0x11f00d111233f,0x12500d512233f,0x11f00d213233e,0x12300d713243e,0x12900dc14243e]
  | 46 => #[0x12300d915243d,0x12900de16243d,0x11e00d616243c,0x12200da16253c,0x12700df17253c,0x12300db17243c,0x12c00e418253c,0x12200dc18253b,0x12700e119253b,0x12200de1a253a,0x11d00db1b2539,0x12200e01c2539,0x12600e41c2639,0x11b00dd1c2638,0x12100e11d2638,0x11600da1d2637,0x11c00df1e2637,0x12100e41f2637,0x11700dc1f2636,0x11c00e1202636,0x11200d9202635,0x11800de212635,0x11000da212734,0x11600df222734,0x11100dd232733,0x10d00da242732,0x10300d2242731,0x10900d8252731,0x10400d5262730,0xfa00cd26272f,0x10200d627282f,0x10800db28282f,0xfc00d028272e,0xfe00d328282e,0xfa00d129282d,0xf600cf2a282c,0xf200cc2b282b,0xef00ca2c282a,0xe400c22c2829,0xeb00c82d2829,0xe100c02d2828,0xea00c92e2928,0xdf00c02e2927,0xdc00be2f2926,0xd200b62f2925,0xd900bc302925,0xcf00b4302924,0xd600bb312924,0xcc00b2312923,0xc900b0322922,0xbe00a7322921,0xc600af332921,0xbd00a8332a20,0xc500af342a20,0xb900a534291f,0xbb00a7342a1f,0xb900a5352a1e,0xae009c352a1d,0xa40093352a1c,0xac009b362a1c,0xa20092362a1b,0xa00092372a1a,0x960088372a19,0x950088382a18]
  | 47 => #[0x8a007e382a17,0x8b007f382b17,0x950089392b17,0x8a007f392b16,0x7f0075392b15,0x8a00803a2b15,0x7f00763a2b14,0x74006b3a2b13,0x75006d3b2b12,0x6900623b2b11,0x6b00653c2b10,0x60005a3c2b0f,0x53004e3c2b0e,0x5700533d2b0d,0x5800543d2c0d,0x4b00473d2c0c,0x3d003a3d2c0b,0x3700353e2c09,0x1400143f2c05,0x3f2c04,0x3f2d03,0x3f2d04,0x1500143f2d05,0x2800273f2d06,0x3700353f2d07,0x3700353f2e07,0x4300413f2e08,0x4600443e2e0a,0x53004f3e2e0b,0x5e005a3e2e0c,0x6900643e2e0d,0x73006e3e2e0e,0x6500603d2e0e,0x70006b3d2e0f,0x7b00743d2e10,0x85007e3d2e11,0x83007c3c2e12,0x84007d3c2f12,0x8e00863c2f13,0x98008f3c2f14,0x98008f3b2f15,0xa200983b2f16,0xac00a03b2f17,0xa300983a2f17,0xad00a03a2f18,0xb600a93a2f19,0xae00a1392f19,0xb800aa392f1a,0xb900aa382f1b,0xc300b3382f1c,0xc400b438301c,0xce00bd38301d,0xd000be37301e,0xd900c637301f,0xd200bf36301f,0xdc00c8363020,0xdf00c9353021,0xe800d2353022,0xe200cb343022,0xeb00d3343023,0xee00d5333024,0xf800dd333025,0xf200d7323025,0xfd00e1323126]
  | 48 => #[0x10000e4313127,0xff00e2313027,0x10a00eb313128,0x10400e6303128,0x10e00ee303129,0x10800e82f3129,0x11100f02f312a,0x11500f32e312b,0x11900f52d312c,0x11e00f82c312d,0x12701002c312e,0x12200fb2b312e,0x12c01032b312f,0x12600fe2a312f,0x12801002a322f,0x12d0103293230,0x136010b293231,0x1310106283231,0x13b010d283232,0x1360109273232,0x1400110273233,0x13b010c263233,0x140010f253234,0x1450112243235,0x140010e233235,0x14a0115233236,0x1470114223336,0x151011b223337,0x14a0114213237,0x14c0117213337,0x156011e213338,0x152011a203338,0x157011e1f3339,0x15201191e3339,0x15c01211e333a,0x158011d1d333a,0x15d01201c333b,0x159011c1b333b,0x16301241b333c,0x16101231a343c,0x15e01201a333c,0x15c011e19343c,0x167012619343d,0x162012218343d,0x168012617343e,0x163012216343e,0x15f011e15343e,0x169012615343f,0x165012114343f,0x15e011c12353f,0x15a011811353f,0x14e011011353e,0x14c010e10363e,0x141010510363d,0x146010a11363d,0x13a010111363c,0x10000b313913,0xa0007323912,0x35390d,0x400040413a03,0x5e005d423a05,0x770076433a07,0x8e008c443a09,0x9e009b453b0a]
  | 49 => #[0xa400a1453b0b,0xb800b5463b0d,0xbf00bb463b0e,0xcc00c7473b0f,0xd300cd473b10,0xd900d3473b11,0xdf00d9483b11,0xe600df483b12,0xec00e5483b13,0xf800f0493b14,0xff00f6493b15,0x10500fb493b16,0x10c0101493b17,0x117010c4a3b18,0x11e01114a3b19,0x12501174a3b1a,0x12b011d4a3b1b,0x13601274b3b1c,0x13d012c4b3b1d,0x14401324b3b1e,0x14b01384b3b1f,0x151013d4b3b20,0x15801434b3b21,0x15f01484b3b22,0x166014e4b3b23,0x16d01534b3b24,0x17401594b3b25,0x17b015e4b3b26,0x18201644b3b27,0x18901694b3b28,0x190016e4b3b29,0x19801754b3c2a,0x19f017a4b3c2b,0x19e01794b3b2b,0x19a01764a3b2b,0x1a3017d4a3c2c,0x1aa01824a3c2d,0x1a901804a3b2d,0x1b101874a3c2e,0x1b8018c4a3c2f,0x1b50189493c2f,0x1bc018f493c30,0x1c40194493c31,0x1c80196483c32,0x1cf019b483c33,0x1d4019e473c34,0x1db01a3473c35,0x1d801a0463c35,0x1e001a5463c36,0x1e401a8453c37,0x1ec01ad453c38,0x1e901aa443c38,0x1ee01ad433c39,0x1f301af423c3a,0x1f001ad413c3a,0x1f801b2413c3b,0x1f501af403c3b,0x1fd01b4403c3c,0x1fa01b13f3c3c,0x1f601af3e3c3c,0x1fe01b43e3c3d,0x1fb01b13d3c3d,0x20001b33c3c3e,0x1fd01b13b3c3e]
  | 50 => #[0x1fa01ae3a3c3e,0x1f201a6353c3f,0x1ef01a3343c3f,0x1ec01a0333c3f,0x1e8019d323c3f,0x1e5019b313c3f,0x1e20198303c3f,0x1d90192303c3e,0x1d6018f2f3c3e,0x1d2018c2e3c3e,0x1ca01862e3c3d,0x1c601832d3c3d,0x1c301802c3c3d,0x1b601762b3c3c,0x1a9016d2a3c3b,0x1a60169293c3b,0x19d0163293c3a,0x193015c293c39,0x18f0158283c39,0x1860151283c38,0x17d014a283c37,0x1780146273c37,0x16f013f273c36,0x1650137273c35,0x15c012f273c34,0x14d0123263c33,0x143011b263c32,0x1390113263c31,0x12f010a263c30,0x1240101263c2f,0x11a00f8263c2e,0x10f00ef263c2d,0x11500f5273c2d,0x10a00eb273c2c,0xff00e2273c2b,0xf300d8273c2a,0xe800ce273c29,0xdc00c3273c28,0xe300ca283c28,0xd700bf283c27,0xca00b4283c26,0xbd00a8283c25,0xb800a4293c24,0xab0098293c23,0x9c008a293c22,0xa600942a3c22,0x9700862a3c21,0x8700782a3c20,0x8200732b3c1f,0x7000622b3c1e,0x6b005e2c3c1d,0x56004a2c3c1c,0x5000452d3c1b,0x42002f2d3c1a,0x3e002c2e3c19,0x3a00292e3c18,0x3600262f3c17,0x310023303c16,0x2d0020303c15,0x28001c313c14,0x230018313c13,0x1c0014313b13,0x1d0015323c12,0x170010323c11]
  | 51 => #[0x383b08,0x3a3b05,0x770076443b05,0xe400df4b3b0f,0xf600ef4c3b11,0x10100fa4d3b12,0x10b01034e3a13,0x126011c503a16,0x1890170573a22,0x1a30185593a25,0x1bb01985b3a28,0x1c4019d5c3929,0x1cb01a35c3a2a,0x1d301a85d392b,0x1d901ac5d392c,0x1e201b35e392d,0x1e901b75e392e,0x1f201bd5f392f,0x1f801c15f3930,0x1fb01c3603930,0x20101c7603931,0x20801cb603932,0x20a01cd613932,0x21101d1613933,0x21701d4613934,0x21d01d7613935,0x22001d9623935,0x22601dd623936,0x22d01e0623937,0x22c01dd623837,0x23301e3623938,0x23201e0623838,0x23801e3623839,0x23f01e662383a,0x24601e962383b,0x24c01ec62383c,0x24a01ea61383c,0x25001ed61383d,0x25701f061383e,0x25301eb60373e,0x25501ee60383e,0x25101e95f373e,0x25301e95d373f,0x25101e75c373f,0x24e01e65b373f,0x24c01e45a373f,0x24a01e15a363f,0x24801df59363f,0x24101dc59363e,0x23f01db58363e,0x23c01d957363e,0x23a01d756363e,0x23301d456363d,0x23101d355363d,0x22e01d154363d,0x22501cc53363c,0x22201ca52363c,0x21b01c652363b,0x21701c151353b,0x21501c050353b,0x20e01bc50353a,0x20b01ba4f353a,0x20401b64f3539,0x20201b44e3539]
  | 52 => #[0x1f801ae4d3538,0x1f501ac4c3538,0x1ee01a84c3537,0x1e401a14b3536,0x1e1019f4a3536,0x1da019b4a3535,0x1d901984a3435,0x1d00194493534,0x1cf0191493434,0x1cc018f483434,0x1c5018a483433,0x1ba0183473432,0x1b0017b463431,0x1a90177463430,0x1a60174453430,0x19e016f45342f,0x194016744342e,0x18d016244342d,0x189015e43342d,0x188015c43332d,0x182015943342c,0x17e015642342c,0x176014e42332b,0x16e014942332a,0x1630140413329,0x15c013a413328,0x1500131403327,0x149012b403326,0x13c01203f3325,0x135011a3f3324,0x12d01143f3323,0x125010e3f3322,0x11f01073e3222,0x11801023e3321,0x10f00fa3e3220,0x10800f43e321f,0xfa00e73d321e,0xf100e03d321d,0xe900d93d321c,0xe100d23d321b,0xd900cb3d321a,0xc900bc3c3219,0xc000b43c3218,0xae00a33c3216,0xad00a23c3116,0xa3009a3c3115,0x9a00913c3114,0x9000883c3113,0x86007f3c3112,0x7b00753c3111,0x70006a3c3110,0x64005f3c310f,0x5800533c310e,0x4900463c310d,0x3900363c310c,0x2300203c310b,0x40003d3d300b,0x2f002d3d310a,0x3d3006,0x3e3002,0x3f003f412b03,0x460045412b04,0x690067422b07,0x880085432b0a]
  | 53 => #[0x8e008b432b0b,0x970093442a0b,0x9d0099442a0c,0xa4009f442a0d,0xb200ac452a0e,0xb800b2452a0f,0xc500be462a10,0xcb00c4462a11,0xd200c9462a12,0xd800cf472a12,0xde00d4472a13,0xde00d4472913,0xea00df482a14,0xf000e4482a15,0xfb00ee492916,0x10100f3492917,0x10c00fd4a2918,0x11201014a2919,0x11701064b2919,0x11d010b4b291a,0x12801144c291b,0x12e01184c291c,0x13801214d291d,0x13d01244d281e,0x14101284e281e,0x147012c4e281f,0x15101344f2820,0x15b013c502821,0x1610140502822,0x1650143512822,0x16a0147512823,0x174014e522824,0x173014c522724,0x17d0155532825,0x1830159532826,0x1860159542726,0x18b015d542727,0x18f0160552727,0x1950163552728,0x19e0169562729,0x1a7016e57272a,0x1ad017157272b,0x1b0017458272b,0x1b5017658272c,0x1b9017959272c,0x1be017b59272d,0x1bd017859262d,0x1c0017a5a262d,0x1c6017d5a262e,0x1c9017f5b262e,0x1ce01815b262f,0x1d701855c2630,0x1da01865d2630,0x1df01885d2631,0x1e8018c5e2632,0x1e601875e2532,0x1ef018a5f2533,0x1f7018c602534,0x1ff018f612535,0x2070191622536,0x20e018c632437,0x2100192632537,0x2150193632538,0x216018d642438]
  | 54 => #[0x21e018e652439,0x226018f66243a,0x22d019067243b,0x233018968233c,0x235018969233c,0x23d01896a233d,0x24201816b223e,0x24901826c223f,0x2290166691e3c,0x2210162681e3b,0x21a0160671e3a,0x2150160671e39,0x2100159661d39,0x2080157651d38,0x2030157651d37,0x2010157641d37,0x1fc0157641d36,0x1f40157631d35,0x1f2014e631c35,0x1ef014e621c35,0x1ea014e621c34,0x1e2014e611c33,0x1da014d601c32,0x1d2014d5f1c31,0x1c801445e1b30,0x1c001435d1b2f,0x1bb01435d1b2e,0x1b801435c1b2e,0x1b301435c1b2d,0x1b001425b1b2d,0x1ab01415b1b2c,0x1a801415a1b2c,0x1a301405a1b2b,0x1a101395a1a2b,0x1990137591a2a,0x1900136581a29,0x1880134571a28,0x1800131561a27,0x17a0130561a26,0x177012e551a26,0x172012d551a25,0x1670124541924,0x15f0121531923,0x15a011f531922,0x156011d521922,0x151011b521921,0x1480116511920,0x13e011150191f,0x135010b4f191e,0x13401084f181e,0x12f01064f181d,0x12501004e181c,0x12000fd4e181b,0x11c00f94d181b,0x11600f74d181a,0x10c00f04c1819,0x10200e84b1818,0xfd00e54b1817,0xf300dd4a1816,0xf200db4a1716,0xed00d84a1715,0xe700d3491715,0xe200cf491714,0xd700c6481713]
  | 55 => #[0xd200c2481712,0xc600b9471711,0xc500b7471611,0xc100b5471710,0xb500aa46170f,0xb400a946160f,0xa7009e45160e,0xa2009945160d,0x8f008944160b,0x7a0076431609,0x480047411505,0x3f1401,0x3e1404,0x3d1306,0x3d1307,0x3c1309,0x3c130a,0x3c130b,0x3c120b,0x3b130c,0x3b130d,0x3b120d,0x3b120e,0x1e00163b120f,0x3400293b1210,0x28001d3a1211,0x3b002f3a1212,0x4a003c3a1213,0x4700393a1113,0x5400443a1114,0x60004e3a1115,0x6b00573a1116,0x75005f3a1117,0x7e00663a1118,0x87006d3a1119,0x9000743a111a,0x9600763a101b,0x9e007c3a101c,0xa600813a101d,0xaf00893b101d,0xb6008d3b101e,0xbd00923b101f,0xc100913b0f20,0xc500963b1020,0xcc009a3b1021,0xcf00983b0f22,0xd6009c3b0f23,0xdd00a13c0f23,0xe400a43c0f24,0xea00a63c0f25,0xf000a93c0f26,0xf700ad3d0f26,0xf300a53d0e26,0xf900a73d0e27,0xff00a93d0e28,0x10b00ae3e0e29,0x11100af3e0e2a,0x11700b03e0e2b,0x11c00b23f0e2b,0x12200b33f0e2c,0x12300aa3f0d2d,0x12800ab400d2d,0x12d00ac400d2e,0x13100ad410d2e]
  | 56 => #[0x13700ad410d2f,0x13c00ae410d30,0x13b00a3420c30,0x14500ae420d31,0x14900a3430c32,0x14e00a3430c33,0x15200a4440c33,0x15700a4440c34,0x15f00a4450c35,0x15d0097460b35,0x1610097460b36,0x1650097470b36,0x1690097470b37,0x16c009e480b37,0x171009e480b38,0x17400a8490b38,0x17800a8490b39,0x17b00b14a0b39,0x17400b14a0a39,0x17b00b94b0a3a,0x18200c24c0a3b,0x18500ca4d0a3b,0x17c00ca4d093b,0x18b00d14e0a3c,0x18300d14e093c,0x18500d94f093c,0x18900d94f093d,0x18b00e050093d,0x18e00e751093d,0x18300e751083d,0x18900ed52083e,0x18b00f453083e,0x18d00fa54083e,0x18100fa54073e,0x19000fa54083f,0x192010055083f,0x185010055073f,0x187010656073f,0x189010c57073f,0x18b011258073f,0x17b011258063f,0x17d011859063f,0x17e011d5a063f,0x18001235b063f,0x16a01235b053f,0x16a01285c053e,0x16b012d5d053e,0x14e012d5d043e,0x14e012d5d043d,0x14e01325e043d,0x14e01325e043c,0x14e01385f043c,0x13801385f033b,0x13801385f033a,0x13801385f0239,0x13801385f0339,0x13801385f0238,0x13d013d600238,0x13801385f0237,0x13801385f0236,0x13801385f0135,0x13801385f0134,0x13801385f0133,0x13801385f0032]
  | 57 => #[0x13801385f0132,0x13201325e0132,0x13201325e0031,0x13201325e0030,0x13201325e002f,0x12d012d5d002f,0x12d012d5d002e,0x12d012d5d002d,0x12801285c002c,0x12801285c002b,0x12301235b002a,0x12301235b0029,0x11d011d5a0028,0x11d011d5a0027,0x11d011d5a0026,0x1180118590026,0x1180118590025,0x1120112580024,0x1120112580023,0x10c010c570022,0x10c010c570021,0x1060106560020,0x100010055001f,0x100010055001e,0xf400f453001b,0xe700e7510018,0xe000e0500017,0xe000e0500016,0xd900d94f0015,0x310313,0x2f0415,0x2e0417,0x2d0418,0x2d0419,0x2c041a,0x2b041b,0x2b041c,0x2a051d,0x2a051e,0x29051f,0x290520,0x280521,0x280622,0x270623,0x270624,0x260625,0x260626,0x260627,0x250627,0x250628,0x250728,0x250729,0x24072a,0x24072b,0x24072c,0x24082d,0x23072e,0x23082e,0x23082f,0x230830,0x150002230831,0x530019230932,0x640022230933,0x720029230934]
  | 58 => #[0x7f0030230935,0x8d003b230a35,0x990041230a36,0x8b0036230936,0xa30046230a37,0xac004c240a37,0xb60050240a38,0xbf0054240a39,0xca005f240b39,0xd90066250b3a,0xe1006a250b3b,0xe8006d260b3b,0xf00070260b3c,0xf9007a260c3c,0xfe007d270c3c,0x1060080270c3d,0x10b0083280c3d,0x1200092290d3e,0x1180088290c3e,0x12500942a0d3e,0x12a00972b0d3e,0x13100982b0d3f,0x135009a2c0d3f,0x13d00a42c0e3f,0x14100a62d0e3f,0x14600a82e0e3f,0x14a00aa2f0e3f,0x14e00ac300e3f,0x15500b6300f3f,0x15900b8310f3f,0x15d00b9320f3f,0x16100bb330f3f,0x16800c533103f,0x16500c534103e,0x15f00bb340f3e,0x16900c735103e,0x16d00c836103e,0x16b00c837103d,0x17500d338113d,0x17900d539113d,0x17300d439113c,0x17600d53a113c,0x17a00d63b113c,0x17400d63b113b,0x17800d73c113b,0x17d00e03c123b,0x17700e03c123a,0x17b00e13d123a,0x17f00e23e123a,0x17900e13e1239,0x17d00e33f1239,0x17700e23f1238,0x17b00eb3f1338,0x17f00ec401338,0x17500e3401237,0x17900ec401337,0x17700ec411336,0x17500ec421335,0x16f00ec421334,0x17600f6431434,0x17000f5431433,0x17400f6441433,0x16e00f5441432,0x16800f4441431]
  | 59 => #[0x16c00f6451431,0x16600f5451430,0x16100f445142f,0x16700fd46152f,0x16100fc46152e,0x15c00fb46152d,0x15a00fb47152c,0x15400fa47152b,0x14e00f947152a,0x14f0100481629,0x14900fe481628,0x14400fc481627,0x13e00fa481626,0x13800f8481625,0x13a00fd481725,0x13900fe491724,0x13100f7491623,0x13300fc491723,0x12e00f9491722,0x12800f7491721,0x12300f4491720,0x11d00f149171f,0x11900f249181e,0x11300ef49181d,0x10e00ec49181c,0x10300e448181b,0xfe00e148181a,0xf800dd481819,0xf300da481818,0xed00d6481817,0xee00d8481917,0xe900d4481916,0xe300d1481915,0xdd00cb471915,0xd800c7471914,0xd200c3471913,0xcd00bf471912,0xc100b5461911,0xbb00b0461910,0xb600ac46190f,0xb700ad461a0f,0xb100a9461a0e,0xa4009d451a0d,0x9f0098451a0c,0x990094451a0b,0x8b0087441a0a,0x860082441a09,0x380038411b02,0x3b1c05,0x391d08,0x371d0b,0x351d0e,0x341d0f,0x311e13,0x301e14,0x2f1e16,0x2e1e17,0x2d1f17,0x2d1f18,0x2c1f19,0x2b1f1a,0x2b1f1b,0x291f1c,0x291f1d]
  | 60 => #[0x281f1e,0x281f1f,0x27201f,0x262020,0x252021,0x252022,0x242023,0x232024,0x222025,0x12f00e311273f,0x13200e811283f,0x13800ec12283f,0x13200e913283e,0x13700ee14283e,0x13a00f214293e,0x13500ee15293d,0x13a00f316293d,0x12f00eb16293c,0x13400f017293c,0x13900f418293c,0x13200f0182a3b,0x13400f119293b,0x13700f5192a3b,0x13200f21a2a3a,0x12c00ef1b2a39,0x13200f31c2a39,0x12700eb1c2a38,0x12c00f01d2a38,0x12200e81d2a37,0x12a00f11e2b37,0x12f00f51f2b37,0x12500ee1f2b36,0x12a00f2202b36,0x12000eb202b35,0x12500ef212b35,0x11b00e8212b34,0x12000ed222b34,0x11c00ea232b33,0x11700e7242b32,0x10d00df242b31,0x11500e7252c31,0x11000e4262c30,0x10600dc262c2f,0x10c00e1272c2f,0x11100e7282c2f,0x10700df282c2e,0x10300dc292c2d,0xff00d92a2c2c,0xfb00d72b2c2b,0xf700d42c2c2a,0xf900d72c2d2a,0xee00ce2c2d29,0xf500d42d2d29,0xeb00cc2d2d28,0xf100d22e2d28,0xe700c92e2d27,0xe300c72f2d26,0xd900be2f2d25,0xe000c5302d25,0xd600bc302d24,0xdd00c3312d24,0xd200ba312d23,0xcf00b8322d22,0xc500af322d21]
  | 61 => #[0xce00b8332e21,0xc400af332e20,0xcb00b7342e20,0xc100ae342e1f,0xbe00ac352e1e,0xb400a3352e1d,0xa90099352e1c,0xb200a2362e1c,0xa70098362e1b,0xa50097372e1a,0x9b008e372e19,0x99008d382e18,0x8e0083382e17,0x8f0084382f17,0x99008e392f17,0x8f0084392f16,0x83007a392f15,0x8e00853a2f15,0x83007b3a2f14,0x7800703a2f13,0x7800713b2f12,0x6d00663b2f11,0x6f00693c2f10,0x63005d3c2f0f,0x5600513c2f0e,0x5a00563d2f0d,0x5b00573d300d,0x4e004b3d300c,0x1700163f3005,0x3f3004,0x3f3102,0x3f3103,0x3f3104,0x1700163f3105,0x2a00293f3106,0x3800373f3107,0x4400433f3108,0x4900463e320a,0x5500523e320b,0x60005d3e320c,0x6b00673e320d,0x7500713e320e,0x6800633d320e,0x73006e3d320f,0x7d00773d3210,0x8700813d3211,0x87007f3c3212,0x9100893c3213,0x9b00923c3214,0x9b00923b3215,0x9c00933b3315,0xa6009c3b3316,0xae00a43b3217,0xa7009c3a3317,0xb100a53a3318,0xba00ae3a3319,0xb200a6393319,0xbc00ae39331a,0xbe00b038331b,0xc800b838331c,0xd100c138331d,0xd400c237331e,0xdd00cb37331f,0xd600c436331f]
  | 62 => #[0xe000cc363320,0xe300ce353321,0xed00d8353422,0xe700d2343422,0xef00d8343323,0xf100da343423,0xf400dc333424,0xfe00e4333425,0xf700de323425,0x10100e7323426,0x10500e9313427,0x10e00f1313428,0x10900ec303428,0x11200f4303429,0x10d00ee2f3429,0x11600f62f342a,0x11a00f92e342b,0x11e00fc2d342c,0x12000fe2d352c,0x12401012c352d,0x12300ff2c342d,0x12e01092c352e,0x12901042b352e,0x133010c2b352f,0x12d01072a352f,0x132010a293530,0x13c0112293531,0x137010d283531,0x1410115283532,0x13c0110273532,0x1460118273533,0x1410113263533,0x1460117253534,0x14b011a243535,0x1460115233535,0x150011d233536,0x1520120233636,0x14d011b223636,0x1570123223637,0x153011f213637,0x15d0127213638,0x1580122203638,0x15d01261f3639,0x15901221e3639,0x16301291e363a,0x15e01251d363a,0x16401291c363b,0x16001251b363b,0x16a012d1b363c,0x16501291a363c,0x163012719373c,0x16e012f19373d,0x169012b18373d,0x16f012f17373e,0x16b012b16373e,0x166012715373e,0x16c012b14373f,0x168012713373f,0x166012612383f,0x163012312373f,0x161012211383f,0x156011911383e,0x151011510383e,0x146010b10383d]
  | 63 => #[0x14b011011383d,0x142010a11393c,0x13f010711383c,0x170010323b12,0x40003343b0f,0x400040413c03,0x5e005e423c05,0x710070433b06,0x780076433c07,0x8f008d443c09,0xa400a1453c0b,0xb900b5463c0d,0xbf00bb463c0e,0xcc00c8473c0f,0xd300cd473c10,0xda00d3473c11,0xe000d9483c11,0xe600df483c12,0xed00e5483c13,0xf900f0493c14,0xff00f6493c15,0x10600fc493c16,0x10c0102493c17,0x118010c4a3c18,0x11f01124a3c19,0x12501184a3c1a,0x12c011e4a3c1b,0x13701284b3c1c,0x13e012d4b3c1d,0x14501334b3c1e,0x14b01384b3c1f,0x152013e4b3c20,0x15901444b3c21,0x16001494b3c22,0x167014f4b3c23,0x16e01544b3c24,0x175015a4b3c25,0x17c015f4b3c26,0x18301654b3c27,0x18a016a4b3c28,0x19101704b3c29,0x19b01774a3c2b,0x1640135273b35,0x15a012d273b34,0x14b0121263b33,0x1410119263b32,0x1370111263b31,0x12d0108263b30,0x12300ff263b2f,0x11800f6263b2e,0x10d00ed263b2d,0x11300f3273b2d,0x10800e9273b2c,0xfd00e0273b2b,0xf200d6273b2a,0xe600cc273b29,0xda00c1273b28,0xe100c8283b28,0xd500bd283b27,0xc900b2283b26,0xbc00a6283b25,0xb700a2293b24,0xa90096293b23,0x9a0089293b22]
  | 64 => #[0xa400922a3b22,0x9500842a3b21,0x8500762a3b20,0x8000712b3b1f,0x6e00602b3b1e,0x69005c2c3b1d,0x5400472c3b1c,0x4e00422d3b1b,0x3c002a2d3b1a,0x3800282e3b19,0x3400252e3b18,0x2e00202e3a18,0x3000222f3b17,0x25001a303a16,0x200017303a15,0x1b0013313a14,0x16000f313a13,0x11000b323a12,0xb0007323a11,0x383a08,0x3a3a05,0x770076443905,0xe400df4b390f,0x10000f94d3912,0x10b01034e3913,0x125011a503816,0x188016e573822,0x1a10182593825,0x1ba01955b3828,0x1c8019e5c372a,0x1d101a55d372b,0x1d701a95d372c,0x1e001af5e372d,0x1e701b35e372e,0x1f001b95f372f,0x1f601bd5f3730,0x1f901bf603730,0x1ff01c3603731,0x20501c6603732,0x20801c8613732,0x20e01cc613733,0x21501cf613734,0x21301cd613634,0x21a01d0613635,0x21c01d2623635,0x22201d5623636,0x22901d8623637,0x22f01db623638,0x23601dd623639,0x23c01e062363a,0x24301e362363b,0x24101df62353b,0x24701e262353c,0x24501e061353c,0x24c01e361353d,0x25201e561353e,0x25001e460353e,0x24d01e25f353e,0x25401e45f353f,0x25201e35e353f,0x24b01dc5c343f,0x24901db5b343f,0x24701da5a343f,0x24501d65a333f]
  | 65 => #[0x24401d859343f,0x23c01d259333e,0x23a01d058333e,0x23701cf57333e,0x23501cd56333e,0x22e01ca56333d,0x22c01c955333d,0x22901c754333d,0x22001c253333c,0x21e01bf53323c,0x21d01c052333c,0x21501ba52323b,0x21201b851323b,0x21001b650323b,0x20901b350323a,0x20601b14f323a,0x1ff01ad4f3239,0x1fd01ab4e3239,0x1f301a64d3238,0x1f001a34c3238,0x1e901a04c3237,0x1de01974b3136,0x1db01944a3136,0x1d401904a3135,0x1ca018a493134,0x1c70187483134,0x1c00183483133,0x1b6017c473132,0x1ac0175463131,0x1a50170463130,0x1a3016e463030,0x1a1016d453130,0x19a016845312f,0x199016645302f,0x18e015e44302e,0x187015944302d,0x184015643302d,0x17d015143302c,0x179014e42302c,0x172014942302b,0x16a014342302a,0x15f013b413029,0x1580135413028,0x14d012c403027,0x1440124402f26,0x138011a3f2f25,0x13001143f2f24,0x129010e3f2f23,0x12101083f2f22,0x11c01033e2f22,0x11400fd3e2f21,0x10c00f63e2f20,0x10400f03e2f1f,0xf700e33d2f1e,0xee00db3d2e1d,0xe500d43d2e1c,0xdd00cd3d2e1b,0xd500c63d2e1a,0xc500b73c2e19,0xbc00b03c2e18,0xb300a83c2e17,0xaa009f3c2e16,0xa100973c2e15,0x97008e3c2e14]
  | 66 => #[0x8e00853c2e13,0x8d00843c2d13,0x83007b3c2d12,0x7800713c2d11,0x6d00673c2d10,0x61005c3c2d0f,0x5400503c2d0e,0x4600423c2d0d,0x3500323c2d0c,0x1d001a3c2d0b,0x3e003a3d2d0b,0x2c00293d2d0a,0xf000d3d2d09,0x3d2c06,0x3e2c02]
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
  k < 4239 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 15, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4239) : validPacked i := by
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
def localPhase0 : Phase := ⟨146,73,1408,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1900180018001700170016001500140013001200110010000f000e000d000c,0x240024002300230022002100210020001f001f001e001e001d001c001b001a,0x300030002f002e002d002c002c002c002b002a002900280028002700260025,0x3a003a00390039003800370037003600360035003500340033003300320031,0x4700460045004400430043004200410040003f003f003e003d003c003b003b,0x4f004e004d004d004d004c004c004c004b004b004b004a0049004900480047,0x5700570056005400540055005400530052005200520051005100500050004f,0x5a005a005a005a005a005a0059005900590058005800580058005800570057,0x5d005d005c005c005c005c005c005c005c005c005b005b005b005b005a005a,0x6200620062006100600060006000600060005f005f005e005d005f005e005d,0x6b006a00690068006700670067006600650065006500640064006400630062,0x7400730073007200710070006f006e006e006e006e006d006d006c006c006c,0x80007f007f007e007d007c007c007b007b007a007900780077007700760075,0x8b008b008a0089008800880087008600860085008500840084008300820081,0x980097009700960095009400930092009100900090008f008f008e008d008c,0xa500a400a300a300a200a100a100a0009f009e009d009c009c009b009a0099,0xb100b100b000af00af00ae00ad00ac00ab00aa00aa00a900a800a800a700a6,0xbd00bc00bb00bb00ba00b900b800b700b600b500b500b500b400b300b300b2,0xca00c900c900c800c700c600c500c500c400c300c200c100c000bf00be00bd,0xd800d700d600d500d400d300d200d100d100d000cf00cf00ce00cd00cc00cb,0xe200e100e100e000e000df00de00dd00dc00dc00db00db00da00d900d900d8,0xec00ec00eb00eb00ea00ea00e900e800e700e700e600e600e500e400e300e3,0xf700f700f600f500f500f400f300f200f200f100f000f000ef00ee00ed00ed,0x1020101010000ff00fe00fe00fe00fd00fd00fc00fb00fb00fb00fa00f900f8,0x10d010d010d010c010b010b010a010901080107010601050105010401030103,0x115011501140113011301120112011201110111011101100110010f010e010e,0x11b011b011b011a011a011a0118011901190118011701170117011601160115,0x122012201210120011f011f011f011f011e011e011e011e011d011d011c011b,0x129012901280128012801280127012601260125012401240124012401230122,0x13001300130012f012f012e012d012d012c012c012c012b012b012b012a0129,0x13a013a013a0139013801380138013701370136013501340134013301320131,0x14601450145014401440143014201410140013f013f013e013d013d013c013b,0x153015201510150014f014e014e014d014c014c014b014a0149014801470146,0x160015f015e015d015c015b015a015901580158015701560156015501550154,0x16d016d016c016b016a01690168016801670166016601650164016301620161,0x1790179017801770176017501750175017401730173017201710170016f016e,0x188018701860185018401830182018201810180017f017e017d017c017b017a,0x1960195019401940193019201910190018f018e018d018d018c018b018a0189,0x1a101a101a001a0019f019e019e019d019c019b019a01990198019701970196,0x1ac01ab01aa01a901a901a801a801a701a601a501a501a401a401a301a301a2,0x1b601b501b401b401b401b301b301b201b201b101b001af01af01ae01ae01ad,0x1be01be01bd01bd01bd01bc01bb01bb01ba01ba01ba01b901b901b701b801b7,0x1c601c601c501c501c401c301c301c301c201c201c101c101c001bf01bf01be,0x1cd01cc01cc01cb01cb01cb01ca01c901c901c801c801c701c701c701c701c6,0x1d501d401d301d201d201d201d201d101d101d101d001cf01cf01ce01ce01cd,0x1dc01dc01dc01db01db01db01da01d901d801d701d701d601d601d601d501d5,0x1e501e401e301e201e201e101e001e001e001df01df01de01de01de01dd01dd,0x1ef01ee01ee01ed01ec01ec01eb01ea01ea01e901e801e701e701e601e501e5,0x1fa01fa01f901f801f701f701f601f501f501f401f401f401f301f201f101f0,0x204020402030203020202020201020001ff01fe01fd01fd01fc01fc01fb01fb,0x20f020f020e020e020d020c020c020b020b020a020a02090208020702060205,0x21b021b021a021a021902180217021602150214021302130212021102110210,0x22902280227022602250225022402230222022102210220021f021e021d021c,0x235023502350234023302330232023102310230022f022e022d022c022b022a,0x24402430242024102400240023f023e023d023c023b023a0239023802370236,0x253025202510250024f024e024d024c024b024a024902490248024702460245,0x2610260025f025e025d025c025b025b025a0259025802570256025502540254,0x26d026c026b026a026902690268026802670267026602660265026402630262,0x27902780277027702760275027402730273027202710270026f026e026e026d,0x28402830283028302820282028102810280027f027e027d027c027b027b027a,0x28e028e028d028c028b028b028b028a02890289028902880287028602850285,0x294029402940294029402930292029102910291029002900290028f028f028e,0x296029602960296029602960296029602960296029502950295029402940294,0x29a029902980297029702970297029702970297029702970297029702960296,0x2a102a0029e029f029f029e029d029d029d029c029c029b029b029a029a029a,0x2ab02ab02aa02a902a902a802a702a602a602a502a402a402a302a202a202a1,0x2b702b702b602b502b402b402b302b202b202b102b002af02ae02ad02ad02ac,0x2c102c002c002bf02bf02be02be02bd02bd02bc02bb02ba02ba02b902b802b8,0x2cc02cb02cb02ca02c902c802c702c702c602c602c502c502c402c302c202c1,0x2d902d802d702d602d502d402d402d302d202d102d102d002cf02ce02cd02cc,0x2e602e502e402e302e202e102e002df02df02de02de02dd02dc02db02db02da,0x2f402f302f202f102f002f002ef02ee02ed02ec02eb02eb02ea02e902e802e7,0x2ff02fe02fd02fc02fb02fa02fa02f902f902f802f702f702f602f502f502f5,0x30c030b030a0309030803070306030503050304030303030302030103010300,0x31803170316031503140314031303130312031103110310030f030f030e030d,0x324032303230322032103200320031f031e031d031d031c031b031b031a0319,0x332033203310330032f032e032d032c032b032b032a03290328032703260325,0x33c033b033b033a033903390339033803380337033703360335033403330333,0x34903490348034703460346034503440343034203410340033f033e033e033d,0x35303530352035203510350034f034e034e034d034c034b034a034a034a0349,0x3590359035a0359035803570357035703560356035603550355035503550354,0x35e035e035e035d035d035d035d035c035c035c035c035c035b035b035b035b,0x3630362036203620362036203620361036003610361036003600360035f035e,0x369036803680368036703670366036603650364036403640363036303630363,0x371037103710370036f036e036e036d036c036c036c036b036b036b036a0369,0x37c037b037b037a037903780378037703770376037503740374037303720372,0x38703860385038403840383038303820382038103810380037f037e037e037d,0x39403930393039203910390038f038e038e038d038d038c038b038a03890388,0x3a203a103a0039f039e039e039d039c039b039a039903980397039703960395,0x3af03ae03ae03ad03ac03ab03ab03aa03a903a903a803a703a603a503a403a3,0x3bb03ba03ba03b903b803b703b603b503b403b403b403b303b303b203b103b0,0x3ca03c903c903c803c703c603c503c403c303c203c103c003bf03be03bd03bc,0x3d403d303d303d203d203d103d003d003cf03ce03ce03cd03cc03cc03cb03cb,0x3df03de03de03dd03dc03db03da03da03d903d803d803d703d703d603d503d5,0x3e803e703e703e603e503e403e403e403e303e203e203e103e103e003e003df,0x3f203f203f103f103f103f003ef03ee03ee03ed03ed03ed03ec03eb03ea03e9,0x3fc03fb03fb03fa03fa03f903f903f803f703f703f603f503f503f403f403f3,0x40504040403040304020402040104010400040003ff03fe03fe03fe03fd03fc,0x40b040b040b040a040904090409040804080407040704070406040604060405,0x41104110411041004100410040f040f040e040e040e040d040d040d040d040c,0x417041704170416041604150415041504140414041404130413041304120412,0x41d041d041d041c041b041b041b041b041a041a041a04190418041804180417,0x4230423042304220422042204220421042104200420041f041e041e041e041e,0x42c042b042b042a042904290429042804280427042704260426042604250424,0x437043604360435043404340433043304320432043104310430042f042e042d,0x4430442044204410440043f043e043e043d043c043b043a043a043904390438,0x44f044e044d044c044b044b044a044904490448044804470446044504440443,0x45d045c045c045b045a04590459045804570456045504540453045204510450,0x46a0469046904680467046704660465046404630462046104600460045f045e,0x4760475047404730472047104710470046f046e046e046d046d046c046b046b,0x48404830483048204810480047f047e047d047c047b047a0479047904780477,0x490048f048e048d048c048b048b048a04890488048804870487048604860485,0x49c049b049a0499049904980498049704960495049404940493049204910491,0x4a504a504a404a404a404a304a304a204a104a004a0049f049e049d049d049c,0x4ac04ad04ac04ab04ab04aa04aa04aa04aa04a904a804a704a704a604a604a6,0x4b504b404b404b304b304b204b204b104b104b004b004b004b004af04af04ae,0x4bb04bb04bb04ba04b804b904b804b704b704b704b704b704b704b604b604b6,0x4bf04bf04bf04bf04be04be04be04be04bd04bd04bd04bd04bd04bd04bc04bb,0x4c604c604c604c504c504c404c404c304c204c204c104c104c004c004c004bf,0x4d004cf04ce04cd04cc04cc04cc04cb04ca04c904c904c904c804c804c704c6,0x4d904d804d704d704d604d604d604d504d404d304d304d204d104d104d104d0,0x4e304e204e204e104e004e004e004df04df04de04dd04dc04da04db04da04d9,0x4f004ef04ee04ee04ed04ec04ec04eb04ea04e904e804e704e604e604e504e4,0x4fc04fb04fa04f904f904f804f704f604f504f504f504f404f304f304f204f1,0x507050605050504050305030502050205010500050004ff04fe04fe04fd04fd,0x513051205110510050f050e050e050d050c050c050b050a050a050905090508,0x51d051d051c051b051a051905180517051705160515051505140513]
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

def localPhase1 : Phase := ⟨146,73,1472,64⟩
def refs1 : Array ℕ := #[0x52a0529052805270526052505250524052305220522052105200520051f051e,0x538053705360535053505340533053205310530052f052e052d052c052b052a,0x5420542054105410540053f053f053e053d053d053c053c053b053a053a0539,0x54e054e054d054c054b054a0549054905480547054605450545054405440543,0x55905590558055805570556055505540554055305530552055105510550054f,0x5650564056405630562056205610560055f055e055d055c055b055a055a055a,0x56d056c056b056b056b056a056a056a05690569056905680567056605650565,0x575057505740573057305730573057205710571057105700570056f056e056d,0x578057805780578057805780577057705770576057605760576057605750575,0x57b057b057a057a057a057a057a057a057a057a057905790579057905780578,0x582058205810580057f057f057f057f057f057d057d057d057e057d057c057b,0x58a058905890588058705870586058505840584058405830583058305830582,0x5930592059205910590058f058f058e058e058e058d058c058c058b058b058b,0x59f059e059d059c059b059a059a059905990598059805970596059605950594,0x5a905a905a805a705a605a605a505a405a405a305a305a205a205a105a105a0,0x5b605b505b505b405b305b205b205b105b005af05ae05ad05ad05ac05ab05aa,0x5c505c405c305c205c105c005bf05be05bd05bc05bb05ba05ba05b905b805b7,0x23102310230022e022e022d05cc022b022a05cb05ca05c905c805c805c705c6,0x5d705d605d505d505d405d305d305d205d105d005d005d005cf05ce05cd0232,0x5e505e405e405e305e205e105e005df05de05dd05dc05db05da05d905d805d7,0x5f105f005ef05ef05ee05ed05ed05ec05ec05eb05ea05ea05e905e805e705e6,0x5fc05fb05fb05fa05fa05f905f805f705f605f505f405f405f305f205f205f1,0x6060606060506050604060406030602060106010600060005ff05fe05fd05fd,0x61106110610060f060f060e060d060c060c060b060a060a0609060806070607,0x61c061b061a0619061806180618061706170616061506150615061406130612,0x6270627062706260625062506240623062206210620061f061f061e061d061d,0x62f062f062f062e062e062d062c062c062b062b062b062a062a062906280628,0x63406340634063306330633063206320632063206310631063106300630062f,0x63b063b063b063a063906390638063806370637063706370636063606350634,0x64206410640064006400640063f063f063f063e063d063d063d063d063c063b,0x648064806480647064706470646064606450645064506440644064406430642,0x651065106510650064f064f064f064e064e064d064d064c064c064b064a0649,0x65b065a065a0659065906580658065706560655065506540653065306530652,0x6670667066606650664066306630662066106610660065f065e065d065c065b,0x673067206710670066f066e066e066d066c066c066b066a066a066906690668,0x16d016d016c016b016a01690168016801670166016606760675016301630674,0x6790679017806780677017501750175017401730173017201710170016f016e,0x688068706860685068406830682068206810680067f067e067d067c067b067a,0x6960695069406940693069206910690068f068e068d068d068c068b068a0689,0x6a106a106a006a0069f069e069e069d069c069b069a06990698069706970696,0x6ac06ab06ab06aa06aa06a906a806a706a606a506a506a406a406a306a306a2,0x6b506b506b406b406b406b306b306b206b206b106b006af06af06ae06ae06ad,0x6bd06bd06bc06bc06bc06ba06bb06ba06b906b806b806b706b706b606b606b6,0x6c506c506c406c406c306c206c206c206c106c106c106c106c006bf06be06bd,0x6cc06cb06cb06ca06ca06ca06c906c806c806c706c706c606c606c606c606c5,0x6d406d306d206d106d106d106d106d006d006d006cf06cf06cf06ce06cd06cc,0x6db06db06db06da06da06da06d906d806d706d606d606d506d506d506d406d4,0x6e406e306e206e106e106e006df06df06df06de06de06dd06dd06dd06dc06dc,0x6ee06ed06ed06ec06eb06eb06ea06e906e906e806e706e606e606e506e406e4,0x6f906f906f806f706f606f606f506f406f406f306f306f306f206f106f006ef,0x70107010700070006ff06ff06fe06fe06fd06fd06fc06fc06fb06fb06fa06fa,0x70c070c070b070b070a07090709070807080707070607050704070307030702,0x71707170716071607150714071307120711071107100710070f070e070e070d,0x724072307230722072107210720071f071e071d071c071b071a071907190718,0x72e072e072d072c072b072b072a0729072900b0072800af00ae072707260725,0x73d073c073b073a07390739073807370736073507340733073207310730072f,0x74c074b074a07490748074707460745074407430742074207410740073f073e,0x75a07590758075707560755075407540753075207510750074f074e074d074d,0x766076507640763076207620761076107600760075f075f075e075d075c075b,0x7710770076f076f076e076d076d076c076c076b076a07690768076707670766,0x77d077c077b077b077a077a0779077907780777077707760775077407730772,0x78707870786078507840783078307820781078107810780077f077e077e077e,0x78d078d078d078d078d078c078b078a078a078a078907890789078807880787,0x78f078f078f078f078f078f078f078f078f078f078e078e078e078d078d078d,0x792079107910790079007900790079007900790078f07900790078f078f078f,0x799079807970797079707970796079607960795079507940794079307920792,0x7a307a307a207a107a107a007a0079f079f079e079d079d079c079b079a0799,0x7af07af07ae07ad07ac07ac07ab07aa07aa07a907a807a707a607a507a507a4,0x7b907b807b707b607b607b507b507b407b407b307b307b207b207b107b007b0,0x7c507c407c307c207c107c007bf07bf07be07be07bd07bd07bc07bb07ba07b9,0x7d207d107d007cf07ce07cd07cd07cc07cb07ca07ca07c907c807c707c607c5,0x7df07de07dd07dc07db07da07d907d807d807d707d707d607d507d407d407d3,0x7e6051c051c051b0519051905180517051607e507e407e407e307e207e107e0,0x7f007ef07ef07ee07ed07ec07ec07eb07eb07ea07e907e907e807e7000007e7,0x7fd07fc07fc07fb07fa07f907f807f707f707f607f507f507f407f307f207f1,0x80a080908090808080708070806080608050804080308020801080007ff07fe,0x81708160816081508140813081208110810080f080f080e080d080d080c080b,0x825082508240823082208210820081f081e081e081d081c081b081a08190818,0x82f082e082e082d082c082c082c082b082b082a082a08290828082708260826,0x83c083c083b083a083908390838083708360835083508340833083208310830,0x845084508440844084308420841084008400840083f083e083d083d083d083c,0x84a084a084a084a084908490849084908480848084808470847084708470846,0x85008500850084f084f084f084f084d084d084d084e084d084c084b084b084b,0x854085308530853085308530853085208510852085208510851085108510850,0x85a085908590859085808580858085808570856085608560854085408550854,0x8630862086208610860085f085f085e085d085d085d085c085c085c085b085a,0x86f086e086e086d086c086b086b086a086a0869086808670867086608650864,0x87a087908780877087708760876087508750874087408730872087108710870,0x88608850885088408830882088108800880087f087f087e087d087c087b087b,0x89304510892089108900890088f088e088d088c088b088a0889088908880887,0x46104600460045f045d045c045c045b08980898089704580896045608950894,0x89c046c046c089b089a08990469046804670467046704650465046404630462,0x8a908a808a808a708a608a508a508a408a308a208a108a0089f089e046e089d,0x8b308b208b208b108b108b008af08af08ae08ad08ad08ac08ab08ab08aa08aa,0x8be08bd08bd08bc08bb08ba08b908b908b808b708b708b608b608b508b408b4,0x3e803e603e603e603e508c308c308c308c208c108c108c008c008bf08bf08be,0x3f203f203f103f103f103f003ef03ee03ee03ed03ed03ed03ec03eb03eb03e9,0x3fc03fb03fb03fa03fa03f903f903f803f703f703f603f503f503f403f403f3,0x40504040403040304020402040104010400040003ff03fe03fe03fe03fd03fc,0x40b040b040b040a040904090409040804080407040704070406040604060405,0x41104110411041004100410040f040f040e040e040e040d040d040d040d040c,0x417041704170416041604150415041504140414041404130413041304120412,0x41d041d041d041c041b041b041b041b041a041a041a04190418041804180417,0x42308c4042304220422042204220421042104200420041f041e041e041e041e,0x8cc08cb08cb08ca08c908c908c908c808c808c708c70426042608c608c50424,0x8d708d608d608d508d408d408d308d308d208d208d108d108d008cf08ce08cd,0x8e308e208e208e108e008df08de08de08dd08dc08db08da08da08d908d908d8,0x8ef08ee08ee08ed08ec08ec08eb08ea08ea08e908e808e708e608e508e408e3,0x3ac03ab03ab03aa08f808f708f703a708f603a508f508f408f308f208f108f0,0x3b808fb03b603b503b403b408fa03b303b203b103b003af03ae03ae03ad08f9,0x9070906090509040903090209020901090008ff08ff08fe08fe08fd08fc03b9,0x91509140913091209110910090f090f090e090d090c090b090a090a09090908,0x9210920091f091e091d091c091c091b091a0919091909180918091709170916,0x92e092d092c092b092b092a0929092809270926092509250924092309220922,0x937093709360936093609350935093409330932093209310930092f092f092e,0x93e093e093e093d093d093c093c093c093c093b093a09390939093809380938,0x946094509440943094309420942094109410940094009400940093f093f093f,0x94a094a094a094a094909490949094809480948094809480948094709470947,0x94f094f094f094f094e094e094e094e094c094c094c094d094d094c094b094a,0x95609560956095509550954095409530951095209510951095009500950094f,0x960095f095f095e095c095d095c095b095a0959095909590958095809570956,0x969096809670967096609660966096509640963096309620961096109610960,0x97209710970096f096e096e096e096d096d096c096b096b096a096a096a0969,0x97e097d097c097c097b097a097a097909780977097709760975097509740973,0x98909880987098609860985098509840983098309830982098109810980097f,0x99309920992099109900990098f098f098e098d098d098c098b098b098a098a,0x99f099e099e099d099c099b099b099a09990999099809970997099609950994,0x51e051e09a309a302f202f109a202f002ef02ee02ee02ed09a109a109a0099f]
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

def localPhase2 : Phase := ⟨219,74,1408,64⟩
def refs2 : Array ℕ := #[0x9a7000b000a000a09a600070007000609a509a4000400030002000200010000,0x9b309b209b209b109b009af09ae001509ad09ac09ac09ab09aa09a909a809a7,0x9c009bf09be09be09bd09bc09bc09bb09ba09b909b809b809b709b609b509b4,0x9cd09cc09cb09ca09c909c809c809c809c709c609c509c409c409c309c209c1,0x9da09da09d909d809d709d609d609d509d409d309d209d109d009d009cf09ce,0x9e309e209e109e109e009e009e009df09df09de09de09de09dd09dc09db09db,0x9eb09ea09e909e909e909e809e809e809e709e709e709e609e509e509e409e3,0x58005809f109f009f0005609ef09ef09ee09ee09ed09ed09ed09ec09eb09eb,0x5b005b005b005b005b005b09f309f3005909f209f209f209f209f209f209f2,0x5d005d005c005c005c005c005c005c005c005c005b005b005b005b005b005b,0x9f400620062006100610061006100600060005f005f005e005e005f005e005d,0x9f9006b09f809f709f70068006809f600660066006609f500640064006309f4,0xa020a020a020a010a010a0009ff09fe09fd09fd09fd09fc09fc09fb09fa09fa,0xa0e0a0d0a0d0a0c0a0b0a0a0a090a080a070a060a050a040a0400780a030a03,0xa190a180a170a170a160a160a150a140a130a120a120a110a110a100a0f0a0e,0xa240a230a230a220a220a210a200a1f0a1e0a1d0a1d0a1c0a1c0a1b0a1b0a1a,0xa2f00a50a2e0a2e0a2d0a2c0a2c0a2b0a2a009f0a290a280a270a260a260a25,0xb100b100b00a3300af00ae00ae072700ab0a320a3200a90a310a3100a70a30,0xa370a3600bb00bb0a3500b900b800b70a3400b500b500b500b400b300b300b2,0xa410a400a400a3f0a3f0a3e0a3d0a3d0a3c0a3b0a3a0a390a3800be00be0a37,0xa4f0a4e0a4d0a4c0a4b0a4a0a490a480a480a470a460a460a450a440a430a42,0xa5a0a590a590a580a570a560a560a550a540a540a530a530a520a510a500a4f,0xa660a650a640a640a630a620a610a610a600a600a5f0a5f0a5e0a5d0a5c0a5b,0xa700a700a6f0a6f0a6e0a6d0a6d0a6c0a6c0a6b0a6a0a6a0a690a680a670a67,0xa7b0a7b0a7a0a790a780a770a770a760a750a740a740a730a730a720a710a71,0xa840a840a840a830a820a810a810a800a7e0a7f0a7e0a7d0a7d0a7c0a7c0a7c,0xa8d0a8c0a8b0a8b0a8a0a890a890a890a880a880a870a870a870a860a850a85,0xa930a930a930a930a920a920a920a910a8f0a900a8f0a8e0a8e0a8e0a8e0a8d,0xa9a0a9a0a990a980a970a970a970a970a960a960a960a960a950a950a940a94,0xaa00aa00a9f0a9f0a9f0a9f0a9d0a9e0a9e0a9d0a9c0a9c0a9b0a9b0a9b0a9a,0xaa80aa80aa80aa70aa70aa60aa50aa50aa40aa40aa40aa30aa20aa20aa10aa0,0xab20ab20ab20ab10ab00aaf0aaf0aae0aae0aad0aac0aab0aaa0aaa0aa90aa9,0xabe0abd0abd0abc0abb0aba0ab90ab80ab70ab70ab70ab60ab50ab50ab40ab3,0x1530ac50151014f014f014e0ac40ac30ac20ac2014a0ac10ac001470abf0abe,0x160015f015e015d015c015b015a0ac901580ac80ac701560ac6015501550154,0x16d016d016c016b016a01690168016801670166016601650164016301620161,0x1790179017801770176017501750175017401730173017201710170016f016e,0x188018701860185018401830182018201810180017f017e017d017c017b017a,0xacd0acc01940acb019301910191018f018f0aca018d018d018c018b018a0189,0xad60ad60ad50ad50ad40ad30ad30ad20ad20ad101990ad00acf0ace0ace0196,0xae10ae00adf0ade0ade0add0add0adc0adb0ada0ada0ad90ad90ad80ad80ad7,0xaea0ae90ae80ae80ae80ae70ae70ae60ae60ae50ae40ae30ae30ae20ae20ae2,0xaf30af30af20af20af10af00aef0aef0aee0aee0aee0aed0aed0aeb0aec0aeb,0xafb0afa0af90af90af80af80af70af70af60af60af50af50af40af40af40af3,0xb010b000b000aff0aff0aff0afe0afe0afe0afd0afd0afd0afd0afc0afc0afb,0xb0a0b090b080b080b070b070b070b060b060b040b050b040b030b020b020b01,0xb110b110b110b110b100b100b0f0b0e0b0d0b0c0b0c0b0c0b0b0b0b0b0a0b0a,0xb1b0b1a0b190b190b180b170b160b160b150b150b150b140b130b130b120b12,0xb260b250b250b250b240b240b230b220b210b200b1f0b1e0b1e0b1d0b1c0b1c,0xb300b300b2f0b2e0b2d0b2d0b2c0b2b0b2b0b2a0b290b290b280b280b270b26,0xb3a0b3a0b390b390b380b380b370b360b350b340b330b330b320b320b310b31,0xb440b440b430b430b420b410b410b400b400b3f0b3f0b3e0b3d0b3d0b3c0b3b,0xb510b510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b480b470b460b460b45,0x5cb0b5d0b5c0b5b0b5a0b5a0b5902220b580b570b570b560b550b540b530b52,0x235023502350234023302330b5e02310231022f022f022e05cc022b022b022a,0xb6302430b6202410b610240023f023f023d0b60023b0b5f0239023802380236,0xb69025202520b680b67024e0b66024c024c024a0b6502490b64024702470245,0x2620b7302600b720b710b70025c025c0b6f0b6e0b6d0b6c0b6b0b6a02550255,0x26d026c026b026a026902690b7a02680b7902670b7802660b770b760b750b74,0x27902780277027702760275027402730273027202710270026f026e026e026d,0x28402830283028302820282028102810280027f027e027d027c027b027b027a,0x28e028e028d028c028b028b028b028a02890289028902880287028602850285,0x294029402940294029402930292029102910291029002900290028f028f028e,0x296029602960296029602960296029602960296029502950295029402940294,0xb7e0b7e0b7d0b7c0b7c0b7c0b7c0b7b0b7b0b7b0b7b0b7b0b7b0b7b02960296,0xb870b860b850b840b830b820b810b810b800b800b800b7f0b7f0b7f0b7f0b7e,0xb900b900b8f0b8e0b8d0b8c0b8b0b8a0b8a0b890b890b890b880b880b880b87,0xb9b0b9b0b9a0b990b980b980b980b970b970b960b950b940b930b920b920b91,0xba60ba50ba50ba40ba40ba30ba30ba20ba20ba10ba00b9f0b9e0b9d0b9c0b9c,0xbb40bb30bb20bb10bb00bb00baf0bae0bad0bac0bab0bab0baa0ba90ba80ba7,0xbc20bc10bc00bbf0bbe0bbd0bbd0bbc0bbb0bbb0bba0bb90bb80bb70bb60bb5,0xbcf0bce0bcd0bcc0bcb0bcb0bca0bc90bc90bc80bc80bc70bc60bc50bc40bc3,0x2f402f302f202f10bd30bd30bd202ee02ed02ed09a109a10bd102e902e90bd0,0xbda0bd90bd80bd70bd60bd50bd50bd40bd402f302f402f402f502f502f502f5,0xbe60be50be40be30be20be10be10be00bdf0bde0bdd0bdd0bdc0bdb0bdb0300,0xbf30bf20bf10bf00bef0bef0bee0bed0bec0beb0bea0be90be80be80be70be7,0xbff0bfe0bfe0bfd0bfc0bfb0bfb0bfa0bf90bf80bf80bf70bf60bf50bf40bf4,0xc0b0c0a0c090c090c080c080c070c070c060c060c050c040c030c020c010c00,0xc170c160c160c160c150c150c140c130c120c110c110c100c0f0c0e0c0d0c0c,0xc230c220c220c210c200c200c1f0c1f0c1e0c1d0c1c0c1b0c1a0c190c190c18,0xc2b0c2b0c2b0c2b0c2a0c290c280c270c270c260c260c250c240c240c240c23,0x35e035d0c30035d035d0c300c2f0c2f0c2e0c2e0c2d0c2d0c2d0c2c0c2c0c2c,0xc320c320c320c320c320c310c310c310c310c310c310c31035e035e035e035e,0xc370c360c360c360c360c350c350c340c340c340c340c340c340c340c330c32,0x36903680368036803670367036603660365036403640364036303630c370c37,0x371037103710370036f036e036e036d036c036c036c036b036b036b036a0369,0x37c037b037b037a037903780378037703770376037503740374037303720372,0x38703860385038403840383038303820382038103810380037f037e037e037d,0x39403930393039203910390038f038e038e038d038d038c038b038a03890388,0x8f303a103a1039f0c39039e0c38039c039b039a039903980397039703960395,0x3af03ae03ae03ad08f903ab03ab03aa08f803a908f703a703a703a50c3a03a3,0xc3c03ba03ba0c3b03b803b703b603b503b403b403b403b303b303b203b103b0,0xc440c430c430c420c4103c603c50c400c3f03c20c3e03bf03bf0c3d03bc03bc,0xc4f0c4e0c4e0c4d0c4d0c4c0c4b0c4b0c4a0c490c490c480c470c470c460c45,0xc590c580c580c570c560c560c550c550c540c530c530c520c520c510c500c50,0xc630c620c610c600c5f0c5e0c5e0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c5a0c59,0xc6c0c6c0c6b0c6b0c6b0c6a0c6a0c690c690c680c670c670c660c640c650c64,0xc740c730c730c730c720c710c710c710c700c700c6f0c6f0c6e0c6d0c6d0c6d,0xc7c0c7b0c7a0c7a0c7a0c790c780c780c770c770c760c750c750c750c740c74,0x4110411041004100c800c800c800c800c7f0c7f0c7e0c7e0c7d0c7d0c7d0c7d,0xc840c830c830c830c820c820c820c810c810413041304130412041204120412,0xc8b0c8b0c8a0c890c890c890c880c880c880c870c870c860c850c850c850c84,0xc900c900c900c8f0c8e0c8e0c8e0c8e0c8d0c8d0c8d0c8d0c8c0c8c0c8c0c8b,0xc970c970c970c960c960c960c960c950c940c930c930c930c920c920c910c91,0xc9e0c9e0c9e0c9d0c9c0c9c0c9c0c9b0c9b0c9a0c9a0c990c990c990c980c98,0xca80ca80ca80ca70ca60ca50ca40ca40ca30ca30ca20ca20ca10ca10ca00c9f,0xcb30cb20cb20cb10cb00cb00caf0caf0cae0cad0cac0cab0cab0caa0caa0ca9,0xcbe0cbd0cbc0cbb0cba0cba0cb90cb80cb80cb70cb70cb60cb50cb50cb40cb3,0x45d0cc00cc0045b089804590897045804560456089404530453045104510cbf,0x46a0469046904680467046704660465046404620462046104600cc1045f045e,0x4760475047404730472047104710470046f046e046e0cc2046d046c046b046b,0x4840cc704830482048104800cc6047e0cc5047c0cc4047a0cc3047904780477,0x490048e048e048d048c048b048b048a04890488048804870487048604860485,0xccc0ccb049a0cca0cca04980498049604960cc9049404940492049204910cc8,0xcd40cd40cd30cd30cd20cd10cd104a10cd00ccf0ccf049e0cce0ccd0ccd049c,0xcdc0cdd0cdc0cdb0cdb0cda0cd90cd90cd90cd80cd80cd70cd70cd60cd50cd5,0xce30ce20ce20ce20ce20ce10ce10ce10ce10ce00ce00ce00ce00cdf0cdf0cde,0xce70ce70ce70ce80ce80ce70ce60ce50ce50ce50ce50ce50ce50ce40ce30ce3,0xceb0ceb0ceb0cea0cea0cea0cea04c104c104c104c104c104c004c00ce90ce9,0xcf20cf20cf20cf10cf10cf10cf00cef0cef0cee0ced0ced0cec0cec0cec0cec,0xcfa0cfa0cf90cf80cf80cf70cf70cf70cf60cf60cf50cf50cf50cf40cf30cf3,0xd030d030d020d020d010d000d000d000cff0cff0cfe0cfd0cfd0cfc0cfc0cfb,0xd0e0d0d0d0d0d0c0d0b0d0b0d0b0d0a0d0a0d090d080d070d050d060d050d04,0xd190d180d180d180d170d160d160d150d140d130d120d110d100d100d0f0d0f,0xd230d220d220d210d210d200d1f0d1e0d1d0d1d0d1d0d1c0d1b0d1b0d1a0d1a,0xd2d0d2c0d2b08030d2a0d2a0d290d290d280d270d270d260d250d250d240d24,0xd390d380d370d360d350d340d340d330d320d320d310d300d300d2f0d2f0d2e,0x51d051d0d3b051a051a051905180d3a0d3a07e507e407e407e30d39]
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

def localPhase3 : Phase := ⟨219,74,1472,64⟩
def refs3 : Array ℕ := #[0xd3f0529052805280d3e0525052505240d3d0d3c0522052105200520051f051e,0xd4c0d4b0d4a0d490d480d470d4605330d450d440d440d430d420d410d400d3f,0xd580d570d560d560d550d540d540d530d520d510d500d500d4f0d4e0d4e0d4d,0xd650d640d630d620d610d600d5f0d5f0d5e0d5d0d5c0d5b0d5b0d5a0d5a0d59,0xd720d720d710d700d6f0d6e0d6d0d6c0d6b0d6a0d690d680d670d670d670d66,0xd7b0d7a0d7a0d7a0d790d790d790d780d780d770d760d760d750d740d730d73,0xd820d810d810d810d810d800d800d800d7f0d7f0d7f0d7e0d7d0d7c0d7b0d7b,0x57605760d850d850d850574057405740d840d840d830d830d8309f50d820d82,0x579057905790579057905790d870d8705770d860d860d860d860d860d860d86,0x57b057b057a057a057a057a057a057a057a057a057905790579057905790579,0xd88058205810580058005800580057f057f057d057d057d057d057d057c057b,0xd8d058a058a0d8c0d8c05880d8b0d8a0585058505850d890583058305830d88,0xd960d960d960d950d950d940d940d930d920d920d910d900d900d8f0d8e0d8e,0xda20da10da00d9f0d9e0d9d0d9c0d9b0d9a0d990d990d980d9805970d970d97,0xdac0dab0daa0daa0da90da90da80da70da60da50da50da40da40da30da30da2,0xdb80db70db70db60db60db50db40db30db20db10db00daf0daf0dae0dae0dad,0xdc605c50dc50dc40dc30dc20dc10dc00dbf05bd0dbe0dbd0dbc0dbb0dba0db9,0x231023102300dca022e022d022d022c022a02290dc905c90dc80dc805c70dc7,0xdce0dcd05d505d50dcc05d305d305d20dcb05d005d005d005cf05ce05cd0232,0xdd90dd80dd80dd70dd70dd60dd50dd40dd30dd20dd10dd00dcf05d805d80dce,0xde50de40de30de30de20de10de10de00de00ddf0dde0dde0ddd0ddc0ddb0dda,0xdf10df00df00def0dee0ded0ded0dec0deb0dea0de90de90de80de70de60de5,0xdfd0dfc0dfb0dfb0dfa0df90df80df80df70df70df60df60df50df40df30df2,0xe070e070e060e060e050e040e040e030e030e020e010e010e000dff0dfe0dfe,0xe120e120e110e100e0f0e0e0e0e0e0d0e0c0e0b0e0b0e0a0e0a0e090e080e08,0xe1b0e1b0e1b0e1a0e190e180e180e170e150e160e150e140e140e130e130e13,0xe250e240e240e230e220e210e200e200e1f0e1f0e1e0e1e0e1e0e1d0e1c0e1c,0xe2a0e2a0e2a0e2a0e290e290e290e290e280e280e270e260e260e260e260e25,0xe310e310e310e300e2f0e2f0e2e0e2e0e2d0e2d0e2d0e2d0e2c0e2c0e2b0e2b,0xe370e360e350e350e350e350e340e340e340e340e330e330e320e320e320e31,0xe3d0e3d0e3d0e3c0e3c0e3c0e3b0e3b0e3a0e3a0e3a0e390e380e380e380e37,0xe470e470e470e460e450e440e440e430e430e420e420e410e400e3f0e3e0e3e,0xe510e500e500e4f0e4e0e4d0e4d0e4c0e4b0e4b0e4b0e4a0e490e490e490e48,0x6670e5806660664066406630e570e560e550e55065f0e540e53065c0e520e51,0x673067206710670066f066e066e0e5c066c0e5b0e5a066a0e59066906690668,0x16d016d016c016b016a01690168016801670166016606760675016301630674,0x6790679017806780677017501750175017401730173017201710170016f016e,0x688068706860685068406830682068206810680067f067e067d067c067b067a,0xe610e6006940e5f06930e5e0691068f068f0e5d068d068d068c068b068a0689,0xe6a0e6a0e690e690e680e670e670e660e660e6506990e640e630e620e620696,0xe750e740e740e730e730e720e710e700e6f0e6e0e6e0e6d0e6d0e6c0e6c0e6b,0xe7d0e7d0e7c0e7c0e7c0e7b0e7b0e7a0e7a0e790e780e770e770e760e760e76,0xe860e860e850e850e840e820e830e820e810e800e800e7f0e7f0e7e0e7e0e7e,0xe8e0e8d0e8c0e8c0e8b0e8b0e8a0e8a0e890e890e890e890e880e880e870e86,0xe950e940e940e930e930e930e920e910e910e900e900e900e900e8f0e8f0e8e,0xe9d0e9c0e9b0e9b0e9a0e9a0e9a0e990e990e980e980e980e970e970e960e95,0xea40ea40ea40ea40ea30ea30ea20ea10ea00e9f0e9f0e9f0e9e0e9e0e9d0e9d,0xeae0ead0eac0eac0eab0eaa0ea90ea90ea80ea80ea80ea70ea60ea60ea50ea5,0xeb90eb80eb80eb80eb70eb70eb60eb50eb40eb30eb20eb10eb10eb00eaf0eaf,0xec30ec30ec20ec10ec00ec00ebf0ebe0ebe0ebd0ebc0ebc0ebb0ebb0eba0eb9,0xecb0ecb0eca0eca0ec90ec90ec80ec80ec70ec70ec60ec60ec50ec50ec40ec4,0xed60ed60ed50ed50ed40ed30ed30ed20ed20ed10ed00ecf0ece0ecd0ecd0ecc,0xee20ee20ee10ee00edf0ede0edd0edc0edb0edb0eda0eda0ed90ed80ed80ed7,0xeee0eed0eed0eec0eeb0eeb0eea071e0ee90ee80ee70ee60ee50ee40ee40ee3,0x72e072e072d072c072b072b0eef072907290728072800af00ad00ac07260725,0xef2073c073c073a0ef107390738073807360ef007340734073207310731072f,0xef7074b074b0ef60ef5074707470745074507430ef407420ef307400740073e,0x75b0f020f010f000eff0efe075507550efd0efc07520efb0efa0ef90ef80ef8,0x766076507640763076207620f0807610f0707600f06075f0f050f04075d0f03,0x7710770076f076f076e076d076d076c076c076b076a07690768076707670766,0x77d077c077b077b077a077a0779077907780777077707760775077407730772,0x78707870786078507840783078307820781078107810780077f077e077e077e,0x78d078d078d078d078d078c078b078a078a078a078907890789078807880787,0x78f078f078f078f078f078f078f078f078f078f078e078e078e078d078d078d,0xf0c0f0c0f0c0f0b0f0b0f0b0f0b0f0a0f0a0f0a0f090f0a0f0a0f09078f078f,0xf140f130f120f120f110f110f100f100f0f0f0f0f0f0f0e0f0e0f0e0f0d0f0c,0xf1d0f1d0f1c0f1b0f1a0f190f190f180f180f170f170f170f160f160f150f14,0xf280f280f270f260f250f250f250f240f240f230f220f210f200f1f0f1f0f1e,0xf330f320f310f300f300f2f0f2f0f2e0f2e0f2d0f2d0f2c0f2b0f2a0f290f29,0xf410f400f3f0f3e0f3d0f3d0f3c0f3b0f3a0f390f380f380f370f360f350f34,0xf4e0f4d0f4c0f4b0f4a0f490f490f480f470f470f460f450f440f430f430f42,0xf5b0f5a0f590f580f570f570f560f550f550f540f540f530f520f510f500f4f,0x7e6051c051c051b0f5d0f5d0f5c05170516051605150515051407e207e20d38,0xf640f630f630f620f610f600f600f5f0f5f0f5e07e607e607e707e7000007e7,0xf6f0f6e0f6e0f6d0f6c0f6b0f6b0f6a0f690f680f670f670f660f65051307f1,0xf7c0f7b0f7b0f7a0f790f790f780f770f760f750f740f730f720f710f700f70,0xf890f880f880f870f860f850f840f830f820f810f810f800f7f0f7e0f7d0f7d,0xf960f950f940f930f920f910f900f900f8f0f8f0f8e0f8d0f8c0f8b0f8a0f8a,0xfa10fa00fa00fa00f9f0f9f0f9e0f9d0f9c0f9b0f9b0f9a0f990f980f980f97,0xfad0fac0fac0fab0faa0faa0fa90fa90fa80fa70fa70fa60fa50fa40fa30fa2,0xfb40fb40fb40fb40fb30fb20fb10fb10fb10fb00fb00faf0fae0fae0fae0fad,0xfb90fb80fb80fb80fb80fb8084e084e0fb70fb70fb60fb60fb60fb50fb50fb5,0xfbc0fbc0fbc0fbc0fbc0fba0fba0fba0fba0fba0fbb0fba08500fb90fb90fb9,0xfc10fc00fc00fc00fc00fbf0fbf0fbe0fbe0fbe0fbe0fbe0fbe0fbe0fbd0fbc,0x85a08590859085908580858085808580857085608560856085408540fc20fc1,0x8630862086208610860085f085f085e085d085d085d085c085c085c085b085a,0x86f086e086e086d086c086b086b086a086a0869086808670867086608650864,0x87a087908780877087708760876087508750874087408730872087108710870,0x88608850885088408830882088108800880087f087f087e087d087c087b087b,0xfc40451045108910fc308900cbd088e088d088c088b088a0889088908880887,0x46104600460045f045e045c045c045b045a0898045904580458045604560894,0xfc6046c046c0fc5089a08990469046804670467046704650465046404630462,0xfce0fcd0fcd0fcc0fcb08a508a50fca08a208a20fc9089f089f0fc80fc7089d,0xfd90fd80fd80fd70fd70fd60fd50fd50fd40fd30fd30fd20fd10fd10fd00fcf,0xfe30fe20fe20fe10fe00fe00fdf0fdf0fde0fdd0fdd0fdc0fdc0fdb0fda0fda,0xc630fe90c600c600c5f0fe80fe80fe80fe70fe60fe60fe50fe50fe40fe40fe3,0xc6c0c6c0c6b0c6b0c6b0c6a0c6a0c690c690c680c670c670c660c640c640c64,0xc740c730c730c730c720c710c710c710c700c700c6f0c6f0c6e0c6d0c6d0c6d,0xc7c0c7b0c7a0c7a0c7a0c790c780c780c770c770c760c750c750c750c740c74,0x4110411041004100c800c800c800c800c7f0c7f0c7e0c7e0c7d0c7d0c7d0c7d,0xc840c830c830c830c820c820c820c810c810413041304130412041204120412,0xc8b0c8b0c8a0c890c890c890c880c880c880c870c870c860c850c850c850c84,0xc900c900c900c8f0c8e0c8e0c8e0c8e0c8d0c8d0c8d0c8d0c8c0c8c0c8c0c8b,0xc970fea0c970c960c960c960c960c950c940c930c930c930c920c920c910c91,0xff10ff10ff10ff00fef0fef0fef0fee0fee0fed0fed0c990c990fec0feb0c98,0xffb0ffb0ffb0ffa0ff90ff80ff70ff70ff60ff60ff50ff50ff40ff40ff30ff2,0x10061005100510041003100310021002100110000fff0ffe0ffe0ffd0ffd0ffc,0x101110101010100f100e100e100d100c100c100b100a10091008100810071006,0x3ac1013101303aa03a908f703a803a703a503a503a308f308f308f108f11012,0x3b808fb03b603b503b403b408fa03b303b203b003b003af03ae101403ad08f9,0x9070906090509040903090209020901090008ff08ff101508fe08fd08fc03b9,0x915101909130912091109101018090f1017090d090d090b1016090a09090908,0x921091f091f091e091d091c091c091b091a0919091909180918091709170916,0x101d092c092c101c101c092a092909270927101b09250925092309230922101a,0x102510251024102410231022102209331021102010200930101f101e101e092e,0x102e102e102e102d102d102c102b102b102b102a102910281028102710261026,0x1034103310321032103210311031103110311030103010301030102f102f102f,0x1038103810381038103810381037103610361036103610361036103510341034,0x103c103c103c09530953095309530951095109510951103b103a095010391039,0x104310431043104210421042104110401040103f103e103e103d103d103d103d,0x104c104c104b104a104a10491048104810471047104610461046104510441044,0x10551055105410541053105210521052105110511050104f104f104e104e104d,0x105f105e105d105c105b105b105b105a105a1059105810581057105710571056,0x106a106910691069106810671067106610651064106410631062106210611060,0x1074107310731072107210711070106f106e106e106e106d106c106c106b106b,0x107e107d107d107c107b107b107a107a10791078107810771076107610751075,0x108b108a1089108810871086108610851084108410831082108210811080107f,0x51e051e09a309a3108e09a209a202f002ef108d108d02ec02eb02eb108c108b]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
    by_cases hcut1 : γ ≤ ((1472:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1408:ℝ)*(Real.pi/2048)) ((1472:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1472:ℝ)*(Real.pi/2048)) ((1536:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((1472:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1408:ℝ)*(Real.pi/2048)) ((1472:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1472:ℝ)*(Real.pi/2048)) ((1536:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
