import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
  | 0 => #[0x3f2c00,0x402c00,0xf000f402c01,0x1b001a402c02,0x260025402c03,0x30002f402c04,0x4d004c412c05,0x540053412c06,0x5c005a412c07,0x640062412c08,0x70006e422c08,0x770075422d09,0x7e007c422d0a,0x860082422d0b,0x8f008c432d0b,0x960092432d0c,0x9d0098432d0d,0xa4009e432d0e,0xac00a6442d0e,0xb200ac442d0f,0xb900b2442d10,0xc000b9452d10,0xc600bf452d11,0xcd00c5452d12,0xda00d1462d13,0xda00d1462e13,0xe100d7462e14,0xed00e2472e15,0xf400e8472e16,0xff00f2482e17,0x10600f8482e18,0x1110102492e19,0x1180107492e1a,0x12301114a2e1b,0x12901164a2e1c,0x134011f4b2e1d,0x13f01294c2f1e,0x145012e4c2f1f,0x15001374d2f20,0x15a013f4e2f21,0x16001444e2f22,0x16401484f2f22,0x16a014c4f2f23,0x1740154502f24,0x17e015c512f25,0x1840160512f26,0x1880163522f26,0x18f0169523027,0x1980171533028,0x19f0175533029,0x1a20178543029,0x1ab017e55302a,0x1b2018255302b,0x1bb018956302c,0x1c4018f57302d,0x1c7019258302d,0x1cd019558302e,0x1d7019b59302f,0x1d8019e59312f,0x1e101a45a3130,0x1e001a15a3030,0x1ea01a95b3131,0x1f001ac5b3132,0x1f301af5c3132]
  | 1 => #[0x1f901b25c3133,0x1fc01b45d3133,0x20201b75d3134,0x20501b95e3134,0x20b01bc5e3135,0x20e01bd5f3135,0x21601c2603136,0x22101ca613237,0x22701cc613238,0x22901ce623238,0x23201d2633239,0x23b01d564323a,0x23d01d765323a,0x24301d965323b,0x24601da66323b,0x24d01e066333c,0x24e01dd67323c,0x25001e167333c,0x25601e367333d,0x25801e468333d,0x25a01e669333d,0x26101e769333e,0x26301e86a333e,0x26d01ef6b343f,0x26b01eb6b333f,0x26f01f06c343f,0x27101f56c353f,0x26a01f36c353e,0x26801f26b353e,0x26201f06b353d,0x26001ef6a353d,0x25a01ed6a353c,0x25101ea69353b,0x25301ed69363b,0x24c01eb69363a,0x24a01ea68363a,0x24401e7683639,0x24101e6673639,0x23b01e3673638,0x23901e1663638,0x23301df663637,0x22a01da653636,0x22101d5643635,0x21801d1633634,0x21a01d3633734,0x21301d0633733,0x21101ce623733,0x20a01cb623732,0x20801c8613732,0x20201c5613731,0x1ff01c3603731,0x1f901bf603730,0x1f601bd5f3730,0x1f001b95f372f,0x1e701b35e372e,0x1de01ad5d372d,0x1d701a95d372c,0x1d401a65c372c,0x1cb01a05b372b,0x1c5019c5b372a,0x1c201995a372a,0x1bc01955a3729,0x1b3018f593828,0x1a90186583727]
  | 2 => #[0x1aa0188583827,0x1a10180573826,0x1970179563825,0x1910174563824,0x187016c553823,0x1840169543823,0x17e0164543822,0x174015c533821,0x16e0157533820,0x16a0154523820,0x164014f52381f,0x15a014651381e,0x150013d50381d,0x149013850381c,0x13f012f4f381b,0x139012a4f381a,0x13501264e381a,0x12a011d4d3819,0x12401184d3918,0x119010e4c3917,0x11301084c3816,0x10e01044b3916,0x10800fe4b3915,0xfd00f44a3914,0xf600ee4a3913,0xf100e9493913,0xeb00e3493912,0xde00d8483911,0xd800d2483910,0xcb00c647390f,0xc500c147390e,0xbe00ba46390e,0xb800b446390d,0xaa00a745390c,0xa400a145390b,0x95009244390a,0x8e008c443909,0x7e007c433908,0x770076433907,0x710070433906,0x650064423906,0x5e005d423905,0x470047413904,0x400040413903,0x400040413a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3e3a01,0x3e3a02,0x3e3a03,0x3d3a04,0x3d3a05,0x3c3a06,0x3c3a07,0x3c3a08,0x3b3a08,0x3b3a09,0x3b3a0a,0x3b3a0b,0x3a3a0c,0x1700143a3a0d]
  | 3 => #[0x3600323a3a0e,0x4a00453a3a0f,0x32002d393a0f,0x470043393a10,0x590053393a11,0x680061393a12,0x75006e393a13,0x82007a393a14,0x83007a383a15,0x8f0086383a16,0x9b0092383b17,0xa5009b383a18,0xa6009c383b18,0xb100a6383b19,0xbb00af383b1a,0xc600b9383b1b,0xcf00c2383b1c,0xd900ca383b1d,0xe300d3383b1e,0xec00db383b1f,0xf500e3383b20,0xfe00eb383b21,0x10800f3383b22,0x10d00f9393b22,0x1160100393b23,0x11f0108393b24,0x127010f393b25,0x1300116393b26,0x13d01223a3b27,0x14601293a3b28,0x14e01303a3b29,0x15601373a3b2a,0x15b013b3b3b2a,0x16301413b3b2b,0x16b01483b3b2c,0x17701523c3b2d,0x17f01583c3b2e,0x183015c3d3b2e,0x18b01623d3b2f,0x19301683d3b30,0x197016c3e3b30,0x19f01713e3b31,0x1a601773e3b32,0x1aa017a3f3b32,0x1b301823f3c33,0x1b60183403b33,0x1bd0189403b34,0x1bf018b403c34,0x1c60190403c35,0x1c80191413b35,0x1c90193413c35,0x1d4019b423c36,0x1d7019d433c36,0x1df01a3433c37,0x1e901aa443c38,0x1f101af443c39,0x1f401b1453c39,0x1f601b4463c39,0x1fe01b8463c3a,0x20101bb473c3a,0x20801bf473c3b,0x20b01c2483c3b,0x20d01c4493c3b,0x21501c8493c3c]
  | 4 => #[0x21701ca4a3c3c,0x21f01cf4a3c3d,0x22101d14b3c3d,0x22401d34c3c3d,0x22601d54d3c3d,0x22e01d94d3c3e,0x23001db4e3c3e,0x23301dd4f3c3e,0x23c01e2503c3f,0x23f01e4513c3f,0x24101e6523c3f,0x24401e8533c3f,0x24601ea543c3f,0x24801eb553c3f,0x24b01ed563c3f,0x24d01ef573c3f,0x24801ed583c3e,0x24b01ef593c3e,0x24401ec593c3d,0x24601ed5a3c3d,0x23f01ea5a3c3c,0x24201ec5b3c3c,0x23b01e85b3c3b,0x23d01ea5c3c3b,0x23601e75c3c3a,0x22f01e35c3c39,0x22901df5c3c38,0x22b01e15d3c38,0x22401de5d3c37,0x21e01da5d3c36,0x21701d65d3c35,0x21001d25d3c34,0x20a01ce5d3c33,0x20701cc5c3c33,0x20301ca5d3c32,0x20101c85c3c32,0x1fa01c45c3c31,0x1f301c05c3c30,0x1ed01bc5c3c2f,0x1e401b55b3c2e,0x1dd01b15b3c2d,0x1d701ac5b3c2c,0x1cd01a55a3c2b,0x1c701a15a3c2a,0x1c0019c5a3c29,0x1bd0199593c29,0x1b70195593c28,0x1b10190593c27,0x1a70189583c26,0x1a10184583c25,0x197017c573c24,0x1910177573c23,0x18e0174563c23,0x187016f563c22,0x181016b563c21,0x17e0167553c21,0x1780162553c20,0x16e015a543c1f,0x1680155543c1e,0x1610150543c1d,0x15e014c533c1d,0x1580147533c1c,0x14e013e523c1b,0x1470139523c1a]
  | 5 => #[0x13d0130513c19,0x1330127503c18,0x129011d4f3c17,0x12201184f3c16,0x118010f4e3c15,0x11201094e3c14,0x10700ff4d3c13,0x10100fa4d3c12,0xfc00f54c3c12,0xf600f04c3c11,0xf100ea4b3c11,0xeb00e54b3c10,0xdf00da4a3c0f,0xd900d54a3c0e,0xcd00c9493c0d,0xc000bd483c0c,0xbb00b8483c0b,0xae00ab473c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x8c008b453c07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423b04,0x520052423c03,0x3a003a413c02,0x380038413b01,0x403b00,0x3f3b00,0x3e3b01,0x3d3b01,0x3d3b02,0x3c3b03,0x3b3b04,0x3b3b05,0x3a3b05,0x3a3b06,0x393b07,0x393b08,0x383b08,0x383b09,0x373b0a,0x363b0b,0x363b0c,0x353b0c,0x353b0d,0x343b0d,0x343b0e,0x40003333b0f,0xb0007333b10,0xb0007323b10,0x11000c323b11,0x170010313b12,0x1c0014303b13,0x220018303b14,0x2200182f3b14,0x27001b2f3b15,0x27001b2e3b15,0x2b001e2e3b16,0x3000222d3b17,0x3400252c3b18]
  | 6 => #[0x3800282c3b19,0x3c002a2b3b1a,0x40002d2a3b1b,0x4300302a3b1c,0x430030293b1c,0x41002d293a1d,0x4f0041293b1e,0x4a0034283b1e,0x530045283a1f,0x5b004c273a20,0x710060273a21,0x770066263a22,0x890077263a23,0x8f007c253a24,0xa0008b253a25,0xa50090243a26,0xb4009d243a27,0xab0094233a27,0xba00a2233a28,0xc800ae233a29,0xcd00b3223a2a,0xda00be223a2b,0xe700c9223a2c,0xe000c3213a2c,0xed00cd213a2d,0xf900d8213a2e,0x10400e2213a2f,0x10a00e6203a30,0x11600f0203a31,0x11f00f7203932,0x12100f9203a32,0x12c0102203a33,0x12a0100203933,0x1350109203934,0x13f0112203935,0x14a011a203936,0x1540122203937,0x15e012a203938,0x1680132203939,0x16d0136213939,0x176013e21393a,0x180014521393b,0x184014922393b,0x18e015022393c,0x18c014d22383c,0x199015823383d,0x19d015b24383d,0x1a7016224383e,0x1aa016525383e,0x1ae016826383e,0x1b7016f26383f,0x1bb017227383f,0x1be017528383f,0x1c2017829383f,0x1c6017b2a383f,0x1c401782a373f,0x1c7017b2b373f,0x1cb017e2c373f,0x1ce01812d373f,0x1d201842e373f,0x1cd01822f373e,0x1d0018530373e,0x1d3018831373e,0x1ce018532373d]
  | 7 => #[0x1d2018833373d,0x1cd018634373c,0x1cb018334363c,0x1cf018635363c,0x1d2018936363c,0x1ca018436363b,0x1cd018737363b,0x1c9018438363a,0x1cc018739363a,0x1c40182393639,0x1c801853a3639,0x1c001803a3638,0x1c301833b3638,0x1bc017e3b3637,0x1bf01813c3637,0x1b7017c3c3636,0x1bb017f3d3636,0x1b9017c3d3536,0x1b201773d3535,0x1b5017a3e3535,0x1ad01753e3534,0x1b101793f3534,0x1a901733f3533,0x1a60171403532,0x19e016c403531,0x1a1016f413531,0x19a016a413530,0x192016541352f,0x196016842352f,0x18e016242352e,0x189015e43342d,0x18a016043352d,0x183015b43352c,0x182015943342c,0x17e015744342b,0x177015244342a,0x170014c443429,0x16c014a453428,0x1650145453427,0x15e013f453426,0x156013a453425,0x15a013d463425,0x1530138463424,0x14c0132463423,0x14b0131463323,0x145012d463422,0x13d0126463321,0x1360120463320,0x12f011b46331f,0x128011546331e,0x121010f46331d,0x11a010946331c,0x114010446331b,0x10d00fe46331a,0x10600f8463319,0xff00f2463318,0xf800ec463317,0xf700eb463217,0xf100e6463316,0xea00e0463315,0xea00e0463215,0xe300da463214,0xdc00d4463213,0xd000c8453212]
  | 8 => #[0xc900c2453211,0xc200bc453210,0xbb00b645320f,0xb500b045320e,0xae00a944320e,0xa700a244320d,0xa0009c44320c,0x99009644320b,0x8a008743320a,0x8a008743310a,0x830081433109,0x7c007a433108,0x760074433107,0x6a0069423107,0x640062423106,0x5d005c423105,0x570056423104,0x470046413104,0x40003f413103,0x1b001b403102,0xf000f403101,0x403100,0x3f3100,0x3f3000,0x3e3101,0x3e3002,0x3d3002,0x3d3003,0x3d3004,0x3c3004,0x3c3005,0x3b3006,0x3b3007,0x3a3007,0x3a3008,0x393009,0x39300a,0x38300a,0x38300b,0x37300c,0x37300d,0x362f0d,0x362f0e,0x352f0f,0x342f10,0x342f11,0x332f11,0x332f12,0x322f12,0x322f13,0x312f14,0x312f15,0x302f15,0x302f16,0x2f2f17,0x2e2e17,0x2e2e18,0x2d2e19,0x2d2e1a,0x2c2e1a,0x2c2e1b,0x2b2e1c,0x2a2e1c,0x2a2e1d]
  | 9 => #[0xe0005292e1e,0x400030292e1f,0x210013282e1f,0x470036282e20,0x2d001e272e20,0x4e003c272e21,0x320022262d21,0x51003e262d22,0x590044252d23,0x60004a242d24,0x670050232d25,0x6e0056222d26,0x74005b212d27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a,0x9100731f2c2a,0xa100811f2c2b,0x9700781e2c2b,0xa700861e2c2c,0x9d007d1d2c2c,0xad008b1d2c2d,0xb3008f1c2c2e,0xc1009c1c2c2f,0xb900941b2c2f,0xc700a01b2c30,0xbf00981a2c30,0xcd00a41a2c31,0xc6009d192c31,0xc20099192b31,0xd000a5192b32,0xde00b0192b33,0xd600a9182b33,0xe400b4182b34,0xdc00ae172b34,0xe900b8172b35,0xef00bd162b36,0xfc00c7162b37,0xf600c1152b37,0xf200bd152a37,0xff00c7152a38,0xf800c1142a38,0x10500cb142a39,0xfe00c5132a39,0x10b00cf132a3a,0x11700d8132a3b,0x11100d3122a3b,0x10d00ce12293b,0x11900d712293c,0x11300d211293c,0x11f00db11293d,0x11900d610293d,0x12500df10293e,0x12200db10283e,0x12d00e310283f,0x12900df10273f,0x12600da10263f,0x11a00d210263e,0x12000d711263e,0x12500dc12263e,0x11a00d312263d,0x11600cf12253d,0x11c00d413253d]
  | 10 => #[0x11600d014253c,0x11c00d515253c,0x11100cd15253b,0x11700d216253b,0x11300ce16243b,0x11c00d717253b,0x11100cf17253a,0x10e00cb17243a,0x11300d018243a,0x10800c8182439,0x10e00cd192439,0x10900ca1a2438,0xfe00c21a2437,0x10400c71b2437,0x10a00cc1c2437,0xff00c41c2436,0xfc00c01c2336,0x10200c61d2336,0xf700bd1d2335,0xfd00c31e2335,0xf200ba1e2334,0xf800c01f2334,0xed00b81f2333,0xf400be202333,0xef00bb212332,0xe400b2212331,0xe700b5222231,0xe300b2232230,0xd800a923222f,0xdf00b024222f,0xdb00ad25222e,0xd700ab26222d,0xd300a927222c,0xd000a527212c,0xcc00a328212b,0xc900a129212a,0xc5009f2a2129,0xba00962a2128,0xc2009e2b2128,0xb600942b2127,0xb300932c2126,0xae008e2d2025,0xab008d2e2024,0x9f00832e2023,0xa8008c2f2023,0x9d00822f2022,0x9a0081302021,0x980080312020,0x8c007531201f,0x94007d321f1f,0x880072321f1e,0x870072331f1d,0x7a0067331f1c,0x860072341f1c,0x790067341f1b,0x790068351f1a,0x6c005c351f19,0x6c005d361f18,0x5e0050361f17,0x5c004e361e17,0x6b005c371e17,0x5d0050371e16,0x5f0052381e15,0x500045381e14]
  | 11 => #[0x530049391e13,0x43003a391e12,0x48003f3a1e11,0x36002f3a1e10,0x1a00133a1d0f,0x3c00353b1d0f,0x2800223b1d0e,0x3b1d0d,0x33002e3c1d0d,0x1d00193c1d0c,0x3c1d0b,0x3c1d0a,0x1600133d1d0a,0x3d1d09,0x3d1d08,0x3d1c07,0x3e1c07,0x3e1c06,0x3e1c05,0x3e1c04,0x3f1c03,0x3f1c02,0x3f1c01,0x3f1c00,0x3f1b00,0x401b00,0xe000d401b01,0x190018401b02,0x230022401b03,0x2c002b401b04,0x350034401b05,0x3e003c401b06,0x470044401b07,0x460044401a07,0x4e004c401a08,0x4400403f1a09,0x4e00493f1a0a,0x5700523f1a0b,0x60005a3f1a0c,0x6900623f1a0d,0x71006a3f1a0e,0x7900713f1a0f,0x6b00633e190f,0x74006b3e1910,0x7d00723e1911,0x85007a3e1912,0x8d00813e1913,0x9600873e1914,0x8b007d3d1914,0x9400843d1915,0x9c008b3d1916,0x9b00893c1917,0x9900873c1817,0xa1008d3c1818,0xaa00943c1819,0xa900923b181a,0xb100983b181b,0xb100973a181c,0xb9009d3a181d,0xc100a33a181e,0xba009c39181e,0xc0009f39171f,0xc800a5391720,0xc800a4381721]
  | 12 => #[0xd100aa381722,0xc900a3371722,0xd100a9371723,0xcf00a5371623,0xd300a9361724,0xdb00ae361725,0xd100a4351625,0xd900aa351626,0xe100af351627,0xdb00a9341627,0xe300af341628,0xdc00a9331628,0xe500ae331629,0xde00a9321629,0xe300a932152a,0xeb00af32152b,0xe500a931152b,0xed00ae31152c,0xe700a930152c,0xef00ae30152d,0xe900a92f152d,0xf100ae2f152e,0xf300ae2e152f,0xe900a32d142f,0xf200a82d1430,0xfa00ad2d1431,0xf400a82c1431,0xf600a92b1432,0xf900a92a1433,0xfb00a9291434,0xf500a4281434,0xf0009e281334,0xf900a3281335,0xf3009e271335,0xfc00a3271336,0xf6009e261336,0xff00a3261337,0xf9009f251337,0xf30097251237,0x10100a3251338,0xfb009f241338,0xef0093231238,0xf90098231239,0xf20093221239,0xfc009822123a,0xf5009421123a,0xf9009420123b,0xf2008d20113b,0xec00881f113b,0xf5008d1f113c,0xef00891e113c,0xe800841d113c,0xf200891d113d,0xec00851c113d,0xdd00771b103d,0xe7007d1b103e,0xe000781a103e,0xda007319103e,0xd1006a190f3e,0xdd007418103f,0xd4006b180f3f,0xcd0066170f3f,0xc50061160f3f,0xbb0057160e3f]
  | 13 => #[0xb20052150e3f,0xaa004c140e3f,0xa10046130e3f,0x93003b130d3f,0x840033130d3e,0x78002b120d3e,0x65001f120c3e,0x4f0015120c3d,0x300008120c3c,0x120b3c,0x120b3b,0x130b3b,0x130b3a,0x140b39,0x140a39,0x140a38,0x150a38,0x150a37,0x160a36,0x160936,0x160a35,0x170935,0x170934,0x180934,0x180933,0x190932,0x190831,0x1a0831,0x1a0830,0x1b0830,0x1b082f,0x1c082e,0x1c072e,0x1c082d,0x1d082d,0x1d072c,0x1e072c,0x1e072b,0x1f072a,0x1f0729,0x200729,0x200728,0x200628,0x210627,0x220626,0x230625,0x230624,0x240624,0x240623,0x250622,0x250521,0x260521,0x270520,0x27051f,0x28051e,0x29051d,0x29041c,0x2a041c,0x2a041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0417]
  | 14 => #[0x2e0416,0x2e0415,0x2f0315,0x2f0314,0x300314,0x300313,0x310312,0x320311,0x320310,0x330210,0x33030f,0x34030e,0x34020d,0x35020d,0x35020c,0x36020c,0x36020b,0x37020a,0x380209,0x390208,0x390108,0x390107,0x3a0106,0x3b0105,0x3c0104,0x3c0103,0x3d0103,0x3d0002,0x3e0101,0x3f0000,0x400000,0x400001,0x380038410001,0x380038410002,0x4f004f420003,0x4f004f420004,0x610061430005,0x610061430006,0x700070440006,0x700070440007,0x700070440008,0x7d007d450008,0x7d007d450009,0x7d007d45000a,0x89008946000a,0x89008946000b,0x89008946000c,0x94009447000d,0x94009447000e,0x9e009e48000f,0x9e009e480010,0xa800a8490011,0xa800a8490012,0xb100b14a0013,0xb100b14a0014,0xb100b14a0015,0xb900b94b0016,0xb900b94b0017,0xb900b94b0018,0xc200c24c0019,0xc200c24c001a,0xc200c24c001b,0xc200c24c001c,0xca00ca4d001d]
  | 15 => #[0xca00ca4d001e,0xca00ca4d001f,0xca00ca4d0020,0xca00ca4d0021,0xd100d14e0021,0xd100d14e0022,0xd100d14e0023,0xd100d14e0024,0xd100d14e0025,0xd100d14e0026,0xd100d14e0027,0xd100d14e0028,0xd100d14e0029,0xd100d14e002a,0xd100d14e002b,0xd100d14e002c,0xd100d14e002d,0xca00ca4d002d,0xca00ca4d002e,0xca00ca4d002f,0xca00ca4d0030,0xca00ca4d0031,0xc200c24c0031,0xc200c24c0132,0xc200c24c0032,0xc200c24c0133,0xc200c24c0134,0xb900b94b0134,0xb900b94b0135,0xb100b14a0135,0xee00b14a0236,0xef00b14a0237,0xed00a8490237,0xee00a8490238,0xec009e480238,0x110009e480339,0xeb0094470239,0x10f009447033a,0x10c008946033a,0x10e008946033b,0x10c007d45033b,0x126007d45043c,0x123007044043c,0x120006143043c,0x122006143043d,0x11f004f42043d,0x11f003a41043e,0x132004841053e,0x12f004840053e,0x12b00483f053e,0x12f00483f053f,0x12b00483e053f,0x13b00563e063f,0x13700563d063f,0x13300563c063f,0x13000553b063f,0x12c00553a063f,0x135006239073f,0x131006238073f,0x12d006137073f,0x129006136073f,0x134006e36083f,0x120006035073e,0x12b006d35083e]
  | 16 => #[0x127006c34083e,0x122006b33083e,0x118006932083d,0x123007632093d,0x11e007431093d,0x118007431093c,0x113007230093c,0x11d007e300a3c,0x112007b2f0a3b,0x108006f2f093b,0x10c00792e0a3b,0x10600772e0a3a,0xfa00732d0a39,0x102007e2d0b39,0xfb007c2d0b38,0xf600792c0b38,0xee00772c0b37,0xe100702b0b36,0xd9006d2b0b35,0xe100772b0c35,0xd900742b0c34,0xd2006f2a0c34,0xc9006c2a0c33,0xc100672a0c32,0xbf006c2a0d31,0xae005e2a0c30,0xb600672a0d30,0xac00612a0d2f,0x990054290d2e,0xa2005b2a0d2e,0x9800552a0d2d,0x8d004d290d2d,0x8a004e290e2c,0x9400562a0e2c,0x88004f2a0e2b,0x7c00462a0e2a,0x6e003d2a0e29,0x5f00322a0e28,0x4d00252a0e27,0x3600162a0e26,0x4300202a0f26,0x57002f2b0f26,0x4300202b0f25,0x27000d2b0f24,0x2b0f23,0x2b0f22,0x2c0f22,0x2c1021,0x2c1020,0x2c0f20,0x2c101f,0x2d101f,0x2d101e,0x2d101d,0x2e101c,0x2e101b,0x2e111a,0x2f111a,0x2f1119,0x2f1118,0x301117,0x311116,0x311115,0x321114]
  | 17 => #[0x321113,0x321213,0x331212,0x331211,0x331210,0x341210,0x34120f,0x35120f,0x35120e,0x35120d,0x36130d,0x36130c,0x37120b,0x37130b,0x38130a,0x381309,0x391308,0x391307,0x3a1307,0x3a1306,0x3b1405,0x3c1404,0x3c1403,0x3d1403,0x3d1402,0x3e1401,0x3e1400,0x3f1400,0x401400,0xd000d401401,0xd000d401501,0x380038411502,0x4f004f421503,0x540052421504,0x660064431505,0x760074441506,0x850082451507,0x890085451508,0x960092461509,0x970092461609,0xa3009e47160a,0xa800a147160b,0xaf00a948160b,0xb400ac48160c,0xbf00b649160d,0xc400ba49160e,0xca00c04a160e,0xcf00c34a160f,0xd000c44a170f,0xda00cd4b1710,0xde00cf4b1611,0xe500d64c1711,0xe900d94c1712,0xf300e14d1713,0xfd00e84e1714,0x10200eb4e1715,0x10700f04f1715,0x10b00f24f1716,0x10c00f44f1816,0x11600fb501817,0x11f0101511818,0x1240104511819,0x12d010952181a,0x136010f53181b]
  | 18 => #[0x13f011454181c,0x144011554181d,0x14c011955181e,0x14e011e55191e,0x152011f55191f,0x156012256191f,0x15b0123561920,0x15f0126571920,0x1640127571921,0x16c012a581922,0x171012b581923,0x174012c591923,0x179012d591924,0x18301365a1a25,0x18801365a1a26,0x18b01375b1a26,0x19001385b1a27,0x19801395c1a28,0x19d01395c1a29,0x1a0013a5d1a29,0x1a5013a5d1a2a,0x1ad013b5e1a2b,0x1af01435e1b2b,0x1b401435e1b2c,0x1b701445f1b2c,0x1bc01445f1b2d,0x1c101445f1b2e,0x1c40144601b2e,0x1c90144601b2f,0x1d10144611b30,0x1d8014d611c31,0x1e0014e621c32,0x1e5014e621c33,0x1ea014e621c34,0x1ed014e631c34,0x1f2014e631c35,0x1f40157631d35,0x1fc0157641d36,0x2010157641d37,0x2060157641d38,0x20b0157641d39,0x20d015f641e39,0x2150160651e3a,0x2130160641e3a,0x21a0160651e3b,0x2180160641e3b,0x21f0160651e3c,0x21d0160641e3c,0x2200168641f3c,0x2250168641f3d,0x22a0168641f3e,0x2280168631f3e,0x22b017063203e,0x228017062203e,0x22e017062203f,0x22b017061203f,0x22e017861213f,0x22c017860213f,0x22901785f213f,0x22701775e213f,0x22a017f5e223f,0x227017f5d223f,0x222017e5d223e,0x21f017e5c223e]
  | 19 => #[0x21d017d5b223e,0x21b017c5a223e,0x21701835a233d,0x215018259233d,0x212018158233d,0x20c018058233c,0x20a017f57233c,0x207017e56233c,0x201017d56233b,0x204018356243b,0x201018255243b,0x1f8017f54243a,0x1f6017e53243a,0x1f0017d532439,0x1ed017b522439,0x1e70179522438,0x1e40178512438,0x1e6017d512538,0x1dd0179502537,0x1db0174502437,0x1d70177502536,0x1d401754f2536,0x1cb01714e2535,0x1c2016c4d2534,0x1bf016a4c2534,0x1b801674c2533,0x1af01624b2532,0x1b101664b2632,0x1a701604a2631,0x1a1015d4a2630,0x19d015a492630,0x197015749262f,0x193015448262f,0x18d015048262e,0x186014d48262d,0x183014a47262d,0x184014d47272d,0x17e014947272c,0x17a014646272c,0x174014146272b,0x169013a45272a,0x1620136452729,0x15f0132442729,0x158012e442728,0x1510129442727,0x14d0125432727,0x1460121432726,0x1470123432826,0x141011e432825,0x1340113422724,0x1350115422824,0x12e010f422823,0x1230106412822,0x11c0100412821,0x11400fb412820,0x11000f6402820,0x10800f040281f,0x10100eb40281e,0xfb00e640291d,0xed00da3f291c,0xe500d43f291b,0xde00cd3f291a,0xd600c73f2919,0xc700b93e2918]
  | 20 => #[0xbf00b23e2917,0xb700ab3e2916,0xaf00a43e2a15,0xa7009d3e2a14,0x9d00943e2913,0x9e00953e2a13,0x95008d3e2a12,0x8c00853e2a11,0x83007d3e2a10,0x7a00743e2a0f,0x62005d3d2a0e,0x6600623e2a0d,0x5c00583e2a0c,0x50004d3e2a0b,0x51004e3e2b0b,0x4500423e2b0a,0x3700343e2b09,0x2600243e2b08,0x3e2b07,0x3e2b06,0x3e2b05,0x3e2b04,0x3e2b03,0x3f2b03,0x3f2b02,0x3f2b01,0x403000,0xf000f403001,0x1b001b403002,0x260026403003,0x310030403004,0x4e004d413005,0x550054413006,0x5d005c413007,0x650063413008,0x71006f423008,0x780076423009,0x80007d42310a,0x87008342300b,0x90008d43310b,0x97009443310c,0x9e009a43310d,0xa500a043310e,0xad00a844310e,0xb400ae44310f,0xbb00b5443110,0xc200bb453110,0xc800c1453111,0xcf00c7453112,0xdc00d3463113,0xe300d9463114,0xef00e4473115,0xf500ea473116,0xf600eb473216,0x10200f6483217,0x10800fb483218,0x1140106493219,0x11a010b49321a,0x12501154a321b,0x12c011a4a321c,0x13701244b321d,0x141012d4c321e,0x14801324c321f,0x152013b4d3220]
  | 21 => #[0x15d01454e3321,0x16301484e3222,0x167014d4f3322,0x16e01524f3323,0x178015a503324,0x1820162513325,0x1880167513326,0x18c016a523326,0x192016e523327,0x19c0176533328,0x1a2017a533329,0x1a5017d543329,0x1af018455332a,0x1b5018855332b,0x1c0019156342c,0x1c8019657332d,0x1c9019857342d,0x1cc019a58342d,0x1d2019e58342e,0x1db01a559342f,0x1e501ab5a3430,0x1ee01b15b3431,0x1f401b45b3432,0x1f701b65c3432,0x1fd01ba5c3433,0x20001bc5d3433,0x20601bf5d3434,0x20901c15e3434,0x20a01c45e3534,0x21101c75e3535,0x21201c65f3435,0x21301c95f3535,0x21c01ce603536,0x22501d3613537,0x22b01d6613538,0x22e01d8623538,0x23701dc633539,0x23f01e064353a,0x24201e265353a,0x24801e465353b,0x24a01e566353b,0x24c01e966363b,0x25201eb66363c,0x25401ed67363c,0x25b01ef67363d,0x25d01f068363d,0x25f01f169363d,0x26601f369363e,0x26801f56a363e,0x27001f86b363f,0x27201fc6b373f,0x27401fd6c373f,0x26e01fb6c373e,0x26c01fa6b373e,0x26f01ff6c383e,0x26d01fd6b383e,0x26701fb6b383d,0x26501fa6a383d,0x25e01f86a383c,0x25601f469383b,0x24f01f269383a,0x24d01f068383a,0x24701ed683839,0x24401ec673839]
  | 22 => #[0x23e01e9673838,0x23d01ea663938,0x23701e7663937,0x23501e5663837,0x22e01e2653936,0x22501dd643935,0x21c01d8633934,0x21601d5633933,0x21301d3623933,0x20d01cf623932,0x20a01cd613932,0x20401c9613931,0x20101c7603931,0x1fb01c3603930,0x1f801c15f3930,0x1f201bd5f392f,0x1e901b75e392e,0x1e001b15d392d,0x1d901ac5d392c,0x1d601aa5c392c,0x1cd01a35b392b,0x1c801a05b3a2a,0x1c5019e5a3a2a,0x1be01985a3929,0x1bf01995a3a29,0x1b50192593a28,0x1ac018b583a27,0x1a20183573a26,0x199017b563a25,0x1920177563a24,0x189016f553a23,0x185016b543a23,0x17f0167543a22,0x175015e533a21,0x16f0159533a20,0x16b0156523a20,0x1650151523a1f,0x15b0148513a1e,0x151013f503a1d,0x14b013a503a1c,0x14001314f3a1b,0x13a012c4f3a1a,0x13601284e3a1a,0x12b011e4d3a19,0x12501194d3a18,0x11a010f4c3a17,0x11401094c3a16,0x10f01054b3a16,0x10800ff4b3a15,0xfd00f44a3a14,0xf700ef4a3a13,0xf200ea493b13,0xeb00e4493b12,0xdf00d8483a11,0xdf00d9483b11,0xd900d3483b10,0xcc00c7473b0f,0xc600c1473b0e,0xbf00bb463b0e,0xb800b5463b0d,0xab00a7453b0c,0xa400a1453b0b,0x950093443b0a,0x8f008d443b09]
  | 23 => #[0x7e007d433b08,0x780076433b07,0x710070433b06,0x650064423b06,0x5e005e423b05,0x480047413b04,0x400040413b03,0x1c001c403b02,0xf000f403b01,0x3e3b02,0x3e3b03,0x3d3b04,0x3d3b05,0x3c3b06,0x3c3b07,0x3c3b08,0x3b3b08,0x3b3b09,0x3b3b0a,0x3b3b0b,0x3a3b0c,0x1900163a3b0d,0x3700333a3b0e,0x4b00473a3c0f,0x340030393c0f,0x480044393b10,0x5a0055393c11,0x690063393c12,0x76006f393b13,0x770070393c13,0x83007c393c14,0x84007c383c15,0x910088383c16,0x9c0093383c17,0xa7009d383c18,0xb200a7383c19,0xbc00b0383c1a,0xc600ba383c1b,0xd000c3383c1c,0xda00cb383c1d,0xe400d4383c1e,0xed00dc383c1f,0xf600e5383c20,0xff00ed383c21,0x10900f5383c22,0x10e00fa393c22,0x1170102393c23,0x1200109393c24,0x1280110393c25,0x1310118393c26,0x13e01243a3c27,0x147012a3a3c28,0x14f01313a3c29,0x15701383a3c2a,0x15c013c3b3c2a,0x16401433b3c2b,0x16c01493b3c2c,0x17801543c3c2d,0x180015a3c3c2e,0x184015e3d3c2e,0x18c01643d3c2f,0x194016a3d3c30,0x198016d3e3c30,0x1a001733e3c31]
  | 24 => #[0x1a801793e3c32,0x1ab017c3f3c32,0x1b70185403c33,0x1dc01af5b3b2d,0x1cc01a45a3b2b,0x1c0019b5a3b29,0x1bc0198593b29,0x1b60194593b28,0x1b0018f593b27,0x1a60187583b26,0x1a00183583b25,0x197017b573b24,0x1900176573b23,0x18d0173563b23,0x187016e563b22,0x181016a563b21,0x17d0166553b21,0x1770161553b20,0x16d0159543b1f,0x1670154543b1e,0x161014f543b1d,0x15d014b533b1d,0x1570146533b1c,0x14d013e523b1b,0x1470139523b1a,0x13d0130513b19,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15,0x11101094e3b14,0x10700ff4d3b13,0x10100fa4d3b12,0xfc00f44c3b12,0xf600ef4c3b11,0xf000ea4b3b11,0xea00e54b3b10,0xdf00da4a3b0f,0xd900d44a3b0e,0xcd00c9493b0d,0xc000bd483b0c,0xc000bd483a0c,0xba00b8483b0b,0xad00ab473b0a,0xad00ab473a0a,0xa0009e463a09,0x9a0098463a08,0x910090453a08,0x8c008a453a07,0x7c007b443a06,0x6b006a433a05,0x660065433a04,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0x3d3a01,0x3d3a02,0x3c3a03,0x3b3a04,0x3b3a05,0x3a3a05,0x3a3a06,0x393a07]
  | 25 => #[0x393a08,0x383a08,0x383a09,0x373a0a,0x363a0b,0x363a0c,0x353a0c,0x353a0d,0x34390d,0x343a0e,0x333a0f,0x333910,0x323910,0x40003323911,0xa0007313912,0x10000b303913,0x15000e303914,0x15000e2f3914,0x1a00122f3915,0x1a00122e3915,0x1f00152e3916,0x2300182d3917,0x28001b2c3918,0x2c001e2c3919,0x3000212b391a,0x3400242a391b,0x3700262a391c,0x37002629391c,0x3b002929391d,0x49003b29391e,0x3e002b28391e,0x51004228391f,0x580049273920,0x6e005e273921,0x730061263822,0x750063263922,0x870075263923,0x8b0077253824,0x9c0086253825,0xa1008b243826,0xb00099243827,0xa70090233827,0xb6009d233828,0xc400aa233829,0xca00ae22382a,0xd700ba22382b,0xe300c522382c,0xdc00be21382c,0xe900c921382d,0xf500d321382e,0x10100de21382f,0x10600e2203830,0x10400df203730,0x11200eb203831,0x11000e9203731,0x11b00f2203732,0x12600fb203733,0x1310104203734,0x13b010d203735,0x1460115203736,0x150011d203737,0x15a0125203738,0x164012d203739,0x1690131213739]
  | 26 => #[0x172013821373a,0x170013621363a,0x17a013d21363b,0x17e014122363b,0x188014822363c,0x195015223363d,0x199015524363d,0x1a2015c24363e,0x1a6015f25363e,0x1aa016326363e,0x1a8016026353e,0x1b1016626353f,0x1b5016927353f,0x1b8016c28353f,0x1bc016f29353f,0x1c001722a353f,0x1c301752b353f,0x1c701782c353f,0x1c801782d343f,0x1ca017b2d353f,0x1cc017b2e343f,0x1c701792f343e,0x1ca017c30343e,0x1ce017f31343e,0x1c9017d32343d,0x1cc018033343d,0x1c8017d34343c,0x1c6017a34333c,0x1cb018035343c,0x1c9017d35333c,0x1cd018036333c,0x1c4017b36333b,0x1c8017e37333b,0x1c4017c38333a,0x1c7017f39333a,0x1bf017a393339,0x1c3017d3a3339,0x1bb01783a3338,0x1be017b3b3338,0x1b701763b3337,0x1b801773c3237,0x1ba01793c3337,0x1b201743c3336,0x1b401753d3236,0x1ad01703d3235,0x1b001733e3235,0x1a9016e3e3234,0x1ac01713f3234,0x1a5016c3f3233,0x1a1016b403232,0x19a0166403231,0x19d0169413231,0x1960164413230,0x18e015e41322f,0x190015f42312f,0x189015a42312e,0x185015843312d,0x17e015343312c,0x17a015144312b,0x173014c44312a,0x16c0147443129,0x1690145453128,0x160013e453027,0x1610140453127]
  | 27 => #[0x15a013b453126,0x1520134453025,0x1560137463025,0x14f0132463024,0x148012d463023,0x1410127463022,0x13a0122463021,0x134011c463020,0x12d011746301f,0x126011146301e,0x11f010c46301d,0x118010646301c,0x1170105462f1c,0x1100100462f1b,0x10a00fa462f1a,0x10300f4462f19,0xfc00ef462f18,0xf500e9462f17,0xef00e3462f16,0xe800dd462f15,0xe100d8462f14,0xdb00d2462f13,0xce00c6452f12,0xce00c5452e12,0xc700c0452e11,0xc000ba452e10,0xba00b4452e0f,0xb300ae452e0e,0xac00a7442e0e,0xa500a1442e0d,0x9f009b442e0c,0x980095442e0b,0x890086432e0a,0x820080432e09,0x7c007a432e08,0x750074432e07,0x690068422d07,0x630062422d06,0x5d005c422d05,0x570056422d04,0x460045412d04,0x3f003f412d03,0x1b001b402d02,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d01,0x3e2d02,0x3d2c02,0x3d2c03,0x3d2c04,0x3c2c04,0x3c2c05,0x3b2c06,0x3b2c07,0x3a2c07,0x3a2c08,0x392c09,0x392c0a,0x382c0a,0x382c0b,0x372c0c,0x372c0d,0x362b0d]
  | 28 => #[0x362b0e,0x352b0f,0x342b10,0x342b11,0x332b11,0x332b12,0x322b12,0x322b13,0x312b14,0x312b15,0x302b15,0x302b16,0x2f2b17,0x2e2a17,0x2e2a18,0x2d2a19,0x2d2a1a,0x2c2a1a,0x2c2a1b,0x2b2a1c,0x2a2a1c,0x2a2a1d,0x292a1e,0x2b001c292a1f,0x28291f,0x340024282a20,0x272a20,0x370025272921,0x70001262921,0x3f002c262922,0x470033252923,0x4f0039242924,0x570040232925,0x5e0046222926,0x65004c212927,0x7a005e212928,0x68004d202828,0x7c005f202829,0x8300641f282a,0x9400731f282b,0x8900691e282b,0x9a00781e282c,0x8f006e1d282c,0xa0007c1d282d,0xa600811c282e,0xa2007d1c272e,0xb5008d1c282f,0xac00851b282f,0xa800811b272f,0xb7008e1b2730,0xae00851a2730,0xbd00921a2731,0xb5008a192731,0xc30096192732,0xd100a1192733,0xc9009a182733,0xd600a5182734,0xcf009e172734,0xd900a5172635,0xde00a9162636,0xeb00b3162637,0xe400ad152637,0xf100b7152638,0xea00b1142638]
  | 29 => #[0xf700ba142639,0xf300b6142539,0xec00b0132539,0xf900ba13253a,0x10500c313253b,0xff00bd12253b,0x10b00c612253c,0x10700c112243c,0x10500c111253c,0x10100bc11243c,0x10c00c511243d,0x10600c010243d,0x11200c810243e,0x10e00c310233e,0x11a00cc10233f,0x11600c710223f,0x11100c110213f,0x10500b910213e,0x10c00be11213e,0x11100c312213e,0x10600bb12213d,0x10200b612203d,0x10800bb13203d,0x10200b814203c,0x10800be15203c,0xfd00b515203b,0x10300bb16203b,0xff00b6161f3b,0x10500bb171f3b,0xfa00b3171f3a,0x10000b8181f3a,0xf500b0181f39,0xfb00b6191f39,0xf600b31a1f38,0xeb00ab1a1f37,0xed00ac1b1e37,0xf400b11c1e37,0xe900a91c1e36,0xef00af1d1e36,0xe400a71d1e35,0xeb00ad1e1e35,0xdf00a41e1e34,0xe600aa1f1e34,0xdb00a21f1e33,0xde00a3201d33,0xda00a1211d32,0xce0099211d31,0xd6009f221d31,0xd2009d231d30,0xc60094231d2f,0xce009b241d2f,0xca0099251d2e,0xc60095251c2e,0xc30093261c2d,0xbf0091271c2c,0xbc0090281c2b,0xb9008e291c2a,0xb6008d2a1c29,0xaa00842a1c28,0xb000882b1b28,0xa4007e2b1b27,0xa1007d2c1b26,0x9f007c2d1b25,0x9d007c2e1b24]
  | 30 => #[0x9100722e1b23,0x9b007b2f1b23,0x8f00712f1b22,0x8d0071301b21,0x8a006d301a21,0x88006d311a20,0x7c0062311a1f,0x87006d321a1f,0x7b0063321a1e,0x7a0063331a1d,0x6d0058331a1c,0x7a0064341a1c,0x6d0059341a1b,0x6d005a351a1a,0x6a005735191a,0x5c004b351919,0x5e004d361918,0x4e003f361917,0x5f0050371917,0x510043371916,0x540046381915,0x440038381914,0x48003d391913,0x37002d391912,0x34002a391812,0x3b00323a1811,0x26001e3a1810,0x3a180f,0x32002a3b180f,0x1900123b180e,0x3b180d,0x2a00243c180d,0x900053c180c,0x3c180b,0x3c180a,0x3d170a,0x3d1709,0x3d1708,0x3d1707,0x3e1707,0x3e1706,0x3e1705,0x3e1604,0x3e1704,0x3f1703,0x3f1602,0x3f1601,0x3f1600,0x401600,0xd000d401601,0x170017401502,0x210021401503,0x2a0029401504,0x330032401505,0x3b0039401506,0x440041401507,0x4c0048401508,0x40003c3f1509,0x4900453f150a,0x4800443f140a,0x52004c3f140b,0x5a00543f140c,0x63005b3f140d,0x6b00623f140e]
  | 31 => #[0x7300693f140f,0x65005c3e140f,0x6e00633e1410,0x76006a3e1411,0x7f00713e1412,0x7d006f3e1312,0x8500753e1313,0x8d007b3e1314,0x8200713d1314,0x8a00773d1315,0x92007e3d1316,0x90007a3c1317,0x8e00773c1217,0x9800813c1318,0xa000863c1319,0x9e00833c1219,0x9c00803b121a,0xa400863b121b,0xa300843a121c,0xab008a3a121d,0xb3008f3a121e,0xab008739121e,0xb0008939111f,0xb8008e391120,0xb8008c381121,0xc00091381122,0xb8008a371122,0xc0008f371123,0xc0008e361124,0xc80093361125,0xc1008d351125,0xbd0087351025,0xc5008c351026,0xcd0090351027,0xc5008b341027,0xce008f341028,0xc60089331028,0xce008e331029,0xc70088321029,0xcb0086320f2a,0xcf008d32102a,0xd7009232102b,0xcc0085310f2b,0xd4008a310f2c,0xcd0084300f2c,0xd50089300f2d,0xce00842f0f2d,0xd600882f0f2e,0xd800872e0f2f,0xcb007b2d0e2f,0xd3007f2d0e30,0xdb00832d0e31,0xd5007e2c0e31,0xd6007e2b0e32,0xd8007d2a0e33,0xda007d290e34,0xd30078280e34,0xcb006f280d34,0xd40073280d35,0xcd006f270d35,0xd60073270d36,0xcf006e260d36,0xd80073260d37,0xd1006e250d37]
  | 32 => #[0xc80065250c37,0xda0072250d38,0xd3006e240d38,0xc30060230c38,0xcc0064230c39,0xc5005f220c39,0xce0064220c3a,0xc7005f210c3a,0xc9005f200c3b,0xbe0055200b3b,0xb600501f0b3b,0xc000551f0b3c,0xb800501e0b3c,0xb0004b1d0b3c,0xbb00501d0b3d,0xb3004b1c0b3d,0x9c003b1b0a3d,0xa800401b0a3e,0x9f003b1a0a3e,0x950036190a3e,0x83002a19093e,0x980036180a3f,0x86002a18093f,0x7a002417093f,0x6e001e16093f,0x52001116083f,0x3e000a15083f,0x1f000214083f,0x14073f,0x13073f,0x13073e,0x12073e,0x12063e,0x13063e,0x12063d,0x12063c,0x12053c,0x12053b,0x13053b,0x13053a,0x13043a,0x140439,0x140438,0x150438,0x150437,0x160436,0x160336,0x160335,0x170335,0x170334,0x180334,0x180333,0x180233,0x190332,0x190232,0x190231,0x1a0231,0x1a0230,0x1b0230,0x1b022f,0x1c022e,0x1c012e,0x1c012d,0x1d012d]
  | 33 => #[0x1d012c,0x1e012c,0x1e012b,0x1f012a,0x1f002a,0x1f0129,0x200129,0x200028,0x210027,0x220026,0x230025,0x230024,0x240024,0x240023,0x250022,0x250021,0x260021,0x270020,0x27001f,0x28001e,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2b001a,0x2b0019,0x2c0019,0x2c0018,0x2d0017,0x2e0016,0x2e0015,0x2f0015,0x2f0014,0x300014,0x300013,0x310012,0x320011,0x320010,0x330010,0x33000f,0x34000e,0x34000d,0x35000d,0x35000c,0x36000c,0x36000b,0x37000a,0x380009,0x390008,0x390007,0x3a0006,0x3b0005,0x3c0004,0x3c0003,0x3d0003,0x3e0001,0x94009447010d,0x94009447010e,0x9e009e48010f,0x9e009e480110,0xa800a8490111,0xa800a8490112,0xb100b14a0113,0xb100b14a0114]
  | 34 => #[0xbd00b14a0214,0xbf00b14a0215,0xc700b94b0216,0xc900b94b0217,0xca00b94b0218,0xd100c24c0219,0xde00c24c031a,0xe000c24c031b,0xd500c24c021b,0xe300c24c031c,0xea00ca4d031d,0xec00ca4d031e,0xee00ca4d031f,0xf100ca4d0320,0xfd00ca4d0421,0x10100d14e0421,0x10400d14e0422,0x10700d14e0423,0x10900d14e0424,0x10c00d14e0425,0x10e00d14e0426,0x11100d14e0427,0x11b00d14e0527,0x11e00d14e0528,0x12100d14e0529,0x12300d14e052a,0x12600d14e052b,0x13000d14e062b,0x13300d14e062c,0x13600d14e062d,0x13200ca4d062d,0x13500ca4d062e,0x13900ca4d062f,0x13c00ca4d0630,0x13f00ca4d0631,0x14500c24c0731,0x14800c24c0732,0x14c00c24c0733,0x14f00c24c0734,0x14c00b94b0734,0x15800b94b0835,0x14c00b14a0735,0x15800b14a0836,0x15c00b14a0837,0x15900a8490837,0x15d00a8490838,0x159009e480838,0x162009e480938,0x166009e480939,0x1630094470939,0x167009447093a,0x164008946093a,0x168008946093b,0x170008b460a3b,0x16d008b450a3b,0x164007e45093b,0x171008b450a3c,0x16e008b440a3c,0x16b008b430a3c,0x16f008b430a3d,0x16c008b420a3d,0x1740097420b3d,0x1750097410b3e,0x1720097400b3e]
  | 35 => #[0x16e00973f0b3e,0x17300973f0b3f,0x17000973e0b3f,0x17700a33e0c3f,0x17400a33d0c3f,0x17000a23c0c3f,0x16c00a23b0c3f,0x17300ad3b0d3f,0x17000ad3a0d3f,0x16800a13a0c3f,0x16c00ac390d3f,0x16800ab380d3f,0x16400aa370d3f,0x16700b4360e3f,0x15d00b2350e3e,0x15900b1340e3e,0x15500b0330e3e,0x14b00ad320e3d,0x15100b7320f3d,0x14c00b5310f3d,0x14600b4310f3c,0x14200b2300f3c,0x14700bb30103c,0x13c00b72f103b,0x13600ae2f0f3b,0x13700b42e103b,0x13000b22e103a,0x12400ad2d1039,0x12a00b52d1139,0x12300b22d1138,0x11d00af2c1138,0x11600ac2c1137,0x10900a52b1136,0x10100a12b1135,0x10600a92b1235,0xfe00a42b1234,0xf800a02a1234,0xef009b2a1233,0xe600972a1232,0xe200982a1331,0xd4008c2a1230,0xd900932a1330,0xd0008d2a132f,0xbf008029132e,0xc600872a132e,0xbc00802a132d,0xb4007929132d,0xae007829142c,0xb7007f2a142c,0xac00772a142b,0xa1006f2a142a,0x9500662a1429,0x89005d2a1428,0x7b00522a1427,0x6c00462a1426,0x72004d2a1526,0x7e00582b1526,0x70004c2b1525,0x60003f2b1524,0x4c002f2b1523,0x33001a2b1522,0x4b002e2c1522,0x31001a2c1521,0x2c1520]
  | 36 => #[0x2c161f,0xc00022d161f,0x2d161e,0x2d161d,0x2e161c,0x2e161b,0x2e161a,0x2f171a,0x2f1719,0x2f1618,0x2f1718,0x301717,0x311716,0x311715,0x321714,0x321713,0x321813,0x331812,0x331811,0x331810,0x341810,0x34180f,0x35180f,0x35180e,0x35180d,0x36180d,0x36180c,0x37180b,0x37190b,0x38190a,0x381909,0x391908,0x391907,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1a03,0x3d1a02,0x3e1a01,0x3e1a00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a02,0x50004f421a03,0x540054421b04,0x670066431b05,0x770076441b06,0x860084451b07,0x8b0088451b08,0x980095461b09,0xa500a1471b0a,0xaa00a5471b0b,0xb200ac481b0b,0xb700b0481c0c,0xc200bb491c0d,0xc700bf491c0e,0xce00c54a1c0e,0xd200c94a1c0f,0xdd00d34b1c10,0xe200d64b1c11,0xe800dc4c1c11]
  | 37 => #[0xed00df4c1c12,0xf700e84d1c13,0x10200f24e1d14,0x10700f54e1d15,0x10c00fa4f1d15,0x11100fd4f1d16,0x11a0105501d17,0x124010c511d18,0x129010f511d19,0x1320116521d1a,0x13b011d531d1b,0x13c011f531e1b,0x1450125541e1c,0x14a0128541e1d,0x153012e551e1e,0x1580131551e1f,0x15c0134561e1f,0x1610136561e20,0x1650139571e20,0x16a013c571e21,0x1730141581e22,0x1790146581f23,0x17d0149591f23,0x182014b591f24,0x18a014f5a1f25,0x19001515a1f26,0x19301535b1f26,0x19801555b1f27,0x1a001585c1f28,0x1a601595c1f29,0x1aa01605d2029,0x1af01625d202a,0x1b801645e202b,0x1bd01665e202c,0x1c001675f202c,0x1c501685f202d,0x1ca01695f202e,0x1cd016a60202e,0x1d3016b60202f,0x1d4017160212f,0x1dc0173612130,0x1e20173612131,0x1ea0175622132,0x1ef0175622133,0x1f50176622134,0x1f9017d632234,0x1ff017e632235,0x207017f642236,0x20c017f642237,0x211017f642238,0x2140187642338,0x2190187642339,0x221018865233a,0x21f018764233a,0x226018865233b,0x224018864233b,0x226018f64243b,0x22e018f65243c,0x22c018f64243c,0x231018f64243d,0x237019064243e,0x239019764253e,0x237019663253e,0x235018f63243e]
  | 38 => #[0x235019662253e,0x23b019662253f,0x238019661253f,0x23b019c61263f,0x238019c60263f,0x236019b5f263f,0x234019a5e263f,0x23601a15e273f,0x23401a05d273f,0x22e019f5d273e,0x22b019e5c273e,0x229019d5b273e,0x227019c5a273e,0x221019b5a273d,0x22301a15a283d,0x220019f59283d,0x21e019a59273d,0x21e019e58283d,0x218019d58283c,0x215019b57283c,0x213019a56283c,0x20c019856283b,0x20a019755283b,0x201019454283a,0x203019854293a,0x200019753293a,0x1fa0194532939,0x1f70193522939,0x1f10190522938,0x1ee018f512938,0x1e5018a502937,0x1df0187502936,0x1de01894f2a36,0x1d201804e2935,0x1d401844e2a35,0x1cb017f4d2a34,0x1c8017c4c2a34,0x1c101794c2a33,0x1b801734b2a32,0x1ae016d4a2a31,0x1a701694a2a30,0x1a9016c4a2b30,0x1a50169492b30,0x19f0165492b2f,0x19b0163482b2f,0x195015e482b2e,0x18e015a482b2d,0x18b0157472b2d,0x1840153472b2c,0x1800150462b2c,0x179014b462b2b,0x16f0143452b2a,0x168013f452b29,0x166013d442c29,0x15f0138442c28,0x1580133442c27,0x1540130432c27,0x14d012b432c26,0x1460125432c25,0x13a011c422c24,0x1330116422c23,0x127010d412c22,0x1200107412c21,0x1190101412c20]
  | 39 => #[0x11500fe402d20,0x10e00f8402d1f,0x10600f2402d1e,0xff00ec402d1d,0xf100df3f2d1c,0xe900d93f2d1b,0xe200d23f2d1a,0xda00cb3f2d19,0xcb00be3e2d18,0xc200b63e2d17,0xba00af3e2d16,0xbb00b03e2e16,0xb200a83e2e15,0xaa00a13e2e14,0xa100993e2e13,0x9800913e2e12,0x8f00883e2e11,0x8600803e2e10,0x7d00773e2e0f,0x6500603d2e0e,0x6900643e2e0d,0x5e005a3e2e0c,0x53004f3e2e0b,0x5300503e2f0b,0x4700443e2f0a,0x3900373e2f09,0x2800273e2f08,0xc000b3e2f07,0x3e2f06,0x3e2f05,0x3e2f04,0x3e2f03,0x3f2f03,0x3f2f02,0x3f2f01,0x3f003f412c03,0x460045412c04,0x690068422c07,0x880085432d0a,0x980094442d0b,0x9e009a442d0c,0xa500a0442d0d,0xb300ae452d0e,0xb900b3452d0f,0xc700c0462d10,0xcd00c5462d11,0xd300cb462d12,0xd900d1472d12,0xe000d7472d13,0xe000d7472e13,0xec00e2482e14,0xf300e8482e15,0xfe00f2492e16,0x10400f7492e17,0x11001014a2e18,0x11601074a2e19,0x11b010b4b2e19,0x12101104b2e1a,0x12b01194c2e1b,0x132011e4c2e1c,0x13c01274d2e1d,0x143012d4d2f1e,0x14701314e2f1e,0x14d01364e2f1f]
  | 40 => #[0x158013e4f2f20,0x1610147502f21,0x168014b502f22,0x16b014f512f22,0x1710153512f23,0x17b015b522f24,0x1850162532f25,0x18b0166532f26,0x18e0169542f26,0x196016f543027,0x1990172553027,0x19f0176553028,0x1a8017d563029,0x1b2018457302a,0x1b8018857302b,0x1bb018a58302b,0x1c1018e58302c,0x1c4019159302c,0x1ca019459302d,0x1cd01975a302d,0x1d3019a5a302e,0x1d6019d5b302e,0x1dc01a05b302f,0x1de01a25b312f,0x1e701a85c3130,0x1e501a55c3030,0x1e901aa5d3130,0x1ef01ae5d3131,0x1f801b35e3132,0x20101b85f3133,0x20a01bd603134,0x21301c1613135,0x21b01c5623136,0x22601cd633237,0x22c01cf633238,0x22e01d1643238,0x23701d5653239,0x23f01d866323a,0x24801dc67323b,0x24a01dd68323b,0x25201e368333c,0x25001df68323c,0x25401e469333c,0x25d01e76a333d,0x26501e96b333e,0x26d01ec6c333f,0x25701ec69353c,0x25001ec68363b,0x24801e867363a,0x23f01e4663639,0x23601e0653638,0x23001dd653637,0x22e01db643637,0x22701d8643636,0x21f01d4633635,0x21c01d2623635,0x21601cf623634,0x21701d1623734,0x20e01cc613733,0x20501c6603732,0x1fc01c15f3731,0x1f301bb5e3730,0x1ea01b55d372f,0x1e401b15d372e]
  | 41 => #[0x1e101ae5c372e,0x1db01aa5c372d,0x1d801a85b372d,0x1d201a45b372c,0x1cf01a15a372c,0x1c8019d5a372b,0x1bf019659372a,0x1b6018f583729,0x1ad0189573828,0x1a30181563727,0x1a40182563827,0x19d017d563826,0x19a017a553826,0x1940176553825,0x18a016e543824,0x1800166533823,0x17a0161533822,0x177015e523822,0x1700159523821,0x1660150513820,0x15c014850381f,0x152013f4f381e,0x14c013a4f381d,0x14101304e381c,0x13b012b4e381b,0x13701274d381b,0x13001224d381a,0x12501184c3819,0x11b010f4b3918,0x11501094b3917,0x10900fe4a3816,0x10900ff4a3916,0x10300f94a3915,0xfe00f4493915,0xf700ef493914,0xeb00e4483913,0xe500de483912,0xd800d2473911,0xd200cc473910,0xc500c046390f,0xb700b345390e,0xb100ad45390d,0x9b009844390b,0x850083433909,0x6c006a423907,0x4f004e413905,0x3f3a01,0x3e3a04,0x3d3a06,0x3d3a07,0x3c3a09,0x3c3a0a,0x2c002a3c3a0b,0x22001f3b3a0c,0x3b00373b3a0d,0x4d00493b3a0e,0x5c00573b3a0f,0x6900643b3a10,0x6800623a3a11,0x75006f3a3a12,0x81007a3a3a13,0x8d00853a3a14,0x98008f3a3a15,0xa200993a3a16]
  | 42 => #[0xad00a43a3b17,0xb700ac3a3a18,0xb700ad3a3b18,0xc100b63a3b19,0xcb00bf3a3b1a,0xd400c73a3b1b,0xde00cf3a3b1c,0xe700d83a3b1d,0xed00de3b3b1d,0xf600e63b3b1e,0xff00ed3b3b1f,0x10700f53b3b20,0x11000fc3b3b21,0x11801043b3b22,0x121010b3b3b23,0x12601103c3b23,0x12e01173c3b24,0x136011e3c3b25,0x13f01253c3b26,0x14301293d3b26,0x14b01303d3b27,0x15301363d3b28,0x16001413e3b29,0x16801473e3b2a,0x170014d3e3b2b,0x17401513f3b2b,0x17b01573f3b2c,0x183015d3f3b2d,0x1870161403b2d,0x18f0167403b2e,0x192016a413b2e,0x19a0170413b2f,0x1a20176413b30,0x1a50179423b30,0x1ad017e423b31,0x1b70186433b32,0x1c0018e433c33,0x1c30190443c33,0x1c2018e443b33,0x1c90194443b34,0x1cb0196443c34,0x1d5019e453c35,0x1d4019b453b35,0x1d801a0463c35,0x1e001a5463c36,0x1e301a8473c36,0x1ea01ad473c37,0x1ed01af483c37,0x1f401b4483c38,0x1f701b6493c38,0x1ff01bb493c39,0x20101bd4a3c39,0x20b01c44b3c3a,0x21501ca4c3c3b,0x21801cc4d3c3b,0x22201d34e3c3c,0x22401d54f3c3c,0x22b01d94f3c3d,0x22e01db503c3d,0x23001dd513c3d,0x23a01e2523c3e,0x23d01e4533c3e,0x23f01e6543c3e,0x24f01f1583c3f]
  | 43 => #[0x25201f2593c3f,0x25401f45a3c3f,0x25601f65b3c3f,0x25201f45c3c3e,0x25401f65d3c3e,0x24d01f35d3c3d,0x25001f45e3c3d,0x24901f15e3c3c,0x24b01f35f3c3c,0x24401f05f3c3b,0x23e01ec5f3c3a,0x23701e95f3c39,0x23001e55f3c38,0x23301e7603c38,0x22901e25f3c37,0x22301de5f3c36,0x21c01da5f3c35,0x21601d75f3c34,0x20f01d35f3c33,0x20801cf5f3c32,0x20601cd5e3c32,0x1ff01c95e3c31,0x1f901c55e3c30,0x1f201c15e3c2f,0x1f001be5d3c2f,0x1e901ba5d3c2e,0x1e301b65d3c2d,0x1d901af5c3c2c,0x1d301ab5c3c2b,0x1ca01a45b3c2a,0x1c3019f5b3c29,0x1ba01985a3c28,0x1b401935a3c27,0x1ad018f5a3c26,0x1aa018c593c26,0x1a40187593c25,0x19b017f583c24,0x194017b583c23,0x18b0173573c22,0x185016e573c21,0x17b0166563c20,0x171015d553c1f,0x16b0158553c1e,0x1510142533c1b,0x137012b513c18,0x12d0122503c17,0x127011d503c16,0x11c01134f3c15,0x1c0014313b13,0x3000222e3b17,0x3400252d3b18,0x3800282d3b19,0x3c002a2c3b1a,0x40002d2b3b1b,0x4300332b3b1c,0x4400372a3a1d,0x6000522a3b1e,0x640055293a1f,0x780068293a20,0x7d006d283a21,0x8e007d283a22,0x940081273a23,0xa3008f273a24,0xa90094263a25]
  | 44 => #[0xb700a1263a26,0xc400ad263a27,0xbc00a5253a27,0xca00b1253a28,0xd700bc253a29,0xdc00c1243a2a,0xe800cb243a2b,0xf400d6243a2c,0x10000e0243a2d,0x10500e4233a2e,0x11000ed233a2f,0x11b00f7233a30,0x1260100233a31,0x12f0106233932,0x1310108233a32,0x13b0111233a33,0x139010f233933,0x1440117233934,0x14e011f233935,0x1580127233936,0x162012f233937,0x1660133243937,0x170013b243938,0x1790142243939,0x187014d25393a,0x191015425393b,0x195015726393b,0x19e015e26393c,0x19c015b26383c,0x1a2016127393c,0x1a9016527383d,0x1ad016928383d,0x1b9017229383e,0x1bd01752a383e,0x1c001782b383e,0x1c9017e2b383f,0x1cd01812c383f,0x1d001842d383f,0x1d401872e383f,0x1d7018a2f383f,0x1d501872f373f,0x1da018d30383f,0x1d8018a30373f,0x1dc018d31373f,0x1df019032373f,0x1e2019333373f,0x1de019034373e,0x1e1019335373e,0x1e4019636373e,0x1df019437373d,0x1e3019638373d,0x1e6019939373d,0x1de019439373c,0x1dc019139363c,0x1df01943a363c,0x1e301973b363c,0x1db01923b363b,0x1de01953c363b,0x1d601903c363a,0x1da01933d363a,0x1dd01963e363a,0x1d501913e3639,0x1d901943f3639,0x1d1018f3f3638]
  | 45 => #[0x1d40192403638,0x1cd018d403637,0x1c8018b413636,0x1c70188413536,0x1c20186423535,0x1bb0181423534,0x1be0184433534,0x1b7017f433533,0x1ba0182443533,0x1b2017d443532,0x1ab0178443531,0x1ae017b453531,0x1a70176453530,0x1a0017145352f,0x1a3017446352f,0x19c016f46352e,0x193016846342d,0x195016a46352d,0x191016847352c,0x190016647342c,0x189016147342b,0x181015c47342a,0x17e015a483429,0x1770155483428,0x170014f483427,0x169014a483426,0x1620145483425,0x15f0143493424,0x158013e493423,0x157013c493323,0x1510138493422,0x14a0132493321,0x143012c493320,0x13c012749331f,0x136012249331e,0x12f011c49331d,0x128011749331c,0x11d010d48331b,0x116010748331a,0x1100102483319,0x10900fc483318,0x10200f6483317,0xfc00f1483316,0xf500eb483315,0xef00e5473215,0xe900e0473214,0xe200da473213,0xdc00d4473212,0xcf00c8463211,0xc900c3463210,0xc200bd46320f,0xbc00b746320e,0xae00aa45320d,0xa800a445320c,0xa2009f45320b,0x93009044320a,0x93009044310a,0x8c008a443109,0x70006f433106,0x3a0039413102,0x3b3005,0x393008,0x37300b,0x36300d]
  | 46 => #[0x352f0e,0x342f0f,0x312f13,0x302f14,0x2f2f16,0x2e2f17,0x2d2e17,0x2d2e18,0x2c2e19,0x2b2e1a,0x2b2e1b,0x292e1c,0x292e1d,0x282e1e,0x272e1f,0x262e20,0x380027262e21,0x252d21,0x3c002a252d22,0x450032242d23,0x4e003a232d24,0x570041222d25,0x12f00e311273f,0x13400e812273f,0x13000e312263f,0x12b00e013263e,0x13000e514263e,0x12b00e215263d,0x12700dd15253d,0x12c00e216253d,0x12200da16253c,0x12700df17253c,0x12c00e418253c,0x12200dc18253b,0x12700e119253b,0x12400dd19243b,0x12200de1a253a,0x11f00da1a243a,0x11a00d71b2439,0x11f00dc1c2439,0x11500d41c2438,0x11a00d91d2438,0x11000d21d2437,0x11500d71e2437,0x11b00dc1f2437,0x11100d41f2436,0x10e00d01f2336,0x11300d5202336,0x10900ce202335,0x10f00d3212335,0x10400cb212334,0x10a00d1222334,0x10600ce232333,0x10200cc242332,0xf700c4242331,0xfb00c6252231,0xf700c4262230,0xec00bc26222f,0xf300c227222f,0xf900c828222f,0xef00c028222e,0xeb00be29222d,0xe800bc2a222c,0xe500b92a212c]
  | 47 => #[0xe200b72b212b,0xde00b52c212a,0xd400ad2c2129,0xdb00b42d2129,0xd100ac2d2128,0xd800b32e2128,0xce00aa2e2127,0xcb00a92f2126,0xbe009e2f2025,0xc600a5302025,0xbc009d302024,0xc400a4312024,0xb9009c312023,0xb7009b322022,0xad0092322021,0xb5009a332021,0xab0092332020,0xb4009a342020,0xa9009134201f,0xa7008f341f1f,0xa6008f351f1e,0x9c0086351f1d,0x91007c351f1c,0x9b0086361f1c,0x90007d361f1b,0x8f007d371f1a,0x850074371f19,0x850075381f18,0x79006b381f17,0x780069381e17,0x840075391e17,0x79006b391e16,0x6d0061391e15,0x7a006d3a1e15,0x6f00633a1e14,0x6300593a1e13,0x66005c3b1e12,0x5a00513b1e11,0x5e00563c1e10,0x51004a3c1d0f,0x43003d3c1d0e,0x4b00453d1d0d,0x3d00393d1d0c,0x2e00293d1d0b,0x2c00293e1d09,0x1700153e1d08,0x3f1c05,0x3f1c04,0x3f1b01,0x3f1b02,0x3f1b03,0x3f1b04,0x3f1b05,0x1e001d3f1b06,0x2d002b3f1b07,0x2d002a3f1a07,0x3900363f1a08,0x3700333e1a0a,0x44003f3e1a0b,0x4f004a3e1a0c,0x5900533e1a0d,0x63005c3e1a0e,0x53004c3d1a0e,0x5e00563d1a0f]
  | 48 => #[0x5d00543d190f,0x67005e3d1910,0x7000663d1911,0x6d00623c1912,0x77006a3c1913,0x8000733c1914,0x7e006f3b1915,0x8800773b1916,0x91007f3b1917,0x8400733a1817,0x8e007b3a1818,0x9700823a1819,0x8d0078391819,0x96008039181a,0x96007f38181b,0x9f008638181c,0xa8008e38181d,0xa9008c37181e,0xaf009037171f,0xa7008836171f,0xb0008f361720,0xb1008f351721,0xba0095351722,0xb2008e341722,0xbb0095341723,0xb80091341623,0xbc0094331724,0xc5009b331725,0xba0090321625,0xc40097321626,0xc50096311627,0xce009d311628,0xc70096301628,0xd0009d301629,0xc900962f1629,0xce00982f152a,0xd000982e152b,0xd200982d152c,0xd400982c152d,0xde009e2c152e,0xd700982b152e,0xe0009e2b152f,0xd900992a152f,0xd500932a142f,0xd70093291430,0xe10099291431,0xda0093281431,0xe30099281432,0xdc0094271432,0xe6009a271433,0xdf0094261433,0xe20095251434,0xdd008e251334,0xdf008f241335,0xd90089231335,0xe2008f231336,0xdc008a221336,0xe50090221337,0xdf008b211337,0xd90084211237,0xe90091211338,0xe2008c201338,0xdc0084201238,0xdf00851f1239]
  | 49 => #[0xd800801e1239,0xe200861e123a,0xdb00811d123a,0xdf00821c123b,0xd700791c113b,0xd000741b113b,0xdb007a1b113c,0xd400751a113c,0xcc007019113c,0xd7007619113d,0xd0007118113d,0xc7006818103d,0xcb006917103e,0xc3006416103e,0xb10055150f3e,0xbb005e15103e,0xc7006515103f,0xbd005b150f3f,0xb50056140f3f,0xac0050130f3f,0x97003f120e3f,0x8c0039110e3f,0x7d002d110d3f,0x6b0023110d3e,0x5b001b100d3e,0x41000e100c3e,0x110001100c3d,0x39000b110c3d,0x110c3c,0x310313,0x320312,0x330310,0x34030f,0x37020b,0x38020a,0x3a0107,0x380038410003,0x4f004f420005,0x610061430007,0x700070440009,0x7d007d45000b,0x89008946000d,0x89008946000e,0x94009447000f,0x940094470010,0x940094470011,0x9e009e480011,0x9e009e480012,0x9e009e480013,0xa800a8490014,0xa800a8490015,0xa800a8490016,0xa800a8490017,0xb100b14a0018,0xb100b14a0019,0xb100b14a001a,0xb100b14a001b,0xb900b94b001c,0xb900b94b001d,0xb900b94b001e,0xb900b94b001f,0xb900b94b0020,0xb900b94b0021,0xb900b94b0022]
  | 50 => #[0xb900b94b0023,0xb900b94b0024,0xb900b94b0025,0xb900b94b0026,0xb900b94b0027,0xb900b94b0028,0xb900b94b0029,0xb900b94b002a,0xb900b94b002b,0xb100b14a002b,0xb100b14a002c,0xb100b14a002d,0xb100b14a002e,0xb100b14a002f,0xa800a849002f,0xa800a8490030,0xa800a8490031,0xaf009e480132,0x9e009e480032,0xaf009e480133,0xaf0094470134,0xaf0094470135,0xaf0089460135,0xe60089460236,0xe5007d450237,0xe6007d450238,0xe40070440238,0x1020061430339,0xe30061430239,0x101004f42033a,0xfe003841033a,0x100003841033b,0xfd002c40033b,0x117003a40043c,0x113003a3f043c,0x10f003a3e043c,0x112003a3e043d,0x10f003a3d043d,0x10e003a3c043e,0x11c00483b053e,0x11800473a053e,0x118004739053f,0x124005538063f,0x11f005437063f,0x11b005436063f,0x117005335063f,0x112005234063f,0x120006034073f,0x11c005f33073f,0x117005e32073f,0x112005d31073f,0x11e006931083f,0x11a006830083f,0x108005b30073e,0x114006830083e,0x10f00662f083e,0x10a00652e083e,0x10400642e083d,0x10a006e2d093d,0x105006c2c093d,0xf900682b093c,0x10300732b0a3c,0xf6006f2a0a3b,0xec00642a093b]
  | 51 => #[0xf0006c290a3b,0xe9006a290a3a,0xe20067290a39,0xe5006e280b39,0xdd006b280b38,0xd50068280b37,0xce0064270b37,0xc50060270b36,0xbc005c270b35,0xc50066270c35,0xbc0061270c34,0xaa0056260c33,0x9f0050260c32,0x9d0053260d31,0x880043260c30,0x92004c260d30,0x850045260d2f,0x78003c260d2e,0x690033260d2d,0x77003c270d2d,0x72003c270e2c,0x620031270e2b,0x500025270e2a,0x390016270e29,0xd0001270e28,0x380015280e28,0x80000280e27,0x280e26,0x280f26,0x280f25,0x290f24,0x290f23,0x290f22,0x2a0f22,0x2a1021,0x2a1020,0x2a0f20,0x2b101f,0x2b101e,0x2c101d,0x2c101c,0x2d101b,0x2d111a,0x2e1119,0x2e1118,0x2f1117,0x301116,0x301115,0x311114,0x311113,0x311213,0x321212,0x321211,0x34120e,0x35130d,0x36120b,0x37130a,0x381308,0x3a1405,0x720070441505,0xd600ca4b170f,0xe400d44c1611,0xef00de4d1712,0xf900e64e1713]
  | 52 => #[0x11100f9501816,0x1680128571922,0x1800134591a25,0x19501385b1a28,0x1a2013a5c1a2a,0x1aa013a5d1a2b,0x1ac01435d1b2b,0x1b101435d1b2c,0x1b901445e1b2d,0x1be01445e1b2e,0x1c601445f1b2f,0x1cb01445f1b30,0x1ce0144601b30,0x1d5014d601c31,0x1da014d601c32,0x1dd014d611c32,0x1e2014e611c33,0x1e7014e611c34,0x1ec014e611c35,0x1f10156621d35,0x1f60157621d36,0x1fc0157621d37,0x2010157621d38,0x2060157621d39,0x209015f621e39,0x20e015f621e3a,0x213015f621e3b,0x218015f621e3c,0x2190168611f3c,0x21e0168611f3d,0x2230168611f3e,0x2210168601f3e,0x224017060203e,0x22101705f203e,0x22701705f203f,0x22401705e203f,0x222016f5d203f,0x22501775d213f,0x22201775c213f,0x22001765b213f,0x21e01765a213f,0x220017d5a223f,0x21e017c59223f,0x218017c59223e,0x216017b58223e,0x213017a57223e,0x211017a56223e,0x20d017f56233d,0x20b017e55233d,0x208017d54233d,0x200017b53233c,0x1fd017a52233c,0x1f7017952233b,0x1f7017d51243b,0x1f4017c50243b,0x1ee017a50243a,0x1eb01784f243a,0x1e501774f2439,0x1e201754e2439,0x1d901714d2438,0x1d801744c2538,0x1d201724c2537,0x1d0016d4c2437,0x1c8016d4b2536]
  | 53 => #[0x1c6016b4a2536,0x1bf01684a2535,0x1b50163492534,0x1b20161482534,0x1ac015e482533,0x1a20158472532,0x1a4015c472632,0x19a0156462631,0x1930152462630,0x190014f452630,0x189014c45262f,0x17f014544262e,0x178014144262d,0x175013e43262d,0x176014143272d,0x16f013c43272c,0x16c013942272c,0x165013442272b,0x15e013042272a,0x1530128412729,0x14c0123412728,0x141011a402727,0x13a0115402726,0x13b0117402826,0x12f010d3f2825,0x12601063f2724,0x12801083f2824,0x12001023f2823,0x11900fc3f2822,0x11300f73e2822,0x10c00f13e2821,0x10400eb3e2820,0xfd00e53e281f,0xef00d93d281e,0xe800d43d291d,0xe000ce3d291c,0xd800c73d291b,0xd000c03d291a,0xc000b13c2919,0xb700aa3c2918,0xaf00a23c2917,0xa6009a3c2916,0x9d00933c2a15,0x94008a3c2a14,0x8900803c2913,0x8a00813c2a13,0x8000783c2a12,0x76006e3c2a11,0x6a00643c2a10,0x5f00593c2a0f,0x52004d3c2a0e,0x43003f3c2a0d,0x32002e3c2a0c,0x1800153c2a0b,0x3c00393d2b0b,0x2a00273d2b0a,0x900073d2b09,0x3d2b08,0x3d2b07,0x3d2b06,0x3e2b02,0x40003f413003,0x460046413004,0x6a0069423007]
  | 54 => #[0x90008d43300b,0x99009644310b,0xa0009c44310c,0xa600a244310d,0xb500b045310e,0xbb00b545310f,0xc800c2463110,0xcf00c8463111,0xd500ce463112,0xdb00d4473112,0xe200d9473113,0xee00e4483114,0xf400ea483115,0x10000f5493116,0x10100f5493216,0x10700fb493217,0x11201054a3218,0x119010a4a3219,0x11d010f4b3219,0x12401144b321a,0x12e011d4c321b,0x13501234c321c,0x13f012c4d321d,0x14501314d321e,0x14a01354e321e,0x150013a4e321f,0x15a01424f3220,0x165014c503321,0x16a014f503222,0x16f0154513322,0x1750159513323,0x17f0161523324,0x1890168533325,0x18f016d533326,0x1920170543326,0x1990174543327,0x19c0177553327,0x1a2017c553328,0x1ac0183563329,0x1b5018a57332a,0x1bb018e57332b,0x1be019058332b,0x1c6019658342c,0x1c9019959342c,0x1ce019b59332d,0x1cf019d59342d,0x1d2019f5a342d,0x1d801a35a342e,0x1db01a65b342e,0x1e101a95b342f,0x1ea01af5c3430,0x1ed01b25d3430,0x1f301b55d3431,0x1fc01bb5e3432,0x20501c05f3433,0x20e01c5603434,0x20f01c8603534,0x21801cd613535,0x21701ca613435,0x22101d2623536,0x22a01d7633537,0x23001d9633538,0x23301db643538,0x23b01df653539]
  | 55 => #[0x24401e366353a,0x24d01e767353b,0x25701ee68363c,0x25901ef69363c,0x26101f36a363d,0x26a01f66b363e,0x27201f96c363f,0x25c01f669383c,0x25301f368383b,0x24b01ee67383a,0x24201ea663839,0x23c01e7663838,0x23b01e9653938,0x23401e6653937,0x23301e3653837,0x23201e4643937,0x22b01e1643936,0x22201db633935,0x22001d9623935,0x21a01d6623934,0x21101d1613933,0x20801cb603932,0x1ff01c55f3931,0x1f501bf5e3930,0x1ec01b95d392f,0x1e601b55d392e,0x1e301b25c392e,0x1dd01ae5c392d,0x1da01ac5b392d,0x1d401a75b392c,0x1d101a55a392c,0x1ca01a05a392b,0x1c2019b593a2a,0x1b80192583929,0x1b90194583a29,0x1af018c573a28,0x1a50185563a27,0x19f0180563a26,0x19c017d553a26,0x1950178553a25,0x18c0170543a24,0x1820168533a23,0x17c0163533a22,0x1780160523a22,0x172015b523a21,0x1680152513a20,0x15d014a503a1f,0x15301414f3a1e,0x14d013b4f3a1d,0x14201324e3a1c,0x13c012d4e3a1b,0x13801294d3a1b,0x13101234d3a1a,0x127011a4c3a19,0x11c01104b3a18,0x115010a4b3a17,0x10a01004a3a16,0x10300fa4a3a15,0xfe00f5493a15,0xf800ef493a14,0xf100ea493a13,0xec00e5483b13,0xe600df483b12,0xd900d3473a11]
  | 56 => #[0xd900d3473b11,0xd300cd473b10,0xc600c1463b0f,0xb800b4453b0e,0xb100ad453b0d,0x9c0099443b0b,0x850083433b09,0x6c006b423b07,0x4f004f413b05,0x3f3b01,0x3e3b04,0x3d3b06,0x3d3b07,0x3c3b09,0x600043c3b0a,0x2d002b3c3b0b,0x2400213b3b0c,0x3c00383b3b0d,0x4d00493b3b0e,0x5d00593b3c0f,0x6a00653b3b10,0x6a00643a3c11,0x7700703a3c12,0x82007b3a3b13,0x83007c3a3c13,0x8e00873a3c14,0x9900913a3c15,0xa4009b3a3c16,0xae00a53a3c17,0xb800ae3a3c18,0xc200b73a3c19,0xcc00c03a3c1a,0xd500c83a3c1b,0xde00d03a3c1c,0xe800d93a3c1d,0xee00df3b3c1d,0xf700e73b3c1e,0xff00ee3b3c1f,0x10800f63b3c20,0x11100fd3b3c21,0x11901053b3c22,0x122010c3b3c23,0x12701113c3c23,0x12f01183c3c24,0x137011f3c3c25,0x14001263c3c26,0x144012a3d3c26,0x14c01313d3c27,0x15401383d3c28,0x16101423e3c29,0x16901493e3c2a,0x171014f3e3c2b,0x17501533f3c2b,0x17d01593f3c2c,0x184015f3f3c2d,0x1880163403c2d,0x1900169403c2e,0x194016c413c2e,0x19b0172413c2f,0x1a30177413c30,0x1a6017a423c30,0x1ae0180423c31,0x1b90188433c32,0x1e201b45d3b2d]
  | 57 => #[0x1d201a95c3b2b,0x1c3019e5b3b29,0x1b901965a3b28,0x1b301925a3b27,0x1ad018d5a3b26,0x1aa018a593b26,0x1a30186593b25,0x19a017e583b24,0x1940179583b23,0x18a0172573b22,0x184016d573b21,0x17a0165563b20,0x171015c553b1f,0x16b0158553b1e,0x1510142533b1b,0x137012b513b18,0x12c0121503b17,0x127011c503b16,0x11c01134f3b15,0x10000b313913,0x2300182e3917,0x28001b2d3918,0x2c001e2d3919,0x3000212c391a,0x3400242b391b,0x39002d2b391c,0x4100342a391d,0x5b004d2a391e,0x61005329391f,0x760066293920,0x7b006b283921,0x8b0078283822,0x8d007a283922,0x92007f273923,0xa0008b273824,0xa50090263825,0xb3009d263826,0xc100a9263827,0xb900a1253827,0xc600ad253828,0xd300b8253829,0xd800bc24382a,0xe500c724382b,0xf000d124382c,0xfc00db24382d,0x10100df23382e,0x10d00e923382f,0x11800f2233830,0x11600f0233730,0x12200fb233831,0x12000f9233731,0x12b0102233732,0x135010a233733,0x1400112233734,0x14a011a233735,0x1540122233736,0x15e012a233737,0x162012e243737,0x16c0136243738,0x176013d243739,0x183014825373a,0x181014525363a,0x18b014c25363b,0x18f014f26363b]
  | 58 => #[0x198015626363c,0x19c015927363c,0x1a5016027363d,0x1a9016328363d,0x1b5016c29363e,0x1b901702a363e,0x1bc01732b363e,0x1ba01702b353e,0x1ce017e2e353f,0x1d101812f353f,0x1d4018430353f,0x1d8018731353f,0x1d9018732343f,0x1db018a32353f,0x1df018d33353f,0x1dd018a33343f,0x1d8018734343e,0x1db018a35343e,0x1de018d36343e,0x1da018b37343d,0x1dd018e38343d,0x1e0019039343d,0x1d9018c39343c,0x1d7018939333c,0x1dc018e3a343c,0x1da018c3a333c,0x1dd018e3b333c,0x1d6018a3b333b,0x1d9018c3c333b,0x1d101883c333a,0x1d5018b3d333a,0x1d8018d3e333a,0x1d001893e3339,0x1d4018c3f3339,0x1cc01873f3338,0x1d0018a403338,0x1c80185403337,0x1c60183403237,0x1c40183413336,0x1c20181413236,0x1be017f423235,0x1b6017a423234,0x1b9017d433234,0x1b20178433233,0x1b5017b443233,0x1ae0176443232,0x1a70171443231,0x1aa0174453231,0x1a3016f453230,0x19c016b45322f,0x19e016b46312f,0x197016746312e,0x18f016246312d,0x18c016047312c,0x185015b47312b,0x17e015647312a,0x17b0154483129,0x174014f483128,0x16c0149483027,0x16d014a483127,0x1660145483126,0x15e013f483025,0x15b013d493024,0x1540138493023]
  | 59 => #[0x14e0133493022,0x147012e493021,0x1400129493020,0x13a012349301f,0x133011e49301e,0x12c011949301d,0x126011449301c,0x1250113492f1c,0x11a0109482f1b,0x1130103482f1a,0x10d00fe482f19,0x10600f9482f18,0x10000f3482f17,0xfa00ee482f16,0xf300e8482f15,0xee00e3472f15,0xe700dd472f14,0xe100d8472f13,0xda00d2472f12,0xda00d2472e12,0xcd00c6462e11,0xc700c0462e10,0xc100bb462e0f,0xbb00b5462e0e,0xad00a8452e0d,0xa700a3452e0c,0xa1009d452e0b,0x92008f442e0a,0x8c0089442e09,0x750074432d07,0x6f006e432d06,0x390039412d02,0x3d2d02,0x3b2c05,0x392c08,0x372c0b,0x362c0d,0x352b0e,0x342b0f,0x312b13,0x302b14,0x2f2b16,0x2e2b17,0x2d2a17,0x2d2a18,0x2c2a19,0x2b2a1a,0x2b2a1b,0x292a1c,0x292a1d,0x282a1e,0x282a1f,0x27291f,0x262a20,0x252921,0x200010252922,0x2e001c242923,0x390025232924,0x43002d222925,0x11b00cc11223f,0x12100d012223f,0x11d00cb12213f,0x11700c813213e,0x11d00cd14213e]
  | 60 => #[0x11800ca15213d,0x11300c515203d,0x11900ca16203d,0x10e00c316203c,0x11400c817203c,0x11a00cc18203c,0x10f00c518203b,0x11500ca19203b,0x11100c5191f3b,0x10c00c31a1f3a,0x10700c01b1f39,0x10d00c51c1f39,0x10300be1c1f38,0x10900c31d1f38,0xfe00bc1d1f37,0x10000bc1e1e37,0x10600c11f1e37,0xfc00ba1f1e36,0x10200bf201e36,0xf800b8201e35,0xfe00bd211e35,0xf300b6211e34,0xfa00bb221e34,0xf600b9231e33,0xf200b5231d33,0xee00b3241d32,0xe400ac241d31,0xea00b1251d31,0xe700b0261d30,0xdc00a8261d2f,0xe300ae271d2f,0xea00b4281d2f,0xe000ad281d2e,0xdc00a8281c2e,0xd900a7291c2d,0xd600a62a1c2c,0xd300a52b1c2b,0xd000a32c1c2a,0xc6009c2c1c29,0xcd00a22d1c29,0xc3009b2d1c28,0xc8009e2e1b28,0xbe00962e1b27,0xbb00952f1b26,0xb1008d2f1b25,0xb90095301b25,0xaf008d301b24,0xb70094311b24,0xad008c311b23,0xab008c321b22,0xa10083321b21,0xa70089331a21,0x9d0080331a20,0xa60089341a20,0x9c0081341a1f,0x9b0081351a1e,0x910078351a1d,0x85006f351a1c,0x900079361a1c,0x850070361a1b,0x860072371a1a,0x83006f37191a,0x780065371919,0x790067381918]
  | 61 => #[0x6e005d381917,0x7b006a391917,0x700060391916,0x640056391915,0x7200633a1915,0x67005a3a1914,0x5b004f3a1913,0x5e00533b1912,0x5d00513b1812,0x5000463b1811,0x56004d3c1810,0x4a00413c180f,0x3b00343c180e,0x44003e3d180d,0x3700313d180c,0x2500213d180b,0x3d180a,0x2400213e1709,0x800053e1708,0x3f1705,0x3f1604,0x3f1704,0x3f1502,0x3f1503,0x3f1504,0x3f1505,0x1900173f1506,0x2900263f1507,0x3500323f1508,0x32002d3e150a,0x30002c3e140a,0x3d00383e140b,0x4800423e140c,0x53004b3e140d,0x5c00543e140e,0x4b00423d140e,0x56004c3d140f,0x6000553d1410,0x69005d3d1411,0x6500583c1412,0x6300553c1312,0x6d005e3c1313,0x7600663c1314,0x7300613b1315,0x7c00693b1316,0x8500703b1317,0x7700623a1217,0x83006d3a1318,0x8c00743a1319,0x7f0066391219,0x88006e39121a,0x87006b38121b,0x90007238121c,0x99007938121d,0x99007737121e,0x9e007937111f,0x95007136111f,0x9e0077361120,0x9e0075351121,0xa7007c351122,0x9e0074341122,0xa7007a341123,0xa70079331124,0xb1007f331125]
  | 62 => #[0xa80078321125,0xa40072321025,0xad0078321026,0xad0077311027,0xb7007d311028,0xae0076301028,0xb8007c301029,0xaf00752f1029,0xb300742f0f2a,0xb9007b2f102a,0xba007a2e102b,0xb400742e0f2b,0xb600732d0f2c,0xb700722c0f2d,0xc000782c0f2e,0xb800722b0f2e,0xc200772b0f2f,0xba00712a0f2f,0xb300692a0e2f,0xb50069290e30,0xbe006e290e31,0xb60069280e31,0xc0006e280e32,0xb80068270e32,0xc2006e270e33,0xba0068260e33,0xbc0068250e34,0xb4005f250d34,0xb6005f240d35,0xae0059230d35,0xb8005f230d36,0xb00059220d36,0xba005f220d37,0xb20059210d37,0xa80050210c37,0xbc005f210d38,0xb4005a200d38,0xaa0050200c38,0xac00501f0c39,0xa4004a1e0c39,0xaf00501e0c3a,0xa6004a1d0c3a,0xa9004b1c0c3b,0x9c00401c0b3b,0x92003a1b0b3b,0x9f00401b0b3c,0x95003b1a0b3c,0x8b0034190b3c,0x98003b190b3d,0x8e0035180b3d,0x7d0029180a3d,0x80002a170a3e,0x730024160a3e,0x4b000f15093e,0x66001d150a3e,0x770025150a3f,0x60001815093f,0x4f001014093f,0x39000913093f,0x13083f,0x12083f,0x12073f,0x11083f,0x11073f]
  | 63 => #[0x11073e,0x10073e,0x10063e,0x10063d,0x11063d,0x11063c,0x310013,0x320012,0x34000f,0x37000b,0x38000a,0x3a0007,0x8a008946010d,0x8c008946010e,0x95009447010f,0x970094470110,0x980094470111,0x9f009e480111,0xa0009e480112,0xa1009e480113,0xa800a8490114,0xb700a8490214,0xb900a8490215,0xbb00a8490216,0xbd00a8490217,0xc500b14a0218,0xc700b14a0219,0xd300b14a031a,0xd600b14a031b,0xcb00b14a021b,0xdd00b94b031c,0xe000b94b031d,0xe200b94b031e,0xe500b94b031f,0xe700b94b0320,0xf400b94b0421,0xf700b94b0422,0xf900b94b0423,0xfc00b94b0424,0xff00b94b0425,0x10200b94b0426,0x10500b94b0427,0x10e00b94b0527,0x11200b94b0528,0x11500b94b0529,0x11800b94b052a,0x11b00b94b052b,0x12000b14a062b,0x12300b14a062c,0x12700b14a062d,0x12a00b14a062e,0x12e00b14a062f,0x12a00a849062f,0x12d00a8490630,0x13100a8490631,0x13a00a8490731,0x13a009e480732,0x13e009e480733,0x13e0094470734,0x14b0094470835,0x1470089460835,0x13e0089460735,0x14b0089460836,0x14c007d450837]
  | 64 => #[0x150007d450838,0x14c0071440838,0x155007e440938,0x156007e430939,0x156007e42093a,0x153007e41093a,0x157007e41093b,0x160008b410a3b,0x15c008b400a3b,0x154007e40093b,0x161008b400a3c,0x15d008a3f0a3c,0x159008a3e0a3c,0x15e008a3e0a3d,0x15a008a3d0a3d,0x16200963d0b3d,0x16300963c0b3e,0x16000963b0b3e,0x15c00953a0b3e,0x15d0095390b3f,0x16100a0380c3f,0x15d009f370c3f,0x159009e360c3f,0x15c00a8350d3f,0x151009c340c3f,0x15800a7340d3f,0x15400a6330d3f,0x15000a5320d3f,0x14c00a3310d3f,0x15300ae310e3f,0x14e00ac300e3f,0x14800ab300e3e,0x14400a92f0e3e,0x13f00a72e0e3e,0x13900a52e0e3d,0x13a00ad2d0f3d,0x13600aa2c0f3d,0x12a00a62b0f3c,0x13000af2b103c,0x12400a92a103b,0x11e00a02a0f3b,0x11f00a629103b,0x11700a329103a,0x10f00a0291039,0x11000a4281139,0x10800a1281138,0xff009d281137,0xf90099271137,0xf10094271136,0xe80090271135,0xee0097271235,0xe50092271234,0xd40087261233,0xcb0081261232,0xc60081261331,0xb60074261230,0xbb007a261330,0xb1007326132f,0xa5006b26132e,0x99006226132d,0xa3006a27132d,0x9c006827142c,0x90005f27142b,0x82005427142a]
  | 65 => #[0x730049271429,0x62003c271428,0x700048281428,0x60003a281427,0x4b002a281426,0x530032281526,0x3b001f281525,0x38001d291524,0x291523,0x291522,0x2a1522,0x2a1521,0x2a1520,0x2b161f,0x2b161e,0x2c161d,0x2c161c,0x2d161b,0x2d161a,0x2d171a,0x2e1719,0x2e1618,0x2e1718,0x2f1717,0x301716,0x301715,0x311714,0x311713,0x311813,0x321812,0x321811,0x34180e,0x36180b,0x37190a,0x381908,0x3a1905,0x3c1a03,0x730072441b05,0xd900cf4b1c0f,0xf200e54d1c12,0xfc00ed4e1c13,0x1150102501d16,0x16f013e571e22,0x187014d591f25,0x19d01565b1f28,0x1a7015e5c2029,0x1ac01605c202a,0x1b501635d202b,0x1ba01645d202c,0x1c201675e202d,0x1c801685e202e,0x1d0016a5f202f,0x1d201705f212f,0x1d701715f2130,0x1da0172602130,0x1df0172602131,0x1e40173602132,0x1e70174612132,0x1ed0175612133,0x1f20175612134,0x1f4017c612234,0x1f9017c612235,0x1fc017d622235,0x202017e622236]
  | 66 => #[0x207017e622237,0x20c017e622238,0x20f0185622338,0x2140186622339,0x21a018662233a,0x21f018762233b,0x222018e62243b,0x227018e62243c,0x225018d61243c,0x22a018e61243d,0x230018e61243e,0x22e018e60243e,0x230019560253e,0x22e01945f253e,0x23401955f253f,0x23101945e253f,0x22f01935d253f,0x231019a5d263f,0x22f01995c263f,0x22d01985b263f,0x22a01975a263f,0x22d019d5a273f,0x22a019c59273f,0x224019b59273e,0x222019a58273e,0x21f019957273e,0x21d019856273e,0x217019756273d,0x216019a55283d,0x214019555273d,0x214019954283d,0x20b019653283c,0x208019552283c,0x202019352283b,0x1ff019151283b,0x1fd018f50283b,0x1f6018d50283a,0x1f8019250293a,0x1f601904f293a,0x1ef018d4f2939,0x1ec018c4e2939,0x1e301874d2938,0x1e001854c2938,0x1da01824c2937,0x1d0017d4b2936,0x1d201814b2a36,0x1cf017e4a2a36,0x1c701784a2935,0x1c8017b4a2a35,0x1bf0175492a34,0x1bc0173482a34,0x1b5016f482a33,0x1ab0169472a32,0x1a10162462a31,0x19a015e462a30,0x19c0161462b30,0x198015e452b30,0x191015a452b2f,0x1870153442b2e,0x180014e442b2d,0x17d014b432b2d,0x1760146432b2c,0x1720143422b2c,0x16b013e422b2b]
  | 67 => #[0x1640139422b2a,0x1590131412b29,0x15a0133412c29,0x153012e412c28,0x1480124402c27,0x140011f402c26,0x13401153f2c25,0x12d010f3f2c24,0x12501093f2c23,0x11e01033f2c22,0x11800fe3e2c22,0x11100f83e2c21,0x10900f23e2c20,0x10a00f33e2d20,0x10200ed3e2d1f,0xf500e13d2d1e,0xec00da3d2d1d,0xe400d33d2d1c,0xdc00cc3d2d1b,0xd400c53d2d1a,0xc400b63c2d19,0xbb00ae3c2d18,0xb200a73c2d17,0xa9009e3c2d16,0xaa009f3c2e16,0xa100973c2e15,0x97008e3c2e14,0x8e00853c2e13,0x83007c3c2e12,0x7900723c2e11,0x6e00683c2e10,0x62005d3c2e0f,0x5500513c2e0e,0x4700433c2e0d,0x3600333c2e0c,0x1f001c3c2e0b,0x3f003c3d2f0b,0x2e002b3d2f0a,0x1300113d2f09,0x3d2f08,0x3d2f07,0x3d2f06,0x3e2f02]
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
  k < 4331 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4320 : ∀ i : Fin 11, validPacked (4320+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4331) : validPacked i := by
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
  have hh := validCert_4320 ⟨i-4320,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,512,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1a00190018001700170016001500140013001200110010000f000e000d000c,0x240024002300230022002100210020001f001f001e001e001d001c001c001b,0x2f002f002e002d002c002b002b002b002a0029002800270027002600260025,0x3a003900380038003700360036003500350034003400330032003200310030,0x4600450045004400430043004200410040003f003f003e003d003b003c003b,0x4d004c004b004b004b004a004a004a00490049004900480047004700460046,0x550055005400530053005300530052005100510050004f004f004e004e004d,0x57005700570057005700570058005700570056005600560056005600550055,0x5b005b0059005a005a00590059005900590059005900590059005900570057,0x5f005f005f005e005d005d005d005d005d005c005c005c005b005c005c005b,0x6700660066006500640064006400630062006200620061006100610060005f,0x70006f006f006e006d006c006b006a006a006a006a00690069006800680068,0x7b007a007a0079007800770077007600760075007500740073007300720071,0x86008600850084008300830082008100810080007f007e007e007d007d007c,0x92009100910090008f008e008e008d008c008b008b008a008a008900880087,0x9f009e009d009d009c009b009b009a00990098009700960096009500940093,0xac00ab00aa00a900a900a800a700a600a500a400a400a300a200a200a100a0,0xb800b700b600b600b500b400b400b300b200b100b100b100b000af00ae00ad,0xc400c300c300c200c100c000bf00bf00be00bd00bd00bc00bb00ba00b900b8,0xd000cf00ce00ce00cd00cc00cb00ca00ca00c900c800c800c700c600c600c5,0xda00d900d900d800d800d700d600d500d400d400d300d300d200d100d100d0,0xe300e300e200e200e100e100e000df00de00de00dd00dd00dc00db00db00db,0xef00ee00ed00ec00ec00eb00ea00e900e900e800e700e700e600e500e400e4,0xf900f800f800f700f600f600f600f500f500f400f300f300f300f200f100f0,0x1020102010201010100010000ff00ff00fe00fd00fd00fc00fc00fb00fa00fa,0x109010901090108010801070107010701060106010601050105010401030103,0x10e010e010e010d010d010d010c010c010c010c010b010b010b010a010a0109,0x11301130113011201110111011101110110011001100110010f010f010f010e,0x119011901180118011801180117011701170116011501150115011501140113,0x11f011f011f011e011e011e011d011d011c011c011c011b011b011b011a0119,0x128012801280127012601260126012501250124012401230123012201210120,0x1320131013101300130012f012f012e012d012c012c012b012a012a012a0129,0x13e013e013d013c013b013a013a013901380138013701360135013401330132,0x14a01490148014701460145014501440143014301420141014101400140013f,0x15701560155015401530152015101510150014f014f014e014d014c014c014b,0x1630163016201610160015f015f015f015e015d015d015c015b015a01590158,0x17201710170016f016e016d016c016c016b016a016901680167016601650164,0x180017f017e017e017d017c017b017a01790178017701770176017501740173,0x18b018b018a018a018901880188018701860185018401830182018101810180,0x19501940194019301930192019201910190018f018f018e018e018d018d018c,0x19e019d019c019c019c019b019b019a019a0199019901980198019701970196,0x1a501a501a401a401a401a301a301a301a201a201a201a101a101a001a0019f,0x1ab01ac01ab01ab01aa01a901a901a901a801a801a801a801a701a601a601a5,0x1b201b101b101b001b001b001b001af01af01ae01ae01ad01ad01ad01ad01ab,0x1b901b801b801b601b601b701b601b501b501b501b401b401b401b301b301b2,0x1be01be01be01bd01bd01bd01bc01bc01bb01bb01bb01ba01ba01ba01b901b9,0x1c701c601c601c501c501c401c301c301c301c201c101c001c001c001bf01bf,0x1d201d101d001cf01ce01ce01cd01cc01cc01cb01ca01c901c901c801c701c7,0x1dc01dc01db01da01d901d901d801d701d701d601d601d601d501d401d401d3,0x1e601e601e501e501e401e401e301e301e201e201e101e001df01de01dd01dd,0x1f101f101f001f001ef01ee01ee01ed01ed01ec01eb01ea01e901e801e801e7,0x1fd01fd01fc01fb01fa01f901f801f701f601f601f501f501f401f301f301f2,0x20a02090208020702060206020502040203020202020201020001ff01ff01fe,0x2160217021602150214021402130212021202110210020f020e020d020c020b,0x2260225022402230222022202210220021f021e021d021c021b021a02190218,0x23502340233023202310230022f022e022d022c022b022b022a022902280227,0x243024202410240023f023e023d023d023c023b023a02390238023702360236,0x24f024e024d024c024b024b024a024a02490249024802480247024602450244,0x25b025a0259025902580257025702560256025502540253025202510250024f,0x26602650265026502640264026302630262026102610260025f025e025d025c,0x26f0270026f026e026d026d026d026c026b026b026b026a0269026802670267,0x27602760275027502750274027402730273027302720272027202710271026f,0x278027802780277027702780277027702770277027702770277027602760276,0x27b027a027a0279027902790278027802780278027802780278027802780278,0x28202810280028002800280027f027f027f027e027d027c027c027b027b027b,0x28d028d028c028b028b028a028a028902890288028702860285028402830282,0x29a029a029902980297029702960295029502940293029202910290028f028e,0x2a402a302a302a202a202a102a0029f029f029e029e029d029d029c029b029b,0x2af02ae02ae02ad02ac02ab02aa02aa02a902a902a802a802a702a602a502a4,0x2bc02bb02ba02b902b802b702b702b602b502b402b402b302b202b102b002af,0x2c902c802c702c602c502c402c302c202c202c102c102c002bf02be02be02bd,0x2d602d502d502d402d302d302d202d102d002cf02ce02ce02cd02cc02cb02ca,0x2e202e102e002df02de02dd02dd02dc02dc02db02da02da02d902d802d702d7,0x2ee02ed02ed02ec02eb02ea02e902e802e802e702e602e602e502e402e402e3,0x2fa02f902f902f802f702f702f602f602f502f402f302f202f102f102f002ef,0x3070306030603050304030303020301030002ff02ff02fe02fd02fd02fc02fb,0x315031503140313031203110310030f030e030e030d030c030b030a03090308,0x320031f031e031d031c031c031c031b031b031a031a03190318031703160316,0x32d032d032c032b032a032a0329032803270326032503240323032203220321,0x33603360335033503340333033303320332033203310330032f032f032e032d,0x33d033d033d033d033c033c033c033b0339033a033903380338033803380337,0x34303430342034103410341034103400340034003400340033f033f033e033e,0x348034703470347034703470347034503440346034503440344034403440343,0x34f034e034d034d034c034c034c034c034b034a034a034a0349034903480348,0x35803580358035703560355035503540352035303520351035103510350034f,0x36403630363036203610360035f035e035e035d035c035b035b035a03590359,0x370036f036e036d036d036c036c036b036b036a036903680367036603660365,0x37c037b037b037a037903780377037603760375037503740373037203710371,0x38a03890388038703860386038503840383038203810380037f037f037e037d,0x3980397039703960395039403930392039103910390038f038e038d038c038b,0x3a403a303a303a203a103a0039f039e039d039d039d039c039c039b039a0399,0x3b203b103b103b003af03ae03ae03ad03ac03ab03aa03a903a803a703a603a5,0x3bc03bb03bb03ba03ba03b903b803b803b703b603b603b503b403b403b303b3,0x3c703c603c603c503c403c303c203c203c103c003c003bf03bf03be03bd03bd,0x3cf03ce03ce03ce03cd03cc03cc03cc03cb03ca03ca03c903c903c803c803c7,0x3d903d903d803d703d703d603d503d403d403d303d303d303d203d103d103d0,0x3e303e203e203e103e103e003e003df03de03de03dd03dc03dc03db03db03da,0x3ec03eb03ea03ea03e903e903e803e803e703e703e603e503e503e503e403e3,0x3f403f403f303f203f103f103f103f003f003ef03ee03ee03ed03ed03ed03ec,0x3fa03fa03fa03f903f903f903f803f803f703f703f703f603f603f603f603f5,0x403040304020401040104000400040003ff03ff03fe03fd03fd03fc03fb03fb,0x40b040b040b040a040804080409040804070406040604050404040404040403,0x41304130412041104110411041104100410040f040f040e040d040d040c040c,0x41d041c041c041b041a041a0419041804180417041704160416041604150414,0x4290428042704260425042504240424042304230422042204210420041f041e,0x4360435043504340433043204310430042f042e042d042c042c042b042b042a,0x44204410440043f043e043e043d043c043c043b043b043a0439043804370436,0x45104500450044f044e044d044c044b044a0449044804470446044504440443,0x45f045e045d045c045b045b045a045904580457045604550454045404530452,0x46c046b046a0469046804670466046504640463046304620462046104600460,0x47b047a04790478047704760475047504740473047204710470046f046e046d,0x48804870486048504840483048204810480047f047f047e047e047d047d047c,0x494049304920491049104900490048f048e048d048c048c048b048a04890489,0x49e049e049d049d049d049c049c049b049a0499049904980497049604950494,0x4a604a604a604a504a504a404a304a304a304a204a104a004a0049f049f049f,0x4ae04ad04ad04ac04ac04ab04ab04aa04aa04a904a804a804a804a704a704a7,0x4b404b404b304b304b204b204b204b104b104b104b104b104b104b004af04af,0x4b904b904b904b904b804b804b704b704b604b604b604b604b604b604b504b4,0x4c004c004c004bf04bf04be04be04bd04bc04bc04bb04bb04ba04ba04ba04b9,0x4ca04c904c804c704c604c604c604c504c404c304c304c304c204c204c104c0,0x4d504d404d304d204d104d004d004cf04ce04cd04cd04cc04cb04cb04cb04ca,0x4de04dd04dd04dc04db04db04da04d904d904d804d704d704d604d604d604d5,0x4eb04ea04e904e904e804e704e704e604e504e404e304e204e104e104e004df,0x4f804f704f604f504f504f404f404f304f204f204f104f004ef04ee04ed04ec,0x50205010501050004ff04ff04fe04fe04fd04fc04fc04fb04fa04fa04f904f9,0x50f050e050d050c050b050a050a050905080508050705060506050505040503,0x519051905180517051605150514051305130512051105110510050f]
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

def localPhase1 : Phase := ⟨146,73,576,64⟩
def refs1 : Array ℕ := #[0x525052405230522052105200520051f051e051d051d051c051b051b051a0217,0x5320531053105300530052f052e052d052c052b052a05290528052705260525,0x53d053d053c053c053b053a053a053905380538053705370536053505340533,0x548054805470546054505440544054405430542054105400540053f053f053e,0x55305530552055205510550054f054e054e054d054d054c054b054b054a0549,0x560055f055e055d055c055b055a055905580557055705560555055405540554,0x567056605650565056505640564056405630563056305620561056105600560,0x56f056f056e056d056d056d056d056c056b056b056b056a056a056905680567,0x5720572057205720572057205710571057105700570057005700570056f056f,0x574057405730573057305730573057305730573057305730573057305720572,0x57a057a057a0579057805780578057805780577057505770576057505750574,0x58105800580057f057e057e057e057d057c057c057c057b057b057b057b057a,0x58a058905890588058705860586058505850585058505840584058205830582,0x59505940594059305920591059105900590058f058f058e058d058d058c058b,0x5a005a0059f059e059d059d059c059b059b059a059a05990599059805970596,0x5ac05ab05ab05aa05a905a805a805a705a605a505a505a405a405a305a205a1,0x5ba05b905b805b805b705b605b505b405b305b205b105b005b005af05ae05ad,0x5c605c605c505c405c405c305c205c105c005bf05bf05be05bd05bd05bc05bb,0x5ce05cd05cc05cc05cb05ca05ca05c90160015f015f015f015e05c805c805c7,0x5da05d905d905d805d705d605d505d505d405d305d305d205d105d005cf05ce,0x5e605e505e405e405e305e205e205e105e105e005df05df05de05dd05dc05db,0x5f005ef05ef05ee05ee05ed05ec05eb05ea05ea05e905e905e805e705e705e6,0x5f905f905f805f805f705f705f605f505f405f405f305f305f205f105f105f1,0xef00ef060200ec00ec0601060005ff05ff05fe05fd05fd05fc05fb05fa05fa,0xf900f800f800f700f600f600f600f500f500f400f300f300f300f200f200f0,0x1020102010201010100010000ff00ff00fe00fd00fd00fc00fc00fb00fa00fa,0x109010901090108010801070107010701060106010601050105010401030103,0x10e010e010e010d010d010d010c010c010c010c010b010b010b010a010a0109,0x11301130113011201110111011101110110011001100110010f010f010f010e,0x119011901180118011801180117011701170116011501150115011501140113,0x11f011f011f011e011e011e011d011d011c011c011c011b011b011b011a0119,0x128060301280127012601260126012501250124012401230123012201210120,0x60b060a060a06090609060806080607060606050605012b012a060406040129,0x6170617061606150614061306130612061106110610060f060e060d060c060b,0x623062206210620061f061e061e061d061c061c061b061a061a061906190618,0x63106310630062f062e062d062c062b062a0629062806270626062506250624,0x63a063a0639063800b200b100b100b100b00637063706360635063406330632,0x6490648064706460645064406430643064206410640063f063e063d063c063b,0x65706560655065506540653065206510650064f064e064e064d064c064b064a,0x6630662066106610660065f065f065e065d065c065b065a0659065806580657,0x66d066c066c066b066b066a066a066906680667066706660666066506650664,0x677067706760675067506740673067206720671067106700670066f066f066e,0x67d067d067c067c067c067b067b067b067a067a067a06790679067806780678,0x68406840684068406830682068206820681068106800680067f067e067e067d,0x68b068a06890688068806880688068706870686068606850685068506850684,0x69106900690068f068f068f068f068e068e068e068d068d068d068c068c068b,0x697069706970696069606960695069506940694069406930693069206910691,0x6a106a006a0069f069f069e069d069c069c069b069a06990699069906980698,0x6ac06ab06ab06aa06a906a806a706a606a606a506a406a306a306a206a106a1,0x6b606b606b506b406b306b306b206b106b106b006b006b006af06ae06ae06ad,0x6bf06be06bd06bd06bc06bc06bb06bb06ba06ba06b906b906b806b806b706b7,0x6c906c906c806c806c706c606c606c506c506c406c406c306c206c106c106c0,0x6d406d406d306d306d206d106d106d006cf06cf06ce06ce06cd06cc06cb06ca,0x6e106e006e006df06de06de06dd06dc06db06da06da06d906d806d706d606d5,0x6ed06ed06ed06ec06eb06eb06ea06e906e906e806e706e606e506e406e306e2,0x6fc06fb06fa06f906f806f806f706f606f506f406f306f206f106f006ef06ee,0x70b070a0709070807070706070507040703070207010701070006ff06fe06fd,0x7190718071707160715071407130713071207110710070f070e070d070c070c,0x7250724072307220721072107200720071f071f071e071e071d071c071b071a,0x73207310730072f072e072d072c072b072b072a072907280727072607260725,0x73c073b073b073b073a073a0739073907380737073707360735073407340733,0x7450745074507440743074307430742074107410740073f073e073d073d073d,0x74c074c074c074c074c074b074b074a074a074a074907480748074707460745,0x74f074f074e074e074e074e074e074e074e074e074e074e074e074d074c074c,0x75207510751075007500750074f074f074f074f074f074f074f074f074f074f,0x759075807570757075707570756075607560755075407530753075207520752,0x763076307620761076107600760075f075f075e075d075d075c075b075a0759,0x76f076f076e076d076c076c076b076a076a0769076807670766076507650764,0x779077807780777077707760776077507750774077307720772077107700770,0x78507840783078207810780077f077f077e077e077d077d077c077b077a0779,0x792079107910790078f078e078d078c078b078a078a07890788078707860785,0x7a0079f079e079d079c079b079a079907990798079707960795079407940793,0x7ae07ad07ad07ac07ab07aa07a907a807a707a607a507a507a407a307a207a1,0x7b807b707b707b607b507b407b407b307b307b207b107b107b007af07af07af,0x7c607c507c407c307c207c107c007bf07bf07be07bd07bd07bc07bb07ba07b9,0x7d307d207d207d107d007d007cf07ce07cd07cc07cb07ca07c907c907c807c7,0x7e007df07de07dd07dc07db07db07da07d907d807d807d707d607d607d507d4,0x7ef07ef07ee07ed07ec07eb07ea07e907e807e707e607e507e407e307e207e1,0x7fa07f907f807f707f607f607f607f507f507f407f407f307f207f107f007f0,0x80708070806080508040804080308020801080007ff07fe07fd07fc07fc07fb,0x8100810080f080f080e080d080d080c080c080c080b080a0809080908080807,0x817081708170817081608160816081508130814081308120812081208120811,0x81d081d081d081b081b081c081b081a081a081a081a081a0819081908180818,0x823082208220822082208220822082008210820081f081e081e081e081e081d,0x82a082908290829082808280827082708260825082508250824082408230823,0x833083408330832083108300830082f082e082e082d082c082c082c082b082a,0x84108400840083f083e083d083c083b083b083a083908380838083708360835,0x84d084c084b084a084a08490849084808480847084708460845084408430842,0x859085808580857085608550854085308530852085208510850084f084e084e,0x86708660865086408630863086208610860085f085e085d085c085c085b085a,0x874087308730872087108700870086f086e086e086d086c086b086a08690868,0x3a403a303a303a203a103a0039f039e039d039d039d08770877039b08760875,0x87b087a03b10879087803ae03ae03ad03ac03ab03aa03a903a803a703a603a5,0x886088508850884088408830882088208810880087f087e087d087d087c087c,0x892089108910890088f088e088d088d088c088b088b088a088a088908880887,0x89c089b089a089a089908980898089808970896089508940894089308930892,0x8a508a508a408a408a408a308a208a108a108a008a008a0089f089e089e089d,0x8b008af08ae08ad08ad08ac08ac08ab08aa08aa08a908a808a808a708a708a6,0x8bb08ba08b908b908b808b808b708b608b508b408b308b208b208b208b108b0,0x8c308c308c208c108c008c008c008bf08bf08be08be08be08bd08bd08bc08bb,0x8cb08cb08cb08ca08ca08ca08c908c808c708c608c608c508c508c508c508c4,0x8d208d208d108d008d008cf08cf08cf08ce08ce08ce08cd08cd08cd08cc08cc,0x8da08da08da08d908d708d708d808d708d608d508d508d408d308d308d308d2,0x8e208e208e108e008e008e008e008df08df08de08de08dd08dc08dc08db08db,0x8ec08eb08eb08ea08e908e908e808e708e708e608e608e508e508e508e408e3,0x8f808f708f608f508f408f408f308f308f208f208f108f108f008ef08ee08ed,0x9040903090309020901090008ff08ff08fe08fd08fc08fb08fb08fa08fa08f9,0x9110910090f090e090d090d090c090b090b090a090909080907090609050904,0x920091f091f091e091d091c091b091a09190918091709160915091409130912,0x92d092c092c092b092a092a0929092809270926092509240923092309220921,0x939093809370936093509340934093309320931093109300930092f092e092e,0x94609450945094409430942094109410940093f093e093d093c093c093b093a,0x953095209510950094f094e094e094d094c094b094a09490949094809480947,0x95f095e095d095c095c095b095b095a09590958095709570956095509540954,0x96909690968096809680967096609650964096309630962096109600960095f,0x97009700970096f096f096e096e096e096e096d096c096b096b096a096a096a,0x979097809770976097609750975097409740973097309730973097209710971,0x97e097e097f097e097d097c097c097b097b097b097b097b097b097a097a097a,0x98409840984098409830983098209820981098109810981098109810980097e,0x98b098b098b098a098a09890989098809870987098609860985098509850984,0x99609950995099409930993099309920991098f0990098f098e098d098c098b,0x9a0099f099e099e099d099d099d099c099b099a099a09990998099809970996,0x9aa09a909a809a709a609a609a609a509a509a409a309a309a209a209a109a0,0x9b609b509b409b409b309b209b209b109b009af09af09ae09ad09ad09ac09ab,0x9c109c009bf09be09be09bd09bd09bc09bb09bb09bb09ba09b909b909b809b7,0x9cc09cb09ca09c909c809c809c709c709c609c509c509c409c309c309c209c2,0x9d809d709d609d509d409d309d309d209d109d109d009cf09cf09ce09ce09cd,0x217021709e209e209e109e009df09de09dd09dc09dc09db09da09da09d909d8]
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

def localPhase2 : Phase := ⟨219,74,512,64⟩
def refs2 : Array ℕ := #[0x9e6000b000a000a09e500070007000609e409e3000400030002000200010000,0x9f209f109f009ef09ee09ed09ec001509eb09ea09ea09e909e809e7000e09e6,0x9fe09fd09fc09fc09fb09fa09fa09f909f809f709f609f609f509f409f409f3,0xa0a0a090a080a070a060a050a050a050a040a030a020a010a010a000a0009ff,0xa170a160a150a140a130a120a120a110a100a0f0a0e0a0d0a0c0a0c0a0c0a0b,0xa200a1f0a1f0a1f0a1e0a1e0a1e0a1d0a1d0a1c0a1c0a1c0a1b0a1a0a190a18,0xa260a250a250a250a250a240a240a240a230a230a230a220a210a210a200a20,0x5600560a2b0a2b0a2b0054005400540a2a0a2a0a290a280a280a270a260a26,0x59005900590059005900590a2d005900570a2c0a2c0a2c0a2c0a2c0a2c0a2c,0x5b005b0059005a005a00590059005900590059005900590059005900590059,0xa2e005f005f005e005e005e005e005d005d005c005c005c005c005c005c005b,0xa32006700670a310a31006500650a300063006300630a2f0061006100600a2e,0xa3b0a3b0a3b0a3a0a3a0a390a380a370a360a360a360a350a350a340a330a33,0xa460a450a450a440a430a420a410a400a3f0a3e0a3e0a3d0a3d00740a3c0a3c,0xa510a500a4f0a4f0a4e0a4e0a4d0a4c0a4b0a4a0a490a480a480a470a470a46,0xa5c0a5b0a5b0a5a0a5a0a590a580a570a560a550a550a540a540a530a530a52,0xa68009f0a670a670a660a650a650a640a6300990a620a610a600a5f0a5e0a5d,0xac00ab00aa0a6d00a900a800a80a6c00a50a6b0a6b00a30a6a0a6a00a10a69,0xa710a7000b600b60a6f00b400b400b30a6e00b100b100b100b000af00ae00ad,0xa7a0a790a790a780a780a770a760a760a750a740a740a730a7200b900b90a71,0xa860a850a840a840a830a820a810a800a800a7f0a7e0a7e0a7d0a7c0a7c0a7b,0xa910a900a900a8f0a8e0a8d0a8d0a8c0a8b0a8b0a8a0a8a0a890a880a870a86,0xa9c0a9b0a9a0a9a0a990a980a970a970a960a960a950a950a940a930a930a92,0xaa80aa70aa60aa50aa40aa30aa30aa20aa20aa10aa00aa00a9f0a9e0a9d0a9d,0xab30ab30ab30ab20ab10ab00ab00aaf0aae0aad0aad0aac0aac0aab0aaa0aa9,0xaba0aba0aba0ab90ab80ab70ab70ab70ab60ab60ab60ab50ab50ab40ab40ab4,0x10e010d010d010d010c0abe0abe0abe0abd0abd0abc0abc0abc0abb0abb0abb,0xac10ac10ac10ac10ac00ac00ac00ac00abf0abf0abf010f010f010f010f010e,0xac60ac60ac60ac50ac40ac40ac40ac40ac30ac30ac30ac30ac20ac20ac20ac2,0xacb0acb0aca0aca0aca0aca0ac90ac90ac90ac90ac80ac80ac70ac70ac70ac6,0xad10ad10ad10ad00ad00ad00acf0acf0ace0ace0ace0acd0acc0acc0acc0acb,0xada0ada0ada0ad90ad80ad70ad70ad60ad60ad50ad50ad40ad30ad30ad20ad2,0xae40ae30ae30ae20ae10ae00ae00adf0ade0ade0ade0add0adc0adc0adc0adb,0x13e0aeb013d013b013b013a0aea0ae90ae80ae801360ae70ae601330ae50ae4,0x14a0149014801470146014501450aef01430aee0aed01410aec01400140013f,0x15701560155015401530152015101510150014f014f014e014d014c014c014b,0x1630163016201610160015f015f015f015e015d015d015c015b015a01590158,0x17201710170016f016e016d016c016c016b016a016901680167016601650164,0xaf30af2017e0af1017d017b017b017901790af0017701770176017501740173,0xafc0afc0afb0afb0afa0af90af90af80af80af701830af60af50af40af40180,0xb060b050b050b040b040b030b030b020b010b000b000aff0aff0afe0afe0afd,0xb0e0b0d0b0c0b0c0b0c0b0b0b0b0b0a0b0a0b090b090b080b080b070b070b07,0xb160b160b150b150b140b130b130b130b120b120b120b110b110b100b100b0f,0xb1d0b1c0b1b0b1b0b1a0b1a0b190b190b180b180b180b180b170b170b170b16,0xb230b220b220b210b210b210b200b200b200b1f0b1f0b1f0b1f0b1e0b1e0b1d,0xb2b0b2a0b2a0b290b270b280b270b260b260b250b250b250b240b240b240b23,0xb300b300b300b300b2f0b2f0b2e0b2e0b2d0b2d0b2d0b2d0b2c0b2c0b2b0b2b,0xb3a0b390b390b390b380b370b360b360b350b350b340b330b320b320b310b31,0xb440b430b420b420b410b410b410b400b3f0b3f0b3e0b3d0b3d0b3c0b3b0b3b,0xb4e0b4e0b4d0b4c0b4b0b4b0b4a0b490b490b480b470b470b460b460b450b44,0xb580b580b570b570b560b560b550b550b540b540b530b520b510b500b4f0b4f,0xb620b620b610b610b600b5f0b5f0b5e0b5e0b5d0b5c0b5b0b5a0b5a0b5a0b59,0xb6d0b6d0b6c0b6b0b6a05360b690b680b670b670b660b660b650b640b640b63,0xb790b780b770b760b750b750b7402030b730b720b720b710b700b6f0b6f0b6e,0x216021702160215021402140b7b0212021202100210020f0b7a020c020c020b,0xb7e0225022502230b7d022202210221021f0b7c021d021d021b021a021a0218,0xb84023402340b830b8202300230022e022e022c0b81022b0b8002290b7f0227,0x2440b8e02420b8d0b8c0b8b023e023e0b8a0b89023b0b880b870b860b850b85,0x24f024e024d024c024b024b0b95024a0b9402490b9302480b920b910b900b8f,0x25b025a0259025902580257025702560256025502540253025202510250024f,0x26602650265026502640264026302630262026102610260025f025e025d025c,0x26f0270026f026e026d026d026d026c026b026b026b026a0269026802670267,0x27602760275027502750274027402730273027302720272027202710271026f,0x278027802780277027702780277027702770277027702770277027602760276,0xb990b990b990b980b980b980b970b960b960b960b960b960b960b9602780278,0xba10ba00b9f0b9f0b9e0b9e0b9d0b9d0b9c0b9c0b9b0b9a0b9a0b9a0b9a0b99,0xbab0bab0baa0ba90ba80ba70ba70ba60ba60ba50ba50ba40ba20ba30ba20ba1,0xbb70bb70bb60bb50bb40bb40bb40bb30bb30bb20bb10bb00baf0bae0bad0bac,0xbc20bc10bc10bc00bc00bbf0bbe0bbd0bbd0bbc0bbc0bbb0bba0bb90bb80bb8,0xbd00bcf0bce0bcd0bcc0bcc0bcb0bca0bc90bc80bc70bc70bc60bc50bc40bc3,0xbde0bdd0bdc0bdb0bda0bd90bd90bd80bd70bd70bd60bd50bd40bd30bd20bd1,0xbea0be90be90be80be70be70be60be50be50be40be40be30be20be10be00bdf,0x2d602d502d502d40bef0bef0bee02d102d002d00bed0bed0bec02cc02cc0beb,0xbf80bf70bf60bf50bf40bf30bf30bf20bf20bf10bf00bf002d802d802d702d7,0xc040c030c030c020c010c000bff0bfe0bfd0bfc0bfb0bfb0bfa0bf90bf902e3,0xc100c0f0c0f0c0e0c0d0c0d0c0c0c0b0c0a0c090c080c070c060c060c050c05,0xc1d0c1c0c1c0c1b0c1a0c190c180c170c160c150c150c140c130c120c110c11,0xc280c270c260c260c250c250c240c240c230c230c220c210c200c1f0c1e0c1e,0xc350c340c330c330c320c320c310c300c2f0c2e0c2e0c2d0c2c0c2b0c2a0c29,0xc420c410c410c400c3f0c3f0c3e0c3d0c3c0c3b0c3a0c390c380c370c370c36,0xc4b0c4b0c4a0c4a0c490c480c470c470c470c460c460c450c440c440c430c42,0xc530c520c520c520c520c520c510c500c4f0c4e0c4d0c4d0c4d0c4c0c4c0c4c,0xc560c560c550c550c550c540c540c540c540c540c540c54034203420c530c53,0xc5c0c5b0c5b0c5b0c5b0c5a0c5a0c580c580c590c580c580c580c580c570c56,0x34f034e034d034d034c034c034c034c034b034a034a034a034903490c5c0c5c,0x35803580358035703560355035503540352035303520351035103510350034f,0x36403630363036203610360035f035e035e035d035c035b035b035a03590359,0x370036f036e036d036d036c036c036b036b036a036903680367036603660365,0x37c037b037b037a037903780377037603760375037503740373037203710371,0xc6003890c5f03870c5e03860c5d03840383038203810380037f037f037e037d,0x3980397039703960c630394039303920c6203910c61038f038f038d038d038b,0xc6503a303a30c6403a103a0039f039e039d039d039d039c039c039b039a0399,0xc6c0c6b0c6b0c6a0c6903ae03ae0c6803ab03ab0c6703a803a80c6603a503a5,0xc770c760c760c750c750c740c730c730c720c710c710c700c6f0c6f0c6e0c6d,0xc810c800c800c7f0c7e0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c7a0c790c780c78,0xc8a0c890c880c880c870c860c860c860c850c840c840c830c830c820c820c81,0xc930c930c920c910c910c900c900c8f0c8f0c8e0c8d0c8d0c8c0c8b0c8b0c8b,0xc9b0c9a0c9a0c9a0c990c980c980c980c970c970c960c960c950c940c940c94,0xca40ca30ca20ca20ca20ca10ca00ca00c9f0c9f0c9e0c9d0c9d0c9d0c9c0c9b,0xcaa0caa0ca90ca90ca80ca80ca80ca80ca70ca70ca60ca60ca50ca50ca50ca5,0xcb10cb00cb00cb00caf0caf0cae0cad0cad0cac0cac0cac0cab0cab0cab0cab,0xcba0cba0cb90cb80cb80cb80cb70cb70cb70cb60cb50cb40cb30cb20cb20cb1,0xcc10cc10cc10cc00cbe0cbe0cbf0cbe0cbd0cbc0cbc0cbc0cbb0cbb0cbb0cba,0xcc90cc90cc80cc70cc70cc70cc70cc60cc50cc40cc40cc40cc30cc30cc20cc2,0xcd10cd10cd10cd00ccf0ccf0cce0ccd0ccd0ccc0ccc0ccb0ccb0ccb0cca0cca,0xcdc0cdc0cdb0cda0cd90cd80cd70cd70cd60cd60cd50cd50cd40cd40cd30cd2,0xce80ce70ce70ce60ce50ce50ce40ce30ce20ce10ce00cdf0cdf0cde0cde0cdd,0xcf30cf20cf10cf00cef0cef0cee0ced0ced0cec0cec0ceb0cea0cea0ce90ce8,0x4510cf90cf9044f0cf8044d0cf7044b0cf604490cf504460446044404440cf4,0x45f045e045d045c045b045b045a0459045804560456045504540cfa04530452,0x46c046b046a046904680467046604650464046304630cfb0462046104600460,0x47b0d0004790478047704760cff04750cfe04730cfd04710cfc046f046e046d,0x48804860486048504840483048204810480047f047f047e047e047d047d047c,0xd04049204920d030d0304900490048e048e0d02048c048c048a048a04890d01,0xd0d0d0d0d0c0d0c0d0b0d0a0d0a049a0d090d080d0804970d070d060d050494,0xd150d150d150d140d140d130d120d120d120d110d110d100d100d0f0d0e0d0e,0xd1b0d1a0d1a0d1a0d1a0d190d190d190d190d180d170d170d170d160d160d16,0xd200d200d1f0d1f0d1f0d1f0d1e0d1d0d1d0d1d0d1d0d1d0d1d0d1c0d1b0d1b,0xd260d260d260d250d250d250d240d230d230d230d230d230d220d220d210d21,0xd2d0d2d0d2d0d2c0d2c0d2c0d2b0d2a0d2a0d290d280d280d270d270d270d27,0xd350d350d340d330d330d320d320d320d310d310d300d300d300d2f0d2e0d2e,0xd3f0d3f0d3e0d3d0d3c0d3b0d3b0d3b0d3a0d3a0d390d380d380d370d370d36,0xd490d480d480d470d460d460d450d440d440d430d420d420d410d410d410d40,0xd540d530d530d530d520d510d510d500d4f0d4e0d4d0d4c0d4b0d4b0d4a0d4a,0xd600d5f0d5f0d5e0d5e0d5d0d5c0d5b0d5a0d5a0d590d580d570d560d550d55,0xd6a0d690d690d680d670d670d660d660d650d640d640d630d620d620d610d61,0xd770d760d750d740d730d720d720d710d700d700d6f0d6e0d6e0d6d0d6c0d6b,0x51905190d7c05160516051505140d7b0d7b0d7a0d790d790d780d77]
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

def localPhase3 : Phase := ⟨219,74,576,64⟩
def refs3 : Array ℕ := #[0x2090524052305230d7f05200520051f0d7e0d7d051d051c051b051b051a0217,0xd8b0d8a0d8a0d890d880d870d86052e0d850d840d840d830d820d810d800209,0xd980d970d960d960d950d940d940d930d920d910d900d900d8f0d8e0d8d0d8c,0xda40da30da20da10da00d9f0d9f0d9f0d9e0d9d0d9c0d9b0d9b0d9a0d9a0d99,0xdb10db10db00daf0dae0dad0dac0dab0daa0da90da80da70da60da60da60da5,0xdbb0db90dba0db90db80db70db70db60db60db50db50db50db40db30db20db2,0xdc10dc00dc00dc00dc00dbf0dbf0dbf0dbe0dbe0dbe0dbd0dbc0dbc0dbb0dbb,0x57005700dc40dc40dc4056e056e056e0dc30dc30dc20dc20dc20a2f0dc10dc1,0x573057305730573057305730dc60dc605710dc50dc50dc50dc50dc50dc50dc5,0x574057405730573057305730573057305730573057305730573057305730573,0xdc7057a057a0579057905790579057805780577057505770577057505750574,0xdcc0dcb0dcb0dca0dca057f057f0dc9057d057d057d0dc8057b057b057b0dc7,0xdd50dd50dd50dd40dd40dd30dd30dd20dd10dd10dd10dd00dd00dcf0dce0dcd,0xde00ddf0ddf0dde0ddd0ddc0ddb0dda0dd90dd80dd80dd70dd7058e0dd60dd6,0xdeb0dea0de90de90de80de80de70de60de50de40de40de30de30de20de10de0,0xdf60df50df50df40df40df30df20df10df00def0def0dee0dee0ded0ded0dec,0xe0305ba0e020e020e010e000dff0dfe0dfd0dfc0dfb0dfa0df90df80df80df7,0x5c605c605c50e0805c405c305c30e0705c00e060e0605be0e050e0505bc0e04,0xe0c0e0b05cc05cc0e0a05ca05ca05c90e09015f015f015f015e05c805c805c7,0xe150e140e140e130e130e120e110e110e100e0f0e0f0e0e0e0d05cf05cf0e0c,0xe210e200e1f0e1f0e1e0e1d0e1d0e1c0e1c0e1b0e1a0e1a0e190e180e170e16,0xe2c0e2b0e2b0e2a0e290e280e280e270e260e260e250e250e240e230e220e21,0xe370e360e350e350e340e330e320e320e310e310e300e300e2f0e2e0e2e0e2d,0xaa80aa80aa50aa50aa40e3e0e3e0e3d0e3d0e3c0e3b0e3b0e3a0e390e380e38,0xab30ab30ab30ab20ab10ab00ab00aaf0aae0aad0aad0aac0aac0aab0aa90aa9,0xaba0aba0aba0ab90ab80ab70ab70ab70ab60ab60ab60ab50ab50ab40ab40ab4,0x10e010d010d010d010c0abe0abe0abe0abd0abd0abc0abc0abc0abb0abb0abb,0xac10ac10ac10ac10ac00ac00ac00ac00abf0abf0abf010f010f010f010f010e,0xac60ac60ac60ac50ac40ac40ac40ac40ac30ac30ac30ac30ac20ac20ac20ac2,0xacb0acb0aca0aca0aca0aca0ac90ac90ac90ac90ac80ac80ac70ac70ac70ac6,0xad10ad10ad10ad00ad00ad00acf0acf0ace0ace0ace0acd0acc0acc0acc0acb,0xada0e3f0ada0ad90ad80ad70ad70ad60ad60ad50ad50ad40ad30ad30ad20ad2,0xe470e460e460e450e440e430e430e420e410e410e410add0adc0e400e400adb,0x6170e4e06160614061406130e4d0e4c0e4b0e4b060f0e4a0e49060c0e480e47,0x623062206210620061f061e061e0e52061c0e510e50061a0e4f061906190618,0x63106310630062f062e062d062c062b062a0629062806270626062506250624,0x63a063a0639063800b200b100b100b100b00637063706360635063406330632,0x6490648064706460645064406430643064206410640063f063e063d063c063b,0xe560e5506550e54065406520652065006500e53064e064e064d064c064b064a,0xe600e5f0e5e0e5e0e5d0e5c0e5c0e5b0e5b0e5a065a0e590e580e570e570657,0xe6a0e690e690e680e680e670e670e660e650e640e640e630e630e620e620e61,0xe730e730e720e710e710e700e6f0e6e0e6e0e6d0e6d0e6c0e6c0e6b0e6b0e6b,0xe7a0e7a0e790e790e780e770e770e770e760e760e760e750e750e740e740e74,0xe810e800e800e800e7f0e7f0e7e0e7e0e7d0e7d0e7c0e7c0e7b0e7b0e7b0e7a,0x6900e870e860e850e850e850e840e840e840e830e830e830e830e820e820e81,0xe8b0e8a0e8a0e8a0e890e890e890e880e880693069306930691069106910690,0xe920e920e920e920e910e910e900e900e8f0e8f0e8f0e8e0e8d0e8c0e8b0e8b,0xe9d0e9c0e9c0e9c0e9b0e9a0e990e980e960e970e960e950e940e940e930e93,0xea80ea70ea70ea60ea40ea50ea40ea30ea20ea20ea10ea00ea00e9f0e9e0e9e,0xeb20eb20eb10eb00eaf0eaf0eae0ead0ead0eac0eab0eab0eaa0eaa0ea90ea8,0xebb0eba0eb90eb90eb80eb80eb70eb70eb60eb60eb50eb50eb40eb40eb30eb3,0xec40ec40ec30ec30ec20ec10ec10ec00ec00ebf0ebf0ebe0ebd0ebd0ebd0ebc,0xed00ed00ecf0ece0ecd0ecc0ecc0ecb0eca0eca0ec90ec90ec80ec70ec60ec5,0xedc0edb0edb0eda0ed90ed90ed806db0ed70ed60ed60ed50ed40ed30ed20ed1,0x6ed06ed06ed06ec06eb06eb0edf06e906e906e706e706e60ede0edd06e306e2,0xee306fb06fb06f90ee206f806f706f706f50ee106f306f306f106f00ee006ee,0xee9070a070a0ee80ee7070607060704070407020ee607010ee506ff0ee406fd,0x71a0ef40ef30ef20ef10ef0071407140eef0eee07110eed0eec0eeb0eea0eea,0x725072407230722072107210efa07200ef9071f0ef8071e0ef70ef6071c0ef5,0x73207310730072f072e072d072c072b072b072a072907280727072607260725,0x73c073b073b073b073a073a0739073907380737073707360735073407340733,0x7450745074507440743074307430742074107410740073f073e073d073d073d,0x74c074c074c074c074c074b074b074a074a074a074907480748074707460745,0x74f074f074e074e074e074e074e074e074e074e074e074e074e074d074c074c,0xefe0efe0efe0efd0efd0efd0efc0efb0efb0efb0efb0efb0efb0efb074f074f,0xf060f050f040f040f030f030f020f020f010f010f000eff0eff0eff0eff0efe,0xf0f0f0f0f0e0f0d0f0c0f0b0f0b0f0a0f0a0f090f090f090f080f080f070f06,0xf1b0f1b0f1a0f190f180f180f170f160f160f150f140f130f120f110f110f10,0xf260f250f250f240f240f230f230f220f220f210f200f1f0f1e0f1d0f1c0f1c,0xf340f330f320f310f300f300f2f0f2e0f2d0f2c0f2b0f2b0f2a0f290f280f27,0xf410f400f400f3f0f3e0f3d0f3c0f3b0f3a0f3a0f390f380f370f360f360f35,0xf4e0f4d0f4d0f4c0f4b0f4b0f4a0f490f490f480f470f460f450f440f430f42,0x7ae07ad07ad07ac0f550f540f5307a807a707a70f520f520f5107a30f500f4f,0xf5c0f5b0f5b0f5a0f590f580f580f570f570f5607ae07ae07af07af07af07af,0xf690f680f670f660f650f640f640f630f620f610f600f600f5f0f5e0f5d07b9,0xf750f740f740f730f720f720f710f700f6f0f6e0f6d0f6c0f6b0f6b0f6a0f6a,0xf820f810f800f7f0f7e0f7d0f7d0f7c0f7b0f7a0f7a0f790f780f770f760f76,0xf8f0f8e0f8d0f8d0f8c0f8c0f8b0f8a0f890f880f870f860f850f840f830f83,0xf9c0f9b0f9a0f9a0f990f990f980f970f960f950f950f940f930f920f910f90,0xfa90fa80fa80fa70fa60fa60fa50fa40fa30fa20fa10fa00f9f0f9e0f9e0f9d,0xfb20fb20fb10fb10fb00faf0fae0fae0fae0fad0fad0fac0fab0fab0faa0fa9,0xfba0fb90fb90fb90fb90fb90fb80fb70fb60fb50fb40fb40fb40fb30fb30fb3,0xfbf0fbf0fbf0fbe0fbe0fbd0fbc0fbc0fbc0fbc0fbc0fbc0fbb0fbb0fba0fba,0xfc50fc40fc40fc40fc40fc30fc30fc20fc20fc20fc10fc10fc10fc10fc00fbf,0x82a08290829082908280828082708270826082508250825082408240fc50fc5,0x833083408330832083108300830082f082e082e082d082c082c082c082b082a,0x84108400840083f083e083d083c083b083b083a083908380838083708360835,0x84d084c084b084a084a08490849084808480847084708460845084408430842,0x859085808580857085608550854085308530852085208510850084f084e084e,0xfc80866086608640fc708630fc608610860085f085e085d085c085c085b085a,0x8740873087308720fcb08700870086f0fca086e0fc9086c086c086a086a0868,0xc6503a303a30c6403a103a0039f039e039d039d039d08770877039b08760875,0xfcf0fce0c6b0fcd0fcc03ae03ae0c6803ab03ab0c6703a803a80c6603a503a5,0xfdb0fda0fda0fd90fd90fd80fd70fd70fd60fd50fd40fd30fd20fd20fd10fd0,0xfe60fe50fe50fe40fe30fe30fe20fe20fe10fe00fe00fdf0fdf0fde0fdd0fdc,0xff00fef0fee0fee0fed0fec0fec0fec0feb0fea0fe90fe80fe80fe70fe70fe6,0xff90ff90ff80ff80ff80ff70ff60ff50ff50ff40ff30ff30ff20ff10ff10ff1,0x100310021001100110000fff0fff0fff0ffe0ffe0ffd0ffc0ffb0ffa0ffa0ffa,0x100d100c100b100b100b100a1009100810071006100510041004100410031003,0x101410141013101310121012101210121011101110101010100f100f100e100e,0x101b101a101a101a101910191018101710171016101610161015101510151015,0x102310231022102110211021102010201020101f101f101e101d101d101c101b,0x102a102a102a1029102710271028102710261025102510251024102410241023,0x1032103210311030103010301030102f102e102d102d102d102c102c102b102b,0x103a103a103a1039103810381037103610361035103510341034103410331033,0x10451045104410431042104110401040103f103f103e103e103d103d103c103b,0x1050104f104f104e104d104d104c104c104b104a104910481048104710471046,0x105d105c105b105a105910591058105710571056105510541053105210511050,0x92010621062091e1061091c1060091a09180918105f0915091509130913105e,0x92d092c092c092b092a092a0929092809271064092509240923106309220921,0x939093809370936093509340934093309320931093110650930092f092e092e,0x94610690945094409430942106809411067093f093f093d1066093c093b093a,0x953095109510950094f094e094e094d094c094b094a09490949094809480947,0x106e106d095d106c106c095b095b09590959106b09570957095509550954106a,0x1077107710761076107510741073096410721071107109611070106f106f095f,0x108010801080107f107f107e107d107d107d107c107b107a107a107910781078,0x1087108610851085108510841084108410841083108310831083108210811081,0x108c108c108b108c108c108b108a108910891089108910891089108810871087,0x1092109210921091109110911090108f108f108f108f108f108e108e108d108d,0x1099109910991098109810981097109610961095109410941093109310931093,0x10a210a210a110a010a0109f109f109f109e109e109d109c109c109b109a109a,0x10ad10ac10ab10ab10aa10a910a910a910a810a810a710a610a610a510a410a3,0x10b810b710b610b510b410b410b410b310b310b210b110b110b010b010af10ae,0x10c310c210c110c110c010bf10bf10be10bd10bc10bc10bb10ba10ba10b910b9,0x10ce10cd10cc10cb10cb10ca10c910c810c710c710c710c610c510c510c410c4,0x10d910d810d710d610d510d510d410d410d310d210d210d110d010d010cf10cf,0x10e510e410e310e210e110e010e010df10de10de10dd10dc10dc10db10db10da,0x217021709e209e210ea09df09df09de09dd10e910e910e810e710e710e610e5]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  · have hR0_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((576:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
