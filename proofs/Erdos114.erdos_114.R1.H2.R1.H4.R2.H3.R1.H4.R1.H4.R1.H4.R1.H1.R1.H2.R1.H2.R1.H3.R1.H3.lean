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
  | 0 => #[0x3f3c00,0x403b00,0x10000f403c01,0x1c001c403c02,0x280027403c03,0x320032403c04,0x4f004f413c05,0x570056413c06,0x60005e413c07,0x680066413c08,0x740072423c08,0x7b0079423c09,0x830080423c0a,0x940091433c0b,0x9b0098433c0c,0xa2009e433c0d,0xaa00a5433c0e,0xb100ad443c0e,0xb800b3443c0f,0xbf00ba443c10,0xc600c1453c10,0xcd00c7453c11,0xd400ce453c12,0xe100da463c13,0xe800e0463c14,0xf500ec473c15,0xfb00f2473c16,0x10700fd483c17,0x10e0103483c18,0x11a010e493c19,0x12501184a3c1a,0x12c011e4a3c1b,0x13301234a3c1c,0x13e012d4b3c1d,0x14901374c3c1e,0x15301404d3c1f,0x15a01464d3c20,0x164014f4e3c21,0x16f01584f3c22,0x175015d4f3c23,0x1800166503c24,0x18a016e513c25,0x1900173513c26,0x1940176523c26,0x19a017b523c27,0x19e017e533c27,0x1a40183533c28,0x1ae018b543c29,0x1b80193553c2a,0x1be0198553c2b,0x1c1019a563c2b,0x1c8019f563c2c,0x1cb01a2573c2c,0x1d101a6573c2d,0x1d401a9583c2d,0x1db01ad583c2e,0x1de01b0593c2e,0x1e401b4593c2f,0x1ee01bb5a3c30,0x1f101be5b3c30,0x1f701c25b3c31,0x20101c85c3c32,0x20a01ce5d3c33,0x21301d55e3c34]
  | 1 => #[0x21c01da5f3c35,0x21f01dd603c35,0x22501e0603c36,0x22801e2613c36,0x22e01e6613c37,0x23101e8623c37,0x23701eb623c38,0x23a01ed633c38,0x24001f0633c39,0x24301f2643c39,0x24901f5643c3a,0x24c01f7653c3a,0x25501fc663c3b,0x25701fd673c3b,0x25d0200673c3c,0x2600202683c3c,0x2660204683c3d,0x2680206693c3d,0x26b02076a3c3d,0x271020a6a3c3e,0x273020b6b3c3e,0x27a020e6b3c3f,0x27c020f6c3c3f,0x27e02106d3c3f,0x278020e6d3c3e,0x275020d6c3c3e,0x26f020a6c3c3d,0x26802086c3c3c,0x26602066b3c3c,0x26002046b3c3b,0x25e02026a3c3b,0x25701ff6a3c3a,0x24e01fb693c39,0x24601f6683c38,0x24401f3683b38,0x23d01f1673c37,0x23c01ee673b37,0x23601ee673c36,0x23401ec663c36,0x22c01e6663b35,0x22a01e4653b35,0x22301e1653b34,0x22101df643b34,0x21b01db643b33,0x21201d6633b32,0x20901d0623b31,0x20001ca613b30,0x1f701c3603b2f,0x1ee01bd5f3b2e,0x1e701b95f3b2d,0x1e401b75e3b2d,0x1de01b25e3b2c,0x1db01b05d3b2c,0x1d501ac5d3b2b,0x1cc01a55c3b2a,0x1c3019e5b3b29,0x1b901965a3b28,0x1b0018f593b27,0x1aa018a593b26,0x1a60187583b26,0x1a00183583b25,0x197017b573b24,0x18d0173563b23,0x183016b553b22]
  | 2 => #[0x17a0163543b21,0x173015e543b20,0x1690155533b1f,0x15f014d523b1e,0x15f014c523a1e,0x1550144513b1d,0x14f013f513b1c,0x1440135503a1b,0x13a012c4f3a1a,0x12f01224e3a19,0x129011d4e3a18,0x11e01134d3a17,0x118010e4d3a16,0x11401094c3a16,0x10d01044c3a15,0x10800ff4b3a15,0x10200fa4b3a14,0xfc00f44b3a13,0xf700ef4a3a13,0xf000e94a3a12,0xe500de493a11,0xd800d3483a10,0xd200cd483a0f,0xcc00c7473a0f,0xc500c1473a0e,0xb800b4463a0d,0xb200ae463a0c,0xac00a9463a0b,0xa400a1453a0b,0x9d009b453a0a,0x8e008c443a09,0x880086443a08,0x770076433a07,0x710070433a06,0x5e005d423a05,0x470047413a04,0x400040413903,0x400040413a03,0x3a003a413a02,0xf000f403901,0x403900,0x3f3900,0x3e3901,0x3e3902,0x3e3903,0x3d3904,0x3d3905,0x3c3906,0x3c3907,0x3c3908,0x3b3908,0x3b3909,0x3b390a,0x3b390b,0x3a390c,0x1400113a390d,0x3500313a390e,0x4900443a390f,0x460041393910,0x450040393810,0x580052393911,0x670060393912,0x73006c393813,0x800078393814]
  | 3 => #[0x8c0083393815,0x810078383815,0x8d0084383816,0x99008f383817,0xa40099383818,0xae00a3383819,0xb900ac38381a,0xc300b538381b,0xcd00be38381c,0xd600c738381d,0xe000cf38381e,0xe900d838381f,0xf200e0383820,0xfb00e8383821,0x10400ef383822,0x10900f4393722,0x11300fc393823,0x11a0102393724,0x1230109393725,0x12b0111393726,0x1340117393727,0x14101233a3728,0x149012a3a3729,0x15101303a372a,0x15601343b372a,0x15e013b3b372b,0x16601413b372c,0x172014b3c372d,0x17a01513c372e,0x17e01553d372e,0x186015b3d372f,0x18e01603d3730,0x19001623e3630,0x19801673e3631,0x1a0016d3e3632,0x1a301703f3632,0x1ab01763f3633,0x1af0179403633,0x1b6017e403634,0x1c10186413635,0x1c8018b413636,0x1cb018d423636,0x1d60195433637,0x1e0019c443638,0x1ea01a3453639,0x1e901a0453539,0x1f301a646353a,0x1f601a947353a,0x1fd01ad47353b,0x20001af48353b,0x20a01b549353c,0x20c01b74a353c,0x21301bb4a353d,0x21601bd4b353d,0x21901bf4c353d,0x21901bd4d343d,0x22201c44d353e,0x22301c34e343e,0x22501c54f343e,0x22801c650343e,0x22f01c950343f,0x23101cb51343f,0x23401cd52343f,0x23601ce53343f]
  | 4 => #[0x23701cd54333f,0x23901d054343f,0x23901ce55333f,0x23c01d056333f,0x23e01d157333f,0x23a01d058333e,0x23c01d259333e,0x23a01ce59323e,0x23801d15a333d,0x23601cd5a323d,0x23801cf5b323d,0x23201cc5b323c,0x22e01cb5c323b,0x22701c95c323a,0x22201c45d3139,0x21b01c25d3138,0x21501bf5d3137,0x20f01bc5d3136,0x20801ba5d3135,0x20201b75d3134,0x20101b45d3034,0x1fc01b45d3133,0x1fa01b15d3033,0x1f401ae5d3032,0x1ee01ab5d3031,0x1e501a55c3030,0x1df01a25c302f,0x1d9019f5c302e,0x1d3019c5c302d,0x1d001995b302d,0x1ca01965b302c,0x1c401925b302b,0x1c301905b2f2b,0x1ba018a5a2f2a,0x1b401865a2f29,0x1ae01835a2f28,0x1a5017c592f27,0x19f0178592f26,0x1960172582f25,0x190016e582f24,0x18c016b572f24,0x1870167572f23,0x1860165572e23,0x1800161572e22,0x177015a562e21,0x1710156562e20,0x16d0152552e20,0x167014e552e1f,0x15e0146542e1e,0x1580142542e1d,0x14f013a532e1c,0x1490136532e1b,0x1450132522e1b,0x13f012e522e1a,0x1350125512e19,0x1350124512d19,0x12f0120512d18,0x12b011c502d18,0x1250117502d17,0x1200113502d16,0x11b010e4f2d16,0x116010a4f2d15,0x10b01004e2d14,0x10100f74d2d13]
  | 5 => #[0xfb00f24d2d12,0xf600ed4c2d12,0xf000e84c2d11,0xe500de4b2d10,0xe000da4b2d0f,0xda00d34a2c0f,0xd400ce4a2c0e,0xc800c3492c0d,0xc300bf492c0c,0xbc00b8482c0c,0xb700b3482c0b,0xaa00a7472c0a,0x9d009a462c09,0x980096462c08,0x8f008d452c08,0x8a0088452c07,0x850083452c06,0x7a0079442c06,0x6a0069432c05,0x640064432c04,0x640064432b04,0x510051422b03,0x390039412b02,0x380038412b01,0x402b00,0x3f2b00,0x3e2b01,0x3d2b01,0x3d2b02,0x3c2b03,0x3b2b04,0x3b2b05,0x3a2a05,0x3a2a06,0x392a07,0x392a08,0x382a08,0x382a09,0x372a0a,0x362a0b,0x362a0c,0x352a0c,0x352a0d,0x34290d,0x342a0e,0x332a0f,0x332910,0x322910,0x322911,0x312912,0x302913,0x302914,0x2f2914,0x2f2915,0x2e2916,0x2e2917,0x2d2917,0x2d2818,0x2c2819,0x2b281a,0x2b281b,0x2a281c,0x2a281d,0x29281e]
  | 6 => #[0x28281f,0x28271f,0x270017282820,0x310020272821,0x2a0019272721,0x4b0037272722,0x340021262722,0x52003c262723,0x680050262724,0x6e0055252725,0x800065252726,0x730059242726,0x850069242727,0x950077242728,0x870069232628,0x970077232629,0xa5008423262a,0xaa008722262b,0xb8009322262c,0xc5009d22262d,0xc900a121262e,0xc6009d21252e,0xd300a721252f,0xdf00b1212530,0xea00ba212531,0xe300b4202531,0xef00bd202532,0xfa00c5202533,0xf700c1202433,0x10500ce202534,0x10c00d2202435,0x11600d9202436,0x12100e1202437,0x12b00e8202438,0x13000ec212438,0x13900f3212439,0x13600ef212339,0x14000f521233a,0x14900fb21233b,0x14e00ff22233b,0x157010522233c,0x154010122223c,0x158010523223c,0x161010a23223d,0x166010e24223d,0x16e011324223e,0x173011625223e,0x16f011125213e,0x174011526213e,0x17c011926213f,0x180011c27213f,0x184012028213f,0x185011e29203f,0x18901212a203f,0x18d01232b203f,0x19101262c203f,0x19101242d1f3f,0x19501272e1f3f,0x19101262f1f3e,0x1950129301f3e,0x199012b311f3e,0x1960126311e3e,0x1920125321e3d,0x1960128331e3d]
  | 7 => #[0x1920127341e3c,0x196012a351e3c,0x1970127361d3c,0x1900124361d3b,0x1940127371d3b,0x18d0124371d3a,0x1900126381d3a,0x1940129391d3a,0x18d0126391d39,0x19101293a1d39,0x18701203a1c38,0x18b01233b1c38,0x18401203b1c37,0x18801233c1c37,0x18101203c1c36,0x18501233d1c36,0x17f01203d1c35,0x18301233e1c35,0x17c01203e1c34,0x179011b3e1b34,0x177011b3f1b33,0x174011b401b32,0x16e0119401b31,0x171011b411b31,0x16b0119411b30,0x1650116411b2f,0x1660114421a2f,0x1600111421a2e,0x15d0111431a2d,0x157010e431a2c,0x150010c431a2b,0x154010e441a2b,0x14e010c441a2a,0x1460104441929,0x1440105451928,0x13e0102451927,0x13800ff451926,0x13200fc451925,0x13000fc461924,0x12a00f9461923,0x12800f6461823,0x12200f3461822,0x11c00ef461821,0x11600ec461820,0x11000e946181f,0x10b00e646181e,0x10500e246181d,0xff00df46181c,0xfd00dc46171c,0xf800d846171b,0xf200d546171a,0xec00d1461719,0xe600cd461718,0xe100ca461717,0xdf00c7461617,0xdb00c6461716,0xd500c2461715,0xd400c0461615,0xcf00bc461614,0xc900b8461613,0xc400b5461612,0xbd00ae451612,0xb700aa451611,0xb200a6451610]
  | 8 => #[0xac00a245160f,0xac00a145150f,0xa6009c45150e,0x99009044150d,0x93008c44150c,0x8e008844150b,0x89008444150a,0x7f007a43150a,0x7a0075431509,0x740071431508,0x6f006c431507,0x630060421407,0x5d005b421406,0x580056421405,0x530052421404,0x420041411404,0x3d003c411403,0x170017401402,0xd000d401401,0x401400,0x3f1400,0x3f1300,0x3e1301,0x3e1302,0x3d1303,0x3d1304,0x3c1304,0x3c1205,0x3c1306,0x3b1307,0x3b1207,0x3a1208,0x391209,0x39120a,0x38120b,0x38120c,0x37120d,0x37110d,0x36110e,0x36110f,0x35110f,0x351110,0x351111,0x341111,0x331112,0x331113,0x321114,0x321115,0x311015,0x311016,0x301017,0x2f1017,0x2f1018,0x2e1019,0x2e101a,0x2d0f1a,0x2d101b,0x2c101c,0x2c0f1c,0x2b0f1c,0x2b0f1d,0x2a0f1e,0x2a0f1f,0x290f1f]
  | 9 => #[0x290f20,0x280f20,0x280f21,0x270e21,0x270e22,0x260e23,0x250e24,0x240e25,0x230e26,0x220e27,0x220e28,0x220d28,0x210d29,0x200d2a,0x1f0d2b,0x1e0d2c,0x1e0c2c,0x1d0d2d,0x1c0c2e,0x1c0c2f,0x1b0c2f,0x1b0c30,0x1a0c30,0x1a0c31,0x190c31,0x190b31,0x190b32,0x190b33,0x180b33,0x180b34,0x170b34,0x170b35,0x160b36,0x160a36,0x160a37,0x150a37,0x150a38,0x140a38,0x140a39,0x140939,0x130a39,0x13093a,0x13093b,0x12093b,0x12093c,0x12083c,0x11083c,0x11083d,0x10083d,0x10073d,0x10083e,0x10073e,0x10073f,0x10063f,0x10053f,0x11043f,0x11043e,0x12043e,0x13043e,0x13043d,0x13033d,0x14033d,0x14033c,0x15033c]
  | 10 => #[0x15023c,0x16033b,0x17023b,0x18023a,0x190239,0x1a0139,0x1a0138,0x1b0138,0x1b0137,0x1c0137,0x1d0136,0x1d0036,0x1e0135,0x1e0035,0x1e0034,0x1f0034,0x200033,0x210033,0x210032,0x220031,0x230030,0x24002f,0x25002f,0x25002e,0x26002e,0x26002d,0x27002d,0x27002c,0x28002b,0x29002a,0x2a0029,0x2b0028,0x2b0027,0x2c0026,0x2d0025,0x2e0024,0x2e0023,0x2f0023,0x2f0022,0x300021,0x310020,0x32001f,0x32001e,0x33001d,0x33001c,0x34001c,0x34001b,0x35001a,0x350019,0x360018,0x360017,0x370017,0x370016,0x380015,0x380014,0x390013,0x390012,0x3a0011,0x3a0010,0x3a000f,0x3b000f,0x3b000e,0x3b000d,0x3c000d]
  | 11 => #[0x3c000c,0x3c000b,0x3c000a,0x3d000a,0x3d0009,0x3d0008,0x3d0007,0x3e0007,0x3e0006,0x3e0005,0x3e0004,0x3e0104,0x3f0103,0x3f0002,0x3f0102,0x3f0101,0x3f0100,0x400100,0x80007400101,0x10000e400202,0x160013400203,0x1c0016400204,0x220019400205,0x28001b400206,0x2d001c400207,0x360026400308,0x3c0028400309,0x3d001d40020a,0x41002940030a,0x47002a40030b,0x4c002a40030c,0x51002b40030d,0x56002b40030e,0x4400243f030e,0x4a00263f030f,0x5000303f040f,0x5600323f0410,0x5c00343f0411,0x6200353f0412,0x6800363f0413,0x6000313e0414,0x6600333e0415,0x6c00343e0416,0x7200353e0417,0x6c003a3d0517,0x73003c3d0518,0x79003e3d0519,0x7f003f3d051a,0x73003a3c051a,0x7a003c3c051b,0x81003d3c051c,0x8800483c061c,0x8400453b061d,0x8a00473b061e,0x9100483b061f,0x8700433a061f,0x8e00453a0620,0x9400473a0621,0x8a0042390621,0x910045390622,0x8e0042380623,0x97004c380723,0x9e004f380724,0x9c004c370725]
  | 12 => #[0xa3004f370726,0xa1004c360727,0xa8004f360728,0xa80055350828,0xaf0057350829,0x9e0048340729,0xae005534082a,0xad005333082b,0xb5005633082c,0xad005232082c,0xb4005432082d,0xac005031082d,0xbd005d31092e,0xbd005c30092f,0xb500572f092f,0xbd005a2f0930,0xbd00592e0931,0xc700622d0a32,0xbe00572c0933,0xc700612c0a33,0xc800602b0a34,0xc1005c2a0a34,0xc9005f2a0a35,0xc2005b290a35,0xca005f290a36,0xd30069290b36,0xcc0064280b36,0xd50068280b37,0xce0064270b37,0xd60067270b38,0xcf0063260b38,0xd10063250b39,0xca005f240b39,0xd20062240b3a,0xdc006c240c3a,0xd50068230c3a,0xde006c230c3b,0xd70068220c3b,0xd00064210c3b,0xd90068210c3c,0xdc006e200d3c,0xcb005f1f0c3c,0xd500691f0d3c,0xde006e1f0d3d,0xd700691e0d3d,0xd000651d0d3d,0xda006a1d0d3e,0xdd006f1c0e3e,0xd6006a1b0e3e,0xd9006b1a0e3f,0xd20066190e3f,0xdb0070190f3f,0xd4006b180f3f,0xcd0066170f3f,0xd6006f17103f,0xcf006a16103f,0xc7006515103f,0xbb005e15103e,0xc5006715113e,0xbd006114113e,0xb0005a14113d,0xb9006314123d,0xac005a14123c,0x9e005114123b]
  | 13 => #[0xa7005a14133b,0x99005014133a,0x8f004714123a,0xa3005815133a,0x94004e151339,0x830042151338,0x7c003f151437,0x880048161437,0x76003c161436,0x62002d161435,0x700038171435,0x5b0029171434,0x6a0035181434,0x540025181433,0x60002f181533,0x59002b191532,0x3d0017191531,0x5200271a1531,0x3300121a1530,0x4b00221b1530,0x28000c1b152f,0x1900051c152e,0x3000111c162e,0x1c162d,0x25000b1d162d,0x1d162c,0x1500041e162c,0x1e162b,0x1f162a,0x1f1729,0x201729,0x201628,0x201728,0x211727,0x221726,0x231725,0x231724,0x241824,0x241823,0x251822,0x251821,0x261821,0x271820,0x27181f,0x28181e,0x29181d,0x29191c,0x2a191c,0x2a191b,0x2b191a,0x2b1919,0x2c1919,0x2c1918,0x2d1917,0x2e1916,0x2e1915,0x2f1a15,0x2f1a14,0x301a14,0x301a13,0x311a12,0x321a11,0x321a10,0x331a10]
  | 14 => #[0x331a0f,0x341a0e,0x351a0d,0x351b0d,0x351b0c,0x361b0c,0x371b0b,0x371b0a,0x381b0a,0x381b09,0x391b08,0x3a1b07,0x3a1b06,0x3b1b05,0x3b1c05,0x3c1c04,0x3c1c03,0x3d1c03,0x3d1c02,0x3e1c01,0x3f1c00,0x401c00,0xe000e401c01,0x380038411d01,0x390038411d02,0x500050421d03,0x550054421d04,0x670066431d05,0x6c006b431d06,0x780076441d06,0x7d007a441d07,0x82007f441d08,0x8b0089451d08,0x90008d451d09,0x9e009a461e0a,0xa3009e461e0b,0xb000aa471e0c,0xb500af471e0d,0xc100ba481e0e,0xc700be481e0f,0xd200c9491e10,0xd800cd491e11,0xe300d84a1f12,0xe900dc4a1f13,0xf300e54b1f14,0xf900e94b1f15,0xfe00ed4b1f16,0x10300f24c1f16,0x10900f64c1f17,0x10e00fa4c1f18,0x11801024d1f19,0x11901034d2019,0x11f01074d201a,0x124010b4d201b,0x12a010f4d201c,0x13401164e201d,0x139011a4e201e,0x13f011d4e201f,0x14501214e2020,0x14901254f2020,0x14f012a4f2121,0x155012e4f2122,0x15b01314f2123,0x16101344f2124]
  | 15 => #[0x16601374f2125,0x170013e502126,0x16c013b4f2126,0x1760141502127,0x1770144502227,0x17d0147502228,0x183014a502229,0x189014d50222a,0x18f014f50222b,0x194015250222c,0x19701524f222d,0x19901564f232d,0x19f01594f232e,0x1a5015b4f232f,0x1ab015e4f2330,0x1b101614f2331,0x1b401614e2332,0x1bc01684e2433,0x1c3016a4e2434,0x1c001684d2434,0x1c6016a4d2435,0x1cc016d4d2436,0x1c9016b4c2436,0x1d0016d4c2437,0x1d801744c2538,0x1d501724b2538,0x1d3016e4b2438,0x1dc01754b2539,0x1d901734a2539,0x1df01754a253a,0x1dd017349253a,0x1e3017649253b,0x1e0017448253b,0x1e7017947263c,0x1e4017746263c,0x1ea017a46263d,0x1e8017845263d,0x1e5017644263d,0x1ec017944263e,0x1eb017c43273e,0x1e9017a42273e,0x1ed017b41273f,0x1ea017940273f,0x1e701773f273f,0x1e9017b3f283f,0x1e601793e283f,0x1e401753e273f,0x1e301773d283f,0x1e001753c283f,0x1dc01723b283f,0x1d901703a283f,0x1d8017239293f,0x1d5016f38293f,0x1cd016c38293e,0x1ca016937293e,0x1c7016736293e,0x1bc016035293d,0x1be0164352a3d,0x1ba0161342a3d,0x1b8015d34293d,0x1b7015e332a3d,0x1af015a332a3c,0x1ab0157322a3c,0x1a30152322a3b]
  | 16 => #[0x1a0014f312a3b,0x198014a312a3a,0x196014b302b3a,0x18e0145302b39,0x18a01422f2b39,0x182013d2f2b38,0x17d01392e2b38,0x17501342e2b37,0x16d012e2e2b36,0x168012a2d2b36,0x16001242d2b35,0x16201272d2c35,0x15901212d2c34,0x14c01162c2c33,0x14301102c2c32,0x13a01092c2c31,0x13001022c2c30,0x12200f62b2c2f,0x11800ef2b2c2e,0x11a00f12b2d2e,0x11100e92b2d2d,0x10700e12b2d2c,0xfd00d92b2d2b,0xf200d12b2d2a,0xe800c82b2d29,0xee00ce2c2d29,0xe400c52c2d28,0xd900bc2c2d27,0xce00b32c2d26,0xd000b52c2e26,0xc500ab2c2e25,0xb900a12c2e24,0xb5009e2d2e23,0xa900932d2e22,0x9c00872d2e21,0x8e007b2d2e20,0x8a00782e2e1f,0x7b006b2e2e1e,0x6b005b2e2e1d,0x6d005d2e2f1d,0x69005b2f2f1c,0x5600492f2f1b,0x3e00322f2f1a,0x530046302f1a,0x3a002f302f19,0x60001302f18,0x312f17,0x312f16,0x322f15,0x322f14,0x332f13,0x333013,0x333012,0x343011,0x343010,0x35300f,0x36300e,0x36300d,0x37300c,0x37300b,0x38300a,0x383009,0x393008,0x3a3107]
  | 17 => #[0x3b3006,0x3b3105,0x3c3104,0x3c3103,0x3d3103,0x3d3102,0x3e3101,0x3e3100,0x3f3100,0x403100,0xf000f403101,0x3a0039413102,0x520051423103,0x570057423204,0x6a0069433205,0x7b007a443206,0x8a0089453207,0x90008e453208,0x9e009c463209,0xac00a947320a,0xb100ae47320b,0xb800b548320b,0xbe00ba48320c,0xca00c649320d,0xd000cb49320e,0xd600d14a320e,0xdc00d64a320f,0xe200dc4b330f,0xe800e14b3310,0xf200eb4c3211,0xf300ec4c3311,0xfe00f64d3312,0x10300fb4d3313,0x10801004e3313,0x10e01044e3314,0x118010e4f3315,0x1230117503316,0x12d0120513317,0x1330125513318,0x13d012e523319,0x142013252331a,0x146013653331a,0x14c013b53331b,0x150013f54331b,0x157014454341c,0x160014c55341d,0x165015055331e,0x166015155341e,0x170015956341f,0x173015c57341f,0x1790161573420,0x1820168583421,0x188016d583422,0x18c0170593422,0x1920174593423,0x19b017b5a3424,0x1a401825b3425,0x1aa01865b3426,0x1b3018d5c3427,0x1bd01965d3528,0x1c201985d3429,0x1c6019c5e3529,0x1cc01a05e352a,0x1d501a65f352b]
  | 18 => #[0x1db01aa5f352c,0x1de01ad60352c,0x1e401b060352d,0x1ed01b661352e,0x1f301ba61352f,0x1fc01bf623530,0x20201c2623531,0x20401c5633531,0x20b01c8633532,0x20c01ca633632,0x21501cf643633,0x21b01d2643634,0x22101d5643635,0x22401d7653635,0x22a01da653636,0x23001dd653637,0x23301df663637,0x23901e1663638,0x23f01e4663639,0x24501e666363a,0x24701ea66373a,0x24d01ec66373b,0x25401ef66373c,0x25a01f166373d,0x26101f366373e,0x25e01f265373e,0x26501f465373f,0x26401f664383f,0x26301f364373f,0x26201f563383f,0x26001f462383f,0x25e01f261383f,0x25b01f160383f,0x25901ef5f383f,0x25201ed5f383e,0x25001eb5e383e,0x24f01ed5d393e,0x24e01e95d383e,0x24601e85c393d,0x24401e65b393d,0x23b01e15a393c,0x23801e059393c,0x22f01db58393b,0x22d01d957393b,0x22601d557393a,0x22301d356393a,0x21a01ce553939,0x21001c8543938,0x20e01c6533938,0x20401bf523937,0x1fd01bb523936,0x1fc01bb513a36,0x1f301b5513935,0x1f201b5503a35,0x1e801ae4f3a34,0x1de01a74e3a33,0x1d401a04d3a32,0x1ca01984c3a31,0x1c301934c3a30,0x1c001914b3a30,0x1b9018c4b3a2f,0x1b601894a3a2f,0x1af01844a3a2e,0x1a4017c493a2d]
  | 19 => #[0x19a0173483a2c,0x193016e483a2b,0x18f016b473a2b,0x1880165473a2a,0x1810160473a29,0x17d015c463a29,0x1760157463a28,0x16b014e453a27,0x1640148453a26,0x158013e443a25,0x1510138443a24,0x1520139443b24,0x147012f433b23,0x13e0128433a22,0x13f0129433b22,0x1380123433b21,0x133011f423b21,0x12c0118423b20,0x1240112423b1f,0x1180107413b1e,0x1100100413b1d,0x10300f4403b1c,0xfb00ed403b1b,0xf300e6403b1a,0xeb00df403b19,0xe300d8403b18,0xdc00d23f3b18,0xd400ca3f3b17,0xcc00c23f3b16,0xc300bb3f3b15,0xbb00b33f3b14,0xb200ab3f3b13,0xa900a33f3b12,0xa0009a3e3b12,0x9700913e3b11,0x8e00883e3b10,0x84007f3e3b0f,0x7a00763e3b0e,0x6f006c3e3b0d,0x6500613e3b0c,0x5900563e3b0b,0x4d004b3e3b0a,0x3f003d3e3b09,0x2f002e3e3b08,0x1900183e3b07,0x3e3b06,0x3e3b05,0x3f3b04,0x3f3b03,0x3f3c02,0x3f3c01,0x3f3b01,0x3f3b00,0x480047413c04,0x8c008a433c0a,0xaa00a6443c0d,0xbf00ba453c0f,0xda00d4463c12,0xe700e0473c13,0xee00e6473c14,0xfa00f1483c15,0x10100f7483c16,0x10c0102493c17,0x1130108493c18]
  | 20 => #[0x11f01124a3c19,0x13001224b3c1b,0x13b012c4c3c1c,0x14201314c3c1d,0x14d013b4d3c1e,0x15701444e3c1f,0x15e01494e3c20,0x16801524f3c21,0x172015b503c22,0x1790160503c23,0x1830169513c24,0x187016c523c24,0x18d0171523c25,0x1970179533c26,0x1a10181543c27,0x1a70186543c28,0x1b1018e553c29,0x1b40191563c29,0x1bb0196563c2a,0x1c4019d573c2b,0x1ce01a4583c2c,0x1d701ac593c2d,0x1e101b25a3c2e,0x1e701b75a3c2f,0x1ea01b95b3c2f,0x1f301c05c3c30,0x1fa01c45c3c31,0x20301ca5d3c32,0x20601cd5e3c32,0x20c01d15e3c33,0x20f01d35f3c33,0x21601d75f3c34,0x21801d9603c34,0x22101df613c35,0x22a01e4623c36,0x23301ea633c37,0x23c01ef643c38,0x24501f4653c39,0x24e01f9663c3a,0x25901ff683c3b,0x2620203693c3c,0x25501fe693c3a,0x24c01f9683c39,0x24301f4673c38,0x23901ed663b37,0x22701e2643b35,0x21801d9633b33,0x20f01d3623b32,0x20601ce613b31,0x1fd01c7603b30,0x1f401c15f3b2f,0x1eb01bb5e3b2e,0x1d201a95c3b2b,0x1c901a25b3b2a,0x1c0019b5a3b29,0x1b60194593b28,0x1ad018c583b27,0x1a30184573b26,0x19d0180573b25,0x1930178563b24,0x18a0170553b23,0x1800168543b22,0x170015a533b20,0x1660152523b1f]
  | 21 => #[0x15c0149513b1e,0x15b0148513a1e,0x1510140503b1d,0x14b013b503b1c,0x14001314f3a1b,0x13601284e3a1a,0x12b011e4d3a19,0x12501194d3a18,0x11a010f4c3a17,0xfd00f44a3a14,0xf100ea493a13,0xeb00e4493a12,0xdf00d8483a11,0xbf00ba463a0e,0xaa00a7453a0c,0x950092443a0a,0x7e007c433a08,0x650064423a06,0x1c001c403a02,0x3d3906,0x3c3909,0x21001e3b390c,0x3a00363b390d,0x5900543a3910,0x5800533a3810,0x6700623a3911,0x74006e3a3912,0x8000793a3813,0x97008e393816,0xa20098393817,0xac00a2393818,0xb700ab393819,0xc100b439381a,0xca00bd39381b,0xd400c539381c,0xdd00ce39381d,0xe600d639381e,0xef00de39381f,0xfe00ec3a3820,0x10700f33a3821,0x11000fa3a3822,0x10f00f93a3722,0x11801023a3823,0x12001073a3724,0x12d01133b3725,0x135011a3b3726,0x13e01213b3727,0x14601273b3728,0x14a012c3c3728,0x15201323c3729,0x15a01393c372a,0x16701433d372b,0x16e01493d372c,0x176014f3d372d,0x17a01533e372d,0x18201593e372e,0x186015c3f372e,0x18e01623f372f,0x19501673f3730,0x1980169403630,0x19f016e403631,0x1aa0177413632,0x1b2017c413633,0x1b5017e423633]
  | 22 => #[0x1bc0184423634,0x1c7018b433635,0x1d10192443636,0x1d40195453636,0x1dc019a453637,0x1e601a1463638,0x1e901a3473638,0x1f001a7473639,0x1ee01a5473539,0x1f101a7483539,0x1f801ab48353a,0x1fb01ad49353a,0x20201b149353b,0x20501b34a353b,0x20801b54b353b,0x20f01b94b353c,0x21101bb4c353c,0x21b01c14d353d,0x21e01c34e353d,0x22001c44f353d,0x21e01c14f343d,0x22701c84f353e,0x22a01ca50353e,0x22a01c851343e,0x22d01ca52343e,0x23b01d255343f,0x23d01d356343f,0x24001d557343f,0x24001d358333f,0x24301d459333f,0x24501d65a333f,0x23e01d35a333e,0x24101d55b333e,0x23f01d15b323e,0x24301d65c333e,0x23d01d45c333d,0x23b01d05c323d,0x23d01d25d323d,0x23701cf5d323c,0x23001cd5d323b,0x23301cf5e323b,0x22c01cc5e323a,0x22401c65e3139,0x21e01c45e3138,0x22001c55f3138,0x21a01c35f3137,0x21401c05f3136,0x20e01bd5f3135,0x20501b95e3134,0x20301b65e3034,0x1ff01b65e3133,0x1fd01b35e3033,0x1f701b05e3032,0x1f101ad5e3031,0x1eb01aa5e3030,0x1e801a85d3030,0x1e201a55d302f,0x1dc01a15d302e,0x1d6019e5d302d,0x1cd01985c302c,0x1c701955c302b,0x1c601935c2f2b,0x1bd018d5b2f2a,0x1b701895b2f29]
  | 23 => #[0x1a8017f5a2f27,0x1a2017b5a2f26,0x1990175592f25,0x18a016a582f23,0x17a015d572e21,0x162014a552e1e,0x13a0129522e19,0x10600fc4e2d13,0xa500a2472c09,0x312913,0x2d2819,0x2c281a,0x2b281c,0x600012a281e,0x1b000e29281f,0xd000329271f,0x490036282821,0x450032282721,0x63004c272723,0x7b0061262725,0x900073252727,0x920073242628,0xa00080242629,0xae008c24262a,0xb3008f23262b,0xc0009a23262c,0xcc00a523262d,0xd100a822262e,0xce00a422252e,0xda00ae22252f,0xe500b7222530,0xf100c0222531,0xfb00c8222532,0x10600d0222533,0x10300cd222433,0x11000d8222534,0x11800dc222435,0x12100e3222436,0x12b00ea222437,0x13500f1222438,0x13e00f7222439,0x13b00f3222339,0x14000f7232339,0x14900fd23233a,0x153010323233b,0x157010724233b,0x160010d24233c,0x15d010824223c,0x161010c25223c,0x16a011125223d,0x16e011526223d,0x17b011d27223e,0x178011827213e,0x17c011b28213e,0x188012329213f,0x18c01262a213f,0x19001292b213f,0x19501292d203f,0x198012c2e203f,0x19c012f2f203f,0x19901292f1f3f,0x19d012c301f3f,0x1a0012e311f3f,0x19d012e321f3e]
  | 24 => #[0x1a00130331f3e,0x1a1012d341e3e,0x19a012a341e3d,0x19d012d351e3d,0x1a1012f361e3d,0x19a012c361e3c,0x19e012f371e3c,0x1a10131381e3c,0x19e012c381d3c,0x19b012c391d3b,0x19f012e3a1d3b,0x198012b3a1d3a,0x19c012e3b1d3a,0x199012e3c1d39,0x18f01263c1c38,0x19301283d1c38,0x19001283e1c37,0x18d01283f1c36,0x18a0128401c35,0x1840126401c34,0x1810120401b34,0x1850122411b34,0x17e0120411b33,0x17b0120421b32,0x175011e421b31,0x1790120431b31,0x172011e431b30,0x16c011b431b2f,0x16d0118441a2f,0x1670116441a2e,0x1610114441a2d,0x1650116451a2d,0x15e0114451a2c,0x1580111451a2b,0x1560112461a2a,0x14e010a461929,0x1480108461928,0x1420105461927,0x1460108471927,0x1400105471926,0x13a0103471925,0x1340100471924,0x12e00fd471923,0x12d00f9471823,0x12700f6471822,0x12100f3471821,0x12000f4481820,0x11a00f148181f,0x11400ee48181e,0x10f00eb48181d,0x10900e848181c,0x10300e047171c,0x10200e148171b,0xf700da47171a,0xf200d6471719,0xec00d3471718,0xe600cf471717,0xe500cd471617,0xe100cb471716,0xdb00c8471715,0xda00c6471615,0xd500c2471614,0xbe00b1461611,0xb900ad461610]
  | 25 => #[0xb400a946160f,0xa1009845150d,0x9c009445150c,0x84007f441509,0x6f006c431407,0x380038411402,0x3d1302,0x3b1306,0x3a1207,0x38120a,0x37120c,0x321113,0x311115,0x301016,0x2e1018,0x2d101a,0x2c101b,0x2a0f1d,0x270f21,0x260e22,0x250e23,0x240e24,0x230e25,0x220e26,0x210e28,0x210d28,0x200d29,0x1f0d2a,0x1e0d2b,0x1d0c2c,0x11053f,0x12043f,0x14043e,0x14043d,0x15033d,0x16033c,0x17023c,0x17033b,0x18023b,0x19023a,0x1a0239,0x1b0239,0x1b0139,0x1c0138,0x1d0137,0x1e0137,0x1e0136,0x1e0036,0x1f0136,0x1f0135,0x200035,0x200034,0x210034,0x220033,0x230032,0x230031,0x240031,0x240030,0x250030,0x26002f,0x27002e,0x28002d,0x28002c,0x29002c]
  | 26 => #[0x29002b,0x2a002b,0x2a002a,0x2b0029,0x2c0029,0x2c0028,0x2d0027,0x2d0026,0x2e0026,0x2e0025,0x2f0025,0x2f0024,0x300023,0x310022,0x310021,0x320020,0x33001f,0x33001e,0x34001d,0x35001c,0x35001b,0x36001a,0x360019,0x370018,0x380017,0x380016,0x390015,0x390014,0x3a0012,0x3b0011,0x3b0010,0x3c000e,0x3d000b,0x3e0008,0x3f0104,0x1a000f3f0309,0x1d000d3f020a,0x2500163f030a,0x2e001b3f030b,0x36001f3f030c,0x3d00223f030d,0x4300263e0410,0x4b002a3e0411,0x52002d3e0412,0x59002f3e0413,0x4f00283d0414,0x57002b3d0415,0x5e002d3d0416,0x65002f3d0417,0x5e00323c0517,0x6500353c0518,0x6d00373c0519,0x6600323b051a,0x6e00353b051b,0x7500383b051c,0x71003b3a061c,0x78003e3a061d,0x8000413a061e,0x7c003d39061f,0x830040390620,0x80003d380621,0x87003f380622,0x7c0039370622,0x84003c370623]
  | 27 => #[0x8d0047370723,0x8a0044360724,0x920047360725,0x880041350725,0x900044350726,0x980047350727,0x8e0042340727,0x960045340728,0x96004a330828,0x9e004d330829,0x950043330729,0x9d004b32082a,0x9c004a31082b,0xa4004d31082c,0x9b004830082c,0xa4004b30082d,0xad00542f092e,0xad00532e092f,0xad00512d0930,0xb500552d0931,0xad00502c0931,0xb700592b0a32,0xb600522b0933,0xb800582a0a33,0xb90057290a34,0xb10052280a34,0xba0057280a35,0xbb0056270a36,0xc50060270b36,0xbd005b260b36,0xc6005f260b37,0xbf005b250b37,0xc8005f250b38,0xc0005a240b38,0xc2005a230b39,0xc4005a220b3a,0xce0064220c3a,0xc7005f210c3a,0xc9005f200c3b,0xc1005b1f0c3b,0xce00651e0d3c,0xc4005b1e0c3c,0xc600601d0d3c,0xc900601c0d3d,0xc1005b1b0d3d,0xcc00611b0d3e,0xcf00661a0e3e,0xc70061190e3e,0xca0061180e3f,0xc50061160f3f,0xbd005b150f3f,0xbf005f14103f,0xb3005814103e,0xb4005b13113e,0xa7005313113d,0xb1005c13123d,0xa3005313123c,0x94004a13123b,0x9e005313133b,0x8e004813133a,0x890045141339,0x770039141338,0x2f1915,0x311a13]
  | 28 => #[0x321a12,0x341a0f,0x960092451e0a,0xa900a3461e0c,0xbb00b3471e0e,0xcc00c2481e10,0xde00d2491f12,0xee00e04a1f14,0xf300e44a1f15,0x10400f14b1f17,0x10900f54b1f18,0x11400fd4c1f19,0x11400ff4c2019,0x11a01034c201a,0x12001074c201b,0x12f01124d201d,0x13501164d201e,0x13b011a4d201f,0x140011d4d2020,0x14b01274e2121,0x151012a4e2122,0x157012e4e2123,0x15d01314e2124,0x16301344e2125,0x16801384e2126,0x16e013b4e2127,0x170013e4e2227,0x17601414e2228,0x17c01444e2229,0x18201474e222a,0x188014a4e222b,0x18e014d4e222c,0x19401504e222d,0x19601534e232d,0x19801544d232e,0x19f01574d232f,0x1a501594d2330,0x1ab015c4d2331,0x1ae015d4c2332,0x1b601634c2433,0x1bd01664c2434,0x1ba01644b2434,0x1c001664b2435,0x1c301674a2436,0x1ca01694a2437,0x1c70167492437,0x1d0016e492538,0x1cd016a492438,0x1cd016c482538,0x1d3016f482539,0x1d7017047253a,0x1d4016e46253a,0x1db017046253b,0x1d8016e45253b,0x1e1017645263c,0x1de017444263c,0x1e2017443263d,0x1df017342263d,0x1e3017341263e,0x1e6017841273e,0x1e3017640273e,0x1e001743f273e,0x1e001723d273f,0x1dd01703c273f]
  | 29 => #[0x1da016e3b273f,0x1d6016e39283f,0x1d2016b38283f,0x1cf016937283f,0x1d2016d37293f,0x1ce016b36293f,0x1c3016435293e,0x1c0016134293e,0x1bc015f33293e,0x1b4015a33293d,0x1b1015832293d,0x1b3015b322a3d,0x1b00158312a3d,0x1a80154312a3c,0x1a40151302a3c,0x19801492f2a3b,0x19401462e2a3b,0x18c01412e2a3a,0x18e01442e2b3a,0x18a01412d2b3a,0x182013b2d2b39,0x17901362d2b38,0x17501322c2b38,0x16d012c2c2b37,0x16401262c2b36,0x15f01222b2b36,0x157011c2b2b35,0x159011f2b2c35,0x15001192b2c34,0x142010e2a2c33,0x13901072a2c32,0x13001002a2c31,0x12600f82a2c30,0x11c00f12a2c2f,0x11300e92a2c2e,0x11500ec2a2d2e,0x10b00e42a2d2d,0x10100dc2a2d2c,0xf700d32a2d2b,0xec00cb2a2d2a,0xe100c22a2d29,0xd600b82a2d28,0xcb00ae2a2d27,0xc700ac2b2d26,0xc900ae2b2e26,0xbd00a42b2e25,0xb000992b2e24,0xa3008d2b2e23,0xac00962c2e23,0x9f008a2c2e22,0x92007e2c2e21,0x8300702c2e20,0x7f006d2d2e1f,0x6e005e2d2e1e,0x5b004c2d2e1d,0x5a004c2e2f1c,0x4200362e2f1b,0x14000b2f2f19,0x302f17,0x312f15,0x322f13,0x323013,0x333011,0x34300f]
  | 30 => #[0x35300e,0x35300d,0x36300c,0x393107,0x3a3006,0x380038413101,0x760075443205,0x990097463208,0x16a015456341e,0x1a1017f5a3425,0x1ba01935c3528,0x1c3019a5d3529,0x1d201a45e352b,0x1ea01b460352e,0x1f901bd613530,0x20801c6623532,0x21201cd633633,0x21801d1633634,0x22701d8643636,0x22e01db643637,0x23601e0653638,0x23d01e2653639,0x24301e565363a,0x24501e865373a,0x24b01eb65373b,0x25101ed65373c,0x25801f065373d,0x25601ee64373d,0x25c01f064373e,0x25a01ef63373e,0x26001f163373f,0x25e01f062373f,0x25701ee5e383f,0x25501ec5d383f,0x24c01e85c383e,0x24b01e95b393e,0x24901e65b383e,0x24201e55a393d,0x23f01e359393d,0x23d01e158393d,0x23601de58393c,0x23401dc57393c,0x22a01d756393b,0x22801d555393b,0x22101d155393a,0x21e01cf54393a,0x21501c9533939,0x21201c7523939,0x20b01c3523938,0x20801c1513938,0x1ff01bb503937,0x1f801b7503936,0x1f601b74f3a36,0x1ee01b04f3935,0x1ec01b04e3a35,0x1e301a94d3a34,0x1d901a24c3a33,0x1d1019d4c3a32,0x1ce019a4b3a32,0x1c401934a3a31,0x1bd018e4a3a30,0x1ba018b493a30,0x1b30186493a2f,0x1a8017e483a2e]
  | 31 => #[0x1a10179483a2d,0x19e0176473a2d,0x193016d463a2c,0x18c0168463a2b,0x181015f453a2a,0x17a0159453a29,0x1760156443a29,0x16f0150443a28,0x167014a443a27,0x15c0140433a26,0x155013a433a25,0x14d0134433a24,0x1490130423a24,0x14a0132423b24,0x142012b423b23,0x13a0124423a22,0x1360121413b22,0x12f011b413b21,0x1270114413b20,0x1230110403b20,0x11b0109403b1f,0x1130102403b1e,0x10b00fb403b1d,0x10500f63f3b1d,0xfd00ef3f3b1c,0xf500e73f3b1b,0xed00e03f3b1a,0xe500d93f3b19,0xd600cb3e3b18,0xcd00c33e3b17,0xc400bb3e3b16,0xbc00b33e3b15,0xb300ab3e3b14,0xaa00a33e3b13,0x83007e3d3b10,0x61005e3d3b0d,0x3e3b04,0x3e3b03,0x403c00,0x8a0088423c0b,0x1210113493c1a,0x14f013c4c3c1f,0x16b01544e3c22,0x1ab0188533c29,0x1fe01c65b3c32,0x20701cc5c3c33,0x21001d25d3c34,0x21a01d85e3c35,0x23501e9613c38,0x25201fa653c3b,0x25b01fe663c3c,0x2640203673c3d,0x26d0205693b3e,0x26f0208693c3e,0x27002066a3b3e,0x278020a6b3b3f,0x27a020b6c3b3f,0x27402096c3b3e,0x27202086b3b3e,0x26b02056b3b3d,0x26902046a3b3d,0x26302026a3b3c,0x25a01fd693b3b,0x25301fb693b3a]
  | 32 => #[0x25201f8693a3a,0x25101f9683b3a,0x24901f3683a39,0x24701f2673a39,0x24101ef673a38,0x23e01ed663a38,0x23801ea663a37,0x22f01e5653a36,0x22601e0643a35,0x21d01da633a34,0x21701d7633a33,0x21401d5623a33,0x20e01d1623a32,0x20b01cf613a32,0x20501cb613a31,0x20201c9603a31,0x1fc01c5603a30,0x1f901c35f3a30,0x1f301bf5f3a2f,0x1ea01b95e3a2e,0x1e101b25d3a2d,0x1da01ae5d3a2c,0x1d701ac5c3a2c,0x1ce01a55b3a2b,0x1cd01a35b392b,0x1c801a05b3a2a,0x1c5019e5a3a2a,0x1be01985a3929,0x1b40191593928,0x1ab0189583927,0x1a10182573926,0x198017a563925,0x1920175563924,0x188016e553923,0x185016a543923,0x17e0166543922,0x175015d533921,0x16e0158533920,0x16b0155523920,0x164015052391f,0x15a014751391e,0x150013e50391d,0x14a013950391c,0x14001304f391b,0x139012b4f391a,0x13501274e391a,0x12a011d4d3919,0x12a011d4d3819,0x12401184d3918,0x119010e4c3917,0x11301084c3816,0x10e01034b3816,0x10700fe4b3815,0xfc00f34a3814,0xf600ee4a3813,0xf000e8493813,0xea00e3493812,0xde00d8483811,0xd800d2483810,0xcb00c647380f,0xc500c047380e,0xbe00ba46380e,0xb800b446380d,0xaa00a645380c]
  | 33 => #[0xa300a045380b,0x94009244380a,0x8e008c443809,0x7e007c433808,0x770076433807,0x710070433806,0x640063423706,0x5e005d423805,0x470047413704,0x400040413703,0x1c001c403702,0xf000f403701,0x403700,0x3f3700,0x3e3701,0x3e3702,0x3e3703,0x3d3704,0x3d3705,0x3c3706,0x3c3707,0x3c3708,0x3b3708,0x3b3709,0x3b370a,0x3b370b,0x3b360b,0x3a360c,0xa00073a360d,0x31002d3a360e,0x4600413a360f,0x2c002739360f,0x43003e393610,0x55004f393611,0x64005d393612,0x72006a393613,0x7e0076393614,0x7f0076383615,0x8b0082383616,0x97008d383617,0xa20097383618,0xac00a1383619,0xb700aa38361a,0xc000b238351b,0xca00bb38351c,0xd300c338351d,0xdd00cc38351e,0xe600d438351f,0xef00dc383520,0xf800e4383521,0x10100eb383522,0x10700f1393522,0x10f00f8393523,0x11800ff393524,0x1210106393525,0x129010d393526,0x128010c393426,0x13601193a3527,0x13e01203a3528,0x13d011e3a3428,0x14501243a3429,0x14d012b3a342a,0x152012f3b342a,0x15a01353b342b]
  | 34 => #[0x162013b3b342c,0x16e01453c342d,0x176014b3c342e,0x17a014f3d342e,0x18201553d342f,0x189015a3d3430,0x18c015c3e3330,0x19501633e3431,0x19b01663e3332,0x19f016a3f3332,0x1a6016f3f3333,0x1aa0172403333,0x1b20177403334,0x1b9017c403335,0x1bc017f413335,0x1c70186423336,0x1ca0188433336,0x1d1018d433337,0x1db0194443338,0x1da0191443238,0x1e30198443339,0x1e40197453239,0x1e7019a463239,0x1ee019e46323a,0x1f101a047323a,0x1f801a447323b,0x1fa01a648323b,0x1fd01a849323b,0x20401ac49323c,0x20701ae4a323c,0x20e01b14a323d,0x21101b34b323d,0x20f01b04b313d,0x21101b24c313d,0x21401b34d313d,0x21b01b64d313e,0x21d01b84e313e,0x22001ba4f313e,0x22901bf50313f,0x22c01c051313f,0x22a01bc51303f,0x22c01be52303f,0x22f01c053303f,0x23101c154303f,0x23401c355303f,0x23601c456303f,0x23801c657303f,0x23601c1572f3f,0x23201c1582f3e,0x23501c2592f3e,0x22e01c0592f3d,0x23101c15a2f3d,0x22a01bf5a2f3c,0x22b01bd5b2e3c,0x22401bb5b2e3b,0x22701bc5c2e3b,0x22101ba5c2e3a,0x21a01b85c2e39,0x21401b55c2e38,0x21501b35d2d38,0x20f01b15d2d37,0x20901af5d2d36,0x20201ac5d2d35,0x1fc01aa5d2d34]
  | 35 => #[0x1f601a75d2d33,0x1f301a55c2d33,0x1ef01a15d2c32,0x1ec019f5c2c32,0x1e6019d5c2c31,0x1e0019a5c2c30,0x1da01975c2c2f,0x1d101925b2c2e,0x1cb018f5b2c2d,0x1c5018c5b2c2c,0x1bc01865a2c2b,0x1bb01845a2b2b,0x1b501815a2b2a,0x1af017d5a2b29,0x1ac017b592b29,0x1a60178592b28,0x1a00174592b27,0x197016e582b26,0x192016a582b25,0x1890164572b24,0x1830160572b23,0x17e015b562a23,0x1790157562a22,0x1730154562a21,0x16f0150552a21,0x16a014c552a20,0x1600145542a1f,0x15b0141542a1e,0x155013d542a1d,0x151013a532a1d,0x14c0135532a1c,0x141012c52291b,0x142012e522a1b,0x13d0129522a1a,0x1320120512919,0x1280118502918,0x11e010f4f2917,0x119010b4f2916,0x10f01024e2915,0x10900fd4e2914,0xff00f44d2913,0xf900f04d2912,0xf400eb4c2912,0xee00e54c2811,0xe900e04b2811,0xe300db4b2810,0xd800d14a280f,0xd300cd4a280e,0xc700c249280d,0xbb00b648280c,0xb600b248280b,0xa900a647280a,0x9c0099462709,0x970095462808,0x8e008c452808,0x890087452707,0x7a0078442706,0x690068432705,0x640063432704,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0x402700]
  | 36 => #[0x3f2700,0x3f2600,0x3e2601,0x3d2601,0x3d2602,0x3c2603,0x3b2604,0x3b2605,0x3a2605,0x3a2606,0x392607,0x392608,0x382508,0x382509,0x37250a,0x36250b,0x36250c,0x35250c,0x35250d,0x34250d,0x34250e,0x33250f,0x332510,0x322410,0x322511,0x312512,0x312412,0x302413,0x302414,0x2f2414,0x2f2415,0x2e2415,0x2e2416,0x2d2417,0x2c2418,0x2c2419,0x2b241a,0x2b231a,0x2a231b,0x2a231c,0x29231c,0x29231d,0x29231e,0x28231e,0x28231f,0x272320,0x272321,0x262222,0x360021262223,0x3d0027252224,0x58003f252225,0x5e0043242226,0x720055242227,0x640047232227,0x770058232228,0x730054232128,0x840063232129,0x89006622212a,0x99007322212b,0xa7007f22212c,0x9d007721212c,0xac008221212d,0xb9008d21212e,0xb5008921202e]
  | 37 => #[0xc2009321202f,0xc60096202030,0xd300a0202031,0xde00a9202032,0xe900b1202033,0xe600ad201f33,0xf100b5201f34,0xfb00bd201f35,0x10600c4201f36,0x11000cb201f37,0x11600cd201e38,0x12000d4201e39,0x12500d8211e39,0x12f00de211e3a,0x13800e4211e3b,0x13400df211d3b,0x13900e3221d3b,0x14200e8221d3c,0x15000f1231d3d,0x15400f5241d3d,0x15000ef241c3d,0x15900f4241c3e,0x15d00f7251c3e,0x16200fa261c3e,0x16a00ff261c3f,0x16e0102271c3f,0x16a00fc271b3f,0x16f00ff281b3f,0x1730102291b3f,0x17701052a1b3f,0x17b01072b1b3f,0x17701012b1a3f,0x17b01042c1a3f,0x17f01072d1a3f,0x18301092e1a3f,0x18001092f1a3e,0x180010530193e,0x184010731193e,0x181010732193d,0x185010a33193d,0x181010a34193c,0x17e010334183c,0x182010535183c,0x185010836183c,0x17f010536183b,0x183010837183b,0x180010838183a,0x180010339173a,0x17a0101391739,0x17d01033a1739,0x17701013a1738,0x17b01043b1738,0x17401023b1737,0x17500fd3c1637,0x17801043c1737,0x17201023c1736,0x17300fd3d1636,0x16c00fc3d1635,0x17000fe3e1635,0x16a00fc3e1634,0x16e00fe3f1634,0x16800fd3f1633,0x16500f63f1533,0x16300f6401532]
  | 38 => #[0x15d00f5401531,0x16000f7411531,0x15a00f5411530,0x15400f341152f,0x15800f642152f,0x15200f442152e,0x14d00ee43142d,0x14700ec43142c,0x14600ed44142b,0x14000eb44142a,0x13a00e9441429,0x13800ea451428,0x13000e2451327,0x12a00e0451326,0x12500df451325,0x12900e1461325,0x12400e0461324,0x11e00de461323,0x11c00d8461223,0x11800dc461322,0x11100d4461221,0x10b00d3461220,0x10600d146121f,0x10000ce46121e,0xfb00cc46121d,0xf500ca46121c,0xf300c546111c,0xee00c346111b,0xe900c146111a,0xe300be461119,0xde00bc461118,0xd900b9461117,0xd300b7461116,0xce00b4461115,0xc800ae461014,0xc300ab461013,0xb700a2451012,0xb1009f451011,0xac009c451010,0xa7009945100f,0xa60097450f0f,0xa2009645100e,0x9a008e44100e,0x940089440f0d,0x8f0085440f0c,0x8a0082440f0b,0x7b0074430f0a,0x760071430f09,0x72006d430f08,0x6d0069430f07,0x60005c420e07,0x5b0058420e06,0x560054420e05,0x520051420e04,0x40003f410e04,0x3c003b410e03,0x160016400e02,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d00,0x3e0d01,0x3e0d02,0x3d0d02]
  | 39 => #[0x3d0d03,0x3d0d04,0x3c0d04,0x3c0c05,0x3b0d06,0x3b0d07,0x3a0c07,0x3a0c08,0x390c09,0x390c0a,0x380c0a,0x380c0b,0x370c0c,0x370c0d,0x360b0d,0x360b0e,0x350b0f,0x340b10,0x340b11,0x330b11,0x330b12,0x320b12,0x320b13,0x310b14,0x310b15,0x300a15,0x300a16,0x2f0a17,0x2e0a17,0x2e0a18,0x2d0a19,0x2d0a1a,0x2c091a,0x2c0a1b,0x2b0a1c,0x2b091c,0x2a091c,0x2a091d,0x29091e,0x29091f,0x28091f,0x280920,0x270920,0x270921,0x260821,0x260822,0x250823,0x240824,0x230825,0x220726,0x220826,0x210827,0x210728,0x200728,0x200729,0x1f072a,0x1f072b,0x1e072b,0x1e072c,0x1d062c,0x1d062d,0x1c062e,0x1c062f,0x1b062f]
  | 40 => #[0x1b0630,0x1a0630,0x1a0631,0x190631,0x190531,0x190532,0x190533,0x180533,0x180534,0x170534,0x170435,0x160436,0x160437,0x150437,0x150438,0x140438,0x140439,0x140339,0x130339,0x13033a,0x13033b,0x12033b,0x12023b,0x12023c,0x11023c,0x11023d,0x10023d,0x10013d,0x10013e,0x10003e,0x10013f,0x10003f,0x11003e,0x12003e,0x12003d,0x13003d,0x14003c,0x15003c,0x15003b,0x16003b,0x17003b,0x17003a,0x18003a,0x180039,0x190039,0x1a0038,0x1a0037,0x1b0037,0x1c0037,0x1c0036,0x1d0035,0x1f0033,0x210031,0x23002f,0x28012b,0x29012a,0x2a0129,0x2a0128,0x2b0128,0x2b0127,0x2c0126,0x2d0225,0x2e0224,0x2e0223]
  | 41 => #[0x2f0223,0x2f0222,0x300221,0x310320,0x31021f,0x32031f,0x32031e,0x33031d,0x33031c,0x34031c,0x34031b,0x35031a,0x35041a,0x350419,0x360418,0x360417,0x370417,0x370416,0x380415,0x380414,0x390413,0x390412,0x390512,0x3a0511,0x3a0510,0x3a050f,0x3b050f,0x3b050e,0x3b050d,0x3c060d,0x3c060c,0x3c060b,0x3c060a,0x3d060a,0x3d0609,0x3d0608,0x3d0607,0x3e0607,0x3e0606,0x3e0605,0x3e0704,0x3f0703,0x3f0702,0x3f0701,0x3f0700,0x400800,0xb000b400801,0xb000b400701,0x140013400802,0x1c001b400803,0x240022400804,0x2b0028400805,0x32002e400806,0x390034400807,0x3b0036400907,0x42003b400908,0x3000293f0909,0x3a00313f090a,0x4200383f090b,0x4a003f3f090c,0x5200443f090d,0x5c004d3f0a0e,0x61004e3f090f,0x5300433e0a0f]
  | 42 => #[0x5b004a3e0a10,0x63004f3e0a11,0x6b00543e0a12,0x7200593e0a13,0x79005e3e0a14,0x6d00533d0a14,0x78005c3d0b15,0x7f00613d0b16,0x7b005c3c0b17,0x8300613c0b18,0x8a00663c0b19,0x8700613b0b1a,0x8f00663b0b1b,0x8d00623a0b1c,0x9100683a0c1c,0x98006d3a0c1d,0xa000713a0c1e,0x97006a390c1e,0x9e006e390c1f,0xa60072390c20,0xa50070380c21,0xb1007a380d22,0xa80074370d22,0xac0071370c23,0xb00078370d23,0xb00076360d24,0xb8007a360d25,0xb00074350d25,0xb80079350d26,0xc0007d350d27,0xb80077340d27,0xc50082340e28,0xbd007c330e28,0xc50081330e29,0xbd007b320e29,0xc6007f320e2a,0xce0084320e2b,0xc6007e310e2b,0xcf0082310e2c,0xc7007d300e2c,0xd00081300e2d,0xc8007c2f0e2d,0xd600882f0f2e,0xd800872e0f2f,0xd100822d0f2f,0xd900872d0f30,0xe1008b2d0f31,0xdb00862c0f31,0xe2008d2b1032,0xde00852a0f33,0xe4008d2a1033,0xe6008d291034,0xe00088281034,0xe8008d281035,0xe20088271035,0xeb008c271036,0xf10094271136,0xea0090261136,0xf30094261137,0xed0090251137,0xf60094251138,0xf00090241138,0xe9008b231138,0xf20090231139]
  | 43 => #[0xec008c221139,0xf5009122113a,0xf5009421123a,0xf9009420123b,0xf200901f123b,0xfc00951f123c,0xf600911e123c,0xfc00981e133c,0xef008c1d123c,0xf600941d133c,0xff00991d133d,0xf900951c133d,0xf300901b133d,0xfd00961b133e,0xf700911a133e,0xfd00991a143e,0xf7009419143e,0xfb009518143f,0xf5009117143f,0xfc009817153f,0xf5009416153f,0xef008f15153f,0xe8008a14153f,0xef009114163f,0xe8008c13163f,0xdd008513163e,0xe3008c13173e,0xd6007f12163e,0xdc008612173e,0xd0007e12173d,0xd7008512183d,0xca007d12183c,0xbd007312183b,0xc5007a13183b,0xb7007013183a,0xbe007713193a,0xb80074141939,0xaa006a141938,0xb30071151938,0xa50066151937,0x9f0063161936,0xa6006a161a36,0x96005e161a35,0xa00066171a35,0x90005a171a34,0x9a0063181a34,0x8a0056181a33,0x840053191a32,0x79004b191b31,0x8500551a1b31,0x7200471a1b30,0x7f00521b1b30,0x6c00421b1b2f,0x66003e1c1b2e,0x4d002a1c1b2d,0x5f00391d1b2d,0x4500241d1b2c,0x4e002c1d1c2c,0x60003b1e1c2c,0x4600261e1c2b,0x3d00201f1c2a,0x1f1c29,0x340019201c29,0x201c28]
  | 44 => #[0x211c27,0x221c26,0x221d26,0x231d25,0x231d24,0x241d24,0x241d23,0x251d22,0x251d21,0x261d21,0x271d20,0x271d1f,0x271e1f,0x281e1e,0x291e1d,0x291e1c,0x2a1e1c,0x2a1e1b,0x2b1e1a,0x2b1e19,0x2c1e19,0x2c1e18,0x2d1f17,0x2e1f16,0x2e1f15,0x2f1f15,0x2f1f14,0x301f14,0x301f13,0x311f12,0x321f11,0x321f10,0x332010,0x33200f,0x34200e,0x34200d,0x35200d,0x35200c,0x36200c,0x36200b,0x37200a,0x382009,0x392008,0x392108,0x392107,0x3a2106,0x3b2105,0x3c2104,0x3c2103,0x3d2103,0x3d2102,0x3e2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x380038412201,0x390039412202,0x510050422203,0x550055422204,0x680067432205,0x6d006c432206,0x790077442206,0x7e007c442307]
  | 45 => #[0x830081442308,0x8d008a452308,0x92008f452309,0x97009445230a,0xa0009c46230a,0xa500a146230b,0xab00a646230c,0xb700b247230d,0xbd00b647230e,0xc900c248230f,0xca00c248240f,0xcf00c7482410,0xdb00d2492411,0xe100d6492412,0xec00e04a2413,0xf100e54a2414,0xf700e94a2415,0x10200f34b2416,0x10800f74b2417,0x10e00fd4b2518,0x11801054c2419,0x11901064c2519,0x11e010a4c251a,0x124010f4c251b,0x12a01134c251c,0x134011b4d251d,0x13a011f4d251e,0x14001234d251f,0x14601274d2520,0x14d012d4d2621,0x15101314e2621,0x15701354e2622,0x15d01394e2623,0x163013d4e2624,0x16901414e2625,0x16f01454e2626,0x17501484e2627,0x177014b4e2727,0x17d014e4e2728,0x18301524e2729,0x18901564e272a,0x18f01594e272b,0x196015d4e272c,0x19c01604e272d,0x199015e4d272d,0x1a101644d282e,0x1a701684d282f,0x1a501644d272f,0x1ad016b4d2830,0x1b4016e4d2831,0x1b1016c4c2831,0x1b7016f4c2832,0x1be01724c2833,0x1c401754c2834,0x1c101734b2834,0x1c301774b2934,0x1ca017a4b2935,0x1c701784a2935,0x1cd017b4a2936,0x1d4017e4a2937,0x1d1017c492937,0x1d8017f492938,0x1d5017d482938,0x1de0184482a39]
  | 46 => #[0x1d9017e472939,0x1e20185472a3a,0x1df0183462a3a,0x1e60186462a3b,0x1e30184452a3b,0x1ea0187452a3c,0x1e70185442a3c,0x1e60187432b3c,0x1ed018a432b3d,0x1eb0188422b3d,0x1ef0189412b3e,0x1ec0187402b3e,0x1e901853f2b3e,0x1f001883f2b3f,0x1ed01863e2b3f,0x1ef018a3e2c3f,0x1ec01883d2c3f,0x1e901853c2c3f,0x1e601833b2c3f,0x1e301803a2c3f,0x1df017e392c3f,0x1dc017b382c3f,0x1de017f382d3f,0x1db017d372d3f,0x1d8017a362d3f,0x1cc0173352d3e,0x1c90170342d3e,0x1c6016e332d3e,0x1ba0166322d3d,0x1bc016a322e3d,0x1b90167312e3d,0x1b10162312e3c,0x1ad015f302e3c,0x1a101562f2e3b,0x19d01532e2e3b,0x195014e2e2e3a,0x19701512e2f3a,0x18b01482d2f39,0x18201422d2f38,0x17e013e2c2f38,0x17501382c2f37,0x168012e2b2f36,0x15f01282b2f35,0x161012a2b3035,0x15801242b3034,0x15401202a3034,0x14a01192a3033,0x14101122a3032,0x138010a2a3031,0x12e01032a3030,0x12400fb2a302f,0x11500ee29302e,0x11d00f62a312e,0x11300ee2a312d,0x10b00e629302d,0x10300e029312c,0x10800e52a312c,0xfe00dd2a312b,0xf400d42a312a,0xe900cb2a3129,0xde00c12a3128,0xd200b72a3127,0xc700ad2a3126,0xce00b42b3126]
  | 47 => #[0xc200aa2b3125,0xb6009f2b3124,0xb800a12b3224,0xab00962b3223,0x9e008a2b3222,0xa700932c3222,0x9900862c3221,0x8b00792c3220,0x7b006b2c321f,0x8700762d321f,0x7700672d321e,0x6500562d321d,0x6100532e321c,0x4b003f2e321b,0x2d00222e321a,0x49003e2f331a,0x2b00202f3319,0x2f3218,0x2f3318,0x303317,0x313316,0x313315,0x323314,0x323313,0x333312,0x333311,0x333310,0x343310,0x34330f,0x35330f,0x35330e,0x35330d,0x36340d,0x36340c,0x37330b,0x37340b,0x38340a,0x383409,0x393408,0x393407,0x3a3407,0x3a3406,0x3b3405,0x3c3404,0x3c3403,0x3d3403,0x3d3402,0x3e3401,0x3e3400,0x3f3400,0x3f3500,0x403500,0xf000f403401,0xf000f403501,0x3a003a413502,0x520051423503,0x570057423504,0x6b006a433505,0x7b007a443506,0x8b0089453507,0x90008f453508,0x9f009d463509,0xac00aa47350a,0xb200af47350b]
  | 48 => #[0xb900b648350b,0xbf00bb48350c,0xcb00c749350d,0xd100cc49350e,0xd700d24a350e,0xdd00d84a360f,0xe900e24b3610,0xee00e84b3611,0xf400ed4c3611,0xfa00f24c3612,0x10500fc4d3613,0x10f01064e3614,0x115010b4e3615,0x11a01104f3615,0x12001154f3616,0x12a011e503617,0x1340127513618,0x13a012c513619,0x144013552361a,0x14e013d53361b,0x158014654361c,0x15e014b54361d,0x167015355361e,0x168015455371e,0x16e015955371f,0x172015c56371f,0x1780161563720,0x17b0164573720,0x1810169573721,0x18b0170583722,0x1910175583723,0x1940178593723,0x19a017c593724,0x1a301845a3725,0x1a901885a3726,0x1ac018b5b3726,0x1b3018f5b3727,0x1bc01965c3728,0x1c2019a5c3729,0x1c5019d5d3729,0x1cb01a15d372a,0x1d401a85e372b,0x1db01ad5e382c,0x1de01b05f382c,0x1e301b25f372d,0x1e401b45f382d,0x1ea01b85f382e,0x1ed01ba60382e,0x1f301be60382f,0x1fc01c4613830,0x20301c7613831,0x20c01cd623832,0x21201d0623833,0x21801d4623834,0x21b01d6633834,0x22101d9633835,0x22a01de643836,0x23001e1643837,0x23201e4643937,0x23801e7643938,0x23701e4643838,0x23f01ea643939,0x24701ee65393a,0x24501ed64393a]
  | 49 => #[0x24e01f165393b,0x24c01ef64393b,0x25401f465393c,0x25201f264393c,0x25901f564393d,0x25f01f764393e,0x25d01f663393e,0x25f01f9633a3e,0x25b01f462393e,0x26301fa623a3f,0x26101f9613a3f,0x25f01f7603a3f,0x25c01f65f3a3f,0x25a01f45e3a3f,0x25801f35d3a3f,0x25101f05d3a3e,0x24f01ee5c3a3e,0x24c01ed5b3a3e,0x24a01eb5a3a3e,0x24301e85a3a3d,0x24101e6593a3d,0x24001e7583b3d,0x23901e4583b3c,0x23501df573a3c,0x23701e2573b3c,0x23401e0563b3c,0x22d01dc563b3b,0x22b01da553b3b,0x22101d4543b3a,0x21f01d2533b3a,0x21801ce533b39,0x21501cc523b39,0x20e01c8523b38,0x20b01c6513b38,0x20201c0503b37,0x1fa01bb503b36,0x1f801b94f3b36,0x1ee01b24e3b35,0x1e401ab4d3b34,0x1e101a94c3b34,0x1da01a44c3b33,0x1d0019c4b3b32,0x1c501954a3b31,0x1be01904a3b30,0x1bb018d493b30,0x1b40188493b2f,0x1b10185483b2f,0x1a90180483b2e,0x1a2017a483b2d,0x19f0177473b2d,0x1980172473b2c,0x194016f463b2c,0x18d0169463b2b,0x1830162453c2a,0x17c015c453c29,0x17b015b453b29,0x1770157443b29,0x1710153443c28,0x169014d443c27,0x1640148433b27,0x15e0143433c26,0x156013d433c25,0x14b0133423c24,0x143012d423c23]
  | 50 => #[0x1370122413c22,0x130011c413c21,0x1280115413c20,0x1230111403c20,0x11b010a403c1f,0x1140103403c1e,0x10c00fc403c1d,0xfe00f03f3c1c,0xf600e83f3c1b,0xee00e13f3c1a,0xe500da3f3c19,0xd600cc3e3c18,0xce00c43e3c17,0xc500bc3e3c16,0xbc00b43e3c15,0xb300ac3e3c14,0xaa00a33e3c13,0xa1009b3e3c12,0x9800923e3c11,0x8e00893e3c10,0x8400803e3c0f,0x6e006a3d3c0e,0x70006c3e3c0d,0x6500623e3c0c,0x5a00573e3c0b,0x4d004b3e3c0a,0x40003e3e3c09,0x30002e3e3c08,0x1a00183e3c07,0x3e3c06,0x3e3c05,0x3e3c04,0x3e3c03,0x3f3c03,0x400040413c03,0x6c006b423c07,0x9c0099443c0b,0xa300a0443c0c,0xb800b4453c0e,0xcd00c7463c10,0xd300cd463c11,0xe000d9473c12,0xf300eb483c14,0x10600fc493c16,0x118010c4a3c18,0x12301174b3c19,0x12a011c4b3c1a,0x13501264c3c1b,0x14601354d3c1d,0x151013f4e3c1e,0x15b01484f3c1f,0x162014d4f3c20,0x16c0156503c21,0x176015f513c22,0x1800167523c23,0x18a016f533c24,0x1900174533c25,0x19a017d543c26,0x1a40184553c27,0x1ae018c563c28,0x1b70194573c29,0x1be0198573c2a,0x1c701a0583c2b,0x1d101a7593c2c]
  | 51 => #[0x1da01ae5a3c2d,0x1e401b55b3c2e,0x1ed01bc5c3c2f,0x1f601c25d3c30,0x1ff01c95e3c31,0x20801cf5f3c32,0x21201d5603c33,0x21b01db613c34,0x22401e1623c35,0x22d01e6633c36,0x23601eb643c37,0x23f01f1653c38,0x24701f6663c39,0x25001fa673c3a,0x26402056a3c3c,0x26d02096b3c3d,0x28002116e3c3f,0x24201f2673b38,0x23201ea653c36,0x21e01dd633b34,0x21601d7623b33,0x20d01d1613b32,0x20301cb603b31,0x1fa01c55f3b30,0x1f101bf5e3b2f,0x1e201b45d3b2d,0x1d801ad5c3b2c,0x1cf01a65b3b2b,0x1c6019f5a3b2a,0x1bc0198593b29,0x1b30191583b28,0x1aa0189573b27,0x1a00181563b26,0x19a017d563b25,0x1900175553b24,0x186016d543b23,0x17c0164533b22,0x176015f533b21,0x16c0157523b20,0x162014e513b1f,0x1570144503a1e,0x14701374f3b1c,0x13c012d4e3a1b,0x12001144c3a18,0x10f01054b3a16,0x10300fa4a3a15,0xd200cd473a10,0xc500c0463a0f,0xb100ad453a0d,0x9c0099443a0b,0x850083433a09,0x3f3901,0x3e3904,0x3d3907,0x3c390a,0x2c00293c390b,0x4c00483b390e,0x5b00563b390f,0x6800633b3910,0x6800623b3810,0x75006f3b3911,0x8b00833a3814,0x96008e3a3815,0xa100973a3816]
  | 52 => #[0xab00a13a3817,0xb500aa3a3818,0xbf00b33a3819,0xc800bc3a381a,0xd200c43a381b,0xdb00cc3a381c,0xe400d43a381d,0xea00db3b381d,0xf300e23b381e,0xfc00ea3b381f,0x10400f13b3820,0x10d00f93b3821,0x11501003b3822,0x11400ff3b3722,0x123010c3c3823,0x12a01123c3724,0x13201183c3725,0x13a011f3c3726,0x13f01233d3726,0x147012a3d3727,0x14f01303d3728,0x15b013b3e3729,0x16301413e372a,0x16f014b3f372b,0x17701513f372c,0x182015a40372d,0x18a016040372e,0x18d016341372e,0x195016941372f,0x19d016e413730,0x19f016f423630,0x1a60174423631,0x1b1017c433632,0x1b80181433633,0x1bb0184443633,0x1c30189443634,0x1c6018c453634,0x1cd0190453635,0x1d00193463635,0x1d70198463636,0x1da019a473636,0x1e1019f473637,0x1e401a1483637,0x1eb01a5483638,0x1ee01a8493638,0x1f601ac493639,0x1f801ae4a3639,0x1f701ab4a3539,0x20101b24b353a,0x20a01b74c353b,0x20d01b94d353b,0x21701bf4e353c,0x21901c14f353c,0x22301c650353d,0x22501c851353d,0x22301c551343d,0x22f01cd52353e,0x22f01cc53343e,0x23201cd54343e,0x24201d658343f,0x24401d859343f,0x24701d75b333f,0x24a01d95c333f,0x24501d85d333e]
  | 53 => #[0x24401d45d323e,0x24801d95e333e,0x24101d75e333d,0x24001d35e323d,0x23901d15e323c,0x23b01d25f323c,0x23501d05f323b,0x23101cf60323a,0x22901c9603139,0x22301c7603138,0x21d01c4603137,0x21601c2603136,0x21001bf603135,0x20a01bd603134,0x20901b9603034,0x20401ba603133,0x20001b55f3033,0x1fa01b25f3032,0x1f401af5f3031,0x1ed01ac5f3030,0x1e501a75e302f,0x1df01a45e302e,0x1d0019b5d302c,0x1ca01975d302b,0x1c901955d2f2b,0x1c0018f5c2f2a,0x1ba018c5c2f29,0x1b101855b2f28,0x1ab01825b2f27,0x1930171592f24,0x1890168582e23,0x1830164582e22,0x16b0152562e1f,0x15c0146552e1d,0x153013e542e1c,0x1430132532e1a,0x1390128522d19,0x322912,0x2f2916,0x2e2818,0x2c281b,0x2b281d,0x430031292820,0x5c0048292821,0x5d0048282722,0x71005a282723,0x76005d272724,0x86006c272725,0x8b0070262726,0x9a007d262727,0x9f0080252728,0x9c007d252628,0xaa0089252629,0xb7009425262a,0xc3009f25262b,0xc800a224262c,0xd400ac24262d,0xdf00b524262e,0xdd00b224252e,0xe800ba24252f,0xec00bd232530,0xf700c6232531,0x10200ce232532,0x10c00d6232533]
  | 54 => #[0x10900d2232433,0x11600dd232534,0x11d00e1232435,0x12200e6242435,0x12c00ec242436,0x12700e8232436,0x13600f3242437,0x13f00f9242438,0x1480100242439,0x14a0100252339,0x153010525233a,0x160010f26233b,0x169011426233c,0x16a011327223c,0x173011827223d,0x177011b28223d,0x17b011f29223d,0x183012329223e,0x18401212a213e,0x18801242b213e,0x194012b2c213f,0x198012e2d213f,0x1a0013130203f,0x1a4013431203f,0x1a40131321f3f,0x1a80133331f3f,0x1ab0136341f3f,0x1a40133341f3e,0x1a80135351f3e,0x1ab0138361f3e,0x1a80132361e3e,0x1ac0134371e3e,0x1a50132371e3d,0x1a80134381e3d,0x1ac0136391e3d,0x1a50134391e3c,0x1a901363a1e3c,0x1a901333b1d3c,0x1a201303b1d3b,0x1a601323c1d3b,0x1a301323d1d3a,0x1a701353e1d3a,0x1a001323e1d39,0x1a401353f1d39,0x19a012d3f1c38,0x19e012f401c38,0x197012d401c37,0x19b012f411c37,0x194012c411c36,0x197012f421c36,0x191012c421c35,0x18b012a421c34,0x18b0127431b34,0x1850125431b33,0x1890127441b33,0x1820125441b32,0x17c0122441b31,0x1800125451b31,0x1790122451b30,0x1730120451b2f,0x174011d461a2f,0x16e011b461a2e,0x1680119461a2d,0x16c011b471a2d]
  | 55 => #[0x1660119471a2c,0x1600117471a2b,0x15a0114471a2a,0x1560110481929,0x150010e481928,0x14a010b481927,0x1440109481926,0x13e0106481925,0x1420109491925,0x13d0107491924,0x1370104491923,0x1350100491823,0x12f00fd491822,0x12a00fb491821,0x12400f8491820,0x11f00f549181f,0x11900f249181e,0x11300ef49181d,0x10e00ec49181c,0x10c00e949171c,0x10700e649171b,0xfc00de48171a,0xf700db481719,0xf100d8481718,0xec00d4481717,0xeb00d2481617,0xe700d1481716,0xe100cd481715,0xd000bf471613,0xca00bb471612,0xc500b7471611,0xb300a846150f,0xae00a446150e,0x97009145150b,0x7f007b441508,0x6a0068431406,0x391208,0x36120d,0x36110d,0x341110,0x331111,0x321112,0x311114,0x301015,0x2e1017,0x2d1019,0x2c0f1a,0x2b101c,0x2a0f1c,0x290f1e,0x280f1f,0x270f20,0x260e21,0x210e27,0x200d28,0x11063f,0x12053f,0x13043f,0x15043e,0x15043d,0x16033d,0x17033c,0x18033c,0x18023c]
  | 56 => #[0x19033b,0x19023b,0x1a023b,0x1a023a,0x1b023a,0x1c0239,0x1d0139,0x1d0138,0x1f0137,0x200036,0x200136,0x210135,0x210035,0x220034,0x230033,0x240033,0x240032,0x250031,0x260031,0x260030,0x27002f,0x28002f,0x28002e,0x29002e,0x29002d,0x2a002d,0x2a002c,0x2b002b,0x2c002a,0x2d0029,0x2d0028,0x2e0028,0x2e0027,0x2f0026,0x300025,0x300024,0x310024,0x310023,0x320023,0x320022,0x320021,0x330021,0x330020,0x340020,0x34001f,0x35001e,0x35001d,0x36001c,0x37001b,0x37001a,0x380019,0x380018,0x390017,0x390016,0x3a0015,0x3a0014,0x3a0013,0x3b0012,0x3c0010,0x3c000f,0x3d000d,0x3d000c,0x3e0009,0x3f0005]
  | 57 => #[0x3f0004,0x3f0204,0x3f0205,0x3f0206,0x3f0207,0x800023f0308,0x1d000c3e030d,0x2900143e030e,0x3300193e030f,0x3b00223e040f,0x34001a3d0411,0x3e00203d0412,0x4700243d0413,0x3a001b3c0414,0x4400203c0415,0x4d00243c0416,0x5500273c0417,0x4d00273b0517,0x56002b3b0518,0x5e002f3b0519,0x5700293a051a,0x60002d3a051b,0x59002839051c,0x63003239061c,0x6c003639061d,0x74003a39061e,0x67003238061e,0x70003638061f,0x6b0032370620,0x740036370621,0x67002e360621,0x700032360622,0x790036360623,0x770039350723,0x80003d350724,0x7d003b340725,0x7b0038330726,0x84003c330727,0x820039320728,0x8c0044320828,0x8b0042310829,0x800037310729,0x94004631082a,0x89004030082a,0x93004430082b,0x88003e2f082b,0x9200422f082c,0x9100402e082d,0x9b00492d092e,0xa4004d2d092f,0x9b00482c092f,0x9b00472b0930,0xa5004b2b0931,0x9c00452a0931,0xaf00542a0a32,0xa7004f290a32,0xa50049290933,0xa8004e280a33,0xa8004d270a34,0xa00048260a34,0xaa004d260a35,0xab004c250a36,0xb50056250b36,0xad0051240b36]
  | 58 => #[0xb70056240b37,0xaf0051230b37,0xb90056230b38,0xb00051220b38,0xb20050210b39,0xb40050200b3a,0xbf005b200c3a,0xb700551f0c3a,0xb900561e0c3b,0xbc00561d0c3c,0xbf005b1c0d3c,0xb400511c0c3c,0xb700561b0d3c,0xba00561a0d3d,0xbd0057190d3e,0xbf005c180e3e,0xb70056170e3e,0xc3005c170e3f,0xbb0057160e3f,0xb50056140f3f,0xb7005a13103f,0xa1004b12103e,0xac005512113e,0x9d004c12113d,0xa8005612123d,0x99004c12123c,0x89004212123b,0x84003f13123a,0x2d1918,0x2e1917,0xc000b8471e0f,0xd100c7481e11,0xd800cc481f12,0xe300d6491f13,0xe800da491f14,0xf900e84a1f16,0xff00ec4a1f17,0x10f00f94b1f19,0x11000fa4b2019,0x11500fe4b201a,0x11b01024b201b,0x12101064b201c,0x12b010e4c201d,0x13101124c201e,0x13601164c201f,0x13c011a4c2020,0x143011f4c2121,0x14d01274d2122,0x153012a4d2123,0x14f01274c2123,0x159012e4d2124,0x15f01314d2125,0x16501344d2126,0x16b01384d2127,0x16c013b4d2227,0x172013e4d2228,0x17801414d2229,0x175013e4c2229,0x17b01414c222a,0x18101454c222b,0x18701484c222c,0x18d014b4c222d,0x18f014e4c232d,0x19501514c232e]
  | 59 => #[0x19b01544c232f,0x19801524b232f,0x19e01554b2330,0x1a501584b2331,0x1a101554a2331,0x1a801584a2332,0x1b0015f4a2433,0x1b701624a2434,0x1b4015f492434,0x1ba0162492435,0x1b70160482435,0x1bd0163482436,0x1c40165482437,0x1c10163472437,0x1ca016a472538,0x1c50164462438,0x1c70168462538,0x1cd016b462539,0x1ca0169452539,0x1d1016c45253a,0x1ce016a44253a,0x1d2016b43253b,0x1d8017042263c,0x1d5016e41263c,0x1da016f40263d,0x1d6016d3f263d,0x1dd016f3f263e,0x1da016d3e263e,0x1dc01723e273e,0x1d9016f3d273e,0x1d6016d3c273e,0x1d7016c3a273f,0x1d3016939273f,0x1cc016636283f,0x1c8016435283f,0x1c5016134283f,0x1c7016534293f,0x1c4016333293f,0x1b9015c32293e,0x1b5015931293e,0x1a9015230293d,0x1a801532f2a3d,0x1a6014f2f293d,0x1a401502e2a3d,0x19c014b2e2a3c,0x19801472d2a3c,0x19001422d2a3b,0x18c013f2c2a3b,0x184013a2c2a3a,0x182013a2b2b3a,0x17a01342b2b39,0x16d012b2a2b38,0x16401252a2b37,0x15b011e2a2b36,0x156011a292b36,0x14d0114292b35,0x1500117292c35,0x1460110292c34,0x1380105282c33,0x12f00fe282c32,0x12500f6282c31,0x11b00ef282c30,0x11100e7282c2f,0x10700df282c2e]
  | 60 => #[0x10900e1282d2e,0xff00d9282d2d,0xf500d0282d2c,0xea00c7282d2b,0xdf00be282d2a,0xe500c4292d2a,0xda00bb292d29,0xcf00b1292d28,0xc300a7292d27,0xb7009c292d26,0xb9009f292e26,0xc100a62a2e26,0xb5009c2a2e25,0xa800902a2e24,0x9a00842a2e23,0x9600812b2e22,0x8700732b2e21,0x7700642b2e20,0x7200612c2e1f,0x6000502c2e1e,0x5e004f2d2f1d,0x47003a2d2f1c,0x1e00132e2f1a,0x2f2f18,0x302f16,0x302f15,0x312f14,0x323012,0x333010,0x37300a,0x383008,0xed00e74c3310,0x1b0018a5b3427,0x1c9019d5d352a,0x1e101ae5f352d,0x1f001b760352f,0x1ff01c0613531,0x20901c8623632,0x21001cb623633,0x21601cf623634,0x21f01d4633635,0x22501d7633636,0x22b01d9633637,0x23401de643638,0x23a01e1643639,0x24101e364363a,0x24201e764373a,0x24901e964373b,0x24f01ec64373c,0x24d01ea63373c,0x25301ed63373d,0x25801ee62373e,0x25501ec61373e,0x25c01ef61373f,0x25201eb5c383f,0x24701e55a383e,0x24401e359383e,0x24601e659393e,0x24201e158383e,0x23a01df57393d,0x23801de56393d,0x23101da56393c,0x22f01d855393c,0x22501d354393b]
  | 61 => #[0x22301d153393b,0x21c01cd53393a,0x21901cb52393a,0x21701c951393a,0x20f01c5513939,0x20d01c3503939,0x20601bf503938,0x20301bd4f3938,0x1f901b64e3937,0x1ef01b04d3936,0x1f101b24d3a36,0x1e601a94c3935,0x1e701ab4c3a35,0x1dd01a44b3a34,0x1da01a14a3a34,0x1d3019d4a3a33,0x1c80195493a32,0x1be018d483a31,0x1b70188483a30,0x1b40185473a30,0x1ac0180473a2f,0x1a20178463a2e,0x19b0173463a2d,0x197016f453a2d,0x190016a453a2c,0x18c0167443a2c,0x1850161443a2b,0x17a0158433a2a,0x1720152433a29,0x1670149423a28,0x1600143423a27,0x158013d423a26,0x1540139413a26,0x14d0133413a25,0x145012c413a24,0x142012a403b24,0x13a0123403b23,0x131011c403a22,0x132011d403b22,0x12a0116403b21,0x12501113f3b21,0x11d010a3f3b20,0x11501043f3b1f,0x10d00fd3f3b1e,0xff00f03e3b1d,0xf700e93e3b1c,0xef00e13e3b1b,0xe600da3e3b1a,0xde00d23e3b19,0xce00c43d3b18,0xc600bc3d3b17,0xbd00b33d3b16,0xb300ab3d3b15,0xaa00a23d3b14,0xa1009a3d3b13,0x9700913d3b12,0x8d00873d3b11,0x7800743d3b0f,0x6d00693d3b0e,0x5500523d3b0c,0x4700443d3b0b,0x3600343d3b0a,0x21001f3d3b09,0x3d3b08]
  | 62 => #[0x3f3d00,0x403d00,0x100010403d01,0x1c001c403d02,0x410040413d03,0x480047413d04,0x50004f413d05,0x650064423d06,0x6c006b423d07,0x740072423d08,0x7f007d433d08,0x860084433d09,0x8d008a433d0a,0x9c009a443d0b,0xa300a0443d0c,0xb200ae453d0d,0xb900b4453d0e,0xc600c1463d0f,0xcd00c8463d10,0xda00d4473d11,0xe100da473d12,0xed00e6483d13,0xf900f1493d14,0x10000f7493d15,0x10600fd493d16,0x10b01024a3d16,0x11201074a3d17,0x11d01124b3d18,0x12401174b3d19,0x128011c4c3d19,0x12f01214c3d1a,0x13a012b4d3d1b,0x14001314d3d1c,0x14b013a4e3d1d,0x15501434f3d1e,0x15601444f3e1e,0x160014d503e1f,0x1660152503d20,0x171015b513e21,0x17a0163523d22,0x185016d533e23,0x18b0172533e24,0x18b0171533d24,0x18f0175543e24,0x195017a543e25,0x19f0182553e26,0x1a9018a563e27,0x1b30192573e28,0x1b90197573e29,0x1bc0199583e29,0x1c3019e583e2a,0x1cc01a6593e2b,0x1d601ad5a3e2c,0x1df01b45b3e2d,0x1e801bb5c3e2e,0x1f201c25d3e2f,0x1f801c65d3e30,0x1fb01c85e3e30,0x20401cf5f3e31,0x20b01d35f3e32,0x20d01d5603e32,0x21401d9603e33,0x21601db613e33,0x21d01df613e34]
  | 63 => #[0x21f01e1623e34,0x22601e5623e35,0x22801e7633e35,0x22f01eb633e36,0x23201ed643e36,0x23801f0643e37,0x23a01f2653e37,0x24101f6653e38,0x24301f7663e38,0x24a01fb663e39,0x24c01fc673e39,0x2530200673e3a,0x2550201683e3a,0x25e0206693e3b,0x267020b6a3e3c,0x269020c6b3e3c,0x270020f6b3e3d,0x27202106c3e3d,0x27802136c3e3e,0x27a02146d3e3e,0x28102176d3e3f,0x28302186e3e3f,0x27702106c3d3e,0x26e020c6b3d3d,0x26802096b3d3c,0x25f02056a3d3b,0x25d0203693d3b,0x2560200693d3a,0x25401ff683d3a,0x24d01fc683d39,0x24b01fa673d39,0x24501f7673d38,0x24201f5663d38,0x23c01f2663d37,0x23901f0653d37,0x23301ec653d36,0x23001ea643d36,0x22a01e7643d35,0x22701e5633d35,0x21e01df623d34,0x21801db623d33,0x21501d9613d33,0x20f01d5613d32,0x20c01d3603d32,0x20601cf603d31,0x20301cd5f3d31,0x1fc01c95f3d30,0x1fa01c75e3d30,0x1f301c25e3d2f,0x1f101c05d3d2f,0x1ea01bc5d3d2e,0x1e101b55c3d2d,0x1d801ae5b3d2c,0x1ce01a75a3d2b,0x1c801a25a3d2a,0x1c5019f593d2a,0x1bb0198583d29,0x1b50193583d28,0x1b20190573d28,0x1ab018c573d27,0x1a80189563d27,0x1a20184563d26,0x198017c553d25,0x1910177553d24]
  | 64 => #[0x18e0174543d24,0x188016f543d23,0x184016c533d23,0x17d0165533c22,0x174015e523d21,0x1690154513c20,0x1630150513d1f,0x160014c503d1f,0x1580146503c1e,0x15501424f3c1e,0x14e013d4f3c1d,0x14401344e3c1c,0x13d012e4e3c1b,0x13301254d3c1a,0x128011b4c3c19,0x12101164c3c18,0x116010b4b3c17,0x11001064b3c16,0x10b01014a3c16,0x10400fb4a3c15,0xff00f6493c15,0xf900f0493c14,0xf200eb493c13,0xed00e5483c13,0xe600df483c12,0xda00d3473c11,0xd300cd473c10,0xc600c1463c0f,0xbf00bb463c0e,0xb200ae453c0d,0xab00a8453c0c,0x950093443c0a,0x850083433c09,0x7e007d433c08,0x650064423c06,0x5e005e423c05,0x400040413b03,0xf000f403b01,0x3e3b02,0x3d3b05,0x3d3b06,0x3d3b07,0x3c3b09,0x600043c3b0a,0x2d002b3c3b0b,0x41003e3c3b0c,0x51004d3c3b0d,0x5e005a3c3b0e,0x6b00673c3b0f,0x5c00583b3b0f,0x6a00653b3b10,0x6900643b3a10,0x7600703b3b11,0x82007c3b3b12,0x8c00853b3a13,0x97008f3b3a14,0xa100993b3a15,0xab00a23b3a16,0xb500ab3b3a17,0xbf00b43b3a18,0xc800bc3b3a19,0xd100c53b3a1a,0xe100d43c3a1b,0xea00db3c3a1c]
  | 65 => #[0xf200e33c3a1d,0xfb00eb3c3a1e,0x10400f23c3a1f,0x10c00f93c3a20,0x11200ff3d3a20,0x11a01063d3a21,0x122010d3d3a22,0x12a01143d3a23,0x132011a3d3a24,0x136011e3e3924,0x13f01263e3a25,0x147012c3e3a26,0x146012b3e3926,0x15201363f3927,0x15a013c3f3928,0x16201423f3929,0x1660146403929,0x16e014c40392a,0x176015240392b,0x179015541392b,0x181015b41392c,0x188016141392d,0x18c016442392d,0x193016a42392e,0x197016d43392e,0x19e017243392f,0x1a60178433930,0x1a9017b443930,0x1b00180443931,0x1bb0188453932,0x1ba0186453832,0x1c1018b453833,0x1c4018e463833,0x1ce0195473834,0x1d6019a473835,0x1d9019d483835,0x1e001a1483836,0x1e301a4493836,0x1ed01ab4a3837,0x1f401af4a3838,0x1f701b14b3838,0x1fe01b64b3839,0x20101b84c3839,0x20301ba4d3839,0x20b01be4d383a,0x20c01bd4e373a,0x21401c44e383b,0x21701c64f383b,0x21501c34f373b,0x21801c550373b,0x21f01c950373c,0x22201cb51373c,0x22b01d052373d,0x22e01d253373d,0x23001d454373d,0x23701d754373e,0x23901d955373e,0x23c01db56373e,0x23c01d957363e,0x24301dc57363f,0x24601de58363f,0x24801df59363f,0x24a01e15a363f,0x24d01e25b363f]
  | 66 => #[0x24f01e45c363f,0x24f01e25d353f,0x25101e55d363f,0x25201e35e353f,0x24b01e15e353e,0x24d01e25f353e,0x25001e460353e,0x24901e160353d,0x24301df60353c,0x24101db60343c,0x24501e061353c,0x24301dd61343c,0x23d01da61343b,0x23701d861343a,0x23001d5613439,0x22a01d3613438,0x22401d0613437,0x22201cd613337,0x21c01ca613336,0x21601c7613335,0x20f01c4613334,0x20601bf603333,0x20001bc603332,0x1fa01b9603331,0x1f401b6603330,0x1f101b45f3330,0x1eb01b05f332f,0x1ea01ae5f322f,0x1e401ab5f322e,0x1db01a55e322d,0x1d501a25e322c,0x1cc019b5d322b,0x1c601985d322a,0x1bd01925c3229,0x1b4018b5b3228,0x1ae01875b3227,0x1ad01855b3127,0x1a701825b3126,0x1a4017f5a3126,0x19e017b5a3125,0x1950174593124,0x18c016d583123,0x1860169583122,0x17d0161573121,0x177015d573120,0x173015a563120,0x16d015556311f,0x164014e55311e,0x163014c55301e,0x15e014955311d,0x15a014654311d,0x154014054301c,0x14e013c54301b,0x14a013853301b,0x145013453301a,0x13b012b523019,0x1310122513018,0x127011a503017,0x1210115503016,0x117010c4f3015,0x10d01024e3014,0x10c01024e2f14,0x10700fe4e3013,0xfc00f44d3012]
  | 67 => #[0xfc00f34d2f12,0xf100ea4c2f11,0xe600df4b2f10,0xe100da4b2f0f,0xdb00d54a2f0f,0xd500d04a2f0e,0xc900c5492f0d,0xc400c0492f0c,0xbd00b9482f0c,0xb800b4482f0b,0xab00a8472f0a,0x9d009b462e09,0x980096462f08,0x8f008d452f08,0x8a0088452e07,0x850084452e06,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x510051422e03,0x3a0039412e02,0x380038412e01,0x402e00,0x3f2e00,0x3f2d00,0x3e2e01,0x3d2e01,0x3d2d02,0x3c2d03,0x3b2d04,0x3b2d05,0x3a2d05,0x3a2d06,0x392d07,0x392d08,0x382d08,0x382d09,0x372d0a,0x372c0b,0x362c0c,0x352c0d,0x342c0e,0x342c0f,0x332c10,0x322c11,0x322c12,0x312c12,0x312c13,0x312c14,0x302c14,0x302c15,0x302b15,0x2f2b16,0x2f2b17,0x2e2b17,0x2e2b18,0x2e2b19,0x2d2b19,0x2d2b1a,0x2c2b1b,0x1100072c2b1c,0x2b2b1c,0x15000a2b2a1d,0x4400342b2b1e]
  | 68 => #[0x4600352a2a1f,0x5d004b2a2a20,0x62004f292a21,0x750060292a22,0x7a0064282a23,0x8a0072282a24,0x990080282a25,0x9e0083272a26,0x9b0080272926,0xa9008c272927,0xb60098272928,0xba009b262929,0xc700a526292a,0xd300af26292b,0xde00b926292c,0xd700b225292c,0xd500af25282c,0xe300bc25292d,0xeb00c225282e,0xf600ca25282f,0x10100d3252830,0x10b00db252831,0x11500e3252832,0x11f00ea252833,0x11d00e7252733,0x12600ee252734,0x13000f5252735,0x13900fc252736,0x13e0100262736,0x1480107262737,0x14e0109262638,0x157010f262639,0x15c0113272639,0x165011927263a,0x169011d28263a,0x172012228263b,0x16f011e28253b,0x17a012828263c,0x17b012729253c,0x188012f2a253d,0x18c01322b253d,0x189012e2b243d,0x19401372b253e,0x198013a2c253e,0x19501362c243e,0x19901382d243e,0x1a5013f2e243f,0x1a801422f243f,0x1ac014530243f,0x1a9014030233f,0x1ad014331233f,0x1b0014632233f,0x1b4014833233f,0x1b7014b34233f,0x1b8014835223f,0x1bc014a36223f,0x1b8014a37223e,0x1bb014c38223e,0x1bf014f39223e,0x1bc014939213e,0x1b801493a213d,0x1bc014b3b213d,0x1b8014b3c213c,0x1bc014d3d213c]
  | 69 => #[0x1b901483d203c,0x1b601483e203b,0x1b9014a3f203b,0x1b201473f203a,0x1b6014a40203a,0x1af0147402039,0x1b20149412039,0x1a90141411f38,0x1ac0143421f38,0x1a60141421f37,0x1a90143431f37,0x1a20141431f36,0x1a60143441f36,0x19f0140441f35,0x19c0140451f34,0x19a013b451e34,0x1930139451e33,0x197013b461e33,0x1900139461e32,0x18d0138471e31,0x1870136471e30,0x1810133471e2f,0x1820131481d2f,0x17c012f481d2e,0x176012c481d2d,0x173012c491d2c,0x16d012a491d2b,0x1670127491d2a,0x15f0120491c29,0x159011d491c28,0x15d01204a1c28,0x157011e4a1c27,0x152011b4a1c26,0x14c01184a1c25,0x14601154a1c24,0x14001124a1c23,0x13e010e4a1b23,0x139010b4a1b22,0x13301084a1b21,0x12d01054a1b20,0x12701024a1b1f,0x12200ff4a1b1e,0x11c00fb4a1b1d,0x11700f84a1b1c,0x11500f54a1a1c,0x11000f24a1a1b,0x10500ea491a1a,0x10000e6491a19,0xfa00e3491a18,0xf500df491a17,0xf400dd491917,0xef00db491a16,0xe400d2481a15,0xe300d1481915,0xde00cd481914,0xd900c9481913,0xcd00bf471912,0xc800bb471911,0xc200b7471910,0xbd00b347190f,0xbc00b247180f,0xb000a746180e,0xab00a346180d,0xa6009f46180c]
  | 70 => #[0x9e009745180c,0x99009345180b,0x93008f45180a,0x8a008644180a,0x850081441809,0x80007d441808,0x70006e431807,0x70006d431707,0x6b0069431706,0x660065431705,0x540053421704,0x50004f421703,0x3d003c411703,0x380038411702,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1601,0x3e1602,0x3d1602,0x3d1603,0x3c1604,0x3b1505,0x3b1606,0x3b1607,0x3a1507,0x3a1508,0x391508,0x391509,0x38150a,0x37150b,0x37150c,0x36150d,0x36140d,0x35140e,0x35140f,0x34140f,0x341410,0x331411,0x321412,0x311413,0x311414,0x301415,0x301315,0x2f1316,0x2f1317,0x2e1317,0x2d1318,0x2d1319,0x2c131a,0x2b131b,0x2b131c,0x2a131c,0x2a121c,0x29121d,0x29121e,0x28121f,0x271220,0x261221,0x261121,0x251222,0x251223,0x241123]
  | 71 => #[0x241124,0x231124,0x231125,0x221125,0x221126,0x211127,0x211128,0x201028,0x201029,0x1f102a,0x1f102b,0x1e102b,0x1e102c,0x1d102c,0x1d102d,0x1c102e,0x1c0f2e,0x1c0f2f,0x1b0f2f,0x1b0f30,0x1a0f30,0x1a0f31,0x190f31,0x190e31,0x190f32,0x190f33,0x180e33,0x180e34,0x170e34,0x170e35,0x160e36,0x160d36,0x160d37,0x150d37,0x150d38,0x140d38,0x120001140d39,0x130d39,0x230005130d3a,0x130c3a,0x260005130c3b,0x120c3b,0x300008120c3c,0x120b3c,0x110b3c,0x110b3d,0x100b3d,0x30000100b3e,0x100a3e,0x2f0006110a3f,0x11093f,0x12000012093f,0x12083f,0x13083f,0x1f000214083f,0x14083e,0x15073e,0x16073e,0x17073d,0x17063d,0x18063d,0x18063c,0x19063c,0x1a063c]
  | 72 => #[0x1a063b,0x1b063b,0x1b053b,0x1c053b,0x1c053a,0x1d053a,0x1d0539,0x1e0539,0x1e0439,0x1f0438,0x1f0437,0x200437,0x210437,0x210436,0x220436,0x220435,0x230435,0x230334,0x240334,0x250333,0x260332,0x260331,0x270231,0x270331,0x280330,0x280230,0x28022f,0x29022f,0x2a022e,0x2b022d,0x2c022c,0x2c012c,0x2c012b,0x2d012b,0x2d012a,0x2e012a,0x2e0129,0x2f0128,0x2f0028,0x300127,0x300126,0x310026,0x310025,0x320024,0x330023,0x330022,0x340021,0x350020,0x35001f,0x36001e,0x36001d,0x37001c,0x38001b,0x38001a,0x390019,0x390018,0x3a0017,0x3a0016,0x3b0015,0x3b0014,0x3b0013,0x3c0012,0x3c0011,0x3d000f]
  | 73 => #[0x3d000e,0x3e000b,0x3e000a,0x3f0007,0x3f0006,0x3f0202,0x3f0203,0x3e020a,0x3e030a,0x3e030b,0x600013e030c,0x3d030e,0x3d030f,0x1900093d040f,0x2900133d0410,0x20000c3c0412,0x2f00143c0413,0x1700063b0414,0x2a000f3b0415,0x3800173b0416,0x28000c3a0417,0x3700183a0517,0x43001f3a0518,0x4e00243a0519,0x380017390519,0x45001e39051a,0x50002339051b,0x48001d38051c,0x53002838061c,0x5d002d38061d,0x58002837061e,0x62002d37061f,0x52002336061f,0x5d0029360620,0x580025350621,0x63002a350622,0x5e0026340623,0x6a0031340723,0x67002e330724,0x710033330725,0x64002b320725,0x6e0030320726,0x6c002d310727,0x81003d310828,0x760036300828,0x80003b300829,0x7400332f0829,0x7f00392f082a,0x7d00372e082b,0x7c00352d082c,0x87003a2d082d,0x7c00332c082d,0x9200432c092e,0x87003d2b092e,0x9200422b092f,0x87003b2a092f,0x9200412a0930,0x920040290931,0x880039280931,0x9e0049280a32,0x940043270a32,0x93003e270933,0x950042260a33,0x960042250a34]
  | 74 => #[0x970041240a35,0x990041230a36,0xa4004b230b36,0xa6004b220b37,0x9d0045210b37,0xa8004b210b38,0x9f0045200b38,0xaa004b200b39,0xa100451f0b39,0xa300461e0b3a,0xaf00501e0c3a,0xa6004a1d0c3a,0xb100501d0c3b,0xa9004b1c0c3b,0xab004b1b0c3c,0xae00501a0d3c,0xb10051190d3d,0xa9004b180d3d,0xb40051180d3e,0xac004c170d3e,0xaf0050160e3e,0xb20052150e3f,0xaa004c140e3f,0xac0050130f3f,0xaf005412103f,0x97004511103e,0xa2004e11113e,0x93004511113d,0x9e004f11123d,0x8f004411123c,0x94004b12133b,0x3a00171b162f,0x1f172a,0x2b191b,0x2d1919,0x2e1a17,0x2f1a16,0x311a14,0x331a11,0x341b10,0x341b0f,0x351b0e,0x361b0d,0x371b0c,0x391b09,0x391c08,0x3a1c07,0x3b1c06,0x3f1d00,0x401d00,0xe000e401d01,0x3e003d411d03,0x5a0059421d05,0x720070431e07,0x82007f441e08,0x870084441e09,0x9b0096451e0b,0xae00a7461e0d,0xc100b8471f0f,0xc600bd471f10,0xd200c8481f11,0xee00df491f15,0xf400e3491f16,0xfa00e8492017]
  | 75 => #[0x10500f24a2018,0x10b00f64a2019,0x11100fa4a201a,0x127010a4b201d,0x12c010e4b201e,0x12d01104b211e,0x13301144b211f,0x13901184b2120,0x13f011c4b2121,0x14501204b2122,0x14b01234b2123,0x15101274b2124,0x157012a4b2125,0x159012d4b2225,0x15f01314b2226,0x16501344b2227,0x16b01384b2228,0x171013b4b2229,0x177013f4b222a,0x17d01424b222b,0x17a013f4a222b,0x17c01424a232b,0x18201464a232c,0x18801494a232d,0x18e014c4a232e,0x195014f4a232f,0x191014d49232f,0x1980150492330,0x19e0153492331,0x1a00157492431,0x1a7015a492432,0x1a30157482432,0x1aa015a482433,0x1ad015b472434,0x1b4015e472435,0x1b1015c462435,0x1b7015e462436,0x1b90163462536,0x1bd0163452537,0x1bb015f452437,0x1c40166452538,0x1c10164442538,0x1c50165432539,0x1c20163422539,0x1c8016642253a,0x1cb016a42263a,0x1c5016441253a,0x1cf016b41263b,0x1cc016940263b,0x1d3016c40263c,0x1cf016a3f263c,0x1cc01673e263c,0x1d3016a3e263d,0x1d001683d263d,0x1d2016c3d273d,0x1d3016b3b273e,0x1cf01683a273e,0x1c1015f33283f,0x1c0016032293f,0x1bd015d31293f,0x1b1015630293e,0x1ae01532f293e,0x1ad01542e2a3e,0x1a1014c2d2a3d]
  | 76 => #[0x19d01492c2a3d,0x19501442c2a3c,0x19101412b2a3c,0x19301452b2b3c,0x18b013f2b2b3b,0x18401382a2a3b,0x187013c2a2b3b,0x17a0133292b3a,0x171012d292b39,0x16d0129282b39,0x1640123282b38,0x1660126282c38,0x15d0120282c37,0x14f0115272c36,0x146010e272c35,0x13d0107272c34,0x1330100272c33,0x12400f4262c32,0x12600f7262d32,0x12200f4272d31,0x11200e7262d30,0x11800ec272d30,0x10e00e4272d2f,0xfd00d6262d2e,0x10300dc272d2e,0xf900d3272d2d,0xee00ca272d2c,0xf000cd272e2c,0xe500c3272e2b,0xe300c1272d2b,0xda00ba272e2a,0xce00b0272e29,0xc900ac282e28,0xbd00a2282e27,0xb00096282e26,0xac0093292e25,0x9e0087292e24,0x92007c292f23,0x9c00862a2f23,0x8b00762a2e22,0x8d00792a2f22,0x7e006a2a2f21,0x6c005a2a2f20,0x7900672b2f20,0x6700562b2f1f,0x6200522c2f1e,0x4c003e2c2f1d,0x2e00212c2f1c,0x26001a2d2f1b,0x2d2f1a,0x2300192e301a,0x2e3019,0x2e2f18,0x2e3018,0x2f3017,0x303016,0x303015,0x313014,0x313013,0x34310f,0x35310d,0x36310c,0x36310b,0x37310b]
  | 77 => #[0x37310a,0x383109,0x383108,0x393108,0x3a3106,0x3d3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0x380038413201,0x3a003a413202,0x520051423203,0x7b007a443306,0x8b0089453307,0x990097463308,0x9e009c463309,0xac00a947330a,0xb900b548330b,0xbe00ba48330c,0xcb00c649330d,0xd600d14a330e,0xdc00d64a330f,0x10e01054e3414,0x119010e4f3415,0x1230118503416,0x12d0121513417,0x1330126513418,0x13d012e523419,0x147013753341a,0x14d013c53341b,0x151014054341b,0x170015a56351f,0x17a0162573520,0x183016a583521,0x189016e583522,0x1920175593523,0x198017a593524,0x19c017d5a3524,0x1a201815a3525,0x1a801855a3526,0x1ab01885b3526,0x1b1018c5b3527,0x1c001975c3529,0x1ca019f5d362a,0x1d301a65e362b,0x1d901aa5e362c,0x1e201b05f362d,0x1e801b45f362e,0x1ef01b75f362f,0x1f101b960362f,0x1f701bd603630,0x1fe01c1603631,0x20001c3613631,0x20701c6613632,0x20d01c9613633,0x21701d1623734,0x21d01d4623735,0x22401d8623736,0x22a01db623737,0x22d01dc633737,0x23301df633738]
  | 78 => #[0x23101de623738,0x23901e2633739,0x24001e563373a,0x23e01e362373a,0x24801eb63383b,0x24401e662373b,0x24601e962383b,0x24c01ec62383c,0x25301ef62383d,0x25001ed61383d,0x25701f061383e,0x25501ee60383e,0x25801f15e393f,0x25601ef5d393f,0x25401ee5c393f,0x25201ec5b393f,0x24f01eb5a393f,0x24d01e959393f,0x24401e458393e,0x24101e357393e,0x24301e6573a3e,0x23f01e156393e,0x23a01e1563a3d,0x23701df553a3d,0x23501dd543a3d,0x22e01d9543a3c,0x22b01d7533a3c,0x22901d5523a3c,0x22201d2523a3b,0x21f01d0513a3b,0x21501ca503a3a,0x21301c84f3a3a,0x20c01c34f3a39,0x20901c14e3a39,0x20201bd4e3a38,0x1ff01bb4d3a38,0x1f501b44c3a37,0x1eb01ad4b3a36,0x1ed01af4b3b36,0x1e101a64a3a35,0x1e301a84a3b35,0x1d801a1493b34,0x1d5019e483b34,0x1ce0199483b33,0x1c40192473b32,0x1b9018a463b31,0x1b20184463b30,0x1af0181453b30,0x1a7017c453b2f,0x19c0174443b2e,0x195016e443b2d,0x192016b433b2d,0x18a0165433b2c,0x17f015c423b2b,0x1770156423b2a,0x1700150423b29,0x16c014d413b29,0x1660148413c28,0x15e0142413c27,0x159013d403b27,0x1520138403c26,0x14a0131403c25,0x13e01263f3c24,0x13601203f3c23]
  | 79 => #[0x12901143e3c22,0x121010d3e3c21,0x11901063e3c20,0x11100ff3e3c1f,0x10300f23d3c1e,0xfa00eb3d3c1d,0xf200e43d3c1c,0xe900dc3d3c1b,0xe100d43d3c1a,0xd100c63c3c19,0xc800bd3c3c18,0xbf00b53c3c17,0xb500ac3c3c16,0xac00a33c3c15,0xa2009a3c3c14,0x9800913c3c13,0x8d00873c3c12,0x83007d3c3c11,0x7700723c3c10,0x6c00673c3c0f,0x5f005b3c3c0e,0x52004e3c3d0d,0x42003f3c3d0c,0x2e002c3c3c0b,0x3800353d3d0a,0x2100203d3c09,0x3d3d08,0x3d3d07,0x3d3d06,0x3e3d05,0x3e3d04,0x3e3d03,0x3e3d02,0x3f3d01,0x8d008b433e0a,0xa400a0443e0c,0xb200ae453e0d,0xc700c2463e0f,0xcd00c8463e10,0xda00d4473e11,0xe100da473e12,0xed00e6483e13,0xf900f1493e14,0x10000f7493e15,0x10700fd493e16,0x10c01024a3e16,0x11201084a3e17,0x11e01124b3e18,0x12401184b3e19,0x129011c4c3e19,0x12f01224c3e1a,0x13a012c4d3e1b,0x14101314d3e1c,0x14b013b4e3e1d,0x1670153503e20,0x17b0164523e22,0x27902116d3d3e,0x27f02136d3d3f,0x28202156e3d3f,0x270020d6c3d3d,0x26502086a3d3c,0x20e01d3613c32,0x20201cb5f3c31,0x1fb01c75f3c30]
  | 80 => #[0x1f201c15e3c2f,0x1f001be5d3c2f,0x1e901ba5d3c2e,0x1e001b35c3c2d,0x1d701ac5b3c2c,0x1cd01a55a3c2b,0x1c701a15a3c2a,0x1c4019e593c2a,0x1ba0197583c29,0x1b40192583c28,0x1b1018f573c28,0x1aa018a573c27,0x1a70187563c27,0x1a10183563c26,0x197017b553c25,0x1910176553c24,0x18d0173543c24,0x187016e543c23,0x183016a533c23,0x17a0162523c22,0x173015d523c21,0x163014f513c1f,0x15f014b503c1f,0x127011a4c3b19,0x10f01054b3b16,0x10a01004a3b16,0x10400fb4a3b15,0xff00f6493b15,0xf800f0493b14,0xf200ea493b13,0xec00e5483b13,0xe600df483b12,0xd900d3473b11,0xd300cd473b10,0xc600c1463b0f,0xbf00bb463b0e,0xb800b4453b0e,0xb100ad453b0d,0xab00a7453b0c,0x9c0099443b0b,0x950093443b0a,0x850083433b09,0x7e007d433b08,0x6c006b423b07,0x650064423b06,0x5e005e423b05,0x4f004f413b05,0x480047413b04,0x1c001c403b02,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3e3a02,0x3e3a03,0x3e3a04,0x3e3a05,0x3d3a05,0x3d3a06,0x3d3a07,0x3d3a08,0x3c3a09,0x3c3a0a,0x2c002a3c3a0b]
  | 81 => #[0x40003d3c3a0c,0x50004c3c3a0d,0x5e005a3c3a0e,0x6a00663c3a0f,0x5c00573b3a0f,0x7500703b3a11,0x81007b3b3a12,0x8b00843b3913,0x96008e3b3914,0xa000983b3915,0xab00a13b3916,0xb400aa3b3917,0xbe00b33b3918,0xc700bc3b3919,0xd000c43b391a,0xe000d33c391b,0xe900da3c391c,0xf200e23c391d,0xfa00e93c391e,0x10300f13c391f,0x10b00f83c3920,0x11100fe3d3920,0x11901053d3921,0x121010c3d3922,0x120010a3d3822,0x12801113d3823,0x13001183d3824,0x135011d3e3824,0x13d01233e3825,0x14501293e3826,0x15101343f3827,0x159013a3f3828,0x16101403f3829,0x1650145403829,0x16d014b40382a,0x174015040382b,0x178015441382b,0x180015a41382c,0x187015f41382d,0x18b016242382d,0x192016842382e,0x194016943372e,0x19d017143382f,0x1a40176433830,0x1a60177443730,0x1ae017c443731,0x1b80184453732,0x1c00189453733,0x1c3018c463733,0x1cd0193473734,0x1d40198473735,0x1d7019a483735,0x1de019f483736,0x1e101a1493736,0x1eb01a84a3737,0x1f301ad4a3738,0x1f401ac4b3638,0x1fb01b04b3639,0x1fe01b34c3639,0x20001b54d3639,0x20701b94d363a,0x20a01bb4e363a,0x21101be4e363b,0x21401c04f363b]
  | 82 => #[0x21601c250363b,0x21d01c650363c,0x22001c851363c,0x22901cd52363d,0x22801ca52353d,0x22c01cf53363d,0x22a01cc53353d,0x22d01ce54353d,0x23401d154353e,0x23601d255353e,0x23801d456353e,0x23b01d657353e,0x24201d957353f,0x24401da58353f,0x24601dc59353f,0x24901dd5a353f,0x24701da5a343f,0x24901db5b343f,0x24b01dc5c343f,0x24e01de5d343f,0x25001df5e343f,0x24901dd5e343e,0x24a01db5f333e,0x24c01dc60333e,0x24601da60333d,0x23f01d860333c,0x24201d961333c,0x23b01d761333b,0x23301d161323a,0x22d01cf613239,0x22701cc613238,0x22101ca613237,0x21a01c7613236,0x21301c1613135,0x20d01be613134,0x1fe01b7603132,0x1f801b4603131,0x1f101b1603130,0x1ef01af5f3130,0x1e901ac5f312f,0x1e701a95f302f,0x1e301a85f312e,0x1d901a05e302d,0x1d3019d5e302c,0x1c401945d302a,0x1bb018e5c3029,0x1b201875b3028,0x1ac01845b3027,0x1a601805b3026,0x1a3017d5a3026,0x19c01775a2f25,0x1840166582f22,0x17b015f572f21,0x175015a572f20,0x1720157562f20,0x16c0153562f1f,0x162014b552f1e,0x15d0147552f1d,0x1590143542f1d,0x14d013a542e1b,0x1300121512e18,0x1260118502e17,0x1200113502e16,0x116010a4f2e15]
  | 83 => #[0x10c01014e2e14,0x10600fd4e2e13,0xfc00f34d2e12,0xda00d44a2d0f,0xd400cf4a2d0e,0xc900c4492d0d,0xc300bf492d0c,0xbd00b8482d0c,0xb700b4482d0b,0xaa00a7472d0a,0x510051422c03,0x390039412c02,0x380038412c01,0x402c00,0x3f2c00,0x3a2b05,0x3a2b06,0x392b07,0x392b08,0x382b09,0x372b0a,0x372a0b,0x342a0f,0x332a10,0x322a11,0x322a12,0x312a12,0x312914,0x302915,0x2f2917,0x2e2918,0x2e2919,0x2d2919,0x2d291a,0x2d281a,0x2c291b,0x2c291c,0x3700272b281e,0x3d002c2a281f,0x5700442a2820,0x6f005a292822,0x74005d282823,0x85006c282824,0x820069282724,0x910077282725,0x96007a272726,0xa40086272727,0xb10092272728,0xb50094262729,0xc2009f26272a,0xbf009c26262a,0xcb00a626262b,0xd700b026262c,0xcf00a925262c,0xdb00b225262d,0xe600bb25262e,0xf100c425262f,0xfc00cc252630,0xf900c9252530,0x10600d4252631,0x10300d1252531,0x10d00d9252532,0x11700e0252533,0x12100e7252534]
  | 84 => #[0x12b00ee252535,0x12800ea252435,0x13400f5252536,0x13100f1252436,0x13600f5262436,0x13f00fc262437,0x1490102262438,0x1520108262439,0x156010c272439,0x15f011127243a,0x15c010d27233a,0x160011128233a,0x169011628233b,0x171011b28233c,0x176011e29233c,0x18201262a233d,0x17f01222a223d,0x18301252b223d,0x18b01292b223e,0x18f012c2c223e,0x193012f2d223e,0x190012a2d213e,0x19c01312e213f,0x19f01342f213f,0x1a3013630213f,0x1a7013931213f,0x1a7013632203f,0x1ab013933203f,0x1ae013b34203f,0x1b2013e35203f,0x1b6014036203f,0x1b2013a361f3f,0x1af013a371f3e,0x1b2013c381f3e,0x1b6013e391f3e,0x1b3013e3a1f3d,0x1af01393a1e3d,0x1b3013b3b1e3d,0x1b0013a3c1e3c,0x1b3013d3d1e3c,0x1b0013d3e1e3b,0x1b101393f1d3b,0x1aa01373f1d3a,0x1ae0139401d3a,0x1a70137401d39,0x1aa0139411d39,0x1a40136411d38,0x1a70138421d38,0x1a10136421d37,0x1a10132431c37,0x19b0130431c36,0x19e0132441c36,0x1980130441c35,0x1950130451c34,0x18e012e451c33,0x1920130461c33,0x18f012b461b33,0x1890129461b32,0x1860129471b31,0x1800127471b30,0x17a0125471b2f,0x17e0127481b2f,0x1780125481b2e,0x170011e481a2d]
  | 85 => #[0x16d011e491a2c,0x167011c491a2b,0x161011a491a2a,0x15a0113491929,0x15c0117491a29,0x1560115491a28,0x15801134a1928,0x15201114a1927,0x14c010f4a1926,0x146010c4a1925,0x141010a4a1924,0x13b01074a1923,0x13901034a1823,0x13401014a1822,0x12e00fe4a1821,0x12900fb4a1820,0x12300f94a181f,0x11e00f64a181e,0x11800f34a181d,0x11300f04a181c,0x11100ed4a171c,0x10c00ea4a171b,0x10200e349171a,0xfc00e0491719,0xf700dc491718,0xf200d9491717,0xec00d6491716,0xdb00c8481614,0xd600c4481613,0xc000b4471610,0xbb00b047160f,0xba00af47150f,0xaf00a546160e,0xa900a046150d,0xa4009c46150c,0x92008d45150a,0x660064431405,0x4f004f421403,0x3b1305,0x3a1307,0x37120b,0x35120e,0x35120f,0x34110f,0x311113,0x301115,0x2f1016,0x2d1018,0x2c101a,0x2b101b,0x2a101c,0x290f1d,0x260f21,0x250f22,0x250f23,0x240e23,0x230e24,0x220e25,0x1d0d2c,0x1c0d2e,0x11073f,0x12063f,0x13053f,0x14053f]
  | 86 => #[0x14043f,0x16043e,0x17043d,0x17033d,0x18033d,0x19033c,0x1a023c,0x1a033b,0x1b023b,0x1c023b,0x1c023a,0x1d023a,0x1d0239,0x1e0239,0x1e0139,0x1f0138,0x200137,0x210137,0x210136,0x210036,0x220136,0x220135,0x230035,0x230034,0x240034,0x250033,0x260032,0x270031,0x280030,0x29002f,0x2a002e,0x2b002d,0x2c002c,0x2c002b,0x2d002b,0x2d002a,0x2e002a,0x2e0029,0x300027,0x300026,0x390119,0x390118,0x390117,0x3a0117,0x3a0116,0x3a0115,0x3b0115,0x3b0114,0x3b0113,0x3b0112,0x3c0212,0x3c0211,0x3c0210,0x3c020f,0x3d020f,0x3d020e,0x3d020d,0x3d030c,0x3e0309,0x3e0308,0x3f0307,0x3f0306,0x3f0305,0x3f0404]
  | 87 => #[0x3f0403,0x3f0402,0x3f0401,0x3f0400,0x3f0502,0x3f0503,0x3f0504,0x3f0505,0x3f0506,0x3f0507,0xa00053f0607,0x1d00163f0608,0x2900203f0609,0x3e060a,0x18000e3e060b,0x27001b3e060c,0x3300243e060d,0x3d002b3e060e,0x1c000f3d060e,0x2c001b3d060f,0x3200223d070f,0x3e002a3d0710,0x4800313d0711,0x3c00263c0712,0x47002e3c0713,0x5100343c0714,0x3c00243b0714,0x4e00333b0815,0x5800393b0816,0x5100323a0817,0x5b00393a0818,0x65003f3a0819,0x550033390819,0x5f003939081a,0x69003f39081b,0x64003a38081c,0x6b004238091c,0x74004738091d,0x71004337091e,0x7a004937091f,0x6e003f36091f,0x770045360920,0x750042350921,0x85004f350a22,0x7c0044340923,0x83004d340a23,0x82004a330a24,0x8b004f330a25,0x810047320a25,0x8a004d320a26,0x89004b310a27,0x9a0059310b28,0x900052300b28,0x9a0057300b29,0x9000502f0b29,0x9a00552f0b2a,0x9a00542e0b2b,0x9a00532d0b2c,0xa400582d0b2d,0x9b00512c0b2d,0xac00602c0c2e,0xa400592b0c2e,0xad005f2b0c2f,0xa400592a0c2f]
  | 88 => #[0xae005e2a0c30,0xaf005d290c31,0xa70057280c31,0xaf0060280d31,0xb90066280d32,0xb10060270d32,0xba0065270d33,0xb2005f260d33,0xbc0065260d34,0xb4005f250d34,0xb6005f240d35,0xb8005f230d36,0xc00068230e36,0xc30068220e37,0xbb0063210e37,0xc50068210e38,0xbd0063200e38,0xc80069200e39,0xc9006c1f0f39,0xc300641e0e3a,0xcc006d1e0f3a,0xc400671d0f3a,0xce006d1d0f3b,0xc700681c0f3b,0xca00691b0f3c,0xd300721b103c,0xcb006c1a103c,0xcf006d19103d,0xc7006818103d,0xd2006e18103e,0xcb006917103e,0xd4007217113e,0xcc006d16113e,0xd8007316113f,0xd0006e15113f,0xd9007715123f,0xc9006914113f,0xd1007114123f,0xca006c13123f,0xd2007413133f,0xcb006f12133f,0xb6006111133e,0xbf006911143e,0xb1006011143d,0xb9006911153d,0xab005f11153c,0xb4006612153c,0xa6005c12153b,0xb7006b13163b,0xa9006113163a,0xa1005913153a,0xa3005e141639,0x940053141638,0x9e005c151638,0x960058151737,0x910055161736,0x800048161735,0x8b0051171735,0x790044171734,0x86004e181734,0x730040181733,0x7c0048181833,0x760044191832,0x610034191831]
  | 89 => #[0x7000401a1831,0x5a00301a1830,0x69003c1b1830,0x53002b1b182f,0x4b00261c182e,0x55002e1c192e,0x3700181c192d,0x4e00291d192d,0x2c00101d192c,0x4600241e192c,0x1e00081e192b,0x1f192a,0x1f1a29,0x110003201a29,0x201928,0x201a28,0x211a27,0x221a26,0x231a25,0x231a24,0x241b24,0x241b23,0x251b22,0x251b21,0x261b21,0x271b20,0x271b1f,0x281b1e,0x291b1d,0x291c1c,0x2a1c1c,0x2b1c1b,0x2b1c1a,0x2c1c19,0x2d1c19,0x2d1c18,0x2d1c17,0x2e1c17,0x2f1c16,0x2f1c15,0x2f1d15,0x301d14,0x311d14,0x311d13,0x311d12,0x321d12,0x331d11,0x331d10,0x341d10,0x341d0f,0x351d0e,0x351d0d,0x361e0d,0x361e0c,0x371e0c,0x371e0b,0x381e0a,0x391e09,0x391e08,0x3a1e07,0x3b1e06,0x3b1e05,0x3b1f05,0x3c1f04]
  | 90 => #[0x3c1f03,0x3d1f03,0x3d1f02,0x3e1f01,0x3f1f00,0x401f00,0xe000e401f01,0x380038412001,0x390039412002,0x3e003e412003,0x550054422004,0x5b0059422005,0x6d006b432006,0x720070432007,0x820080442008,0x880085442009,0x97009345210a,0x9c009845210b,0xaa00a546210c,0xaf00a946210d,0xbc00b547210e,0xc200ba47210f,0xc700be472110,0xd300c9482111,0xd900cf482212,0xe500d9492213,0xeb00de492214,0xf000e2492215,0xf600e7492216,0xfc00eb492217,0x10700f44a2218,0x10d00f94a2219,0x10d00fa4a2319,0x11300fe4a231a,0x11e01074b231b,0x124010b4b231c,0x12a01104b231d,0x13001144b231e,0x13601184b231f,0x13c011c4b2320,0x14301224b2421,0x14901264b2422,0x14f012a4b2423,0x155012e4b2424,0x15b01324b2425,0x16101364b2426,0x168013a4b2427,0x16f01404b2528,0x17601444b2529,0x17401414b2429,0x17c01484b252a,0x182014b4b252b,0x17f01484a252b,0x185014c4a252c,0x18c014f4a252d,0x19401564a262e,0x19a01594a262f,0x195015449252f,0x197015749262f,0x19d015a492630,0x1a4015e492631,0x1aa0161492632,0x1a7015e482632,0x1ae0162482633]
  | 91 => #[0x1b10163472634,0x1b30166472734,0x1ba016a472735,0x1b70167462735,0x1be016a462736,0x1c1016b452737,0x1c8016f452738,0x1c5016c442738,0x1c70170442838,0x1cb0171432839,0x1c8016f422839,0x1cf017242283a,0x1cc017041283a,0x1d3017341283b,0x1d0017140283b,0x1d7017440283c,0x1d601763f293c,0x1d101703e283c,0x1d301743e293c,0x1da01773e293d,0x1d701753d293d,0x1db01763c293e,0x1d701733b293e,0x1d401713a293e,0x1d601753a2a3e,0x1db0176392a3f,0x1d70174382a3f,0x1d40171372a3f,0x1d1016f362a3f,0x1cd016c352a3f,0x1d00170352b3f,0x1ca0169342a3f,0x1cc016d342b3f,0x1c9016b332b3f,0x1c50168322b3f,0x1c20165312b3f,0x1b6015e302b3e,0x1b90162302c3e,0x1b5015f2f2c3e,0x1b1015c2e2c3e,0x1a601542d2c3d,0x1a201512c2c3d,0x199014b2c2c3c,0x19601482b2c3c,0x198014b2b2d3c,0x18f01462b2d3b,0x18b01432a2d3b,0x17f0139292d3a,0x1760133292d39,0x1710130282d39,0x1740133282e39,0x16b012c282e38,0x1690129282d38,0x1620126282e37,0x154011b272e36,0x14b0114272e35,0x141010d272e34,0x1380106272e33,0x13a0109272f33,0x12900fa262e32,0x12b00fc262f32,0x12600f9272f31,0x11700ec262f30,0x11c00f1272f30]
  | 92 => #[0x11200e9272f2f,0x10200db262f2e,0x10800e1272f2e,0xfd00d8272f2d,0xf200cf272f2c,0xf400d227302c,0xe900c827302b,0xe700c6272f2b,0xde00bf27302a,0xd200b4273029,0xce00b1283028,0xc100a7283027,0xb5009b283026,0xbd00a3293026,0xb00098293025,0xa3008c293024,0x960081293123,0xa0008b2a3123,0x90007b2a3022,0x92007e2a3122,0x82006f2a3121,0x71005f2a3120,0x7d006c2b3120,0x6c005b2b311f,0x6700582c311e,0x5200442c311d,0x36002a2c311c,0x4d00402d311c,0x2f00242d311b,0x2d311a,0x28001e2e311a,0x2e3119,0x2e3118,0x2e3218,0x2f3217,0x303216,0x303215,0x313214,0x313213,0x323213,0x323212,0x333211,0x333210,0x34320f,0x35320e,0x36330c,0x36330b,0x37330a,0x383309,0x383308,0x393308,0x393307,0x3a3307,0x3a3306,0x3b3305,0x3c3304,0x3c3303,0x3d3303,0x3d3302,0x3e3301,0x3e3300,0x403400,0x380038413401,0x3a003a413402]
  | 93 => #[0x520051423403,0x570057423404,0x6a006a433405,0x760075443405,0x7b007a443406,0x8b0089453407,0x990097463408,0x9f009c463409,0xb900b648340b,0xdd00d74a350f,0xe300dd4b350f,0xee00e84c3510,0xf300ed4c3511,0xfe00f74d3512,0x10400fc4d3513,0x10901014e3513,0x10f01064e3514,0x119010f4f3515,0x1240118503516,0x12e0122513617,0x13e012f523519,0x13e0130523619,0x148013953361a,0x152014154361b,0x162014e55361d,0x171015b56361f,0x17a0163573620,0x184016b583621,0x18a016f583622,0x1930177593623,0x199017b593624,0x19c017e5a3624,0x1da01ab5e372c,0x1e901b65f372e,0x1f001b95f372f,0x1f201bc60372f,0x1fa01c1603830,0x1f901bf603730,0x20001c5603831,0x20901cb613832,0x20f01ce613833,0x21f01d7623835,0x22501da623836,0x22c01dd623837,0x22e01df633837,0x23401e2633838,0x23201e0623838,0x23b01e5633839,0x23c01e8633939,0x24301eb63393a,0x24001e962393a,0x24901ee63393b,0x24701ec62393b,0x24e01ef62393c,0x25401f262393d,0x25201f061393d,0x25901f361393e,0x25601f160393e,0x25801f5603a3e,0x25401f05f393e,0x25601f15c3a3f,0x25301f05b3a3f,0x25101ee5a3a3f,0x24f01ec593a3f]
  | 94 => #[0x24801e9593a3e,0x24501e7583a3e,0x24501e9573b3e,0x24101e4563a3e,0x23b01e3563b3d,0x23901e2553b3d,0x23601e0543b3d,0x22f01dc543b3c,0x22d01da533b3c,0x22a01d8523b3c,0x22301d4523b3b,0x22101d2513b3b,0x21701cc503b3a,0x21401ca4f3b3a,0x20d01c64f3b39,0x20a01c44e3b39,0x20301bf4e3b38,0x20101bd4d3b38,0x1f701b64c3b37,0x1ee01b24b3c36,0x1e401aa4a3c35,0x1da01a3493c34,0x1d701a0483c34,0x1cf019b483c33,0x1c50193473c32,0x1ba018b463c31,0x1b30186463c30,0x1b00183453c30,0x1a8017e453c2f,0x19e0175443c2e,0x1960170443c2d,0x193016c433c2d,0x18b0167433c2c,0x180015e423c2b,0x1780158423c2a,0x1710152423c29,0x16d014e413c29,0x15a013e403c27,0x122010e3e3d21,0x11101003e3d1f,0x10400f43d3d1e,0xfb00ec3d3d1d,0xf300e53d3d1c,0xea00dd3d3d1b,0xe100d53d3d1a,0xd200c63c3d19,0xc900be3c3d18,0xbf00b63c3d17,0xb600ad3c3d16,0xac00a43c3d15,0xa2009b3c3d14,0x9800923c3d13,0x8e00883c3d12,0x83007e3c3d11,0x7800733c3d10,0x6c00683c3d0f,0x60005c3c3d0e,0x2f002c3c3d0b,0x2200203d3d09,0x17c0164513c23,0x1ab0189553c28,0x1fd01c65d3c31,0x2600200693b3c,0x25801fc683b3b]
  | 95 => #[0x25001f6683a3a,0x24f01f7673b3a,0x24501f0663a39,0x23c01eb653a38,0x23501e8653a37,0x23301e6643a37,0x22d01e3643a36,0x22401de633a35,0x22101dc623a35,0x21b01d8623a34,0x21201d3613a33,0x20901cd603a32,0x20001c75f3a31,0x1f701c15e3a30,0x1ed01ba5d3a2f,0x1e701b65d3a2e,0x1e401b45c3a2e,0x1de01b05c3a2d,0x1db01ad5b3a2d,0x1d501a95b3a2c,0x1d201a65a3a2c,0x1cb01a25a3a2b,0x1ca01a05a392b,0x1c2019b593a2a,0x1b80192583929,0x1ae018b573928,0x1a50183563927,0x19e017f563926,0x19b017c553926,0x1950177553925,0x18b016f543924,0x1810167533923,0x17b0162533922,0x177015f523922,0x171015a523921,0x1670151513920,0x15d014950391f,0x15301404f391e,0x14c013b4f391d,0x14201314e391c,0x13b012c4e391b,0x13701284d391b,0x13101234d391a,0x12601194c3919,0x12501184c3819,0x11b010f4b3918,0x11501094b3917,0x10900fe4a3816,0x10200f94a3815,0xfd00f4493815,0xf700ee493814,0xeb00e3483813,0xe400dd483812,0xd800d2473811,0xd200cc473810,0xc500bf46380f,0xb700b345380e,0xb000ac45380d,0x9b009844380b,0x840082433809,0x6c006a423807,0x650064423806,0x4f004e413805,0x3f3701]
  | 96 => #[0x3e3704,0x3d3706,0x3d3707,0x3c3709,0x3c370a,0x2a00273c370b,0x2900263c360b,0x1d00193b360c,0x3700333b360d,0x4900453b360e,0x5800543b360f,0x6600613b3610,0x65005f3a3611,0x72006b3a3612,0x7e00773a3613,0x8900823a3614,0x94008c3a3615,0x9f00963a3616,0xa9009f3a3617,0xb300a83a3618,0xbd00b13a3619,0xc600b93a361a,0xcf00c13a351b,0xd800c93a351c,0xe100d13a351d,0xe800d73b351d,0xf000df3b351e,0xf900e63b351f,0x10100ee3b3520,0x10a00f53b3521,0x11200fc3b3522,0x11a01033b3523,0x12001083c3523,0x128010f3c3524,0x13001153c3525,0x138011c3c3526,0x13d01213d3526,0x13c011f3d3426,0x14501273d3527,0x14d012d3d3528,0x14b012b3d3428,0x15801363e3429,0x15f013c3e342a,0x16701423e342b,0x16b01463f342b,0x173014b3f342c,0x17b01513f342d,0x17f015540342d,0x186015a40342e,0x18a015d41342e,0x191016341342f,0x1980168413430,0x19a0169423330,0x1a30170423431,0x1ac0176433332,0x1b4017a433333,0x1b7017d443333,0x1be0182443334,0x1c80189453335,0x1cb018c463335,0x1d30190463336,0x1d60192473336,0x1dd0197473337,0x1e00199483337]
  | 97 => #[0x1e7019d483338,0x1e5019a483238,0x1ea01a0493338,0x1f101a3493339,0x1f201a34a3239,0x1fc01a94b323a,0x20501ae4c323b,0x20801b04d323b,0x21101b64e323c,0x21401b74f323c,0x21b01bb4f323d,0x21d01bc50323d,0x21c01b950313d,0x21e01bb51313d,0x22701bf52313e,0x22a01c153313e,0x22c01c254313e,0x23301c554313f,0x23501c755313f,0x23801c856313f,0x23b01c758303f,0x23d01c859303f,0x23f01ca5a303f,0x24201cb5b303f,0x24001c75b2f3f,0x23c01c65c2f3e,0x23e01c85d2f3e,0x23801c65d2f3d,0x23a01c75e2f3d,0x23401c55e2f3c,0x23201c15e2e3c,0x23401c25f2e3c,0x22e01c05f2e3b,0x22801be5f2e3a,0x22201bc5f2e39,0x21c01ba5f2e38,0x21a01b65f2d38,0x21c01b8602d38,0x21401b45f2d37,0x20e01b25f2d36,0x20801b05f2d35,0x20201ae5f2d34,0x1fb01ab5f2d33,0x1f401a55f2c32,0x1f101a35e2c32,0x1eb01a15e2c31,0x1e5019e5e2c30,0x1df019c5e2c2f,0x1dd01995d2c2f,0x1d701975d2c2e,0x1d101945d2c2d,0x1c8018e5c2c2c,0x1c2018b5c2c2b,0x1c101895c2b2b,0x1b801835b2b2a,0x1b201805b2b29,0x1a9017a5a2b28,0x1a401775a2b27,0x19e01745a2b26,0x19b0171592b26,0x195016d592b25,0x18c0167582b24,0x1860163582b23,0x182015e572a23]
  | 98 => #[0x17c015b572a22,0x1770157572a21,0x16d0150562a20,0x1640149552a1f,0x15f0145552a1e,0x145013053291b,0x12d011c512918,0x1230114502917,0x11d010f502916,0x11301074f2915,0x312413,0x2e2417,0x2d2418,0x2d2419,0x2c241a,0x2c231a,0x2b231b,0x2b231c,0x2a231d,0x2a231e,0x29231f,0x240014292320,0x2d001b282321,0x470031282222,0x4d0036272223,0x63004a272224,0x68004d262225,0x7a005d262226,0x8a006b262227,0x7f0061252227,0x8f006e252228,0x8b006a252128,0x9a0077252129,0x9e007a24212a,0xac008524212b,0xb8009024212c,0xc5009a24212d,0xc9009c23212e,0xc5009823202e,0xd100a123202f,0xdd00aa232030,0xe700b2232031,0xf200ba232032,0xfd00c2232033,0xf900be231f33,0x10300c5231f34,0x10d00cc231f35,0x11700d3231f36,0x12100d9231f37,0x12600de241f37,0x12c00df241e38,0x13500e5241e39,0x14300ee251e3a,0x14b00f4251e3b,0x14c00f2261d3b,0x15500f7261d3c,0x15900fb271d3c,0x16200ff271d3d,0x1660102281d3d,0x16200fd281c3d,0x16f0104291c3e,0x17301072a1c3e,0x177010a2b1c3e,0x17f010d2b1c3f]
  | 99 => #[0x18301102c1c3f,0x17f010a2c1b3f,0x183010d2d1b3f,0x18701102e1b3f,0x18b01122f1b3f,0x18f0115301b3f,0x18b010e301a3f,0x18f0111311a3f,0x1930113321a3f,0x1960115331a3f,0x1930115341a3e,0x193011135193e,0x197011336193e,0x194011337193d,0x197011538193d,0x19b011739193d,0x195011539193c,0x191010e39183c,0x19501103a183c,0x19801123b183c,0x19201103b183b,0x19601123c183b,0x18f01103c183a,0x19301123d183a,0x193010d3e173a,0x18d010b3e1739,0x191010d3f1739,0x18a010c3f1738,0x18e010d401738,0x188010c401737,0x1850105401637,0x185010c411736,0x1820105411636,0x17f0105421635,0x1790104421634,0x17d0106431634,0x1770104431633,0x17700fe441533,0x17100fd441532,0x16b00fc441531,0x16f00fe451531,0x16900fd451530,0x16400fb45152f,0x16700fd46152f,0x16100fc46152e,0x15900f346142d,0x15700f447142c,0x15100f347142b,0x14c00f247142a,0x14a00f2481429,0x14500f1481428,0x13d00e9481327,0x13700e8481326,0x13200e6481325,0x13100e7491324,0x12b00e6491323,0x12900df491223,0x12600e5491322,0x11f00dd491221,0x11900dc491220,0x11400da49121f,0x10f00d949121e,0x10a00d749121d,0x10500d549121c]
  | 100 => #[0x10300d049111c,0xf900cb48111b,0xf400c948111a,0xef00c7481119,0xe900c5481118,0xe400c3481117,0xdf00c1481116,0xda00be481115,0xd400b9471115,0xce00b3471014,0xc900b1471013,0xc400ae471012,0xb900a6461011,0xb400a3461010,0xaf00a046100f,0xae009e460f0f,0xaa009d46100e,0x9d0091450f0d,0x98008e450f0c,0x93008a450f0b,0x86007e440f0a,0x81007b440f09,0x6d0069430e07,0x680065430e06,0x380038410e02,0x3b0c05,0x3a0d07,0x390c08,0x370c0b,0x360c0d,0x350b0e,0x340b0f,0x310b13,0x300b14,0x300b15,0x2f0a16,0x2d0a17,0x2d0a18,0x2c0a19,0x2c0a1a,0x2b091a,0x2b0a1b,0x2a0a1c,0x29091c,0x29091d,0x28091e,0x27091f,0x260920,0x260921,0x250821,0x250822,0x240823,0x230824,0x220825,0x11003f,0x12003f,0x13003e,0x14003e,0x15003d,0x16003d,0x16003c,0x17003c,0x18003c,0x18003b]
  | 101 => #[0x19003b,0x1a003a,0x1b0039,0x1c0039,0x1c0038,0x1d0038,0x1d0037,0x1e0037,0x1f0037,0x1f0036,0x2b012b,0x2c012a,0x2c0129,0x2d0129,0x2d0128,0x2e0128,0x2e0127,0x2f0126,0x2f0225,0x300225,0x300224,0x310224,0x310223,0x320222,0x320221,0x330221,0x330320,0x340320,0x34021f,0x34031f,0x35031e,0x35031d,0x35031c,0x36031c,0x36031b,0x37031a,0x37041a,0x370419,0x380418,0x380417,0x390417,0x390416,0x390415,0x3a0415,0x3a0414,0x3a0413,0x3b0412,0x3b0512,0x3b0511,0x3c0510,0x3c050f,0x3c050e,0x3d050d,0x3d060d,0x3d060c,0x3d060b,0x3e0609,0x3e0608,0x3f0605,0x3f0704,0x3f0800,0x3f0801,0x3f0802,0x3f0803]
  | 102 => #[0x3f0804,0x3f0805,0x3f0806,0x14000f3f0807,0x1700133f0907,0x2500203f0908,0x14000e3e090a,0x26001e3e090b,0x3300293e090c,0x3e00313e090d,0x4a003d3e0a0e,0x3300273d0a0e,0x3b002c3d090f,0x3f00313d0a0f,0x4a00393d0a10,0x5300413d0a11,0x4b00373c0a12,0x55003f3c0a13,0x5e00463c0a14,0x5c00443b0b15,0x66004b3b0b16,0x6f00513b0b17,0x6000453a0b17,0x6a004c3a0b18,0x7300523a0b19,0x660047390b19,0x70004e390b1a,0x6c0049380b1b,0x760050380b1c,0x7b0056380c1c,0x84005c380c1d,0x820058370c1e,0x8b005e370c1f,0x800055360c1f,0x89005b360c20,0x880059350c21,0x960065350d22,0x8c005d340d22,0x90005c340c23,0x950063340d23,0x950061330d24,0x9e0066330d25,0x94005f320d25,0x9e0065320d26,0x9e0063310d27,0xad0070310e28,0xa40069300e28,0xad006e300e29,0xa400682f0e29,0xae006d2f0e2a,0xaf006c2e0e2b,0xb0006b2d0e2c,0xb1006b2c0e2d,0xc000782c0f2e,0xb800722b0f2e,0xc200772b0f2f,0xba00712a0f2f,0xbc0071290f30,0xc50076290f31,0xbd0071280f31,0xcd007e281032,0xc60078271032,0xc90076270f33,0xc80078261033]
  | 103 => #[0xcb0078251034,0xcd0079241035,0xc50073231035,0xcf0079231036,0xd60081231136,0xcf007b221136,0xd90081221137,0xd2007c211137,0xdc0082211138,0xd5007c201138,0xd8007d1f1139,0xd100781e1139,0xdb007e1e113a,0xe200861e123a,0xdb00811d123a,0xdf00821c123b,0xd8007c1b123b,0xe200821b123c,0xe200851a133c,0xdb007d1a123c,0xdb008019133c,0xe6008719133d,0xdf008118133d,0xe3008317133e,0xea008b17143e,0xe4008616143e,0xdd008015143e,0xe8008715143f,0xe1008214143f,0xe1008513153f,0xda007f12153f,0xe2008712163f,0xda008111163f,0xce007911163e,0xc6007310163e,0xce007b10173e,0xc0007210173d,0xc8007811173d,0xcf007f11183d,0xc2007611183c,0x311f13,0x321f12,0x331f10,0x34200f,0x37200b,0x38200a,0x3a2107,0x3e003e412203,0x5b005a422205,0x730071432307,0x890086442309,0x9d009945230b,0xb000aa46230d,0xb600af46230e,0xc300bb47230f,0xc300bc47240f,0xc900c1472410,0xcf00c6472411,0xd500cc482411,0xdb00d0482412,0xe000d5482413,0xec00e0492414,0xf200e4492415,0xf800e9492416]
  | 104 => #[0xfd00ed492417,0x10900f84a2518,0x10e00fb4a2419,0x10f00fd4a2519,0x11501014a251a,0x11b01064a251b,0x126010f4b251c,0x12c01134b251d,0x13201174b251e,0x138011c4b251f,0x13e01204b2520,0x14501264b2621,0x14b012a4b2622,0x151012e4b2623,0x15801334b2624,0x15e01374b2625,0x164013b4b2626,0x16a013f4b2627,0x16c01414b2727,0x17201454b2728,0x17801494b2729,0x17f014d4b272a,0x18501514b272b,0x182014e4a272b,0x18801524a272c,0x18f01554a272d,0x197015c4a282e,0x19d01604a282f,0x19c015d4a272f,0x19a015d49282f,0x1a10161492830,0x1a70164492831,0x1ab0165482832,0x1b10169482833,0x1b5016a472834,0x1b7016d472934,0x1be0171472935,0x1bb016e462935,0x1c10172462936,0x1c50173452937,0x1cc0176452938,0x1c90174442938,0x1cf0179432a39,0x1cd0175432939,0x1d3017a422a3a,0x1d00178412a3a,0x1d7017b412a3b,0x1d40179402a3b,0x1dc017d402a3c,0x1d8017a3f2a3c,0x1d7017b3e2b3c,0x1df017f3e2b3d,0x1db017d3d2b3d,0x1df017e3c2b3e,0x1dc017b3b2b3e,0x1d901793a2b3e,0x1dd017a392b3f,0x1d90179372c3f,0x1d50176362c3f,0x1d20174352c3f,0x1cf0171342c3f,0x1cb016e332c3f,0x1ce0172332d3f,0x1ca016f322d3f]
  | 105 => #[0x1c7016d312d3f,0x1c3016a302d3f,0x1bb0165302d3e,0x1b701622f2d3e,0x1b4015f2e2d3e,0x1ac015a2e2d3d,0x1aa015b2d2e3d,0x1a601572c2e3d,0x19a014f2b2e3c,0x18e01462a2e3b,0x18a0142292e3b,0x181013c292e3a,0x1830140292f3a,0x17a0139292f39,0x1760136282f39,0x16d012f282f38,0x1640129282f37,0x15f0125272f37,0x156011e272f36,0x14d0117272f35,0x14f011a273035,0x1450113273034,0x1370107263033,0x12d00ff263032,0x12300f7263031,0x11900ef263030,0x10e00e626302f,0x10400de26302e,0x10600e026312e,0xfb00d726312d,0xff00db27302d,0xf600d427312c,0xeb00cb27312b,0xe000c127312a,0xd400b7273129,0xc800ac273128,0xd000b4283128,0xc300a9283127,0xb7009e283126,0xa90092283125,0xa5008e293124,0xa70090293224,0x980084293223,0x890076293222,0x9400802a3222,0x8400722a3221,0x7300622a3220,0x6e005e2b321f,0x5a004b2b321e,0x5500472c321d,0x3a002d2c321c,0x3300282d321b,0x2d321a,0x600032d331a,0x100012e3319,0x2e3318,0x2f3317,0x303316,0x303315,0x313314,0x313313,0x323312,0x323311,0x34330e]
  | 106 => #[0x35340d,0x37340a,0x383408,0x3a3405,0x760075443505,0xe300dd4b360f,0xff00f74d3612,0x10a01014e3613,0x1240119503616,0x187016d573722,0x1a00181593725,0x1b901935b3728,0x1c8019e5c372a,0x1d101a55d372b,0x1d801ab5d382c,0x1e001af5e372d,0x1e101b15e382d,0x1e801b55e382e,0x1f101bb5f382f,0x1f701bf5f3830,0x20601c9603832,0x21601d2613834,0x21c01d5613835,0x22d01e0623937,0x23301e3623938,0x23a01e6623939,0x24b01ed61393c,0x25601f35f3a3e,0x21e01d0503b3b,0x1fe01bb4c3b38,0x1ea01ad4a3b36,0x1870162423b2c,0x146012d3f3c25,0x12e01193f3c22,0x51004e3c3c0d,0x42003f3c3c0c,0x4700453d3c0b,0x3700353d3c0a,0x3d3c08,0x3d3c07,0x3d3c06,0x3e3c02]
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
  k < 6826 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6816 : ∀ i : Fin 10, validPacked (6816+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 6826) : validPacked i := by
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
  have hh := validCert_6816 ⟨i-6816,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,36,896,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x180017001700160016001500140013001200110010000f000e000d000d000c,0x220022002100210020001f001f001e001d001d001c001c001b001a001a0019,0x2d002c002b002a002900280028002800270026002600250025002400240023,0x3900390038003700360035003500340033003200310030002f002f002f002e,0x42004100400040003f003f003f003e003e003d003d003d003c003b003a003a,0x4c004b004b004b004a00490049004800470047004600460045004400430043,0x530053005200510051005100510050004f004f004f004e004e004d004c004c,0x56005600560056005600560056005600550054005400540054005400530053,0x58005800570057005700570057005700570057005700570057005700570057,0x5c005b005b005a005a005a005a005a005a0059005800580058005800580058,0x61006200610060006000600060005f005f005f005f005e005d005d005d005c,0x6c006c006c006b006b006a0069006800680067006700660065006400640063,0x7600750075007400730072007100700070006f006f006e006e006e006d006d,0x7f007f007e007e007d007d007c007b007a0079007900780078007700770076,0x8a008900890088008800870087008600850084008300820082008100810080,0x980098009700960095009400940093009200910090008f008e008d008c008b,0xa500a400a300a200a200a100a100a0009f009e009e009d009c009b009a0099,0xb000af00ae00ae00ad00ac00ac00ab00aa00a900a900a900a800a700a700a6,0xbc00bb00ba00b900b900b800b700b700b600b500b500b400b300b200b100b0,0xc800c700c600c600c500c400c400c300c300c200c100c000bf00be00be00bd,0xd200d100d100d000d000cf00ce00cd00cc00cc00cb00cb00ca00c900c900c8,0xdb00db00da00da00d900d900d800d700d600d600d500d500d400d300d300d3,0xe600e600e500e400e400e300e200e100e100e000df00df00de00dd00dc00dc,0xed00ed00ec00ec00eb00eb00eb00ea00ea00e900e900e900e800e700e700e7,0xf500f500f500f400f300f300f200f200f100f100f100f000f000ef00ee00ee,0xfd00fd00fd00fc00fc00fb00fa00fa00f900f900f900f800f800f700f600f6,0x10301030103010301020102010201010101010000ff00ff00ff00fe00fe00fe,0x109010901090108010601070106010601050105010501050104010401040104,0x10e010e010d010d010d010d010c010c010c010c010b010b010b010b010b010a,0x1130114011301120112011201110111011001100110010f010f010f010f010e,0x11d011c011c011b011a011a011a011901190118011801170117011701160115,0x1270126012601250125012401240123012201220122012101200120011f011e,0x134013301320131013101300130012f012e012d012c012c012b012a01290128,0x142014201410140013f013e013e013d013c013b013a01390138013701360135,0x1510150014f014e014d014c014b014b014a0149014801470146014501440143,0x15d015d015c015b015a01590159015901580157015701560155015401530152,0x16c016b016a01690168016701660166016501640163016201610160015f015e,0x17a017901780177017601750175017401730172017101710170016f016e016d,0x186018501840183018201810180017f017f017e017d017d017c017b017b017a,0x19101900190018f018f018e018d018c018c018b018a01890189018801880187,0x19a019a01990198019801970197019601960195019401930193019201920192,0x1a101a101a001a001a0019f019f019f019e019e019e019d019d019c019b019b,0x1a901a901a801a801a701a701a701a601a501a501a501a501a401a401a301a2,0x1b101b001b001b001af01af01ae01ae01ad01ac01ac01ac01ab01ab01ab01aa,0x1b701b601b601b601b501b501b501b401b401b401b301b301b301b201b201b2,0x1bd01bd01bc01bb01bb01bb01ba01ba01b901b901b901b801b801b801b701b7,0x1c501c401c401c401c301c201c101c101c001c001c001bf01bf01bf01be01be,0x1d001cf01cf01ce01cd01cd01cc01cb01ca01ca01c901c801c801c701c601c6,0x1da01da01d901d801d701d701d601d501d501d401d401d401d301d301d201d1,0x1e301e301e201e201e101e101e001e001df01de01dd01dd01dc01dc01db01db,0x1ed01ed01ec01ec01eb01ea01ea01e901e901e801e701e601e501e501e501e4,0x1fa01fa01f901f801f701f601f501f401f301f301f201f201f101f001ef01ee,0x208020702060205020402040203020202020201020001ff01fe01fd01fc01fb,0x21502150214021302120212021102100210020f020e020d020c020b020a0209,0x222022102210220021f021f021e021d021c021b021a02190218021702170216,0x2310230022f022e022d022c022c022b022a0229022802270226022502240223,0x240023f023e023d023c023b023a023902380237023602350234023302320232,0x24c024b024a0249024802480247024702460246024502450244024302420241,0x256025502540254025302520252025102510250024f024e024e024d024d024c,0x262026102600260025f025f025e025e025d025c025c025b025a025902580257,0x26b026b026b026a026902690269026802660267026602650264026302630263,0x273027302730272027202710270026f026f026f026e026e026e026d026c026b,0x275027502750275027502750275027502750275027402740274027302730273,0x278027802780277027702770276027602760276027602760276027602750275,0x2810280027f027f027f027e027d027d027c027c027b027a0279027902790279,0x289028802880287028602850284028402840283028302830282028202820281,0x293029302930292029102900290028f028f028e028d028c028a028b028a0289,0x29e029d029d029c029c029b029b029a02990298029702960295029502940294,0x2a802a702a702a602a502a402a302a302a202a202a102a102a0029f029f029e,0x2b302b302b202b102b002af02af02ae02ad02ac02ac02ab02aa02a902a902a8,0x2c002bf02be02bd02bc02bb02ba02b902b902b802b802b702b602b502b502b4,0x2cf02ce02cd02cc02cb02ca02c902c802c702c602c502c502c402c302c202c1,0x2d902d802d802d702d602d502d502d402d402d302d202d202d102d002d002d0,0x2e702e602e602e502e402e302e202e102e002df02de02de02dd02dc02db02da,0x2f402f302f202f102f002ef02ee02ee02ed02ec02eb02ea02e902e902e802e8,0x30002ff02ff02ff02fe02fd02fc02fb02fb02fa02f902f802f702f602f502f5,0x30c030c030b030a030903080307030703060306030503040303030203010301,0x31603150314031403130313031203110311031003100310030f030e030d030d,0x323032203210320031f031f031e031e031d031c031c031b031a031903180317,0x32d032c032c032c032b032a0329032803280327032703260325032503240323,0x3330333033203320331033103310331033003300330032f032f032f032e032e,0x338033703370337033703370335033603360335033503340334033403340334,0x33e033d033c033c033c033c033c033b033b033b033a033a033a033a03390338,0x34503440344034403430341034203410340033f033f033f033e033e033e033e,0x34e034e034d034c034b034a034a034903480348034803470346034603450345,0x35a0359035903580357035603550354035403530352035103510350034f034f,0x366036503640363036303620362036103610360035f035e035d035c035c035b,0x372037103710370036f036e036d036c036c036b036b036a0369036803670367,0x380037f037e037d037c037c037b037a03790378037703760375037503740373,0x38f038e038d038c038b038a038a038903880387038603850384038303820381,0x39b039a039a0399039803970396039503940394039403930393039203910390,0x3a803a703a703a603a503a403a403a303a203a203a103a0039f039e039d039c,0x3b403b303b203b103b103b003af03ae03ad03ac03ac03ab03aa03aa03a903a9,0x3bf03be03be03bd03bc03bc03bb03ba03b903b803b803b703b703b603b503b5,0x3c903c803c803c803c703c603c603c603c503c403c303c203c103c003c003bf,0x3d103d103d003d003d003cf03cf03ce03ce03cd03cd03cd03cc03cb03ca03ca,0x3db03d903da03d903d803d703d703d703d603d503d403d403d403d303d203d2,0x3e303e203e203e103e103e103e003e003e003df03de03de03de03dd03dc03dc,0x3ea03e903e903e903e803e803e803e703e703e703e603e603e503e403e403e4,0x3f203f103f103f103f003f003f003ef03ef03ed03ee03ed03ec03eb03eb03ea,0x3f903f803f803f703f703f703f603f603f603f503f503f403f303f303f203f2,0x4020402040104000400040003ff03ff03fe03fd03fd03fd03fc03fa03fb03fa,0x40b040b040a0409040804080408040704070406040504050404040404030403,0x413041304120411041004100410040f040f040e040e040d040d040d040c040c,0x41d041d041c041b041a041a0419041804170417041604160415041504140414,0x428042704260425042404240423042304220421042104200420041f041f041e,0x43404330432043104300430042f042e042e042d042d042c042b042a04290428,0x43f043e043e043d043c043b043b043a04390439043804370437043604360435,0x44b044a044a044904480448044704460445044404430442044104410440043f,0x45704560455045404530452045204510450044f044f044e044e044d044c044c,0x4650464046404630463046204610460045f045e045d045c045b045a04590458,0x4730472047204710470046f046e046d046c046b046a04690468046704670466,0x47e047d047c047b047b047a047a047904790478047704770476047604750474,0x487048604850485048504840484048304830482048204810480047f047f047e,0x490048f048f048e048e048d048d048d048c048b048b048a048a048904880488,0x496049504950495049504940493049304930492049204920492049104910491,0x499049904990499049804980498049704970497049704970497049604960496,0x49e049e049e049d049d049d049d049d049b049b049c049b049b049a04990499,0x4a404a304a304a304a204a204a204a104a004a004a0049f049f049f049f049e,0x4aa04aa04aa04a904a904a804a804a804a704a704a704a604a604a604a504a4,0x4b304b204b104b104b004b004af04af04ae04ae04ae04ad04ad04ac04ac04ab,0x4bb04ba04ba04b904b804b804b804b704b704b604b604b604b504b504b404b3,0x4c604c504c504c404c304c204c104c004c004bf04bf04bf04be04be04bd04bc,0x4d204d104d104d004cf04ce04cd04cc04cb04ca04ca04c904c804c804c704c7,0x4dd04dc04dc04db04da04d904d804d804d704d604d604d504d404d404d304d3,0x4e904e804e804e704e604e504e504e404e304e304e204e104e004df04df04de,0x4f404f304f204f104f004f004ef04ee04ed04ed04ec04eb04eb04ea04e9]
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

def localPhase1 : Phase := ⟨182,37,896,64⟩
def refs1 : Array ℕ := #[0xc000b000a000a000800070007000604f50004000400030002000200010000,0x4fb04fa001704f904f900150014001404f80011001104f7000e000d000d04f6,0x504050405030503050205010501001e0500050004ff04ff04fe04fd04fd04fc,0x50e002d050d050d050c050b050a050a05090508050805070507050605060505,0x51805170516051605150036003605140034051305130512051105100510050f,0x430521052100410520051f051f051e051d051c051b051b051a05190519003b,0x4d052605260526004b05250525052505240524052400470523004505220522,0x54005300520052005200520051005105280528004f004f004f0527004d004d,0x57005700570057005700560056005600560059005900590054005400540054,0x58005800570057005700570057005700570057005700570057005700570057,0x5c005c005c005a005a005a005a005a005a0059005800580058005800580058,0x52b00620061052a052a0060006005290529005f005f005e005e005d005d005c,0x52f052f006c052e052e006a006a052d00680068006800660066052c00640063,0x535053405340074007400720072053300700532053205310531006e05300530,0x53d007f053c053c053b053b053a0539007b0538007905370537053605360535,0x5470546008905450088054405440543054205410540053f053f053e053e0080,0x54d0098009700970095054c0094054b054a00920549008f008f008d008d0548,0xa500a400a300a200a2055100a100a00550009e009e054f009c009c054e0099,0xb0055300ae00ae00ad00ac00ac00ab00aa00a900a900a900a800a700a70552,0x5590558055700b900b900b800b70556055500b500b500b4055400b100b100b0,0x562056105600560055f055e055e055d055d055c00c000c000bf055b055b055a,0x56c056b056b056a056a05690568056705660566056505650564056305630562,0x5760575057405740573057305720572057105710570056f056e056d056d056d,0x5800580057f057f057e057d057d057c057c057b057a057a0579057805770577,0x589058805870587058605850585058405840583058205820582058105810581,0x592059105910591059005900590058f058e058d058d058d058c058b058b058a,0x10100ff00ff00ff00fe059805980597059700fb00fb05960595059405930592,0x59d059c059c059c059c01040104059b059a0103059a05990599059901010101,0x5a405a405a405a305a205a105a005a005a0059f059f059f059e059d059d059d,0x5aa05aa05a905a905a905a905a805a805a805a705a605a605a605a605a605a5,0x5b005b105b005af05af05af05ae05ae05ad05ad05ad05ac05ac05ab05ab05aa,0x11c011c05ba05b905b805b805b805b705b605b505b505b405b405b405b305b2,0x12705c205c2012505c105c005c0012305bf05bf05bf05be05bd05bd05bc05bb,0x133013301320131013105c505c5012f012d012d012c05c4012b012a05c30127,0x14201420140014005c7013e013e013d013c013b013a01380138013705c60135,0x1510150014f014e014d05c8014b014b014a0149014801470146014501440143,0x15d015d015c015b015a01590159015901580157015701560155015401530152,0x16c016b016a01690168016701660166016501640163016201610160015f015e,0x5ca0179017801770176017501750173017305c9017101710170016f016e016d,0x185018505d105d0018205cf05ce017f05cd017e017d05cc017c05cb05cb017a,0x5d805d705d705d605d605d5018d05d405d4018a018a05d305d30188018805d2,0x5e005e005df05df05df05de05de05dd05dd05dc05db05da05da05d905d905d9,0x5e705e705e605e605e605e505e505e505e405e405e405e305e305e205e105e1,0x5f005ef05ee05ee05ed05ed05ed05ec05eb05eb05eb05eb05ea05e905e805e7,0x5f605f505f505f505f505f405f305f305f305f205f205f205f205f105f105f0,0x5fa05fa05fa05f905f901b701b701b701b601b605f805f705f705f705f605f6,0x601060106000600060005ff05ff01bc05fe05fe05fd05fd05fd05fc05fb05fb,0x60b060a06090609060906080607060606060606060506040604060306030602,0x612061106110611061006100610060f060f060e060d060d060d060c060c060b,0x61c061c061b061a061906190618061706170616061606160615061406130612,0x62606250624062406230623062206220621062106200620061f061e061d061d,0x6300630062f062f062e062d062d062c062c062b062a06290628062806280627,0x63d063d063c063b063a06390638063706360636063506350634063306320631,0x6430206020602050204064206410202020202010640063f063e01fc01fc01fb,0x21502150214021302120212064502100210020e020e020d020c0644020a0209,0x222064902210220021f021f0648021d0647021b021a02190218064602170216,0x64d0230064c022e064b022c022c022b022b022902280228022602250224064a,0x241023f023f023d0651023b023b023906500237064f0235064e023302330232,0x65a065906580249065702480656024706550246065402450653024306520241,0x25602550254025402530252025202510251065d024f065c024e065b065b065a,0x262026102600260025f025f025e025e025d025c025c025b025a025902580257,0x26b026b026b026a026902690269026802660267026602650264026302630263,0x273027302730272027202710270026f026f026f026e026e026e026d026c026b,0x275027502750275027502750275027502750275027402740274027302730273,0x27a02790279065f065f0277065e065e065e065e065e065e065e027602750275,0x6650664066306630663027f066206620662027d06610660027a027a027a027a,0x66c066c0289066b0287066a0669066806680667066706670666066606660665,0x678067706770676067506750291067406730673067206710670066f066e066d,0x6830682068206810680067f067e067d067d067c067c067b067b0296067a0679,0x68f068e068e068d068c068c068b068b068a0689068806870686068506850684,0x69802b302b3069706960695069506940693069302ad0692069106900690068f,0x2c002bf02bf069f02bc02bc069e069d02b9069c069c02b7069b069a069a0699,0x2cf02ce02cd02cc06a202ca02c902c802c702c706a102c502c402c302c306a0,0x2d902d802d802d702d602d502d502d402d402d302d202d202d102d002d002d0,0x6ac06ab06ab06aa06a902e302e202e102e106a806a706a706a606a506a406a3,0x6b806b706b606b506b406b406b306b306b206b106b006af06ae06ae06ad02e8,0x6c406c306c206c206c106c006bf06be06bd06bc06bc06bb06ba06ba06b906b9,0x6d006d006cf06cf06ce06cd06cc06cc06cb06cb06ca06c906c806c706c606c5,0x6da06d906d806d806d706d706d606d506d506d406d406d306d206d106d106d1,0x6e506e406e306e206e206e206e106e106e006df06df06de06dd06dc06db06da,0x6ec06eb06eb06eb032d06ea06e906e806e80329032906e706e606e6032606e5,0x335033506f006f006f006f006f0033206ef06ef06ee06ee06ee033006ed06ed,0x6f306f306f306f306f3033806f20338033806f106f106f106f106f103350335,0x6f806f706f606f606f606f606f606f506f506f506f506f506f5033b06f406f3,0x6fd06fc06fc06fc03410341034206fb06fa06f906f906f906f806f806f806f8,0x34e034e034d034c034b034a034a0349034803480348034603460346034506fd,0x35a0359035903580357035603550354035403530352035103510350034f034f,0x366036503640363036303620362036103610360035f035e035d035c035c035b,0x372037103710370036f036e036d036c036c036b036b036a0369036803670367,0x701037f037f037d0700037c06ff037a0379037806fe03760375037503740373,0x38f038e038d038c038b038a038a038903880387038603850385038303820381,0x39b039a039a0399039803970396039503940394039403930393039203910390,0x70503a703a7070403a503a4070303a303a2070203a103a0039f039e039d039c,0x70d070c070b03b1070a070903ae03ae07080707070703ab0706070603a903a9,0x7160715071507140713071303ba0712071107100710070f070f03b603b5070e,0x71f071e071e071e071d071c071c071c071b071a071907180718071707170716,0x727072707260726072607250725072407240723072307230722072107200720,0x7310730072f072e072e072d072c072c072b072b072a072a072a072907290728,0x738073707370737073707360735073507340734073307320732073207310731,0x73e03ee03ee03ee073d073d073c073c073c073b073a073a0739073907380738,0x7430742074207410741074103f203f203f203f1074003f003f0073f073e073e,0x74b074a07490748074807470747074707460746074607450745074407430743,0x7530752075107500750074f074f074f074e074e074e074d074c074c074a074b,0x75b075b075a0759075907580758075707570756075607550754075407540754,0x763076307620761076007600760075f075f075e075e075d075d075d075c075c,0x76c076c076b076a076907690768076807670767076607660765076507640764,0x77704270776077507740774042307730772077107710770076f076e076e076d,0x434077d077c0431077b077b042f077a077a042d042d0779042a042a07780777,0x783043e043e043d043c043b043b07820439078107800437077f04360436077e,0x44b0785044a044904480448044704460445044404430442044104410784043f,0x45704560455045404530452045207870450044f044f0786044e044d044c044c,0x4650464046404630463046204610460045f045e045d045c045b045a04590458,0x47304720472047104700788046e046d046c046b046a04690468046704670466,0x47e078b047c047b078a047a047a047904790789047704770476047604750474,0x48604860485078e078e04840484078d078d0482048204800480047f078c047e,0x48f0793048f07920792048c048c048c048c079107910790079004890488078f,0x799079807980798079807970796079607960795079507950795079407940794,0x79d079c079c079c079c079c079c079b079b079a079a079a079a079907990799,0x4a004a0049f049f049f049f049e049e049e049e079f049d049d079e079d079d,0x7a307a207a207a207a204a504a507a107a007a007a004a104a104a104a004a0,0x7ab07aa07aa07a907a907a907a807a807a707a607a607a607a507a507a407a3,0x7b407b307b207b207b107b107b007b007af07ae07ae07ad07ad07ad07ac07ab,0x7bd07bc07bc07bb07ba07ba07b907b807b807b707b707b707b607b607b507b4,0x7c707c607c507c507c407c307c307c207c207c107c107c007bf07bf07be07be,0x7d407d307d207d107d107d007cf07ce07cd07cc07cb07ca07c907c907c807c8,0x7df07de07de07dd07dc07dc07db07db07da07d907d907d807d707d607d507d5,0x4e904e804e804e707e304e504e504e407e204e304e204e104e107e107e107e0,0x4f404f304f204f104f007e507e404ee04ed04ed04ec04eb04eb04ea04e9]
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

def localPhase2 : Phase := ⟨146,73,960,64⟩
def refs2 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000207e60000,0x180017001700160016001500140013001200110010000f000e000d07e7000c,0x220022002100210020001f001f07e8001d001d001c001c001b001a001a0019,0x2c002c002b002a00290028002800280027002607ea002500250024002407e9,0x3900390037003700360035003500330033003100310030002f002f07eb002e,0x420040004007ef003f003f07ee003e07ed003d003d07ec003c003a003a003a,0x7f1004b004a004a004a00480048004800460046004607f00044004400420042,0x7f507f40051005000500050005007f3004e004e004e07f207f2004c004c07f1,0x7f707f707f707f707f707f707f707f707f707f607f60053005307f607f407f5,0x7f907f907f807f807f807f807f807f807f807f807f807f807f807f807f707f7,0x7fd07fd07fd07fc07fb07fb07fb07fb07fb07fa07fa07fa07f907fa07fa07f9,0x805080408040803080208020802080107ff080007ff07fe07fe07fe07fe07fd,0x80d080c080c080b080a08090809080808080808080808070807080608060806,0x8190818081708160815081408140813081308120812081108100810080f080e,0x82308230822082108200820081f081e081e081d081d081c081c081b081b081a,0x830082f082e082d082c082b082b082a08290828082808270827082608250824,0x83d083c083b083b083a08390839083808370836083508340834083308320831,0x8490849084808470847084608450844084308420842084108400840083f083e,0x854085308520852085108500850084f084e084d084d084d084c084b084b084a,0x86108600860085f085e085d085c085c085b085a085908580857085608550854,0x86c086b086a086a086908680868086708670866086508650864086308630862,0x876087508750874087408730872087108700870086f086f086e086d086d086c,0x881088108800880087f087f087e087d087c087c087b087a0879087808770877,0x88c088c088b088a088a08890888088708870886088508850884088308820882,0x896089508950894089208930892089108910890088f088f088f088e088e088d,0x8a008a0089f089e089d089d089c089c089b089a089a08990899089808970897,0x8a708a808a708a608a608a508a508a508a408a408a408a308a308a208a108a1,0x8ad08ad08ad08ac08ac08ac08ab08ab08ab08ab08aa08aa08aa08a908a908a7,0x8b308b308b308b208b108b108b108b108b008b008b008b008af08af08ae08ad,0x8b908b908b808b808b808b808b708b708b708b608b508b508b508b508b408b3,0x8bf08bf08bf08be08be08be08bd08bd08bc08bc08bc08bb08bb08bb08ba08b9,0x8c808c808c808c708c608c608c608c508c508c408c408c308c308c208c108c0,0x8d308d208d208d108d108d008d008cf08ce08cd08cd08cc08cb08cb08ca08c9,0x8e008df08de08dd08dc08db08db08da08d908d908d808d708d608d508d408d3,0x8ec08eb08ea08e908e808e708e708e608e508e508e408e308e308e208e208e1,0x8f808f808f708f608f508f408f308f308f208f108f108f008ef08ee08ee08ed,0x905090509040903090209010900090008ff08fe08fe08fd08fc08fb08fa08f9,0x9140913091209110910090f090e090e090d090c090b090a0909090809070906,0x9230922092109210920091f091e091d091c091b091a09190918091709160915,0x92f092f092e092e092d092c092c092b092a0929092809270926092509240923,0x93a093909390938093809370936093509340933093309320932093109310930,0x94309430942094209420941094109400940093f093e093d093d093c093c093b,0x94a094a09490949094909480948094809470947094709460946094509440944,0x9510951095109510950094f094e094e094d094d094d094d094c094b094b094a,0x958095709570956095609560956095509550954095309520952095209520951,0x960095f095e095d095d095d095d095c095c095c095b095b095b095a09590958,0x965096509650964096409640963096309620962096209610961096109600960,0x96e096d096d096c096c096b096a096a096a0969096809670967096709660966,0x979097809780977097609750974097309730972097109700970096f096e096e,0x984098409830982098109810980097f097f097e097d097d097c097b097b097a,0x98c098c098b098b098a098a0989098909880988098709870986098609850985,0x99709970996099609950994099409930993099209910990098f098e098e098d,0x9a209a209a109a109a0099f099f099e099d099d099c099c099b099a09990998,0x9af09ae09ae09ad09ac09ac09ab09aa09a909a809a709a609a509a409a409a3,0x9bc09bc09bb09ba09b909b909b809b709b709b609b509b409b309b209b109b0,0x9cb09ca09c909c809c709c709c609c509c409c309c209c109c009bf09be09bd,0x9da09d909d809d709d609d509d409d309d209d109d009d009cf09ce09cd09cc,0x9e909e809e709e609e509e409e309e209e109e009df09de09dd09dc09db09db,0x9f609f509f409f309f209f109f009f009ef09ef09ee09ee09ed09ec09eb09ea,0xa010a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09f909f809f709f709f6,0xa0c0a0b0a0b0a0b0a0a0a0a0a090a090a080a070a070a060a050a040a030a02,0xa150a160a150a140a130a130a130a120a110a110a100a0f0a0e0a0d0a0d0a0d,0xa1c0a1c0a1c0a1c0a1c0a1b0a1a0a190a190a190a180a180a180a170a170a15,0xa1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1e0a1e0a1d0a1c0a1c,0xa200a1d0a1d0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f,0xa260a250a240a240a240a240a230a230a230a220a220a210a210a200a200a20,0xa2f0a2f0a2e0a2d0a2d0a2c0a2c0a2b0a2b0a2a0a290a290a280a270a270a26,0x29302930a340292029002900a33028f028f028e028d0a32028b0a310a310a30,0xa380a37029d0a360a36029b029b0299029902970297029502950a3502940294,0xa430a420a420a410a400a3f0a3e0a3e0a3d0a3d0a3c0a3c0a3b0a3a0a390a38,0xa500a4f0a4f0a4e0a4d0a4c0a4b0a4a0a490a480a480a470a460a450a440a43,0xa5e0a5d0a5c0a5b0a5a0a590a580a570a570a560a550a540a530a520a520a51,0xa6b0a6a0a6a0a690a680a680a670a660a650a640a630a630a620a610a600a5f,0xa770a760a750a740a730a720a720a710a710a700a6f0a6e0a6d0a6c0a6c0a6c,0xa830a820a820a810a800a7f0a7e0a7d0a7d0a7c0a7b0a7b0a7a0a790a790a78,0xa8f0a8e0a8d0a8c0a8b0a8b0a8a0a8a0a890a880a880a870a860a860a850a84,0xa9c0a9b0a9b0a9a0a990a980a970a960a950a940a940a930a920a920a910a90,0xaaa0aaa0aa90aa80aa70aa60aa50aa40aa30aa30aa20aa10aa00a9f0a9e0a9d,0xab50ab40ab40ab30ab20ab20ab10ab00ab00aaf0aaf0aae0aad0aac0aab0aab,0xac20ac20ac10ac00abf0abf0abe0abd0abc0abb0abb0aba0ab90ab80ab70ab6,0xacc0acc0acb0acb0aca0ac90ac80ac70ac70ac60ac50ac40ac30ac30ac30ac2,0xad30ad30ad20ad20ad10ad10ad10ad10ad00ad00ad00acf0acf0acf0ace0acd,0xad80ad80ad80ad70ad70ad70ad60ad50ad50ad50ad50ad50ad40ad40ad40ad4,0xadf0ade0add0add0add0add0add0adc0ada0adc0adb0ada0ada0ad90ad90ad8,0xae50ae40ae40ae40ae30ae30ae20ae20ae10ae00ae00ae00adf0adf0adf0adf,0xaee0aee0aee0aed0aec0aeb0aeb0aea0ae90ae90ae80ae70ae70ae70ae60ae5,0xafa0af90af80af70af60af50af50af40af40af30af20af10af10af00aef0aef,0xb060b050b040b030b030b020b010b000b000aff0aff0afe0afd0afc0afc0afb,0xb130b120b120b110b100b0f0b0e0b0d0b0d0b0c0b0b0b0a0b090b080b070b07,0xb210b200b1f0b1e0b1d0b1d0b1c0b1b0b1a0b190b180b170b160b160b150b14,0xb2f0b2e0b2e0b2d0b2c0b2b0b2a0b290b280b280b270b260b250b240b230b22,0xb3c0b3b0b3b0b3a0b390b380b370b360b350b350b340b330b330b320b310b30,0xb4b0b4a0b490b480b470b460b460b450b440b430b420b410b400b3f0b3e0b3d,0xb560b550b540b530b530b520b510b510b500b4f0b4f0b4e0b4d0b4d0b4c0b4c,0xb610b600b600b5f0b5e0b5d0b5c0b5c0b5b0b5a0b5a0b590b590b580b570b57,0xb6a0b690b690b690b680b670b670b670b660b650b640b630b630b620b620b61,0xb740b740b730b730b730b720b710b700b700b6e0b6f0b6e0b6d0b6c0b6c0b6b,0xb7f0b7e0b7e0b7d0b7d0b7c0b7c0b7b0b7a0b7a0b790b780b780b770b760b75,0xb880b870b860b860b850b850b840b840b830b830b820b810b810b810b800b7f,0xb8f0b8f0b8e0b8d0b8c0b8c0b8c0b8b0b8b0b8a0b8a0b8a0b890b890b890b88,0xb960b960b950b940b940b940b930b930b920b920b920b910b910b910b910b90,0xb9d0b9d0b9c0b9b0b9b0b9a0b9a0b9a0b990b990b990b980b980b980b970b97,0xba40ba40ba30ba20ba10ba10ba10ba10ba00ba00ba00b9f0b9e0b9e0b9e0b9d,0xbab0bab0baa0ba90ba90ba90ba90ba80ba80ba70ba70ba60ba50ba50ba50ba5,0xbb40bb30bb30bb20bb10bb10bb10bb00bb00baf0baf0bae0bae0bae0bad0bac,0xbbf0bbe0bbe0bbd0bbc0bbc0bbb0bbb0bba0bba0bb90bb90bb80bb70bb60bb5,0xbcc0bcb0bcb0bca0bc90bc80bc70bc70bc60bc50bc40bc30bc30bc20bc10bc0,0xbd80bd70bd70bd60bd50bd50bd40bd30bd30bd20bd10bd00bcf0bce0bcd0bcc,0xbe70be60be60be50be40be30be20be10be00bdf0bde0bdd0bdc0bdb0bda0bd9,0xbf60bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0bea0bea0be90be8,0xc020c010c000bff0bfe0bfd0bfd0bfc0bfb0bfa0bfa0bf90bf90bf80bf70bf7,0xc0f0c0e0c0e0c0d0c0c0c0b0c0a0c0a0c090c080c070c060c050c050c040c03,0xc1c0c1b0c1a0c190c180c170c160c150c140c130c130c120c120c110c110c10,0xc280c270c260c250c250c240c240c230c220c210c200c200c1f0c1e0c1d0c1d,0xc320c320c310c310c310c300c300c2f0c2e0c2d0c2c0c2b0c2a0c290c290c28,0xc3a0c390c390c380c380c370c370c370c370c360c350c340c340c330c330c33,0xc420c410c410c400c400c3f0c3f0c3e0c3e0c3d0c3d0c3d0c3d0c3b0c3c0c3b,0xc470c460c460c460c450c450c450c440c440c440c440c440c440c430c430c43,0xc4b0c4b0c4b0c4b0c4a0c4a0c4a0c4a0c490c490c490c490c490c490c480c47,0xc510c510c510c500c500c4f0c4f0c4e0c4d0c4d0c4d0c4d0c4c0c4c0c4c0c4b,0xc5b0c5a0c5a0c590c580c580c570c560c550c540c540c540c530c530c520c51,0xc640c630c620c620c610c610c610c600c5f0c5e0c5e0c5d0c5c0c5c0c5c0c5b,0xc6c0c6b0c6b0c6a0c690c690c690c680c680c670c660c660c650c650c650c64,0xc790c780c770c760c750c740c740c730c720c710c710c700c6f0c6f0c6e0c6d,0xc840c830c820c810c810c800c800c7f0c7e0c7e0c7e0c7d0c7c0c7c0c7b0c7a,0xc8e0c8d0c8d0c8c0c8b0c8b0c8a0c8a0c890c880c880c870c860c860c850c85,0xc990c980c980c970c960c950c950c940c930c930c920c910c910c900c900c8f,0x4f204f204f10ca10ca00c9f0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c99]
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

def localPhase3 : Phase := ⟨219,37,896,64⟩
def refs3 : Array ℕ := #[0x4f6000b000a000a0ca300070007000604f50ca2000400030002000200010000,0xcaa04fa04fa0ca904f90ca80ca70ca704f80ca60ca604f70ca50ca4000d04f6,0xcb10cb10cb00cb005020caf0caf0cae0cad05000cac0cac04fe0cab0cab04fc,0xcba050e0cb90cb90cb80cb7050b050b0cb60cb50cb50cb40cb40cb30cb30cb2,0xcc205180cc10cc10cc00cc005150cbf0cbf0cbe0cbe0cbd0cbc051105110cbb,0x5220cc80cc805210cc7052005200cc6051e0cc5051c051c0cc40cc30cc30519,0x5270ccd0ccd0ccd05260ccc0ccc0ccc0ccb0ccb052405240cca05230cc90cc9,0x5400540ccf0ccf0ccf0052005200520cce0528052805280528052705270527,0x57005700570057005700570057005700570059005900590059005900590059,0x580058005700570057005700570cd00057005700570cd00057005700570057,0x5c005c005c005a005a005a005a005a005a0059005900580058005800580058,0x52b0cd1052b052a052a052a052a0529052905290529005e005e005e005e005c,0xcd50cd5052f0cd4052e0cd30cd3052d052d052d00680cd20066052c052c0063,0xcdc0cdb0cdb0cda0cda0cd90cd9053305330cd805320cd7053105310cd60530,0xce4053d0ce3053c0ce20ce20ce10ce005390cdf05380cde05370cdd05360cdc,0xceb05460546054505450cea05440ce905420ce805400ce7053f0ce60ce60ce5,0x54d054d0cef00970cee054c054c054b054a054a05490ced008f0cec0cec0548,0xa500a400a300a200a20551055100a005500cf2009e054f0cf1009c054e0cf0,0xcf5055300ae00ae0cf400ac00ac00ab0cf300a900a900a900a800a700a70552,0xcfc0cfb0cfa0cf90cf90cf80556055605550cf70cf70cf6055400b100b10cf5,0xd050d040d030d030d020d010d010d000d000cff0cfe0cfe0cfd055b055b055a,0xd100d0f0d0f0d0e0d0e0d0d0d0c0d0b0d0a0d0a0d090d090d080d070d060d05,0xd190d190d180d180d170d170d160d160d150d150d140d140d130d120d110d11,0xd240d230d220d220d210d200d200d1f0d1f0d1e0d1d0d1d0d1c0d1b0d1a0d1a,0xd2f0d2f0d2e0d2d0d2c0d2c0d2b0d2a0d290d280d280d270d270d260d250d25,0xd350d350d3505930d340d330d330d330d320d320d320d310d310d300d300d30,0x59a059a0599059905990d3a0d3a0d3a0d390d3905980d380d380d370d360d36,0xd3d0d3d059e059e059e059d059d0d3c0d3c059c0d3b0d3b059b059b059b059a,0xd430d430d430d420d410d400d3f0d3f0d3f0d3f05a205a20d3e0d3e0d3d0d3d,0xd480d480d470d470d470d470d460d460d460d460d450d450d450d450d440d43,0xd4d0d4e0d4d0d4c0d4c0d4c0d4b0d4b0d4a0d4a0d4a0d490d490d490d490d48,0x5ba05ba05ba0d550d540d540d5405b60d530d520d520d510d510d510d500d4f,0xd5d05c205c205c105c105c00d5c0d5b05bf0d5a0d5a0d5905bd0d580d570d56,0x13301330d6201310d6105c505c50d60012d012d05c405c40d5f0d5e05c30d5d,0x14201420140014005c7013e013e013d013b013b013a013801380d6405c60d63,0x1510150014f014e014d014c014b014b014a0149014801470146014501440143,0x15d015d015c015b015a01590159015901580157015701560155015401530152,0x16c016b016a01690168016701660166016501640163016201610160015f015e,0x5ca0d67017701770d66017501750173017305c901710d650170016e016e016d,0xd6c0d6c05d10d6b0d6a05cf05ce05cd05cd0d6905cc05cc0d6805cb05cb05ca,0xd760d750d750d740d740d730d720d710d710d700d700d6f0d6f0d6e0d6e0d6d,0xd7e0d7e0d7d0d7d0d7d0d7c0d7c0d7b0d7b0d7a0d790d780d780d770d770d77,0xd870d870d860d860d860d840d850d840d830d820d820d810d810d800d7f0d7f,0xd8d0d8d0d8c0d8c0d8b0d8b0d8b0d8b0d8a0d8a0d8a0d8a0d890d890d880d87,0x5f80d930d920d920d920d920d910d910d910d900d8f0d8f0d8f0d8f0d8e0d8d,0xd970d960d960d9605fb05fb05fb05fa05fa05fa0d950d950d950d940d940d94,0xd9f0d9e0d9d0d9d0d9c0d9c0d9b0d9b0d9a0d990d990d990d980d980d970d97,0xda80da70da70da70da60da50da40da40da40da30da30da20da10da10da00da0,0xdb20db10db00db00daf0dae0dae0dad0dac0dac0dab0daa0daa0da90da80da8,0xdbc0dbc0dbb0dba0db90db90db80db70db70db60db50db50db40db40db30db2,0xdc50dc50dc40dc40dc30dc30dc20dc20dc10dc10dc00dc00dbf0dbe0dbd0dbd,0xdd00dd00dcf0dcf0dce0dcd0dcd0dcc0dcc0dcb0dca0dc90dc80dc70dc70dc6,0x63d063d063c0ddb0dda0dd90dd80dd70dd60dd60dd50dd50dd40dd30dd20dd1,0x643020602060de10642064206410de00de00ddf0640063f0dde0ddd0ddd0ddc,0x21502150214021302120212064502100210020e020e020d0de30644020a0de2,0x2220649064902200de4021f0648021d0647021b021a021a0218064602170216,0x64d0deb064c0dea064b0de9022c0de8022b0de70228022802260de60de5064a,0x2410df20df20df106510df00df00def06500dee064f0ded064e0dec02330233,0x65a0df606580df50657065706560656065506550654065406530df406520df3,0x25602550254025402530252025202510251065d024f065c024e065b065b065a,0x262026102600260025f025f025e025e025d025c025c025b025a025902580257,0x26b026b026b026a026902690269026802660267026602650264026302630263,0x273027302730272027202710270026f026f026f026e026e026e026d026c026b,0xdf70df70df70df7027502750275027502750275027402740274027302730273,0x660027a027a0df90df90df90df80df80df80df80df80df80df8065e0df70df7,0xe000dff0dfe0dfe0dfd0dfd0dfc0dfc0dfc0dfc0dfb0dfa0dfa066006600660,0xe08066d066d0e070e070e060e050e0506690e040e040e030e020e010e010e00,0xe120e110e110e100e0f0e0e0e0e0e0d0e0d06740e0c0e0b0e0a0e0906700e08,0xe1d0e1c0e1c0e1b0e1b0e1a0e1a0e190e180e170e160e150e140e140e130e13,0xe2a0e290e280e270e260e250e240e230e22068a0e210e210e200e1f0e1e0e1d,0xe34069806980e330e320e310e310e300e2f0e2f06930e2e0e2d0e2c0e2c0e2b,0xe3d0e3c02bf069f0e3b0e3b0e3a069d069d0e390e390e380e370e36069a0e35,0x2cf02ce02cd02cc06a20e400e3f02c802c702c706a106a10e3e02c302c306a0,0xe450e440e440e430e420e410e4102d402d402d302d202d202d102d002d002d0,0xe4c0e4b0e4b0e4a06a90e490e480e470e470e4606a706a706a606a506a406a3,0xe580e570e560e550e540e540e530e530e520e510e500e4f0e4e0e4e0e4d06ad,0xe640e630e6306c30e620e610e600e5f0e5f0e5e0e5d0e5c0e5b0e5b0e5a0e59,0xe700e700e6f0e6f0e6e0e6e0e6d0e6c0e6b0e6a0e690e680e670e660e650e65,0xe7c0e7b0e7a0e7a0e790e790e780e770e760e750e750e740e730e720e720e71,0xe870e860e850e840e840e840e830e830e820e810e800e800e7f0e7e0e7d0e7c,0xe8d0e8d0e8d06ec06ec0e8c0e8b0e8a0e8a0e890e890e880e880e8806e70e87,0x6f206f10e920e920e920e920e910e910e900e900e8f0e8f0e8f06ef0e8e0e8e,0xe940e940e940e940e940e940e9306f306f30e930e9306f206f206f206f206f2,0xe990e980e970e970e970e970e970e960e960e960e960e960e960e960e950e94,0x6fd06fc06fc06fc06fb06fb0e9b06fb06fa0e9a0e9a0e9a0e990e990e990e99,0x34e034e034d034c034b034a034a0349034803480348034603460346034506fd,0x35a0359035903580357035603550354035403530352035103510350034f034f,0x366036503640363036303620362036103610360035f035e035d035c035c035b,0x373037103710370036f036e036d036c036c036b036b036a0369036803670367,0x701037f037f037d0700037c06ff037a037a037806fe03760e9d03750e9c0373,0x38f038e038d038c038b038a038a038903880387038603850385038303820381,0x39b039a039a0399039803970396039503940394039403930393039203910390,0x7050e9e0e9e070403a50703070303a30702070203a1039f039f039e039c039c,0xea70ea60ea5070a070a0ea40ea30ea307080ea20ea20ea107060ea00e9f0e9f,0xeb20eb10eb00eaf0eae0eae0ead0ead0eac0eab0eab0eaa0eaa0ea9070e0ea8,0xebc0ebb0ebb0ebb0eba0eb90eb80eb80eb70eb60eb50eb40eb40eb30eb30eb2,0xec60ec60ec50ec50ec50ec40ec30ec20ec20ec10ec00ec00ebf0ebe0ebd0ebd,0xed10ed00ecf0ece0ece0ecd0ecd0ecc0ecb0ecb0eca0ec90ec90ec80ec80ec7,0xed80ed70ed70ed60ed60ed60ed50ed50ed50ed50ed40ed40ed40ed30ed20ed2,0x7400740073f073f0ede0ede0edd0edd0edc0edc0edb0eda0ed90ed90ed80ed8,0xee20ee20ee10ee10ee10ee107430743074207420ee0074107410ee00edf0edf,0xee90ee80ee80ee70ee70ee70ee70ee60ee60ee607480ee50ee50ee40ee30ee2,0xef10ef10ef00eef0eef0eef0eee0eee0eed0eed0eec0eec0eeb0eeb0eea0ee9,0xef80ef80ef70ef60ef60ef60ef50ef40ef40ef30ef30ef30ef20ef20ef20ef2,0xf000f000eff0efe0efd0efd0efd0efc0efc0efb0efb0efa0efa0efa0ef90ef9,0xf0b0f0a0f090f080f070f070f060f060f050f040f030f030f020f020f010f01,0xf150f1407760f130f120f1207730f110f100f0f0f0f076f0f0e0f0d0f0d0f0c,0xf1b077d077c0f1a077b0f190f18077a077a0f170f1707790f160f1607780f15,0x783043e0f1e043d0f1d043b043b07820439078107800437077f0f1c0f1c077e,0x44b0785044a044904480448044704460445044404430442044104410784043f,0x45704560455045504530452045207870450044f044f0786044e044d044c044c,0x4650464046404630463046204610460045f045e045d0f1f045b045a04590459,0x4730472047204710470046f046e046d046c046b046a04690469046704670466,0xf21078b047c047b078a047a0f20047904790789047704770476047604750474,0xf240f24078e078e078e0f230f23078d078d0f220f2204800480078c078c047e,0x7930f2a07930f290f290f280f280f280f280f2707910f260f260f25078f078f,0xf300f2f0f2f0f2f0f2f0f2e0f2d0f2d0f2d0f2c0f2c0f2c0f2c0f2b0f2b0f2b,0xf330f330f330f330f330f33079d0f320f320f320f320f320f320f310f300f30,0x7a007a004a104a104a104a104a004a004a004a00f35049f049f0f350f340f33,0xf390f380f370f370f3707a407a40f360f360f360f3607a107a107a107a007a0,0xf400f400f3f0f3e0f3e0f3e0f3d0f3d0f3c0f3c0f3b0f3b07a707a70f3a0f39,0xf4a0f490f480f480f470f470f470f460f450f450f440f430f420f420f410f40,0xf530f520f520f510f500f500f500f4f0f4f0f4e0f4d0f4d0f4c0f4c0f4b0f4a,0xf5d0f5c0f5c0f5c0f5b0f5a0f5a0f590f580f570f570f560f550f550f540f54,0xf6a0f690f690f680f670f660f650f640f630f620f620f610f600f5f0f5e0f5e,0xf740f730f730f720f710f710f700f700f6f0f6e0f6e0f6d0f6c0f6c0f6b0f6b,0xf7d0f7c0f7c0f7b07e30f7a0f7a0f7907e207e20f780f770f770f760f760f75,0x4f404f304f204f107e507e507e404ee04ed04ed04ec0f7f0f7f0f7e0f7d]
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

def localPhase4 : Phase := ⟨256,37,896,32⟩
def refs4 : Array ℕ := #[0xf8c0f8b0f8a0f890f880f870f870f860f850f840f840f830f820f820f810f80,0xf960f950f950f940f940f930f920f920f910f900f900f8f0f8e0f8d0f8d0f8c,0xfa30fa20fa10fa10fa00f9f0f9f0f9e0f9d0f9c0f9b0f9b0f9a0f990f980f97,0xfae0fae0fad0fad0fac0fab0faa0fa90fa80fa70fa70fa60fa60fa50fa50fa4,0xfb70fb70fb60fb60fb50fb50fb50fb40fb40fb30fb30fb20fb10fb00fb00faf,0xfc30fc20fc20fc10fc00fbf0fbf0fbe0fbd0fbc0fbc0fbb0fba0fb90fb90fb8,0xfcd0fcc0fcc0fcc0fcb0fca0fca0fc90fc80fc80fc70fc70fc60fc50fc40fc4,0xfd20fd20fd10fd00fd00fd00fd00fd00fcf0fce0fce0fce0fce0fcd0fcd0fcd,0xfd50fd40fd40fd40fd40fd40fd40fd40fd40fd30fd30fd30fd30fd20fd20fd2,0xfd30fd30fd40fd40fd40fd40fd40fd40fd50fd40fd40fd50fd50fd50fd40fd5,0xfcf0fd80fd80fd00fd00fd70fd70fd10fd10fd60fd20fd20fd30fd30fd30fd3,0xfe00fe00fdf0fde0fde0fdd0fdd0fdc0fdb0fdb0fdb0fda0fd90fd90fd90fce,0xfeb0fea0fea0fe90fe80fe70fe70fe60fe60fe50fe50fe40fe30fe20fe20fe1,0xff60ff50ff50ff40ff40ff30ff30ff20ff20ff10ff00fef0fee0fee0fed0fec,0xfa710031002100110000fff0ffe0ffd0ffd0ffc0ffb0ffa0ff90ff80ff80ff7,0x100f100e100e100d100d100c100c100b100a1009100810071006100510051004,0xca6101c101b101b101a10191019101810171016101510141013101210111010,0xca2102404f500061023102210220ca3102110201020101f0ca40ca4101e101d,0x10291028102704ee07e407e507e5102604f304f404f404f40001102510250003,0x10341033103210311030102f102e102e102d102c102c102b102a0f7f0f7f1029,0x103f103e103d103d103c103b103b103a103a1039103810381037103610361035,0x104a10491048104710471046104610451044104310421042104110401040103f,0x105610551054105410531052105110511050104f104e104e104d104c104c104b,0x1061106110601060105f105e105d105c105c105b105b105a1059105810571057,0x106b106a106a1069106810681067106610661065106510651064106310631062,0x10751074107410741073107310731072107110701070106f106e106d106c106c,0x107c107c107c107b107b107a1079107910791078107810771077107610751075,0x108210811080108010801080107f107f107f107e107e107e107e107d107d107d,0x1087108710871087108610851085108510851085108410841083108310811082,0x108e108e108d108d108d108d108c108c108c108c108b108a108a108910881087,0x10941094109410931093109310921092109110911090108f108f108f108f108e,0x109d109d109d109c109b109b109a109910981097109710961096109610951095,0x10a810a710a710a610a510a410a310a210a110a110a110a0109f109f109f109e,0x10b510b410b310b210b110b010af10ae10ad10ac10ab10ab10aa10a910a910a8,0x10c110c110c010bf10be10bd10bc10bb10ba10ba10b910b810b810b710b710b6,0x10d010cf10ce10cd10cc10cb10ca10ca10c910c810c710c610c510c410c310c2,0x10dc10dc10db10da10d910d810d710d710d610d510d510d410d310d210d210d1,0x10e910e810e810e710e710e610e510e510e410e310e210e110e010df10de10dd,0x10f810f710f610f510f410f310f210f110f010ef10ee10ed10ec10eb10eb10ea,0x110311031102110211011100110010ff10ff10fe10fd10fc10fb10fa10fa10f9,0x110d110c110c110b110b110a110a110911091108110711061106110511051104,0x11161116111511151115111411141113111311121112111111111110110f110e,0x111e111e111d111d111d111c111b111b111a111a111a11191119111811171117,0x11261126112611251123112411231123112211211121112111201120111f111e,0x112e112d112d112d112d112c112c112b112a1129112811271127112711271126,0x11341134113411331133113311321132113211311130112f112f112f112e112e,0x113b113b113a1139113911381138113811371137113711361136113611351135,0x114311421141114111411140113f113f113e113e113e113d113d113c113c113c,0x114d114c114c114b114a114a1149114811481147114611461145114411441143,0x115611561155115411531153115311521152115111511150114f114f114e114d,0x115f115f115e115d115c115c115b115b115a115a115911591158115811571157,0x1169116911681168116711661166116511651164116311621161116111611160,0x11761176117511741173117211711170116f116f116e116e116d116c116b116a,0x11841183118211811180117f117e117d117d117c117b117a1179117811781177,0x119111911190118f118e118e118d118c118b118a118a11891188118711861185,0x119f119e119e119d119c119b119a119911981197119611961195119411931192,0x11ad11ac11ab11aa11a911a811a811a711a711a611a511a411a311a211a111a0,0x11ba11b911b911b811b711b611b511b411b311b211b211b111b011af11af11ae,0x11c811c711c611c511c411c411c311c211c111c011bf11be11bd11bc11bb11ba,0x11d411d311d211d211d111d011cf11ce11ce11cd11cc11cb11ca11c911c911c8,0x11e011df11de11de11dd11dd11dc11dc11db11da11da11d911d811d711d611d5,0x11e911e911e911e811e711e711e611e511e411e411e411e311e211e111e111e1,0x11f011f011ef11ef11ef11ee11ee11ed11ed11ed11ec11ec11ec11eb11ea11e9,0x11f311f311f311f311f211f211f211f111f111f211f111f111f111f011f011f0,0x11f811f811f711f611f611f611f611f511f511f511f511f511f511f411f311f3,0x120011ff11fe11fe11fe11fd11fc11fc11fb11fb11fa11f911f911f911f911f8,0x120b120b120a1209120912081207120612061205120412041203120212011200,0x12171216121512141213121312131212121212111210120f120e120d120d120c,0x12241223122212211220121f121e121d121d121c121c121b121b121a12191218,0xe2b122e122e122d122c0e26122b122b122a122a122912281227122612251224,0x12380e340e34123712361235123512341233123312331232123112301230122f,0xe3d0e3c0e3c1240123f0e3b0e3a123e123e123d0e39123c123b123a0e361239,0x2cf02ce02cd02cc06a20e400e3f12441243124306a106a10e3e124212421241,0xe450e440e440e430e420e410e4112461246124502cf02cf02d002d002d002d0,0x1250124f124f0e4a124e124d124c124b0e470e46124a124a12491248124706a3,0x125d125c125b125a125912591258125712561255125412531252125212510e4d,0x1269126812681267126612651264126312631262126212611260125f125e125e,0x12751274127312721271127112701270126f126f126e126d126c126b126a126a,0x1280127f127f0e7b127e127e127d127c127b127a127a12791278127712771276,0x128a128a12891288128812871286128512851284128312831282128212811280,0x12911291129112901290128f128f128f0e8c0e8c128e128d128d128c128c128b,0xe930e93129606f206f2129512950e921294129412940e900e900e9012931292,0x12981298129812981298129812980e940e940e941297129712970e930e930e93,0x129d129c129b129c129c129b129b129a129a129a129a129a129a129a12991298,0x6fd06fc06fc06fc06fb06fb06fb06fb06fa129e0e9a0e9a0e990e99129d129d,0x34e034e034d034c034b034a034a0349034803480348034603460346034506fd,0x35a035903590358035703560355129f129f03530352035103510350034f034f,0x3660365036403630363036203620361036103600360035e035d12a0035c035b,0x3730371037112a1036f036e036d036c036c036b036b036a0369036803670367,0x12a812a7037f12a60700037c06ff12a5037a037806fe12a412a303750e9c12a2,0x38f038e038e12af12ae12ad038a12ac03880388038612ab038512aa038312a9,0x12b4039a039a12b30398039712b212b112b012b0039403930393039203910390,0x12bb12ba0e9e070412b90703070312b80702070212b712b612b612b5039c039c,0x12c212c112c112c012c012bf12be12be12bd0ea20ea20ea10ea00ea012bc12bc,0x12cb12ca12ca12c912c812c812c712c712c612c512c412c312c30ea90ea80ea8,0x12d612d512d412d312d212d112d112d112d012cf12cf12ce12ce12cd12cc12cb,0x12e012e012df12df12de12dd12dc12db12db12da12da12d912d812d712d712d7,0x12ea12e912e912e912e812e612e712e612e512e412e312e312e212e112e112e1,0x12f412f312f312f212f212f112f012f012ef12ef12ee12ed12ed12ec12eb12ea,0x74207420ee00ee012f812f812f812f712f712f70ede0ede12f612f612f512f4,0x12fa0ee512f90ee50ee40ee30ee30ee20ee20ee20ee10ee10743074307430742,0x12ff12ff12ff12fe12fe12fe12fd12fd12fc12fc12fc12fb12fb12fb12fb12fa,0x13071307130713061306130613051304130313021302130113001300130012ff,0x130e130e130e130d130d130d130d130c130c130b130a130a1309130913081308,0x13181317131713161315131413141313131313121311131013101310130f130f,0xf0a13221322132113201320131f131f131e131e131d131c131b131a13191319,0x132f132e132e132d132c132c132b132a13291328132713261325132413241323,0xf1b077d133a1339133813381337133613361335133413331332133113300f15,0x7831343134213411340133f133e133d133c133c0780133b133b0f1c0f1c077e,0x134d134c134b134a13491349134813471346134504430442044104411344043f,0x135613551354135413531352135213511350134f044f0786044e044d134e134e,0x135c135b135b135a135a135904610460045f045e045e0f1f045b135813571357,0x13641363047213621362046f046f046d046c13611360135f135f135e135e135d,0x136e078b136d078a078a136c136c136b136a1369136813671366136613651365,0x1377137613751375137513741373137213721371137113701370136f078c136e,0x137e137d137d137c137c137b137b137b137b137a0f270f261379137813781378,0x1387138613851384138413831383138213821381138113811381137f1380137f,0x138b138b138b138a138a138a138a138913891389138913881388138713871387,0x138e138e138e138d138d138d138c138c138c138c04a104a104a104a104a2138b,0x139413931393139213920f390f391391139013901390138f138f138f138f138e,0x139d139d139c139b139a139a139a139913981398139713971396139613951394,0x13a613a513a413a413a313a313a313a213a113a113a0139f139e139e139e139d,0x13af13ae13ae13ad13ac13ac13ac13ab13ab13aa13a913a913a813a813a713a6,0x13b913b813b813b713b613b513b513b413b413b313b313b213b113b113b013b0,0x13c313c213c213c113c113c013c013bf13be13be13be13bd13bc13bc13bb13ba,0x13cd13cc13cc13cb13ca13ca13c913c913c813c713c713c613c513c513c413c4,0x13d813d713d713d613d513d413d413d313d213d213d113d013d013cf13cf13ce,0xf800f8013e113e113e013df13df13de13dd13dc13dc13db13da13da13d913d8]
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

def localPhase5 : Phase := ⟨256,37,928,32⟩
def refs5 : Array ℕ := #[0x13e20f8b0f8a0f890f880f870f870f860f850f840f840f830f820f820f810f80,0x13ea13e913e913e813e813e70f9213e613e50f900f9013e413e30f8d0f8d13e2,0xfa30fa313f513f513f413f313f313f213f113f013ef13ef13ee13ed13ec13eb,0xfae0fae0fad0fad0fac0fab0fa90fa90fa813f713f70fa60fa613f613f60fa4,0xfb70fb70fb60fb60fb50fb50fb50fb40fb40fb30fb30fb20fb10fb00fb00faf,0xfc30fc20fc20fc10fc00fbf0fbf0fbe0fbd0fbc0fbc0fbb0fba0fb90fb90fb8,0xfcd0fcc0fcc0fcc0fcb0fca0fca0fc90fc80fc80fc70fc70fc60fc50fc40fc4,0xfd20fd20fd10fd00fd00fd00fd00fd00fcf0fce0fce0fce0fce0fcd0fcd0fcd,0xfd513f913f90fd40fd413f913f90fd40fd413f80fd30fd30fd30fd20fd20fd2,0x13f813f813f913f913f913f913f913f913fa13f913f913fa13fa13fa13f90fd5,0xfd80fd80fd80fd70fd70fd70fd713fb13fb0fd60fd60fd613f813f813f813f8,0xfe00fe00fdf0fde0fde0fdd0fdd0fdc0fdb0fdb0fdb0fda0fd90fd90fd913fc,0xfeb13fd0fea0fe90fe80fe70fe70fe60fe60fe50fe50fe40fe30fe20fe20fe1,0x140614051405140414041403140314021402140114000fef0fee13ff13fe0fec,0x14131003141214111410140f140e140d140d140c140b140a1409140814081407,0x100f1417100e100d100d100c100c100b100a1009100814161415100510051414,0x1424142314221422142114201420141f141e141d141c141b141a141914181010,0x102400a5142f142e142d142c142c142b142a1429142914281427142714261425,0x143b143a14391438143714361436143514341433143314331432143114311430,0x14450cfa1033144414431442144114411440143f143f143e143d143c143c143b,0x1450144f144e144e144d144c144c144b144b144a144914491448144714471446,0x145c145b145a1459145914581457145614551454145314531452145114511450,0x1467146614651465146414631462146214611460145f145f145e145d145d145d,0x1471147114701470146f146e146e146d146d146c146c146b146a146914681468,0x147b147a147a1479147814781477147614761475147514751474147314731472,0x148514841483148314821482148214811480147f147f147f147e147d147c147c,0x148d148d148d148c148c148b148a148a148a1489148914881488148714861485,0x14931493149214921492149214911491149114901490148f148f0d3c148e148e,0x1498149814981498149714961496149614961496149514951494149414931493,0x149d149d149c149c149c149c149b149b149b149b149a149a149a149914991498,0x14a214a214a214a114a114a114a014a0149f149f149f149e149e149e149e149d,0x14aa14aa14aa14a914a714a814a714a614a514a414a414a314a314a30d4f0d4f,0xd5d14b214b214b114b00d5c14af14ae14ad14ad14ad14ac0d570d570d5714ab,0x13314bb0d6214ba14b905c514b814b714b614b514b414b414b305c305c30d5d,0x1420142014014c214c1013e14c014bf14be14be14bd14bc14bc05c605c60d63,0x1510150014f014e014d014c14c914c914c814c714c614c514c414c301440143,0x15d015d015c015b015a015914ce14ce14cd14cc14cc14cb14ca015301530152,0x16c016a016a0168016814d5016614d414d3016414d214d114d014cf015f015e,0x14df14de017714dd0d6614dc14dc017314db05c914da14d914d814d714d714d6,0x14e814e80d6b0d6b14e714e614e614e514e50d6905cc14e414e314e214e114e0,0x14f314f214f114f014f014ef14ef14ee14ee14ed14ed14ec14ec14eb14ea14e9,0x14fd14fd14fc14fb14fb14fa14f914f814f814f714f714f614f614f514f514f4,0x1506150615051505150515041503150215001501150014ff14ff14fe14fe14fe,0x150e150e150e150d150c150c150c150c150b150a150915091508150815071506,0x15161515151415141514151315131513151215111511151015101510150f150e,0x151b151b151b151a151a151a1519151915191518151815171517151715161516,0x15221522152215211521152015201520151f151f151e151d151d151d151c151c,0x152a152915281528152815271527152715261526152615251525152415231523,0x1534153315331532153115311530152f152f152e152d152d152c152b152b152a,0x153d153d153c153b153a153a153a153915391538153715361535153515351534,0x154715471546154515441543154215421541154115401540153f153f153e153e,0x1551155115501550154f154e154e154d154d154c154b154a1549154915491548,0x155b155b0ddb0ddb155a15591559155815571557155615561555155415531552,0x643020615630de106421562156115601560155f155e155d0dde0ddd0ddd155c,0x21502150214021302120212064502101565020e020e15640de30644020a0de2,0x15680649064902200de4021f1567021d06471566021a021a0218064602170216,0x156e0deb156d0dea156c0de90de90de80de80de7156b156a15690de60de5064a,0xdf30df20df20df115730df015720def1571157015700ded156f0dec0dec0233,0x65a0df606580df50657065715790656157806551577157615750df415740df3,0x25602550254025402530252157b02510251157a024f065c024e065b065b065a,0x262026102600260025f025f025e025e025d025c025c025b025a025902580257,0x26b026b026b026a026902690269026802660267026602650264026302630263,0x273027302720272027202700270026f026f026f026e026e026e026d026c026b,0x157d157d157d157d0df70df70df70df70df70df7157c157c157c027302730273,0xdfa0dfa0660158015801580157f157e157e157e157e157e157e0df8157d157d,0x158715861585158515850dfe1584158415831583158215811581158115810dfa,0x159015900e08158f158f158e158d158c158c158b158a158a1589158815881587,0x159b159b0e12159a159915991599159815981597159615951594159315921591,0x15a515a415a315a215a115a015a0159f159f159e159e159d159d0e15159c159c,0xe2b122e122e122d122c0e26122b122b122a122a122915a715a61226122615a5,0x15ab15aa0e3415a915a81235123512341233123312331232123112301230122f,0x15b915b815b815b715b615b515b415b315b315b215b115b015af15ae15ad15ac,0x15c215c115c115c015bf15bf15be15bd15bc15bc15bb15bb15ba124812471249,0x15cb15ca15c915c815c715c615c615c515c515c415c215c215c315c315c315c3,0x15d815d715d715d615d515d415d315d215d115d015cf15cf15ce15cd15cd15cc,0x15e515e415e315e215e115e115e015df15de15dd15dd15dc15db15db15da15d9,0x15f115f015f015ef15ee15ed15ec15eb15eb15ea15ea15e915e815e715e615e6,0x15fd15fc15fb15fa15f915f915f815f815f715f715f615f515f415f315f215f2,0x160a16091609160816071607160616051604160316021601160015ff15ff15fe,0x1614161416131612161216111610160f160f160e160d160d160c160c160b160a,0x161c161c161c161b161b161a161a161a16191619161816171617161616161615,0x16251625162416231623162216221621162016201620161f161f161f161e161d,0x1628162816281628162816281628162716271627162616261626162516251625,0x162d162c162b162b162b162b162b162a162a162a162a162a162a162a16291628,0x163416331633163316311631163216311630162f162f162f162e162e162d162d,0x163d163d163c163b163a16391639163816371637163716361636163616351634,0x1649164816481647164616451644164316431642164116401640163f163e163e,0x165516541653165216521651165116501650164f164e164d164c164b164b164a,0x166116601660165f165e165d165c165b165b165a165a16591658165716561656,0x16711670166f166e166d166c166b166a16691668166716661665166416631662,0x167f167e167d167c167b167a167a167916781678167716761675167416731672,0x168b168a168a1689168816871686168516841684168416831683168216811680,0x1696169516951694169316921692169116901690168f168e168e168d168c168c,0x16a116a0169f169e169e169d169c169c169b169a169a16991698169816971697,0x16ab16aa16aa16a916a816a816a716a716a616a516a516a416a416a316a216a2,0x16b516b416b416b316b216b016b116b016af16ae16ae16ad16ad16ac16ac16ab,0x16bf16bf16be16be16bd16bc16bc16bb16bb16ba16b916b816b716b616b616b6,0x16c916c816c716c716c616c516c516c516c416c416c316c316c216c116c016c0,0x16d316d216d116d016d016cf16ce16ce16cd16cd16cc16cb16cb16cb16ca16c9,0x16da16da16d916d916d816d816d716d616d616d616d516d516d416d416d416d3,0x16e216e116e116e116e016e016df16de16de16dd16dc16dc16db16db16db16da,0x16e816e816e816e716e716e716e616e616e516e516e416e316e316e316e316e2,0x16ef16ef16ef16ee16ee16ee16ee16ed16ec16ec16eb16ea16e916e916e916e8,0x16f716f716f716f616f616f616f616f516f516f316f416f316f216f116f016f0,0x170217011701170016ff16fe16fe16fd16fd16fc16fb16fa16fa16f916f816f8,0x170d170c170c170b170a170a1709170917081708170717061705170417031703,0x171a171917191718171717171716171517141713171217111710170f170f170e,0x17281727172617251724172417231722172217211720171f171e171d171c171b,0x1733173217311730172f0be2172e172d0bdf0bdf172c172b172b172a172a1729,0x173f173e0bf4173d0bf10bf1173c173b173a1739173817371736173617351734,0xc020c0117480c000bfe17471747174617451744174417431742174117401740,0x175317521752175117511750174f174e174d174c174c174b174a17490c040c04,0x175b175a175a175917590c160c1617580c1417570c1317561756175517540c10,0xc280c270c260c250c250c240c240c230c220c21175f175e175d175d175c175c,0xc32176617651764176417631762176117610c2c0c2c176017600c290c290c28,0x176c176b176b176a176a17691769176917690c350c350c341768176717671767,0x1775177417741773177317721772177117711770176f176f176f176d176e176d,0x177a177917791778177817781778177717771777177717761776177517751775,0x177c177c177c0c4e0c4e0c4e0c4d0c4d0c4d0c4d0c4c0c4c0c4c0c4c177b177a,0x1782139413941781178117801780177f177e177e177e177d177d177d177d177c,0x178b178b178a1789178817881788178717861786178517851784178417831782,0x179313a6179217921791179117911790178f178f178e178d178c178c178c178b,0x179b179a179a1799179817981798179717971796179517951794179413a81793,0x13b917a417a417a317a217a117a117a017a0179f179f179e179d179d179c179c,0x17a713c213c217a617a613c013c013bf13be13be13be13bd13bc13bc17a513ba,0x17b117b017b017af17ae17ae17ad17ad17ac17ab17ab17aa17a917a913c417a8,0x13d817b917b913d613d517b817b817b717b617b617b517b417b417b317b317b2,0xf800f8013e113e113e013df13df13de13dd13dc13dc13db13da13da17ba13d8]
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

def localPhase6 : Phase := ⟨219,74,960,64⟩
def refs6 : Array ℕ := #[0x4f6000b000a000a0ca300070007000604f50ca2000400030002000207e60000,0xcaa04fa04fa0ca904f90ca80ca7001404f80ca60ca604f70ca50ca4000d04f6,0xcb105040cb00cb005020caf0caf0cae0cad05000cac0cac04fe0cab0cab04fc,0xcba050e0cb9050d0cb8050b050b050b17bb0cb505080cb40cb40cb30cb30505,0x51805180cc105160cc0051505150cbf05140cbe05130cbd05110511051117bc,0x522052105210521052005200520051e051e051c051c051c17bd0cc305190519,0x4d052605260526052605250525052505240524052400470523052305220522,0x5307f600520052005200510051005105280528004f004f004f0527004d004d,0x7f807f807f807f807f807f807f807f807f707fa07fa0054005407fa07fa0054,0x7f907f907f807f807f807f807f807f807f807f807f807f807f807f807f807f8,0x17be07fd07fd07fc07fc07fc07fc07fb07fb07fa07fa07fa07fa07fa07fa07f9,0x17c30805080517c217c20803080317c1080117c0080117bf07fe07fe07fe17be,0x17cb17cb17cb17ca17ca17c917c917c817c717c717c717c617c617c517c417c4,0x17d717d617d517d417d317d217d117d017cf17ce17ce17cd17cd081117cc17cc,0x17e117e017df17df17de17de17dd17dc17db17da17da17d917d917d817d817d7,0x17ed17ec17eb17ea17ea17e917e817e717e617e517e517e417e417e317e317e2,0x17f8083d17f717f717f617f517f517f417f3083717f217f117f017ef17ef17ee,0x8490849084817fe0847084617fd17fc084317fb17fb084117fa17fa083f17f9,0x1802180108520852180008500850084f17ff084d084d084d084c084b084b084a,0x180c180b180b180a180a18091808180818071806180518041803085508551802,0x181718161815181518141813181318121812181118101810180f180e180e180d,0x1822182118211820181f181e181e181d181c181c181b181b181a181918181817,0x182f182e182d182d182c182b182a182a18291829182818271826182518241823,0x1839183918381838183718361836183518351834183318331832183118301830,0x1844184418441843184218411840183f183e183d183d183c183c183b183a183a,0x184c184c184b184a184918481848184818471847184718461846184518451845,0x185308ac185218521851185018501850184f184f184e184e184e184d184d184d,0x1856185618561856185518551855185518541854185408ae08ae08ae08ae1853,0x185c185c185c185b185a185a185a185a18591859185918591858185818571857,0x1862186218611861186118611860186018601860185f185f185e185e185d185c,0x1869186918691868186818681867186718661866186618651864186418631862,0x18721872187218711870186f186f186e186e186d186d186c186b186b186a186a,0x187d187c187c187b187a18791879187818771877187718761875187518741873,0x8e0188508de08dc08dc08db188418831882188208d718811880187f187e187d,0x8ec08eb08ea08e908e808e708e7188908e51888188708e3188608e208e208e1,0x8f808f808f708f608f508f408f308f308f208f108f108f008ef08ee08ee08ed,0x905090509040903090209010900090008ff08fe08fe08fd08fc08fb08fa08f9,0x9140913091209110910090f090e090e090d090c090b090a0909090809070906,0x188d188c0921188b0920091e091e091c091c188a091a09190918091709160915,0x1897189718961896189518941894189318931892092718911890188f188e0923,0x18a218a118a118a018a0189f189e189d189c189b189b189a189a189918991898,0x18aa18aa18a918a918a918a818a818a718a718a618a518a418a418a318a318a3,0x18b218b218b118b118b018af18af18af18ae18ae18ae18ad18ad18ac18ab18ab,0x18b818b718b718b718b618b618b518b518b418b418b418b418b318b318b318b2,0x18bf18be18be18bd18bd18bd18bc18bc18bc18bb18ba18ba18ba18b918b918b8,0x18c718c618c518c518c418c418c418c318c318c218c218c218c118c118c018bf,0x18cc18cc18cc18cc18cb18cb18ca18ca18c918c918c918c918c818c818c718c7,0x18d618d518d518d518d418d318d218d218d118d118d018cf18ce18ce18cd18cd,0x18e118e018e018df18dd18de18dd18dc18db18db18da18d918d918d818d718d7,0x18eb18eb18ea18e918e818e818e718e618e618e518e418e418e318e318e218e1,0x18f318f318f218f218f118f118f018f018ef18ef18ee18ee18ed18ed18ec18ec,0x18fd18fd18fc18fc18fb18fa18fa18f918f918f818f718f618f518f518f518f4,0x1909190919081907190619051905190419031903190219021901190018ff18fe,0x191519141914191319121912191109a91910190f190e190d190c190b190b190a,0x9bc09bc09bb09ba09b909b9191809b709b709b509b509b41917191609b109b0,0x191c09ca09ca09c8191b09c709c6191a09c4191909c209c209c009bf09bf09bd,0x192309d919221921192009d509d509d309d309d1191f09d0191e09ce191d09cc,0x9ea192e09e8192d192c192b09e4192a19291928192719261925192409dc09dc,0x9f609f509f409f309f209f1193509f0193409ef193309ee193219311930192f,0xa010a0009ff09ff09fe09fd09fd09fc09fc09fb09fa09f909f809f709f709f6,0xa0c0a0b0a0b0a0b0a0a0a0a0a090a090a080a070a070a060a050a040a030a02,0xa150a160a150a140a130a130a130a120a110a110a100a0f0a0e0a0d0a0d0a0d,0xa1c0a1c0a1c0a1c0a1c0a1b0a1a0a190a190a190a180a180a180a170a170a15,0xa1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1f0a1e0a1e0a1d0a1c0a1c,0x193819381938193719371937193719361936193619361936193619360a1f0a1f,0x193f193e193d193d193c193c193b193b193a193a193a19391939193919391938,0x194719471946194519441943194319421942194119411941194019401940193f,0xe110e1106780e100e0e0e0e0e0e0e0d0e0d06740e0c06720e09194919491948,0x194c194b0e1c194a194a0e1a0e1a0e180e180e160e160e150e14067b0e130e13,0x195a195919581957195619561955195419531952195119511950194f194e194d,0x19681967196719661965196419631962196119611960195f195e195d195c195b,0x197619751974197319721972197119701970196f196e196d196c196b196a1969,0xa6b0a6a0a6a0a69197b197b197a0a660a650a651979197919780a610a611977,0x1985198419831982198119801980197f197f197e0a6b197d197c0a6c0a6c0a6c,0x199119901990198f198e198d198c198b198a1989198819881987198619860a78,0x199e199d199c199b199a199a1999199819971996199519941993199319921992,0x19ab19aa19aa19a919a819a719a619a519a419a319a319a219a119a0199f199f,0x19b619b519b419b419b319b319b219b219b119b119b019af19ae19ad19ac19ac,0x19c119c019c019c019bf19bf19be19bd19bc19bb19bb19ba19b919b819b819b7,0x19ce19cd19cc19cb19ca19ca19c919c919c819c719c719c619c519c419c319c2,0x19d619d619d619d619d519d419d319d219d219d119d119d019cf19cf19cf19ce,0x19dd0ad619dc19dc19dc19dc19db19db19da19da19d919d919d919d819d719d7,0x19e019e019e019e019e019df19de19de19de19de19de19de19dd19dd19dd19dd,0x19e719e619e519e519e519e419e419e319e319e319e219e319e319e219e119e0,0xae50ae40ae40ae40ae30ae30ae20ae20ae10ae00ae00ae00adf0adf19e719e7,0xaee0aee0aee0aed0aec0aeb0aeb0aea0ae90ae90ae80ae70ae70ae70ae60ae5,0xafa0af90af80af70af60af50af50af40af40af30af20af10af10af00aef0aef,0xb060b050b040b030b030b020b010b000b000aff0aff0afe0afd0afc0afc0afb,0xb130b120b120b110b100b0f0b0e0b0d0b0d0b0c0b0b0b0a0b090b080b070b07,0x19eb0b2019ea0b1e19e90b1d19e80b1b0b1a0b190b180b170b160b160b150b14,0xb2f0b2e0b2e0b2d19ee0b2b0b2a0b2919ed0b2819ec0b260b260b240b240b22,0x19f00b3b0b3b19ef0b390b380b370b360b350b350b340b330b330b320b310b30,0x19f819f719f619f519f40b460b4619f30b430b4319f20b400b4019f10b3d0b3d,0x1a041a031a021a011a011a0019ff19ff19fe19fd19fd19fc19fb19fb19fa19f9,0x1a0e1a0d1a0d1a0c1a0b1a0b1a0a1a0a1a091a081a081a071a071a061a051a05,0x1a181a171a161a161a151a141a141a141a131a121a111a101a101a0f1a0f1a0e,0x1a211a211a201a201a201a1f1a1f1a1e1a1e1a1d1a1c1a1b1a1a1a191a191a19,0x1a2a1a291a291a291a281a271a271a271a261a261a251a251a241a231a221a22,0x1a331a321a311a311a311a301a2f1a2f1a2e1a2e1a2d1a2c1a2c1a2c1a2b1a2a,0xb950b951a381a381a371a371a371a371a361a361a351a351a341a341a341a34,0x1a3f1a3e1a3d1a3d1a3c1a3c1a3c1a3b1a3b1a3a1a3a1a3a1a391a391a391a39,0x1a461a461a451a441a441a441a431a431a431a421a421a411a401a401a401a3f,0x1a4c1a4c1a4b1a4a1a491a491a491a491a481a481a481a481a471a471a471a46,0x1a541a541a531a521a521a521a521a511a501a4f1a4f1a4f1a4e1a4e1a4d1a4d,0x1a5c1a5b1a5b1a5a1a591a591a591a581a581a571a571a561a561a561a551a55,0x1a661a661a661a651a641a631a621a621a611a611a601a601a5f1a5f1a5e1a5d,0x1a721a711a711a701a6f1a6f1a6e1a6e1a6d1a6c1a6b1a6a1a6a1a691a681a67,0x1a7d1a7c1a7c1a7b1a7a1a7a1a791a781a781a7717211a761a751a741a731a72,0xbe71a821a820be51a810be3172e0be11a800bdf1a7f0bdc0bdc0bda0bda1a7e,0xbf60bf50bf40bf30bf20bf10bf00bef0bee0bec0bec0beb0bea1a830be90be8,0xc020c010c000bff0bfe0bfd0bfd0bfc0bfb0bfa0bfa1a840bf90bf80bf70bf7,0xc0f1a880c0e0c0d0c0c0c0b1a870c0a1a860c080c080c061a850c050c040c03,0xc1c0c1a0c1a0c190c180c170c160c150c140c130c130c120c120c110c110c10,0x1a8c0c260c261a8b1a8b0c240c240c220c221a8a0c200c200c1e0c1e0c1d1a89,0x17661766176417641a931a921a920c2e1a911a901a8f0c2a1a8e1a8d1a8d0c28,0x1a97176b176b176a176a17691a961a961a961a951a951768176817671a941a94,0x1775177417741774177417721772177217721a991a991a991a991a98176e1a98,0x177a1779177917791779177917781777177717771777177717771a9a17751775,0x177c177c177c0c4e0c4e0c4e0c4e0c4d0c4d0c4d0c4d0c4d0c4c0c4c177b1a9b,0x1394139413941781178117811780177f177f177e177e177e177d177d177d177d,0x178b178b178a178917891788139a178817861398139713971397139617831783,0x13a613a6179217921a9d179117911791178f178f178e178d178d178c178c1a9c,0x13af13ae13ae13ad13ac13ac13ac13ab13ab13aa13a913a913a813a813a81a9e,0x13b913b813b817a417a213b513b51a9f13b413b313b313b213b113b113b013b0,0x13c313c213c213c113c113c01aa113bf13be13be13be1aa013bc13bc13bb17a5,0x13cd13cc13cc13cb13ca13ca13c913c913c813c713c713c613c513c513c413c4,0x1aa51aa413d71aa31aa213d413d413d313d213d213d113d013d013cf13cf13ce,0x4f204f21aa90ca00ca00c9f0c9e1aa81aa81aa71aa61aa613d91aa5]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
    by_cases hcut1 : γ ≤ ((960:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((960:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
        by_cases hcut3 : γ ≤ ((928:ℝ)*(Real.pi/2048))
        · have hL3_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((928:ℝ)*(Real.pi/2048)) := ⟨hL1_g.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2_p hL3_g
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
        · have hR3_g : γ ∈ Icc ((928:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut3).le,hL1_g.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR2_p hR3_g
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
    · have hR1_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR0_p hR1_g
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
