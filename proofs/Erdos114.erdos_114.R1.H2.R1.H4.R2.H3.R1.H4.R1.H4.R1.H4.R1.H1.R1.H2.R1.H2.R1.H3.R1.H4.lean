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
  | 0 => #[0x3f3300,0x403300,0xf000f403301,0x1b001b403302,0x270026403303,0x310031403404,0x4e004d413405,0x560055413306,0x560055413406,0x5e005c413407,0x660064413408,0x720070423408,0x790077423409,0x81007e42340a,0x88008542340b,0x91008e43340b,0x98009543340c,0x9f009b43340d,0xa700a243340e,0xae00aa44340e,0xb500b044340f,0xbc00b6443410,0xc300bd453410,0xca00c3453411,0xd100ca453512,0xdd00d5463413,0xde00d6463513,0xe500dc463514,0xf100e7473515,0xf800ed473516,0x10400f8483517,0x10a00fe483518,0x1160108493519,0x11c010e49351a,0x12801184a351b,0x12e011d4a351c,0x13901274b351d,0x14401304c351e,0x14a01354c351f,0x155013e4d3520,0x155013f4d3620,0x16001484e3621,0x166014d4e3622,0x16a01514f3622,0x17001564f3623,0x17b015e503624,0x1850166513625,0x18b016b513626,0x18e016e523626,0x1950173523627,0x19f017b533628,0x1a5017f533629,0x1a80182543629,0x1b2018955362a,0x1b8018e55362b,0x1c2019556362c,0x1cb019c57362d,0x1cc019e57372d,0x1cf01a058372d,0x1d601a458372e,0x1df01ab59372f,0x1e801b15a3730,0x1f101b85b3731,0x1f801bb5b3732]
  | 1 => #[0x1fb01be5c3732,0x20101c15c3733,0x20401c35d3733,0x20a01c75d3734,0x20d01c95e3734,0x21301cc5e3735,0x21601ce5f3735,0x21f01d4603736,0x22801d9613737,0x22901db613837,0x23001df613838,0x23101de623738,0x23201e0623838,0x23b01e5633839,0x24401ea64383a,0x24601eb65383a,0x24d01ee65383b,0x24f01ef66383b,0x25501f266383c,0x25801f367383c,0x25e01f667383d,0x26001f768383d,0x26201f969383d,0x26901fb69383e,0x26a01fe69393e,0x26d02006a393e,0x27502036b393f,0x27702046c393f,0x27102026c393e,0x27202066c3a3e,0x26f02016b393e,0x27002046b3a3e,0x26a02026b3a3d,0x26802016a3a3d,0x26101fe6a3a3c,0x25901fa693a3b,0x25201f8693a3a,0x25001f6683a3a,0x24901f3683a39,0x24701f2673a39,0x24101ef673a38,0x23e01ed663a38,0x23801ea663a37,0x22f01e5653a36,0x22601e0643a35,0x22701e2643b35,0x21d01da633a34,0x21e01dd633b34,0x21801d9633b33,0x21601d7623b33,0x20f01d3623b32,0x20d01d1613b32,0x20601ce613b31,0x20301cb603b31,0x1fd01c7603b30,0x1fa01c55f3b30,0x1f401c15f3b2f,0x1eb01bb5e3b2e,0x1e201b45d3b2d,0x1db01b05d3b2c,0x1d801ad5c3b2c,0x1cf01a65b3b2b,0x1c901a25b3b2a,0x1c6019f5a3b2a]
  | 2 => #[0x1c0019b5a3b29,0x1b60194593b28,0x1ad018c583b27,0x1a30184573b26,0x19a017d563b25,0x1930178563b24,0x18a0170553b23,0x186016d543b23,0x1800168543b22,0x176015f533b21,0x170015a533b20,0x16c0157523b20,0x1660152523b1f,0x15c0149513b1e,0x1510140503b1d,0x14b013b503b1c,0x14101324f3b1b,0x13b012d4f3c1a,0x13701294e3c1a,0x12c011f4d3b19,0x126011a4d3c18,0x11b01104c3c17,0x114010a4c3b16,0x11001064b3c16,0x10901004b3c15,0xfe00f64a3c14,0xf700f04a3c13,0xf200eb493c13,0xec00e5493c12,0xe000d9483c11,0xd900d4483c10,0xcc00c8473c0f,0xc600c2473c0e,0xbf00bb463c0e,0xb900b5463c0d,0xab00a8453c0c,0xa400a1453c0b,0x950093443c0a,0x8f008d443c09,0x7e007d433c08,0x780076433c07,0x710070433c06,0x650064423c06,0x5e005e423c05,0x480047413c04,0x400040413c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c01,0x3e3c02,0x3e3c03,0x3d3c04,0x3d3c05,0x3c3c06,0x3c3c07,0x3c3c08,0x3b3c08,0x3b3c09,0x3b3c0a,0x3b3c0b,0x3a3c0c,0x1b00183a3c0d]
  | 3 => #[0x3800343a3c0e,0x4b00473a3c0f,0x340030393c0f,0x490045393c10,0x5a0055393c11,0x690063393c12,0x770070393c13,0x83007c393c14,0x84007c383c15,0x910088383c16,0x9c0093383c17,0xa7009d383c18,0xb200a7383c19,0xbc00b0383c1a,0xc600ba383c1b,0xd000c3383c1c,0xda00cb383c1d,0xe400d4383c1e,0xed00dc383c1f,0xf600e5383c20,0xff00ed383c21,0x10900f5383c22,0x10e00fa393c22,0x1170102393c23,0x1200109393c24,0x1280110393c25,0x1310118393c26,0x13e01243a3c27,0x147012a3a3c28,0x14f01313a3c29,0x15701383a3c2a,0x15c013c3b3c2a,0x16401433b3c2b,0x16c01493b3c2c,0x17801543c3c2d,0x180015a3c3c2e,0x184015e3d3c2e,0x18c01643d3c2f,0x194016a3d3c30,0x198016d3e3c30,0x1a001733e3c31,0x1a801793e3c32,0x1ab017c3f3c32,0x1b301823f3c33,0x1b70185403c33,0x1bf018b403c34,0x1c60190403c35,0x1c90193413c35,0x1d4019b423c36,0x1d7019d433c36,0x1df01a3433c37,0x1e901aa443c38,0x1f101af443c39,0x1f401b1453c39,0x1f601b4463c39,0x1fe01b8463c3a,0x20101bb473c3a,0x20801bf473c3b,0x20b01c2483c3b,0x20d01c4493c3b,0x21501c8493c3c,0x21701ca4a3c3c,0x21f01cf4a3c3d,0x22101d14b3c3d]
  | 4 => #[0x22401d34c3c3d,0x22601d54d3c3d,0x22e01d94d3c3e,0x23001db4e3c3e,0x23301dd4f3c3e,0x23c01e2503c3f,0x23f01e4513c3f,0x24101e6523c3f,0x24401e8533c3f,0x24601ea543c3f,0x24801eb553c3f,0x24b01ed563c3f,0x24901ea563b3f,0x24c01ec573b3f,0x24d01ef573c3f,0x24801ed583c3e,0x24701ea583b3e,0x24901ec593b3e,0x24201e9593b3d,0x24501eb5a3b3d,0x23e01e75a3b3c,0x24001e95b3b3c,0x23901e65b3b3b,0x23c01e75c3b3b,0x23501e45c3b3a,0x22e01e15c3b39,0x22701dd5c3b38,0x22a01df5d3b38,0x22301db5d3b37,0x21c01d85d3b36,0x21601d45d3b35,0x20f01d05d3b34,0x20901cc5d3b33,0x20601ca5c3b33,0x20201c85d3b32,0x1ff01c65c3b32,0x1f901c25c3b31,0x1f801c05c3a31,0x1f201be5c3b30,0x1eb01b85c3a2f,0x1e101b15b3a2e,0x1db01ad5b3a2d,0x1d501a95b3a2c,0x1cb01a25a3a2b,0x1c5019e5a3a2a,0x1bf01995a3a29,0x1bc0197593a29,0x1b50192593a28,0x1af018e593a27,0x1a60186583a26,0x19f0182583a25,0x196017a573a24,0x1900175573a23,0x18c0172563a23,0x186016d563a22,0x1800168563a21,0x17c0165553a21,0x1760160553a20,0x16c0158543a1f,0x1660153543a1e,0x160014e543a1d,0x15c014b533a1d,0x1560146533a1c,0x14c013c52391b]
  | 5 => #[0x14c013d523a1b,0x1460138523a1a,0x13c012e513919,0x1310125503918,0x127011c4f3917,0x12101174f3916,0x117010d4e3915,0x11101084e3914,0x10600fe4d3913,0x10000f94d3912,0xfb00f44c3912,0xf500ee4c3911,0xef00e94b3911,0xea00e44b3910,0xde00d94a390f,0xd800d44a390e,0xcc00c849390d,0xc000bc48390c,0xba00b748390b,0xad00ab47390a,0x9f009d463909,0x9a0098463908,0x91008f453908,0x8b008a453907,0x7c007b443806,0x7c007b443906,0x6b006a433905,0x650065433804,0x580057423804,0x520052423803,0x3a003a413802,0x380038413801,0x403800,0x3f3800,0x3e3801,0x3d3801,0x3d3802,0x3c3803,0x3b3804,0x3b3805,0x3a3805,0x3a3806,0x393807,0x393808,0x383808,0x383809,0x37380a,0x36370b,0x36380c,0x35380c,0x35370d,0x34370d,0x34370e,0x33370f,0x333710,0x323710,0x323711,0x313712,0x20001303713,0x70005303714,0x700052f3714,0xd00082f3715,0xd00082e3715,0x11000c2e3716]
  | 6 => #[0x16000f2d3717,0x1a00122c3718,0x1f00152c3719,0x2300182b371a,0x27001a2a371b,0x2a001d2a371c,0x2a001d29371c,0x27001a29361d,0x3f003129361e,0x2a001d28361e,0x47003928361f,0x4f0040273620,0x670056273621,0x6e005c263622,0x81006d263623,0x870072253624,0x970082253625,0x9d0086243626,0xac0094243627,0xa3008b233627,0xb20099233628,0xc000a5233629,0xc500a922362a,0xc300a722352a,0xd100b322352b,0xdd00be22352c,0xd600b721352c,0xe300c221352d,0xef00cc21352e,0xfb00d621352f,0x10000da203530,0x10c00e4203531,0x11700ed203532,0x12200f6203533,0x12000f4203433,0x12c00ff203534,0x1350105203435,0x13f010d203436,0x14a0115203437,0x154011d203438,0x15e0125203439,0x1620129213439,0x16c013021343a,0x16a012d21333a,0x176013721343b,0x174013421333b,0x178013822333b,0x181013f22333c,0x18f014923333d,0x193014d24333d,0x19c015324333e,0x1a0015625333e,0x19e015325323e,0x1a1015726323e,0x1aa015c26323f,0x1ae016027323f,0x1b2016328323f,0x1b5016629323f,0x1b901692a323f,0x1bd016c2b323f,0x1ba01692b313f,0x1be016c2c313f,0x1c2016f2d313f,0x1c501722e313f]
  | 7 => #[0x1c001702f313e,0x1c4017330313e,0x1c7017631313e,0x1c5017231303e,0x1c3017332313d,0x1c1017032303d,0x1c4017333303d,0x1c0017134303c,0x1c3017435303c,0x1c7017736303c,0x1bf017236303b,0x1c2017537303b,0x1be017338303a,0x1bf0173392f3a,0x1b8016f392f39,0x1bb01723a2f39,0x1b4016d3a2f38,0x1b701703b2f38,0x1b0016b3b2f37,0x1b3016e3c2f37,0x1ac016a3c2f36,0x1af016d3d2f36,0x1a801683d2f35,0x1ab016b3e2f35,0x1a401663e2f34,0x1a201643e2e34,0x1a601673f2e34,0x19e01623f2e33,0x19b0161402e32,0x194015c402e31,0x197015f412e31,0x190015a412e30,0x1880155412e2f,0x18c0158422e2f,0x1850154422e2e,0x1800150432d2d,0x178014b432d2c,0x1750149442d2b,0x16e0144442d2a,0x167013f442d29,0x164013e452d28,0x15d0139452d27,0x1560134452d26,0x14f012f452d25,0x14e012d452c25,0x1520131462c25,0x14b012c462c24,0x1440127462c23,0x13d0121462c22,0x136011c462c21,0x1300117462c20,0x1290112462c1f,0x122010c462c1e,0x11b0107462c1d,0x1150102462c1c,0x1140100462b1c,0x10d00fb462b1b,0x10700f6462b1a,0x10000f0462b19,0xf900eb462b18,0xf300e5462b17,0xec00e0462b16,0xe600da462b15,0xdf00d5462b14]
  | 8 => #[0xd900cf462b13,0xcc00c3452b12,0xcb00c3452a12,0xc500bd452a11,0xbe00b7452a10,0xb800b2452a0f,0xb200ac452a0e,0xaa00a5442a0e,0xa4009f442a0d,0x9d0099442a0c,0x970093442a0b,0x870084432a0a,0x87008443290a,0x81007e432a09,0x7b0079432a08,0x740073432907,0x690067422907,0x620061422906,0x5c005b422905,0x560056422904,0x460045412904,0x3f003f412903,0x1a001a402902,0xf000e402901,0x402900,0x3f2900,0x3f2800,0x3e2801,0x3e2802,0x3d2802,0x3d2803,0x3d2804,0x3c2804,0x3c2805,0x3b2806,0x3b2807,0x3a2807,0x3a2708,0x3a2808,0x392809,0x39270a,0x38270a,0x38270b,0x37270c,0x37270d,0x36270d,0x36270e,0x35270f,0x342710,0x342711,0x332711,0x332712,0x322612,0x322613,0x312614,0x312615,0x302615,0x302616,0x2f2617,0x2e2617,0x2e2618,0x2d2619,0x2d261a,0x2c251a]
  | 9 => #[0x2c251b,0x2b251c,0x2a251c,0x2a251d,0x29251e,0x29251f,0x28251f,0x282520,0x272520,0x140008272521,0x262421,0x230013262522,0x2f001c252523,0x260014252423,0x31001d242424,0x3b0024232425,0x44002c222426,0x4c0032212427,0x650048212428,0x540039202428,0x6b004d202429,0x7200521f242a,0x6d004d1f232a,0x80005e1f232b,0x7400521e232b,0x8600621e232c,0x7a00571d232c,0x8c00671d232d,0x92006b1c232e,0xa200791c232f,0x9800701b232f,0xa400781b2230,0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xaf0080192232,0xbd008c192233,0xb50084182233,0xc3008f182234,0xbb0088172234,0xc4008e172135,0xca0092162136,0xd7009c162137,0xd00095152137,0xdd009f152138,0xd60099142138,0xe300a3142139,0xde009e142039,0xd70097132039,0xe400a113203a,0xf000aa13203b,0xe900a412203b,0xf600ad12203c,0xf100a8121f3c,0xea00a2111f3c,0xf700ab111f3d,0xf000a6101f3d,0xfc00ae101f3e,0xf700a9101e3e,0x10300b1101e3f,0xfe00ab101d3f,0xf900a5101c3f,0xed009d101c3e,0xf300a2111c3e]
  | 10 => #[0xee009c111b3e,0xf400a1121b3e,0xe90099121b3d,0xef009f131b3d,0xea009c141b3c,0xec009c151a3c,0xe00093151a3b,0xe70099161a3b,0xed009f171a3b,0xe20097171a3a,0xe9009d181a3a,0xdd0094181a39,0xe4009a191a39,0xdf0094191939,0xda00921a1938,0xcf008a1a1937,0xd600901b1937,0xdd00961c1937,0xd2008e1c1936,0xd900941d1936,0xcd008c1d1935,0xd500921e1935,0xc400841e1834,0xcc008b1f1834,0xc000821f1833,0xc80089201833,0xc40087211832,0xb8007f211831,0xc00086221831,0xbd0084231830,0xac007523172f,0xb5007d24172f,0xb1007c25172e,0xae007a26172d,0xab007927172c,0xa6007427162c,0xa8007828172b,0xa1007229162a,0x9f00712a1629,0x9200682a1628,0x9c00712b1628,0x9000672b1627,0x8e00672c1626,0x8800622d1525,0x8700622e1524,0x7a00572e1523,0x8500622f1523,0x7900582f1522,0x780058301521,0x770059311520,0x6a004e31151f,0x73005532141f,0x65004a32141e,0x66004c33141d,0x57003f33141c,0x67004e34141c,0x59004234141b,0x5a004535141a,0x4b0037351419,0x4d003b361418,0x3c002b361417,0x370026361317,0x4d003b371317,0x3c002c371316]
  | 11 => #[0x420032381315,0x2e0021381314,0x37002a391313,0x1f0014391312,0x18000e391212,0x2c00213a1311,0x3a1210,0x3a120f,0x1e00163b120f,0x3b120e,0x3b120d,0x1700103c120d,0x3c120c,0x3c120b,0x3c120a,0x3d110a,0x3d1109,0x3d1108,0x3d1107,0x3e1107,0x3e1106,0x3e1105,0x3e1104,0x3f1103,0x3f1102,0x3f1002,0x3f1001,0x3f1000,0x401000,0xc000c401001,0x160016400f02,0x20001f401003,0x280027400f04,0x30002e400f05,0x380036400f06,0x40003d400f07,0x470043400f08,0x3900353f0f09,0x43003d3f0f0a,0x42003c3f0e0a,0x4b00433f0e0b,0x53004a3f0e0c,0x5b00513f0e0d,0x6300573f0e0e,0x6b005d3f0e0f,0x5c004f3e0e0f,0x6400563e0e10,0x6c005d3e0e11,0x7400633e0e12,0x72005f3e0d12,0x7a00653e0d13,0x81006a3e0d14,0x75005f3d0d14,0x7d00653d0d15,0x85006a3d0d16,0x8100663c0d17,0x7e00613c0c17,0x89006b3c0d18,0x9100703c0d19,0x8e006b3c0c19,0x8b00673b0c1a,0x93006c3b0c1b,0x9100683a0c1c,0x98006d3a0c1d]
  | 12 => #[0xa000713a0c1e,0x97006a390c1e,0x9a0068390b1f,0xa2006b390b20,0xa00069380b21,0xa8006d380b22,0x9f0066370b22,0xa7006a370b23,0xa60068360b24,0xae006c360b25,0xa50065350b25,0x9f005d350a25,0xa70061350a26,0xaf0065350a27,0xa6005f340a27,0xae0063340a28,0xa6005d330a28,0xae0061330a29,0xa5005b320a29,0xa6005532092a,0xad005f320a2a,0xb50062320a2b,0xa5005431092b,0xad005731092c,0xa5005230092c,0xad005630092d,0xa400502f092d,0xad00542f092e,0xad00532e092f,0x9a00432d082f,0xa300472d0830,0xab004a2d0831,0xa200452c0831,0xa200442b0832,0xa200432a0833,0x9500372a0733,0xa30042290834,0x8b0031280734,0x950035280735,0x8b0030270735,0x950034270736,0x8b002f260736,0x950033260737,0x8b002e250737,0x780022250637,0x830026250638,0x770021240638,0x6b001b230638,0x770020230639,0x6b001b220639,0x77001f22063a,0x6b001a21063a,0x6b001920063b,0x4a000c20053b,0x3400061f053b,0x49000b1f053c,0x3300051e053c,0x1d053c,0x1d043c,0x1d043d,0x1c043d,0x1b043d,0x1b043e,0x1a043e]
  | 13 => #[0x19043e,0x19033e,0x18033f,0x17033f,0x17023f,0x16033f,0x16023f,0x15023f,0x14023f,0x14013f,0x13013f,0x13013e,0x13003e,0x12003e,0x12003d,0x12003c,0x12003b,0x13003b,0x13003a,0x140039,0x140038,0x150038,0x150037,0x160036,0x160035,0x170035,0x170034,0x180034,0x180033,0x190032,0x190031,0x1a0031,0x1a0030,0x1b0030,0x1b002f,0x1c002e,0x1c002d,0x1d002d,0x1d002c,0x1e002c,0x1e002b,0x1f002a,0x1f0029,0x200029,0x200028,0x210027,0x220026,0x230025,0x230024,0x240024,0x240023,0x250022,0x250021,0x260021,0x270020,0x27001f,0x28001e,0x29001d,0x29001c,0x2a011c,0x2a011b,0x2b001a,0x2b011a,0x2b0119]
  | 14 => #[0x2c0119,0x2c0118,0x2d0117,0x2e0116,0x2e0115,0x2f0215,0x2f0214,0x300214,0x300213,0x310212,0x320211,0x320210,0x330210,0x33030f,0x34030e,0x34020d,0x35030d,0x35030c,0x36030c,0x36030b,0x37030a,0x380309,0x390308,0x390408,0x390407,0x3a0406,0x3b0405,0x3c0404,0x3c0403,0x3d0403,0x3d0402,0x3e0401,0x3f0400,0x3f0500,0x400500,0xa000a400501,0x380038410501,0x380038410502,0x4f004f420503,0x4f004f420504,0x50004f420604,0x610061430605,0x640061430606,0x710070440606,0x740070440607,0x770070440608,0x81007d450608,0x84007d450609,0x88007d45060a,0x91008946060a,0x94008946060b,0x97008946060c,0x99008946070c,0xa4009447070d,0xa8009447070e,0xb3009e48070f,0xb6009e480710,0xc100a8490711,0xc400a8490712,0xc600a8490812,0xd000b14a0813,0xd100b14a0714,0xd400b14a0814,0xd700b14a0815]
  | 15 => #[0xe100b94b0816,0xe500b94b0817,0xe800b94b0818,0xf100c24c0819,0xf400c24c0919,0xf800c24c091a,0xfc00c24c091b,0x10000c24c091c,0x10900ca4d091d,0x10c00ca4d091e,0x11400ca4d0a1f,0x11800ca4d0a20,0x11400ca4d0920,0x11c00ca4d0a21,0x12000d14e0a21,0x12400d14e0a22,0x12800d14e0a23,0x12c00d14e0a24,0x13000d14e0a25,0x13400d14e0b25,0x13800d14e0b26,0x13d00d14e0b27,0x14100d14e0b28,0x14500d14e0b29,0x14900d14e0b2a,0x14d00d14e0b2b,0x15200d14e0c2b,0x15600d14e0c2c,0x15a00d14e0c2d,0x15700ca4d0c2d,0x15b00ca4d0c2e,0x16000ca4d0c2f,0x16900ca4d0d30,0x16800ca4d0c31,0x16a00c24c0d31,0x16e00c24c0d32,0x17300c24c0d33,0x17800c24c0d34,0x17400b94b0d34,0x17900bc4b0e34,0x17e00bc4b0e35,0x17b00bc4a0e35,0x17f00bc4a0e36,0x18400bc4a0e37,0x18100bc490e37,0x18600bc490e38,0x18200bc480e38,0x18800c8480f38,0x18c00c8480f39,0x18900c7470f39,0x18e00c7470f3a,0x18b00c7460f3a,0x19000c7460f3b,0x19500d346103b,0x19200d245103b,0x18d00c7450f3b,0x19700d245103c,0x19400d244103c,0x19100d243103c,0x19600d243103d,0x19300d242103d,0x19900dc42113d,0x19b00dc41113e,0x19800dc40113e]
  | 16 => #[0x19400db3f113e,0x19a00db3f113f,0x19600db3e113f,0x19b00e53e123f,0x19800e43d123f,0x19400e33c123f,0x19100e23b123f,0x19600ec3b133f,0x19200ea3a133f,0x18d00e13a123f,0x18f00e939133f,0x18b00e838133f,0x18700e637133f,0x18800ee36143f,0x17e00eb35143e,0x17a00e934143e,0x17600e733143e,0x16b00e332143d,0x17000eb32153d,0x16c00e931153d,0x16500e631153c,0x16100e430153c,0x15500df2f153b,0x15a00e62f163b,0x15500e32e163b,0x14e00e02e163a,0x14200da2d1639,0x14600e02d1739,0x13e00dd2d1738,0x13500d32c1638,0x13900d92c1738,0x13200d52c1737,0x12400cd2b1736,0x11c00c92b1735,0x12000ce2b1835,0x11800ca2b1834,0x11200c52a1834,0x10a00c02a1833,0x10100bb2a1832,0xf800b52a1831,0xef00af2a1830,0xf200b42a1930,0xe900ae2a192f,0xd900a129192e,0xe000a72a192e,0xd600a02a192d,0xce009a29192d,0xc4009229192c,0xcc00992a192c,0xc100912a192b,0xba008d2a1a2a,0xaf00852a1a29,0xa3007b2a1a28,0x9700712a1a27,0x8900662a1a26,0x9400702b1a26,0x8700652b1a25,0x7800592b1a24,0x7d005e2b1b24,0x6d00502b1b23,0x5b00412b1b22,0x6a004f2c1b22,0x5900402c1b21,0x43002d2c1b20]
  | 17 => #[0x2200112c1b1f,0x40002b2d1b1f,0x1e000e2d1b1e,0x2d1b1d,0x2d1c1d,0x2e1c1c,0x2e1c1b,0x2e1c1a,0x2f1c1a,0x2f1c19,0x2f1c18,0x301c17,0x311c16,0x311d15,0x321d14,0x321d13,0x331d12,0x331d11,0x331d10,0x341d10,0x341d0f,0x351d0f,0x351d0e,0x351e0d,0x361e0d,0x361e0c,0x371e0b,0x381e0a,0x381e09,0x391e08,0x391e07,0x3a1e07,0x3a1e06,0x3b1f05,0x3c1f04,0x3c1f03,0x3d1f03,0x3d1f02,0x3e1f01,0x3e1f00,0x3f1f00,0x401f00,0xe000e401f01,0xe000e402001,0x390039412002,0x500050422003,0x550054422004,0x680067432005,0x780077442006,0x870085452007,0x8c0089452008,0x9a0097462009,0x9a0097462109,0xa700a347210a,0xac00a847210b,0xb400af48210b,0xb900b348210c,0xc400be49210d,0xc900c249210e,0xd000c94a210e,0xd500cd4a210f,0xe000d74b2110,0xe500db4b2111,0xeb00e14c2211]
  | 18 => #[0xf000e54c2212,0xfb00ee4d2213,0x10500f74e2214,0x10a00fb4e2215,0x10f01004f2215,0x11401044f2216,0x11e010c502217,0x1280114512218,0x12d0117512219,0x12e0119512319,0x137012152231a,0x141012853231b,0x14a012f54231c,0x14f013254231d,0x158013955231e,0x15e013d55231f,0x161014056231f,0x1670143562320,0x16b0148572420,0x171014b572421,0x17a0152582422,0x17f0154582423,0x1830157592423,0x188015a592424,0x19101605a2425,0x19601625a2426,0x19901655b2426,0x19f01675b2427,0x1a9016f5c2528,0x1ad016e5c2429,0x1b101745d2529,0x1b701765d252a,0x1bf017b5e252b,0x1c5017d5e252c,0x1c8017f5f252c,0x1cd01805f252d,0x1d301825f252e,0x1d5018460252e,0x1db018660252f,0x1dc018a60262f,0x1e5018d612630,0x1ea018f612631,0x1f30192622632,0x1f80193622633,0x1fe0194622634,0x202019b632734,0x208019c632735,0x210019e642736,0x216019f642737,0x21c01a0642738,0x22301a6642839,0x22101a1642739,0x22b01a865283a,0x22901a764283a,0x23101a965283b,0x22f01a864283b,0x23701aa65283c,0x23501a964283c,0x23701af64293c,0x23c01b064293d,0x24201b064293e,0x24001b063293e,0x24201b5632a3e,0x23e01af62293e]
  | 19 => #[0x24601b5622a3f,0x24401b5612a3f,0x24101b4602a3f,0x24301b9602b3f,0x24101b85f2b3f,0x23f01b75e2b3f,0x23c01b65d2b3f,0x23601b55d2b3e,0x23401b45c2b3e,0x23201b35b2b3e,0x23401b75b2c3e,0x23101b65a2c3e,0x22b01b45a2c3d,0x22801b3592c3d,0x22601b2582c3d,0x22001b0582c3c,0x21d01ae572c3c,0x21b01ad562c3c,0x21401ab562c3b,0x21601af562d3b,0x21401ad552d3b,0x20b01a9542d3a,0x20801a7532d3a,0x20101a4532d39,0x1ff01a3522d39,0x1f801a0522d38,0x1f6019e512d38,0x1ec0199502d37,0x1e70199502e36,0x1e401974f2e36,0x1db01914e2e35,0x1d1018b4d2e34,0x1ce01894c2e34,0x1c801854c2e33,0x1be017f4b2e32,0x1b401784a2e31,0x1ad01744a2e30,0x1af01764a2f30,0x1ab0174492f30,0x1a5016f492f2f,0x1a1016d482f2f,0x19a0168482f2e,0x1940164482f2d,0x1900161472f2d,0x189015c472f2c,0x1860159462f2c,0x17f0154462f2b,0x174014c452f2a,0x16d0147452f29,0x16b0145443029,0x1640140443028,0x15c013b443027,0x1590137433027,0x1510132433026,0x14a012c433025,0x13f0123423024,0x138011d423023,0x12c0113413022,0x124010d413021,0x11d0107413020,0x1180102403020,0x11200fd40311f,0x10a00f740311e,0x10900f640301e]
  | 20 => #[0x10300f140311d,0xf500e43f311c,0xed00dd3f311b,0xe500d73f311a,0xdd00d03f3119,0xce00c23e3118,0xc600ba3e3117,0xbd00b33e3116,0xb500ab3e3115,0xac00a33e3114,0xa3009b3e3113,0xa4009c3e3213,0x9b00943e3212,0x92008b3e3211,0x8900833e3210,0x7f007a3e320f,0x6800633d320e,0x6b00673e320d,0x60005d3e320c,0x5500523e320b,0x4900463e320a,0x3b00393e3209,0x2a00293e3208,0x2b00293e3308,0x1200103e3307,0x3e3206,0x3e3306,0x3e3305,0x3e3304,0x3e3303,0x3f3303,0x3f3302,0x3f3301,0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x270027403603,0x320031403604,0x4f004e413605,0x560055413606,0x570055413706,0x5f005d413707,0x670065413708,0x730071423708,0x7a0078423709,0x81007f42370a,0x92008f43370b,0x99009643370c,0xa0009d43370d,0xa800a343370e,0xaf00ab44370e,0xb600b144370f,0xbd00b8443710,0xc400be453710,0xcb00c5453711,0xd200cb453712,0xdf00d7463713,0xe600dd463714,0xf200e9473715,0xf900ef473716,0x10500fa483817,0x10c0100483818,0x10b00ff483718]
  | 21 => #[0x118010b493819,0x12301154a381a,0x129011a4a381b,0x13001204a381c,0x13b012a4b381d,0x14601334c381e,0x150013c4d381f,0x15701424d3820,0x161014b4e3821,0x16c01534f3822,0x17201584f3823,0x17c0161503824,0x1860169513825,0x18d016e513826,0x1900171523826,0x1970176523827,0x19b017a533927,0x1a1017f533928,0x1aa0185543829,0x1ab0187543929,0x1b5018e55392a,0x1bb019355392b,0x1be019656392b,0x1c5019a56392c,0x1c8019d57392c,0x1ce01a157392d,0x1d101a458392d,0x1d801a858392e,0x1db01ab59392e,0x1e101af59392f,0x1eb01b55a3930,0x1ed01b85b3930,0x1f401bc5b3931,0x1fd01c25c3932,0x20601c85d3933,0x20f01ce5e3934,0x21801d35f3935,0x21b01d5603935,0x22301db603a36,0x22501dd613a36,0x22401db613936,0x22c01e1613a37,0x22e01e3623a37,0x23501e6623a38,0x23701e8633a38,0x23e01eb633a39,0x24001ed643a39,0x24701f0643a3a,0x24901f1653a3a,0x25201f6663a3b,0x25401f7673a3b,0x25a01fa673a3c,0x25d01fb683a3c,0x26301fe683a3d,0x26501ff693a3d,0x26e02036a3a3e,0x278020a6b3b3f,0x27a020b6c3b3f,0x27902086c3a3f,0x27c020d6d3b3f,0x276020b6d3b3e,0x27402096c3b3e,0x26d02076c3b3d,0x26702046c3b3c]
  | 22 => #[0x26502036b3b3c,0x25e02016b3b3b,0x25c01ff6a3b3b,0x25601fc6a3b3a,0x24d01f8693b39,0x24e01fb693c39,0x24401f3683b38,0x24601f6683c38,0x23d01f1673c37,0x23c01ee673b37,0x23601ee673c36,0x23401ec663c36,0x22e01e9663c35,0x22b01e7653c35,0x22501e3653c34,0x22201e1643c34,0x21c01dd643c33,0x21301d8633c32,0x20a01d2623c31,0x20101cc613c30,0x1f801c5603c2f,0x1ef01bf5f3c2e,0x1e801bb5f3c2d,0x1e501b85e3c2d,0x1df01b45e3c2c,0x1dc01b15d3c2c,0x1d601ad5d3c2b,0x1cd01a65c3c2a,0x1c3019f5b3c29,0x1ba01985a3c28,0x1b10190593c27,0x1aa018c593c26,0x1a70189583c26,0x1a10184583c25,0x197017c573c24,0x18e0174563c23,0x184016c553c22,0x17a0164543c21,0x174015f543c20,0x16a0156533c1f,0x160014e523c1e,0x1560145513c1d,0x1500140513c1c,0x1450137503c1b,0x13001244e3c19,0x12a011e4e3c18,0x11f01154d3c17,0x119010f4d3c16,0x114010b4c3c16,0x10e01054c3c15,0x10300fb4b3c14,0xfd00f54b3c13,0xf100ea4a3c12,0xe500df493c11,0xd300ce483c0f,0xb200af463c0c,0xac00a9463c0b,0x9e009b453c0a,0x880087443c08,0x3a003a413c02,0x8f0087393c15,0x139011f393c27,0x1bd0189403b34,0x1c80191413b35]
  | 23 => #[0x1d10198413c36,0x1d30199423b36,0x1dd01a0433b37,0x1e801a8443b38,0x1f201af453b39,0x1fc01b6463b3a,0x1ff01b8473b3a,0x20701bd473b3b,0x20901bf483b3b,0x21301c6493b3c,0x21601c84a3b3c,0x21d01cc4a3b3d,0x22001ce4b3b3d,0x22201d04c3b3d,0x22501d24d3b3d,0x22c01d64d3b3e,0x22f01d84e3b3e,0x23101da4f3b3e,0x23401dc503b3e,0x23b01e0503b3f,0x23d01e1513b3f,0x24001e3523b3f,0x24201e5533b3f,0x24301e4543a3f,0x24401e7543b3f,0x24501e6553a3f,0x24801e7563a3f,0x24a01e9573a3f,0x24501e7583a3e,0x24801e9593a3e,0x24301e85a3a3d,0x24601e95b3a3d,0x23f01e65b3a3c,0x23a01e55c3a3b,0x23401e15c3a3a,0x22e01dd5d3939,0x22f01e05d3a39,0x22701da5d3938,0x22101d65d3937,0x21a01d35d3936,0x21301cf5d3935,0x20d01cc5d3934,0x20001c45d3932,0x1f901c05d3931,0x1f001ba5c3930,0x1ea01b65c392f,0x1e301b25c392e,0x1dd01ae5c392d,0x1dc01ac5c382d,0x1da01ac5b392d,0x1d401a75b392c,0x1cc01a15b382b,0x1c3019b5a382a,0x1bd01965a3829,0x1b701925a3828,0x1ad018b593827,0x1a70186593826,0x19e017f583825,0x198017a583824,0x1940177573824,0x18e0173573823,0x188016e573822,0x17e0166563821,0x1780162563820]
  | 24 => #[0x175015e553820,0x16f015a55381f,0x165015154381e,0x164015054371e,0x15f014c54381d,0x155014353371c,0x14f013e53371b,0x14b013a52371b,0x145013652371a,0x13b012d513719,0x1350128513718,0x1300124503718,0x12b011f503717,0x125011a503716,0x12001154f3716,0x11a01104f3715,0x11001074e3714,0x10500fd4d3713,0xff00f84d3712,0xfa00f34c3712,0xf400ed4c3711,0xe900e34b3710,0xe300de4b370f,0xdd00d84a370f,0xd800d34a370e,0xcc00c749370d,0xc600c249370c,0xbf00bb48360c,0xb900b648360b,0xac00aa47360a,0x9f009d463609,0x990098463608,0x91008f453608,0x8b008a453607,0x860085453606,0x7c007b443606,0x6b006a433605,0x650065433604,0x520052423603,0x3a003a413602,0x380038413601,0x3e3601,0x3d3601,0x3d3602,0x3c3503,0x3b3504,0x3b3505,0x3a3505,0x3a3506,0x393507,0x393508,0x383508,0x383509,0x37350a,0x36350b,0x36350c,0x35350c,0x35350d,0x34350d,0x34350e,0x33350f,0x333510,0x323410,0x323511]
  | 25 => #[0x313512,0x313412,0x303413,0x303414,0x2f3414,0x2f3415,0x2e3416,0x2e3417,0x2d3417,0x500032d3418,0x900062c3419,0xd00092b341a,0x11000b2b341b,0x15000e2a341c,0x29001c2a331d,0x37002a29341e,0x3c002d28331f,0x580048283320,0x5f004d273321,0x730061273322,0x650053263322,0x790066263323,0x8b0076263324,0x90007a253325,0xa00088253326,0x96007f243326,0xa6008d243327,0xb4009a243328,0xa9008f233228,0xb9009e233329,0xc500a723322a,0xca00ab22322b,0xd700b622322c,0xe300c122322d,0xe800c521322e,0xf400cf21322f,0x10000d9213230,0x10b00e2213231,0x10500dc203231,0x10e00e3203132,0x11900ec203133,0x12400f4203134,0x12e00fd203135,0x1390105203136,0x143010d203137,0x14b0111203038,0x14d0114203138,0x1520119213138,0x159011d213039,0x163012421303a,0x16d012b21303b,0x171012f22303b,0x17a013622303c,0x17f013923303c,0x188014023303d,0x185013c232f3d,0x18a0140242f3d,0x1930146242f3e,0x197014a252f3e,0x19a014d262f3e,0x1a30153262f3f,0x1a70156272f3f,0x1a50152272e3f,0x1a90155282e3f]
  | 26 => #[0x1ac0159292e3f,0x1b0015c2a2e3f,0x1b4015f2b2e3f,0x1b701622c2e3f,0x1b801612d2d3f,0x1bc01642e2d3f,0x1b701622f2d3e,0x1bb0165302d3e,0x1bf0168312d3e,0x1ba0166322d3d,0x1bb0166332c3d,0x1b70164342c3c,0x1bb0167352c3c,0x1be016a362c3c,0x1b60165362c3b,0x1ba0168372c3b,0x1b20164372c3a,0x1b60167382c3a,0x1b70166392b3a,0x1b00162392b39,0x1b301653a2b39,0x1ac01603a2b38,0x1af01633b2b38,0x1a8015f3b2b37,0x1ac01623c2b37,0x1a4015e3c2b36,0x1a801613d2b36,0x1a0015c3d2b35,0x1a4015f3e2b35,0x19d015b3e2b34,0x19b01583e2a34,0x19701573f2a33,0x1940156402a32,0x18d0151402a31,0x1900154412a31,0x1890150412a30,0x182014b412a2f,0x184014c42292f,0x186014e422a2f,0x17f014a422a2e,0x17d014742292e,0x17a014643292d,0x173014143292c,0x16c013d43292b,0x16f014044292b,0x168013b44292a,0x1620137442929,0x15e0136452928,0x156012f452827,0x150012a452826,0x1490125452825,0x1460124462824,0x13f0120462823,0x139011b462822,0x1320116462821,0x1310114462721,0x12c0111462820,0x125010c46281f,0x124010a46271f,0x11d010546271e,0x117010046271d,0x11000fb46271c,0x10a00f646271b,0x10300f146271a]
  | 27 => #[0xfd00ec462719,0xf600e6462718,0xf000e1462717,0xef00e0462617,0xe900db462616,0xe200d6462615,0xdc00d0462614,0xd600cb462613,0xcf00c6462612,0xc900c0452612,0xc300ba452611,0xbc00b5452610,0xb600af45260f,0xb600af45250f,0xb000a945250e,0xa2009c44250d,0x9b009744250c,0x95009144250b,0x8f008c44250a,0x86008243250a,0x80007d432509,0x790077432508,0x740072432507,0x670066422407,0x610060422506,0x5b005a422505,0x560055422404,0x450044412404,0x3f003e412403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3e2401,0x3e2402,0x3e2302,0x3d2303,0x3d2304,0x3c2304,0x3c2305,0x3c2306,0x3b2307,0x3a2308,0x392309,0x39230a,0x39220a,0x38220b,0x38220c,0x37220d,0x36220e,0x36220f,0x35220f,0x352210,0x352211,0x342211,0x332212,0x332112,0x332113,0x322114,0x322115,0x312115,0x312116,0x302117,0x2f2117]
  | 28 => #[0x2f2118,0x2e2119,0x2e211a,0x2d201a,0x2d201b,0x2c201c,0x2b201c,0x2b201d,0x2a201e,0x2a201f,0x29201f,0x292020,0x282020,0x282021,0x271f21,0x271f22,0x150006261f23,0x220010251f24,0x2d0017241f25,0x36001e231f26,0x3f0025221f27,0x5a003c221f28,0x530036221e28,0x5a003a211e29,0x60003f201e2a,0x6600431f1e2b,0x6d00481e1e2c,0x73004c1d1e2d,0x7900511c1e2e,0x73004b1c1d2e,0x85005a1c1d2f,0x79004f1b1d2f,0x8b005e1b1d30,0x8000541a1d30,0x9100621a1d31,0x860058191d31,0x970066191d32,0xa60072191d33,0x9d0069181d33,0x970063181c33,0xa60070181c34,0x9d0067171c34,0xac0073171c35,0xb10076161c36,0xbf0081161c37,0xb7007a151c37,0xb10074151b37,0xbf007e151b38,0xb70077141b38,0xc50081141b39,0xbc007a131b39,0xca0084131b3a,0xd7008e131b3b,0xd00087121b3b,0xca0081121a3b,0xd7008a121a3c,0xcf0084111a3c,0xdc008d111a3d,0xd50087101a3d,0xce008010193d,0xdb008910193e,0xe7009110193f,0xe1008a10183f,0xda008310173f]
  | 29 => #[0xda008111163f,0xe1008911173f,0xce007911163e,0xd6007f12163e,0xdd008513163e,0xd1007d13163d,0xca007513153d,0xd1007b14153d,0xc5007314153c,0xcd007915153c,0xc8007716153b,0xd0007d17153b,0xc9007617143b,0xc4007418143a,0xc00072191439,0xc800781a1439,0xbc00701a1438,0xc400771b1438,0xb8006f1b1437,0xb100671b1337,0xb9006e1c1337,0xb6006c1d1336,0xb2006b1e1335,0x9e005b1e1234,0xae006a1f1334,0xa40061201233,0xad0068211233,0xa10060211232,0x9e005f221231,0x9b005e231230,0x91005624112f,0x9b005e25112f,0x8e005525112e,0x99005d26112e,0x8c005426112d,0x96005d27112d,0x8a005427112c,0x88005428112b,0x86005329112a,0x7f004c29102a,0x7e004c2a1029,0x7c004d2b1028,0x6f00432b1027,0x6e00432c1026,0x66003d2d0f25,0x6d00442d1025,0x6d00452e1024,0x66003e2e0f24,0x5600322e0f23,0x66003f2f0f23,0x5700342f0f22,0x580035300f21,0x590038310f20,0x5a003a320f1f,0x540033320e1f,0x430026320e1e,0x46002a330e1d,0x31001a330e1c,0x49002e340e1c,0x36001f340e1b,0x3c0024350e1a,0x240012350e19,0x2d001a360e18,0x360e17]
  | 30 => #[0x2e001b370d17,0x80001370d16,0x200011380d15,0x380d14,0xe0005390d13,0x390d12,0x390c12,0x3a0d11,0x3a0c10,0x3a0c0f,0x3b0c0f,0x3b0c0e,0x3b0c0d,0x3c0c0d,0x3c0c0c,0x3c0c0b,0x3c0c0a,0x3d0b0a,0x3d0b09,0x3d0b08,0x3d0b07,0x3e0b07,0x3e0b06,0x3e0b05,0x3e0b04,0x3f0b03,0x3f0b02,0x3f0a02,0x3f0a01,0x3f0a00,0x400a00,0xb000b400a01,0x140014400902,0x1d001c400a03,0x250023400904,0x2c0029400905,0x340030400906,0x3b0036400907,0x42003b400908,0x480041400909,0x4f004640090a,0x4d004340080a,0x54004840080b,0x5a004c40080c,0x60005040080d,0x67005340080e,0x5700463f080e,0x5e004a3f080f,0x5b00453f070f,0x65004e3f0810,0x6c00523f0811,0x6f004f3f0712,0x7500523f0713,0x6f004c3e0714,0x76004f3e0715,0x7c00513e0716,0x8300543e0717,0x7200443d0617,0x7900463d0618,0x7f00483d0619,0x86004a3d061a,0x7a00443c061a,0x8100463c061b,0x8800483c061c]
  | 31 => #[0x8400453b061d,0x8a00473b061e,0x89003d3b051f,0x7e00383a051f,0x85003a3a0520,0x8c003c3a0521,0x810037390521,0x880039390522,0x840036380523,0x78002a380423,0x7f002c380424,0x7b002a370425,0x82002b370426,0x7f0029360427,0x86002b360428,0x7b0027350428,0x820029350429,0x770024340429,0x6a001934032a,0x66001733032b,0x6e001933032c,0x61001532032c,0x6a001732032d,0x5c001331032d,0x3e000731022e,0x66001531032e,0x61001330032f,0x35000530022f,0x1200002f022f,0x2b00032f0230,0x1e00012e0231,0x200002d0232,0x2c0233,0x2c0133,0x2b0134,0x2a0134,0x2a0135,0x290135,0x290136,0x290036,0x280136,0x280137,0x270037,0x270038,0x260038,0x250039,0x240039,0x24003a,0x23003a,0x23003b,0x22003b,0x21003b,0x21003c,0x20003c,0x1f003c,0x1f003d,0x1e003d,0x1d003d,0x1d003e,0x1c003e,0x1b003e,0x1a003f,0x19003f,0x18003f]
  | 32 => #[0x17003f,0x16003f,0x15003f,0x15003e,0x14003e,0x14003d,0x14003c,0x14003b,0x14003a,0x15013a,0x150139,0x150039,0x150138,0x150137,0x160137,0x160136,0x160236,0x160235,0x170235,0x170234,0x180234,0x180233,0x180333,0x190332,0x190232,0x190331,0x1a0331,0x1a0330,0x1b0330,0x1b032f,0x1c032e,0x1c042e,0x1c042d,0x1d042d,0x1d042c,0x1e042c,0x1e042b,0x1f042a,0x1f0429,0x200429,0x200428,0x200528,0x210527,0x220526,0x230525,0x230524,0x240624,0x240623,0x250622,0x250621,0x260621,0x270620,0x27061f,0x28061e,0x29061d,0x29071c,0x2a071c,0x2a071b,0x2b071a,0x2b0719,0x2c0719,0x2c0718,0x2d0717,0x2d0817]
  | 33 => #[0x2e0816,0x2e0715,0x2f0815,0x2f0814,0x300814,0x300813,0x310812,0x320811,0x320810,0x330910,0x33090f,0x34090e,0x35090d,0x35090c,0x36090c,0x37090b,0x37090a,0x380a0a,0x380a09,0x390908,0x390a08,0x3a0a07,0x3a0a06,0x3b0a05,0x3c0a04,0x3c0a03,0x3d0a03,0x3d0b02,0x3e0b01,0x3f0b00,0x400b00,0xc000b400b01,0x380038410b01,0x380038410b02,0x4f004f420b03,0x510050420b04,0x520050420c04,0x640061430c05,0x680064430c06,0x730070440c06,0x770072440c07,0x7b0075440c08,0x85007f450c08,0x890081450c09,0x96008b460c0a,0x97008d460d0a,0x9b0090460d0b,0xa60096470c0c,0xa70099470d0c,0xab009b470d0d,0xb600a3480d0e,0xba00a4480d0f,0xc500aa490d10,0xc900ab490d11,0xd500b64a0e12,0xd900b74a0e13,0xe400ba4b0e14,0xe800ba4b0e15,0xec00bb4b0e16,0xf200c24c0e16,0xf600c24c0e17,0xfa00c24c0e18,0x10400ca4d0e19,0x10500ca4d0f19]
  | 34 => #[0x10a00ca4d0f1a,0x10e00ca4d0f1b,0x11300ca4d0f1c,0x11c00d14e0f1d,0x12000d14e0f1e,0x12700d34e101f,0x12c00d34e1020,0x12e00d94f0f20,0x13500d94f1021,0x13900d94f1022,0x13e00d94f1023,0x14300d94f1024,0x14700d94f1025,0x14a00de4f1125,0x15200e0501126,0x14f00de4f1126,0x15700e0501127,0x15c00e0501128,0x16100e0501129,0x16600e050112a,0x16a00e050112b,0x16d00e950122b,0x17200ea50122c,0x17400e94f122d,0x17900e94f122e,0x17e00e94f122f,0x18600f44f1330,0x18800ea4f1231,0x18b00f44f1331,0x18d00f44e1332,0x19200f44e1333,0x19700f44e1334,0x19700fe4d1434,0x19d00fe4d1435,0x1a200fe4d1436,0x19f00fe4c1436,0x1a400fe4c1437,0x1a900fe4c1438,0x1a600fe4b1438,0x1aa01074b1538,0x1af01084b1539,0x1ac01074a1539,0x1b201074a153a,0x1af010749153a,0x1b4010749153b,0x1b1010748153b,0x1b8011047163c,0x1b5010f46163c,0x1bb011046163d,0x1b8010f45163d,0x1b8011744173d,0x1be011744173e,0x1ba010f44163e,0x1bb011743173e,0x1b8011642173e,0x1bb011541173f,0x1bf011e41183f,0x1bc011d40183f,0x1b9011c3f183f,0x1b6011a3e183f,0x1b201193d183f,0x1af01173c183f,0x1b3011f3c193f,0x1af011d3b193f]
  | 35 => #[0x1ac011c3a193f,0x1a8011a39193f,0x1a5011838193f,0x19e011738193e,0x1a2011d381a3e,0x19e011b371a3e,0x19b0119361a3e,0x1900115351a3d,0x18c0113341a3d,0x1900119341b3d,0x18c0116331b3d,0x1850114331b3c,0x1810111321b3c,0x179010e321b3b,0x175010b311b3b,0x16e0108311b3a,0x16d010b301c3a,0x1660107301c39,0x16101042f1c39,0x15a01002f1c38,0x15500fc2e1c38,0x14d00f82e1c37,0x14500f42e1c36,0x14800f92e1d36,0x14400f52d1d36,0x13c00f02d1d35,0x13300eb2d1d34,0x12600e12c1d33,0x11d00dc2c1d32,0x12000e02c1e32,0x11800da2c1e31,0x10f00d42c1e30,0x10000c92b1e2f,0xf600c22b1e2e,0xed00bb2b1e2d,0xe600b82b1f2c,0xdc00b02b1f2b,0xd200a82b1f2a,0xc700a02b1f29,0xcf00a72c1f29,0xc4009e2c1f28,0xb900952c1f27,0xae008c2c1f26,0xb1008f2c2026,0xa500862c2025,0x98007b2c2024,0x95007a2d2023,0x88006e2d2022,0x7a00622d2021,0x6a00532d2020,0x6b00562e211f,0x5900452e211e,0x4300322e211d,0x4000302f211c,0x1f00122f211b,0x2f211a,0x1c001030211a,0x302119,0x302118,0x302218,0x312217,0x312216,0x322215,0x322214]
  | 36 => #[0x332213,0x342210,0x342310,0x35230f,0x36230e,0x36230d,0x37230c,0x37230b,0x38230a,0x382309,0x392308,0x392408,0x3a2407,0x3b2406,0x3b2405,0x3c2404,0x3c2403,0x3d2403,0x3d2402,0x3e2400,0x3f2500,0x402500,0xe000e402501,0x390039412502,0x510050422503,0x560055422504,0x690068432505,0x790078442506,0x880086452507,0x8d008b452508,0x9b0098462509,0x9b0099462609,0xa900a547260a,0xae00aa47260b,0xb500b148260b,0xba00b648260c,0xc600c149260d,0xcc00c549260e,0xd200cc4a260e,0xd700d04a260f,0xdd00d64b260f,0xe200da4b2610,0xed00e44c2611,0xee00e54c2711,0xf800ee4d2712,0xfe00f34d2713,0x10300f84e2713,0x10800fc4e2714,0x11201054f2715,0x11c010d502716,0x1260116512717,0x12b011a512718,0x1350122522719,0x13b012752281a,0x13f012b53281a,0x144012e53271b,0x149013354281b,0x14e013754281c,0x157013e55281d,0x15d014255281e,0x166014956281f,0x16a014c57281f,0x16f0150572820,0x1780157582821]
  | 37 => #[0x17e015a582822,0x181015d592822,0x1880162592923,0x19101695a2924,0x199016f5b2925,0x19f01725b2926,0x1a801785c2927,0x1b0017d5d2928,0x1b601805d2929,0x1b901825e2929,0x1c001885e2a2a,0x1c7018a5f292b,0x1c9018d5f2a2b,0x1ce01905f2a2c,0x1d10192602a2c,0x1d70194602a2d,0x1df0199612a2e,0x1e5019b612a2f,0x1ee019f622a30,0x1f501a5622b31,0x1f701a7632b31,0x1fd01a9632b32,0x20601ac642b33,0x20b01ae642b34,0x21101b0642b35,0x21401b1652b35,0x21a01b3652b36,0x21f01b4652b37,0x22101b9652c37,0x22401ba662c37,0x22901bc662c38,0x22f01bd662c39,0x23501be662c3a,0x23b01c0662c3b,0x23d01c4662d3b,0x24301c6662d3c,0x24901c7662d3d,0x24f01c8662d3e,0x24d01c7652d3e,0x24f01cc652e3e,0x25501cd652e3f,0x25201cc642e3f,0x25001cb632e3f,0x24e01ca622e3f,0x25001cf622f3f,0x24e01ce612f3f,0x24b01cd602f3f,0x24901cc5f2f3f,0x24301ca5f2f3e,0x24001c95e2f3e,0x24201cd5e303e,0x24001cc5d303e,0x23701c85c303d,0x23501c75b303d,0x22c01c35a303c,0x22a01c259303c,0x22101be58303b,0x22201c158313b,0x22001bf57313b,0x21801b957303a,0x21901bd57313a,0x21701bb56313a,0x20e01b6553139,0x20401b1543138]
  | 38 => #[0x20201af533138,0x1f801aa523137,0x1f201a6523136,0x1ef01a4513136,0x1e801a1513135,0x1e701a1503235,0x1dd019b4f3234,0x1d401954e3233,0x1ca018e4d3232,0x1c001874c3231,0x1b901834c3230,0x1b601804b3230,0x1af017c4b322f,0x1ac01794a322f,0x1a501744a322e,0x1a601774a332e,0x19c016f49332d,0x19b016d49322d,0x192016748332c,0x18b016248332b,0x187015f47332b,0x180015a47332a,0x1790155473329,0x1760151463329,0x16f014c463328,0x1640143453327,0x15d013e453326,0x1520135443325,0x14a012f443324,0x14b0130443424,0x1400127433423,0x138011f433322,0x1390121433422,0x131011b433421,0x12d0116423421,0x1250110423420,0x11e010a42341f,0x11200ff41341e,0x10a00f941341d,0xfd00ed40341c,0xf600e740341b,0xee00e040341a,0xe600d9403419,0xde00d2403418,0xd800cc3f3518,0xd000c53f3517,0xc700bd3f3416,0xc800be3f3516,0xc000b63f3515,0xb700af3f3514,0xaf00a73f3513,0xa6009f3f3512,0x9d00963e3512,0x94008d3e3511,0x8a00853e3510,0x81007c3e350f,0x7700723e350e,0x6c00693e350d,0x62005e3e350c,0x5600533e350b,0x4a00483e350a,0x3c003a3e3509,0x2d002b3e3608,0x1500133e3607]
  | 39 => #[0x3e3606,0x3e3605,0x3f3604,0x3f3603,0x3f3602,0x3f3601,0x470047413604,0x8b008943370a,0xa800a444370d,0xbd00b845370f,0xd800d1463712,0xe500dd473713,0xeb00e3473714,0xf700ee483715,0xfe00f4483716,0x10a00ff493817,0x1110105493818,0x1100104493718,0x11c010f4a3819,0x12e011f4b381b,0x13901284c381c,0x13f012e4c381d,0x14a01374d381e,0x15401404e381f,0x15b01454e3820,0x165014e4f3821,0x16f0157503822,0x176015c503823,0x1800164513824,0x1830167523824,0x18a016c523825,0x1940174533826,0x19a0179533827,0x19e017d543927,0x1a50182543928,0x1ad0188553829,0x1ae018a553929,0x1b1018d563929,0x1b8019156392a,0x1c1019857392b,0x1cb019f58392c,0x1d401a659392d,0x1de01ad5a392e,0x1e401b15a392f,0x1e701b45b392f,0x1f701be5c3931,0x20201c65e3932,0x20901ca5e3933,0x20b01cc5f3933,0x21201d05f3934,0x21401d2603934,0x21d01d7613935,0x22801df623a36,0x22601dd623936,0x23101e5633a37,0x23a01ea643a38,0x24201ee653a39,0x24b01f3663a3a,0x25601f9683a3b,0x25f01fd693a3c,0x25301fb693b3a,0x24c01f9683c39,0x24301f4673c38,0x23a01ef663c37]
  | 40 => #[0x22901e5643c35,0x21901db633c33,0x21001d6623c32,0x20701d0613c31,0x1fe01c9603c30,0x1f501c35f3c2f,0x1ec01bc5e3c2e,0x1d301ab5c3c2b,0x1ca01a45b3c2a,0x1c0019c5a3c29,0x1b70195593c28,0x1ae018d583c27,0x1a40186573c26,0x19e0181573c25,0x1940179563c24,0x18a0171553c23,0x1810169543c22,0x170015b533c20,0x1660153523c1f,0x15c014a513c1e,0x1520141503c1d,0x14c013c503c1c,0x14101334f3c1b,0x12c011f4d3c19,0x3d3c06,0x3c3c09,0x2500223b3c0c,0x3d00393b3c0d,0x5b00563a3c10,0x6a00643a3c11,0x7700703a3c12,0x83007c3a3c13,0x9b0092393c16,0xa5009c393c17,0xb000a6393c18,0xba00af393c19,0xc400b8393c1a,0xce00c1393c1b,0xd800ca393c1c,0xe100d2393c1d,0xea00da393c1e,0xf300e3393c1f,0x10200f03a3c20,0x10b00f83a3c21,0x11401003a3c22,0x11c01073a3c23,0x125010e3a3c24,0x132011a3b3c25,0x13b01213b3c26,0x14301283b3c27,0x14b012f3b3c28,0x15001333c3c28,0x158013a3c3c29,0x16001403c3c2a,0x16c014b3d3c2b,0x17401513d3c2c,0x17c01573d3c2d,0x180015b3e3c2d,0x18801613e3c2e,0x18c01653f3c2e,0x194016b3f3c2f,0x19c01713f3c30,0x1a00174403c30,0x1a7017a403c31]
  | 41 => #[0x1b20183413c32,0x1ba0188413c33,0x1bd018b423c33,0x1c3018e423b34,0x1c50190423c34,0x1cf0198433c35,0x1ce0196433b35,0x1da01a0443c36,0x1d9019e443b36,0x1db01a0453b36,0x1e301a5453b37,0x1ed01ad463b38,0x1f001af473b38,0x1f801b4473b39,0x1fa01b6483b39,0x20201bb483b3a,0x20401bd493b3a,0x20c01c1493b3b,0x20f01c44a3b3b,0x21101c64b3b3b,0x21801ca4b3b3c,0x21b01cc4c3b3c,0x22701d44e3b3d,0x22a01d64f3b3d,0x23601de513b3e,0x23901e0523b3e,0x24701e9553b3f,0x24c01eb583a3f,0x24f01ec593a3f,0x25101ee5a3a3f,0x24a01eb5a3a3e,0x24c01ed5b3a3e,0x24f01ee5c3a3e,0x24801eb5c3a3d,0x24a01ed5d3a3d,0x24301ea5d3a3c,0x23d01e65d3a3b,0x23f01e85e3a3b,0x23801e55e3a3a,0x23001df5e3939,0x23201e25e3a39,0x22a01dc5e3938,0x22c01de5f3938,0x22501da5f3937,0x21f01d75f3936,0x1fc01c35e3931,0x1f501bf5e3930,0x1f301bd5d3930,0x1ec01b95d392f,0x1e601b55d392e,0x1e001b15d392d,0x1d601aa5c392c,0x1cf01a45c382b,0x1c6019d5b382a,0x1c001995b3829,0x1b0018e5a3827,0x1aa01895a3826,0x1a10182593825,0x1910176583823,0x182016a573821,0x169015555381e,0x168015455371e,0x13f0131523719,0x10a01024e3713]
  | 42 => #[0xa700a5473609,0x313413,0x900062d3419,0xd00092c341a,0x2300182b341c,0x4e003f2a341e,0x51004229331f,0x6e005c283321,0x850071273323,0x9b0084263325,0xaf0095253327,0xb20097243228,0xc200a6243329,0xcc00af24322a,0xd200b223322b,0xde00bd23322c,0xea00c723322d,0xef00cb22322e,0xfb00d522322f,0x10600de223230,0x11100e7223231,0x11900ed223132,0x12400f6223133,0x12e00fe223134,0x1390106223135,0x143010e223136,0x14d0116223137,0x154011a223038,0x156011d223138,0x15e0121223039,0x1620125233039,0x16c012c23303a,0x175013323303b,0x17a013724303b,0x183013d24303c,0x187014125303c,0x190014725303d,0x18e0144252f3d,0x1920147262f3d,0x19e0150272f3e,0x1a20153282f3e,0x1af015c292f3f,0x1bb01652d2e3f,0x1be01682e2e3f,0x1c2016b2f2e3f,0x1c001672f2d3f,0x1c3016a302d3f,0x1c7016d312d3f,0x1c2016b322d3e,0x1c6016e332d3e,0x1c90170342d3e,0x1c1016c342d3d,0x1c5016f352d3d,0x1c2016b352c3d,0x1c6016e362c3d,0x1c2016d372c3c,0x1c5016f382c3c,0x1c1016e392c3b,0x1c401713a2c3b,0x1bd016c3a2c3a,0x1c0016f3b2c3a,0x1be016c3b2b3a,0x1ba016a3c2b39,0x1b301663c2b38]
  | 43 => #[0x1b701693d2b38,0x1b301683e2b37,0x1af01673f2b36,0x1ab0166402b35,0x1a40161402b34,0x1a2015e402a34,0x1a60161412a34,0x19f015d412a33,0x19b015b422a32,0x1940157422a31,0x197015a432a31,0x1900156432a30,0x1890151432a2f,0x18b015244292f,0x18d0154442a2f,0x1860150442a2e,0x184014d44292e,0x17d014944292d,0x181014c45292d,0x17a014845292c,0x173014345292b,0x170014246292a,0x169013e462929,0x1620139462928,0x15a0132462827,0x15e0136472827,0x1570131472826,0x151012d472825,0x14a0128472824,0x1440123472823,0x13d011f472822,0x137011a472821,0x1350118472721,0x1340119482820,0x12e011448281f,0x12d011348271f,0x126010e48271e,0x120010948271d,0x11a010448271c,0x115010047271c,0x11300ff48271b,0x10800f647271a,0x10200f1472719,0xfb00ec472718,0xf500e7472717,0xf400e5472617,0xee00e0472616,0xe800db472615,0xe200d6472614,0xc900c1462611,0xc300bc462610,0xbd00b646260f,0xa900a445250d,0xa4009f45250c,0x890087442509,0x730071432407,0x390039412402,0x3d2302,0x3b2306,0x3a2307,0x38220a,0x37220c,0x322113,0x302116]
  | 44 => #[0x2e2118,0x2d211a,0x2c201b,0x2a201d,0x272021,0x261f22,0x251f23,0x241f24,0x231f25,0x221f26,0x47002b211f28,0x3f0024211e28,0x47002a201e29,0x4f00301f1e2a,0x5600351e1e2b,0x5e003b1d1e2c,0xe8008e12173f,0xe4008a14163e,0xd8008314163d,0xd8008115153d,0xd4007f16153c,0xdb008517153c,0xd7008318153b,0xd0007b18143b,0xcc007a19143a,0xd0007e1b1439,0xcc007d1c1438,0xc000751c1437,0xc100741d1337,0xc9007a1e1337,0xbe00731e1336,0xc600791f1336,0xba00721f1335,0xc20078201335,0xb00069201234,0xb70070201334,0xbf0077211334,0xb6006f221233,0xb3006e231232,0xa70066231231,0xb0006d241231,0xa40066241230,0xad006d251230,0xa4006526112f,0xa2006527112e,0xa0006528112d,0x94005d28112c,0x9e006529112c,0x92005c29112b,0x9c00652a112b,0x91005c2a112a,0x8a00552a102a,0x8900562b1029,0x93005e2c1029,0x8800562c1028,0x8700572d1027,0x7a004e2d1026,0x8600582e1026,0x7400482e0f25,0x8500592f1025,0x7900502f1024,0x7300492f0f24,0x74004b300f23,0x74004c310f22]
  | 45 => #[0x670043310f21,0x680045320f20,0x690047330f1f,0x640041330e1f,0x560036330e1e,0x58003a340e1d,0x5b003e350e1c,0x4d0032350e1b,0x510037360e1a,0x41002a360e19,0x460030370e18,0x350022370e17,0x470031380d17,0x370023380d16,0x3f002c390d15,0x2d001d390d14,0x2400173a0d12,0x1d00103a0c12,0x3200253b0d11,0x16000c3b0c10,0x14000b3c0c0e,0x3d0c0b,0x3d0c0a,0x3e0b08,0x3f0b04,0x3000293f0909,0x3a00313f090a,0x37002e3f080a,0x4000353f080b,0x48003b3f080c,0x5000413f080d,0x5500413e0810,0x5d00463e0811,0x6100453e0712,0x6800483e0713,0x6100413d0714,0x6900453d0715,0x7000493d0716,0x77004c3d0717,0x65003b3c0617,0x6c003e3c0618,0x7300413c0619,0x6e003c3b061a,0x75003f3b061b,0x7d00423b061c,0x71003b3a061c,0x78003e3a061d,0x8000413a061e,0x72003239051f,0x7a0035390520,0x760032380521,0x7d0034380522,0x71002e370522,0x790031370523,0x6c0025370423,0x670022360424,0x6f0025360425,0x62001f350425,0x6b0022350426,0x730024350427,0x67001f340427,0x6f0022340428,0x62001c330428,0x6b001f330429]
  | 46 => #[0x4e000f32032a,0x47000d31032b,0x53001031032c,0x41000a30032c,0x4d000e30032d,0x2f022e,0x47000c2f032e,0x41000a2e032f,0x2e022f,0x2d0230,0x2d0231,0x2c0231,0x2b0232,0x2b0233,0x2a0133,0x290134,0x280134,0x280135,0x270136,0x270036,0x260136,0x260137,0x250037,0x250038,0x240038,0x230039,0x22003a,0x21003a,0x20003b,0x1f003b,0x1e003c,0x1d003c,0x1c003d,0x1b003d,0x1a003e,0x19003e,0x14003f,0x13003d,0x13003c,0x14013a,0x140139,0x140138,0x2f0715,0x310813,0x320812,0x330810,0x34090f,0x8d0083450c0a,0x9e008f460c0c,0xaf009d470d0e,0xbf00a6480d10,0xcf00b2490e12,0xde00b74a0e14,0xe200b84a0e15,0xf100bb4b0e17,0xf500bb4b0e18,0xff00c24c0e19,0x10000c64c0f19,0x10500c74c0f1a,0x10900c74c0f1b,0x11700ca4d0f1d,0x11c00ca4d0f1e,0x12300d24d101f,0x12700d24d1020]
  | 47 => #[0x12900d14e0f20,0x13000d34e1021,0x13500d34e1022,0x13a00d34e1023,0x13f00d34e1024,0x14300d34e1025,0x14600de4e1125,0x14b00de4e1126,0x15000de4e1127,0x15400de4e1128,0x15900de4e1129,0x15e00de4e112a,0x16300de4e112b,0x16600e94e122b,0x16b00e94e122c,0x17000e94e122d,0x17200e94d122e,0x17700e94d122f,0x17f00f34d1330,0x18100e94d1231,0x18400f44d1331,0x18600f34c1332,0x18b00f34c1333,0x19100f44c1334,0x18d00f34b1334,0x19100fd4b1434,0x19600fd4b1435,0x19800fd4a1436,0x19e00fd4a1437,0x19b00fd491437,0x1a000fd491438,0x1a10106481538,0x1a60106481539,0x1a9010647153a,0x1a6010546153a,0x1ab010646153b,0x1a8010545153b,0x1b2010e45163c,0x1af010e44163c,0x1b2010d43163d,0x1af010c42163d,0x1b3011542173d,0x1b6011541173e,0x1b2010c41163e,0x1b3011440173e,0x1af01123f173e,0x1b201123e173f,0x1ab01163b183f,0x1a801143a183f,0x1a1011637193f,0x19e011536193f,0x193011135193e,0x1970117351a3e,0x1930115341a3e,0x18f0113331a3e,0x1880110331a3d,0x184010e321a3d,0x1840111311b3d,0x17d010e311b3c,0x179010c301b3c,0x16d01052f1b3b,0x16901022e1b3b,0x16100ff2e1b3a,0x16501042e1c3a]
  | 48 => #[0x16001012d1c3a,0x15800fd2d1c39,0x15100f92d1c38,0x14c00f52c1c38,0x14400f12c1c37,0x13c00ec2c1c36,0x13f00f12c1d36,0x13a00ed2b1d36,0x13200e82b1d35,0x12900e22b1d34,0x11b00d82a1d33,0x11200d32a1d32,0x11500d72a1e32,0x10c00d12a1e31,0x10300ca2a1e30,0xfa00c32a1e2f,0xf000bd2a1e2e,0xe600b52a1e2d,0xdf00b22a1f2c,0xd500aa2a1f2b,0xca00a12a1f2a,0xbf00982a1f29,0xb4008f2a1f28,0xa800852a1f27,0xa500842b1f26,0xa800872b2026,0x9b007d2b2025,0x8e00712b2024,0x8000652b2023,0x8b00702c2023,0x7d00632c2022,0x6d00552c2021,0x5b00452c2020,0x5b00472d211f,0x4600332d211e,0x2700182d211d,0x2200142e211c,0x2e211b,0x2f2119,0x302217,0x312215,0x322213,0x332211,0x34230f,0x35230e,0x35230d,0x36230c,0x392407,0x3a2406,0x380038412501,0x740073442505,0x960094462508,0x161014556281e,0x196016c5a2925,0x1ad017b5c2928,0x1c401885e292b,0x1dd0197602a2e,0x1eb019d612a30,0x1fb01a7622b32,0x20301ab632b33,0x20901ad632b34,0x21701b2642b36,0x21f01b8642c37,0x22701ba652c38]
  | 49 => #[0x22d01bc652c39,0x23301bd652c3a,0x23901bf652c3b,0x23b01c3652d3b,0x24101c5652d3c,0x24701c6652d3d,0x24401c5642d3d,0x24a01c6642d3e,0x24c01cb642e3e,0x24a01ca632e3e,0x24c01c9612e3f,0x24701cb5e2f3f,0x24501c95d2f3f,0x23e01c85d2f3e,0x23c01c65c2f3e,0x23e01ca5c303e,0x23b01c95b303e,0x23201c55a303d,0x23001c459303d,0x22e01c258303d,0x22701c058303c,0x22501be57303c,0x21c01ba56303b,0x21b01bc55313b,0x21201b655303a,0x21201b754313a,0x20801b2533139,0x20601b0523139,0x1ff01ad523138,0x1fc01ab513138,0x1f301a6503137,0x1ec01a2503136,0x1e901a04f3136,0x1e3019c4f3135,0x1e1019d4e3235,0x1d701964d3234,0x1ce01904c3233,0x1c7018c4c3232,0x1c401894b3232,0x1ba01824a3231,0x1b3017e4a3230,0x1b0017b493230,0x1a9017649322f,0x19f016f48322e,0x1a0017148332e,0x199016c48332d,0x194016747322d,0x195016947332d,0x18b016146332c,0x184015c46332b,0x179015345332a,0x172014e453329,0x16e014b443329,0x1670145443328,0x1600140443327,0x1550136433326,0x14d0131433325,0x146012b433324,0x1420127423324,0x1430128423424,0x13c0123423423,0x133011b423322,0x1300118413422,0x1280112413421]
  | 50 => #[0x121010c413420,0x11c0107403420,0x115010140341f,0x10d00fb40341e,0x10500f440341d,0xff00ee3f341d,0xf800e83f341c,0xf000e13f341b,0xe800da3f341a,0xe000d33f3419,0xd000c53e3418,0xd100c63e3518,0xc900be3e3517,0xc000b53e3416,0xc000b63e3516,0xb800ae3e3515,0xaf00a63e3514,0xa6009e3e3513,0x7f007a3d3510,0x5e005a3d350d,0x3e3604,0x3e3603,0x40003f413303,0x470046413404,0x6b0069423407,0x8a008843340a,0x9a009744340b,0xa1009d44340c,0xa700a344340d,0xb600b145340e,0xbc00b745340f,0xca00c4463410,0xd000c9463411,0xd700d0463512,0xdd00d6473512,0xe300db473413,0xe400dc473513,0xf000e7483514,0xf600ed483515,0x10200f7493516,0x10900fd493517,0x11401074a3518,0x11a010d4a3519,0x11f01114b3519,0x12601174b351a,0x13001204c351b,0x13701264c351c,0x141012f4d351d,0x14801344d351e,0x14c01384e351e,0x152013d4e351f,0x15c01464f3520,0x15d01474f3620,0x167014f503621,0x16e0154503622,0x1710158513622,0x178015d513623,0x1820165523624,0x18b016d533625,0x1920171533626,0x1950175543626,0x19b0179543627,0x19f017c553627,0x1a50181553628]
  | 51 => #[0x1af0188563629,0x1b8018f57362a,0x1be019357362b,0x1c1019658362b,0x1c8019a58362c,0x1cb019d59362c,0x1d101a159362d,0x1d201a359372d,0x1d501a55a372d,0x1db01a95a372e,0x1de01ac5b372e,0x1e501b05b372f,0x1ee01b65c3730,0x1f101b85d3730,0x1f701bc5d3731,0x20001c25e3732,0x20901c85f3733,0x21201cd603734,0x21b01d2613735,0x22401d8623736,0x22d01dc633737,0x22e01df633837,0x23401e2633838,0x23501e1643738,0x23701e4643838,0x24001e9653839,0x24801ed66383a,0x25101f167383b,0x25301f368383b,0x25a01f568383c,0x25c01f669383c,0x26501fa6a383d,0x26b01fc6a383e,0x26d01fd6b383e,0x24e01f5673a3a,0x24501f0663a39,0x23c01eb653a38,0x23501e8653a37,0x23301e6643a37,0x22d01e3643a36,0x22401de633a35,0x22501e0633b35,0x22201de623b35,0x21b01d8623a34,0x21c01db623b34,0x21301d5613b33,0x20a01cf603b32,0x20101c95f3b31,0x1f801c35e3b30,0x1ef01bc5d3b2f,0x1e801b85d3b2e,0x1e501b65c3b2e,0x1df01b25c3b2d,0x1dc01af5b3b2d,0x1d601ab5b3b2c,0x1d301a85a3b2c,0x1cc01a45a3b2b,0x1c3019d593b2a,0x1b90195583b29,0x1b0018e573b28,0x1a60186563b27,0x1a00181563b26,0x19d017e553b26,0x196017a553b25]
  | 52 => #[0x18d0172543b24,0x1830169533b23,0x17c0164533b22,0x1790161523b22,0x172015c523b21,0x1680153513b20,0x15e014b503b1f,0x15401424f3b1e,0x14d013c4f3b1d,0x14301334e3b1c,0x13d012e4e3b1b,0x138012a4d3b1b,0x13301254d3c1a,0x127011a4c3b19,0x11d01114b3c18,0x116010b4b3c17,0x10a01004a3b16,0x10b01014a3c16,0x10400fb4a3c15,0xff00f6493c15,0xf900f0493c14,0xed00e5483c13,0xe600df483c12,0xda00d3473c11,0xd300cd473c10,0xc600c1463c0f,0xb800b4453c0e,0xb200ae453c0d,0x9c0099443c0b,0x850083433c09,0x6c006b423c07,0x4f004f413c05,0x3f3c01,0x3e3c04,0x3d3c07,0xa00083c3c0a,0x2e002c3c3c0b,0x4e004a3b3c0e,0x5d00593b3c0f,0x6a00653b3c10,0x8e00873a3c14,0x9900913a3c15,0xa4009b3a3c16,0xae00a53a3c17,0xb800ae3a3c18,0xc200b73a3c19,0xcc00c03a3c1a,0xd500c83a3c1b,0xde00d03a3c1c,0xe800d93a3c1d,0xee00df3b3c1d,0xf700e73b3c1e,0xff00ee3b3c1f,0x10800f63b3c20,0x11100fd3b3c21,0x11901053b3c22,0x122010c3b3c23,0x12701113c3c23,0x12f01183c3c24,0x137011f3c3c25,0x14001263c3c26,0x144012a3d3c26,0x14c01313d3c27,0x15401383d3c28]
  | 53 => #[0x16101423e3c29,0x16901493e3c2a,0x171014f3e3c2b,0x17501533f3c2b,0x17d01593f3c2c,0x184015f3f3c2d,0x1880163403c2d,0x1900169403c2e,0x194016c413c2e,0x19b0172413c2f,0x1a30177413c30,0x1a6017a423c30,0x1ae0180423c31,0x1b90188433c32,0x1c0018e433c33,0x1c30190443c33,0x1cb0196443c34,0x1d5019e453c35,0x1d801a0463c35,0x1e001a5463c36,0x1e301a8473c36,0x1ea01ad473c37,0x1ed01af483c37,0x1f401b4483c38,0x1f701b6493c38,0x1ff01bb493c39,0x20101bd4a3c39,0x20b01c44b3c3a,0x21501ca4c3c3b,0x21801cc4d3c3b,0x22201d34e3c3c,0x22401d54f3c3c,0x22b01d94f3c3d,0x22e01db503c3d,0x23001dd513c3d,0x23a01e2523c3e,0x23d01e4533c3e,0x23f01e6543c3e,0x24f01f1583c3f,0x25201f2593c3f,0x25401f45a3c3f,0x25301f15a3b3f,0x25601f65b3c3f,0x25501f35b3b3f,0x25201f45c3c3e,0x25001f15c3b3e,0x25301f35d3b3e,0x24c01f05d3b3d,0x24e01f15e3b3d,0x24701ee5e3b3c,0x24a01f05f3b3c,0x24301ed5f3b3b,0x23c01ea5f3b3a,0x23501e65f3b39,0x22f01e35f3b38,0x23101e5603b38,0x22801df5f3b37,0x22101dc5f3b36,0x21b01d85f3b35,0x21401d45f3b34,0x20e01d15f3b33,0x20701cd5f3b32,0x20501cb5e3b32,0x1fe01c75e3b31]
  | 54 => #[0x1fd01c55e3a31,0x1f001bd5e3a2f,0x1ed01ba5d3a2f,0x1e701b65d3a2e,0x1e101b25d3a2d,0x1d701ac5c3a2c,0x1d101a75c3a2b,0x1c801a05b3a2a,0x1c2019c5b3a29,0x1b801955a3a28,0x1b201915a3a27,0x1ac018c5a3a26,0x1a90189593a26,0x1a30185593a25,0x199017d583a24,0x1930178583a23,0x1890170573a22,0x183016c573a21,0x17a0164563a20,0x170015c553a1f,0x16a0157553a1e,0x150014053391b,0x1360129513918,0x12c0120503917,0x126011b503916,0x11b01114f3915,0x20001313713,0x16000f2e3717,0x1a00122d3718,0x1f00152d3719,0x2300182c371a,0x27001a2b371b,0x3100262b371c,0x36002a2a361d,0x5400452a361e,0x5a004b29361f,0x6f005f293620,0x750063283621,0x860074283622,0x8c0078273623,0x9c0087273624,0xa1008b263625,0xaf0098263626,0xbd00a5263627,0xb5009c253627,0xc200a9253628,0xcf00b4253629,0xd400b824362a,0xd300b624352a,0xdf00c124352b,0xeb00cb24352c,0xf600d524352d,0xfc00d923352e,0x10700e223352f,0x11200eb233530,0x11d00f4233531,0x12700fd233532,0x1320105233533,0x1300103233433,0x13c010d233534,0x1440113233435,0x14e011b233436,0x1580122233437,0x15c0126243437]
  | 55 => #[0x166012e243438,0x1700135243439,0x17d013f25343a,0x17b013d25333a,0x186014625343b,0x184014325333b,0x188014726333b,0x192014d26333c,0x196015127333c,0x19e015727333d,0x1a2015a28333d,0x1af016329333e,0x1b001642a323e,0x1b301672a333e,0x1b401672b323e,0x1c0016f2c323f,0x1c401722d323f,0x1c701752e323f,0x1cb01782f323f,0x1ce017b30323f,0x1cc017830313f,0x1d0017a31313f,0x1d3017d32313f,0x1d6018033313f,0x1d2017e34313e,0x1d5018135313e,0x1d8018436313e,0x1d6018036303e,0x1d4018237313d,0x1d2017e37303d,0x1d5018138303d,0x1d9018439303d,0x1d1017f39303c,0x1d401823a303c,0x1d801853b303c,0x1d001813b303b,0x1d301833c303b,0x1cc017f3c303a,0x1cf01823d303a,0x1d101813e2f3a,0x1c9017d3e2f39,0x1cd01803f2f39,0x1c5017c3f2f38,0x1c9017e402f38,0x1c1017a402f37,0x1bd0178412f36,0x1b90177422f35,0x1b20172422f34,0x1b30172432e34,0x1ac016e432e33,0x1af0170442e33,0x1a8016c442e32,0x1a10168442e31,0x1a4016a452e31,0x19d0166452e30,0x1960161452e2f,0x1990164462e2f,0x1920160462e2e,0x18a0159462d2d,0x1870157472d2c,0x1800153472d2b,0x179014e472d2a,0x176014d482d29,0x16f0148482d28]
  | 56 => #[0x1680143482d27,0x161013f482d26,0x15b013a482d25,0x15a0138482c25,0x1570137492c24,0x1500132492c23,0x14a012d492c22,0x1430128492c21,0x13d0123492c20,0x136011e492c1f,0x1300119492c1e,0x1290114492c1d,0x123010f492c1c,0x122010e492b1c,0x1170104482b1b,0x11000ff482b1a,0x10a00fa482b19,0x10400f5482b18,0xfd00f0482b17,0xf700ea482b16,0xf100e5482b15,0xeb00e0472b15,0xe500da472b14,0xdf00d5472b13,0xd800d0472b12,0xd800cf472a12,0xcb00c4462a11,0xc500be462a10,0xbf00b9462a0f,0xb900b3462a0e,0xac00a7452a0d,0xa500a1452a0c,0x9f009c452a0b,0x91008e442a0a,0x90008d44290a,0x8b0088442a09,0x6f006d432906,0x390039412902,0x3b2805,0x392808,0x37270b,0x35270e,0x34270f,0x322712,0x312613,0x302614,0x2f2616,0x2d2617,0x2d2618,0x2c2619,0x2c261a,0x2b251a,0x2b251b,0x29251c,0x29251d,0x28251e,0x27251f,0x262520,0x262521,0x252421,0x252522,0x242423,0x232424,0x150007222425]
  | 57 => #[0x10400b0111d3f,0xff00aa111c3f,0x10500af121c3f,0x10000ad131c3e,0x10600b2141c3e,0x10100ac141b3e,0xfc00a9151b3d,0x10200af161b3d,0xf700a7161b3c,0xfe00ac171b3c,0xff00ab181a3c,0xf400a4181a3b,0xfa00a9191a3b,0xf600a71a1a3a,0xf100a51b1a39,0xf800ab1c1a39,0xf300a51c1939,0xe8009e1c1938,0xef00a31d1938,0xe4009c1d1937,0xeb00a11e1937,0xf100a71f1937,0xe700a01f1936,0xed00a5201936,0xe3009e201935,0xe900a4211935,0xda0097211834,0xe1009d221834,0xde009b231833,0xda009a241832,0xd00093241831,0xd70099251831,0xd40098261830,0xc5008b26172f,0xcc009127172f,0xd4009828172f,0xc9009128172e,0xc7009029172d,0xc4008f2a172c,0xc0008a2a162c,0xc1008e2b172b,0xbb00892c162a,0xb100812c1629,0xb900892d1629,0xaf00812d1628,0xb700882e1628,0xad00812e1627,0xab00812f1626,0x9d00742f1525,0xa6007c301525,0x9b0074301524,0xa5007d311524,0x9a0075311523,0x990075321522,0x8e006d321521,0x990076331521,0x8e006e331520,0x980077341520,0x8e006f34151f,0x8a006b34141f,0x8a006c35141e,0x80006435141d,0x74005b35141c,0x80006636141c]
  | 58 => #[0x75005d36141b,0x77005f37141a,0x6b0056371419,0x6d0059381418,0x61004f381417,0x5e004b381317,0x6d0059391317,0x620050391316,0x550045391315,0x6500543a1315,0x5a004a3a1314,0x4d003f3a1313,0x5300463b1312,0x5000433b1212,0x46003a3b1311,0x4b00403c1210,0x3e00343c120f,0x2e00263c120e,0x3b00333d120d,0x2c00253d120c,0x1600113d120b,0x3d120a,0x1900153e1109,0x3e1108,0x3f1105,0x3f1104,0x3f0f02,0x3f1003,0x3f0f04,0x3f0f05,0xf000d3f0f06,0x22001f3f0f07,0x2f002b3f0f08,0x2800223e0f0a,0x2500203e0e0a,0x33002d3e0e0b,0x3f00373e0e0c,0x4900403e0e0d,0x5300483e0e0e,0x3f00353d0e0e,0x4a003e3d0e0f,0x5400473d0e10,0x5e004f3d0e11,0x5800473c0e12,0x5500443c0d12,0x5f004c3c0d13,0x6800533c0d14,0x63004d3b0d15,0x6d00543b0d16,0x76005b3b0d17,0x65004a3a0c17,0x7200563a0d18,0x7b005d3a0d19,0x6a004c390c19,0x740053390c1a,0x71004f380c1b,0x7b0056380c1c,0x84005c380c1d,0x820058370c1e,0x860058370b1f,0x7a004e360b1f,0x840054360b20,0x820051350b21,0x8b0057350b22]
  | 59 => #[0x80004f340b22,0x8a0055340b23,0x890052330b24,0x920058330b25,0x880050320b25,0x810047320a25,0x8a004d320a26,0x89004b310a27,0x930050310a28,0x890049300a28,0x92004e300a29,0x8800472f0a29,0x8900432f092a,0x92004d2f0a2a,0x92004b2e0a2b,0x8800412e092b,0x8800402d092c,0x87003e2c092d,0x9200432c092e,0x87003d2b092e,0x9200422b092f,0x87003b2a092f,0x7a00302a082f,0x7a002f290830,0x850035290831,0x7a002e280831,0x850033280832,0x7a002d270832,0x850032270833,0x680020260733,0x7a002c260833,0x7a002b250834,0x68001f250734,0x68001e240735,0x590017230735,0x68001e230736,0x590017220736,0x68001d220737,0x5a0016210737,0x380008210637,0x4d000f210638,0x370008200638,0x3700081f0639,0x1000001e0639,0x3700081e063a,0x1000001d063a,0x1100001c063b,0x1c053b,0x1b053b,0x1b053c,0x1a053c,0x19043c,0x19043d,0x18043d,0x17043e,0x16043e,0x15033e,0x15033f,0x14033f,0x13033f,0x13023f,0x12023f,0x12013f,0x11013f]
  | 60 => #[0x11013e,0x10003e,0x10013e,0x10003d,0x11003d,0x11003c,0x310213,0x320212,0x34030f,0x35020d,0x37030b,0x38030a,0x3a0407,0x390038410503,0x53004f420605,0x680061430607,0x7a0070440609,0x8b007d45060b,0x9c008946070d,0xa0008946070e,0xab009447070f,0xaf0094470710,0xb30094470711,0xba009e480711,0xbd009e480712,0xbf009e480812,0xc3009e480813,0xcb00a8490714,0xcd00a8490814,0xd100a8490815,0xd500a8490816,0xd900a8490817,0xe300b14a0818,0xe700b14a0819,0xe900b14a0919,0xed00b14a091a,0xf100b14a091b,0xfb00b94b091c,0xff00b94b091d,0x10300b94b091e,0x10a00b94b0a1f,0x10e00b94b0a20,0x10b00b94b0920,0x11300b94b0a21,0x11700b94b0a22,0x11b00b94b0a23,0x11f00b94b0a24,0x12400b94b0a25,0x12800b94b0b25,0x12c00b94b0b26,0x13000b94b0b27,0x13500b94b0b28,0x13900b94b0b29,0x13e00b94b0b2a,0x14200b94b0b2b,0x14300b14a0c2b,0x14700b14a0c2c,0x14c00b14a0c2d,0x15000b14a0c2e,0x15500b14a0c2f,0x15100a8490c2f,0x15b00b0490d30,0x15b00a8490c31,0x15f00b0490d31]
  | 61 => #[0x16100b0480d32,0x16500b0480d33,0x16700b0470d34,0x16c00bc470e34,0x17100bc470e35,0x16d00bc460e35,0x17200bc460e36,0x17400bc450e37,0x17900bc450e38,0x17500bb440e38,0x17b00c7440f38,0x17c00c6430f39,0x17e00c6420f3a,0x17b00c6410f3a,0x18000c6410f3b,0x18600d141103b,0x18200d040103b,0x17d00c6400f3b,0x18800d140103c,0x18400d03f103c,0x18000cf3e103c,0x18600d03e103d,0x18200cf3d103d,0x18800d93d113d,0x18a00d93c113e,0x18600d83b113e,0x18200d73a113e,0x18400d639113f,0x18600df38123f,0x18200dd37123f,0x17e00dc36123f,0x18000e335133f,0x17700d934123f,0x17c00e234133f,0x17800e033133f,0x17400de32133f,0x17000dc31133f,0x17500e531143f,0x17100e330143f,0x16a00e130143e,0x16600de2f143e,0x16200dc2e143e,0x15b00da2e143d,0x15b00df2d153d,0x15700dc2c153d,0x14b00d62b153c,0x13e00d02a153b,0x14300d72a163b,0x13e00d429163b,0x13600d029163a,0x12e00cc291639,0x12900c8281639,0x12e00cf281739,0x12500ca281738,0x12100c4281638,0x11d00c6281737,0x11700c1271737,0x10f00bc271736,0x10600b7271735,0x10a00bd271835,0x10100b7271834,0xf200ac261833,0xe800a6261832,0xde009f261831]
  | 62 => #[0xd8009d261930,0xcd009526192f,0xc2008d26192e,0xb7008526192d,0xbf008c27192d,0xb4008427192c,0xa8007a27192b,0xa00075271a2a,0x93006b271a29,0x84005f271a28,0x8f0069281a28,0x81005d281a27,0x710050281a26,0x600041281a25,0x5c003f291a24,0x610045291b24,0x4d0033291b23,0x30001b291b22,0x4900302a1b22,0x2b00172a1b21,0x2a1b20,0x2b1b1f,0x2b1b1e,0x2c1b1d,0x2c1c1d,0x2c1c1c,0x2d1c1b,0x2d1c1a,0x2e1c19,0x2e1c18,0x2f1c17,0x301c16,0x301d15,0x311d14,0x311d13,0x321d12,0x321d11,0x341d0e,0x361e0b,0x371e0a,0x381e08,0x3a1f05,0x740073442005,0xdb00d34b210f,0xeb00e04c2111,0xf600ea4d2212,0x10000f34e2213,0x1190108502216,0x1680145562420,0x176014f572422,0x18d015d592425,0x1a5016d5b2528,0x1ae01725c2529,0x1b401745c252a,0x1bc01785d252b,0x1c2017b5d252c,0x1ca017f5e252d,0x1d001805e252e,0x1d801845f252f,0x1da01885f262f,0x1df018a5f2630,0x1e2018c602630,0x1e8018d602631,0x1ed018f602632]
  | 63 => #[0x1f00190612632,0x1f60192612633,0x1fb0193612634,0x1fd0198612734,0x2030199612735,0x205019b622735,0x20b019c622736,0x211019d622737,0x217019e622738,0x21e01a4622839,0x21c019f622739,0x22401a562283a,0x22a01a662283b,0x23001a762283c,0x23001ac61293c,0x23501ad61293d,0x23b01ae61293e,0x23901ad60293e,0x23b01b3602a3e,0x23901b25f2a3e,0x23701ac5f293e,0x23f01b35f2a3f,0x23d01b25e2a3f,0x23a01b15d2a3f,0x23801b05c2a3f,0x23a01b55c2b3f,0x23801b45b2b3f,0x23501b35a2b3f,0x23301b2592b3f,0x22d01b0592b3e,0x22a01af582b3e,0x22801ae572b3e,0x22a01b2572c3e,0x22801b1562c3e,0x22101af562c3d,0x21f01ad552c3d,0x21c01ac542c3d,0x21301a8532c3c,0x21101a6522c3c,0x20a01a4522c3b,0x20901a6512d3b,0x20701a4502d3b,0x20001a2502d3a,0x1fd01a04f2d3a,0x1f7019d4f2d39,0x1f4019b4e2d39,0x1eb01964d2d38,0x1e801944c2d38,0x1e101904c2d37,0x1d9018e4b2e36,0x1d6018b4a2e36,0x1cf01884a2e35,0x1c50182492e34,0x1c2017f482e34,0x1bc017b482e33,0x1b10174472e32,0x1a7016d462e31,0x1a00169462e30,0x1a2016b462f30,0x19f0168452f30,0x1970164452f2f,0x18d015c442f2e,0x1860157442f2d,0x1820154432f2d]
  | 64 => #[0x17b014f432f2c,0x178014c422f2c,0x1700147422f2b,0x1690142422f2a,0x15e0139412f29,0x15f013b413029,0x1580135413028,0x14d012c403027,0x1450126403026,0x139011c3f3025,0x13101163f3024,0x12a01103f3023,0x12201093f3022,0x11d01043e3022,0x11500fe3e3021,0x10d00f83e3020,0x10700f23e311f,0xf900e63d311e,0xf800e53d301e,0xf100df3d311d,0xe800d83d311c,0xe000d13d311b,0xd800c93d311a,0xc800bb3c3119,0xbf00b33c3118,0xb600ab3c3117,0xad00a23c3116,0xa3009a3c3115,0x9a00913c3114,0x9000883c3113,0x9100893c3213,0x87007f3c3212,0x7c00763c3211,0x71006b3c3210,0x6500603c320f,0x5800543c320e,0x4a00463c320d,0x3a00373c320c,0x2400213c320b,0x41003e3d320b,0x30002e3d320a,0x1700153d3209,0x3d3208,0x3d3308,0x3d3307,0x3d3206,0x3d3306,0x3e3302,0x400040413603,0x6b006a423707,0x9b009844370b,0xa2009e44370c,0xb700b245370e,0xcb00c5463710,0xd100cb463711,0xde00d7473712,0xf100e8483714,0x10300f9493716,0x116010a4a3818,0x11501094a3718,0x12101144b3819,0x12701194b381a,0x13201234c381b,0x14301324d381d]
  | 65 => #[0x14e013b4e381e,0x15f01494f3820,0x1690152503821,0x173015a513822,0x179015f513823,0x18d016f533825,0x1970177543826,0x19d017c543827,0x1a10180553927,0x1a80185553928,0x1b0018b563829,0x1bb019457392a,0x1c4019b58392b,0x1ce01a259392c,0x1d701a95a392d,0x1e001b05b392e,0x27202086b3b3e,0x26b02056b3b3d,0x26902046a3b3d,0x26302026a3b3c,0x2600200693b3c,0x25a01fd693b3b,0x25801fc683b3b,0x25101f9683b3a,0x24f01f7673b3a,0x24801f5673b39,0x24701f6663c39,0x24001f0663b38,0x23f01f1653c38,0x23801ed653c37,0x23701eb653b37,0x23601eb643c37,0x22f01e8643c36,0x22601e3633c35,0x22401e1623c35,0x21d01dd623c34,0x21401d7613c33,0x20b01d1603c32,0x20201cb5f3c31,0x1fb01c75f3c30,0x1f901c55e3c30,0x1f001be5d3c2f,0x1e901ba5d3c2e,0x1e601b85c3c2e,0x1e001b35c3c2d,0x1dd01b15b3c2d,0x1d701ac5b3c2c,0x1d401aa5a3c2c,0x1cd01a55a3c2b,0x1c4019e593c2a,0x1ba0197583c29,0x1b1018f573c28,0x1a70187563c27,0x1a10183563c26,0x19e0180553c26,0x197017b553c25,0x18d0173543c24,0x183016a533c23,0x17d0165533c22,0x17a0162523c22,0x173015d523c21,0x1690154513c20,0x15f014b503c1f,0x15501424f3c1e]
  | 66 => #[0x14e013d4f3c1d,0x14401344e3c1c,0x13d012e4e3c1b,0x139012a4d3c1b,0x128011b4c3c19,0x1c90194443b34,0x1d4019b453b35,0x1d7019e463b35,0x1e101a6473b36,0x1e901aa473b37,0x1ec01ad483b37,0x1f301b2483b38,0x1f601b4493b38,0x1fd01b8493b39,0x20001bb4a3b39,0x20a01c14b3b3a,0x21401c84c3b3b,0x21601ca4d3b3b,0x22001d04e3b3c,0x22301d24f3b3c,0x22c01d8503b3d,0x22f01da513b3d,0x23b01e1533b3e,0x23d01e3543b3e,0x24e01ee583b3f,0x25001ef593b3f,0x25301f05b3a3f,0x25101f05d3a3e,0x24d01ee5e3a3d,0x24601eb5e3a3c,0x24801ed5f3a3c,0x24101ea5f3a3b,0x23b01e75f3a3a,0x23301e15f3939,0x23401e45f3a39,0x22f01df603938,0x20501c95f3932,0x1ef01bb5e392f,0x1df01af5d382d,0xef00e84b3711,0xbf00bc48370c,0x570057423604,0x680057293320,0x80006d283322,0x950080273324,0xa90091263326,0xb7009e263327,0xbc00a2253328,0xba009f253228,0xc900ad253329,0xd900b924322b,0xe500c424322c,0xf000ce24322d,0xf500d123322e,0x10100db23322f,0x10c00e4233230,0x11700ed233231,0x11f00f3233132,0x12900fb233133,0x1340103233134,0x13e010b233135,0x1480112233136,0x151011a233137,0x156011e243137]
  | 67 => #[0x15d0122243038,0x1600125243138,0x1670129243039,0x175013425303a,0x17e013a25303b,0x182013e26303b,0x18b014426303c,0x18f014827303c,0x198014e27303d,0x196014a272f3d,0x199014e282f3d,0x1a60157292f3e,0x1aa015a2a2f3e,0x1ad015d2b2f3e,0x1b601622b2f3f,0x1ba01652c2f3f,0x1c5016d302e3f,0x1c90170312e3f,0x1ca016f322d3f,0x1ce0172332d3f,0x1cc0173352d3e,0x1d00176362d3e,0x1cc0174372d3d,0x1cd0173382c3d,0x1d00176392c3d,0x1c90172392c3c,0x1cc01753a2c3c,0x1cf01773b2c3c,0x1c801733b2c3b,0x1cb01763c2c3b,0x1c401723c2c3a,0x1c701753d2c3a,0x1c901743e2b3a,0x1c101703e2b39,0x1c501733f2b39,0x1be016f3f2b38,0x1c10172402b38,0x1ba016e402b37,0x1b6016c412b36,0x1b2016b422b35,0x1ab0167422b34,0x1ac0166432a34,0x1a50162432a33,0x1a80165442a33,0x1a10161442a32,0x19a015d442a31,0x19e0160452a31,0x197015b452a30,0x1900157452a2f,0x192015746292f,0x193015a462a2f,0x18c0156462a2e,0x18b015346292e,0x184014f46292d,0x181014e47292c,0x17a014a47292b,0x173014547292a,0x1700144482929,0x16a0140482928,0x1620139482827,0x15b0135482826,0x1550130482825,0x152012f492824,0x14c012b492823]
  | 68 => #[0x1450126492822,0x13f0122492821,0x13e0120492721,0x139011d492820,0x132011849281f,0x131011749271f,0x12b011249271e,0x125010d49271d,0x11e010949271c,0x10d00fb48271a,0x10700f6482719,0x10100f1482718,0xfb00ec482717,0xfa00eb482617,0xf400e6482616,0xee00e1482615,0xdc00d1472613,0xd600cc472612,0xbd00b646250f,0xb700b146250e,0x9e009a45250b,0x6e006d432506,0x3b2305,0x37220b,0x36220d,0x35220e,0x34220f,0x322212,0x322112,0x312113,0x302114,0x302115,0x2f2116,0x2e2117,0x2d2117,0x2d2118,0x2c2119,0x2c211a,0x2b201a,0x2b201b,0x2a201c,0x29201c,0x29201d,0x28201e,0x28201f,0x27201f,0x272020,0x262020,0x262021,0x251f21,0x251f22,0x241f23,0x231f24,0x221f25,0x1e000b211f27,0x1e000b201e28,0xe2008712163f,0xdf008815163d,0xdf008616153d,0xe2008a18153c,0xde008819153b,0xd7008119143b,0xd300801a143a,0xd700841c1439]
  | 69 => #[0xd300831d1438,0xc8007b1d1437,0xd100801f1337,0xcd007f201336,0xca007e211335,0xb90070211234,0xc7007d221334,0xbe0075231233,0xbb0075241232,0xb80074251231,0xb60074261230,0xad006c27112f,0xb6007328112f,0xab006c28112e,0xa9006c29112d,0xa7006c2a112c,0xa6006c2b112b,0xa4006d2c112a,0x9e00662c102a,0x9d00672d1029,0x92005f2d1028,0x9c00672e1028,0x9100602e1027,0x9100612f1026,0x8000522f0f25,0x900062301025,0x85005a301024,0x8b005d310f24,0x800055310f23,0x800057320f22,0x75004e320f21,0x810059330f21,0x750050330f20,0x81005b340f20,0x760053340f1f,0x72004d340e1f,0x730050350e1e,0x680047350e1d,0x6a004b360e1c,0x5e0041360e1b,0x610046370e1a,0x55003c370e19,0x590041380e18,0x4c0036380e17,0x590041390d17,0x4d0037390d16,0x53003e3a0d15,0x4600343a0d14,0x3800283a0d13,0x4100323b0d12,0x3d002d3b0c12,0x3a002d3c0c10,0x2b00203c0c0f,0x2c00223d0c0d,0x1800103d0c0c,0x3e0b09,0x3f0b05,0x3f0902,0x3f0a03,0x3f0904,0x3f0905,0x3f0906,0x1700133f0907,0x2500203f0908]
  | 70 => #[0x14000e3e090a,0xd00073e080a,0x23001a3e080b,0x3000253e080c,0x3b002d3e080d,0x4400353e080e,0x2a001d3d080e,0x3700273d080f,0x3200223d070f,0x4200303d0810,0x4c00373d0811,0x3c00263c0712,0x47002e3c0713,0x5100343c0714,0x48002c3b0715,0x5200323b0716,0x5c00383b0717,0x4200223a0617,0x4d00283a0618,0x57002e3a0619,0x440021390619,0x50002839061a,0x48002138061b,0x53002838061c,0x5d002d38061d,0x58002837061e,0x56002237051f,0x44001836051f,0x50001e360520,0x490019350521,0x55001f350522,0x420015340522,0x4f001b340523,0x3a000e340423,0x300009330424,0x40000f330425,0x250005320425,0x38000c320426,0x2f0008310427,0x40000e310428,0x250005300428,0x39000b300429,0x1700022f0429,0x2f032a,0x2e032b,0x2d032c,0x2c032d,0x2c022e,0x2b032e,0x2b032f,0x2a022f,0x290230,0x290231,0x280231,0x280232,0x270232,0x270233,0x260133,0x250134,0x240135,0x230135,0x230136,0x230036,0x220136]
  | 71 => #[0x220137,0x210037,0x210038,0x200038,0x1f0039,0x1e0039,0x1e003a,0x1d003a,0x1c003b,0x1b003b,0x1b003c,0x1a003c,0x19003c,0x19003d,0x18003d,0x17003e,0x16003e,0x13003f,0x12003f,0x11003f,0x11003e,0x13013a,0x3b003a410b03,0x560053420c05,0x6c0067430c07,0x7f0078440c09,0x8e0085450d0a,0x920087450d0b,0x9f0092460d0c,0xa30094460d0d,0xa70096460d0e,0xb3009f470d0f,0xb800a0470d10,0xbc00a2470d11,0xc300a7480d11,0xc900ad480e12,0xcd00af480e13,0xd800b4490e14,0xdc00b5490e15,0xe100b6490e16,0xe500b7490e17,0xf000ba4a0e18,0xf400ba4a0e19,0xf600c24a0f19,0xfb00c34a0f1a,0xff00c44a0f1b,0x10900c64b0f1c,0x10e00c64b0f1d,0x11300c64b0f1e,0x11a00d04b101f,0x11e00d14b1020,0x11c00c74b0f20,0x12300d14b1021,0x12800d14b1022,0x12d00d24b1023,0x13200d24b1024,0x13700d24b1025,0x13a00dc4b1125,0x13f00dc4b1126,0x14400dc4b1127,0x14900dd4b1128,0x14e00dd4b1129,0x15300dd4b112a,0x15800dd4b112b]
  | 72 => #[0x15700e64a122b,0x15d00e74a122c,0x16200e74a122d,0x16700e74a122e,0x16c00e84a122f,0x16900e749122f,0x17100f1491330,0x17300e8491231,0x17700f1491331,0x17900f1481332,0x17e00f1481333,0x18000f1471334,0x18400fa471434,0x18900fa471435,0x18600fa461435,0x18c00fa461436,0x18e00fa451437,0x19400fa451438,0x19000f9441438,0x1940102441538,0x1970102431539,0x199010242153a,0x196010141153a,0x19c010141153b,0x199010040153b,0x1a3010a40163c,0x19f01083f163c,0x19c01073e163c,0x1a201083e163d,0x19e01073d163d,0x1a2010f3d173d,0x1a5010e3c173e,0x1a101063c163e,0x1a1010d3b173e,0x19e010b3a173e,0x1a0010b39173f,0x1a1011138183f,0x19d010f37183f,0x19a010d36183f,0x196010b35183f,0x192010934183f,0x196011134193f,0x192010e33193f,0x18f010c32193f,0x18b010a31193f,0x187010830193f,0x180010530193e,0x184010b301a3e,0x18001092f1a3e,0x17c01062e1a3e,0x17401032e1a3d,0x17001002d1a3d,0x16c00fe2c1a3d,0x17001032c1b3d,0x16400fd2b1b3c,0x15700f62a1b3b,0x15300f2291b3b,0x14b00ee291b3a,0x14e00f3291c3a,0x14600ef291c39,0x14100eb281c39,0x13900e6281c38,0x13000e1281c37,0x12b00dd271c37]
  | 73 => #[0x12200d7271c36,0x12600dc271d36,0x11d00d6271d35,0x11400d0271d34,0x10400c5261d33,0xfb00be261d32,0xfe00c3261e32,0xf400bb261e31,0xea00b4261e30,0xe000ac261e2f,0xd500a4261e2e,0xca009c261e2d,0xd100a2271e2d,0xca009e271f2c,0xbe0095271f2b,0xb2008b271f2a,0xa60081271f29,0x980076271f28,0xa2007f281f28,0x950073281f27,0x860067281f26,0x8a006b282026,0x7b005e282025,0x77005b292024,0x65004c292023,0x51003a292022,0x6200492a2022,0x4c00372a2021,0x2f001d2a2020,0x31001f2b211f,0x2b211e,0x2c211d,0x2c211c,0x2d211b,0x2e2218,0x2f2217,0x302216,0x302215,0x312214,0x312213,0x322211,0x332210,0x332310,0x34230e,0x36230b,0x37230a,0x382308,0x382408,0x3a2405,0x10d01004e2715,0x11801094f2716,0x1220112502717,0x131011e512719,0x145012f53281b,0x154013a54281d,0x162014655281f,0x16c014d562820,0x1750153572821,0x17a0157572822,0x184015f582923,0x18d0166592924,0x1930169592925,0x19c016f5a2926,0x1a501755b2927]
  | 74 => #[0x1aa01785b2928,0x1b3017e5c2929,0x1ba01835c2a2a,0x1bd01865d2a2a,0x1c101865d292b,0x1c301885d2a2b,0x1c8018b5d2a2c,0x1cb018d5e2a2c,0x1d101905e2a2d,0x1d701935e2a2e,0x1da01955f2a2e,0x1e001975f2a2f,0x1e5019a5f2a30,0x1e8019b602a30,0x1ef01a1602b31,0x1f501a4602b32,0x1f801a5612b32,0x1fe01a7612b33,0x20401a9612b34,0x20a01ab612b35,0x20c01ad622b35,0x21201af622b36,0x21801b0622b37,0x21a01b5622c37,0x22001b6622c38,0x22601b8622c39,0x22c01ba622c3a,0x23201bb622c3b,0x23401c0622d3b,0x23a01c1622d3c,0x23701c0612d3c,0x23d01c2612d3d,0x24401c3612d3e,0x24101c2602d3e,0x24301c7602e3e,0x24101c65f2e3e,0x24701c75f2e3f,0x24501c65e2e3f,0x24301c55d2e3f,0x24001c45c2e3f,0x24201c85c2f3f,0x24001c75b2f3f,0x23e01c55a2f3f,0x23b01c4592f3f,0x23501c2592f3e,0x23201c1582f3e,0x23001bf572f3e,0x23201c357303e,0x22f01c256303e,0x22901bf56303d,0x22601be55303d,0x22401bc54303d,0x21b01b853303c,0x21801b652303c,0x21101b352303b,0x20f01b151303b,0x21101b551313b,0x20e01b350313b,0x20501ac50303a,0x20701b050313a,0x20501ae4f313a,0x1fe01aa4f3139,0x1fb01a84e3139,0x1f101a34d3138]
  | 75 => #[0x1ef01a04c3138,0x1e8019d4c3137,0x1de01974b3136,0x1db01944a3136,0x1d401904a3135,0x1d601934a3235,0x1cc018c493234,0x1c9018a483234,0x1c20185483233,0x1b8017e473232,0x1ad0177463231,0x1a60172463230,0x1a3016f453230,0x19c016b45322f,0x191016344322e,0x193016544332e,0x18b016044332d,0x186015a43322d,0x188015c43332d,0x181015743332c,0x17d015442332c,0x176014e42332b,0x16e014942332a,0x1630140413329,0x15c013a413328,0x1500131403327,0x149012b403326,0x13c01203f3325,0x135011a3f3324,0x136011c3f3424,0x12e01153f3423,0x125010e3f3322,0x121010a3e3422,0x11901043e3421,0x11100fd3e3420,0x10900f63e341f,0xfc00ea3d341e,0xf300e33d341d,0xeb00db3d341c,0xe300d43d341b,0xda00cd3d341a,0xca00be3c3419,0xc200b63c3418,0xc200b73c3518,0xb900af3c3517,0xaf00a53c3416,0xb000a63c3516,0xa7009e3c3515,0x9d00953c3514,0x93008c3c3513,0x8900823c3512,0x7e00783c3511,0x73006d3c3510,0x6700623c350f,0x5b00563c350e,0x4d00493c350d,0x3c00393c350c,0x2800253c350b,0x4300403d350b,0x3200303d350a,0x1b00193d3509,0x3d3608,0x3d3607,0x3d3606]
  | 76 => #[0x3e3602]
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
  k < 4865 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4864 : ∀ i : Fin 1, validPacked (4864+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4865) : validPacked i := by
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
  have hh := validCert_4864 ⟨i-4864,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,640,64⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1b001a00190018001800170016001500140013001200110010000f000e000d,0x25002500240024002300220022002100200020001f001f001e001d001d001c,0x3100310030002f002e002d002d002d002c002b002a00290029002800270026,0x3c003c003b003b003a00390038003700370036003600350034003400330032,0x470046004600450044004400430042004100400040003f003e003d003d003d,0x50004f004e004e004e004d004d004d004c004c004b004a0049004800470047,0x58005700560055005500550055005400530053005300520052005100510050,0x5a005a005a005a005a005a005a005a005a0059005900590059005900570058,0x5d005c005b005b005b005b005b005b005b005b005b005b005b005b005a005a,0x6200620062006100600060006000600060005f005f005f005d005f005e005d,0x69006800680067006600660066006500640064006400630063006300630062,0x730072007200710070006f006e006d006d006c006c006b006b006a006a006a,0x7e007d007d007c007b007a007a007900790078007800770076007600750074,0x8800880087008600850085008400830083008200820081008100800080007f,0x94009300930092009100900090008f008e008d008d008c008c008b008a0089,0xa100a0009f009f009e009d009d009c009b009a009900980098009700960095,0xad00ad00ac00ab00ab00aa00a900a800a700a600a600a500a400a400a300a2,0xb800b700b600b600b500b400b400b300b200b100b100b100b000af00af00ae,0xc400c300c300c200c100c000bf00bf00be00bd00bd00bc00bb00ba00b900b8,0xcf00ce00cd00cd00cc00cb00cb00ca00ca00c900c800c800c700c600c600c5,0xd900d800d800d700d700d600d500d400d300d300d200d200d100d000d000cf,0xe200e200e100e100e000e000df00de00dd00dd00dc00dc00db00da00da00da,0xed00ed00ec00eb00eb00ea00e900e800e800e700e600e600e500e400e300e3,0xf600f500f500f400f300f300f300f200f200f100f000f000f000ef00ef00ee,0xff00ff00ff00fe00fd00fd00fc00fc00fb00fa00fa00f900f900f800f700f7,0x106010601060105010501040104010401030103010301020102010101000100,0x10b010c010b010a010a010a0109010901090109010801080108010701070106,0x1130113011301120111011101110111011001100110010f010e010d010d010b,0x119011901180118011801180117011701170116011501150115011501140113,0x11f011f011f011e011e011e011d011d011c011c011c011b011b011b011a0119,0x129012901290128012701270127012601260125012401230123012201210120,0x133013201320131013101300130012f012e012d012d012c012b012b012b012a,0x140013f013e013d013c013b013b013a01390139013801370136013501340133,0x14c014b014a0149014801470147014601450145014401430143014201420141,0x15901580157015601550154015301530152015101510150014f014e014e014d,0x16501650164016301620161016101610160015f015f015e015d015c015b015a,0x1740173017201710170016f016e016e016d016c016b016a0169016801670166,0x182018101800180017f017e017d017c017b017a017901790178017701760175,0x18d018d018c018c018b018a018a018901880187018601850184018301830182,0x198019701960195019501940194019301920191019101900190018f018f018e,0x1a001a0019f019f019f019e019e019d019d019c019c019b019b019a019a0199,0x1a701a701a601a601a601a501a501a501a401a401a401a301a301a201a101a1,0x1af01af01af01af01ae01ad01ad01ac01aa01ab01aa01aa01a901a801a801a7,0x1b601b501b501b301b301b401b301b201b201b101b101b001b001b001b001af,0x1bd01bc01bb01ba01ba01ba01ba01b901b901b901b801b801b801b701b701b6,0x1c201c301c201c101c101c101c001c001bf01bf01bf01be01be01be01bd01bd,0x1cc01cb01cb01ca01ca01c901c801c801c801c701c701c601c601c601c501c4,0x1d601d501d501d401d301d301d201d101d101d001cf01ce01ce01cd01cc01cc,0x1e101e101e001df01de01de01dd01dc01dc01db01db01db01da01d901d801d7,0x1e901e901e801e801e701e701e601e601e501e501e401e401e301e301e201e2,0x1f401f401f301f301f201f101f101f001f001ef01ef01ee01ed01ec01eb01ea,0x1ff01ff01fe01fe01fd01fc01fc01fb01fa01fa01f901f901f801f701f601f5,0x20d020c020b020a020902090208020702060205020502040203020202010200,0x21a021a021902180217021702160215021502140213021202110210020f020e,0x22a0229022802270226022502240223022202210220021f021e021d021c021b,0x239023802370236023502340233023202310230022f022f022e022d022c022b,0x24702460245024402430242024102410240023f023e023d023c023b023a023a,0x25402530252025102500250024f024f024e024e024d024c024b024a02490248,0x260025f025e025e025d025c025c025b025b025a025902580257025602550254,0x26a026902690269026802680267026702660265026502640263026202620261,0x2730273027302720271027102710270026f026f026e026d026c026b026b026b,0x27a027a02790279027902780278027702770277027602760276027502740273,0x27c027c027c027c027c027c027b027b027b027b027b027b027b027a027a027a,0x27f027e027e027d027d027d027d027d027d027d027c027c027c027c027c027c,0x2860285028402840284028402830283028302820282028102810280027f027f,0x2900290028f028e028e028d028c028b028b028a028902890288028702870286,0x29c029c029b029a029902990298029702970296029502940293029202920291,0x2a602a502a502a402a402a302a202a102a102a002a0029f029f029e029d029d,0x2b102b002b002af02ae02ad02ac02ac02ab02ab02aa02aa02a902a802a702a6,0x2be02bd02bc02bb02ba02b902b902b802b702b602b602b502b402b302b202b1,0x2cc02cb02ca02c902c802c702c602c502c502c402c302c202c102c002c002bf,0x2da02d902d802d702d602d602d502d402d302d202d102d102d002cf02ce02cd,0x2e402e302e302e202e102e002e002df02df02de02dd02dd02dc02db02db02db,0x2f202f102f002ef02ee02ed02ec02eb02eb02ea02e902e902e802e702e602e5,0x2ff02fe02fe02fd02fc02fc02fb02fa02f902f802f702f602f502f502f402f3,0x30c030b030a0309030803070307030603050304030403030302030203010300,0x31b031b031a0319031803170316031503140313031203110310030f030e030d,0x3260325032503240322032303220321032103200320031f031e031d031c031c,0x33303330332033103300330032f032e032d032c032b032a0329032803280327,0x33d033d033c033c033b033a0339033803380338033703360335033503340333,0x3430344034303430342034203420342034103410340033f033f033f033f033e,0x34a034a034a0349034903490348034703470347034703470346034603460345,0x34f034e034e034e034e034e034e034d034c034d034d034b034b034c034b034a,0x35403530353035303520352035203520351035003500350034f034f034f034f,0x35c035c035c035b035a03590359035803570357035703560356035603550354,0x3670366036603650364036303630362036203610360035f035f035e035d035d,0x37203710370036f036f036e036e036d036d036c036c036b036a036903690368,0x37f037e037d037c037b037a0379037803780377037703760375037403730373,0x38d038c038b038a038903890388038703860385038403830382038203810380,0x39b039a039a03990398039703960395039403940393039203910390038f038e,0x3a903a803a703a603a503a403a303a203a103a103a0039f039f039e039d039c,0x3b803b703b703b603b503b403b303b203b103b003af03ae03ad03ac03ab03aa,0x3c503c403c303c203c203c103c003c003bf03be03bd03bc03bb03ba03b903b9,0x3d103d003d003cf03ce03cd03cc03cb03ca03c903c903c803c803c703c603c6,0x3db03da03d903d903d803d703d703d703d603d503d503d403d403d303d203d1,0x3e403e403e303e303e303e203e103e003e003df03df03df03de03dd03dd03dc,0x3f003ef03ee03ed03ed03ec03ec03eb03ea03ea03e903e803e803e703e603e5,0x3fb03fa03f903f903f803f803f703f603f503f403f303f203f203f203f103f0,0x40304030402040104000400040003ff03ff03fe03fe03fe03fd03fd03fc03fb,0x40b040b040b040a040a040a0409040804070406040604050405040504050404,0x4120412041104100410040f040f040f040e040e040e040d040d040d040c040c,0x419041904190418041704170416041604150415041504140413041304130412,0x422042204210420042004200420041f041f041e041d041c041b041a041a041a,0x42c042b042b042a042904290428042704270426042604250425042504240423,0x437043604360435043404340433043304320432043104310430042f042e042d,0x44504440443044204410440043f043f043e043d043c043b043b043a04390438,0x450044f044f044e044d044d044c044b044b044a044a04490448044704460445,0x45e045d045d045c045b045a045a045904580457045604550454045304520451,0x46c046b046a046904680468046704660465046404630462046104610460045f,0x4790478047704760475047404730472047104700470046f046f046e046d046d,0x48604850485048404830482048104810480047f047e047d047c047c047b047a,0x493049204910490048f048e048e048d048c048b048b048a048a048904880487,0x49f049e049d049c049c049b049b049a04990498049704970496049504940494,0x4a904a904a804a804a804a704a604a504a404a304a304a204a104a004a0049f,0x4b004b004b004af04af04ae04ae04ae04ae04ad04ac04ab04ab04aa04aa04aa,0x4b804b704b704b604b604b504b504b404b404b204b304b204b204b104b104b1,0x4be04bd04bd04bd04bc04bc04bc04bb04bb04bb04bb04bb04bb04ba04b904b9,0x4c304c304c204c204c104c104c104c104c004c004c004c004c004c004bf04be,0x4ca04ca04c904c804c804c704c704c604c504c504c504c504c404c404c404c3,0x4d404d304d204d104d004d004d004cf04ce04cd04cd04cd04cc04cc04cb04ca,0x4dd04dc04db04db04da04da04da04d904d804d704d704d604d504d504d504d4,0x4e604e504e404e304e204e204e204e104e104e004df04df04de04de04de04dd,0x4f204f104f004f004ef04ee04ee04ed04ec04eb04eb04ea04e904e904e804e7,0x4fd04fc04fb04fa04fa04f904f904f804f704f704f704f604f504f504f404f3,0x508050705070506050505050504050405030502050205010500050004ff04fe,0x514051305130512051105100510050f050e050e050d050c050c050b050a0509,0x5200520051f051e051d051c051b051a051905180517051605150514]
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

def localPhase1 : Phase := ⟨146,36,704,64⟩
def refs1 : Array ℕ := #[0x52e052d052c052b052a05290528052705260525052505240523052305220521,0x53a053905390538053805370536053505340533053205310530052f052f052e,0x545054505440544054305420542054105400540053f053e053d053c053c053b,0x550054f054e054d054c054b054b054b054a0549054905480548054705470546,0x55d055d055c055b055a05590559055805570556055505540553055305520551,0x566056505640564056305630563056205620561056105610560055f055e055e,0x571057005700570056f056e056e056d056c056c056b056b056a056905680567,0x577057700610576057605760576057505740574057405730573057205710571,0x57905790579057905790579057a05790578005f005f005f005f005f05770577,0x57c057c057b057b057b057b057b057b057b057b057b057b057b057b057b057b,0x580057f057f057e057e057e057e057e057e057d057c057c057c057c057c057c,0x587058605860585058505840584058305830583058305820581058105810580,0x5910591059105900590058f058e058d058d058c058c058b058a058805890588,0x59b059a059a0599059805970596059505950594059405930593059305920592,0x5a405a405a305a305a205a205a105a0059f059e059e059d059d059c059c059b,0x5ad05ac05ac0091009105ab05ab05aa05a905a805a805a705a705a605a605a5,0xa000a0009f05b6009e05b505b505b4009a05b305b2009805b105b005af05ae,0xad00ad00ac00ab00ab00a900a900a805ba00a600a605b900a405b805b700a2,0xb800b700b600b600b500b400b400b300b200b100b100b100b000af00af05bb,0xc400c300c300c100c100c000bf00bf00be00bd00bd00bc00bb00ba00b900b8,0xcf00ce00cd00cd00cc00cb00cb00ca00ca00c900c805bc00c700c600c600c5,0xd900d800d800d700d700d600d500d400d300d300d200d200d100d000d000cf,0xe200e200e100e100e000e000df00de00dd00dd00dc00dc05bd00da00da00da,0xed05be00ec00eb00eb00ea00e900e800e800e700e600e600e500e400e300e3,0x5c405c405c405c405c305c305c305c205c205c105c100f005c005bf05bf00ef,0x5cc05cc05cc05cb05ca05ca05c905c905c805c805c805c705c705c605c505c5,0x5d405d405d405d305d305d205d105d105d005d005d005cf05cf05ce05cd05cd,0x5da05da05da05da05d905d905d905d805d805d705d605d605d605d505d505d5,0x5de05de05de05de05dd05dd05dd05dd05dc05dc05dc05dc05db05db05db05db,0x5e405e305e205e205e205e205e105e105e105e105e005e005e005e005e005df,0x5e905e905e905e805e805e805e705e705e605e605e605e505e505e505e505e4,0x5f105f005ef05ee05ed05ed05ed05ec05ec05eb05eb05ea05ea05ea05620562,0x5fa05f905f905f805f805f705f705f605f505f505f505f405f305f305f305f2,0x6070606060506040604060306020601060005ff05fe05fe05fd05fc05fc05fb,0x614061406130612061106100610060f060e060d060c060b060a060906090608,0x623062206210620061f061e061d061d061c061b061a06190618061706160615,0x62c062c062b062a062905210521052105220628062806270626062506250624,0x63b063a06390638063706360635063506340633063206310630062f062e062d,0x64a06490648064706460645064506440643064206410640063f063e063d063c,0x654065306520652065106500650064f064f064e064d064d064c064b064b064a,0x65f065e065e065d065d065c065b065a065a0659065806570657065606560655,0x667066706660665066506640664066306630662066206610661066006600660,0x66e066d066c066c066c066b066b066b066a066a066a06690669066806680668,0x67406740674067406730673067306720671067106710671067006700670066f,0x67c067b067b067b067a067a067a067a06790678067806780677067706760675,0x683068206820682068106810681068006800680067f067f067f067e067d067d,0x688068806880687068706870686068606850685068506840684068406830683,0x690068f068f068f068e068d068c068c068b068b068b068a068a068a06890689,0x69b069a069a0699069806980697069606950695069406930693069206910691,0x6a606a506a406a306a206a206a106a006a0069f069f069f069e069e069d069c,0x6b006b006af06af06ae06ae06ad06ad06ac06ab06aa06aa06a906a906a806a7,0x6bb06bb06ba06b906b806b706b606b506b506b406b406b306b206b206b206b1,0x6c606c606c506c506c406c306c206c106c006c006bf06bf06be06bd06bd06bc,0x6d406d306d206d106d006d006cf06ce06ce06cd06cc06cb06ca06c906c806c7,0x6e006e006e006df06de06de06dd06dc06dc06db06da06d906d806d706d606d5,0x6ee06ed06ec06eb06ea06ea06e906e906e806e706e606e506e406e306e206e1,0x6fd06fc06fb06fa06f906f806f706f606f506f406f306f206f106f006f006ef,0x70b070a0709070807070706070507050704070307020701070006ff06fe06fe,0x71707160715071407130713071207120711071107100710070f070e070d070c,0x7210720071f071f071e071d071c071b071b071a071a07190719071807180717,0x72c072b072b072b072a072a0729072907280727072607250724072307230722,0x73607360735073407330733073307320731073107310730072f072e072d072d,0x73c073c073c073c073c073b073a073907390739073807380738073707370736,0x73e073e073e073e073e073e073e073e073e073e073d073d073d073c073c073c,0x74207420742074107410740073f073f073f073f073f073f073f073f073e073e,0x74a074907490749074907480747074707460746074507440743074307430743,0x7540753075207510750074f074e074e074e074d074d074d074c074c074b074a,0x75c075c075c075b075a07590759075807580757075607560755075507550754,0x7680767076607650765076407640763076207610760075f075e075e075d075d,0x77407730773077207710770076f076e076d076c076b076b076a076907690768,0x7800780077f077e077d077c077c077b077a0779077907780777077607750774,0x78e078d078c078b078a07890788078707870786078507840783078207820781,0x79c079b079a079907980798079707960795079407930793079207910790078f,0x7a607a507a507a407a307a207a207a107a107a0079f079f079e079d079d079d,0x7b407b307b307b207b107b007af07ae07ad07ac07ab07ab07aa07a907a807a7,0x7c007bf07bf07be07bd07bc07bb07bb07ba07b907b807b707b607b607b507b5,0x7cc07cb07cb07cb07ca07c907c807c707c707c607c507c407c307c207c107c1,0x7d907d807d707d607d507d407d307d307d207d207d107d007cf07ce07cd07cd,0x7e407e307e207e207e107e107e007df07df07de07de07de07dd07dc07db07da,0x7f007ef07ef07ee07ed07ed07ec07ec07eb07ea07ea07e907e807e707e607e5,0x7f907f807f807f807f707f607f607f507f507f407f407f307f207f207f107f0,0x7fe07fe07fe07fe07fd07fd07fd07fd07fc07fc07fc07fb07fb07fb07fa07fa,0x802080108010801080108010800080008000800080007ff07ff07ff07ff07ff,0x806080508050805080508050805080408040804080308030803080308030802,0x80c080a080b080a080908080808080808070807080708070806080608060806,0x816081508150814081308120812081108100810080f080e080d080d080c080c,0x8230822082208210820081f081e081d081d081c081b081a081a081908180817,0x82f082e082d082c082c082b082b082a082a0829082808270826082508250824,0x83b083a083a0839083808370836083508350834083408330832083108300830,0x84a08490848084708460846084508440843084208410840083f083e083d083c,0x858085708570856085508540853085208510850084f084e084d084c084c084b,0x86508640863086208610860085f085e085d085d085d085c085c085b085a0859,0x87408730873087208710870086f086e086d086c086b086a0869086808670866,0x880087f087e087d087d087c087b087a08790878087808770876087608750875,0x88b088a088a0889088808880887088608850884088408830883088208810881,0x8960895089408940893089208920892089108900890088f088e088d088c088b,0x89e089e089d089d089d089c089b089a089a0899089908990898089708970897,0x8a808a708a608a608a508a408a408a408a308a208a108a108a108a0089f089f,0x8b008af08af08ae08ae08ae08ad08ad08ad08ac08ab08ab08ab08aa08a908a9,0x8b908b808b708b708b608b608b608b508b508b508b408b308b208b108b108b1,0x8c008bf08bf08bf08be08be08bd08bc08bc08bb08bb08bb08ba08ba08ba08b9,0x8c708c708c708c608c608c608c508c508c508c408c308c208c108c108c008c0,0x8d008d008cf08ce08ce08ce08cd08cd08cc08cb08cb08cb08ca08c908c808c8,0x8d908d908d908d808d708d708d608d508d508d408d308d308d208d208d108d1,0x8e108e108e108e008df08df08df08de08de08dd08dc08db08db08db08da08da,0x8eb08eb08ea08e908e808e808e708e608e508e508e408e408e308e308e208e2,0x8f508f408f408f308f208f208f108f108f008ef08ef08ee08ee08ed08ed08ec,0x6f70900090008ff08fe08fe08fd08fc08fc08fb08fa08f908f808f708f608f5,0x90c090b090a09090908090709070906090509050904090309030902090106f6,0x917091606de0915091406e0091306e1091209110910090f090e090e090d090c,0x9240923092209210920091f091e091d091c091b091b091a091a091909180918,0x9320931093109300930092f092e092d092c092b092a09290928092709260925,0x93f093e093e093d093c093b093b093a09390938093709360935093409340933,0x94a094909480947094709460946094509450944094309430942094209410940,0x95409530952095209520951095109500950094f094f094e094d094c094b094a,0x95d095c095b095a095a09590959095909580957095709560956095509550955,0x96309620961096109610960096009600960095f095f095f095f095e095e095e,0x967096709660966096509650965096409640964096409640964096309630963,0x96c096c096b096a096a096a096a096a09690969096909690969096809670967,0x973097209710971097009700970096f096e096e096e096d096d096d096d096c,0x979097809780977097709760976097609750975097509740974097409730973,0x98309820981098109800980097f097f097e097e097e097d097d097c097b097a,0x98b098a098a0989098809880988098709870986098609860985098509840983,0x99809970997099609950994099309920992099009910990098f098e098d098c,0x9a409a309a309a209a109a0099f099e099d099c099c099b099a099a09990999,0x9b009af09ae09ad09ac09ab09aa09aa09a909a809a809a709a609a609a509a5,0x9bc09bb09bb09ba09b909b809b809b709b609b609b509b409b309b209b209b1,0x521052109c509c509c409c309c309c209c109c009c009bf09be09be09bd09bc]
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

def localPhase2 : Phase := ⟨182,37,704,64⟩
def refs2 : Array ℕ := #[0x52e052d052c052c052a05290528052709c60525052505240523052305220521,0x9cc09cb053909ca09ca05370536053609c90533053309c80530052f052f09c7,0x9d609d609d509d509d409d309d3054109d209d209d109d009cf09ce09ce09cd,0x9e109e009df09df09de09dd09dc09dc09db09da09da09d909d909d809d809d7,0x9ec09eb09ea09ea09e9055a055a09e8055809e709e709e609e509e409e309e2,0x56709f309f3056509f209f109f109f009ef09ee05ea05ea09ed05ec05ec055f,0x57209f909f909f9057009f809f809f809f709f709f7056c09f6056a09f509f4,0x5f057700610061006100610576057609fb09fb05740574057409fa05720572,0x57b057b057b057b057b0579057a05790579005d005d005d005f005f005f005f,0x57c057c057b057b057b057b057b057b057b057b057b057b057b057b057b057b,0x58005800580057e057e057e057e057e057e057d057c057c057c057c057c057c,0x9fe0586058609fd09fd0584058409fc09fc0583058305820582058105810580,0xa020a0205910a010a01058f058f0a00058d058d058d058b058b09ff05890588,0xa080a070a0705990599059705970a0605950a050a050a040a0405930a030a03,0xa1005a40a0f0a0f0a0e0a0e0a0d0a0c05a00a0b059e0a0a0a0a0a090a090a08,0x940a1705ac009200910a160a160a150a140a130a130a120a120a110a1105a5,0xa100a0009f009f009e009d05b5009c009b009a00990098009805b005b00095,0xad00ad00ac00ab00ab00aa00a900a800a700a600a600a500a400a400a300a2,0xb80a1800b600b600b500b400b400b300b200b100b100b100b000af00af00ae,0xa1d0a1c0a1c00c100c100c000bf0a1b0a1a00bd00bd00bc0a1900b900b900b8,0xa260a250a240a240a230a220a220a210a210a2005bc05bc00c70a1f0a1f0a1e,0xa2f0a2e0a2e0a2d0a2d0a2c0a2c0a2b0a2a0a2a0a290a290a280a270a270a26,0xa390a380a370a370a360a360a350a350a340a340a330a320a310a300a300a30,0xa440a430a420a420a410a400a400a3f0a3f0a3e0a3d0a3d0a3c0a3b0a3a0a3a,0xa4e0a4d0a4d0a4d0a4c0a4b0a4b0a4a0a4a0a490a480a470a470a460a460a45,0xa5605ce05ce05ce0a550a550a550a540a530a520a520a520a510a500a500a4f,0x5d805d605d605d605d50a590a590a580a5805d205d205d205d10a570a570a56,0xa5c0a5b0a5b0a5b0a5b05db05db010d010c05da010c0a5a0a5a0a5a05d805d8,0xa610a610a610a610a600a5f0a5f0a5f0a5f0a5e0a5e0a5e0a5d0a5c0a5c0a5c,0xa680a670a660a660a660a660a650a650a650a640a630a630a630a630a630a62,0x563056305630564056405640a6c0a6c0a6b0a6b0a6b0a6a0a6a0a690a690a68,0x5ef05f00a720a710a700a700a700a6f0a6e0a6d0a6d09ee09ee09ee09ef09ef,0x5fa0a790a7905f80a780a770a7705f60a760a760a760a750a740a740a740a73,0x60606060605060406040a7d0a7c060105ff05ff05fe0a7b05fd05fc0a7a05fa,0x6140614061206120a7f06100610060f060e060d060c060a060a06090a7e0608,0x623062206210620061f0a80061d061d061c061b061a06190618061706160615,0x62c062c062b062a062905210521052105220628062806270626062506250624,0x63b063a06390638063706360635063506340633063206310630062f062e062d,0xa82064906480647064606450645064306430a8106410640063f063e063d063c,0x65306530a870a8706510a860a86064f0a85064e064d0a84064c0a830a83064a,0xa8e0a8d0a8d0a8c0a8c0a8b065b0a8a0a8a065806580a890a89065606560a88,0xa950a950a940a940a940a930a930a920a920a910a910a900a900a8f0a8f0a8f,0xa9c0a9b0a9a0a9a0a9a0a990a990a990a980a980a980a970a970a960a960a96,0xaa30aa20aa20aa20aa10aa10aa10aa00a9f0a9f0a9f0a9f0a9e0a9d0a9d0a9c,0xaa90aa80aa80aa80aa80aa70aa70aa70aa70aa60aa60aa60aa60aa50aa40aa3,0xaab0aab0aab0aaa0aaa0683068306830682068206820681068106810aa90aa9,0xab20ab20ab10ab10ab10ab00ab006880aaf0aaf0aae0aae0aae0aad0aac0aac,0xabb0aba0ab90ab90ab90ab80ab80ab70ab70ab7068d0ab60ab60ab50ab40ab3,0xac30ac20ac20ac20ac10ac10ac10ac00ac00abf0abe0abe0abe0abd0abc0abb,0xace0acd0acc0acb0aca0aca0ac90ac80ac80ac70ac70ac70ac60ac50ac40ac3,0xad90ad80ad70ad70ad60ad60ad50ad50ad40ad40ad30ad30ad20ad10ad00acf,0xae40ae40ae30ae20ae10ae00adf0ade0ade0add0add0adc0adb0adb0adb0ada,0xaf00af00aef0aef0aee0aed0aec0aeb0aea0aea0ae90ae90ae80ae70ae60ae5,0xaf606d206d206d106d00af50af406ce06ce06cd0af30af20af106c806c806c7,0x6e006e006e006df06de06de0af806dc06dc06da06da06d906d80af706d606d5,0x6ee0afc06ec06eb06ea06ea0afb06e90afa06e706e606e506e40af906e206e1,0xaff06fc06fc06fa0afe06f806f706f606f606f406f306f306f106f006f00afd,0x70c070a070a07080b030706070607050b0207030b0107010b0006ff06ff06fe,0xb0c0b0b0b0a07140b0907130b0807120b0707110b0607100b05070e0b04070c,0x7210720071f071f071e071d071c071b071b0b0f071a0b0e07190b0d0b0d0b0c,0x72c072b072b072b072a072a0729072907280727072607250724072307230722,0x73607360735073407330733073307320731073107310730072f072e072d072d,0x73c073c073c073c073c073b073a073907390739073807380738073707370736,0x73e073e073e073e073e073e073e073e073e073e073d073d073d073c073c073c,0x744074307430b100b1007400741074107410741074107410741073f073e073e,0x74b0b150b140b140b1407490b130b130b1307470b120b110744074407440744,0xb1c0b1c0b1b0b1a07510b190b19074f074f0b180b180b180b170b170b16074b,0xb280b270b270b260b250b25075a0b240b230b220b210b200b1f0b1e0b1e0b1d,0xb340b330b320b310b300b2f0b2e0b2d0b2d0b2c0b2c0b2b0b2b075f0b2a0b29,0xb410b400b400b3f0b3e0b3e0b3d0b3c0b3b0b3a0b390b380b370b360b360b35,0xb4c07800b4b0b4a0b490b480b480b470b460b46077a0b450b440b430b420b41,0x78e078d078d0b54078a078a0b530b5207870b510b5007840b4f0b4e0b4e0b4d,0x79c079b079a07990b58079807970796079507950b570793079207910b560b55,0x7a607a507a507a407a307a207a207a107a107a0079f079f079e079d079d079d,0xb620b610b610b600b5f07b007af07ae07ae0b5e0b5d0b5d0b5c0b5b0b5a0b59,0xb6e0b6d0b6c0b6b0b6a0b6a0b690b690b680b670b660b650b640b640b6307b5,0xb7a0b790b780b780b770b760b750b740b730b720b720b710b700b700b6f0b6f,0xb860b850b840b840b830b820b810b810b800b800b7f0b7f0b7e0b7d0b7c0b7b,0xb910b900b8f0b8f0b8e0b8e0b8d0b8c0b8c0b8b0b8b0b8a0b890b880b880b87,0xb9b0b9a0b9a0b990b990b990b980b980b970b960b960b950b940b930b920b91,0xba10ba00ba00ba007f90b9f0b9e0b9e0b9e07f607f60b9d0b9c0b9c07f30b9b,0x800080007ff07ff07ff07ff07ff07fe0ba30ba30ba20ba20ba207fc07fc07fc,0xba40ba40ba40ba40ba408020802080208020801080108010801080108000800,0xba60ba50ba50ba50ba50ba50ba5034c034c034c034c034c034c080408040ba4,0xba90ba803530ba80ba708080808035203510351035103510ba60ba60ba60ba6,0x816081508150814081308120812081108100810080f080d080d080d080c0ba9,0x8230822082208210820081f081e081d081d081c081b081a081a081908180817,0x82f082e082d082c082c082b082b082a082a0829082808270826082508250824,0x83b083a083a0839083808370836083508350834083408330832083108300830,0xbae08490bad08470bac08460bab0844084308420baa0840083f083e083d083c,0x858085708570856085508540853085208510850084f084e084e084c084c084b,0x86508640863086208610860085f085e085d085d085d085c085c085b085a0859,0xbb2087308730bb1087108700bb0086e086d0baf086b086a0869086808670866,0xbba0bb90bb8087d0bb70bb6087a087a0bb50bb40bb408770bb30bb308750875,0xbc40bc30bc30bc20bc10bc10bc00bbf0bbe0bbd0bbd0bbc0bbc088208810bbb,0xbce0bcd0bcc0bcc0bcb0bca0bca0bca0bc90bc80bc80bc70bc70bc60bc50bc4,0xbd60bd60bd50bd50bd50bd40bd30bd20bd20bd10bd10bd10bd00bcf0bcf0bcf,0xbe00bdf0bde0bde0bde0bdd0bdc0bdc0bdb0bdb0bda0bda0bda0bd90bd80bd7,0xbe70be60be60be60be60be50be40be40be30be30be20be10be10be10be00be0,0x8bc08bb0bee0bee0bed0bed0bec0bec0bec0bea0beb0bea0be90be80be70be7,0xbf108c208c208c108c108c10bf00bf00bf00bef0bef08bd08bd08bd08bc08bc,0xbf80bf80bf70bf60bf60bf50bf50bf50bf40bf40bf30bf20bf20bf10bf10bf1,0xc000bff0bfe0bfd0bfd0bfc0bfc0bfc0bfb0bfb0bfb0bfa0bf90bf90bf80bf8,0xc080c080c080c070c070c060c050c040c040c030c030c020c010c010c010c01,0xc100c100c100c0f0c0e0c0e0c0e0c0d0c0d0c0c0c0b0c0a0c0a0c0a0c090c09,0xc190c190c180c170c160c160c150c150c140c140c130c130c120c120c110c11,0xc2408f40c230c220c210c2108f10c200c1f0c1e0c1e0c1d0c1c0c1b0c1b0c1a,0x6f70c290c2908ff0c280c2808fd0c270c2708fb08fa0c2608f708f70c250c24,0xc2f090b090a09090908090709070c2e09050c2d0c2c09030c2b090209010c2a,0x9170c3106de0915091406e0091306e1091209110910090f090e090e0c30090c,0x9240923092209210920091f091e0c33091c091b091b0c32091a091909180918,0x9320931093109300930092f092e092d092c092b092a09290928092709260925,0x93f093e093e093d093c0c34093b093a09390938093709360935093409340933,0x94a0948094809470c3609460946094509450c35094309430942094209410940,0x953095309520c390c39095109510c380c38094f094f094d094d094c0c37094a,0x95c0c3e095b0c3d0c3d09580958095809580c3c0c3c0c3b0c3b095509550c3a,0xc440c430c420c420c420c410c410c410c410c400c400c400c400c3f0c3f0c3f,0xc490c480c470c470c470c470c470c460c460c450c450c450c450c440c440c44,0x96e096e0c4a0c4a0c4a0c4a096b096b096b096b096b096a096a096a0c490c49,0xc500c4f0c4e0c4e0c4e0c4d0c4d0c4c0c4b0c4b0c4b096f096f096f096e096e,0xc570c560c560c550c550c550c540c540c530c520c520c520c510c510c500c50,0xc600c5f0c5e0c5e0c5d0c5d0c5c0c5c0c5b0c5a0c5a0c590c590c590c580c57,0xc690c680c680c670c660c660c650c640c640c630c630c630c620c620c610c60,0xc750c740c730c730c720c710c710c700c700c6f0c6e0c6d0c6c0c6b0c6a0c6a,0xc820c810c800c7f0c7f0c7e0c7d0c7c0c7b0c7a0c790c780c770c770c760c76,0xc8f0c8e0c8d0c8c0c8b0c8a0c890c890c880c870c870c860c850c840c830c83,0x9bc09bb09bb09ba0c9309b809b809b70c9209b609b509b409b40c910c910c90,0x521052109c509c509c409c30c950c9409c109c009c009bf09be09be09bd09bc]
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

def localPhase3 : Phase := ⟨219,74,640,64⟩
def refs3 : Array ℕ := #[0xc99000c000b000b0c980008000700060c970c96000400030002000200010000,0xca50ca40ca30ca20ca10ca00c9f00160c9e0c9d0c9d0c9c0c9b0c9a000f0c99,0xcb10cb00caf0caf0cae0cad0cad0cac0cab0caa0ca90ca90ca80ca70ca70ca6,0xcbe0cbd0cbc0cbb0cba0cb90cb90cb90cb80cb70cb60cb50cb50cb40cb30cb2,0xccb0ccb0cca0cc90cc80cc70cc60cc50cc40cc30cc20cc10cc00cc00cc00cbf,0xcd30cd20cd20cd20cd10cd10cd10cd00cd00ccf0ccf0ccf0cce0ccd0ccc0ccc,0xcdb0cda0cda0cda0cda0cd90cd90cd90cd80cd80cd70cd60cd50cd40cd30cd3,0x590ce00cdf0cdf0cdf0056005600560cde0cde0cdd0cdd0cdd0cdc0cdb0cdb,0x5b005b005b005b005b005b005b005b005a005e005e005e005e005e0ce1005e,0x5d005c005b005b005b005b005b005b005b005b005b005b005b005b005b005b,0x9fb00620062006100610061006100600060005f005f005f005f005f005e005d,0xce4006900690ce30ce3006700670ce200650065006509fa00630063006309fb,0xcee0cee0cee0ced0ced0cec0ceb0cea0ce90ce80ce80ce70ce70ce60ce50ce5,0xcf90cf80cf80cf70cf60cf50cf40cf30cf20cf10cf10cf00cf000770cef0cef,0xd030d020d010d010d000d000cff0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cfa0cf9,0xd0e0d0d0d0d0d0c0d0c0d0b0d0a0d090d080d070d070d060d060d050d050d04,0xd1a00a10d190d190d180d170d170d160d15009b0d140d130d120d110d100d0f,0xad00ad00ac0d1f00ab00aa00aa0d1e00a70d1d0d1d00a50d1c0d1c00a30d1b,0xd220a1800b600b60d2100b400b400b30d2000b100b100b100b000af00af00ae,0xa1d0d270d270d260d260d250a1b0a1b0a1a0d240d240d230a1900b900b90d22,0xd300d2f0d2e0d2e0d2d0d2c0d2c0d2b0d2b0d2a0d290d290d280a1f0a1f0a1e,0xd3b0d3a0d3a0d390d380d370d370d360d350d350d340d340d330d320d310d30,0xd460d450d440d440d430d420d410d410d400d400d3f0d3f0d3e0d3d0d3d0d3c,0xd500d500d4f0d4f0d4e0d4d0d4d0d4c0d4c0d4b0d4a0d4a0d490d480d470d47,0xd5a0d5a0d5a0d590d580d570d570d560d550d540d540d530d530d520d510d51,0xd610d610d610d600d5f0d5e0d5e0d5e0d5d0d5d0d5d0d5c0d5c0d5b0d5b0d5b,0x10b010a010a010a01090d650d650d650d640d640d630d630d630d620d620d62,0xd680d690d680d680d670d670d670d670d660d660d66010e010e010e010e010b,0xd700d700d700d6f0d6e0d6e0d6e0d6e0d6d0d6d0d6d0d6c0d6a0d6b0d6b0d6a,0xd750d750d740d740d740d740d730d730d730d730d720d720d710d710d710d70,0xd7b0d7b0d7b0d7a0d7a0d7a0d790d790d780d780d780d770d760d760d760d75,0xd840d840d840d830d820d810d810cf00cf00d800d7f0d7e0d7d0d7d0d7c0d7c,0xd8e0d8d0d8d0d8c0d8b0d8a0d8a0d890d880d880d880d870d860d860d860d85,0x1400d95013e013c013c013b0d940d930d920d9201370d910d9001340d8f0d8e,0x14c014b014a01490148014701470d9901450d980d9701430d96014201420141,0x15901580157015601550154015301530152015101510150014f014e014e014d,0x16501650164016301620161016101610160015f015f015e015d015c015b015a,0x1740173017201710170016f016e016e016d016c016b016a0169016801670166,0xd9d0d9c01800d9b017f017d017d017b017b0d9a017901790178017701760175,0xda60da60da50da50da40da30da30da20da20da101850da00d9f0d9e0d9e0182,0xdb10db00daf0dae0dae0dad0dad0dac0dab0daa0daa0da90da90da80da80da7,0xdb80db80db70db70db70db60db60db50db50db40db40db30db30db20db20db2,0xdc00dc00dbf0dbf0dbe0dbd0dbd0dbd0dbc0dbc0dbc0dbb0dbb0dba0db90db9,0xdc80dc70dc70dc70dc60dc60dc50dc40dc20dc30dc20dc20dc10dc10dc10dc0,0x1bb0dce0dce0dcd0dcd0dcc0dcb0dcb0dcb0dca0dca0dca0dca0dc90dc90dc8,0xdd50dd40dd30dd30dd20dd20dd20dd10dd10dd00dd00dd00dcf0dcf0dcf01bb,0xdda0ddb0dda0dda0dd90dd90dd80dd80dd70dd70dd70dd70dd60dd60dd50dd5,0xde50de40de40de40de30de20de10de10de00de00de00ddf0dde0dde0ddd0ddc,0xdee0ded0ded0ded0dec0dec0dec0deb0dea0dea0de90de80de80de70de60de6,0xdf80df80df70df60df50df50df40df30df30df20df10df10df00df00def0dee,0xe000e000dff0dff0dfe0dfe0dfd0dfd0dfc0dfc0dfb0dfb0dfa0dfa0df90df9,0xe0a0e0a0e090e090e080e070e070e060e060e050e050e040e030e030e020e01,0xe160e160e150e140e130e120e120e110e100e100e0f0e0f0e0e0e0d0e0c0e0b,0xe230e220e210e200e1f0e1f0e1e02060e1d0e1c0e1c0e1b0e1a0e190e180e17,0x21a021a02190218021702170e25021502150213021302120e24020f020f020e,0xe280229022902270e2702250224022402220e2602200220021e021d021d021b,0xe2e023802380e2d0e2c02340e2b0232023202300e2a022f0e29022d022d022b,0x2480e3802460e370e360e35024202420e340e330e320e310e300e2f023b023b,0x254025302520251025002500e3f024f0e3e024e0e3d024c0e3c0e3b0e3a0e39,0x260025f025e025e025d025c025c025b025b025a025902580257025602550254,0x26a026902690269026802680267026702660265026502640263026202620261,0x2730273027302720271027102710270026f026f026e026d026c026b026b026b,0x27a027a02790279027902780278027702770277027602760276027502740273,0x27c027c027c027c027c027c027b027b027b027b027b027b027b027a027a027a,0xe430e430e430e420e420e420e420e410e410e410e400e400e400e40027c027c,0xe4b0e4a0e490e490e480e480e470e470e460e460e460e450e450e450e440e43,0xe540e540e530e520e510e500e4f0e4e0e4e0e4d0e4d0e4d0e4c0e4c0e4c0e4b,0xe5f0e5f0e5e0e5d0e5c0e5c0e5c0e5b0e5b0e5a0e590e580e570e560e560e55,0xe6a0e690e690e680e680e670e660e650e650e640e640e630e620e610e600e60,0xe780e770e760e750e740e740e730e720e710e700e6f0e6f0e6e0e6d0e6c0e6b,0xe860e850e840e830e820e810e810e800e7f0e7f0e7e0e7d0e7c0e7b0e7a0e79,0xe930e920e920e910e900e900e8f0e8e0e8e0e8d0e8c0e8b0e8a0e890e880e87,0x2da02d902d802d70e990e990e9802d402d302d30e970e970e9602cf0e950e94,0xea00e9f0e9f0e9e0e9d0e9c0e9c0e9b0e9b0e9a02da02da02db02db02db02db,0xead0eac0eab0eaa0ea90ea80ea80ea70ea60ea50ea40ea40ea30ea20ea102e5,0xeb90eb80eb80eb70eb60eb60eb50eb40eb30eb20eb10eb00eaf0eaf0eae0eae,0xec60ec50ec40ec30ec20ec10ec10ec00ebf0ebe0ebe0ebd0ebc0ebb0eba0eba,0xed30ed20ed10ed10ed00ed00ecf0ece0ecd0ecc0ecb0eca0ec90ec80ec70ec7,0xee10ee00ee00edf0ede0edd0edc0edb0eda0ed90ed90ed80ed70ed60ed50ed4,0xeed0eec0eec0eeb0eea0eea0ee90ee90ee80ee70ee60ee50ee40ee30ee30ee2,0xef50ef50ef50ef50ef40ef30ef20ef20ef20ef10ef10ef00eef0eef0eee0eed,0xefb03480efa0efa0efa0efa0ef90ef90ef80ef80ef70ef70ef70ef60ef60ef6,0xeff0eff0eff0eff0eff0efe0efd0efd0efd0efd0efd0efd0efc0efc0efc0efb,0xf050f040f040f040f040f030f030f010f010f010f010f020f020f010f000eff,0x35403530353035303520352035203520351035003500350034f034f0f050f05,0x35c035c035c035b035a03590359035803570357035703560356035603550354,0x3670366036603650364036303630362036203610360035f035f035e035d035d,0x37203710370036f036f036e036e036d036d036c036c036b036a036903690368,0x37f037e037d037c037b037a0379037803780377037703760375037403730373,0xf08038c038c038a0f0703890f06038703860385038403830382038203810380,0x39b039a039a03990f0c0397039603950f0b03940f0a0392039203900f09038e,0xf0e03a803a70f0d03a503a403a303a203a103a103a0039f039f039e039d039c,0xf150f140f140f130f1203b403b30f1103b003b00f1003ad03ad0f0f03aa03aa,0xf230f220f210f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f190f180f170f16,0xf2e0f2d0f2d0f2c0f2b0f2b0f2a0f290f280f270f270f260f260f250f240f24,0xf380f370f360f360f350f340f340f340f330f320f320f310f310f300f2f0f2e,0xf410f410f400f400f400f3f0f3e0f3d0f3d0f3c0f3b0f3b0f3a0f390f390f39,0xf4b0f4a0f490f490f480f470f470f470f460f460f450f450f440f430f420f42,0xf550f540f530f530f530f520f510f500f4f0f4e0f4d0f4c0f4c0f4c0f4b0f4b,0xf5c0f5c0f5b0f5b0f5a0f5a0f5a0f5a0f590f590f580f580f570f570f560f56,0xf630f620f620f620f610f610f600f5f0f5f0f5e0f5e0f5e0f5d0f5d0f5d0f5d,0xf6b0f6b0f6a0f690f690f690f680f680f680f670f670f660f650f650f640f63,0xf710f710f710f700f6f0f6f0f6e0f6e0f6d0f6d0f6d0f6d0f6c0f6c0f6c0f6b,0xf7b0f7b0f7a0f790f790f790f790f780f770f750f760f750f740f730f720f72,0xf820f820f820f810f800f800e600f7f0f7f0f7e0f7e0f7d0f7d0f7d0f7c0f7c,0xf8c0f8c0f8c0f8b0f8a0f890f880f880f870f870f860f860f850f850f840f83,0xf990f980f970f960f950f950f940f940f930f920f910f900f900f8f0f8e0f8d,0xfa30fa20fa20fa10fa00fa00f9f0f9e0f9e0f9d0f9d0f9c0f9b0f9b0f9a0f99,0x45e0fa80fa8045c0fa7045a0fa60459045704570fa504540454045204520fa4,0x46c046b046a04690468046804670466046504630463046204610fa90460045f,0x47904780477047604750474047304720471047004700faa046f046e046d046d,0x4860faf04850484048304820fae04810fad047f0fac047d0fab047c047b047a,0x4930fb004910490048f048e048e048d048c048b048b048a048a048904880487,0xfb50fb4049d0fb30fb3049b049b049904990fb2049704970495049504940fb1,0xfbe0fbe0fbd0fbd0fbc0fbb0fba04a40fb90fb80fb804a10fb70fb60fb6049f,0xfc70fc70fc70fc60fc60fc50fc40fc40fc40fc30fc20fc10fc10fc00fbf0fbf,0xfcd0fcc0fcc0fcc0fcc0fcb0fcb0fcb0fcb0fc90fca0fc90fc90fc80fc80fc8,0xfd20fd10fd10fd10fd10fd10fd00fcf0fcf0fcf0fcf0fcf0fcf0fce0fcd0fcd,0xfd90fd90fd80fd70fd70fd70fd70fd60fd60fd60fd60fd60fd50fd50fd40fd3,0xfe00fe00fdf0fde0fde0fde0fdd0fdc0fdc0fdb0fdb0fdb0fda0fda0fda0fda,0xfe80fe80fe70fe60fe60fe50fe50fe50fe40fe40fe30fe30fe30fe20fe10fe1,0xff10ff10ff00ff00fef0fee0fee0fee0fed0fed0fec0feb0feb0fea0fea0fe9,0xffb0ffa0ff90ff80ff70ff70ff70ff60ff60ff50ff40ff40ff30ff30ff30ff2,0x1006100510041004100310021002100110000fff0fff0ffe0ffd0ffd0ffc0ffc,0x1010100f100f100e100e100d100c100b100a100a100a10091008100810071007,0x101b101a101a1019101810181017101710161015101510141013101310121011,0x10281027102610251024102310231022102110211020101f101f101e101d101c,0x5200520102f051d051d051c051b102e102d102c102b102a10291028]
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

def localPhase4 : Phase := ⟨219,74,704,64⟩
def refs4 : Array ℕ := #[0x9c7052d052c052c103105290528052709c61030052505240523052305220521,0x103809cb09cb103709ca10361035053609c91034103409c810331032052f09c7,0x104009d6103f103f09d4103e103e103d103c09d2103b103a09cf1039103909cd,0x10481047104609df104509dd09dd09dd1044104309da104210421041104109d7,0x9ec09ec104f09ea104e09e909e9104d09e8104c09e7104b09e509e5104a1049,0x9f409f309f309f309f209f209f209f009f009ee09ee09ee05eb0a6f05ec05ec,0x57209f909f909f909f909f809f809f809f709f709f7056c09f609f609f509f4,0x577057700610061006105760576057609fb09fb05740574057409fa05720572,0x57905790579057905790579057a05790578005f005f005f005f005f005f005f,0x57d057d05790579057905790579057905790579057905790579057905790579,0x105410531053105210521052105210511051105010501050105010501050057d,0x105c105b105b105a105a10591059105810571057105710561055105510551054,0x1065106510651064106410631063106210611061106110601060105f105e105d,0x107110701070106f106e106d106c106b106a1069106910681068106710661066,0x107b107a10791079107810781077107610751074107410731073107210721071,0xd0e108410840d0c0d0c1083108210811080107f107f107e107e107d107d107c,0xd1a00a10d190d190d180d170d170d160d15009b0d140d130d120d110d110d0f,0xad00ad00ac0d1f00ab00aa00aa0d1e00a70d1d0d1d00a50d1c0d1c00a30d1b,0xd220a1800b600b60d2100b400b400b30d2000b100b100b100b000af00af00ae,0xa1d0d270d270d260d260d250a1b0a1b0a1a0d240d240d230a1900b900b90d22,0xd300d2f0d2e0d2e0d2d0d2c0d2c0d2b0d2b0d2a0d290d290d280a1f0a1f0a1e,0xd3b0d3a0d3a0d390d380d370d370d360d350d350d340d340d330d320d310d30,0xd460d450d440d440d430d420d410d410d400d400d3f0d3f0d3e0d3d0d3d0d3c,0xd5010850d4f0d4f0d4e0d4d0d4d0d4c0d4c0d4b0d4a0d4a0d490d480d470d47,0x108e108e108e108d108c108b108b108a1089108810880d530d53108710860d51,0x1094109410940a57109310921092109210911091109110901090108f108f108f,0x10c0a5a0a5a0a5a05d8109710971097109610960a590a590a59109510951095,0xa5d0a5d0a5d0a5d0a5c0a5c0a5c109910980a5b1098010d010d010d010d010c,0x109c109c109c0a62109b109b109b109b0a600a600a600a60109a109a109a109a,0x10a210a110a010a010a010a0109f109f109f109f109e109e109d109d109d109c,0x9f109f109f10564056405640a6c0a6c0a6b0a6b0a6b10a30a6a0a6a0a6a10a2,0xa7210a60a720a710a7010a510a50a6e0a6e0a6d0a6d09ee10a410a409f009f0,0x5fa0a790a7905f80a780a770a7705f60a760a760a760a750a740a740a740a73,0x607060606050604060406030a7c060105ff05ff05fe0a7b05fd05fc0a7a05fa,0x10a7061406130612061106100610060f060e060d060c060b060a060906090608,0x623062306210620061f061e061d061d061c061b10a806190618061706170615,0x62c062c062b062a06290521052105210522062806280627062610a906250624,0x63b063a06390638063706360635063506340633063206310630062f062e062d,0xa82064906480647064606450645064306430a8106410640063f063e063d063c,0x10ab10ab0a870a8710aa0a860a860a850a85064e064d0a84064c0a830a83064a,0x10b20a8d0a8d10b110b110b010af0a8a10ae10ad10ad0a890a8910ac10ac0a88,0x10b910b910b810b810b810b710b710b610b610b510b510b410b410b310b310b3,0x10c110c010bf10bf10be10bd10bd10bd10bc10bc10bc10bb10bb10ba10ba10ba,0x10c710c610c610c610c510c510c410c410c310c310c310c310c210c210c210c1,0x10ce10cd10cd10cc10cc10cc10cb10cb10cb10ca10ca10ca10ca10c910c810c7,0x10d110d010d010d00aac0aac0aac0aab0aab0aaa0aaa0aaa0683068310cf10ce,0x10d510d510d510d510d410d40ab20ab210d310d310d310d310d210d210d110d1,0x10de10dd10dd10dd10dc10db10da10da10d910d910d910d810d710d710d610d6,0x10e710e610e610e610e510e510e510e410e310e310e210e110e110e010df10df,0x10f210f110f010ef10ee10ee10ed10ec10ec10eb10ea10ea10e910e910e810e7,0x10fb10fb10fa10fa10f910f910f810f810f710f710f610f610f510f510f410f3,0x11061106110511041103110211011100110010ff10ff10fe10fd10fd10fd10fc,0xaf00af00aef110f110e110d110c110b110a110a110911090ae8110811081107,0xaf606d206d211140af50af50af406ce111311120af30af20af1111111111110,0x6e006e006e006df06de06de0af806dc06dc06da06da06d911150af706d606d5,0x11170afc090806eb090a06ea0afb0afb0afa111606e606e606e40af9091206e1,0x1120111f111f111e111d111c111b0c2a0c2a0901111a06f31119111811180afd,0x112e112d112c112b112a11291128112811271126112511241123112211211121,0xb0c11370b0a11360b090b0911350b0811340b0711330b06113211311130112f,0x7210720071f071f071e071d071c071b071b0b0f071a0b0e07190b0d0b0d0b0c,0x72c072b072b072b072a072a0729072907280727072607250724072307230722,0x73607360735073407330733073307320731073107310730072f072e072d072d,0x73c073c073c073c073c073b073a073907390739073807380738073707370736,0x73e073e073e073e073e073e073e073e073e073e073d073d073d073c073c073c,0x744074407440b100b1011380b100741074107410741074107410741073e073e,0xb16113b0b150b150b140b14113a113a0b130b1311390b110b110b110b110744,0xb1d0b1d114111400b1a113f113f0b190b19113e113e113e113d113d113c0b16,0x114911490b28114811471147114711461146114511440b2111430b1f0b1f1142,0xb351152115111501150114f114f114e114e114d114d114c114b0b2b114a114a,0x1160115f115e115d115c115c115b115a11591158115711571156115511541153,0x116c0b4c116b116a1169116811681167116611660b4611651164116311621161,0x1176117511750b541174117411730b520b52117211711170116f116e0b4e116d,0x79c079b079a07990b580b5811780796079507950b570b57117707910b560b55,0x117f117e117e117d117c117b117b117a117a1179079c079c079d079d079d079d,0x118c118b118b118a118911881187118611851184118311831182118111800b59,0x11981197119711961195119511941193119211911190118f118e118e118d118d,0x11a511a411a411a311a211a111a0119f119e119d119d119c119b119a11991199,0x11b011af11ae11ae11ad11ad11ac11ac11ab11ab11aa11a911a811a711a611a6,0x11bb11ba11ba11ba11b911b911b811b711b611b511b511b411b311b211b211b1,0x11c711c611c611c511c411c411c311c311c211c111c111c011bf11be11bd11bc,0x11ce11ce11ce11ce11cd11cc11cb11cb11cb11ca11ca11c911c811c811c811c7,0x11d10ba40ba40ba40ba40ba4080208020803080311d011d011d011cf11cf11cf,0x11d311d311d311d311d311d211d211d211d211d211d211d211d111d111d111d1,0xf050f040f040f040f040f030f030f010f010f010f010f010f010f0111d411d3,0xba90ba803530ba811d50352035203520351035003500350034f034f0f050f05,0x816081508150814081308120812081108100810080f080d080d080d080c0ba9,0x8230822082208210820081f081e081d081d081c081b081a081a081908180817,0x82f082e082d082c082c082b082b082a082a0829082808270826082508250824,0x83b083a083a0839083808370836083508350834083408330832083108300830,0xbae08490bad08470bac08460bab08440843084208410840083f083e083d083c,0x858085708570856085508540853085208510850084f084e084e084c084c084b,0x11d70864086311d608610860085f085e085d085d085d085c085c085b085a0859,0x11e011df11df11de11dd11dc0bb011db11da0baf11d90869086911d808660866,0x11ec11eb11ea11e911e911e811e711e711e611e511e511e411e311e311e211e1,0x11f711f611f611f511f411f411f311f211f111f011f011ef11ef11ee11ed11ed,0x1201120011ff11ff11fe11fd11fd11fd11fc11fb11fb11fa11fa11f911f811f7,0x120a120a12091209120912081207120612061205120412041203120212021202,0x12141213121212121211121012101210120f120f120e120e120d120c120b120b,0x121c121b121a121a121a12191218121812171217121612151215121512141214,0x12241224122312231222122212221222122112211220121f121e121d121d121d,0x122b122a122a122a122912291228122712271226122612261225122512251225,0x123312331232123112311231123012301230122f122e122d122c122c122c122b,0x123a123a12391238123712371237123712361236123612361235123512341233,0x1242124212421241124112411240123f123e123d123d123d123c123c123b123b,0x124a124a124a1249124812481248124712471246124512441244124412431243,0x12551255125412531252125112501250124f124f124e124e124d124d124c124b,0x1260125f125f125e125d125d125c125c125b125a125912581258125712571256,0x111b1267126712661265126512641263126312620b0007010b010b0112611260,0xc2f126f126e0909126d0907126c0c2e0c2d0c2d126b0c2b0c2b126a12691268,0x917091606de0915091406e0091306e1091209100910090f090e12700c30090c,0x9240923092209210920091f091e091d091c091b091b0c32091a091909180918,0x12730931127209301271092f092e092d092c092b092a09290928092709260925,0x127912781278093c1277093b093b127609391275093709350935127412740933,0x12821281128112801280127f127f127e127e127d127c127c127b127b0940127a,0x128e128e128d128d128c128b128b128a12891288128812871286128512841283,0x12971297129612951295129412931293129312921292129112911290128f128f,0x129d129c129b129b129b129a129a129a129a1299129912991299129812981298,0x12a212a212a112a112a112a112a0129f129f129f129f129f129f129e129d129d,0x12a812a812a712a612a612a612a612a512a512a512a512a512a412a412a312a3,0x12af12af12ae12ad12ad12ad12ac12ab12ab12aa12aa12aa12a912a912a912a9,0x12b812b712b612b512b512b412b412b412b312b312b212b212b212b112b012b0,0x12c212c212c112c112c012bf12bf12bf12be12be12bd12bc12bc12bb12ba12b9,0x12cc12cb12cb12ca12c912c912c912c812c812c712c612c612c512c512c412c3,0x12d812d712d712d712d612d512d512d412d312d212d112d012cf12ce12cd12cd,0x12e312e212e212e112e112e012df12de12dd12dc12dc12db12da12da12d912d9,0x12ef12ee12ed12ec12eb12ea12e912e912e812e712e712e612e512e512e412e4,0x12fb12fa12f912f812f712f612f612f512f412f412f312f212f212f112f112f0,0x521052109c509c513000c950c950c9409c112ff12ff12fe12fd12fd12fc12fb]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((182:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2_p hR1_g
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
      · have hR2_p : φ ∈ Icc ((182:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2_p hR1_g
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
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/2048)) ((704:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((704:ℝ)*(Real.pi/2048)) ((768:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
