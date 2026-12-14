import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
  | 0 => #[0x3f3c00,0x403c00,0x10000f403c01,0x1c001c403c02,0x400040413c03,0x480047413c04,0x4f004f413c05,0x650064423c06,0x6c006b423c07,0x7e007d433c08,0x850083433c09,0x8c008a433c0a,0x950093443c0a,0x9c0099443c0b,0xab00a8453c0c,0xb200ae453c0d,0xb800b4453c0e,0xbf00bb463c0e,0xc600c1463c0f,0xd300cd473c10,0xda00d3473c11,0xe600df483c12,0xed00e5483c13,0xf200eb493c13,0xf900f0493c14,0x10400fb4a3c15,0x10b01014a3c16,0x116010b4b3c17,0x11d01114b3c18,0x12101164c3c18,0x128011b4c3c19,0x13301254d3c1a,0x139012a4d3c1b,0x13d012e4e3c1b,0x14401344e3c1c,0x14e013d4f3c1d,0x15501424f3c1e,0x1580146503c1e,0x15f014b503c1f,0x1690154513c20,0x16f0159513c21,0x173015d523c21,0x17a0162523c22,0x17d0165533c22,0x183016a533c23,0x18d0173543c24,0x197017b553c25,0x19e0180553c26,0x1a10183563c26,0x1a60186563b27,0x1aa018a573c27,0x1b1018f573c28,0x1b90195583b29,0x1ba0197583c29,0x1c4019e593c2a,0x1c901a1593b2b,0x1cc01a45a3b2b,0x1d301a85a3b2c,0x1d601ab5b3b2c,0x1dc01af5b3b2d,0x1df01b25c3b2d,0x1e501b65c3b2e,0x1e801b85d3b2e,0x1ef01bc5d3b2f]
  | 1 => #[0x1f101bf5e3b2f,0x1f801c35e3b30,0x1fa01c55f3b30,0x20101c95f3b31,0x20a01cf603b32,0x21301d5613b33,0x21901d9613b34,0x21c01db623b34,0x22501e0633b35,0x22e01e6643b36,0x23401e9643b37,0x23701eb653b37,0x23d01ee653b38,0x24001f0663b38,0x24601f3663b39,0x24801f5673b39,0x24f01f7673b3a,0x25101f9683b3a,0x25801fc683b3b,0x25a01fd693b3b,0x2600200693b3c,0x26101fe6a3a3c,0x26302026a3b3c,0x26902046a3b3d,0x26802016a3a3d,0x26a02026b3a3d,0x27002046b3a3e,0x27202066c3a3e,0x27902086c3a3f,0x27702076b3a3f,0x26f02016b393e,0x26d02006a393e,0x26601fd6a393d,0x26401fc69393d,0x25d01fa69393c,0x25b01f868393c,0x25501f668393b,0x25301f467393b,0x24c01f267393a,0x24a01f066393a,0x24301ed663939,0x24101eb653939,0x23801e7643938,0x23701e4643838,0x22f01e2633937,0x22e01df633837,0x22501da623836,0x21f01d7623835,0x21c01d5613835,0x21301d0603834,0x20a01ca5f3833,0x20101c45e3832,0x1f801be5d3831,0x1ef01b85c3830,0x1e601b25b382f,0x1df01ae5b382e,0x1dc01ab5a382e,0x1d601a75a382d,0x1d201a359372d,0x1cd01a059382c,0x1ca019e58382c,0x1c2019858372b,0x1bf019557372b,0x1b9019157372a]
  | 2 => #[0x1b00189563729,0x1a60182553728,0x19c017b543727,0x1960176543726,0x1930173533726,0x18c016e533725,0x1820166523724,0x17c0161523723,0x179015e513723,0x1720159513722,0x16e0156503722,0x1680151503721,0x15e01484f3720,0x15801434f371f,0x154013f4e371f,0x14d013a4e371e,0x14801354d361e,0x14201304d361d,0x13c012b4d361c,0x13101214c361b,0x12601184b361a,0x12001124b3619,0x11b010e4a3619,0x11501084a3618,0x10900fe493617,0x10300f8493616,0xf700ed483615,0xf000e8483614,0xe400dc473613,0xde00d6473612,0xd100ca463611,0xca00c5463610,0xbd00b845360f,0xb600b145350e,0xaf00aa44350e,0xa800a444350d,0xa1009d44350c,0x92008f43350b,0x8b008843350a,0x840082433509,0x790077423509,0x720070423508,0x6b006a423507,0x640063423506,0x560055413506,0x4e004e413505,0x470046413504,0x400040413503,0x270026403503,0x1b001b403502,0xf000f403501,0xf000f403401,0x403500,0x3f3500,0x3f3400,0x3f3401,0x3f3402,0x3e3403,0x3e3404,0x3e3405,0x3e3406,0x3d3407,0x3d3408,0x1a00183d3409]
  | 3 => #[0x32002f3d340a,0x4200403d340b,0x42003f3d330b,0x3c00383c340c,0x4c00483c340d,0x4b00473c330d,0x5900553c330e,0x6600613c330f,0x72006c3c3310,0x7d00763c3311,0x8700803c3312,0x91008a3c3313,0x9b00933c3314,0xa5009c3c3315,0xae00a43c3316,0xb800ad3c3317,0xc100b53c3318,0xc000b43c3218,0xca00bd3c3319,0xd900cc3d331a,0xd900cb3d321a,0xe100d23d321b,0xe900d93d321c,0xf100e03d321d,0xfa00e73d321e,0x10200ee3d321f,0x10800f43e321f,0x10f00fa3e3220,0x11701013e3221,0x11f01073e3222,0x12c01133f3223,0x13401193f3224,0x13301173f3124,0x13a011d3f3125,0x1460128403126,0x14e012d403127,0x1590137413128,0x161013c413129,0x16c014542312a,0x173014b42312b,0x17e015343312c,0x184015643302d,0x189015c44312d,0x190016044312e,0x18e015e44302e,0x192016145302e,0x199016645302f,0x1a0016b453030,0x1a3016e463030,0x1aa0172463031,0x1ae0175473031,0x1b50179473032,0x1bf0180483033,0x1c90187493034,0x1d0018b493035,0x1d3018e4a3035,0x1d1018b4a2f35,0x1d8018f4a2f36,0x1db01914b2f36,0x1de01934c2f36,0x1e401974c2f37,0x1ee019c4d2f38,0x1f801a24e2f39,0x1fa01a44f2f39]
  | 4 => #[0x20101a74f2f3a,0x20401a9502f3a,0x20201a5502e3a,0x20901a8502e3b,0x20b01aa512e3b,0x20e01ac522e3b,0x21401ae522e3c,0x21701b0532e3c,0x22001b4542e3d,0x22301b6552e3d,0x22301b3562d3d,0x22a01b5562d3e,0x22c01b7572d3e,0x22e01b8582d3e,0x23101b9592d3e,0x23701bb592d3f,0x23a01bc5a2d3f,0x23c01be5b2d3f,0x23a01b95b2c3f,0x23c01ba5c2c3f,0x23f01bb5d2c3f,0x24101bc5e2c3f,0x24301bd5f2c3f,0x24101b85f2b3f,0x23d01b8602b3e,0x24001b9612b3e,0x23a01b8612b3d,0x23401b7612b3c,0x23401b2622a3c,0x22e01b1622a3b,0x22801b0622a3a,0x22001aa622939,0x22201af622a39,0x21a01a8622938,0x21501a7622937,0x20f01a6622936,0x20901a4622935,0x20601a3612935,0x20001a1612934,0x1ff019d612834,0x1f9019b612833,0x1f30199612832,0x1f10198602832,0x1eb0196602831,0x1e50194602830,0x1dd01905f282f,0x1db018c5f272f,0x1d7018e5f282e,0x1cd01865e272d,0x1c701845e272c,0x1bf017f5d272b,0x1b9017d5d272a,0x1b101785c2729,0x1a801735b2728,0x1a201705b2727,0x1a1016d5b2627,0x19801685a2626,0x19301655a2625,0x1900162592625,0x18a015f592624,0x1810159582623,0x17c0156582622,0x1730150572621,0x1690147562520]
  | 5 => #[0x163014456251f,0x15a013d55251e,0x151013654251d,0x148012f53251c,0x142012b53251b,0x139012352251a,0x1340120522519,0x12f011a512419,0x12a0118512518,0x1260113502518,0x120010e502417,0x11a010a502416,0x11601064f2416,0x11001024f2415,0x10600f94e2414,0xfc00f04d2413,0xf700ec4d2412,0xf100e74c2412,0xec00e34c2411,0xe700dd4b2411,0xe100d94b2410,0xd600cf4a240f,0xd600ce4a230f,0xd100ca4a230e,0xc500bf49230d,0xb900b448230c,0xb400b048230b,0xa800a447230a,0xa0009c46230a,0x9b0098462309,0x960093462308,0x8d008a452308,0x880086452307,0x790077442206,0x680067432205,0x640063432204,0x550055422204,0x510050422203,0x390039412202,0x380038412201,0xe000e402201,0x402200,0x3f2200,0x3f2100,0x3e2101,0x3d2101,0x3d2102,0x3c2103,0x3b2104,0x3b2105,0x3a2105,0x3a2106,0x392107,0x392108,0x382008,0x382009,0x37200a,0x37200b,0x36200c,0x35200d,0x34200e,0x34200f,0x332010,0x331f10]
  | 6 => #[0x331f11,0x321f12,0x311f13,0x311f14,0x301f14,0x301f15,0x2f1f16,0x2f1f17,0x2e1f17,0x2e1e18,0x2e1e19,0x2d1e1a,0x2d1e1b,0x2c1e1c,0x2c1e1d,0x2b1e1e,0x1300062b1e1f,0x2b1d1f,0x800012a1d20,0x3b00262a1d21,0x54003b2a1d22,0x400029291d22,0x58003e291d23,0x6b004e291d24,0x7b005d291d25,0x6e0051281d25,0x7f005f281d26,0x7b005a281c26,0x8a0067281c27,0x8d0069271c28,0x9b0074271c29,0xa8007f271c2a,0xb40088271c2b,0xbf0091271c2c,0xbc008d271b2c,0xc70096271b2d,0xbf008f261b2d,0xca0097261b2e,0xd5009f261b2f,0xe000a7261b30,0xea00ae261b31,0xf000b0261a32,0xfa00b7261a33,0x10000bc271a33,0x10900c2271a34,0x11200c8271a35,0x11b00cd271a36,0x11700c8271936,0x12500d1281937,0x12e00d6281938,0x13600db281939,0x13b00de291939,0x14300e329193a,0x13f00dd29183a,0x14400e02a183a,0x14c00e42a183b,0x15000e72b183b,0x15800eb2b183c,0x15c00ee2c183c,0x16400f12c183d,0x16000ea2c173d,0x16400ed2d173d,0x16f00f22e173e,0x16f00ee2f163e]
  | 7 => #[0x17400f52f173e,0x17300f030163e,0x17a00f230163f,0x17e00f431163f,0x18200f732163f,0x18100f133153f,0x18500f334153f,0x18900f435153f,0x18d00f636153f,0x19100f837153f,0x18c00ef37143f,0x19000f138143f,0x19300f239143f,0x18d00f139143e,0x19100f33a143e,0x19400f43b143e,0x19300ec3c133e,0x18e00eb3c133d,0x19100ec3d133d,0x19500ed3e133d,0x18f00ed3e133c,0x18e00e43f123c,0x19300ee3f133c,0x19200e540123c,0x18c00e540123b,0x18f00e541123b,0x18d00e642123a,0x18c00dc43113a,0x18600dc431139,0x18400dc441138,0x18200dd451137,0x18000dd461136,0x17c00d2461036,0x17600d2461035,0x17a00d2471035,0x17500d2471034,0x17300d2481033,0x16f00c7480f33,0x16e00d2481032,0x16500c7480f31,0x16800c7490f31,0x16300c7490f30,0x15e00c7490f2f,0x16200c84a0f2f,0x15d00c84a0f2e,0x15400bc4a0e2d,0x14f00bc4a0e2c,0x14e00bc4b0e2b,0x14900bc4b0e2a,0x14500bc4b0e29,0x14000bc4b0e28,0x13800b94b0d27,0x13300b94b0d26,0x12e00b94b0d25,0x12a00b94b0d24,0x12500b94b0d23,0x12200b94b0c23,0x12000b94b0d22,0x11900b94b0c21,0x11400b94b0c20,0x11000b94b0c1f,0x10c00b94b0c1e,0x10700b94b0c1d,0x10300b94b0c1c]
  | 8 => #[0x10000b94b0b1c,0xf700b14a0b1b,0xf200b14a0b1a,0xee00b14a0b19,0xea00b14a0b18,0xe000a8490b17,0xdc00a8490b16,0xd700a8490b15,0xd100a8490a14,0xc7009e480a13,0xc3009e480a12,0xbf009e480a11,0xb40094470a10,0xb00094470a0f,0xae009447090f,0xac0094470a0e,0xa40089460a0e,0x9f008946090d,0x9b008946090c,0x8e007d45090b,0x8b007d45090a,0x7d0072440909,0x790070440908,0x760070440907,0x690062430807,0x660061430806,0x620061430805,0x50004f420804,0x4f004f420803,0x3a0039410803,0x380038410802,0x380038410701,0xb000b400801,0x400800,0x3f0700,0x3e0700,0x3e0701,0x3d0702,0x3d0703,0x3c0704,0x3b0704,0x3b0605,0x3b0606,0x3a0607,0x390607,0x390608,0x380609,0x37060a,0x37060b,0x36060c,0x35060d,0x35050d,0x35050e,0x34050f,0x33050f,0x330510,0x320511,0x310512,0x310412,0x300413,0x300414,0x2f0415,0x2e0416,0x2e0417]
  | 9 => #[0x2d0417,0x2c0418,0x2c0419,0x2b041a,0x2b031a,0x2a031b,0x2a031c,0x29031c,0x29031d,0x28031e,0x27031f,0x27021f,0x270320,0x260320,0x260221,0x250221,0x250222,0x250223,0x240223,0x240224,0x230224,0x230225,0x220225,0x220126,0x210127,0x210128,0x200128,0x200129,0x1f012a,0x1f002a,0x1f012b,0x1e012b,0x1e002c,0x1d002c,0x1d002d,0x1c002e,0x1c002f,0x1b002f,0x1b0030,0x1a0030,0x1a0031,0x190031,0x190032,0x190033,0x180033,0x180034,0x170034,0x170035,0x160036,0x160037,0x150037,0x150038,0x140038,0x140039,0x130039,0x13003a,0x13003b,0x12003b,0x12003c,0x11003c,0x11003d,0x10003d,0x10003e,0x11003e]
  | 10 => #[0x11003f,0x12003f,0x13003f,0x14003f,0x15003f,0x15013f,0x15003e,0x16013e,0x17013e,0x18013e,0x18013d,0x18023d,0x19023d,0x19023c,0x1a023c,0x1b023c,0x1b033b,0x1c033b,0x1c023b,0x1d033b,0x1d033a,0x1e033a,0x1e0339,0x1f0339,0x200439,0x200438,0x210438,0x210437,0x220437,0x220436,0x230436,0x240435,0x260004250534,0x41000b260534,0x2a0005260533,0x43000c270533,0x2e0006270532,0x330007280531,0x540015280631,0x63001c290631,0x560017290630,0x5700182a062f,0x66001f2b062f,0x5a001a2b062e,0x6800212c062e,0x5c001c2c062d,0x6a00232d062d,0x5e001e2d062c,0x6f002a2d072c,0x71002c2e072b,0x72002e2f072a,0x740030300729,0x69002b300728,0x760033310728,0x770038310827,0x79003a320826,0x6e0030320726,0x6f0035320825,0x7b003d330825,0x710038330824,0x74003b340823,0x76003e350822,0x6d0039350821,0x750042350921]
  | 11 => #[0x770045360920,0x6e003f36091f,0x7a004937091f,0x71004337091e,0x67003d37091d,0x6b004238091c,0x710049380a1c,0x74004d390a1b,0x65004139091a,0x6b0047390a1a,0x6f004c3a0a19,0x6600463a0a18,0x5c003f3a0a17,0x6b004c3b0a17,0x6200463b0a16,0x58003f3b0a15,0x5c00443b0b15,0x62004b3c0b14,0x5800443c0b13,0x4e003c3c0b12,0x5600453d0b11,0x4d003d3d0b10,0x4200353d0b0f,0x4d00403e0b0e,0x4300383e0b0d,0x45003b3e0c0d,0x3b00323e0c0c,0x2f00283e0c0b,0x20001a3e0c0a,0x3500303f0c09,0x2b00263f0c08,0x1d001a3f0c07,0x1f001c3f0d07,0xa00073f0d06,0x3f0c05,0x3f0d04,0x3f0d03,0x3f0d02,0x3f0d01,0x3f0d00,0x3f0e00,0x3f0e01,0x3f0e02,0x3f0e03,0x3f0e04,0x3f0e05,0x3e0e06,0x3e0e07,0x3e0f07,0x3e0f08,0x13000f3e0f09,0x2800223e0f0a,0x3d0f0a,0x3d0f0b,0x24001d3d0f0c,0x34002c3d0f0d,0x28001f3c100e,0x36002b3c0f0f,0x39002f3c100f,0x2d00223b1010,0x3d00313b1011,0x4b003d3b1012,0x4400353a1013,0x5100403a1014]
  | 12 => #[0x4f003e391115,0x5c0049391116,0x670052391117,0x580044381117,0x64004e381118,0x6f0057381119,0x61004a371119,0x6d005437111a,0x6b005036111b,0x76005a36111c,0x6d005235121c,0x79005c35121d,0x84006435121e,0x78005934121e,0x83006234121f,0x830060331220,0x8e0069331221,0x83005f321221,0x92006c321322,0x8e0066311223,0x92006b311323,0x93006b301324,0x9e0073301325,0x94006a2f1325,0x9f00722f1326,0xa000722e1327,0xa600772d1428,0xb1007e2d1429,0xa800772c1429,0xb3007e2c142a,0xaa00772b142a,0xb5007f2b142b,0xac00772a142b,0xb7007f2a142c,0xb9007f29142d,0xc0008628152e,0xc3008627152f,0xbb007f26152f,0xc60087261530,0xd0008e261531,0xc90088251531,0xc10081241531,0xcc0089241532,0xcf008a231533,0xd40090231633,0xcd008a221633,0xd80091221634,0xd0008b211634,0xdb0092211635,0xd4008c201635,0xdf0093201636,0xd7008e1f1636,0xdd00941f1736,0xe7009b1f1737,0xdb008f1e1637,0xda00901d1737,0xe500971d1738,0xde00911c1738,0xe900981c1739,0xe200931b1739,0xed009a1b173a,0xeb009b1a183a,0xf0009d19183b,0xe9009818183b]
  | 13 => #[0xf4009f18183c,0xee009a17183c,0xe7009416183c,0xed009b16193c,0xf800a216193d,0xf1009d15193d,0xf6009f14193e,0xf0009a13193e,0xef009b121a3e,0xfa00a3121a3f,0xf4009d111a3f,0xf3009f101b3f,0xf900a5101c3f,0xed009d101c3e,0xe00094101c3d,0xe6009a101d3d,0xed00a0111d3d,0xe00097111d3c,0xe7009d121d3c,0xdb0094121d3b,0xe00099121e3b,0xe7009f131e3b,0xda0096131e3a,0xd50093141e39,0xc70089141e38,0xcf0090151e38,0xc7008b151f37,0xc10087161f36,0xb3007c161f35,0xbb0084171f35,0xad0078171f34,0xb60080181f34,0xa70075181f33,0xac007a182033,0xa60076192032,0x960069192031,0xa000721a2031,0x9000651a2030,0x9b006e1b2030,0x8a00601b202f,0x84005c1c202e,0x8900611c212e,0x7700521c212d,0x83005d1d212d,0x70004d1d212c,0x7d00591e212c,0x6900481e212b,0x6200431f212a,0x49002d1f2129,0x5b003d202129,0x400026202128,0x47002d202228,0x3e0025212227,0x35001e222226,0x2a0015232225,0x232224,0x1c000b242224,0x242223,0x252222,0x252321,0x262321,0x272320,0x27231f,0x28231e]
  | 14 => #[0x29231e,0x29231d,0x29231c,0x2a231c,0x2b231b,0x2b231a,0x2b241a,0x2c2419,0x2d2419,0x2d2418,0x2d2417,0x2e2417,0x2f2416,0x2f2415,0x302415,0x302414,0x312414,0x312413,0x322412,0x322512,0x332511,0x332410,0x342510,0x34250f,0x35250e,0x35250d,0x36250d,0x36250c,0x37250c,0x37250b,0x38250a,0x392509,0x392508,0x3a2608,0x3a2607,0x3b2606,0x3b2605,0x3c2604,0x3d2603,0x3d2602,0x3e2601,0x3f2600,0x3f2700,0x402700,0xe000e402701,0x390039412702,0x3f003e412703,0x560055422704,0x5c005b422705,0x620060422706,0x6e006d432706,0x740072432707,0x7a0078432808,0x840082442808,0x8a0087442709,0x90008d44280a,0x9f009b45280b,0xa500a045280c,0xab00a645280d,0xb800b246280e,0xbe00b846280f,0xc400bd462810,0xca00c2462811,0xd100c8472811]
  | 15 => #[0xd700ce472912,0xde00d4472913,0xe400d9472914,0xea00de472915,0xf600e9482916,0xfc00ee482917,0x10200f3482918,0x10900f8482919,0x11000fe482a1a,0x1160103482a1b,0x11a010749291b,0x11c0108482a1c,0x1270112492a1d,0x12e0117492a1e,0x134011b492a1f,0x13b0120492a20,0x1410125492a21,0x148012a492a22,0x14e012f492a23,0x14b012d482b23,0x1560135492b24,0x1580136482b25,0x15f013b482b26,0x1660140482b27,0x16c0144482b28,0x1730149482b29,0x16f0145472b29,0x176014a472b2a,0x17d014e472b2b,0x17e0151472c2b,0x1850155472c2c,0x18c015a472c2d,0x1890157462c2d,0x18f015b462c2e,0x196015f462c2f,0x193015d452c2f,0x19a0161452c30,0x1a10165452c31,0x19e0162442c31,0x1a50167442c32,0x1aa016b432d33,0x1b1016f432d34,0x1ae016d422d34,0x1b50171422d35,0x1b90172412d36,0x1c10177412d37,0x1be0174402d37,0x1c50178402d38,0x1c101753f2d38,0x1c301793f2e38,0x1c7017a3e2e39,0x1cb017b3d2e3a,0x1c801793c2e3a,0x1cf017d3c2e3b,0x1cc017a3b2e3b,0x1d0017c3a2e3c,0x1cf017c392f3c,0x1d70181392f3d,0x1d3017e382f3d,0x1d0017b372f3d,0x1d80180372f3e,0x1d4017d362f3e,0x1d1017a352f3e,0x1cd0177342f3e]
  | 16 => #[0x1d5017c342f3f,0x1d20179332f3f,0x1d4017d33303f,0x1d1017a32303f,0x1cd017731303f,0x1ca017430303f,0x1c601712f303f,0x1c3016f2e303f,0x1bf016c2d303f,0x1c2016f2d313f,0x1bc01692c303f,0x1be016c2c313f,0x1ba01692b313f,0x1b201632b313e,0x1ae01602a313e,0x1ab015d29313e,0x1a2015729313d,0x19e015428313d,0x19c015427323d,0x193014e27323c,0x18f014a26323c,0x186014426323b,0x182014025323b,0x179013a25323a,0x1700133253239,0x16b012f243239,0x16d0132243339,0x164012b243338,0x1620128243238,0x15f0127233338,0x15a0124243337,0x14c0118233336,0x1420110233335,0x1380108233334,0x12e0100233333,0x12300f8233332,0x11b00f2233431,0x10e00e6233330,0x11000e9233430,0x10500e023342f,0xfa00d623342e,0xf400d224342d,0xe900c924342c,0xdd00be24342b,0xd000b324342a,0xd800ba25342a,0xcb00b0253429,0xbe00a4253428,0xc000a6253528,0xbb00a2263527,0xab0094263426,0xae0096263526,0x9f0089263525,0x9a0085273524,0x8a0076273523,0x840072283522,0x720061283521,0x6d005c293520,0x57004829351f,0x5100422a351e,0x3200262a351d,0x28001d2b351c,0x1d00132c351b,0x1c00132c361a]
  | 17 => #[0x1800102d3619,0x14000d2d3618,0xf000a2e3617,0xa00072f3616,0x500042f3615,0x303614,0x303613,0x313613,0x313612,0x323611,0x323610,0x33360f,0x34360f,0x34360e,0x34360d,0x35360d,0x36360c,0x36360b,0x36370b,0x37370a,0x383709,0x383708,0x393707,0x3a3707,0x3a3706,0x3a3705,0x3b3705,0x3c3704,0x3c3703,0x3d3702,0x3e3701,0x3e3700,0x3f3700,0x403700,0xf000f403701,0x380038413701,0x3a003a413702,0x520052423703,0x580057423704,0x6b006a433805,0x760076443805,0x7c007b443706,0x7c007b443806,0x8b008a453807,0x9a0098463808,0x9f009d463809,0xad00aa47380a,0xb300b047380b,0xba00b748380b,0xc000bc48380c,0xcc00c849380d,0xd200cd49380e,0xd800d34a380e,0xde00d84a380f,0xe300de4b380f,0xe900e34b3810,0xf500ee4c3811,0x10000f84d3812,0x10500fd4d3813,0x10a01024e3813,0x11001074e3814,0x116010c4e3815,0x11b01114f3815,0x12101164f3816]
  | 18 => #[0x125011a503816,0x12c0120503917,0x1360129513918,0x13b012d513819,0x13c012e513919,0x146013752391a,0x150014053391b,0x156014553391c,0x160014d54391d,0x166015254391e,0x16f015b55391f,0x1790163563920,0x17f0167563921,0x189016f573922,0x18f0174573923,0x1920177583923,0x198017c583924,0x1a20183593925,0x1a80188593926,0x1b1018f5a3927,0x1b701945a3928,0x1ba01965b3928,0x1c1019b5b3929,0x1c801a05b3a2a,0x1cb01a35c3a2a,0x1d001a65c392b,0x1d101a75c3a2b,0x1d701ac5c3a2c,0x1da01ae5d3a2c,0x1e101b25d3a2d,0x1e701b65d3a2e,0x1f001bd5e3a2f,0x1ed01ba5d3a2f,0x1f701c15e3a30,0x1fd01c55e3a31,0x20601cb5f3a32,0x20d01cf5f3a33,0x21301d25f3a34,0x21a01d65f3a35,0x22001d95f3a36,0x22301db603a36,0x22901df603a37,0x22701dd5f3a37,0x23001e2603a38,0x22d01e05f3a38,0x23401e45f3a39,0x23601e5603a39,0x23c01ea5f3b3a,0x23b01e75f3a3a,0x24301ed5f3b3b,0x24a01f05f3b3c,0x24701ee5e3b3c,0x24e01f15e3b3d,0x24c01f05d3b3d,0x25301f35d3b3e,0x25001f15c3b3e,0x24e01f05b3b3e,0x25501f35b3b3f,0x25301f15a3b3f,0x25001ef593b3f,0x24e01ee583b3f,0x24c01ec573b3f,0x24901ea563b3f,0x24701e9553b3f]
  | 19 => #[0x23d01e3543b3e,0x23f01e6543c3e,0x23d01e4533c3e,0x23b01e1533b3e,0x23901e0523b3e,0x23a01e2523c3e,0x23001dd513c3d,0x22e01db503c3d,0x22b01d94f3c3d,0x22401d54f3c3c,0x22201d34e3c3c,0x21801cc4d3c3b,0x21501ca4c3c3b,0x20e01c64c3c3a,0x20b01c44b3c3a,0x20101bd4a3c39,0x1ff01bb493c39,0x1f701b6493c38,0x1f401b4483c38,0x1ed01af483c37,0x1ea01ad473c37,0x1e301a8473c36,0x1e001a5463c36,0x1d801a0463c35,0x1d5019e453c35,0x1ce0198453c34,0x1cb0196443c34,0x1c30190443c33,0x1b90188433c32,0x1b50185423c32,0x1ae0180423c31,0x1a6017a423c30,0x1a30177413c30,0x19b0172413c2f,0x1900169403c2e,0x1880163403c2d,0x184015f3f3c2d,0x17d01593f3c2c,0x17501533f3c2b,0x171014f3e3c2b,0x16901493e3c2a,0x16101423e3c29,0x15c013e3d3c29,0x15401383d3c28,0x14c01313d3c27,0x144012a3d3c26,0x14001263c3c26,0x137011f3c3c25,0x12f01183c3c24,0x12701113c3c23,0x11f010a3c3c22,0x11901053b3c22,0x11100fd3b3c21,0x10800f63b3c20,0xff00ee3b3c1f,0xf700e73b3c1e,0xe800d93a3c1d,0xde00d03a3c1c,0xd500c83a3c1b,0xcc00c03a3c1a,0xc200b73a3c19,0xb800ae3a3c18,0xae00a53a3c17,0xa4009b3a3c16]
  | 20 => #[0x9900913a3c15,0x8e00873a3c14,0x83007c3a3c13,0x7700703a3c12,0x82007c3b3c12,0x7700713b3c11,0x6a00653b3c10,0x5d00593b3c0f,0x4e004a3b3c0e,0x3d00393b3c0d,0x2500223b3c0c,0x3b3c0b,0xa00083c3c0a,0x3c3c09,0x3c3c08,0x3d3c07,0x3d3c06,0x3d3c05,0x3d3c04,0x3e3c03,0x3e3c02,0x3e3c01,0x3f3c01,0x403b00,0xf000f403b01,0x400040413b03,0x480047413b04,0x4f004f413b05,0x650064423b06,0x6c006b423b07,0x7e007d433b08,0x850083433b09,0x8c008a433b0a,0x950093443b0a,0x9c0099443b0b,0xab00a7453b0c,0xb100ad453b0d,0xb800b4453b0e,0xbf00bb463b0e,0xc600c1463b0f,0xd300cd473b10,0xd900d3473b11,0xe600df483b12,0xec00e5483b13,0xf200ea493b13,0xf800f0493b14,0x10400fb4a3b15,0x10a01004a3b16,0x116010b4b3b17,0x11c01104b3b18,0x12101154c3b18,0x127011a4c3b19,0x13201244d3b1a,0x138012a4d3b1b,0x13d012e4e3b1b,0x14301334e3b1c,0x14d013c4f3b1d,0x15401424f3b1e,0x1580145503b1e,0x15e014b503b1f,0x1680153513b20,0x16f0158513b21,0x172015c523b21,0x1790161523b22]
  | 21 => #[0x17c0163533a22,0x1830169533b23,0x18d0172543b24,0x18c0170543a24,0x1950178553a25,0x19c017d553a26,0x19f0180563a26,0x1a50185563a27,0x1a90188573a27,0x1af018c573a28,0x1b90194583a29,0x1c2019b593a2a,0x1c8019f593a2b,0x1cb01a25a3a2b,0x1d201a65a3a2c,0x1d501a95b3a2c,0x1db01ad5b3a2d,0x1de01b05c3a2d,0x1e401b45c3a2e,0x1f901c35f3a30,0x20001c75f3a31,0x20901cd603a32,0x21201d3613a33,0x21801d6613a34,0x21b01d8623a34,0x22401de633a35,0x22201db633935,0x22d01e3643a36,0x22b01e1643936,0x23201e4643937,0x23401e6653937,0x23b01e9653938,0x23d01ea663938,0x24601ef673939,0x24e01f368393a,0x25701f769393b,0x26001fb6a393c,0x26801ff6b393d,0x26d01fd6b383e,0x26f01ff6c383e,0x27602016c383f,0x27401fd6c373f,0x27201fc6b373f,0x26c01fa6b373e,0x26901f86a373e,0x26301f66a373d,0x26101f569373d,0x25a01f369373c,0x25801f268373c,0x25201ef68373b,0x25001ee67373b,0x24901eb67373a,0x24501e666363a,0x23f01e4663639,0x23d01e2653639,0x23401de643638,0x22b01d9633637,0x22201d5623636,0x21c01d2623635,0x21a01d0613635,0x21101cb603634,0x20801c55f3633,0x1ff01c05e3632,0x1fe01bd5e3532]
  | 22 => #[0x1f401b85d3531,0x1eb01b25c3530,0x1e201ac5b352f,0x1dc01a85b352e,0x1d901a55a352e,0x1d301a15a352d,0x1d0019f59352d,0x1ca019b59352c,0x1c7019858352c,0x1c0019458352b,0x1bd019257352b,0x1b7018d57352a,0x1ae0186563529,0x1ad0185563429,0x1a4017f553528,0x19a0176543427,0x1930172543426,0x190016e533426,0x18a016a533425,0x1800162523424,0x17a015d523423,0x176015a513423,0x1700155513422,0x16c0152503422,0x166014d503421,0x15c01454f3420,0x15501404f341f,0x151013c4e341f,0x14b01374e341e,0x14601324d331e,0x141012e4d341d,0x13a01294d341c,0x12f011e4c331b,0x12401154b331a,0x11e01104b3319,0x119010b4a3319,0x11301064a3318,0x10800fb493317,0x10100f6493316,0xf500eb483315,0xef00e6483314,0xe300da473313,0xdc00d5473312,0xd000c9463311,0xcf00c8463211,0xc900c3463310,0xbc00b645330f,0xbb00b645320f,0xb500b045320e,0xae00a944320e,0xa700a244320d,0xa0009c44320c,0x91008d43320b,0x8a008743320a,0x830081433209,0x790076423209,0x720070423208,0x6a0069423207,0x640063423206,0x560055413206,0x4e004d413205,0x470046413204,0x40003f413103,0x260026403103]
  | 23 => #[0x1b001b403102,0xf000f403101,0x403100,0x3f3100,0x3f3101,0x3f3102,0x3e3103,0x3e3104,0x3e3105,0x3e3006,0x3d3107,0x3d3008,0x1400123d3009,0x2f002c3d300a,0x40003d3d300b,0x3800353c300c,0x4900453c300d,0x5700523c300e,0x64005e3c300f,0x6f00693c3010,0x7a00743c3011,0x85007e3c3012,0x8f00873c3013,0x8e00863c2f13,0x98008f3c2f14,0xa200983c2f15,0xab00a03c2f16,0xb400a93c2f17,0xbd00b13c2f18,0xc600b93c2f19,0xd600c73d2f1a,0xde00ce3d2f1b,0xe600d53d2f1c,0xef00dc3d2f1d,0xee00db3d2e1d,0xf600e23d2e1e,0xfe00e93d2e1f,0x10300ee3e2e1f,0x10b00f53e2e20,0x11300fb3e2e21,0x11b01013e2e22,0x128010d3f2e23,0x12f01123f2e24,0x13701183f2e25,0x1430123402e26,0x1420121402d26,0x1490126402d27,0x1540130412d28,0x15b0135412d29,0x167013d422d2a,0x16e0143422d2b,0x178014b432d2c,0x1800150432d2d,0x1830153442d2d,0x18a0157442d2e,0x18c0158452c2e,0x19d0164462c30,0x1a40168462c31,0x1a7016b472c31,0x1ae016f472c32,0x1b80175482c33,0x1c2017c492c34,0x1c9017f492c35,0x1cc01824a2c35]
  | 24 => #[0x1ca017e4a2b35,0x1d101824a2b36,0x1d401844b2b36,0x1d701864c2b36,0x1dd01894c2b37,0x1e7018f4d2b38,0x1f001934e2b39,0x1f301954f2b39,0x1fa01984f2b3a,0x1fc019a502b3a,0x1fa0196502a3a,0x2010198502a3b,0x204019a512a3b,0x206019c522a3b,0x20d019e522a3c,0x20f019f532a3c,0x21801a3542a3d,0x216019e54293d,0x21b01a4552a3d,0x218019f55293d,0x21b01a156293d,0x22101a256293e,0x22401a457293e,0x22601a558293e,0x22901a659293e,0x22f01a759293f,0x23101a85a293f,0x22f01a35a283f,0x23101a45b283f,0x23401a55c283f,0x23601a65d283f,0x23401a05d273f,0x23801a75e283f,0x23601a15e273f,0x23801a15f273f,0x23501a160273e,0x235019c61263e,0x22f019b61263d,0x229019b61263c,0x22c019b62263c,0x224019462253b,0x21e019462253a,0x2180193622539,0x2130192622538,0x211018c622438,0x20b018b622437,0x206018b622436,0x200018a622435,0x1fd0189612435,0x1f80188612434,0x1f20187612433,0x1eb0180612332,0x1e8017f602332,0x1e3017e602331,0x1dd017d602330,0x1d5017a5f232f,0x1cf01795f232e,0x1c701765e232d,0x1c601715e222d,0x1c001705e222c,0x1b8016c5d222b,0x1b2016b5d222a,0x1aa01675c2229,0x1a101635b2228]
  | 25 => #[0x19c01615b2227,0x19b015d5b2127,0x19201595a2126,0x18d01565a2125,0x18a0154592125,0x1840152592124,0x17c014c582123,0x176014a582122,0x16e0144572121,0x164013c562020,0x15e013956201f,0x155013355201e,0x14c012d54201d,0x143012653201c,0x13e012353201b,0x135011c52201a,0x1300118522019,0x12a0113511f19,0x125010f511f18,0x121010b501f18,0x11c0108501f17,0x1170104501f16,0x11201004f1f16,0x10d00fc4f1f15,0x10300f44e1f14,0xf900eb4d1f13,0xf400e84d1f12,0xef00e24c1f12,0xe900de4c1e11,0xe300d84b1e11,0xde00d44b1e10,0xd300cb4a1e0f,0xcf00c74a1e0e,0xc300bc491e0d,0xb700b2481e0c,0xb300ae481e0b,0xa600a2471e0a,0x9e009a461e0a,0x990096461d09,0x940092461d08,0x8b0089451d08,0x870084451d07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411d01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c01,0x3d1c01,0x3d1c02,0x3c1c03,0x3b1c04,0x3b1c05,0x3a1b05,0x3a1b06,0x391b07,0x391b08,0x381b08,0x381b09]
  | 26 => #[0x371b0a,0x371b0b,0x361b0c,0x351b0d,0x351a0d,0x341a0e,0x341a0f,0x331a10,0x331a11,0x321a12,0x311a13,0x311a14,0x301a14,0x301a15,0x301915,0x2f1916,0x2f1917,0x2e1917,0x2e1918,0x2e1919,0x2d191a,0x2d191b,0x2c191c,0x2c181d,0x2b181e,0x2b181f,0x2a1820,0x2a1821,0x33001c2a1822,0x291822,0x37001e291823,0x500033291824,0x49002d291724,0x5e003e291725,0x4d002e281725,0x61003f281726,0x72004e281727,0x75004f271728,0x6f0049271628,0x84005b271729,0x8d006027162a,0x9a006b27162b,0xa6007427162c,0xb2007c27162d,0xa9007526162d,0xb5007d26162e,0xb0007826152e,0xda0095261532,0xe4009b261533,0xe6009a271433,0xef009f271434,0xf800a5271435,0x10100aa271436,0x10f00b2281437,0x11300b0281338,0x11b00b4281339,0x12000b7291339,0x12800bb29133a,0x12300b329123a,0x12d00be2a133a,0x13500c12a133b,0x12f00ba2a123b,0x13400bd2b123b,0x13c00bf2b123c]
  | 27 => #[0x14000c22c123c,0x14800c52c123d,0x14200bc2c113d,0x14600bf2d113d,0x15200c32e113e,0x15600c52f113e,0x15a00c730113e,0x15500be30103e,0x15b00c030103f,0x15f00c131103f,0x16300c332103f,0x16100bb330f3f,0x16800c533103f,0x16c00c634103f,0x16500bc340f3f,0x16900bd350f3f,0x16d00bf360f3f,0x17100c0370f3f,0x16b00b5370e3f,0x16f00b6380e3f,0x17300b7390e3f,0x16d00b7390e3e,0x17100b73a0e3e,0x17500b83b0e3e,0x17200ae3c0d3e,0x16d00ad3c0d3d,0x17000ae3d0d3d,0x17400ae3e0d3d,0x16f00ae3e0d3c,0x16c00a33f0c3c,0x17300af3f0d3c,0x17000a3400c3c,0x16b00a3400c3b,0x16e00a3410c3b,0x16d00a3420c3a,0x1690097430b3a,0x1650097430b39,0x1640097440b38,0x1620097450b37,0x1610097460b36,0x15b008b460a36,0x156008b460a35,0x15a0094470a35,0x1550094470a34,0x155009e480a33,0x14e009e480933,0x150009e480a32,0x146009e480931,0x14900a8490931,0x14500a8490930,0x14100a849092f,0x14500b14a092f,0x14100b14a092e,0x13600b14a082d,0x13200b14a082c,0x13200b94b082b,0x12e00b94b082a,0x12400b94b0729,0x12a00b94b0829,0x12700b94b0828,0x12100b94b0728,0x11d00b94b0727,0x11900b94b0726,0x11500b94b0725]
  | 28 => #[0x11200b94b0724,0x10e00b94b0723,0x10800b94b0623,0x10500b94b0622,0x10100b94b0621,0xfe00b94b0620,0xfa00b94b061f,0xf700b94b061e,0xf300b94b061d,0xf000b94b061c,0xeb00b94b051c,0xe200b14a051b,0xdf00b14a051a,0xdc00b14a0519,0xd900b14a0518,0xcf00a8490517,0xcb00a8490417,0xc800a8490416,0xc500a8490415,0xc200a8490414,0xb8009e480413,0xb5009e480412,0xb2009e480411,0xa80094470410,0xa5009447040f,0xa2009447030f,0x9f009447030e,0x97008946030e,0x94008946030d,0x91008946030c,0x86007d45030b,0x83007d45030a,0x80007d45020a,0x760070440309,0x730070440308,0x700070440207,0x630061430207,0x610061430206,0x610061430205,0x4f004f420204,0x4f004f420203,0x380038410203,0x380038410202,0x380038410101,0x80007400101,0x400100,0x3f0100,0x3e0100,0x3e0101,0x3d0102,0x3d0002,0x3d0103,0x3c0104,0x3b0004,0x3b0005,0x3b0006,0x3a0007,0x390007,0x390008,0x380009,0x37000a,0x37000b,0x36000c,0x35000d]
  | 29 => #[0x35000e,0x34000f,0x33000f,0x330010,0x320011,0x310012,0x300013,0x300014,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2c0018,0x2c0019,0x2b001a,0x2a001b,0x2a001c,0x29001c,0x29001d,0x28001e,0x27001f,0x270020,0x260020,0x260021,0x250021,0x250022,0x250023,0x240023,0x240024,0x230024,0x230025,0x220025,0x220026,0x210027,0x210028,0x200028,0x200029,0x1f002b,0x1e002b,0x170135,0x160136,0x160137,0x150137,0x150138,0x140138,0x140139,0x140239,0x130239,0x13023a,0x13023b,0x12023b,0x12033b,0x12023c,0x12033c,0x11033c,0x11033d,0x10033d,0x10043d,0x10043e,0x11043e,0x11043f,0x11053f,0x12053f,0x12063f]
  | 30 => #[0x13063f,0x14063f,0x15073f,0x15073e,0x16073e,0x1c000217073e,0x4f001017083e,0x60001718083e,0x17000118073d,0x4c000f18083d,0x5d001619083d,0x4a000f19083c,0x5b00161a083c,0x7f00291b093c,0x7100221b093b,0x7d00291c093b,0x88002f1d093b,0x7b00291d093a,0x86002f1e093a,0x8a00341e0a39,0x94003b1f0a39,0x85002f1f0939,0x9d0040200a39,0x92003b200a38,0x9c0040210a38,0x90003b210a37,0x9a0041220a37,0x8f003b220a36,0xa4004b230b36,0xa3004c240b35,0xa1004c250b34,0xaa0052260b34,0xa0004d260b33,0xa90053270b33,0x9f004d270b32,0x9e004e280b31,0xa70057280c31,0xaf005d290c31,0xa60058290c30,0xa400592a0c2f,0xad005f2b0c2f,0xa400592b0c2e,0xac00602c0c2e,0xaa00632c0d2d,0xb300692d0d2d,0xa2005b2d0c2c,0xa900642d0d2c,0xa800652e0d2b,0xa800662f0d2a,0xa70067300d29,0x9e0062300d28,0xad0070310e28,0xa3006a310e27,0xa3006c320e26,0x9a0066320e25,0xa3006d330e25,0x9a0067330e24,0x9a0069340e23,0x9b006b350e22,0x910065350e21,0x96006b350f21,0x97006d360f20,0x8d0067360f1f,0x97006f370f1f]
  | 31 => #[0x8e0069370f1e,0x850063370f1d,0x870065380f1c,0x8a006a38101c,0x8b006d39101b,0x7f0062390f1a,0x82006639101a,0x85006a3a1019,0x7b00633a1018,0x72005b3a1017,0x7e00673b1017,0x7500603b1016,0x6c00583b1015,0x6e005b3b1115,0x7200603c1114,0x6900593c1113,0x5f00503c1112,0x6400573d1111,0x5b004f3d1110,0x5000463d110f,0x58004e3e110e,0x4e00463e110d,0x5000483e120d,0x46003f3e120c,0x3a00343e120b,0x2d00283e120a,0x3d00383f1209,0x32002f3f1208,0x2600233f1207,0x2700243f1307,0x1600143f1306,0x3f1205,0x3f1304,0x3f1303,0x3f1302,0x3f1301,0x3f1300,0x3f1400,0x3f1401,0x3f1402,0x3f1403,0x3f1404,0x3f1405,0x3e1406,0x3e1407,0x3e1507,0x3e1508,0x21001e3e1509,0x32002d3e150a,0x3d150a,0x1f001a3d150b,0x32002c3d150c,0x4000393d150d,0x36002e3c150e,0x44003b3c150f,0x46003e3c160f,0x3e00353b1610,0x4c00423b1611,0x59004d3b1612,0x5400483a1613,0x6100533a1614,0x5d004e391615,0x600051391715,0x6b005b391716]
  | 32 => #[0x740062391617,0x690058381717,0x750062381718,0x80006b381719,0x730060371719,0x7f006937171a,0x7e006736171b,0x89007036171c,0x80006935181c,0x8b007235181d,0x96007b35181e,0x8c007134181e,0x97007a34181f,0x970079331820,0xa20082331821,0x980079321821,0xa30081321822,0xa40081311823,0xa70085311923,0xa90085301924,0xb3008d301925,0xab00852f1925,0xb5008e2f1926,0xb7008e2e1927,0xba008f2d1928,0xc400962d1929,0xbc008f2c1929,0xca009b2c1a2a,0xc200942b1a2a,0xcc009c2b1a2b,0xc500952a1a2b,0xcf009d2a1a2c,0xd2009e291a2d,0xd5009f281a2e,0xd800a1271a2f,0xe300a8251b31,0xdc00a2241b31,0xe700aa241b32,0xea00ab231b33,0xe400a5221b33,0xee00ad221b34,0xe800a7211b34,0xec00ac211c34,0xf600b4211c35,0xf000ae201c35,0xfa00b5201c36,0xf400b01f1c36,0xfe00b71f1c37,0xf800b21e1c37,0xf200ad1d1c37,0xfc00b41d1c38,0xf600af1c1c38,0x10500bb1c1d39,0xff00b61b1d39,0x10a00bd1b1d3a,0x10400b81a1d3a,0x10800bb191d3b,0x10200b5181d3b,0x10d00bd181d3c,0x10c00bd171e3c,0x10600b8161e3c,0x11100c0161e3d,0x10b00bb151e3d,0x11000bd141e3e]
  | 33 => #[0x11400c3141f3e,0x10e00be131f3e,0x10900b9121f3e,0x11400c1121f3f,0x10e00bc111f3f,0x11300c111203f,0x10d00bc10203f,0x11100c110213f,0x10500b910213e,0x10a00be10223e,0xfe00b610223d,0x10400bb11223d,0xf800b211223c,0x10300bd12233c,0xf700b412233b,0xfd00b913233b,0xf100b013233a,0xeb00ad142339,0xef00b1142439,0xe200a8142438,0xe900ae152438,0xdd00a4152437,0xd700a0162436,0xc90095162435,0xd1009c172435,0xc70096172534,0xcf009d182534,0xbd008d182433,0xc10092182533,0xbb008e192532,0xad0081192531,0xb600891a2531,0xa7007d1a2530,0xb000851b2530,0xa100791b252f,0x9b00741c252e,0x9e00781c262e,0x8e006a1c262d,0x9800741d262d,0x8800651d262c,0x9200701e262c,0x8100601e262b,0x7b005b1f262a,0x6600491f2629,0x740056202629,0x5f0043202628,0x640048202728,0x5c0042212727,0x55003c222726,0x4d0036232725,0x2a0017232724,0x45002f242724,0x1a000b242723,0x252722,0x252721,0x262821,0x272820,0x27271f,0x27281f,0x28281e,0x29281e,0x29281d,0x29281c,0x2a281c]
  | 34 => #[0x2b281b,0x2b281a,0x2c2819,0x2d2819,0x2d2818,0x2d2917,0x2e2917,0x2f2916,0x2f2915,0x302915,0x302914,0x312914,0x312913,0x322912,0x332911,0x332910,0x342910,0x342a0f,0x352a0e,0x35290d,0x362a0d,0x362a0c,0x372a0c,0x372a0b,0x382a0a,0x392a09,0x392a08,0x3a2a08,0x3a2a07,0x3b2a06,0x3b2a05,0x3b2b05,0x3c2b04,0x3d2b03,0x3d2b02,0x3e2b01,0x3f2b00,0x402b00,0xf000f402b01,0x390039412b02,0x3f003f412b03,0x560056422b04,0x570056422c04,0x5c005b422c05,0x630061422c06,0x6f006e432c06,0x750073432c07,0x7b0079432c08,0x850083442c08,0x8b0089442c09,0x91008e442c0a,0xa0009c452c0b,0xa600a2452c0c,0xac00a8452c0d,0xba00b4462c0e,0xc000ba462c0f,0xc000ba462d0f,0xc700c0462d10,0xcd00c5462d11,0xd300cc472d11,0xd900d1472d12,0xe000d7472d13,0xe600dc472d14,0xed00e1472d15]
  | 35 => #[0xf800ec482d16,0xff00f1482d17,0x10500f7482d18,0x10c00fc482d19,0x10c00fd482e19,0x1130102482e1a,0x1190108482e1b,0x11e010c492e1b,0x120010d482e1c,0x12b0117492e1d,0x131011c492e1e,0x1380121492e1f,0x13e0126492e20,0x145012b492e21,0x14c0130492e22,0x1520135492e23,0x14f0133482f23,0x15a013c492f24,0x15d013d482f25,0x1640142482f26,0x16a0147482f27,0x171014c482f28,0x1780151482f29,0x175014d472f29,0x17b0152472f2a,0x1820157472f2b,0x184015947302b,0x18b015e47302c,0x192016347302d,0x18e016046302d,0x195016446302e,0x19c016946302f,0x1a7016f453031,0x1a4016d443031,0x1ab0171443032,0x1af0173433033,0x1b10176433133,0x1b8017a433134,0x1b60178433034,0x1b50177423134,0x1bc017c423135,0x1c0017e413136,0x1c80182413137,0x1c50180403137,0x1cc0184403138,0x1c901813f3138,0x1cd01833e3139,0x1d301883d323a,0x1cf01853c323a,0x1d701893c323b,0x1d401873b323b,0x1d801883a323c,0x1d5018639323c,0x1dd018a39323d,0x1d9018838323d,0x1d6018537323d,0x1d8018837333d,0x1e0018d37333e,0x1de018937323e,0x1dc018a36333e,0x1d9018735333e,0x1d6018434333e,0x1de018934333f,0x1db018633333f]
  | 36 => #[0x1d7018432333f,0x1d4018131333f,0x1d0017e30333f,0x1d2018130343f,0x1cd017b2f333f,0x1cf017e2f343f,0x1cc017b2e343f,0x1c801782d343f,0x1c501752c343f,0x1c101722b343f,0x1b8016d2b343e,0x1b5016a2a343e,0x1b1016629343e,0x1b3016929353e,0x1a8016129343d,0x1a7016028353d,0x1a3015d27353d,0x19a015727353c,0x196015326353c,0x18d014d26353b,0x189014925353b,0x17f014225353a,0x176013b253539,0x1720137243539,0x174013a243639,0x16a0133243638,0x166012f233638,0x160012c243637,0x1520120233636,0x1480118233635,0x13e0110233634,0x1340108233633,0x12900ff233632,0x11f00f7233631,0x11400ee233630,0x11600f0233730,0x10b00e723372f,0xff00dd23372e,0xfa00d924372d,0xef00cf24372c,0xe300c524372b,0xd600ba24372a,0xdd00c125372a,0xd100b6253729,0xc400ab253728,0xbf00a7263727,0xb1009a263726,0xa3008d263725,0x9e0089273724,0x90007d273823,0x890076283722,0x8b0078283822,0x790068283821,0x730063293820,0x5f005029381f,0x59004b2a381e,0x3e00312a381d,0x3500292b381c,0x2d00212c381b,0x29001c2c381a,0x25001a2d3819,0x2100172d3818,0x1d00142e3817,0x1800112f3816]
  | 37 => #[0x13000d2f3815,0xe000a303814,0x90006303813,0x90006313813,0xa0007313912,0x40003323911,0x323810,0x323910,0x33390f,0x34390f,0x34390e,0x34390d,0x35390d,0x36390c,0x36390b,0x37390a,0x383909,0x383908,0x393907,0x3a3907,0x3a3906,0x3a3905,0x3b3905,0x3c3904,0x3c3903,0x3d3902,0x3e3901,0x3e3900,0x3f3900,0x403900,0xf000f403901,0x380038413901,0x3a003a413a02,0x520052423a03,0x520052423903,0x580057423a04,0x6b006a433a05,0x770076443a05,0x7c007b443a06,0x8c008a453a07,0x9a0098463a08,0xa0009e463a09,0xad00ab473a0a,0xb300b0473a0b,0xba00b7483a0b,0xc000bd483a0c,0xcc00c8493a0d,0xd200ce493a0e,0xd800d44a3a0e,0xde00d94a3a0f,0xe400df4b3a0f,0xea00e44b3a10,0xf500ef4c3a11,0x10000f94d3a12,0x10600fe4d3a13,0x10b01034e3a13,0x11101084e3a14,0x117010d4e3a15,0x11c01124f3a15,0x12201174f3a16,0x126011c503a16,0x12c0121503a17,0x136012a513a18,0x13c012f513a19]
  | 38 => #[0x1460138523a1a,0x1500141533a1b,0x1570146533b1c,0x161014f543b1d,0x1660153543a1e,0x1670154543b1e,0x171015c553b1f,0x17a0165563b20,0x181016a563b21,0x18a0172573b22,0x1900176573b23,0x1940179583b23,0x19a017e583b24,0x1a30186593b25,0x1aa018a593b26,0x1b301925a3b27,0x1b901965a3b28,0x1bc01995b3b28,0x1c3019e5b3b29,0x1c901a25b3b2a,0x1cc01a55c3b2a,0x1d201a95c3b2b,0x1d801ad5c3b2c,0x1db01b05d3b2c,0x1e201b45d3b2d,0x1fe01c75e3b31,0x20701cd5f3b32,0x20e01d15f3b33,0x21401d45f3b34,0x21b01d85f3b35,0x22301de5f3c36,0x22501e0603c36,0x22b01e1603b37,0x22801df5f3b37,0x22901e25f3c37,0x23301e7603c38,0x23101e5603b38,0x23001e55f3c38,0x23701e95f3c39,0x23901eb603c39,0x23e01ec5f3c3a,0x24401f05f3c3b,0x24b01f35f3c3c,0x24901f15e3c3c,0x25001f45e3c3d,0x24d01f35d3c3d,0x25401f65d3c3e,0x25201f45c3c3e,0x24f01f25b3c3e,0x25601f65b3c3f,0x25401f45a3c3f,0x25201f2593c3f,0x24f01f1583c3f,0x24d01ef573c3f,0x24b01ed563c3f,0x24801eb553c3f,0x3f3b00,0x3a003a413c02,0x5e005e423c05,0x780076433c07,0x880087443c08,0x8f008d443c09,0x9e009b453c0a,0xa400a1453c0b]
  | 39 => #[0xb200af463c0c,0xb900b5463c0d,0xc600c2473c0e,0xcc00c8473c0f,0xd900d4483c10,0xe000d9483c11,0xec00e5493c12,0xf700f04a3c13,0xfe00f64a3c14,0x10901004b3c15,0x11001064b3c16,0x114010b4c3c16,0x11b01104c3c17,0x126011a4d3c18,0x12c011f4d3c19,0x13001244e3c19,0x13701294e3c1a,0x14101334f3c1b,0x14c013c503c1c,0x1520141503c1d,0x15c014a513c1e,0x1660153523c1f,0x16d0158523c20,0x170015b533c20,0x1770160533c21,0x17a0164543c21,0x1810169543c22,0x18a0171553c23,0x1910176553c24,0x1940179563c24,0x19e0181573c25,0x1a40186573c26,0x1a70189583c26,0x1ad018c583b27,0x1ae018d583c27,0x1b70195593c28,0x1bc0198593b29,0x1c0019b5a3b29,0x1c0019c5a3c29,0x1ca01a45b3c2a,0x1cf01a65b3b2b,0x1e401b75e3b2d,0x1eb01bb5e3b2e,0x1f401c15f3b2f,0x1fd01c7603b30,0x20601ce613b31,0x20d01d1613b32,0x20f01d3623b32,0x21601d7623b33,0x21e01dd633b34,0x22701e2643b35,0x23001e8653b36,0x23901ed663b37,0x24201f2673b38,0x24b01f6683b39,0x25301fb693b3a,0x26b02056b3b3d,0x27502056a3a3f,0x26e02036a3a3e,0x26a01fe69393e,0x26201fb68393d,0x25f01f967393d,0x25901f767393c,0x25701f566393c]
  | 40 => #[0x25001f366393b,0x24e01f165393b,0x24701ee65393a,0x24501ed64393a,0x23c01e8633939,0x23301e3623938,0x23201e0623838,0x22a01de613937,0x22901db613837,0x22701da603837,0x22001d6603836,0x21701d15f3835,0x21501cf5e3835,0x20e01cb5e3834,0x20b01c95d3834,0x20501c65d3833,0x1fc01c05c3832,0x1f301ba5b3831,0x1f001b75a3831,0x1e901b35a3830,0x1e701b1593830,0x1e001ad59382f,0x1d701a658382e,0x1cd019f57382d,0x1cc019e57372d,0x1c7019b57382c,0x1c4019856382c,0x1b9019055372b,0x1b3018b55372a,0x1b0018854372a,0x1a90184543729,0x1a0017c533728,0x1960174523727,0x18f0170523726,0x18c016c513726,0x1820164503725,0x17b015f503724,0x17101574f3723,0x16b01524f3722,0x167014f4e3722,0x16101494e3721,0x15601404d3720,0x150013b4d371f,0x14c01374c371f,0x14501324c371e,0x140012d4b361e,0x13a01284b361d,0x13301224b361c,0x12801194a361b,0x12201134a361a,0x11d010f49361a,0x1160109493619,0x10b00fe483618,0x10400f9483617,0xf800ee473616,0xf200e8473615,0xe500dc463614,0xde00d6463613,0xd200ca453612,0xcb00c4453611,0xbd00b7443610,0xb600b144360f,0xa700a243350e,0xa0009c43350d]
  | 41 => #[0x99009543350c,0x88008542350b,0x81007e42350a,0x5e005d413507,0x310031403504,0x3f3403,0x1300113e3407,0x2c002a3e3408,0x3c003a3e3409,0x4a00473e340a,0x5600533e340b,0x5500523e330b,0x61005e3e340c,0x6c00683e340d,0x5d00593d330d,0x7600713e330e,0x80007a3e330f,0x8900833e3310,0x93008c3e3311,0x9c00953e3312,0xa5009d3e3313,0xad00a53e3314,0xb600ad3e3315,0xbf00b53e3316,0xc700bc3e3317,0xd000c43e3318,0xd600ca3f3218,0xdf00d23f3319,0xe700d93f331a,0xe600d83f321a,0xee00df3f321b,0xf600e53f321c,0x10300f240321d,0x10b00f840321e,0x11300ff40321f,0x11f0109413220,0x1260110413221,0x12e0116413222,0x13a0120423223,0x1410126423224,0x1400124423124,0x14b012e433125,0x1530133433126,0x15e013c443127,0x1650142443128,0x170014a453129,0x177015045312a,0x181015846312b,0x188015d46312c,0x18c016047312c,0x193016547312d,0x19d016d48312e,0x19c016a48302e,0x1a6017249302f,0x1ad0176493030,0x1b001794a3030,0x1b7017d4a3031,0x1c101844b3032,0x1cb018b4c3033,0x1d401914d3034,0x1db01954d3035,0x1de01974e3035,0x1dd01944e2f35,0x1e6019a4f2f36]
  | 42 => #[0x1e9019c502f36,0x1f0019f502f37,0x1f901a5512f38,0x1fc01a7522f38,0x20201aa522f39,0x20501ac532f39,0x20e01b0542f3a,0x20c01ad542e3a,0x21501b1552e3b,0x21801b3562e3b,0x22101b7572e3c,0x22301b8582e3c,0x22a01ba582e3d,0x22c01bc592e3d,0x22f01bd5a2e3d,0x22d01b95a2d3d,0x23601bc5b2d3e,0x23801bd5c2d3e,0x23a01bf5d2d3e,0x24101c05d2d3f,0x24301c15e2d3f,0x24501c25f2d3f,0x24501be602c3f,0x24801bf612c3f,0x24a01c0622c3f,0x24a01bc632b3f,0x24401bb632b3e,0x24601bc642b3e,0x24001bb642b3d,0x23b01ba642b3c,0x23901b4642a3c,0x23301b3642a3b,0x23501b4652a3b,0x22f01b3652a3a,0x22d01b2642a3a,0x22501ac642939,0x22701b1642a39,0x21f01ab642938,0x21901aa642937,0x21401a8642936,0x21101a7632936,0x20b01a6632935,0x20601a4632934,0x204019f632834,0x1fc019d622833,0x1f6019b622832,0x1ee0198612831,0x1e80196612830,0x1df019260282f,0x1de018e60272f,0x1da019060282e,0x1d001885f272d,0x1c201825e272b,0x1b4017a5d2729,0x1ab01755c2728,0x19c016b5b2626,0x16c014a572520,0x10c00fd4e2415,0xca00c449230e,0xad00a947230b,0x7e007c442307,0x3d2103,0x3c2104,0x3a2107]
  | 43 => #[0x392008,0x38200a,0x37200c,0x36200d,0x35200e,0x342010,0x341f10,0x331f12,0x321f13,0x321f14,0x311f15,0x311f16,0x301f17,0x301e18,0x2f1e19,0x2f1e1a,0x2e1e1a,0x2e1e1b,0x2e1e1c,0x2d1e1c,0x2d1e1d,0x3600242d1e1e,0x3a00262c1e1f,0x3300202c1d1f,0x4e00372c1d20,0x6100492c1d21,0x7200582c1d22,0x64004b2b1d22,0x7500592b1d23,0x8400662b1d24,0x9200722b1d25,0x9500732a1d26,0x91006f2a1c26,0x9e007a2a1c27,0xaa00842a1c28,0xb6008d2a1c29,0xc100962a1c2a,0xcc009e2a1c2b,0xd600a62a1c2c,0xd300a22a1b2c,0xdd00a92a1b2d,0xe700b02a1b2e,0xf000b72a1b2f,0xf900bd2a1b30,0x10300c42a1b31,0x10800c52a1a32,0x11100ca2a1a33,0x11f00d42b1a34,0x12800d92b1a35,0x13000de2b1a36,0x13100dc2c1936,0x13900e12c1937,0x14100e52c1938,0x14600e92d1938,0x14e00ec2d1939,0x15600f02d193a,0x15a00f32e193a,0x15600ed2e183a,0x15e00f02e183b,0x16200f32f183b,0x16900f62f183c,0x16d00f930183c,0x17200fc31183c,0x17900fe31183d]
  | 44 => #[0x17500f731173d,0x17900fa32173d,0x17d00fc33173d,0x18300fe33173e,0x187010034173e,0x18300f934163e,0x18700fb35163e,0x19100fe36163f,0x195010037163f,0x199010238163f,0x19400f938153f,0x19800fb39153f,0x19b00fc3a153f,0x19f00fe3b153f,0x1a300ff3c153f,0x1a200f73d143f,0x1a500f83e143f,0x1a300f83f143e,0x1a600f940143e,0x1a900fa41143e,0x1a500f041133e,0x19f00f041133d,0x1a200f142133d,0x1a500f143133d,0x1a000f143133c,0x19e00e744123c,0x1a300f244133c,0x1a100e845123c,0x19c00e845123b,0x19f00e846123b,0x19d00e847123a,0x19800de47113a,0x19600de481139,0x19400de491138,0x18f00de491137,0x19200de4a1137,0x18d00de4a1136,0x18900d34a1036,0x18700d34b1035,0x18200d34b1034,0x18500d34c1034,0x18000d34c1033,0x17c00c84c0f33,0x17b00d34c1032,0x17300c84c0f31,0x17600ca4d0f31,0x17100ca4d0f30,0x16c00ca4d0f2f,0x16800ca4d0f2e,0x16300d14e0e2d,0x15e00d14e0e2c,0x15900d14e0e2b,0x15500d14e0e2a,0x15000d14e0e29,0x14c00d14e0e28,0x14400d14e0d27,0x13f00d14e0d26,0x13b00d14e0d25,0x13600d14e0d24,0x13200d14e0d23,0x12f00d14e0c23,0x12d00d14e0d22,0x12200ca4d0c21,0x11e00ca4d0c20]
  | 45 => #[0x11900ca4d0c1f,0x11500ca4d0c1e,0x11100ca4d0c1d,0x10800c24c0c1c,0x10500c24c0b1c,0x10100c24c0b1b,0xfd00c24c0b1a,0xf900c24c0b19,0xef00b94b0b18,0xeb00b94b0b17,0xe700b94b0b16,0xdd00b14a0b15,0xd800b14a0a14,0xcd00a8490a13,0xc900a8490a12,0xc600a8490a11,0xbb009e480a10,0xb7009e480a0f,0xb6009e48090f,0xa7009447090d,0xa3009447090c,0x97008946090b,0x87007d450909,0x750070440807,0x3c0703,0x3a0606,0x380608,0x36060b,0x34050e,0x12003d,0x12003e,0x13003e,0x16003f,0x17003f,0x18003f,0x18013f,0x19003e,0x19013e,0x1a013e,0x1b013e,0x1b013d,0x1c023d,0x1d023d,0x1d023c,0x1e023c,0x1f023c,0x1f033b,0x20023b,0x20033b,0x21033b,0x21033a,0x22033a,0x220339,0x230339,0x2d0004230439,0x310005240438,0x350006250437,0x4a000c260437,0x390007260436,0x4d000d270436,0x50000e280435,0x630018280534,0x70001d290534,0x71001e2a0533]
  | 46 => #[0x7d00232b0533,0x7300202b0532,0x68001c2b0531,0x87002e2c0631,0x88002f2d0630,0x8a00312e062f,0x8b00332f062e,0x8c003530062d,0x84003130062c,0x9a004231072c,0x92003f31072b,0x9b004432072b,0x93004132072a,0x950043330729,0x960045340728,0x97004c340827,0x99004f350826,0x900044350726,0x91004b350825,0x9a0051360825,0x93004e360824,0x9c0054370824,0x950051370823,0x8d004d370822,0x8f0050380821,0x950059380921,0x8e0055380920,0x98005c390920,0x90005939091f,0x93005c3a091e,0x8b00583a091d,0x8300553a091c,0x9200633b0a1c,0x8b00603b0a1b,0x7f00553b091a,0x8e00643c0a1a,0x8700603c0a19,0x7f005b3c0a18,0x7800573c0a17,0x8300603d0a17,0x7c005c3d0a16,0x7400583d0a15,0x78005c3d0b15,0x7000573d0b14,0x75005d3e0b13,0x6e00583e0b12,0x6600533e0b11,0x5e004d3e0b10,0x6500553f0b0f,0x5e00503f0b0e,0x56004a3f0b0d,0x58004d3f0c0d,0x5000463f0c0c,0x4800403f0c0b,0x3f00383f0c0a,0x450040400c08,0x3e003a400c07,0x3e003b400d07,0x370034400d06,0x2e002c400c05,0x270026400d04,0x1f001e400d03,0x160015400d02,0xc000c400d01]
  | 47 => #[0x400d00,0x3e0e04,0x3e0e05,0x3d0f07,0x3d0f08,0x3d0f09,0x3c0f0a,0x3c0f0b,0x3c0f0c,0x3b0f0d,0x3b100e,0x100003b0f0f,0x3a100f,0x3a1010,0x1d00133a1011,0x391012,0x29001c391013,0x1b000f381014,0x39002a381115,0x130008371115,0x320022371116,0x450032371117,0x2b001a361117,0x40002d361118,0x51003b361119,0x3c0028351119,0x4d003735111a,0x4a003334111b,0x5a004034111c,0x4d003533121c,0x5d004233121d,0x6b004e33121e,0x5c004032121e,0x6a004c32121f,0x5b003e31121f,0x6a004a311220,0x6a0049301221,0x7c0059301322,0x6f004d2f1322,0x6a00472e1223,0x70004d2e1323,0x7d00572e1324,0x7e00572d1325,0x72004c2c1325,0x8000572c1326,0x8c00602c1327,0x8100572b1327,0x9300662b1428,0x89005d2a1428,0x9500662a1429,0x8b005d291429,0x97006729142a,0x8d005e28142a,0x9a006728142b,0x90005f27142b,0x9c006827142c,0x9f006926142d,0x95006025142d,0xa7007025152e,0xaa007124152f,0xa1006923152f,0xad0072231530,0xb10074221531,0xa8006c211531]
  | 48 => #[0xb40075211532,0xb80076201533,0xbd007d201633,0xb500761f1633,0xc1007e1f1634,0xb900771e1634,0xc500801e1635,0xbd00791d1635,0xc1007b1c1636,0xc700821c1736,0xcb00831b1737,0xc5007d1b1637,0xcf00851a1738,0xc8007f191738,0xd40087191739,0xcc0081181739,0xd8008918173a,0xd7008a17183a,0xdb008c16183b,0xd4008615183b,0xe0008f15183c,0xd9008914183c,0xd8008a13193c,0xe4009213193d,0xdd008c12193d,0xe9009412193e,0xe2008f11193e,0xdb008910193e,0xe10090101a3e,0xed0098101a3f,0x530038222227,0x45002d242225,0x252223,0x262222,0x272321,0x282320,0x28231f,0x2a231e,0x2a231d,0x2b231c,0x2c231b,0x2c231a,0x2c241a,0x2e2419,0x2e2418,0x2f2417,0x302416,0x312415,0x322414,0x322413,0x332412,0x332512,0x342511,0x342410,0x352510,0x35250f,0x36250e,0x38250c,0x38250b,0x39250a,0x3a2508,0x3b2607,0x3c2605,0x450045412704]
  | 49 => #[0x680066422707,0x80007d432709,0x87008443280a,0x96009344280b,0x9d009844280c,0xa3009e44280d,0xb100ab45280e,0xb700b145280f,0xbd00b6452810,0xc400bc452811,0xcb00c2452912,0xd100c8462912,0xd800ce462913,0xde00d3462914,0xe400d8462915,0xeb00de462916,0xf100e3462917,0xf800e9462918,0xfe00ee462919,0x10600f4462a1a,0x10c00fa462a1b,0x10b00f946291b,0x11300ff462a1c,0x11a0104462a1d,0x120010a462a1e,0x127010f462a1f,0x12e0114462a20,0x1340119462a21,0x13b011e462a22,0x1420123462a23,0x1430125462b23,0x14a012a462b24,0x14d012b452b25,0x1530130452b26,0x15a0135452b27,0x161013a452b28,0x168013f452b29,0x164013b442b29,0x16b0140442b2a,0x1720145442b2b,0x16f0141432b2b,0x1700144432c2b,0x1770149432c2c,0x17e014d432c2d,0x17b014a422c2d,0x182014f422c2e,0x1890154422c2f,0x1850150412c2f,0x18d0155412c30,0x194015a412c31,0x1900157402c31,0x198015b402c32,0x19401583f2c32,0x19d015f3f2d33,0x1a401643f2d34,0x1a001613e2d34,0x1a801653e2d35,0x1a401623d2d35,0x1ac01673d2d36,0x1a801643c2d36,0x1af01683c2d37,0x1ac01653b2d37,0x1b3016a3b2d38,0x1b001673a2d38]
  | 50 => #[0x1b2016a3a2e38,0x1b9016f3a2e39,0x1b6016c392e39,0x1ba016d382e3a,0x1b6016a372e3a,0x1be016f372e3b,0x1bb016c362e3b,0x1bf016e352e3c,0x1bb016b342e3c,0x1be016e342f3c,0x1c60173342f3d,0x1c20170332f3d,0x1be016d322f3d,0x1c70172322f3e,0x1c3016f312f3e,0x1c0016c302f3e,0x1bc01692f2f3e,0x1c4016e2f2f3f,0x1c1016b2e2f3f,0x1b801662b303f,0x1b501632a303f,0x1b1015f29303f,0x1ad015c28303f,0x1b0016028313f,0x1a9015927303f,0x1ac015c27313f,0x1a8015926313f,0x19f015326313e,0x19b015025313e,0x197014d24313e,0x18e014624313d,0x18a014323313d,0x18c014623323d,0x183014023323c,0x17f013c22323c,0x176013522323b,0x171013121323b,0x168012a21323a,0x15e0123213239,0x159011f203239,0x15c0122203339,0x152011a203338,0x14f0117203238,0x1470112203337,0x13d010a203336,0x1330102203335,0x12800fa203334,0x11d00f1203333,0x11300e8203332,0x10900e1203431,0xfc00d5203330,0xfe00d8203430,0x10400de213430,0xf900d421342f,0xed00ca21342e,0xe100bf21342d,0xd400b421342c,0xdb00bb22342c,0xce00b022342b,0xc100a522342a,0xbc00a0233429,0xad0094233428,0xb00096233528,0xaa0092243527]
  | 51 => #[0x990081243426,0x9b0084243526,0x95007f253525,0x840070253524,0x7e006b263523,0x6b0059263522,0x640053273521,0x4c003c273520,0x44003528351f,0x3b002e29351e,0x20001529351d,0x1c00132a351c,0x1900102a351b,0x1c00132b361a,0x1800102c3619,0x14000d2c3618,0xf000a2d3617,0xa00072e3616,0x500042e3615,0xfa00f34c3812,0x1310125503918,0x142013351391a,0x14c013c52391b,0x15c014a53391d,0x16c015754391f,0x175015f553920,0x185016c563922,0x18b0171563923,0x1950179573924,0x19e0180583925,0x1a50185583926,0x1ab0189583927,0x1ae018c593927,0x1b40191593928,0x1bb0195593929,0x1be01985a3929,0x1c5019e5a3a2a,0x1ca01a05a392b,0x1e101b15b3a2e,0x1eb01b85c3a2f,0x1f101bc5c3a30,0x1f801c05c3a31,0x1fe01c45c3a32,0x20701ca5d3a33,0x20e01ce5d3a34,0x21501d25d3a35,0x21b01d55d3a36,0x22201d95d3a37,0x22901dc5d3a38,0x22601da5c3a38,0x22d01de5c3a39,0x23501e45c3b3a,0x23401e15c3a3a,0x23c01e75c3b3b,0x23901e65b3b3b,0x24001e95b3b3c,0x23e01e75a3b3c,0x24501eb5a3b3d,0x24201e9593b3d,0x24901ec593b3e,0x24701ea583b3e,0x24501e9573b3e,0x24401e7543b3f,0x24201e5533b3f]
  | 52 => #[0x24001e3523b3f,0x23d01e1513b3f,0x23b01e0503b3f,0x23101da4f3b3e,0x23301dd4f3c3e,0x22f01d84e3b3e,0x23001db4e3c3e,0x22e01d94d3c3e,0x22c01d64d3b3e,0x22401d34c3c3d,0x22101d14b3c3d,0x21701ca4a3c3c,0x21501c8493c3c,0x20b01c2483c3b,0x20801bf473c3b,0x20101bb473c3a,0x1fe01b8463c3a,0x1f401b1453c39,0x1e901aa443c38,0x1e601a8433c38,0x1df01a3433c37,0x1dc01a0423c37,0x1d4019b423c36,0x1c90193413c35,0x1bf018b403c34,0x1b70185403c33,0x1b301823f3c33,0x1ab017c3f3c32,0x1a801793e3c32,0x1a001733e3c31,0x198016d3e3c30,0x194016a3d3c30,0x18c01643d3c2f,0x180015a3c3c2e,0x17801543c3c2d,0x17401503b3c2d,0x16c01493b3c2c,0x16401433b3c2b,0x15c013c3b3c2a,0x14f01313a3c29,0x147012a3a3c28,0x13e01243a3c27,0x139011f393c27,0x1310118393c26,0x1280110393c25,0x1200109393c24,0x1170102393c23,0x10900f5383c22,0xff00ed383c21,0xf600e5383c20,0xed00dc383c1f,0xe400d4383c1e,0xda00cb383c1d,0xd000c3383c1c,0xc600ba383c1b,0xbc00b0383c1a,0xb200a7383c19,0xa7009d383c18,0x9c0093383c17,0x910088383c16,0x84007c383c15,0x83007c393c14,0x770070393c13,0x690063393c12]
  | 53 => #[0x5a0055393c11,0x490045393c10,0x4b00473a3c0f,0x3800343a3c0e,0x1b00183a3c0d,0x3a3c0c,0x3a3c0b,0x3b3c0a,0x3b3c09,0x3b3c08,0x3c3c07,0x3c3c06,0x3d3c03,0x5e005e423b05,0x780076433b07,0x880087443b08,0x8f008d443b09,0x9e009b453b0a,0xa400a1453b0b,0xb200af463b0c,0xb800b5463b0d,0xc600c1473b0e,0xcc00c7473b0f,0xd900d3483b10,0xdf00d9483b11,0xeb00e4493b12,0xf700ef4a3b13,0xfd00f54a3b14,0x10901004b3b15,0x10f01054b3b16,0x114010a4c3b16,0x11a010f4c3b17,0x12501194d3b18,0x12c011f4d3b19,0x13001234e3b19,0x13601284e3b1a,0x14101324f3b1b,0x14b013b503b1c,0x1510140503b1d,0x15c0149513b1e,0x1660152523b1f,0x16c0157523b20,0x170015a533b20,0x176015f533b21,0x17a0163543b21,0x1800168543b22,0x17f0167543a22,0x18a0170553b23,0x1900175553b24,0x1920177563a24,0x19c017e573a25,0x1a20183573a26,0x1a60186583a26,0x1ac018b583a27,0x1b50192593a28,0x1bc0197593a29,0x1bf01995a3a29,0x1ce01a55b3a2b,0x1e301b55e3a2d,0x1ea01b95e3a2e,0x1f301bf5f3a2f,0x1fc01c5603a30,0x20501cb613a31,0x20b01cf613a32]
  | 54 => #[0x20e01d1623a32,0x21401d5623a33,0x21d01da633a34,0x22601e0643a35,0x22501dd643935,0x22f01e5653a36,0x22e01e2653936,0x23701e7663937,0x23f01ec673938,0x24801f0683939,0x25101f569393a,0x27301ff6b383f,0x27001fa6a373f,0x26701f769373e,0x25f01f468373d,0x25c01f267373d,0x25601f067373c,0x25401ef66373c,0x24d01ec66373b,0x24b01eb65373b,0x24501e865373a,0x24301e565363a,0x24101e364363a,0x23801df633639,0x22f01db623638,0x22601d6613637,0x22401d4603637,0x21d01d1603636,0x21501cc5f3635,0x21201ca5e3635,0x20c01c65e3634,0x20901c45d3634,0x20201c15d3633,0x1f901bb5c3632,0x1f801b95c3532,0x1ef01b35b3531,0x1ec01b15a3531,0x1e601ad5a3530,0x1e301ab593530,0x1dd01a759352f,0x1d301a058352e,0x1ca019a57352d,0x1c4019657352c,0x1c1019356352c,0x1b7018c55352b,0x1b1018855352a,0x1ae018554352a,0x1a70180543529,0x1a6017f543429,0x19e0179533528,0x1930170523427,0x18d016b523426,0x1890168513426,0x17f0160503425,0x179015b503424,0x16f01534f3423,0x168014e4f3422,0x165014b4e3422,0x15e01464e3421,0x154013d4d3420,0x14d01384d341f,0x14901344c341f,0x143012f4c341e,0x13e012a4b331e]
  | 55 => #[0x13801264b341d,0x13201204b341c,0x12601164a331b,0x12001104a331a,0x11b010c49331a,0x1140106493319,0x10900fc483318,0x10200f6483317,0xf700ec473316,0xf000e6473315,0xe400db463314,0xdd00d5463313,0xd000c9453312,0xc900c3453311,0xc900c2453211,0xbc00b6443310,0xb500af44330f,0xb400af44320f,0xa600a143320e,0x9f009a43320d,0x98009443320c,0x87008442320b,0x80007d42320a,0x5d005c413207,0x310030403204,0x3f3103,0xf000e3e3107,0x2900273e3008,0x3a00383e3009,0x4700453e300a,0x5400513e300b,0x5f005b3e300c,0x6a00663e300d,0x5b00573d300d,0x74006f3e300e,0x7e00783e300f,0x8700813e3010,0x91008a3e3011,0x9a00923e3012,0xa3009a3e3013,0xa2009a3e2f13,0xab00a23e2f14,0xb300a93e2f15,0xbc00b13e2f16,0xc400b83e2f17,0xcc00c03e2f18,0xd400c73f2f18,0xdc00ce3f2f19,0xe300d43f2f1a,0xeb00db3f2f1b,0xf300e23f2f1c,0x10100ee402f1d,0x10000ed402e1d,0x10700f3402e1e,0x10f00f9402e1f,0x11b0104412e20,0x122010a412e21,0x12a0110412e22,0x135011a422e23,0x13d011f422e24,0x1480129432e25,0x14f012e432e26,0x14e012c432d26,0x1590135442d27]
  | 56 => #[0x160013a442d28,0x16b0143452d29,0x1720148452d2a,0x17c0150462d2b,0x1830154462d2c,0x1870157472d2c,0x18d015c472d2d,0x1980163482d2e,0x1960161482c2e,0x1a00168492c2f,0x1a7016c492c30,0x1aa016f4a2c30,0x1b101734a2c31,0x1bb01794b2c32,0x1c4017f4c2c33,0x1ce01854d2c34,0x1d501894d2c35,0x1d8018b4e2c35,0x1d601874e2b35,0x1df018d4f2b36,0x1e2018f502b36,0x1e90192502b37,0x1f20196512b38,0x1f50198522b38,0x1fb019b522b39,0x1fe019d532b39,0x20701a1542b3a,0x205019d542a3a,0x20e01a0552a3b,0x21001a2562a3b,0x21901a5572a3c,0x21c01a7582a3c,0x22201a8582a3d,0x22201a559293d,0x22401aa592a3d,0x22501a65a293d,0x22d01a85b293e,0x23001a95c293e,0x23201aa5d293e,0x23801ab5d293f,0x23a01ac5e293f,0x23b01a75f283f,0x23d01a860283f,0x23f01a961283f,0x23d01a361273f,0x23f01a362273f,0x24101a463273f,0x23c01a363273e,0x23e01a464273e,0x23c019d64263e,0x236019d64263d,0x230019d64263c,0x229019564253b,0x22b019665253b,0x225019665253a,0x223019564253a,0x21d0194642539,0x2180194642538,0x216018d642438,0x210018d642437,0x20b018c642436,0x208018b632436,0x203018b632435,0x1fd018a632434]
  | 57 => #[0x1f50188622433,0x1ee0181622332,0x1e5017f612331,0x1e0017e612330,0x1d8017c60232f,0x1d2017b60232e,0x1ca01785f232d,0x1c801735f222d,0x1bb016e5e222b,0x1ad01695d2229,0x1a501655c2228,0x195015b5b2126,0x167013f572020,0x10800f84e1f15,0xc800c0491e0e,0xab00a6471e0b,0x7d007a441d07,0x3d1c03,0x3c1c04,0x3b1b05,0x3a1b07,0x381b0a,0x371b0c,0x361b0d,0x351a0e,0x341a10,0x331a12,0x321a13,0x321a14,0x311a15,0x311915,0x311916,0x301917,0x301918,0x2f1919,0x2f191a,0x2e191a,0x2e191b,0x2e191c,0x2d191c,0x2d181d,0x2d181e,0x2c181f,0x2d00182c1820,0x48002f2c1821,0x5d00402c1822,0x4b00302b1822,0x5f00412b1823,0x7000502b1824,0x6b004a2b1724,0x7a00572b1725,0x7c00582a1726,0x8a00632a1727,0x97006d2a1728,0x9200682a1628,0xa300772a1729,0xaa007a2a162a,0xb500822a162b,0xc0008a2a162c,0xca00912a162d,0xd400982a162e,0xd000922a152e,0xd900992a152f,0xe3009f2a1530]
  | 58 => #[0xec00a42a1531,0xf500aa2a1532,0xfd00af2a1533,0xf900a92a1433,0x10700b22b1434,0x10f00b62b1435,0x11800ba2b1436,0x11d00be2c1436,0x12500c22c1437,0x12800be2c1338,0x12d00c22d1338,0x13400c52d1339,0x13c00c82d133a,0x14000cb2e133a,0x13b00c32e123a,0x14800cd2e133b,0x14700c82f123b,0x14e00ca2f123c,0x15200cc30123c,0x15700cf31123c,0x15d00d031123d,0x15800c831113d,0x15c00ca32113d,0x16100cc33113d,0x16700cd33113e,0x16b00cf34113e,0x16f00d035113e,0x16900c735103e,0x17300c936103f,0x17700ca37103f,0x17b00cb38103f,0x17500c1380f3f,0x17f00cc39103f,0x17900c2390f3f,0x17d00c33a0f3f,0x18000c33b0f3f,0x18400c43c0f3f,0x18100ba3d0e3f,0x18500ba3e0e3f,0x18300ba3f0e3e,0x18700bb400e3e,0x18a00bb410e3e,0x18400af410d3e,0x17f00af410d3d,0x18200b0420d3d,0x18500b0430d3d,0x18000b0430d3c,0x17d00a4440c3c,0x18300b0440d3c,0x18000a4450c3c,0x17b00a4450c3b,0x17e00a4460c3b,0x17d00a4470c3a,0x1760097470b3a,0x175009e480b39,0x17400a8490b38,0x17000a8490b37,0x17300b14a0b37,0x16f00b14a0b36,0x16800b14a0a36,0x16700b94b0a35,0x16300b94b0a34,0x16600c24c0a34,0x16200c24c0a33]
  | 59 => #[0x15c00c24c0933,0x15e00c24c0a32,0x15400c24c0931,0x15700ca4d0931,0x15300ca4d0930,0x15000ca4d092f,0x14c00ca4d092e,0x14500d14e082d,0x14100d14e082c,0x13e00d14e082b,0x13a00d14e082a,0x13000d14e0729,0x13600d14e0829,0x13300d14e0828,0x12d00d14e0728,0x12900d14e0727,0x12600d14e0726,0x12200d14e0725,0x11f00d14e0724,0x11b00d14e0723,0x11600d14e0623,0x11200d14e0622,0x10b00ca4d0621,0x10700ca4d0620,0x10400ca4d061f,0x10100ca4d061e,0xfd00ca4d061d,0xf500c24c061c,0xf000c24c051c,0xed00c24c051b,0xea00c24c051a,0xe700c24c0519,0xde00b94b0518,0xdb00b94b0517,0xd700b94b0417,0xd400b94b0416,0xcb00b14a0415,0xc800b14a0414,0xbf00a8490413,0xbc00a8490412,0xb900a8490411,0xaf009e480410,0xac009e48040f,0xa9009e48030f,0x9d009447030d,0x9a009447030c,0x8f008946030b,0x80007d450309,0x3c0103,0x3a0006,0x380008,0x36000b,0x34000e,0x12033d,0x12043d,0x12043e,0x13043e,0x13043f,0x14053f,0x15053f,0x15063f,0x16063f,0x17063f,0x1c000118063f]
  | 60 => #[0x53001018073f,0x51000f19073e,0x6100161a073e,0x8500281b083e,0x5f00151b073d,0x8400281c083d,0x8e002e1d083d,0x8200281d083c,0x8d002e1e083c,0xa7003f1f093c,0x9c003a1f093b,0xa5003f20093b,0xae004421093b,0xa4003f21093a,0xac004422093a,0xaf004b220a39,0xab0045230939,0xb70050230a39,0xb60050240a38,0xb40051250a37,0xbc0055260a37,0xb30051260a36,0xc50060270b36,0xc40061280b35,0xbb005d280b34,0xc20061290b34,0xc100622a0b33,0xc900672b0b33,0xc000632b0b32,0xb7005f2b0b31,0xc7006d2c0c31,0xc6006e2d0c30,0xc5006f2e0c2f,0xc400702f0c2e,0xca007a300d2d,0xbb006d300c2c,0xc9007b310d2c,0xc10077310d2b,0xc8007c320d2b,0xc00078320d2a,0xc00079330d29,0xc0007b340d28,0xc50082340e28,0xbd007e340e27,0xbc007f350e26,0xb4007b350e25,0xbc0081360e25,0xb4007d360e24,0xbc0083370e24,0xb5007f370e23,0xad007a370e22,0xad007c380e21,0xb10082380f21,0xa9007d380f20,0xb20084390f20,0xaa007f390f1f,0xab00823a0f1e,0xa3007d3a0f1d,0x9b00773a0f1c,0xa700843b101c,0x9f007f3b101b,0x9500753b0f1a,0xa100823c101a,0x99007c3c1019]
  | 61 => #[0x9100773c1018,0x8900713c1017,0x94007b3d1017,0x8c00753d1016,0x84006f3d1015,0x8600723d1115,0x7e006c3d1114,0x8200713e1113,0x7a006a3e1112,0x7200643e1111,0x6a005d3e1110,0x6f00643f110f,0x67005d3f110e,0x5f00573f110d,0x6100583f120d,0x5800513f120c,0x5000493f120b,0x4600413f120a,0x4a0046401208,0x42003f401207,0x430040401307,0x3a0038401306,0x320030401205,0x2a0028401304,0x210020401303,0x170017401302,0xd000d401301,0x401300,0x3e1404,0x3e1405,0x3d1507,0x3d1508,0x3d1509,0x3c150a,0x3c150b,0x3c150c,0x3b150d,0x3b150e,0x2900213b150f,0x3a160f,0x1f00163a1610,0x36002c3a1611,0x2d0023391612,0x410034391613,0x3b002e381614,0x4c003d381615,0x39002c371715,0x4b003c371716,0x570046371617,0x480038361717,0x580046361718,0x660053361719,0x560044351719,0x65005035171a,0x64004e34171b,0x71005a34171c,0x67005033181c,0x74005c33181d,0x81006733181e,0x74005b32181e,0x81006632181f,0x75005b31181f,0x820066311820,0x830065301821]
  | 62 => #[0x8f006f301822,0x8400652f1822,0x8600652e1823,0x8a006a2e1923,0x9600742e1924,0x9800742d1925,0x8e006b2c1925,0x9a00752c1926,0xa6007e2c1927,0x9d00762b1927,0xa8007f2b1928,0x9f00772a1928,0xab00802a1929,0xa20078291929,0xb20086291a2a,0xa9007e281a2a,0xb50087281a2b,0xac007f271a2b,0xb80088271a2c,0xbb008a261a2d,0xb30082251a2d,0xbf008b251a2e,0xc2008d241a2f,0xbe008b231b2f,0xca0094231b30,0xce0096221b31,0xc6008f211b31,0xd20097211b32,0xd60099201b33,0xce00931f1b33,0xda009b1f1b34,0xd300951e1b34,0xd7009a1e1c34,0xe200a31e1c35,0xdb009d1d1c35,0xe0009f1c1c36,0xe500a11b1c37,0xe900a41a1c38,0xe2009e191c38,0xf200ab191d39,0xec00a6181d39,0xf700ae181d3a,0xf100a8171d3a,0xf600ab161d3b,0xef00a5151d3b,0xfb00ad151d3c,0xff00b3151e3c,0xf900ae141e3c,0xf300a8131e3c,0xfe00b0131e3d,0xf800ab121e3d,0x10400b3121e3e,0xfe00ae111e3e,0x10200b4111f3e,0xfc00ae101f3e,0x10800b7101f3f,0x6b0051222727,0x5f0047242725,0x3d0028252723,0x340021262722,0x262721,0x310020272821,0x270017282820,0x28271f]
  | 63 => #[0x28281f,0x600012a281e,0x2a281d,0x2b281c,0x2c281b,0x2c281a,0x2e2819,0x2e2818,0x2f2917,0x302916,0x312915,0x322914,0x322913,0x332912,0x342911,0x352910,0x352a0f,0x362a0e,0x36290d,0x382a0c,0x382a0b,0x392a0a,0x3b2a07,0x3c2a05,0x3c2b05,0x460045412b04,0x460045412c04,0x690068422c07,0x82007f432c09,0x880085432c0a,0x980094442c0b,0x9e009a442c0c,0xa500a0442c0d,0xb300ad452c0e,0xb900b3452c0f,0xb900b3452d0f,0xc000b9452d10,0xc600bf452d11,0xcd00c5452d12,0xd300cb462d12,0xda00d1462d13,0xe000d6462d14,0xe700dc462d15,0xed00e2462d16,0xf400e7462d17,0xfb00ed462d18,0x10100f2462d19,0x10200f3462e19,0x10900f9462e1a,0x11000fe462e1b,0x1160104462e1c,0x11d010a462e1d,0x124010f462e1e,0x12b0114462e1f,0x132011a462e20,0x139011f462e21,0x13f0124462e22,0x146012a462e23,0x147012b462f23,0x14e0131462f24,0x1510132452f25,0x1580137452f26,0x15f013c452f27,0x1660142452f28]
  | 64 => #[0x16d0147452f29,0x1690143442f29,0x1710148442f2a,0x178014d442f2b,0x174014a432f2b,0x175014c43302b,0x17d015143302c,0x180015342302d,0x188015842302e,0x18f015d42302f,0x18b015a41302f,0x193015f413030,0x19a0164413031,0x1970161403031,0x19e0166403032,0x19a01633f3032,0x1a201673f3033,0x1a3016a3f3133,0x1ab016f3f3134,0x1a601693e3034,0x1a7016c3e3134,0x1af01703e3135,0x1ab016d3d3135,0x1b301723d3136,0x1af016f3c3136,0x1b701743c3137,0x1b301713b3137,0x1bb01763b3138,0x1b701733a3138,0x1bf01783a3139,0x1bb0175393139,0x1c2017938323a,0x1be017637323a,0x1c6017b37323b,0x1c3017836323b,0x1c7017a35323c,0x1c4017734323c,0x1cc017c34323d,0x1c8017933323d,0x1c5017732323d,0x1c7017a32333d,0x1cf017f32333e,0x1c9017931323e,0x1cc017c31333e,0x1c8017930333e,0x1c501762f333e,0x1c901782e333f,0x1c601752d333f,0x1c201722c333f,0x1bf016f2b333f,0x1bd016f2a343f,0x1bb016c2a333f,0x1ba016c29343f,0x1b6016928343f,0x1b2016627343f,0x1af016326343f,0x1a6015d26343e,0x1a2015925343e,0x1a4015c25353e,0x1a0015924353e,0x195015024343d,0x197015324353d,0x193014f23353d,0x18a014823353c]
  | 65 => #[0x186014522353c,0x17c013e22353b,0x178013a21353b,0x16e013321353a,0x164012b213539,0x1600127203539,0x162012a203639,0x1580122203638,0x14e011a203637,0x1440112203636,0x139010a203635,0x12f0102203634,0x12400f9203633,0x11900f0203632,0x10e00e6203631,0x10200dd203630,0x10400df203730,0x10a00e5213730,0xff00db21372f,0xf300d121372e,0xe700c721372d,0xda00bc21372c,0xe100c222372c,0xd500b722372b,0xc700ac22372a,0xc200a7233729,0xb4009b233728,0xae0096243727,0x9f0089243726,0x990084253725,0x890075253724,0x850072263823,0x70005e263722,0x730061263822,0x6c005b273821,0x550046273820,0x4e003f28381f,0x46003829381e,0x34002429381d,0x3100222a381c,0x2d001f2a381b,0x29001c2b381a,0x25001a2c3819,0x2100172c3818,0x1d00142d3817,0x1800112e3816,0x13000d2e3815,0xfb00f44c3a12,0x1320126503a18,0x1420134513a1a,0x14c013d523a1b,0x15d014b533b1d,0x16d0159543b1f,0x1770161553b20,0x187016e563b22,0x18d0173563b23,0x197017b573b24,0x1a00183583b25,0x1a60187583b26,0x1b0018f593b27,0x1b60194593b28,0x1c6019f5a3b2a,0x1e201b35b3b2e,0x1ec01ba5c3b2f]
  | 66 => #[0x1f201be5c3b30,0x1f901c25c3b31,0x1ff01c65c3b32,0x20901cc5d3b33,0x20f01d05d3b34,0x21601d45d3b35,0x21e01da5d3c36,0x22301db5d3b37,0x22401de5d3c37,0x22b01e15d3c38,0x22701dd5c3b38,0x22901df5c3c38,0x22f01e35c3c39,0x23601e75c3c3a,0x23d01ea5c3c3b,0x23b01e85b3c3b,0x24201ec5b3c3c,0x23f01ea5a3c3c,0x24601ed5a3c3d,0x24401ec593c3d,0x24b01ef593c3e,0x24801ed583c3e,0x24601ec573c3e,0x24601ea543c3f,0x24401e8533c3f,0x24101e6523c3f,0x23f01e4513c3f,0x23c01e2503c3f]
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
  k < 4252 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 28, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4252) : validPacked i := by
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
def localPhase0 : Phase := ⟨293,73,1024,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x180017001600150015001400130013001200110010000f000e000d000d000c,0x25002400230023002200210020001f001e001e001d001c001b001a001a0019,0x3200310030002f002e002d002d002d002c002b002a00290028002700270026,0x40003f003e003d003c003b003b003a00390038003700360035003400340033,0x49004800480048004700470046004500450044004400440043004200410041,0x520051005100510050004f004f004e004d004d004c004c004b004a00490049,0x5a005a00590059005900580058005700560055005400540054005300530053,0x5c005c005c005c005c005c005c005c005c005b005b005b005b005a005a005a,0x5a005e005d005c005c005c005c005c005c005c005c005c005c005c005c005c,0x6300630062006100610061006000600060005f005f005e005e005e005e005a,0x6a006b006a0069006900690068006700670067006600650065006500640063,0x73007300730072007200710071007000700070006f006e006e006d006d006c,0x7f007e007d007c007b007a0079007800770076007600750075007500740074,0x8a00890088008700860086008500840083008200820081008100800080007f,0x97009600950094009400930093009200910090008f008e008d008c008c008b,0xa200a100a000a0009f009e009e009d009c009c009b009a009a009900990098,0xb000af00ae00ad00ad00ac00ab00aa00a900a800a700a600a500a500a400a3,0xbd00bc00bb00bb00ba00b900b900b800b700b600b600b500b400b300b200b1,0xc900c800c800c700c700c600c500c400c300c200c100c000bf00be00be00bd,0xd600d500d400d300d200d100d000cf00cf00ce00cd00cd00cc00cb00cb00ca,0xe100e000df00de00de00dd00dd00dc00db00db00da00d900d800d700d700d6,0xea00e900e800e800e700e700e600e600e500e500e400e400e300e200e200e2,0xf500f500f400f400f400f300f300f200f100f000ef00ef00ee00ed00ec00eb,0xff00ff00fe00fe00fd00fd00fd00fc00fc00fb00fa00fa00f900f800f700f6,0x109010801080108010701070107010601050105010401040103010201010100,0x11001100110010f010f010e010d010d010d010c010c010c010b010a01090109,0x116011501150115011501140114011401140113011301130112011201110111,0x11a011a011a011a011901190118011801180118011801180117011701160116,0x120011f011e011e011e011e011d011d011d011d011c011c011c011c011b011a,0x127012701260125012401240123012301220122012201210121012101210120,0x13001300130012f012d012e012d012c012c012b012b012a012a012901280128,0x13b013a01390138013801370136013501340134013401330132013201320131,0x1440144014301420142014101410140013f013f013e013e013d013c013c013b,0x153015201510150014f014e014e014d014c014b014a01490148014701460145,0x16101610160015f015e015d015c015b015a0159015901580157015601550154,0x16f016f016e016d016c016b016a016a01690168016701660165016401630162,0x17c017b017b017a017a01790178017801770176017501740173017201710170,0x18a018901880187018601850185018401830182018101810180017f017e017d,0x195019401930193019201910190018f018f018e018d018d018c018b018b018a,0x1a0019f019f019e019e019d019d019c019c019b019a01990198019701970196,0x1a901a901a801a801a801a701a701a601a601a501a501a401a301a201a101a1,0x1b101b101b001b001b001af01ae01ae01ad01ad01ad01ac01ac01ab01aa01aa,0x1ba01b901b901b901b801b701b701b701b601b501b401b401b301b301b201b1,0x1c201c101c101c001c001bf01be01be01be01bd01bd01bd01bd01bc01bb01ba,0x1c801c801c701c701c701c601c601c601c501c501c401c401c401c301c301c3,0x1d001d001cf01cf01cf01ce01ce01cd01cc01cc01cb01cb01cb01ca01c901c8,0x1da01d901d901d901d801d701d501d601d601d501d401d301d201d201d201d1,0x1e101e001df01df01de01de01de01dd01dd01dd01dc01dc01dc01db01da01da,0x1eb01eb01ea01e901e801e801e701e601e601e501e401e401e301e301e301e2,0x1f301f301f201f201f101f101f001f001ef01ef01ee01ee01ed01ed01ec01ec,0x1fd01fd01fc01fc01fb01fa01fa01f901f901f801f701f601f501f501f501f4,0x208020802070207020602050205020402030203020202020201020001ff01fe,0x2150214021402130212021202110210020f020e020d020c020b020a020a0209,0x2230222022202210220021f021e021d021c021b021b021a0219021802170216,0x230022f022f022e022d022d022c022b022a0229022802270226022502250224,0x23e023d023d023c023b023a0239023802380237023602350234023302320231,0x24c024b024a024902480247024702460245024402430242024102400240023f,0x25b025a02590258025702570256025502540253025202510250024f024e024d,0x2670266026502650264026302630262026202610260025f025e025d025c025b,0x271027002700270026f026f026e026e026d026c026c026b026a026902690268,0x279027902790278027702770277027602750275027502740273027202720272,0x27e027e027e027e027e027d027d027c027c027c027b027b027b027a027a0279,0x282028102810281028102810280028002800280028002800280027f027e027f,0x287028702860285028502840283028302830283028302820282028202820282,0x290028f028e028e028e028d028c028c028b028b028a02890288028802870287,0x29c029b029b029a029902980297029702960295029502940293029102920291,0x2a702a602a502a402a302a202a202a102a002a0029f029f029e029e029d029c,0x2b302b202b202b102b102b002af02ae02ad02ac02ab02aa02a902a902a802a8,0x2c002bf02be02bd02bc02bc02bb02bb02ba02b902b802b702b602b502b402b3,0x2cd02cc02cc02cb02ca02c902c802c702c602c502c502c402c302c202c102c0,0x2da02d902d802d702d602d602d502d402d402d302d302d202d102d002cf02ce,0x2e602e502e502e402e302e302e202e102e002df02de02de02dd02dc02dc02db,0x2f102f002ef02ee02ed02ec02ec02eb02eb02ea02e902e902e802e802e702e7,0x2fe02fd02fd02fc02fb02fa02f902f802f802f702f602f602f502f402f302f2,0x30b030a03090308030703070306030503040303030203010300030002ff02ff,0x3180317031603160315031403130312031203110310030f030e030e030d030c,0x323032303220322032103210320031f031e031d031c031b031a031a03190319,0x330032f032f032e032d032c032b032a032a0329032803270326032503240324,0x33d033d033c033b033a033a0339033803380337033603350334033303320331,0x3450345034503440344034303420341034103410340033f033e033e033e033d,0x34a034a034a034a034903490349034903480348034703470347034603460346,0x34c034c034b034b034b034b034b034b034b034b034b034b034b034b034a034a,0x3510350035003500350034f034e034d034d034d034d034d034d034d034d034c,0x358035703570357035603560356035603550354035303530352035203510351,0x36103610360035f035e035d035d035c035b035b035b035a035a035a03590358,0x36d036c036c036b036a03690368036703670366036503640364036303620362,0x379037803770376037603750375037403740373037203710370036f036f036e,0x3870386038503840383038203810380037f037e037e037d037c037b037a037a,0x3970396039503940393039203910390038f038e038d038c038b038a03890388,0x3a503a403a403a303a203a103a0039f039e039e039d039c039b039a03990398,0x3b003af03af03ae03ad03ac03ac03ab03aa03aa03a903a803a803a703a603a6,0x3bd03bc03bc03bb03ba03b903b903b803b703b703b603b503b403b303b203b1,0x3c803c703c703c603c603c503c403c403c303c203c203c103c003c003bf03be,0x3d403d303d203d103d003d003cf03cf03ce03cd03cd03cc03cc03cb03ca03c9,0x3de03dd03dc03dc03db03da03d903d903d803d703d703d603d603d503d503d4,0x3e803e803e703e703e703e603e503e403e403e303e203e203e103e003df03df,0x3f203f103f003ef03ef03ee03ed03ed03ec03ec03eb03eb03eb03ea03e903e9,0x3f903f803f703f703f703f703f603f603f503f503f403f303f303f303f203f2,0x40204020401040003ff03ff03fe03fe03fd03fd03fc03fc03fb03fb03fa03fa,0x409040804070407040704060406040504050405040404040404040404030403,0x41104110410040f040f040f040e040e040e040e040d040c040b040b040a0409,0x417041704170416041604160415041504140414041304130412041204110411,0x42004200420041f041f041f041f041e041e041d041c041b041a041904190418,0x428042804280427042604260425042404240423042304220422042204210421,0x4330433043204310430042f042e042e042d042c042b042b042a042a04290429,0x43d043c043c043b043a043a0439043904380437043704360436043504350434,0x44804470446044504440444044304420442044104410440043f043f043e043d,0x4560455045504540453045204510450044f044e044d044c044b044a044a0449,0x46404630462046104600460045f045e045d045c045c045b045a045904580457,0x47204710470046f046e046d046d046c046b046a046904680467046604650465,0x4810480047f047e047d047c047b047a04790478047804770476047504740473,0x48c048b048b048a048a04890489048804870486048604850485048404830482,0x49704960496049504940493049304920492049104900490048f048e048d048d,0x4a204a204a104a104a104a0049f049e049e049d049d049c049b049a04990498,0x4aa04aa04a904a804a704a604a604a604a604a504a504a404a404a304a304a3,0x4b204b104b104b104b104af04b004af04af04ad04ad04ae04ad04ac04ab04ab,0x4b704b704b704b604b604b604b604b504b504b504b404b404b404b304b304b2,0x4bc04bc04bc04bb04bb04bb04bb04ba04ba04ba04ba04b904b904b904b804b7,0x4c504c404c304c204c104c004c004bf04bf04bf04be04be04be04be04bd04bd,0x4cc04cb04cb04ca04ca04ca04c904c904c804c804c704c604c604c604c404c5,0x4d604d504d404d304d204d204d104d104d004cf04cf04ce04ce04ce04cd04cc,0x4e004e004df04de04dd04dc04dc04db04db04da04d904d904d804d804d704d6,0x4eb04ea04e904e904e804e704e604e504e504e404e304e304e204e204e104e1,0x4f604f504f504f404f404f304f204f104f004f004f004ef04ee04ed04ec04ec,0x50004ff04ff04fe04fd04fd04fc04fc04fb04fa04fa04f904f804f804f704f7,0x50c050b050b050a050905080508050705060506050505040503050205020501,0x51605150514051305130512051105100510050f050e050e050d050c]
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

def localPhase1 : Phase := ⟨293,73,1088,64⟩
def refs1 : Array ℕ := #[0x520051f051e051e051d051c051c051b051a0519051900030002051805170000,0x52d052c052b052a052a05290528052805270526052505240523052205220521,0x53a053905380538053705360535053405330533053205310530052f052f052e,0x548054705460545054405430543054205410540053f053e053d053c053c053b,0x49f04a0049e0552055105500550054f054e054d054c054b054a054a054a0549,0x55b055a05590559055805580557055605560555055505550554055304a104a1,0x64056205620562006605610561006805600560055f055f055e055d055c055b,0x5e056605650565056500600060006005640564006200620062056305630563,0x56805680568056805680568056805680568056705670567056705660566005e,0x56b056b056a0568056805690568056805680568056805680568056805680568,0x5700570056f056e056e056e056d056d056d056c056c056b056b056b056b056b,0x577057705770576057605760575057405740574057305720572057205710570,0x57f057f057e057d057d057c057c057b057b057b057a05790579057805780578,0x58b058a05890588058705860585058405830582058205810581058105800580,0x59705960595059405930593059205910590058f058f058e058e058d058c058b,0x5a405a305a205a105a105a005a0059f059e059d059c059b059a059905990598,0x5b105b005af05ae05ad05ac05ab05aa05a905a905a805a705a705a605a605a5,0x5bf05be05bd05bc05bc05bb05ba05b905b805b705b605b505b405b405b305b2,0x5ca05c905c805c805c705c605c605c505c405c305c305c305c205c105c105c0,0x5d405d305d305d205d205d105d005d005cf05ce05ce05cd05cc05cb05cb05ca,0x5e005df05de05de05dd05dc05dc05db05db05da05d905d905d805d705d605d5,0x5eb05ea05ea05e905e905e805e805e705e605e605e505e405e305e205e105e0,0x5f505f405f305f305f205f205f105f105f005f005ef05ef05ee05ed05ec05ec,0x5fd05fd05fc05fc05fc05fb05fb05fa05f905f803e403e403e305f705f605f6,0x607060706060606060506050605060406040603060206020601060005ff05fe,0x612061106100610060f060f060f060e060d060d060c060c060b060a06090608,0x61b061b061a0619061906180617061706170616061606160615061406130612,0x6220621062106200620061f061e061e061e061d061d061d061c061c061c061c,0x625062506250625062406240623062306230623062306230622062206220622,0x62a062a06290629062906290628062806280628062706270627062706260625,0x631063106310630062f062f062e062e062d062d062d062b062b062c062b062a,0x63a063a06390638063706370637063606360635063506340634063306320632,0x645064406430642064206410640063f063e063e063e063d063c063c063c063b,0x64e064e064d064c064c064b064b064a06490649064806480647064606460645,0x65d065c065b065a06590658065806570656065506540653065206510650064f,0x66a066a06690668066706660665066406630662066206610660065f065f065e,0x6770677067606750674067306730673067206710670066f066e066d066c066b,0x6850684068306820682068106800680067f067e067d067c067b067a06790678,0x693069206910690068f068e068d068c068b068a068906890688068706870686,0x69d069c069b069b069a06990699069806980697069606960695069406940693,0x6a906a806a806a706a706a606a506a406a406a306a306a206a106a0069f069e,0x6af06af032703270327032603260325032506ae06ad06ac06ab06aa06aa06aa,0x6b606b606b506b506b506b406b406b406b306b306b306b206b206b106b006b0,0x6c006bf06bf06bf06be06bd06bd06bc06bb06ba06b906b906b806b806b706b6,0x6c806c706c606c506c506c506c406c406c406c306c306c306c306c206c106c0,0x6d006d006cf06cf06cf06ce06ce06cd06cc06cb06ca06ca06ca06c906c906c9,0x6d806d806d706d706d706d606d606d506d406d406d306d306d306d206d106d0,0x6e206e106e106e106e006df06dd06de06de06dd06dc06db06da06da06da06d9,0x6e906e806e706e706e606e606e606e506e506e506e406e406e406e306e206e2,0x6f306f306f206f106f006f006ef06ee06ee06ed06ec06ec06eb06eb06eb06ea,0x6fd06fd06fc06fb06fa06f906f806f806f706f706f606f606f506f506f406f4,0x7070707070607060705070407040703070307020701070006ff06ff06ff06fe,0x71307130712071207110710070f070e070d070d070c070c070b070a07090708,0x7210720071f071e071d071d071c071b071a0719071807170716071507150714,0x72f072e072e072d072c072b072a072907280727072707260725072407230722,0x73d073c073c073b073a073a0739073807370736073507340733073207310730,0x749074807480747074607450745074407440743074207410740073f073f073e,0x7550754075407530752075107510750074f074e074e074d074c074b074b074a,0x76407630762076107600760075f075e075d075c075b075a0759075807570756,0x267026602650265026402630263026202620261026007660765025d025d0764,0x7690768027007680767026f026e026e026d026c026c026b026a026902690268,0x773077207720771077007700770076f076e076e076d076c076b076a076a076a,0x77a077a077a077a077a07790778077707770777077607760776077507740773,0x780077f077e077e077e077e077d077d077d077d077c077c077c077b077a077b,0x784078407830782078207820781078107810781078107800780078007800780,0x78e078d078c078c078c078b078a078a07890789078807870786078507840784,0x79a079907990798079707960795079407930792079207910790078f078f078f,0x7a507a407a307a207a107a007a0079f079e079e079d079d079c079c079b079a,0x7b107b007b007af07af07ae07ad07ac07ab07aa07a907a807a707a707a607a6,0x7bd07bc07bb07ba07b907b907b807b807b707b607b507b507b407b307b207b1,0x7ca07c907c907c807c707c607c507c407c307c207c207c107c007bf07be07bd,0x7d707d607d507d407d307d307d207d107d107d007d007cf07ce07cd07cc07cb,0x7e307e207e207e107e007e007df07de07dd07dc07db07db07da07d907d907d8,0x7ee07ed07ec07eb07ea07e907e907e807e807e707e607e607e507e507e407e4,0x7fb07fa07fa07f907f807f707f607f507f507f407f307f307f207f107f007ef,0x809080808070806080508050804080308020801080007ff07fe07fd07fc07fc,0x81608150814081408130812081108100810080f080e080d080c080c080b080a,0x821082108200820081f081f081e081d081c081b081a08190818081808170817,0x82b082a08290828082708260826082508250824082301a801a701a608220822,0x8370837083608350834083408330832083208310830082f082e082e082d082c,0x83e083e083e083d083d083c083c083b083b083b083a08390838083808380837,0x8450845084408440843084308430843084208420841084108410840083f083f,0x847084708470847084708470846084608460846084608460846084608450845,0x84c084b084b084b084b084a084a084908490849084808480848084808480847,0x8530852085108510850085008500850084f084e084e084e084d084d084c084c,0x85c085c085b085a085908580858085708560856085608550855085508540853,0x8680867086708660865086408630862086208610860085f085f085e085d085d,0x874087308720871087108700870086f086f086e086d086c086b086a086a0869,0x882088108810880087f087e087d087c087b087a087908780877087608750875,0x8910890088f088e088d088d088c088b088a0889088808870886088508840883,0x8a0089f089e089d089c089b089a089908980898089708960895089408930892,0x8ab08aa08a908a808a708a608a608a508a408a408a408a308a308a208a108a1,0x8b908b808b708b608b508b408b408b308b208b208b108b008af08ae08ad08ac,0x8c508c408c308c208c208c108c008c008bf08be08be08bd08bc08bc08bb08ba,0x8d108d008cf08ce08cd08cd08cc08cc08cb08ca08ca08c908c908c808c708c6,0x8db08da08d908d908d808d708d608d608d508d408d408d308d308d208d208d1,0x8e408e308e208e208e208e108e000ef00ef00ee08df08df08de08dd08dc08dc,0x8ee08ed08ed08ec08ec08eb08ea08ea08e908e908e808e808e808e708e608e5,0x8f508f408f308f308f308f308f208f208f108f108f008ef08ef08ef08ee08ee,0x8ff08ff08ff08fe08fd08fd08fc08fc08fb08fb08fa08f908f808f708f608f6,0x907090709060906090609050904090309030902090109010901090109000900,0x90f090f090e090d090d090c090b090b090b090b090a09090908090809080907,0x9150915091509140914091409130913091209120911091109100910090f090f,0x91d091d091d091c091c091c091c091b091b091a091909190918091809170916,0x9250925092509240923092309220921092109200920091f091f091f091e091e,0x92e092e092e092d092c092c092b092b092a0929092809280927092709260926,0x93909380938093709360936093509350934093309320931093109300930092f,0x94409430942094109400940093f093e093e093d093d093c093b093b093a0939,0x952095109510950094f094e094e094d094c094b094a09490948094709460945,0x960095f095e095d095c095c095b095a09590958095809570956095509540953,0x96e096d096c096b096a09690969096809670966096609650964096309620961,0x97d097c097b097a09790978097709760975097409740973097209710970096f,0x988098709870986098609850984098309820981098109800980097f097f097e,0x9930992099209910990098f098f098e098e098d098c098c098b098a09890989,0x9990999004100410041003f0040003e003e0998099809970996099509950994,0x9a209a109a0099f099e099d099d099d099d099c099c099b099b099a099a099a,0x9aa09a909a909a909a909a809a809a809a809a609a609a709a609a509a409a3,0x9af09af09af09ae09ae09ae09ae09ad09ad09ad09ac09ac09ac09ab09ab09aa,0x9b409b409b409b309b309b309b309b209b209b209b209b109b109b109b009af,0x4c504c504c204c204c104c104c109b709b709b709b609b609b609b609b509b5,0x4cc04cb04cb04ca04ca04ca04c904c904c804c804c704c604c604c604c504c5,0x4d604d504d404d304d204d204d104d104d004cf04cf04ce04ce04ce04cd04cc,0x4e004e004df04de04dd04dc04dc04db04db04da04d904d904d804d804d704d6,0x4eb04ea04e904e904e804e704e604e504e504e404e304e304e204e204e104e1,0x4f604f504f504f404f404f304f204f104f004f004f004ef04ee04ed04ec04ec,0x50004ff04ff04fe04fd04fd04fc04fc04fb04fa04fa04f904f804f804f704f7,0x50c050b050b050a050905080508050705060506050505040503050205020501,0x9b8051605150514051305130512051105100510050f050e050e050d050c]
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

def localPhase2 : Phase := ⟨366,73,1024,64⟩
def refs2 : Array ℕ := #[0xc09bd09bc000909bb0007000709ba00050004000409b90002000200010000,0x9c809c709c709c609c609c509c409c409c309c2001109c109c009bf09bf09be,0x9d409d409d309d309d209d109d109d009cf09ce09cd001d09cc09cb09ca09c9,0x9e209e109e009df09de09dd09dd09dc09db09da09da09d909d809d709d609d5,0x9eb09eb09ea09ea09e9099809980996099609e809e809e709e609e509e409e3,0x9f309f209f209f209f109f109f109f009f009ef09ee09ee09ed09ec09ec0042,0x5309f700510051005109f609f6004f09f509f5004d004d09f409f409f309f3,0x5a005a0059005900590059005909f800560055005600560056005300530053,0x5c005c005c005c005c005c005c005c005c005b005b005b005b005a005a005a,0x9fa005f09f9005d005d005d005d005d005d005d005d005d005c005c005d005c,0x9fe09fe09fe09fd09fc09fc09fc09fc006109fb09fb09fb09fb005f005f09fa,0xa050a060a050a040a040a040a040a030a030a020a020a010a000a000a0009ff,0xa100a100a100a0f0a0f0a0e0a0d0a0c0a0b0a0b0a0b0a0a0a0a0a090a080a07,0xa1c0a1b0a1b0a1a0a190a180a170a160a160a150a150a140a130a130a120a11,0xa270a260a250a250a240a240a230a220a210a200a200a1f0a1f0a1e0a1e0a1d,0xa340a330a330a320a310a300a300a2f0a2e0a2d0a2c0a2b0a2a0a290a290a28,0xa3e00a20a3d0a3d0a3c0a3b0a3b0a3a0a390a390a380a370a370a360a360a35,0xb000b00a4400ad00ad00ac00ac0a4300a900a800a80a420a4100a50a400a3f,0xa4600bc00bb00bb00ba0a450a4500b800b700b600b600b500b400b300b200b1,0xa520a510a510a500a500a4f0a4e0a4d0a4c0a4b0a4a0a490a480a470a470a46,0xa5f0a5e0a5d0a5c0a5b0a5a0a590a580a580a570a560a560a550a540a540a53,0xa690a680a670a660a660a650a650a640a630a630a620a620a610a600a600a5f,0xa7208dc0a710a700a6f0a6f0a6e0a6e0a6d0a6d0a6c0a6c0a6b0a6a0a6a0a6a,0xa7b0a7b0a7a0a7a0a7a0a790a790a780a780a770a760a760a750a740a740a73,0xa850a850a840a840a830a820a820a810a810a800a7f0a7f0a7f0a7e0a7d0a7c,0xa8d0a8d0a8c0a8c0a8b0a8a0a8a0a8a0a890a890a880a880a880a870a860a86,0xa940a940a940a930a930a920a910a910a910a900a900a900a900a8f0a8e0a8d,0xa980a980a980a970a970a970a970a960a960a960a960a96011601160a950a94,0xa9c0a9c0a9c0a9c0a9b0a9b0a9b0a9a0a9a0a9a0a9a0a9a0a990a990a980a98,0xaa40aa30aa20aa20aa10aa10a9f0a9f0aa00a9f0a9e0a9e0a9e0a9e0a9d0a9c,0xaab0aab0aaa0aa90aa90aa90aa80aa70aa60aa60aa60aa50aa50aa50aa50aa4,0xab30ab30ab30ab20ab00ab10ab00aaf0aaf0aae0aae01290aad0aad0aac0aac,0x13b0139013901380ab7013701360ab601340ab50ab501330ab40ab40ab40131,0x1440144014301420142014101410140013f0ab8013e013e013d013c013c013b,0x153015201510150014f014e014e0ab9014c014c014a01490148014701460145,0x16101610abc015f015e015d015c015b0abb0159015901580aba015601550154,0x16f0abd016e016d016c016b016a016a01690168016701660165016401630162,0xac4017b0ac3017a0ac2017901780ac101770ac001750abf0173017101710abe,0xace0acd0acc0acc0acb0aca0aca01830ac90ac801810ac701800ac60ac5017d,0xadb0ada0ad90ad90ad80ad70ad60ad50ad50ad40ad30ad20ad10ad00acf0ace,0xae50ae40ae40ae30ae30ae20ae20ae10ae10ae00adf0ade0ade0add0add0adc,0xaed0aed0aec0aec0aec0aeb0aeb0aea0aea0ae90ae90ae80ae80ae70ae60ae6,0xaf40af40af30af30af30af20af10af10af00af00af00aef0aef0aee0aee0aee,0xafd0afd0afd0afc0afb0afb0afb0afa0af90af90af80af70af60af60af60af5,0xb070b060b060b040b040b050b040b030b030b020b010b010b010b000aff0afe,0xb0d0b0d0b0d0b0c0b0c0b0c0b0b0b0b0b0b0b0a0b090b080b080b080b070b07,0xb140b140b130b120b120b110b110b110b100b100b100b0f0b0f0b0f0b0e0b0e,0xb1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b1a0b190b180b170b170b160b160b15,0xb260b250b240b240b230b230b220b210b210b210b200b200b200b1f0b1e0b1e,0xb2f0b2f0b2f0b2e0b2d0b2d0b2c0b2b0b2b0b2a0b290b290b280b270b270b26,0xb370b370b360b360b350b350b340b340b330b330b320b320b310b310b300b30,0xb410b410b400b400b3f0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b390b390b390b38,0xb4c0b4c0b4b0b4b0b4a0b490b490b480b470b470b460b460b450b440b430b42,0xb56021402140b5502120b540b53020f020f0b520b510b500b4f0b4e0b4e0b4d,0x2230222022202210220021f021e021d021c021b021b021a02190b5702170216,0xb5b022f022f022e0b5a022d022c022b0b590229022802270b58022502250224,0x23e023d023d023c023b023a0239023802380237023602350b5c023302320231,0x24c024b024a024902480247024702460245024402430242024102400240023f,0x25b025a02590258025702570256025502540253025202510250024f024e024d,0x2670266026502650264026302630262026202610260025f025e025d025c025b,0x271027002700270026f026f026e026e026d026c026c026b026a026902690268,0x279027902790278027702770277027602750275027502740273027202720272,0xb5f0b5f0b5e0b5e0b5e0b5d0b5d0b5d0b5d0b5d027a027a027a027a027a0279,0x2840284028402840284028302830283028302830282028202820b5f0b5f0b5f,0xb650b650b640b630b630b620b620b610b610b610b610b600b600b600b600284,0xb6e0b6d0b6c0b6c0b6b0b6b0b6a0b690b690b690b680b670b670b660b660b66,0xb790b780b780b770b770b760b750b740b740b730b720b720b710b700b6f0b6e,0xb830b830b820b810b800b7f0b7f0b7e0b7e0b7d0b7c0b7c0b7b0b7b0b7a0b79,0xb8d0b8c0b8c0b8b0b8a0b890b880b870b870b860b860b850b850b850b840b84,0xb9a0b990b980b970b960b960b950b940b930b920b910b900b8f0b8e0b8e0b8d,0xba70ba60ba60ba50ba40ba30ba20ba10ba00b9f0b9f0b9e0b9d0b9c0b9c0b9b,0xbb40bb30bb20bb10bb00bb00baf0bae0bae0bad0bad0bac0bab0baa0ba90ba8,0xbbf0bbe0bbe0bbd0bbc0bbc0bbb0bba0bb90bb80bb702de02dd0bb60bb60bb5,0xbc40bc302ef02ee0bc20bc10bc102eb02eb02ea02e902e902e802e802e70bc0,0xbd00bcf0bcf0bce0bcd0bcc0bcb0bca0bca0bc90bc80bc80bc70bc602f40bc5,0xbde0bdd0bdc0bdb0bda0bda0bd90bd80bd70bd60bd50bd40bd30bd20bd10bd1,0xbec0beb0bea0bea0be90be80be70be60be50be40be40be30be20be10be00bdf,0xbfa0bfa0bf90bf80bf70bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed,0xc060c050c050c040c030c020c010c000c000bff0bfe0bfe0bfd0bfc0bfb0bfb,0xc110c110c100c0f0c0e0c0e0c0d0c0c0c0c0c0a0c0b0c0a0c090c080c080c07,0xc180c180c180c170c170c160c150c150c150c140c140c130c120c120c120c11,0xc1d0c1d0c1d0c1d0c1d0c1d0c1d0c1d0c1c0c1c0c1b0c1a0c1a0c1a0c1a0c19,0x34c034c034b034b034b034b034b034b034b034b034b034b034b034b0c1d0c1d,0x3510350035003500350034f034e034d034d034d034d034d034d034d034d034c,0x358035703570357035603560356035603550354035303530352035203510351,0x36103610360035f035e035d035d035c035b035b035b035a035a035a03590358,0x36d036c036c036b036a03690368036703670366036503640364036303620362,0xc20037803780c1f0376037503750c1e03740373037203710370036f036f036e,0x3880c2a0c290c280c2703830c260c2503800c240c240c230c22037c0c210c21,0xc370c360c350c340c330c320c310c3003900c2f038e0c2e0c2d0c2d0c2c0c2b,0x3a50c3e0c3e03a30c3d03a10c3c039f0c3b039e0c3a0c39039c039a039a0c38,0x3b00c3f0c3f03ae03ad03ac03ac03ab03aa03aa03a903a803a803a703a603a6,0xc480c470c470c460c450c440c440c4303b70c420c4103b403b40c4003b103b1,0xc530c520c520c510c510c500c4f0c4f0c4e0c4d0c4d0c4c0c4b0c4a0c490c49,0xc5f0c5e0c5d0c5c0c5b0c5b0c5a0c5a0c590c580c580c570c570c560c550c54,0xc6a0c690c680c670c660c650c650c640c630c620c620c610c610c600c600c5f,0xc750c750c740c730c730c720c710c700c700c6f0c6e0c6e0c6d0c6c0c6b0c6b,0xc810c800c7f0c7e0c7e0c7d0c7c0c7c0c7b0c7a0c790c790c780c770c770c76,0xc8a0c890c880c870c870c870c860c860c850c850c840c830c830c830c820c82,0x40704070c920c910c900c900c900c8f0c8e0c8e0c8e0c8d0c8c0c8c0c8b0c8b,0xc970c960c960c950c950c940c940c940c930c930c93040a040a040a04080408,0xc9e0c9e0c9e0c9d0c9c0c9c0c9c0c9c0c9b0c9b0c9b0c9a0c990c990c980c97,0xca50ca50ca50ca40ca40ca40ca40ca30ca20ca20ca20ca10ca00ca00c9f0c9f,0xcad0cad0cad0cac0cac0cac0cac0cab0cab0ca90caa0ca90ca80ca70ca70ca6,0xcb60cb60cb60cb50cb40cb30cb20cb10cb10cb00cb00caf0caf0caf0cae0cae,0xcc10cc10cc00cbf0cbe0cbd0cbc0cbc0cbb0cbb0cba0cba0cb90cb80cb70cb7,0xccb0cca0cca0cc90cc80cc80cc70cc70cc60cc50cc50cc40cc40cc30cc30cc2,0x44804460446044504440cd20cd104420cd00ccf0ccf0cce0ccd0ccd0ccc0ccb,0x4560455045504540453045204510450044f044e044d044c044b044a044a0449,0x46404630462046104600460045f045e045d045c045c045b045a045904580457,0x47204710470046f046e046d046d046c046b046a046904680467046604650465,0x481047f047f047e047d047c047a047a0cd30478047804770476047504740473,0x48c0cd90cd9048a0cd8048904890cd704870cd60cd604850cd5048404830cd4,0xce40ce30ce20ce10ce10ce00cdf0cde0cde0cdd0cdc0cdc048e0cdb0cda0cda,0xce90ce90ce80ce80ce80ce70ce705520ce605500550054f054f054d0ce50ce4,0xcef0cef0cef0cee0cee0ced0ced0ced0ced0cec0cec0ceb0ceb0cea0cea0cea,0xcf70cf60cf60cf50cf50cf30cf40cf30cf30cf20cf20cf20cf20cf10cf10cf0,0xcfc0cfc0cfc0cfb0cfb0cfb0cfb0cfa0cf90cf90cf90cf90cf90cf80cf70cf7,0xcff0cff0cff0cfe0cfe04bf04bf04bf04be04be04be04be04bd04bd0cfd0cfc,0xd060d050d050d040d040d030d030d020d020d010d010d010d000d000d000cff,0xd0d0d0d0d0d0d0c0d0c0d0c0d0b0d0b0d0a0d0a0d0a0d090d090d090d080d07,0xd160d160d150d140d130d120d120d120d110d110d110d100d100d100d0f0d0e,0xd1f0d1f0d1e0d1d0d1c0d1b0d1b0d1a0d190d180d180d180d170d170d170d16,0xd280d270d270d270d260d250d250d240d240d230d220d220d210d210d200d20,0xd320d310d310d300d300d2f0d2f0d2e0d2d0d2d0d2d0d2c0d2b0d2b0d2a0d29,0xd3c0d3b0d3b0d3a0d390d390d380d380d370d360d360d350d340d340d330d33,0xd47050b0d460d450d440d430d430d420d410d410d400d3f0d3f0d3e0d3e0d3d,0x516051505140d4c0d4c051205110d4b0d4b0d4a050e0d490d480d47]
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

def localPhase3 : Phase := ⟨366,73,1088,64⟩
def refs3 : Array ℕ := #[0x5210d500d4f051e0d4e051c051c0d4d051a0519051909b90002051805170000,0xd5b0d5a0d5a0d590d590d580d570d570d560d5505260d540d530d520d520d51,0xd670d670d660d660d650d640d640d630d620d610d6005320d5f0d5e0d5d0d5c,0xd750d750d740d730d720d710d710d700d6f0d6e0d6d0d6c0d6b0d6a0d690d68,0xd7c0d7c0d7b0d7b0d7a049d049d049b049b0d790d7904970d780d780d770d76,0xd850d840d830d830d820d820d820d810d810d800d7f0d7f0d7e0d7d0d7d0553,0x5630d8a0562056205620d890d8905610d880d88056005600d870d870d860d85,0x5e056605650565056505650565056505640564056405640564056305630563,0x56805680568056805680568056805680568056705670567056705660566005e,0x56c056c0d8c0d8b0d8b056a0d8b0d8b0d8b0d8b0d8b0d8b056805680d8b0568,0xd900d900d900d8f0d8e0d8e0d8e0d8e056e0d8d0d8d0d8d0d8d056c056c056c,0xd980d980d980d970d970d970d970d960d960d950d940d930d920d920d920d91,0xda20da20da10da00da00d9f0d9e0d9d0d9c0d9c0d9c0d9b0d9b0d9a0d990d99,0xdad0dac0dac0dab0daa0da90da90da80da80da70da70da60da50da50da40da3,0xdb90db80db70db70db60db60db50db40db30db20db20db10db10db00daf0dae,0xdc60dc50dc50dc40dc30dc20dc20dc10dc00dbf0dbe0dbd0dbc0dbb0dbb0dba,0xdd205b10dd10dd00dcf0dce0dcd0dcc0dcb0dcb0dca0dc90dc90dc80dc80dc7,0x5bf05bf0dd805bc05bc05bb05bb0dd705b805b705b70dd60dd505b40dd40dd3,0xdda05c905c805c805c70dd90dd905c505c405c305c305c305c205c105c105c0,0xde50de40de40de30de30de20de10de00ddf0dde0dde0ddd0ddc0ddb0ddb0dda,0xdf20df10df00df00def0dee0ded0dec0dec0deb0dea0dea0de90de80de70de6,0xdfc0dfb0dfb0dfa0dfa0df90df90df80df70df70df60df60df50df40df30df2,0xe060e060e050e040e030e030e020e020e010e010e000e000dff0dfe0dfd0dfd,0xe0f0e0f0e0e0e0e0e0e0e0d0e0d0e0c0e0c0e0b0e0a0e0a0e090e080e070e07,0xe190e190e180e180e170e160e160e150e150e140e130e130e130e120e110e10,0xe220e210e200e200e1f0e1e0e1e0e1e0e1d0e1d0e1c0e1c0e1c0e1b0e1a0e1a,0x62006200e280e270e270e260e250e250e250e240e240e240e240e230e230e22,0xe2d0e2d0e2d0e2b0e2b0e2c0e2b0e2a0e2a0e2a0e2a0e2a0e290e290e290620,0xe320e320e320e320e310e310e300e2f0e2f0e2f0e2f0e2f0e2e0e2e0e2d0e2d,0xe380e380e370e370e360e360e340e340e350e340e330e330e330e330e330e32,0xe3f0e3f0e3f0e3e0e3e0e3e0e3d0e3c0e3b0e3b0e3b0e390e390e3a0e390e38,0xe470e470e460e450e440e440e440e430e430e420e4206330e410e410e400e40,0x6450643064306420e4b064106400e4a063e0e490e49063d0e480e480e48063b,0x64e064e064d064c064c064b064b064a06490e4c064806480647064606460645,0x65d065c065b065a0659065806580e4d0656065606540653065206510650064f,0x66a066a0e50066806670666066506640e4f0662066206610e4e065f065f065e,0x6770e51067606750674067306730673067206710670066f066e066d066c066b,0xe5806840e5706820e56068106800e55067f067d067d0e54067b0e5306790e52,0xe620e610e600e600e5f0e5e0e5d068b0e5c0e5b06890e5a06880e590e590686,0xe6e0e6d0e6c0e6c0e6b0e6a0e6a0e690e690e680e670e660e650e640e630e62,0xe790e780e780e770e770e760e750e740e740e730e730e720e720e710e700e6f,0xe810e810e800e800e800e7f0e7f0e7e0e7e0e7d0e7c0e7b0e7b0e7a0e7a0e7a,0xe890e890e880e880e880e870e860e860e850e850e850e840e840e830e820e82,0xe920e920e920e910e900e900e900e8f0e8d0e8e0e8d0e8c0e8b0e8b0e8b0e8a,0xe9c0e9b0e9a0e990e990e990e990e980e980e970e960e960e960e950e940e93,0xea30ea30ea30ea20ea20ea20ea10ea00ea00e9f0e9e0e9d0e9d0e9d0e9c0e9c,0xeaa0eaa0ea90ea80ea80ea70ea70ea70ea60ea60ea60ea50ea50ea50ea40ea4,0xeb40eb30eb30eb20eb20eb10eb10eb00eb00eaf0eae0ead0ead0eac0eac0eab,0xebc0ebb0eba0eba0eb90eb90eb80eb70eb70eb70eb60eb60eb60eb50eb40eb4,0xec50ec50ec50ec40ec30ec30ec20ec10ec10ec00ebf0ebf0ebe0ebd0ebd0ebc,0xecf0ecf0ece0ecd0ecc0ecb0eca0eca0ec90ec90ec80ec80ec70ec70ec60ec6,0xed90ed90ed80ed80ed70ed60ed60ed50ed50ed40ed30ed20ed10ed10ed10ed0,0xee50ee50ee40ee40ee30ee20ee10ee00edf0edf0ede0ede0edd0edc0edb0eda,0xeef0720071f0eee071d0eed0eec071a071a0eeb0eea0ee90ee80ee70ee70ee6,0x72f072e072e072d072c072b072a072907280727072707260725072307230722,0xef3073c073c073b0ef2073a073907380ef10736073507340ef0073207310730,0x749074807480747074607450745074407440743074207410ef4073f073f073e,0x7550754075407530752075107510750074f074e074e074d074c074b074b074a,0x76407630762076107600760075f075e075d075c075b075a0759075807570756,0x267026602650265026402630263026202620261026007660765025d025d0764,0x7690768027007680767026f026e026e026d026c026c026b026a026902690268,0x773077207720771077007700770076f076e076e076d076c076b076a076a076a,0xef80ef80ef70ef70ef70ef60ef50ef50ef50ef5077507750775077507740773,0xefc0efc0efb0efb0efb0efa0efa0efa0efa0efa0ef90ef90ef90ef80ef80ef8,0xf010f010f010f000f000f000eff0efe0efe0efe0efe0efd0efd0efd0efd0efc,0xf0a0f090f080f080f070f070f060f050f050f050f040f030f030f020f020f02,0xf140f130f130f120f120f110f100f0f0f0f0f0e0f0d0f0d0f0c0f0b0f0b0f0a,0xf1e0f1e0f1d0f1c0f1b0f1a0f1a0f190f190f180f170f170f160f160f150f14,0xf280f270f270f260f250f240f230f220f220f210f210f200f200f200f1f0f1f,0xf350f340f330f320f310f310f300f2f0f2e0f2d0f2c0f2c0f2b0f2a0f290f28,0xf420f410f410f400f3f0f3e0f3d0f3c0f3b0f3a0f3a0f390f380f370f370f36,0xf4f0f4e0f4d0f4c0f4b0f4b0f4a0f490f490f480f480f470f460f450f440f43,0xf5a0f590f590f580f570f570f560f550f540f530f5207db07da0f510f510f50,0xf5f0f5e07ec07eb0f5d0f5c0f5c07e807e807e707e607e607e507e507e40f5b,0xf6b0f6a0f6a0f690f680f670f660f650f650f640f630f630f620f6107f10f60,0xf790f780f770f760f750f750f740f730f720f710f700f6f0f6e0f6d0f6c0f6c,0xf870f860f850f850f840f830f820f810f800f7f0f7f0f7e0f7d0f7c0f7b0f7a,0xf950f950f940f930f920f920f910f900f8f0f8e0f8d0f8c0f8b0f8a0f890f88,0xfa10fa00f9f0f9e0f9d0f9c0f9c0f9b0f9b0f9a0f990f990f980f970f960f96,0xfaa0faa0fa90fa80fa70fa70fa60fa50fa50fa40fa40fa40fa30fa30fa30fa2,0xfb20fb20fb20fb10fb10fb00faf0faf0faf0fae0fad0fac0fab0fab0fab0faa,0x84608460fb70fb70fb70fb70fb70fb70fb60fb60fb60fb50fb50fb50fb40fb3,0x847084708470847084708470846084608460846084608460846084608460846,0x84c084b084b084b084b084a084a084908490849084808480848084808480847,0x8530852085108510850085008500850084f084e084e084e084d084d084c084c,0x85c085c085b085a085908580858085708560856085608550855085508540853,0x8680867086708660865086408630862086208610860085f085f085e085d085d,0xfba087308730fb90871087008700fb8086f086e086d086c086b086a086a0869,0x8830fc50fc50fc40fc3087f0fc20fc1087c0fc00fbf0fbe0fbd0fbc0fbb0fbb,0xfd00fcf08900fce0fcd0fcd0fcc0fcb088b0fca08890fc90fc80fc80fc70fc6,0x8a00fd80fd7089d0fd6089b089b08990fd508980fd40fd3089608940fd20fd1,0x8ab0fda0fd908a808a708a608a608a508a408a408a408a308a308a208a108a1,0xfe40fe30fe20fe10fe00fdf0fdf0fde08b20fdd0fdc08af08af0fdb08ac08ac,0xff00fef0fee0fed0fed0fec0feb0feb0fea0fe90fe90fe80fe70fe60fe50fe5,0xffb0ffa0ff90ff80ff70ff70ff60ff60ff50ff40ff40ff30ff30ff20ff10ff1,0x100610051004100310021001100110000fff0ffe0ffe0ffd0ffd0ffc0ffc0ffb,0x10111010100f100e100e100d100c100b100b100a100910091008100700e900e9,0x101d101c101c101b101b101a1019101910181017101610161015101410131012,0x10251024102410231023102310221022102110211020101f101f101f101e101e,0x102e102e102e0904102d102d102d102c102b102b102a10291028102710261026,0x10351035103510341034103210331032090910311031103010301030102f102f,0x103d103d103c103b103a10391039103910381038103810371036103610361035,0x10431043104310421042104210421041104010401040103f103e103e103e103e,0x104a104a104a1049104910491049104810481047104710471046104610451044,0x105310531053105210511050104f104e104e104d104d104c104c104c104b104b,0x105c105c105c105b105a105a1059105910581058105710571056105510541054,0x10671066106610651064106410631063106210611060105f105f105e105e105d,0x9440942094209410940106e106d093e106c106b106b106a1069106910681067,0x952095109510950094f094e094e094d094c094b094a09490948094709460945,0x960095f095e095d095c095c095b095a09590958095809570956095509540953,0x96e096d096c096b096a09690969096809670966096609650964096309620961,0x97d097b097b097a0979097809760976106f097409740973097209710970096f,0x988107510750986107409850984107309821072107209801071097f097f1070,0x107d09e509e4107c107c107b09e1107a107a107910781078098a107710761076,0x10811081108010801080107f107f003d107e003b003b003a003a00380038107d,0x1088108710871086108610851085108510851084108410831083108210821082,0x1090108f108f108e108e108d108d108d108d108c108c108c108c108b108a1089,0x1095109510951094109410941094109310921092109210921092109110901090,0x1098109810981097109709b709b709b709b609b609b609b609b509b510961095,0xd060d060d060d040d040d040d04109b109b109a109a109a1099109910991098,0xd0d0d0d0d0d0d0c0d0c0d0c0d0b0d0b0d0a0d0a0d0a0d090d090d090d070d07,0xd160d160d150d140d130d120d120d120d110d110d110d100d100d100d0f0d0e,0xd1f0d1f0d1e0d1d0d1c0d1b0d1b0d1a0d190d180d180d180d170d170d170d16,0xd280d270d270d270d260d250d250d240d240d230d220d220d210d210d200d20,0xd320d310d310d300d300d2f0d2f0d2e0d2d0d2d0d2d0d2c0d2b0d2b0d2a0d29,0xd3c0d3b0d3b0d3a0d390d390d380d380d370d360d360d350d340d340d330d33,0xd47050b0d460d450d440d430d430d420d410d410d400d3f0d3f0d3e0d3e0d3d,0x9b80516051505140d4c0d4c051205110d4b0d4b0d4a050e0d490d480d47]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  · have hR0_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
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
