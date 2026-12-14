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
  | 0 => #[0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x400040413603,0x470047413604,0x4f004e413605,0x640063423606,0x6b006a423607,0x7d007c433608,0x840082433509,0x94009144350a,0x9a009744350b,0xa900a545350c,0xaf00ab45350d,0xbd00b846350e,0xc300be46350f,0xd000ca473510,0xd700d0473511,0xe300dc483512,0xef00e7493513,0xf500ec493514,0x10100f74a3515,0x10700fc4a3516,0x10700fc4a3416,0x11201074b3517,0x119010c4b3518,0x11d01104c3418,0x12301154c3419,0x12801194d3419,0x12e011e4d341a,0x13401244d341b,0x13801284e341b,0x13e012d4e341c,0x14901364f341d,0x14f013b4f341e,0x153013f50341e,0x159014350341f,0x163014c513420,0x16d0154523421,0x177015c533422,0x176015b533322,0x1810164543423,0x1870169543424,0x1860167543324,0x189016a553324,0x18f016f553325,0x1990176563326,0x1a2017d573327,0x1ac0184583328,0x1b20188583329,0x1b5018b593329,0x1bb018f59332a,0x1c401965a332b,0x1cd019c5b332c,0x1d601a25c332d,0x1d501a05c322d,0x1df01a85d332e,0x1de01a65d322e,0x1e701ac5e322f,0x1ed01af5e3230,0x1f001b15f3230,0x1f901b7603231,0x1ff01ba603232]
  | 1 => #[0x20201bc613232,0x20801bf613233,0x20a01c1623233,0x21001c3623234,0x21301c5633234,0x21901c8633235,0x21c01ca643235,0x21a01c6643135,0x22001c9643136,0x22301ca653136,0x22901cd653137,0x22b01ce663137,0x23101d0663138,0x23401d2673138,0x23a01d4673139,0x23c01d5683139,0x24201d768313a,0x24501d869313a,0x24301d469303a,0x24b01da69313b,0x24b01d76a303b,0x25101d86a303c,0x25401d96b303c,0x25a01da6b303d,0x25c01db6c303d,0x26201dd6c303e,0x26401dd6d303e,0x26201d86d2f3e,0x26801d96d2f3f,0x26a01da6e2f3f,0x26801d46e2e3f,0x26601d46d2e3f,0x26001d36d2e3e,0x25e01d26c2e3e,0x25c01cd6c2d3e,0x25601cc6c2d3d,0x25401cb6b2d3d,0x24c01ca6a2d3c,0x24401c8692d3b,0x24201c3692c3b,0x23a01c0682c3a,0x23201be672c39,0x22f01bd662c39,0x22901bc662c38,0x22701ba652c38,0x22101b9652c37,0x21f01b8642c37,0x21d01b3642b37,0x21701b2642b36,0x20f01ae632b35,0x20c01ad622b35,0x20601ab622b34,0x20401a9612b34,0x1fe01a7612b33,0x1f501a4602b32,0x1f301a25f2b32,0x1ed019f5f2b31,0x1ea019d5e2b31,0x1e301985e2a30,0x1e001965d2a30,0x1da01935d2a2f,0x1d701915c2a2f,0x1d1018e5c2a2e,0x1c801895b2a2d]
  | 2 => #[0x1c001845a2a2c,0x1b7017f592a2b,0x1b5017c59292b,0x1b1017c592a2a,0x1ae0179582a2a,0x1a70173582929,0x1a30171572929,0x19e016d572928,0x19a016b562928,0x1940167562927,0x1910164552927,0x18b0161552926,0x182015a542925,0x17c0157542924,0x1790153532924,0x1730150532923,0x16f014c522923,0x1680147522822,0x15f013f512821,0x1550138502820,0x14f013450281f,0x14b01304f281f,0x145012c4f281e,0x14101284e281e,0x13b01244e281d,0x135011f4e281c,0x12b01174d281b,0x12a01154d271b,0x121010e4c281a,0x11601044b2719,0x11000ff4b2718,0x10500f64a2717,0xff00f14a2716,0xf400e7492715,0xe800dd482714,0xe200d8482713,0xd600cd472712,0xd000c8472711,0xd000c7472611,0xc300bc462610,0xbd00b646260f,0xb600af45260f,0xb000aa45260e,0xaa00a545260d,0x9c009744260c,0x96009244260b,0x86008343260a,0x80007d432609,0x80007d432509,0x790077432508,0x680066422507,0x610060422506,0x4c004b412505,0x450044412504,0x3f003e412503,0x240024402503,0x1a001a402502,0xe000e402501,0xe000e402401,0x402500,0x3f2500,0x3f2400,0x3f2401,0x3f2402]
  | 3 => #[0x3e2403,0x3e2404,0x3e2405,0x3e2406,0x3d2407,0x3d2408,0x3d2308,0x3d2309,0x21001e3d230a,0x3500313d230b,0x2900253c230c,0x3c00373c230d,0x4b00453c230e,0x5800513c230f,0x64005d3c2310,0x63005b3c2210,0x6e00663c2211,0x78006f3c2212,0x8200783c2213,0x8c00813c2214,0x9500893c2215,0x9e00913c2216,0xa700983c2217,0xb000a03c2218,0xae009e3c2118,0xb700a53c2119,0xbf00ac3c211a,0xc700b43d211a,0xcf00ba3d211b,0xd600c13d211c,0xde00c73d211d,0xe600cd3d211e,0xed00d33d211f,0xf400d93e211f,0xfa00dc3e2020,0x10100e13e2021,0x10800e73e2022,0x11500f13f2023,0x11c00f63f2024,0x12300fb3f2025,0x12f0104402026,0x12d0101401f26,0x1340105401f27,0x13f010d411f28,0x1460111411f29,0x1500119421f2a,0x157011c421f2b,0x1610123431f2c,0x1660123431e2d,0x1690126441e2d,0x1700129441e2e,0x174012b451e2e,0x17a012e451e2f,0x1800131451e30,0x1840134461e30,0x18a0136461e31,0x194013b471e32,0x1910136471d32,0x19b013a481d33,0x1a4013e491d34,0x1aa013f491d35,0x1ad01414a1d35,0x1b301434a1d36,0x1b601444b1d36]
  | 4 => #[0x1b7013f4c1c36,0x1bd01414c1c37,0x1c601434d1c38,0x1ce01454e1c39,0x1d101464f1c39,0x1d701464f1c3a,0x1da0147501c3a,0x1d70140501b3a,0x1df0141511b3b,0x1e20141521b3b,0x1e70142521b3c,0x1ea0142531b3c,0x1ed0142541b3c,0x1f20143541b3d,0x1f2013a551a3d,0x1f4013a561a3d,0x1f9013b561a3e,0x1fc013b571a3e,0x1fe013b581a3e,0x201013b591a3e,0x1fe013259193e,0x203013259193f,0x20501325a193f,0x20701325b193f,0x20a01325c193f,0x209012d5d183f,0x20b01325e183f,0x20d01385f183f,0x20c013d60173f,0x207013d60173e,0x20a014161173e,0x206014161163e,0x205014161173d,0x201014161163d,0x204014662163d,0x1ff014662163c,0x1f7014662153b,0x1f9014b63153b,0x1f5014b63153a,0x1f0014b631539,0x1ec014b631538,0x1e8014b631438,0x1e10146621437,0x1e4014b631437,0x1dd0146621436,0x1d90146621435,0x1d40146621434,0x1d10146621334,0x1ca0141611333,0x1c50141611332,0x1c10141611331,0x1be0141611231,0x1ba013d601330,0x1b3013d60122f,0x1ab01385f122e,0x1a701385f122d,0x1a001325e122c,0x19b01325e122b,0x19901325e112b,0x191012d5d112a,0x18d012d5d1129,0x18a01285c1129,0x18601285c1128,0x18201285c1127]
  | 5 => #[0x17e01235b1127,0x17a01235b1126,0x172011d5a1125,0x170011d5a1025,0x16c011d5a1024,0x1680118591024,0x1640118591023,0x15c0112581022,0x1580112581021,0x154010c571021,0x14e010c570f20,0x150010c571020,0x148010656101f,0x1420106560f1e,0x13e0100550f1e,0x13a0100550f1d,0x13600fa540f1d,0x13200fa540f1c,0x12e00fa540f1b,0x12a00f4530f1b,0x12600f4530f1a,0x11d00ed520f19,0x11b00ed520e19,0x11800ed520e18,0x11300e7510e18,0x10a00e0500e17,0x10600e0500e16,0xfd00d94f0e15,0xf400d14e0e14,0xf000d14e0e13,0xe700ca4d0e12,0xdc00c24c0d11,0xd200b94b0d10,0xce00b94b0d0f,0xc800b14a0d0f,0xc400b14a0d0e,0xb900a8490d0d,0xb600a8490d0c,0xae009e480c0c,0xab009e480d0b,0x9f0095470d0a,0x9e0094470c0a,0x92008a460c09,0x8f0089460c08,0x85007f450c08,0x82007d450c07,0x730070440c06,0x640061430c05,0x610061430c04,0x510050420b04,0x4f004f420b03,0x380038410b02,0x380038410b01,0x400b00,0x3f0b00,0x3e0b01,0x3d0b01,0x3d0b02,0x3d0a03,0x3c0a03,0x3b0a04,0x3b0a05,0x3a0a06,0x390a07]
  | 6 => #[0x390a08,0x390908,0x380a09,0x380a0a,0x37090a,0x37090b,0x36090c,0x35090d,0x34090e,0x34090f,0x330910,0x330810,0x330811,0x320812,0x320813,0x310814,0x300815,0x300715,0x300816,0x2f0817,0x2f0717,0x2f0718,0x2e0719,0x2d071a,0x2d071b,0x2c071c,0x2c061d,0x2c061e,0x2b061e,0x2b061f,0x2b0620,0x2a0621,0x2a0622,0x290623,0x290624,0x290524,0x290525,0x280526,0x280527,0x280528,0x280428,0x280429,0x270429,0x27042a,0x27042b,0x27042c,0x27042d,0x27042e,0x27032e,0x27032f,0x26032f,0x260330,0x270330,0x270331,0x260331,0x270232,0x270332,0x270333,0x270233,0x270234,0x270235,0x270236,0x280136,0x280137]
  | 7 => #[0x280138,0x290139,0x290039,0x29013a,0x29003a,0x2a003a,0x2a003b,0x2b003b,0x2b003c,0x2c003c,0x2c003d,0x2d003d,0x2e003d,0x2e003e,0x2f003e,0x30003e,0x30003f,0x31003f,0x32003f,0x33003f,0x34003f,0x35003f,0x36003f,0x37003f,0x38003f,0x39003f,0x39003e,0x3a003e,0x3b003e,0x3c003e,0x3c003d,0x3d003d,0x3e003d,0x3e003c,0x3f003c,0x40003c,0x40003b,0x38003841003b,0x4f004f42003a,0x61006143003a,0x610061430039,0x700070440039,0x700070440038,0x7d007d450037,0xae007d450137,0xae007d450136,0x890089460036,0xaf0089460136,0xaf0089460135,0xaf0094470134,0xaf0094470133,0xaf009e480133,0xe8009e480233,0xe7009e480232,0xe800a8490231,0xe700a8490230,0xe600a849022f,0xe900b14a022f,0x10400b14a032f,0x10200b14a032e,0xe800b14a022e,0x10000b14a032d,0xfe00b14a032c,0x10000b94b032b]
  | 8 => #[0xfe00b94b032a,0x10a00b94b0429,0x10700b94b0428,0x10500b94b0427,0x10200b94b0426,0xff00b94b0425,0xfc00b94b0424,0xf900b94b0423,0x10200b94b0523,0xfe00b94b0522,0xfb00b94b0521,0xf800b94b0520,0xf500b94b051f,0xf700b94b061e,0xf300b94b061d,0xf000b94b061c,0xec00b94b061b,0xe300b14a061a,0xe000b14a0619,0xdc00b14a0618,0xd900b14a0617,0xdc00b14a0717,0xd300a8490716,0xcf00a8490715,0xcb00a8490714,0xc1009e480713,0xbd009e480712,0xbc009e480811,0xb10094470810,0xab009447070f,0xad009447080f,0xa9009447080e,0xa1008946080e,0x9e008946080d,0x9a008946080c,0x8d007d45080b,0x8a007d45080a,0x8b007d45090a,0x7d0072440909,0x790070440908,0x760070440907,0x6a0063430907,0x660061430906,0x630061430905,0x51004f420904,0x4f004f420a03,0x3b003a410a03,0x380038410902,0x380038410a01,0xb000b400a01,0x400a00,0x3f0a00,0x3e0a01,0x3d0a02,0x3d0b03,0x3c0b04,0x3b0b05,0x3b0b06,0x3a0b07,0x390b08,0x380b09,0x380b0a,0x370c0a,0x370c0b]
  | 9 => #[0x360c0c,0x360c0d,0x350c0e,0x340c0f,0x340c10,0x330d11,0x320d11,0x320c12,0x310d12,0x310d13,0x300d14,0x300d15,0x2f0d15,0x2f0d16,0x2e0d17,0x2d0e17,0x2d0e18,0x2c0e19,0x2c0e1a,0x2b0e1a,0x2b0e1b,0x2a0e1c,0x290e1c,0x290e1d,0x280e1e,0x280e1f,0x270f1f,0x270f20,0x260f20,0x260f21,0x250f21,0x250f22,0x250f23,0x240f23,0x240f24,0x231024,0x231025,0x220f25,0x221026,0x211027,0x211028,0x201028,0x201029,0x1f102a,0x1f112a,0x1f112b,0x1e112b,0x1e112c,0x1d112c,0x1d112d,0x1c112e,0x1c112f,0x1b112f,0x1b1230,0x1a1230,0x1900041a1231,0x191231,0x28000a191232,0x4b001d191233,0x33000f181233,0x5f002b181334,0x4d001f171334,0x3c0014171234,0x65002f171335]
  | 10 => #[0x6b0032161336,0x7e0040161337,0x710036151337,0x7c003f151437,0x8d004b151438,0x820042141438,0x92004e141439,0x870046131439,0x98005113143a,0xa7005b13143b,0x9d005412143b,0xa6005c12153b,0xb4006612153c,0xab005f11153c,0xb9006911153d,0xc1007011163d,0xce007911163e,0xe8008e12173f,0xe1008911173f,0xe2008712163f,0xef009313173f,0xf5009a13183f,0xfb009f14183f,0x10200a415183f,0x10700ab15193f,0x10d00b016193f,0x10300a916193e,0x10900ae17193e,0x10e00b218193e,0x10400ac18193d,0x10f00b7191a3d,0x11500bc1a1a3d,0x10b00b51a1a3c,0x11100ba1b1a3c,0x10c00b81c1a3b,0x11700c31d1b3b,0x10d00bc1d1b3a,0x11200c11e1b3a,0x10e00bf1f1b39,0x11400c4201b39,0x10a00be201b38,0x11000c3211b38,0x10600bc211b37,0x11000c6221c37,0x10c00c5231c36,0x11200ca241c36,0x10800c3241c35,0x10e00c8251c35,0x10500c2251c34,0x10a00c7261c34,0x10100c0261c33,0x10a00ca271d33,0x10100c3271d32,0xfd00c2281d31,0x10300c7291d31,0xfa00c1291d30,0x10000c62a1d30,0xf700bf2a1d2f,0xfd00c52b1d2f,0xf300be2b1d2e,0xfd00c82c1e2e,0xf300c12c1e2d,0xf900c62d1e2d,0xf000c02d1e2c]
  | 11 => #[0xf600c52e1e2c,0xed00bf2e1e2b,0xea00be2f1e2a,0xe800bd301e29,0xde00b6301e28,0xe800bf311f28,0xde00b8311f27,0xdc00b7321f26,0xd300b0321f25,0xda00b6331f25,0xd000af331f24,0xd800b6341f24,0xce00af341f23,0xcc00ae351f22,0xc300a7351f21,0xc500a9352021,0xc400a9362020,0xba00a136201f,0xc200a937201f,0xb900a137201e,0xaf009937201d,0xaf009a38201c,0xae009a39201b,0xa5009239201a,0xa6009439211a,0xa600953a2119,0x9c008d3a2118,0x9300843a2117,0x9c008e3b2117,0x9300863b2116,0x8a007d3b2115,0x8b007f3c2114,0x8100773c2113,0x77006e3c2112,0x7a00723d2211,0x7100693d2210,0x6600603d220f,0x6a00643e220e,0x61005b3e220d,0x5600523e220c,0x4b00473e220b,0x3f003b3e220a,0x3f003c3e230a,0x4900463f2309,0x3e003c3f2308,0x3200303f2307,0x2400223f2306,0xd000c3f2305,0x3f2304,0x3f2303,0x3f2302,0x3f2403,0x3f2404,0xf000e3f2505,0x2500233f2506,0x3300313f2407,0x3e2507,0x21001f3e2508,0x3300303e2509,0x41003e3e250a,0x4d00493e250b,0x5800543e250c,0x4600413d250c,0x52004e3d250d]
  | 12 => #[0x5e00593d250e,0x6900633d250f,0x5b00553c260f,0x6700603c2610,0x72006a3c2611,0x7c00743c2612,0x7000673b2612,0x7b00723b2613,0x85007b3b2614,0x85007a3a2615,0x8f00833a2616,0x8f0082392617,0x900084392717,0x9b008d392718,0xa50096392719,0x9b008d382719,0xa6009638271a,0xa7009637271b,0xb1009f37271c,0xb2009f36271d,0xbc00a836271e,0xbe00a935271f,0xc000ab35281f,0xca00b3352820,0xca00b2342721,0xcc00b4342821,0xd600bc342822,0xce00b5332822,0xd800be332823,0xd100b7322823,0xdb00bf322824,0xe500c7322825,0xde00c1312825,0xe100c2302826,0xeb00ca302827,0xe400c42f2827,0xf000cf2f2928,0xf300d12e2929,0xf700d32d292a,0x10100db2d292b,0xfb00d52c292b,0x10500dd2c292c,0xff00d72b292c,0x10800df2b292d,0x10300d92a292d,0x10c00e12a292e,0x10f00e42a2a2e,0x11300e6292a2f,0x11000e429292f,0x10d00e1282a2f,0x11700e9282a30,0x11b00eb272a31,0x12000ee262a32,0x12400f1252a33,0x11f00ec242a33,0x12900f3242a34,0x12300ee232a34,0x12600f2232b34,0x13000f9232b35,0x12b00f4222b35,0x13500fc222b36,0x12f00f7212b36,0x13a00ff212b37,0x13400fa202b37]
  | 13 => #[0x13900fd1f2b38,0x13400f81e2b38,0x13f01001e2b39,0x13900fb1d2b39,0x14401031d2b3a,0x14101021c2c3a,0x14701051b2c3b,0x14201011a2c3b,0x14c01081a2c3c,0x1470104192c3c,0x1420100182c3c,0x14d0107182c3d,0x1480103172c3d,0x14b0107172d3d,0x151010a162d3e,0x14c0106152d3e,0x1470101142d3e,0x1520109142d3f,0x14d0105132d3f,0x1500109132e3f,0x14b0104122e3f,0x1460100112e3f,0x1490104112f3f,0x13900f7102f3e,0x13e00fb112f3e,0x12d00ee102f3d,0x13200f2112f3d,0x13500f611303d,0x12a00ed11303c,0x12f00f212303c,0x12300e912303b,0x12900ee13303b,0x11d00e513303a,0x11700e0143039,0x10e00da143138,0x11100dc153038,0x10700d6153137,0x10100d1163136,0xf500c7163135,0xfb00cd173135,0xee00c2173134,0xf500c8183134,0xe800be183133,0xe200b9193132,0xd700b1193231,0xde00b71a3231,0xd100ac1a3230,0xd800b31b3230,0xca00a71b322f,0xc400a21c322e,0xb600951c322d,0xbe009d1d322d,0xaf00901d322c,0xb800991e322c,0xa9008b1e322b,0xa200861f322a,0x94007a1f3329,0x9f0084203329,0x8b0072203228,0x8e0075203328,0x87006f213327,0x80006a223326,0x7a0064233325,0x73005e243324]
  | 14 => #[0x5d004a243323,0x550043253322,0x4d003c263321,0x450035273320,0x19001027331f,0x3c002d28331f,0x1c001328341e,0x37002a29341e,0x11000b29331d,0x15000e2a341c,0x11000b2b341b,0xd00092b341a,0xd00092c341a,0x900062c3419,0x900062d3419,0x500032d3418,0x2e3417,0x2f3416,0x303415,0x303414,0x313414,0x323413,0x323412,0x323512,0x333511,0x343410,0x343510,0x34350f,0x35350e,0x36350d,0x36350c,0x37350c,0x37350b,0x38350a,0x393509,0x393508,0x3a3508,0x3a3507,0x3b3506,0x3b3505,0x3c3505,0x3c3504,0x3d3503,0x3d3602,0x3e3601,0x3a003a413602,0x570057423604,0x5e005d423605,0x71006f433606,0x770075433607,0x870086443608,0x8e008b443609,0x94009144360a,0x9d009a45360a,0xa300a045360b,0xa900a645360c,0xa900a645370c,0xb700b346370d,0xbe00b946370e,0xc400bf46370f,0xd100cb473710,0xd800d1473711,0xde00d7473712,0xe400dd483712]
  | 15 => #[0xea00e2483713,0xf100e8483714,0xf700ee483715,0x10300f9493716,0x10a00fe493717,0x1100104493718,0x117010a493719,0x11e010f49371a,0x12901194a371b,0x12f011f4a371c,0x13701254a381d,0x13d012a4a371e,0x13e012b4a381e,0x14401314a381f,0x14b01364a3820,0x152013c4a3821,0x15901414a3822,0x16001474a3823,0x166014c4a3824,0x16d01514a3825,0x17401574a3826,0x17b015c4a3827,0x18201614a3828,0x18901674a3829,0x1860163493829,0x18d016949382a,0x194016e49382b,0x19c017549392c,0x1a3017a49392d,0x19f017548382d,0x1a0017748392d,0x1a7017c48392e,0x1ae018148392f,0x1ab017e47392f,0x1b30184473930,0x1ba0189473931,0x1c1018e473932,0x1be018b463932,0x1c50190463933,0x1ca0192453934,0x1d10197453935,0x1ce0195443935,0x1d60199443936,0x1d30197433936,0x1da019c433937,0x1d70199423937,0x1df019e423938,0x1dc019c413938,0x1e501a3413a39,0x1e1019e403939,0x1ea01a5403a3a,0x1e701a33f3a3a,0x1ef01a83f3a3b,0x1eb01a53e3a3b,0x1e801a23d3a3b,0x1f001a73d3a3c,0x1ed01a43c3a3c,0x1f201a73b3a3d,0x1ee01a43a3a3d,0x1f601a93a3a3e,0x1f301a6393a3e,0x1f001a3383a3e,0x1ed01a1373a3e,0x1f501a6373a3f]
  | 16 => #[0x1f201a3363a3f,0x1ef01a0353a3f,0x1eb019e343a3f,0x1e8019b333a3f,0x1ea019e333b3f,0x1e7019b323b3f,0x1e50198323a3f,0x1e30198313b3f,0x1e00195303b3f,0x1dd01922f3b3f,0x1d9018f2e3b3f,0x1cd01862d3b3e,0x1ca01832c3b3e,0x1bd017a2b3b3d,0x1ba01772a3b3d,0x1ad016d293b3c,0x1a00163283b3b,0x1930159273b3a,0x18a0152273b39,0x185014e263b39,0x17c0147263b38,0x1720140263b37,0x1640134253b36,0x1660136253c36,0x15b012c253b35,0x15c012f253c35,0x1520127253c34,0x1510125253b34,0x148011f253c33,0x13e0116253c32,0x134010e253c31,0x1290105253c30,0x11f00fc253c2f,0x11400f3253c2e,0x10900e9253c2d,0xfe00e0253c2c,0x10400e6263c2c,0xf800dc263c2b,0xed00d2263c2a,0xe100c7263c29,0xd500bc263c28,0xdc00c3273c28,0xcf00b8273c27,0xc300ac273c26,0xbd00a8283c25,0xb0009c283c24,0xa2008f283c23,0xab0098293c23,0x9c008a293c22,0x8d007c293c21,0x8700782a3c20,0x7600672a3c1f,0x7000622b3c1e,0x5c004f2b3c1d,0x56004a2c3c1c,0x4600312c3c1b,0x42002f2d3c1a,0x3e002c2d3c19,0x3a00292e3c18,0x3600262f3c17,0x3100232f3c16,0x2d0020303c15,0x28001c313c14,0x230018313c13]
  | 17 => #[0x1d0015323c12,0x170010323c11,0x11000c333c10,0xa0007333c0f,0xa0007343c0f,0x30002343c0e,0x353c0d,0x363c0c,0x363c0b,0x373c0b,0x373c0a,0x383c09,0x383c08,0x393c07,0x3a3c07,0x3a3c06,0x3a3c05,0x3b3c05,0x3c3c04,0x3c3c03,0x3d3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x660065433c04,0x6b006b433c05,0x770076443c05,0x7c007b443c06,0x860085453c06,0x8c008b453c07,0x9a0099463c08,0xa0009e463c09,0xae00ab473c0a,0xbb00b8483c0b,0xc000bd483c0c,0xcd00c9493c0d,0xd900d54a3c0e,0xdf00da4a3c0f,0xe500e04b3c0f,0xf000ea4c3c10,0xf600f04c3c11,0x10100fa4d3c12,0x10700ff4d3c13,0x10c01044e3c13,0x11201094e3c14,0x11c01134f3c15,0x127011d503c16,0x1310126513c17,0x137012b513c18,0x1410134523c19,0x1470139523c1a,0x14b013d533c1a,0x1510142533c1b,0x1550146543c1b,0x15b014b543c1c,0x1650154553c1d,0x16b0158553c1e,0x1750161563c1f,0x17f0169573c20]
  | 18 => #[0x185016e573c21,0x18e0176583c22,0x194017b583c23,0x198017e593c23,0x19e0182593c24,0x1a7018a5a3c25,0x1ad018f5a3c26,0x1b701965b3c27,0x1bd019b5b3c28,0x1c0019d5c3c28,0x1c601a25c3c29,0x1d001a95d3c2a,0x1d601ad5d3c2b,0x1df01b45e3c2c,0x1e501b85e3c2d,0x1ec01bc5e3c2e,0x1ef01bf5f3c2e,0x1f501c35f3c2f,0x1fb01c75f3c30,0x1fe01c9603c30,0x20501cd603c31,0x20b01d1603c32,0x21401d7613c33,0x21b01db613c34,0x22101df613c35,0x22801e2613c36,0x22e01e6613c37,0x22d01e3613b37,0x23501e9613c38,0x23401e7613b38,0x23c01ed613c39,0x23a01ea613b39,0x24101ed613b3a,0x24801f0613b3b,0x24e01f3613b3c,0x24c01f2603b3c,0x25301f5603b3d,0x25701f65f3b3e,0x25501f45e3b3e,0x25c01f75e3b3f,0x25901f65d3b3f,0x25701f45c3b3f,0x25501f35b3b3f,0x25301f15a3b3f,0x25001ef593b3f,0x24e01ee583b3f,0x24c01eb583a3f,0x24c01ec573b3f,0x24301e6573a3e,0x24101e4563a3e,0x23e01e2553a3e,0x23c01e0543a3e,0x23501dd543a3d,0x23201db533a3d,0x23001d9523a3d,0x22901d5523a3c,0x22601d3513a3c,0x22401d1503a3c,0x21a01cc4f3a3b,0x21701c94e3a3b,0x21001c54e3a3a,0x20e01c34d3a3a,0x20401bd4c3a39,0x1fa01b64b3a38]
  | 19 => #[0x1f701b44a3a38,0x1f001af4a3a37,0x1ed01ad493a37,0x1e401a6493936,0x1e601a8493a36,0x1da019f483935,0x1d7019c473935,0x1d00197473934,0x1cd0195463934,0x1bb0188453932,0x1b00180443931,0x1a9017b443930,0x1a60178433930,0x19e017243392f,0x193016a42392e,0x18c016442392d,0x188016141392d,0x181015b41392c,0x176015240392b,0x16e014c40392a,0x1660146403929,0x16201423f3929,0x16101403f3829,0x15a013c3f3928,0x15201363f3927,0x14d01303e3827,0x14501293e3826,0x13d01233e3825,0x135011d3e3824,0x13001183d3824,0x12801113d3823,0x120010a3d3822,0x11801033d3821,0x10a00f73c3820,0x10200f03c381f,0xf900e83c381e,0xf100e13c381d,0xe800d93c381c,0xdf00d23c381b,0xd900cb3b381b,0xd000c33b381a,0xc600bb3b3819,0xbc00b13b3718,0xbd00b23b3818,0xb300a93b3817,0xa900a03b3716,0x9f00963b3715,0x95008d3b3714,0x8a00833b3713,0x7f00783b3712,0x73006d3b3711,0x6700623b3710,0x6900643c370f,0x5c00583c370e,0x4e004a3c370d,0x3e003b3c370c,0x2a00273c370b,0x3c370a,0x3c3709,0x3d3708,0x3d3707,0x3d3706,0x3d3606,0x3d3605]
  | 20 => #[0x3e3604,0x3e3603,0x3e3602,0x3f3601,0xa3009f45350b,0xb700b346350d,0xca00c547350f,0xd700d1483510,0xdd00d6483511,0xe900e1493512,0xfb00f24a3514,0x10c01014b3516,0x10c01014b3416,0x117010b4c3517,0x11d01114c3518,0x13201234e341a,0x14301314f341c,0x14d013a50341d,0x157014251341e,0x15d014751341f,0x167014f523420,0x1710158533421,0x17a0160543422,0x17a015e543322,0x18a016c553424,0x18d016e563324,0x1930172563325,0x19c0179573326,0x1a50180583327,0x1b8018e5a3329,0x1be01925a332a,0x1c701985b332b,0x1d0019f5c332c,0x1d801a35d322d,0x1d901a55d332d,0x1e201ab5e332e,0x1e101a85e322e,0x1ea01ae5f322f,0x1f301b3603230,0x1fb01b9613231,0x20401be623232,0x21601c7643234,0x21d01c8653135,0x22501cc663136,0x24d01db6a313b,0x26401d36c2e3f,0x25a01cc6b2d3e,0x25201cb6a2d3d,0x24a01c9692d3c,0x24001c2682c3b,0x23801bf672c3a,0x22d01bc652c39,0x22501b9642c38,0x21a01b2632b37,0x21501b0632b36,0x21201af622b36,0x20a01ab612b35,0x20101a8602b34,0x1fb01a6602b33,0x1f801a45f2b33,0x1f001a05e2b32,0x1e7019c5d2b31,0x1dd01945c2a30,0x1d4018f5b2a2f]
  | 21 => #[0x1ce018c5b2a2e,0x1cb018a5a2a2e,0x1c501875a2a2d,0x1bd0182592a2c,0x1b4017c582a2b,0x1b2017a58292b,0x1ab0176572a2a,0x1a0016e562929,0x1970168552928,0x18e0161542927,0x188015e542926,0x184015b532926,0x17f0157532925,0x1750150522924,0x16c0149512923,0x1650143512822,0x15b013c502821,0x15101344f2820,0x147012c4e281f,0x13701204d281d,0x131011b4d281c,0x12701134c281b,0x12601114c271b,0x11c010a4b281a,0x11100ff4a2719,0x10b00fa4a2718,0x10000f1492717,0xfa00ec492716,0xee00e2482715,0xdc00d2472713,0xca00c1462711,0xc900c1462611,0xa800a244260e,0xa2009d44260d,0x8d008943260b,0x750072422509,0x6e006c422508,0x530052412506,0x3e2407,0x44003f3d230c,0x51004c3d230d,0x5c00573d230e,0x6700613d230f,0x72006a3d2310,0x84007b3d2212,0x8d00833d2213,0x96008b3d2214,0x9f00923d2215,0xa7009a3d2216,0xb000a13d2217,0xb800a83d2218,0xb700a63d2118,0xc600b53e2119,0xce00bb3e211a,0xd600c13e211b,0xdd00c73e211c,0xe500cd3e211d,0xf200d93f211e,0xfa00de3f211f,0xff00e23f2020,0x10c00ec402021,0x11300f1402022,0x11a00f6402023,0x12600ff412024]
  | 22 => #[0x12c0103412025,0x1330108412026,0x137010c422026,0x1360109421f26,0x13c010d421f27,0x1430111421f28,0x1470114431f28,0x14e0118431f29,0x154011c431f2a,0x158011f441f2a,0x15f0123441f2b,0x1690129451f2c,0x16d0128451e2d,0x177012e461e2e,0x1810133471e2f,0x1870136471e30,0x18b0138481e30,0x191013b481e31,0x194013d491e31,0x19a013f491e32,0x198013a491d32,0x1a1013e4a1d33,0x1aa01414b1d34,0x1b001434b1d35,0x1b301444c1d35,0x1b901464c1d36,0x1bc01474d1d36,0x1bd01424e1c36,0x1c301434e1c37,0x1c601444f1c37,0x1cb01454f1c38,0x1ce0146501c38,0x1d40147501c39,0x1d70147511c39,0x1df0149521c3a,0x1dc0141521b3a,0x1e50142531b3b,0x1e70142541b3b,0x1ef0143551b3c,0x1f20143561b3c,0x1f70143561b3d,0x1fa0144571b3d,0x1f7013b571a3d,0x1f9013b581a3d,0x203013b5a1a3e,0x206013b5b1a3e,0x20201325b193e,0x20c01325d193f,0x20f01325e193f,0x210013d60183f,0x212014161183f,0x20e014161173f,0x210014662173f,0x20c014662173e,0x20e014b63173e,0x20a014b63163e,0x20a014b63173d,0x206014b63163d,0x201014b63163c,0x204015064163c,0x1fc015064153b,0x1f7015064153a,0x1f30150641539,0x1ee0150641538]
  | 23 => #[0x1eb0150641438,0x1e60150641437,0x1e0014b631436,0x1db014b631435,0x1d7014b631434,0x1d3014b631334,0x1cc0146621333,0x1c80146621332,0x1bd0141611330,0x1ae013d60122e,0x1a301385f122c,0x19501325e112a,0x3c0a04,0x3a0a07,0x35090e,0x340910,0x340810,0x330812,0x320814,0x310815,0x310715,0x300817,0x2f0719,0x2e071a,0x2e071b,0x2d071c,0x2d061d,0x2c061f,0x2b0621,0x2b0622,0x2a0623,0x2a0624,0x2a0524,0x2a0525,0x290526,0x290527,0x290528,0x290428,0x290429,0x29042a,0x28042b,0x28042c,0x28042d,0x28042e,0x28032e,0x28032f,0x280330,0x280331,0x280232,0x280332,0x280333,0x280233,0x290233,0x290234,0x290235,0x290236,0x2a0136,0x2a0137,0x2a0138,0x2b0138,0x2b0139,0x2b0039,0x2b013a,0x2b003a]
  | 24 => #[0x2c003a,0x2c003b,0x2d003b,0x2d003c,0x2e003c,0x2f003d,0x30003d,0x31003e,0x32003e,0x33003e,0x3a003f,0x3b003f,0x3c003f,0x3d003e,0x3e003e,0x3f003d,0x40003d,0x38003841003c,0x4f004f42003c,0x61006143003b,0x70007044003b,0x70007044003a,0x7d007d45003a,0x7d007d450039,0x890089460039,0x890089460038,0x940094470038,0x940094470037,0xaf0094470137,0xaf009e480136,0x9e009e480036,0xaf009e480135,0xb000a8490135,0xb000a8490134,0xb100b14a0133,0xec00b14a0233,0xeb00b14a0232,0xed00b94b0231,0xec00b94b0230,0xeb00b94b022f,0x10800b94b032f,0x10900c24c032e,0xec00c24c022e,0x10700c24c032d,0x10500c24c032c,0x10400c24c032b,0x10200c24c032a,0x11200ca4d0429,0x10f00ca4d0428,0x10d00ca4d0427,0x10a00ca4d0426,0x10800ca4d0425,0x10500ca4d0424,0x10200ca4d0423,0x10b00ca4d0523,0x10800ca4d0522,0x10000c24c0521,0xfd00c24c0520,0xfa00c24c051f,0xfc00c24c061e,0xf800c24c061d,0xf500c24c061c,0xe900b94b061a,0xe600b94b0619]
  | 25 => #[0xe200b94b0618,0xd900b14a0716,0xd500b14a0715,0xc800a8490713,0xc400a8490712,0xb8009e480810,0xb3009e48070f,0x96008946080b,0x87007d450909,0x3e0a00,0x3b0b04,0x350c0d,0x330c0f,0x330c10,0x310c12,0x2d0d17,0x2a0e1b,0x270e1f,0xc2006f12153d,0xc9007712163d,0xd6007f12163e,0xe8008c13163f,0xf5009814173f,0x10800a916183f,0x11300b417193f,0x11400b719193e,0x11a00bb1a193e,0x11000b51a193d,0x11a00c01b1a3d,0x11600be1c1a3c,0x11c00c31d1a3c,0x11200bd1d1a3b,0x11800c11e1a3b,0x12200cc1f1b3b,0x11800c61f1b3a,0x11d00ca201b3a,0x11900c9211b39,0x11f00cd221b39,0x11600c7221b38,0x11b00cc231b38,0x11200c6231b37,0x11600cb231c37,0x11b00d0241c37,0x11700ce251c36,0x11400cd261c35,0x11000cc271c34,0x11600d0281c34,0x10d00ca281c33,0x11000cf281d33,0x11600d4291d33,0x10d00ce291d32,0x10900cc2a1d31,0x10f00d12b1d31,0x10600cb2b1d30,0x10300ca2c1d2f,0x10900cf2d1d2f,0x10000c92d1d2e,0x10800d22e1e2e,0xff00cc2e1e2d,0xfd00cb2f1e2c,0xfa00ca301e2b,0xf100c3301e2a,0xf700c9311e2a,0xee00c3311e29]
  | 26 => #[0xf400c8321e29,0xec00c2321e28,0xee00c5321f28,0xec00c4331f27,0xe300bd331f26,0xe900c4341f26,0xe000bd341f25,0xde00bc351f24,0xd600b5351f23,0xdc00bc361f23,0xd400b5361f22,0xcb00ae361f21,0xd400b7372021,0xcb00b0372020,0xca00b038201f,0xc100a938201e,0xc000a939201d,0xb700a239201c,0xbf00a93a201c,0xb600a23a201b,0xad009b3a201a,0xaf009d3a211a,0xae009d3b2119,0xa600963b2118,0xa600973c2117,0x9d008f3c2116,0x9400873c2115,0x9500893d2114,0x8c00823d2113,0x8300793d2112,0x86007e3e2211,0x7d00753e2210,0x74006d3e220f,0x6600613f220c,0x5c00583f220b,0x53004f3f220a,0x5300503f230a,0x240024402303,0x1a0019402302,0x1a001a402402,0x402400,0x3e2506,0x2300213d250a,0x3700333d250b,0x4d00483c250e,0x5a00543c250f,0x5700513b2610,0x64005d3b2611,0x6e00653a2613,0x7a00703a2614,0x79006e392615,0x840078392616,0x860079382717,0x910083382718,0x910083372719,0x9c008d37271a,0x9d008d36271b,0xa8009636271c,0xaa009735271d,0xb400a035271e,0xac009834271e,0xb600a134271f,0xb800a334281f,0xba00a4332820]
  | 27 => #[0xc300ab332721,0xc400ad332821,0xc700ae322822,0xca00b0312823,0xd400b8312824,0xd700ba302825,0xd000b32f2825,0xda00bc2f2826,0xdd00be2e2827,0xea00c92e2928,0xe300c22d2928,0xed00cb2d2929,0xe700c42c2929,0xf100cd2c292a,0xf500cf2b292b,0xee00c92a292b,0xf800d12a292c,0xfc00d429292d,0x10100d628292e,0x10300d9282a2e,0x10700dc272a2f,0x10500d927292f,0x10c00de262a30,0x11600e6262a31,0x11000e1252a31,0x11500e4242a32,0x11900e7232a33,0x11e00e9222a34,0x11b00e8212b34,0x12500ef212b35,0x12000eb202b35,0x12a00f2202b36,0x12500ee1f2b36,0x12f00f51f2b37,0x12a00f11e2b37,0x12f00f41d2b38,0x13400f71c2b39,0x12f00f21b2b39,0x13a00fa1b2b3a,0x13c00fe1b2c3a,0x13700f91a2c3a,0x13d00fc192c3b,0x13d00fb172c3c,0x14300fe162c3d,0x1460102162d3d,0x14100fe152d3d,0x14200fd132d3e,0x1480100122d3f,0x14100fb102e3f,0x14400ff102f3f,0x98007f213328,0x92007a223327,0x6c0059253323,0x650053263322,0x5f004d273321,0x29001c2a331d,0x2300182b341c,0x500032e3418,0x2f3417,0x333512,0x35350f,0x38350b,0x39350a,0xb000ac45370d]
  | 28 => #[0xcb00c5463710,0xd100cb463711,0xe500dd473713,0xeb00e3473714,0xfe00f4483716,0x10500f9483717,0x10b00ff483718,0x1120105483719,0x119010b48371a,0x120011148371b,0x124011549371b,0x12b011b49371c,0x133012149381d,0x139012649371e,0x139012749381e,0x140012d49381f,0x1470132493820,0x14e0138493821,0x155013d493822,0x15c0143493823,0x1630148493824,0x15f0145483824,0x166014a483825,0x16d0150483826,0x1740155483827,0x17b015b483828,0x1820160483829,0x189016548382a,0x18d016847382b,0x195016f47392c,0x19d017447392d,0x198016f46382d,0x199017146392d,0x1a1017646392e,0x1a8017b46392f,0x1ac017e453930,0x1b40183453931,0x1b80185443932,0x1bf018a443933,0x1bc0188433933,0x1c4018d433934,0x1c8018f423935,0x1cd0192413936,0x1d40197413937,0x1d10194403937,0x1d90199403938,0x1d601963f3938,0x1df019e3f3a39,0x1dc019b3e3a39,0x1da01983e3939,0x1e401a03e3a3a,0x1e0019d3d3a3a,0x1dd019a3c3a3a,0x1e5019f3c3a3b,0x1e2019c3b3a3b,0x1ea01a23b3a3c,0x1e6019f3a3a3c,0x1e3019c393a3c,0x1eb01a1393a3d,0x1e8019e383a3d,0x1e5019c373a3d,0x1ea019e363a3e,0x1e6019b353a3e,0x1e30198343a3e]
  | 29 => #[0x1e10195313a3f,0x1de0192303a3f,0x1db01902f3a3f,0x1d6018c2d3b3f,0x1d201892c3b3f,0x1cf01862b3b3f,0x1c601802b3b3e,0x1c3017d2a3b3e,0x1bf017a293b3e,0x1b60174293b3d,0x1b20170283b3d,0x1af016d273b3d,0x1a50167273b3c,0x1a20163263b3c,0x198015c263b3b,0x1940159253b3b,0x18b0152253b3a,0x181014b253b39,0x17d0147243b39,0x174013f243b38,0x16a0138243b37,0x1600130243b36,0x1620132243c36,0x15d012e233c36,0x1510124233b35,0x1530126233c35,0x149011e233c34,0x147011c233b34,0x13f0115233c33,0x134010d233c32,0x12a0104233c31,0x11f00fb233c30,0x1240100243c30,0x11900f7243c2f,0x10e00ed243c2e,0x10300e4243c2d,0xf800da243c2c,0xec00cf243c2b,0xf200d6253c2b,0xe600cb253c2a,0xda00c0253c29,0xcd00b5253c28,0xc800b1263c27,0xbb00a5263c26,0xb500a0273c25,0xa70093273c24,0x980085273c23,0x920081283c22,0x7c006c293c20,0x68005a293c1f,0x6200542a3c1e,0x4d003d2a3c1d,0x4900362b3c1c,0x42002f2c3c1a,0x3a00292d3c18,0x3600262e3c17,0x2d00202f3c15,0x28001c303c14,0x1d0015313c12,0x11000c323c10,0x343c0d,0xa800a6473c09,0x13d0130513c19,0x1610150543c1d]
  | 30 => #[0x171015d553c1f,0x17b0166563c20,0x18b0173573c22,0x1a40187593c25,0x1b401935a3c27,0x1c3019f5b3c29,0x1cd01a65c3c2a,0x1d301ab5c3c2b,0x1dc01b15d3c2c,0x1e301b65d3c2d,0x1f201c15e3c2f,0x1f901c55e3c30,0x20201cb5f3c31,0x20801cf5f3c32,0x20f01d35f3c33,0x21801d9603c34,0x21f01dd603c35,0x22501e0603c36,0x22c01e4603c37,0x22b01e1603b37,0x23301e7603c38,0x23101e5603b38,0x23901eb603c39,0x23801e8603b39,0x23f01eb603b3a,0x24501ef603b3b,0x24301ed5f3b3b,0x24a01f05f3b3c,0x25001f35f3b3d,0x24e01f15e3b3d,0x24c01f05d3b3d,0x25301f35d3b3e,0x25001f15c3b3e,0x24901ea563b3f,0x24801e7563a3f,0x24701e9553b3f,0x23901df533a3e,0x23701dd523a3e,0x22d01d7513a3d,0x22b01d5503a3d,0x22101cf4f3a3c,0x21f01cd4e3a3c,0x21c01cb4d3a3c,0x21501c74d3a3b,0x21201c54c3a3b,0x20b01c14c3a3a,0x20801bf4b3a3a,0x20601bd4a3a3a,0x1fe01b84a3a39,0x1f401b2493a38,0x1f101af483a38,0x1e701a8473a37,0x1de01a1473936,0x1e001a3473a36,0x1dd01a1463a36,0x1d4019a463935,0x1c70190443934,0x1b50182433932,0x1aa017a423931,0x1a20175423930,0x19f0172413930,0x198016c41392f,0x190016741392e,0x18d016340392e]
  | 31 => #[0x185015e40392d,0x181015a3f392d,0x17901543f392c,0x171014e3f392b,0x16d014a3e392b,0x16501443e392a,0x15e013e3e3929,0x15c013c3e3829,0x15101333d3928,0x149012d3d3927,0x148012b3d3827,0x14001253d3826,0x133011a3c3825,0x12b01133c3824,0x123010c3c3823,0x11501003b3822,0x10d00f93b3821,0x10400f13b3820,0xfc00ea3b381f,0xf300e23b381e,0xea00db3b381d,0xdb00cc3a381c,0xd200c43a381b,0xc800bc3a381a,0xbf00b33a3819,0xb400a93a3718,0xb500aa3a3818,0xab00a13a3817,0xa000973a3716,0x95008d3a3715,0x8a00823a3714,0x7f00783a3713,0x73006c3a3712,0x5900553b370f,0x4a00463b370e,0x3800343b370d,0x1e001b3b370c,0x3b370b,0x3c3708,0x3d3604,0x3f3300,0x403300,0xf000f403301,0x1b001b403302,0x40003f413303,0x470046413304,0x4e004d413305,0x640063423306,0x640063423206,0x6b0069423307,0x7d007b433308,0x7c007b433208,0x830081433209,0x8a008743320a,0x93009044320a,0x99009644320b,0xa800a445320c,0xae00aa45320d,0xb500b045320e,0xbc00b746320e,0xc200bd46320f,0xcf00c9473210,0xd600cf473211,0xe200da483212]
  | 32 => #[0xe800e0483213,0xed00e4493113,0xf300ea493114,0xff00f44a3115,0x10500fa4a3116,0x11001044b3117,0x11601094b3118,0x11b010d4c3118,0x12101124c3119,0x12c011c4d311a,0x13201214d311b,0x13601254e311b,0x13c012a4e311c,0x14701334f311d,0x14c01364f301e,0x151013b50311e,0x157014050311f,0x1600147513020,0x166014b513021,0x16a014f523021,0x1700153523022,0x1730157533022,0x17a015b533023,0x1830163543024,0x18d016a553025,0x193016e553026,0x1960171563026,0x19c0175563027,0x19f0178573027,0x1a5017c573028,0x1af0183583029,0x1ae0181582f29,0x1b70187592f2a,0x1bd018b592f2b,0x1c0018d5a2f2b,0x1c601915a2f2c,0x1c901935b2f2c,0x1cf01975b2f2d,0x1d201995c2f2d,0x1d8019c5c2f2e,0x1db019f5d2f2e,0x1e101a25d2f2f,0x1e301a45e2f2f,0x1e901a75e2f30,0x1eb01a65f2e30,0x1f101a95f2e31,0x1fa01ae602e32,0x20201b2612e33,0x20801b5612e34,0x20b01b6622e34,0x21301ba632e35,0x21c01be642e36,0x22001bc642d37,0x22301bd652d37,0x22901bf652d38,0x22b01c0662d38,0x23101c2662d39,0x23301c3672d39,0x23901c4672d3a,0x23c01c5682d3a,0x24201c7682d3b,0x24801c3692c3c,0x24a01c46a2c3c,0x25001c56a2c3d]
  | 33 => #[0x25201c66b2c3d,0x25801c76b2c3e,0x25601c16b2b3e,0x25801c16c2b3e,0x25e01c26c2b3f,0x25c01bc6c2a3f,0x25a01bb6b2a3f,0x25201b46b293e,0x25401bb6b2a3e,0x25001b46a293e,0x24a01b46a293d,0x24801b369293d,0x24201b269293c,0x23e01ac68283c,0x23801ab68283b,0x23601aa67283b,0x23001aa67283a,0x22e01a966283a,0x22801a8662839,0x22401a2652739,0x22601a7652839,0x21c01a0642738,0x213019e632737,0x20b019c622736,0x205019b622735,0x2030199612735,0x1fa0196602734,0x1f90192602634,0x1f0018f5f2633,0x1e8018c5e2632,0x1df01885d2631,0x1d701855c2630,0x1ce01815b262f,0x1cd017d5b252f,0x1c7017b5b252e,0x1c401795a252e,0x1be01775a252d,0x1bb017459252d,0x1b6017259252c,0x1b3017058252c,0x1ad016d58252b,0x1aa016b57252b,0x1a4016857252a,0x19b0163562529,0x19a0160562429,0x192015d552528,0x1880155542427,0x1820152542426,0x17e014f532426,0x179014c532425,0x16f0145522424,0x16a0142522423,0x166013f512423,0x160013b512422,0x15c0138502422,0x1570134502421,0x14d012d4f2420,0x14c012b4f2320,0x14601274f231f,0x14201244e231f,0x13c01204e231e,0x138011c4d231e,0x13201184d231d,0x12d01144d231c]
  | 34 => #[0x123010c4c231b,0x11801034b231a,0x11200ff4b2319,0x10d00f94a2219,0x10700f44a2218,0xfc00eb492217,0xf600e7492216,0xeb00dd482215,0xe500d8482214,0xd900ce472213,0xd300c9472212,0xc700be462211,0xc600bd462111,0xc100b8462110,0xb400ac45210f,0xae00a745210e,0xa6009f44210e,0xa0009a44210d,0x9a009544210c,0x8b008643210b,0x84008143210a,0x7e007b432109,0x730070422009,0x6d006a422008,0x660064422007,0x60005f422006,0x520050412006,0x4b004a412005,0x440043412004,0x3e003e412003,0x240023402003,0x190019402002,0xe000e402001,0xe000e401f01,0x401f00,0x3f1f00,0x3f1f01,0x3f1f02,0x3e1f03,0x3e1f04,0x3e1f05,0x3e1e06,0x3d1e07,0x3d1e08,0x3d1e09,0x1800153d1e0a,0x2f002b3d1e0b,0x1f001b3c1e0c,0x3500303c1e0d,0x43003d3c1d0e,0x51004a3c1d0f,0x5d00553c1d10,0x68005f3c1d11,0x7200683c1d12,0x7c00713c1d13,0x8600793c1d14,0x8f00813c1d15,0x9600873c1c16,0x9f008f3c1c17,0xa800963c1c18,0xb0009c3c1c19,0xc000ab3d1c1a,0xc800b13d1c1b,0xcf00b73d1c1c]
  | 35 => #[0xd700bc3d1c1d,0xd500ba3d1b1d,0xdd00c03d1b1e,0xe400c53d1b1f,0xea00cb3e1b1f,0xf100d03e1b20,0xf900d53e1b21,0x10000da3e1b22,0x10c00e33f1b23,0x11300e83f1b24,0x11100e43f1a24,0x11800e93f1a25,0x12400f1401a26,0x12a00f5401a27,0x13500fc411a28,0x13c00ff411a29,0x1460106421a2a,0x14a010442192b,0x154010943192c,0x15b010c43192d,0x15e010f44192d,0x165011144192e,0x168011345192e,0x16e011545192f,0x1740117451930,0x1750113461830,0x17b0115461831,0x17f0117471831,0x1850118471832,0x18e011b481833,0x197011d491834,0x19d011e491835,0x1a0011f4a1835,0x19d01174a1735,0x1a201184a1736,0x1a601194b1736,0x1a9011a4c1736,0x1ae011a4c1737,0x1b7011b4d1738,0x1b301124d1638,0x1bf011c4e1739,0x1bc01124e1639,0x1bf01134f1639,0x1c401134f163a,0x1c7011350163a,0x1cc011350163b,0x1cf011351163b,0x1ce010a52153b,0x1d3010a52153c,0x1d5010a53153c,0x1dd010a54153d,0x1e0010a55153d,0x1de010656143d,0x1e3010656143e,0x1e5010c57143e,0x1e8011258143e,0x1ea011859143e,0x1ef011859143f,0x1f1011d5a143f,0x1ed011d5a133f,0x1ef01235b133f,0x1f201285c133f,0x1ed01285c123f,0x1f4012d5d133f]
  | 36 => #[0x1ef012d5d123f,0x1f201325e123f,0x1f401385f123f,0x1ef01385f113f,0x1ed013d60113e,0x1ef014161113e,0x1eb014161113d,0x1e6014161103d,0x1e2014161103c,0x1e5014662103c,0x1dc0146620f3b,0x1e1014662103b,0x1d80146620f3a,0x1d40146620f39,0x1d10146620f38,0x1cb0146620e38,0x1c80146620e37,0x1c40146620e36,0x1c10146620e35,0x1be0141610e35,0x1ba0141610e34,0x1b50141610d34,0x1b20141610d33,0x1ae0141610d32,0x1ab013d600d32,0x1a8013d600d31,0x1a3013d600c31,0x1a4013d600d30,0x19901385f0c2f,0x19601385f0c2e,0x18f01325e0c2d,0x18c01325e0c2c,0x185012d5d0c2b,0x181012d5d0b2b,0x17d012d5d0b2a,0x17601285c0b29,0x17001235b0b28,0x16c01235b0b27,0x165011d5a0b26,0x162011d5a0b25,0x15a0118590a25,0x1570118590a24,0x1500112580a23,0x14c0112580a22,0x145010c570a21,0x13a0106560920,0x13e0106560a20,0x13a0106560a1f,0x130010055091e,0x12800fa54091d,0x12000f453091c,0x11d00f453091b,0x11500ed52091a,0x11200ed520919,0x10a00e7510819,0x10700e7510818,0x10200e0500818,0xff00e0500817,0xfc00e0500816,0xf700d94f0816,0xf300d94f0815,0xeb00d14e0814,0xe900d14e0714,0xe200ca4d0813]
  | 37 => #[0xdf00ca4d0812,0xd700c24c0712,0xd400c24c0711,0xcd00b94b0711,0xca00b94b0710,0xc100b14a070f,0xbd00b14a070e,0xb300a849070d,0xa9009e48070c,0xa7009e48060c,0xa5009e48060b,0x9a009447060a,0x91008946060a,0x8e0089460609,0x8b0089460608,0x81007d450608,0x7e007d450607,0x710070440606,0x610061430605,0x610061430604,0x4f004f420504,0x4f004f420503,0x380038410502,0x380038410501,0xa000a400501,0x400500,0x3f0500,0x3f0400,0x3e0401,0x3d0401,0x3d0402,0x3c0403,0x3b0404,0x3b0405,0x3a0405,0x3a0406,0x390407,0x390408,0x380308,0x380309,0x37030a,0x37030b,0x36030c,0x35030d,0x35020d,0x34030e,0x34030f,0x330210,0x330211,0x320212,0x310213,0x310214,0x300214,0x300215,0x300115,0x2f0116,0x2f0117,0x2e0117,0x2e0118,0x2e0119,0x2d011a,0x2d001a,0x2d011b,0x2c011c]
  | 38 => #[0x2c001c,0x2c001d,0x2b001e,0x2b001f,0x2a0020,0x2a0021,0x2a0022,0x290022,0x290023,0x290024,0x290025,0x280025,0x280026,0x280027,0x270028,0x270029,0x27002a,0x27002b,0x27002c,0x27002d,0x26002d,0x26002e,0x26002f,0x260030,0x260031,0x260032,0x260033,0x270033,0x270034,0x270035,0x270036,0x280037,0x280038,0x280039,0x5c00072f013e,0x65000830013e,0x69000930013f,0x71000a31013f,0x78000b32013f,0xb2001a33023f,0xb7001b34023f,0xbc001b35023f,0xc0001c36023f,0xe1002a36033f,0xc5001c37023f,0xe5002b37033f,0xe9002b38033f,0xed002b39033f,0xea002b39033e,0xee002b3a033e,0x106003a3a043e,0x10a003a3b043e,0x10e003a3c043e,0x10b003a3c043d,0x10f003a3d043d,0x112003a3e043d,0x10f003a3e043c,0x12500483f053c,0x129004840053c,0x126004840053b,0x129004841053b,0x137005641063b,0x137005642063a,0x13b006143063a]
  | 39 => #[0x1370061430639,0x1370070440638,0x137007d450637,0x142007d450737,0x1420089460736,0x13e0089460735,0x1420094470735,0x13e0094470734,0x1470094470834,0x146009e480833,0x13e009e480733,0x142009e480832,0x13e009e480831,0x14200a8490831,0x13e00a8490830,0x13a00a849082f,0x14500b14a092f,0x14100b14a092e,0x13c00b14a092d,0x13800b14a092c,0x13800b94b092b,0x13d00b94b0a2b,0x13900b94b0a2a,0x13400b94b092a,0x13500b94b0a29,0x13000b94b0a28,0x12c00b94b0a27,0x12800b94b0a26,0x12400b94b0a25,0x12800b94b0b25,0x12300b94b0b24,0x11f00b94b0b23,0x11a00b94b0b22,0x11600b94b0b21,0x11200b94b0b20,0x10d00b94b0b1f,0x10c00b94b0c1e,0x10700b94b0c1d,0x10300b94b0c1c,0xf900b14a0c1b,0xf500b14a0c1a,0xf000b14a0c19,0xf200b14a0d19,0xee00b14a0d18,0xe200a8490c17,0xe400ae490d17,0xdf00ae490d16,0xdb00ae490d15,0xd600ad490d14,0xcc00a9480d13,0xc700a8480d12,0xc900ad480e12,0xc400ab480e11,0xb900a4470e10,0xb400a2470e0f,0xb000a0470e0e,0xa80099460e0e,0xa40096460e0d,0xa00094460e0c,0x930089450e0b,0x8e0086450e0a,0x8f0087450f0a,0x81007b440f09,0x7d0078440f08]
  | 40 => #[0x780074440f07,0x6d0069430f07,0x690066430f06,0x650062430f05,0x520051420f04,0x4f004f421003,0x3c003b411003,0x380038410f02,0x380038411001,0xc000c401001,0x401000,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3d1102,0x3d1103,0x3c1104,0x3b1104,0x3b1105,0x3b1106,0x3a1107,0x391107,0x391108,0x381109,0x37110a,0x37120a,0x37120b,0x36120c,0x35120d,0x35120e,0x34120f,0x33120f,0x331210,0x321311,0x311212,0x311312,0x301313,0x301314,0x2f1315,0x2e1316,0x2e1317,0x2d1317,0x2d1417,0x2c1418,0x2c1419,0x2b141a,0x2a141b,0x2a141c,0x29141c,0x29141d,0x28141e,0x27141f,0x27151f,0x271520,0x261520,0x261521,0x251521,0x251522,0x251523,0x241523,0x241524,0x231524,0x231525]
  | 41 => #[0x221525,0x221626,0x211627,0x211628,0x201628,0x201629,0x1f162a,0x21000a1f172b,0x1e172b,0x1500041e162c,0x1d172c,0x3600161d172d,0x3f001c1c172e,0x5a00301c172f,0x4800211b172f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x610034191831,0x760044191832,0x880052191833,0x7c0048181833,0x8d0055181834,0x82004c171834,0x990060171935,0x9f0063161936,0xae006e161937,0xa50066151937,0xb30071151938,0xaa006a141938,0xb80074141939,0xbf007b141a39,0xb60074131a39,0xc4007e131a3a,0xd10087131a3b,0xca0081121a3b,0xd7008a121a3c,0xdc0091121b3c,0xd5008a111b3c,0xe20093111b3d,0xdb008e101b3d,0xe70096101b3e,0xed009d101c3e,0xf300a2111c3e,0xff00aa111c3f,0x10a00b5121d3f,0x11000ba131d3f,0x11600bf141d3f,0x11b00c5141e3f,0x12000c9151e3f,0x11600c2151e3e,0x11b00c7161e3e,0x12500d1171f3e,0x12a00d5181f3e,0x12000ce181f3d,0x12600d3191f3d,0x11b00cc191f3c,0x12100d11a1f3c,0x12a00da1b203c,0x12000d41b203b,0x12500d81c203b,0x12b00dd1d203b,0x12100d61d203a,0x12600db1e203a]
  | 42 => #[0x11c00d41e2039,0x12200d91f2039,0x12b00e2202139,0x12100db202138,0x12600e0212138,0x11c00d9212137,0x12200de222137,0x11800d7222136,0x11e00dc232136,0x11900da242135,0x11800dc252234,0x11e00e1262234,0x11400da262233,0x11a00df272233,0x11000d8272232,0x10d00d6282231,0x11200db292231,0x10900d4292230,0x10800d62a232f,0x10d00db2b232f,0x10400d42b232e,0x10a00d92c232e,0x10100d22c232d,0x10600d82d232d,0xfd00d12d232c,0xfa00cf2e232b,0xf700ce2f232a,0xf900d12f242a,0xf600cf302429,0xec00c8302428,0xf300ce312428,0xe900c6312427,0xe700c5322426,0xdd00be322425,0xe400c4332425,0xdb00bc332424,0xd800bb342423,0xda00be342523,0xd800bd352522,0xcd00b3352421,0xce00b5352521,0xcc00b4362520,0xc300ac36251f,0xca00b437251f,0xc100ac37251e,0xb800a437251d,0xb600a338251c,0xb500a339251b,0xac009b39251a,0xad009d39261a,0xac009d3a2619,0xa300953a2618,0x99008c3a2617,0xa300953b2617,0x99008d3b2616,0x8f00843b2615,0x9000863c2614,0x86007d3c2613,0x7d00753c2712,0x7f00773d2711,0x75006e3d2710,0x6b00653d270f,0x6e00693e270e,0x64005f3e270d]
  | 43 => #[0x5a00553e270c,0x4e004b3e270b,0x42003f3e270a,0x4c00493f2809,0x41003f3f2808,0x40003e3f2708,0x3400333f2807,0x2600253f2806,0x1200113f2805,0x3f2804,0x3f2803,0x3f2802,0x3f2801,0x3f2800,0x3f2900,0x3f2901,0x3f2902,0x3f2903,0x3f2904,0x1200113f2905,0x3e2906,0x3e2907,0x2500233e2a08,0x3600343e2a09,0x4300413e290a,0x2900263d2a0a,0x3b00383d2a0b,0x4a00463d2a0c,0x5700523d2a0d,0x52004d3c2a0e,0x5f00593c2a0f,0x5c00553b2a10,0x6800613b2a11,0x74006c3b2a12,0x75006d3b2b12,0x74006b3a2b13,0x7f00763a2b14,0x7f0075392b15,0x8a007f392b16,0x950089392b17,0x8b007f382b17,0x960089382b18,0xa00093382b19,0x970089372b19,0xa20093372b1a,0xa30094362b1b,0xae009d362b1c,0xa60096352c1c,0xb100a0352c1d,0xbc00a9352c1e,0xb300a1342c1e,0xbe00aa342c1f,0xc100ac332c20,0xcb00b5332c21,0xc300ad322c21,0xce00b6322c22,0xd100b8312c23,0xd400ba302c24,0xde00c3302c25,0xd900be2f2d25,0xe300c72f2d26,0xe700c92e2d27,0xeb00cc2d2d28,0xf500d42d2d29]
  | 44 => #[0xee00ce2c2d29,0xf900d72c2d2a,0xf200d12b2d2a,0xfd00d92b2d2b,0xf700d32a2d2b,0x10100dc2a2d2c,0x10500de292d2d,0x10b00e4282e2e,0x11000e7272e2f,0x10a00e1262e2f,0x11400ea262e30,0x11f00f2262e31,0x11900ed252e31,0x11400e7242e31,0x11e00f0242e32,0x12300f3232e33,0x11d00ee222e33,0x12800f6222e34,0x12200f1212e34,0x12500f4212f34,0x12f00fc212f35,0x12a00f7202f35,0x13400ff202f36,0x12f00fa1f2f36,0x13901021f2f37,0x13400fe1e2f37,0x12f00f91d2f37,0x13a01011d2f38,0x13400fc1c2f38,0x13f01041c2f39,0x13a01001b2f39,0x14401081b2f3a,0x14201061a303a,0x148010a19303b,0x143010518303b,0x14d010d18303c,0x149010917303c,0x144010516303c,0x14e010d16303d,0x14a010815303d,0x14c010c15313d,0x152011014313e,0x14f010c14303e,0x14d010b13313e,0x149010712313e,0x154010f12313f,0x14f010b11313f,0x14d010a10323f,0x141010110323e,0x144010510333e,0x13900fc10333d,0x13e010011333d,0x13200f711333c,0x13700fc12333c,0x12c00f312333b,0x13400fb13343b,0x12800f213343a,0x12500ef13333a,0x12200ed143439,0x11600e4143438,0x11b00e9153438,0x10f00df153437,0x10900da163436,0xfd00d0163435]
  | 45 => #[0x10300d6173435,0xf900ce173534,0xff00d4183534,0xf000c7183433,0xf200ca183533,0xec00c5193532,0xdf00b9193531,0xe600c01a3531,0xd800b41a3530,0xdf00bb1b3530,0xd200b01b352f,0xcc00ab1c352e,0xbd009e1c352d,0xc500a61d352d,0xb700991d352c,0xbf00a11e352c,0xb000941e352b,0xaa008f1f352a,0xac00911f362a,0x9c00831f3629,0xa6008c203629,0x96007d203628,0x8f0078213627,0x880072223626,0x82006c233625,0x6e005a233624,0x7b0067243624,0x660054243623,0x5f004d253622,0x440034253621,0x570047263621,0x4f0040273620,0x2e002027361f,0x2a001d28361e,0x3f003129361e,0x27001a29361d,0x2a001d29371c,0x2a001d2a371c,0x27001a2b371b,0x2300182b371a,0x1f00152c3719,0x1f00152d3719,0x1a00122d3718,0x16000f2d3717,0x16000f2e3717,0x11000c2f3716,0xd00082f3715,0xd0008303715,0x70005303714,0x70005313714,0x20001313713,0x323712,0x333711,0x333710,0x343710,0x34370f,0x35370e,0x35370d,0x36370d,0x36380c,0x37380c,0x37370b,0x38380a,0x393809]
  | 46 => #[0x393808,0x3a3808,0x3a3807,0x3b3806,0x3b3805,0x3c3804,0x3d3803,0x3d3802,0x3e3801,0x3f3800,0x403800,0xf000f403801,0x3a003a413802,0x400040413803,0x580057423804,0x5e005d423905,0x650064423906,0x710070433806,0x770076433907,0x7e007c433908,0x880086443908,0x8e008c443909,0x95009244390a,0xa400a145390b,0xaa00a745390c,0xb100ad45390d,0xbe00ba46390e,0xc500c046390f,0xcc00c6463910,0xd200cc463911,0xd800d2473911,0xdf00d8473912,0xe600de473913,0xec00e4473914,0xf300ea473915,0xff00f5483916,0x10600fb483917,0x10d0101483918,0x1130107483919,0x11b010d483a1a,0x1220113483a1b,0x126011749391b,0x1290119483a1c,0x1340123493a1d,0x13b0129493a1e,0x142012f493a1f,0x1490134493a20,0x150013a493a21,0x1560140493a22,0x15d0145493a23,0x15a0142483a23,0x164014b493a24,0x168014d483a25,0x16f0152483a26,0x1760158483a27,0x17d015e483a28,0x1840163483a29,0x1810160473a29,0x1880165473a2a,0x18f016b473a2b,0x1970170473a2c,0x19e0176473a2d,0x19b0173463a2d,0x1a20178463a2e]
  | 47 => #[0x1a9017d463a2f,0x1a6017a453a2f,0x1af0181453b30,0x1b50185453a31,0x1b30184443b31,0x1ba0189443b32,0x1bf018c433b33,0x1c60191433b34,0x1c3018e423b34,0x1cb0194423b35,0x1d00196413b36,0x1d7019b413b37,0x1d40199403b37,0x1dc019e403b38,0x1d9019b3f3b38,0x1dd019d3e3b39,0x1e2019f3d3b3a,0x1df019d3c3b3a,0x1e701a23c3b3b,0x1e3019f3b3b3b,0x1e801a13a3b3c,0x1e5019f393b3c,0x1ed01a4393b3d,0x1ea01a1383b3d,0x1e6019e373b3d,0x1ef01a3373b3e,0x1eb01a1363b3e,0x1e8019e353b3e,0x1e5019b343b3e,0x1e7019e343c3e,0x1ef01a3343c3f,0x1ec01a0333c3f,0x1e8019d323c3f,0x1e5019b313c3f,0x1e20198303c3f,0x1de01952f3c3f,0x1db01922e3c3f,0x1d8018f2d3c3f,0x1d4018c2c3c3f,0x1d101892b3c3f,0x1c801832b3c3e,0x1c401802a3c3e,0x1c1017d293c3e,0x1b80176293c3d,0x1b40173283c3d,0x1b00170273c3d,0x1a70169273c3c,0x1a30166263c3c,0x19a015f263c3b,0x196015b253c3b,0x18d0154253c3a,0x183014d253c39,0x17f0149243c39,0x1750142243c38,0x171013e233c38,0x16c013a243c37,0x11400f1233c2f,0x10800e8233c2e,0xdf00c5243c2a,0xac0098263c25,0x810071283c21,0x230018303c13,0x580057423c04,0xb400b1473c0b]
  | 48 => #[0xd300ce493c0e,0xeb00e54b3c10,0x118010f4e3c15,0x12201184f3c16,0x127011c503b16,0x12d0122503c17,0x13d0130513b19,0x1510142533b1b,0x1570146533b1c,0x161014f543b1d,0x1670154543b1e,0x171015c553b1f,0x17a0165563b20,0x181016a563b21,0x18a0172573b22,0x1900176573b23,0x1940179583b23,0x19a017e583b24,0x1a30186593b25,0x1aa018a593b26,0x1b301925a3b27,0x1b901965a3b28,0x1bc01995b3b28,0x1c3019e5b3b29,0x1c901a25b3b2a,0x1cc01a55c3b2a,0x1d201a95c3b2b,0x1d801ad5c3b2c,0x1db01b05d3b2c,0x1e201b45d3b2d,0x1e801b85d3b2e,0x1f101bf5e3b2f,0x1ef01bc5d3b2f,0x1f801c35e3b30,0x1fe01c75e3b31,0x20701cd5f3b32,0x20e01d15f3b33,0x21401d45f3b34,0x21301d25f3a34,0x21b01d85f3b35,0x21a01d65f3a35,0x22001d95f3a36,0x22301db603a36,0x22901df603a37,0x22701dd5f3a37,0x23001e2603a38,0x22d01e05f3a38,0x23401e45f3a39,0x23601e5603a39,0x23b01e75f3a3a,0x24101ea5f3a3b,0x24801ed5f3a3c,0x24601eb5e3a3c,0x24d01ee5e3a3d,0x24a01ed5d3a3d,0x25101f05d3a3e,0x24f01ee5c3a3e,0x24d01eb5c393e,0x24b01e95b393e,0x25201ec5b393f,0x24f01eb5a393f,0x24d01e959393f,0x24b01e758393f,0x24801e657393f]
  | 49 => #[0x24601e456393f,0x24401e255393f,0x23a01dd54393e,0x23801dc53393e,0x23401d752383e,0x23501da52393e,0x22a01d151383d,0x22801d050383d,0x22501ce4f383d,0x21e01ca4f383c,0x21c01c84e383c,0x21201c24d383b,0x20f01c04c383b,0x20801bc4c383a,0x20501ba4b383a,0x1fb01b34a3839,0x1f901b1493839,0x1f101ad493838,0x1ed01a8483738,0x1ef01aa483838,0x1e701a6483837,0x1e301a1473737,0x1dc019c473736,0x1d9019a463736,0x1d10195463735,0x1ce0193453735,0x1c7018e453734,0x1c4018b443734,0x1bd0186443733,0x1b2017e433732,0x1af017c423732,0x1a70176423731,0x1a00171423730,0x19d016e413730,0x195016941372f,0x18a016040372e,0x182015a40372d,0x17d01553f362d,0x175014f3f362c,0x16e01493f362b,0x16a01453e362b,0x162013f3e362a,0x15a01393e3629,0x15601353d3629,0x14e012f3d3628,0x14601283d3627,0x13e01223d3626,0x139011d3c3626,0x13101173c3625,0x12901103c3624,0x12101093c3623,0x11901023c3622,0x11300fd3b3622,0x10b00f63b3621,0x10200ef3b3620,0x10100ee3b3520,0xf900e63b351f,0xf000df3b351e,0xe100d13a351d,0xd800c93a351c,0xcf00c13a351b,0xc600b83a351a,0xbc00b03a3519,0xb200a73a3518]
  | 50 => #[0xa8009e3a3517,0x9e00953a3516,0x94008b3a3515,0x8900813a3514,0x7d00763a3513,0x7c00753a3413,0x71006a3a3512,0x7d00773b3512,0x71006b3b3411,0x64005f3b3410,0x5700523b340f,0x4800433b340e,0x3500313b340d,0x1900163b340c,0x3b340b,0x3c340a,0x3c3409,0x3c3408,0x3d3407,0x3d3406,0x3d3306,0x3d3405,0x3d3404,0x3e3303,0x3e3302,0x3e3301,0x3f3301,0x8d008b443509,0x9c009a45350a,0xb000ad46350c,0xc400bf47350e,0xf500ec4a3513,0x10600fc4b3515,0x11101054c3416,0x12201154d3518,0x12101144d3418,0x12c011e4e3419,0x13d012c4f341b,0x147013550341c,0x151013d51341d,0x15b014652341e,0x161014b52341f,0x16b0153533420,0x174015b543421,0x17d0162553322,0x1840167553423,0x18e016f563424,0x1960175573325,0x19f017c583326,0x1a90183593327,0x1af0187593328,0x1bb01915b3329,0x1c101955b332a,0x1ca019b5c332b,0x1d301a15d332c,0x1db01a55e322d,0x1dc01a75e332d,0x1e501ad5f332e,0x1e401ab5f322e,0x1ed01b060322f,0x1f501b6613230,0x20d01c3633233,0x21e01cb653235,0x22e01d0673137]
  | 51 => #[0x23601d3683138,0x23f01d7693139,0x24701da6a313a,0x24501d56a303a,0x24e01d86b303b,0x25601da6c303c,0x25c01d26b2e3e,0x25001ca692d3d,0x24701c8682d3c,0x23d01c1672c3b,0x23501be662c3a,0x22a01bb642c39,0x22201b8632c38,0x21c01b6632c37,0x21801b0622b37,0x21001ad612b36,0x20701aa602b35,0x1fe01a65f2b34,0x1f601a25e2b33,0x1ed019e5d2b32,0x1e4019a5c2b31,0x1da01925b2a30,0x1d1018d5a2a2f,0x1c80188592a2e,0x1c30185592a2d,0x1ba017f582a2c,0x1b1017a572a2b,0x1af017757292b,0x1a70174562a2a,0x19d016b552929,0x1940165542928,0x18a015e532927,0x1810158522926,0x17b0154522925,0x172014d512924,0x1680146502923,0x1610140502822,0x15d013c4f2822,0x15701384f2821,0x14d01304e2820,0x14301284d281f,0x13d01244d281e,0x133011c4c281d,0x12d01174c281c,0x122010e4b281b,0x121010d4b271b,0x11801054a281a,0x10600f6492718,0xf400e7482716,0xe900dc472715,0xe300d7472714,0xd600cc462713,0xd000c7462712,0xc300ba452611,0xbc00b5452610,0xaf00a844260f,0x93008f43260c,0x750072422609,0x20001e3e2408,0x1f001c3e2308,0x31002e3e2309,0x4c00483e230b,0x5700523e230c,0x61005c3e230d]
  | 52 => #[0x6b00653e230e,0x75006e3e230f,0x7e00763e2310,0x8f00853e2212,0x97008d3e2213,0xa000943e2214,0xa8009b3e2215,0xb000a23e2216,0xb800a93e2217,0xc000b03e2218,0xc600b63f2118,0xce00bc3f2119,0xd500c23f211a,0xdd00c83f211b,0xe400ce3f211c,0xf100d940211d,0xf900df40211e,0x10000e440211f,0x10500e7402020,0x10a00ec412020,0x11100f1412021,0x11800f5412022,0x12300fe422023,0x12a0103422024,0x1310107422025,0x13c010f432026,0x13a010d431f26,0x1450114441f27,0x14b0118441f28,0x156011f451f29,0x15c0122451f2a,0x1660129461f2b,0x16c012c461f2c,0x170012f471f2c,0x174012e471e2d,0x17e0133481e2e,0x1880138491e2f,0x18e013b491e30,0x191013d4a1e30,0x197013f4a1e31,0x19b01414b1e31,0x1a101434b1e32,0x19e013e4b1d32,0x1a801414c1d33,0x1b101454d1d34,0x1b901474e1d35,0x1c2014a4f1d36,0x1c5014b501d36,0x1c30144501c36,0x1c80145501c37,0x1cb0146511c37,0x1d10147511c38,0x1d40148521c38,0x1d90148521c39,0x1dc0149531c39,0x1e5014a541c3a,0x1e20142541b3a,0x1ea0143551b3b,0x1ec0143561b3b,0x1f40143571b3c,0x1f70144581b3c,0x1fc0144581b3d,0x1ff0144591b3d,0x1fc013b591a3d]
  | 53 => #[0x1fe013b5a1a3d,0x208013b5c1a3e,0x20b013b5d1a3e,0x20701325d193e,0x21101385f193f,0x213013d60193f,0x214014662183f,0x217014b63183f,0x213014b63173f,0x210015064173e,0x20d015064163e,0x20e015465173d,0x20a015465163d,0x206015465163c,0x1fe015465153b,0x1fa015465153a,0x1f50154651539,0x1f10154651538,0x1ed0154651438,0x1e90154651437,0x1e20150641436,0x1de0150641435,0x1d90150641434,0x1cf014b631333,0x1cb014b631332,0x1c40146621331,0x1c10146621231,0x1c00146621330,0x1b5014161122f,0x1aa013d60122d,0x19f01385f122b,0x19c01385f112b,0x19001325e1129,0x189012d5d1128,0x17d01285c1126,0x17601235b1125,0xe100c24c0e12,0x37090c,0x36090d,0x35090f,0x310816,0x300717,0x300718,0x2f071a,0x2e071c,0x2e061d,0x2d061e,0x2d061f,0x2c0620,0x2c0621,0x2c0622,0x2b0623,0x2b0624,0x2b0524,0x2b0525,0x2b0526,0x2a0527,0x2a0528,0x2a0428,0x2a0429,0x2a042a,0x2a042b,0x2a042c,0x2a042d]
  | 54 => #[0x2a042e,0x2a032e,0x2a032f,0x2a0330,0x2a0331,0x2a0232,0x2a0332,0x2300022a0333,0x2a0233,0x2a0234,0x2b0234,0x2b0235,0x2600022b0236,0x2c0136,0x2c0137,0x2c0138,0x2d0138,0x2d0139,0x2d0039,0x3300022e013a,0x2e003a,0x2f003b,0x30003c,0x31003c,0x31003d,0x32003d,0x33003d,0x34003e,0x35003e,0x3d003f,0x3e003f,0x3f003e,0x40003e,0x38003841003e,0x4f004f42003d,0x61006143003d,0x61006143003c,0x70007044003c,0x7d007d45003c,0x7d007d45003b,0x89008946003b,0x89008946003a,0x94009447003a,0x9e009e480039,0x9e009e480038,0xa800a8490038,0xa800a8490037,0xb100b14a0037,0xb100b14a0137,0xb100b14a0136,0xb100b14a0036,0xb900b94b0135,0xb900b94b0134,0xc200c24c0133,0xef00c24c0233,0xef00c24c0232,0xf000ca4d0231,0xef00ca4d0230,0xef00ca4d022f,0x10e00ca4d032f,0x10f00d14e032e,0xf000d14e022e,0x10d00d14e032d,0x10c00d14e032c]
  | 55 => #[0x10a00d14e032b,0x10800d14e032a,0x11600d14e0429,0x11300d14e0428,0x11100d14e0427,0x10e00d14e0426,0x10c00d14e0425,0x10900d14e0424,0x10700d14e0423,0x10f00d14e0523,0x10c00d14e0522,0x10900d14e0521,0x10100ca4d0520,0xfe00ca4d051f,0x10100ca4d061e,0xfd00ca4d061d,0xfa00ca4d061c,0xf200c24c061b,0xee00c24c061a,0xeb00c24c0619,0xdf00b94b0617,0xe200b94b0717,0xde00b94b0716,0xdb00b94b0715,0xd100b14a0714,0xce00b14a0713,0xc200a8490811,0xb4009e48080f,0xb1009e48080e,0xa6009447080d,0xa2009447080c,0x390b07,0x370b0a,0x340c0e,0x300d13,0x2e0d16,0x2c0e18,0xa2005914143a,0xaf006313153b,0xbd006d13153c,0xca007513153d,0xd1007d13163d,0xdd008513163e,0xe4008a14163e,0xef009114163f,0xfc009d15173f,0x10200a216173f,0x10e00ae17183f,0x11300b218183f,0x11900b918193f,0x11e00bd19193f,0x11f00c01b193e,0x11b00be1c193d,0x12000c41c1a3d,0x12500c91d1a3d,0x12100c71e1a3c,0x12700cb1f1a3c,0x11d00c61f1a3b,0x12300ca201a3b,0x12700d0201b3b,0x12c00d4211b3b,0x12300ce211b3a,0x12800d3221b3a,0x12400d1231b39]
  | 56 => #[0x12a00d6241b39,0x12100d0241b38,0x11d00cf251b37,0x12100d4251c37,0x12600d8261c37,0x12200d7271c36,0x11f00d6281c35,0x11b00d5291c34,0x12100d92a1c34,0x11800d42a1c33,0x11b00d82a1d33,0x12100dd2b1d33,0x11800d72b1d32,0x11500d62c1d31,0x11100d52d1d30,0x10e00d42e1d2f,0x11400d92f1d2f,0x10b00d32f1d2e,0x10e00d72f1e2e,0x10b00d6301e2d,0x10800d5311e2c,0x10000cf311e2b,0x10600d5321e2b,0xfd00cf321e2a,0xfb00ce331e29,0xf800cd341e28,0xfa00d0341f28,0xf200ca341f27,0xf000c9351f26,0xe700c3351f25,0xee00c9361f25,0xe500c3361f24,0xec00c9371f24,0xe300c2371f23,0xe100c2381f22,0xd900bb381f21,0xdb00be382021,0xd200b7382020,0xd900be392020,0xd100b739201f,0xd000b73a201e,0xc700b03a201d,0xc700b13b201c,0xbe00aa3b201b,0xb600a33b201a,0xb700a53b211a,0xae00a03d2117,0xa600983d2116,0x9e00913d2115,0x96008c3e2113,0x8e00843e2112,0x8000793f220f,0x7700713f220e,0x6f00693f220d,0x520050402308,0x4a0048402307,0x41003f402306,0x380037402305,0x2e002d402304,0x3e2505,0x3d2509,0x2c00283c250c,0x3e00393c250d,0x4800423b250f]
  | 57 => #[0x4900433b260f,0x54004d3a2611,0x6200593a2612,0x6d0063392614,0x6c0061382615,0x79006d382616,0x840078382617,0x7a006e372717,0x860079372718,0x870079362719,0x92008336271a,0x94008335271b,0x9f008d35271c,0xa1008e34271d,0xa3008f33271e,0xae009933271f,0xaf009b33281f,0xb2009c322820,0xbb00a3322721,0xb4009d312821,0xbf00a7312822,0xb7009f302822,0xc200a8302823,0xc500aa2f2824,0xc800ac2e2825,0xd300b52e2826,0xd600b72d2827,0xdc00bc2c2928,0xe000be2b2929,0xea00c72b292a,0xe400c02a292a,0xe800c329292b,0xf200cb29292c,0xec00c528292c,0xf600ce28292d,0xf000c827292d,0xfb00d127292e,0xfd00d3272a2e,0x10100d6262a2f,0xf900cd25292f,0xfb00d0252a2f,0x10600d9252a30,0x10a00dc242a31,0x10400d6232a31,0x10f00df232a32,0x10900d9222a32,0x11400e1222a33,0x10e00dc212a33,0x11800e4212a34,0x11300df202a34,0x11500e2202b34,0x11a00e51f2b35,0x11f00e91e2b36,0x12500ec1d2b37,0x12a00ef1c2b38,0x12500ea1b2b38,0x12a00ed1a2b39,0x13500f51a2b3a,0x13200f4192c3a,0x13800f8182c3b,0x13300f3172c3b,0x13800f7162c3c,0x13300f2152c3c,0x13e00fa152c3d]
  | 58 => #[0x13900f5142c3d,0x13c00f9142d3d,0x13d00f8122d3e,0x14300fc112d3f,0x96007c213228,0x8c0075233326,0x860070243325,0x7f006b253324,0x580048283320,0x51004229331f,0x4e003f2a341e,0x15000c2c341b,0xd00092d341a,0x900062e3419,0x303416,0x313415,0x323414,0x333412,0x343511,0x353510,0x36350e,0x37350d,0x38350c,0x3b3507,0x9b009844360b,0xb700b245370e,0xbd00b845370f,0xd800d1463712,0xdf00d7463713,0xf200e9473715,0xf900ef473716,0x10000f4473717,0x10600fa473718,0x10d0100473719,0x114010647371a,0x11b010c47371b,0x127011648371c,0x12e011d48381d,0x134012248371e,0x135012348381e,0x13c012848381f,0x143012e483820,0x1460130473821,0x14d0136473822,0x154013b473823,0x15b0141473824,0x1620147473825,0x169014c473826,0x1700152473827,0x16d014e463827,0x1740154463828,0x17b0159463829,0x182015f46382a,0x186016145382b,0x18f016845392c,0x196016e45392d,0x195016c45382d,0x193016b44392d,0x19a017044392e,0x1a2017544392f,0x1ad017d433931,0x1b20180423932,0x1b90185423933,0x1b60182413933]
  | 59 => #[0x1be0187413934,0x1ba0185403934,0x1c2018a403935,0x1bf01873f3935,0x1c6018c3f3936,0x1cb018e3e3937,0x1d201933e3938,0x1cf01903d3938,0x1d501953c3a39,0x1d001903b3939,0x1da01973b3a3a,0x1d601943a3a3a,0x1de019a3a3a3b,0x1db0197393a3b,0x1d80194383a3b,0x1e00199383a3c,0x1dd0196373a3c,0x1e10199363a3d,0x1de0196353a3d,0x1e00196333a3e,0x1dc0193323a3e,0x1d7018d2e3a3f,0x1d4018a2d3a3f,0x1cb01832a3b3f,0x1c80180293b3f,0x1bb0177283b3e,0x1b80174273b3e,0x1ab016a263b3d,0x1a70166253b3d,0x19e0160253b3c,0x19a015c243b3c,0x1900155243b3b,0x18c0151233b3b,0x183014a233b3a,0x1790143233b39,0x175013f223b39,0x16b0137223b38,0x161012f223b37,0x1570128223b36,0x159012a223c36,0x14d011f223b35,0x14e0122223c35,0x1440119223c34,0x1420117223b34,0x13a0111223c33,0x12f0108223c32,0x12400ff223c31,0x11900f6223c30,0x10e00ec223c2f,0x10300e2223c2e,0xfd00de233c2d,0xf100d4233c2c,0xe500c9233c2b,0xd300b9243c29,0xc600ae243c28,0xc000a9253c27,0xb2009c253c26,0x9e008a263c24,0x870076273c22,0x6f005f283c20,0x4600312b3c1b,0x3e002c2c3c19,0x1680155543c1e,0x1910177573c23]
  | 60 => #[0x19b017f583c24,0x1aa018c593c26,0x1ba01985a3c28,0x1ca01a45b3c2a,0x1d901af5c3c2c,0x1e001b35c3c2d,0x1e901ba5d3c2e,0x1f001be5d3c2f,0x1f601c25d3c30,0x1ff01c95e3c31,0x20601cd5e3c32,0x20c01d15e3c33,0x21301d55e3c34,0x21c01da5f3c35,0x21a01d85e3c35,0x22301de5f3c36,0x22901e25f3c37,0x22801df5f3b37,0x23001e55f3c38,0x22f01e35f3b38,0x22c01e15e3b38,0x23401e75e3c39,0x23301e45e3b39,0x23a01e85e3b3a,0x24001eb5e3b3b,0x23e01e95d3b3b,0x24501ed5d3b3c,0x24901ee5c3b3d,0x24e01f05b3b3e,0x24c01ee5a3b3e,0x24401e7543b3f,0x24001e2533a3f,0x24201e5533b3f,0x24001e3523b3f,0x23501db513a3e,0x23201d9503a3e,0x23001d74f3a3e,0x22801d34f3a3d,0x22601d14e3a3d,0x22301cf4d3a3d,0x21a01c94c3a3c,0x21701c74b3a3c,0x21001c34b3a3b,0x20d01c14a3a3b,0x20301ba493a3a,0x20001b8483a3a,0x1f901b4483a39,0x1f601b1473a39,0x1ef01ad473a38,0x1ec01aa463a38,0x1e201a3453a37,0x1d9019c453936,0x1d7019c443a36,0x1cb0192433935,0x1c1018a423934,0x1ae017d413932,0x1a30174403931,0x19c016f403930,0x198016b3f3930,0x19001663f392f,0x18901603f392e,0x185015c3e392e,0x17d01563e392d,0x171014c3d392c]
  | 61 => #[0x16901463d392b,0x15d013c3c392a,0x15501353c3929,0x15301343c3829,0x14d012f3c3928,0x14001243b3927,0x13f01223b3827,0x136011c3b3826,0x12e01153b3825,0x126010e3b3824,0x12101093a3824,0x11801023a3823,0x11000fa3a3822,0x10700f33a3821,0xfe00ec3a3820,0xf600e43a381f,0xe600d639381e,0xdd00ce39381d,0xd400c539381c,0xca00bd39381b,0xc100b439381a,0xb700ab393819,0xac00a1393718,0xac00a2393818,0xa20098393817,0x96008d393716,0x8b0082393715,0x7f0077393714,0x6600603a3711,0x5700523a3710,0x4700423a370f,0x32002e3a370e,0x3b370a,0x3c3707,0xaa00a746350b,0xbe00ba47350d,0xd000cb48350f,0xdd00d7493510,0xe300dc493511,0xee00e74a3512,0xfa00f14b3513,0x10000f74b3514,0x10b01014c3515,0x11101064c3516,0x11c01104d3517,0x12601194e3418,0x13001224f3419,0x13601274f341a,0x141013050341b,0x165014e53341f,0x16e0156543420,0x178015e553421,0x17e0163553422,0x187016b563423,0x1900171573324,0x1990178583325,0x1a3017f593326,0x1ac01865a3327,0x1b2018a5a3328,0x1c401975c332a,0x1cd019e5d332b,0x1d601a45e332c,0x1df01aa5f332d,0x1e701ad60322e]
  | 62 => #[0x1fe01bb623231,0x20701c0633232,0x20f01c4643233,0x21801c9653234,0x22101cd663235,0x21f01ca663135,0x22801ce673136,0x24f01dc6b313b,0x26201d26b2e3f,0x25801cb6a2d3e,0x24d01c9682d3d,0x24501c7672d3c,0x23f01c6672d3b,0x23b01c0662c3b,0x23301bd652c3a,0x22801b9632c39,0x22001b6622c38,0x21a01b5622c37,0x21701b3612c37,0x21501af612b37,0x20d01ac602b36,0x20401a85f2b35,0x1fc01a45e2b34,0x1f301a05d2b33,0x1ea019c5c2b32,0x1e201975b2b31,0x1d7018f5a2a30,0x1ce018b592a2f,0x1c60185582a2e,0x1c00182582a2d,0x1bd0180572a2d,0x1b6017d572a2c,0x1b3017a562a2c,0x1ad0177562a2b,0x1ac017456292b,0x1a40171552a2a,0x19a0168542929,0x1900162532928,0x187015b522927,0x17e0155512926,0x1780151512925,0x16e014a502924,0x16401424f2923,0x15901394e2822,0x15301354e2821,0x149012d4d2820,0x13f01244c281f,0x13901204c281e,0x12e01174b281d,0x12801134b281c,0x11e010a4a281b,0x11d01084a271b,0x113010049281a,0x10c00fa492719,0x10100f1482718,0xfb00ec482717,0xef00e1472716,0xdd00d1462714,0xca00c0452712,0xc300bb452711,0xb500ae442610,0xa0009b43260e,0x9a009543260d,0x83007f42260b]
  | 63 => #[0x7c007942260a,0x62005f412508,0x5a0058412507,0x2e002e402504,0xe000d3f2405,0xa100963f2213,0xa9009d3f2214,0xb000a43f2215,0xb800aa3f2216,0xc000b13f2217,0xc700b73f2218,0xce00bd402118,0xd500c3402119,0xdc00c840211a,0xe300ce40211b,0xea00d440211c,0xf000d941211c,0xf700de41211d,0xfe00e441211e,0x10500e941211f,0x10a00ee42211f,0x10f00f0422020,0x11600f5422021,0x12100fe432022,0x1280102432023,0x133010b442024,0x139010f442025,0x1400113442026,0x1440117452026,0x1420114451f26,0x1490118451f27,0x153011f461f28,0x1590122461f29,0x15d0125471f29,0x1640129471f2a,0x16a012c471f2b,0x16d012f481f2b,0x1740132481f2c,0x1770135491f2c,0x17c0133491e2d,0x18501384a1e2e,0x18f013d4b1e2f,0x195013f4b1e30,0x19801414c1e30,0x19e01434c1e31,0x1a101454d1e31,0x1a701474d1e32,0x1a501424d1d32,0x1ae01454e1d33,0x1b701484f1d34,0x1bf014a501d35,0x1c8014c511d36,0x1cb014d521d36,0x1c90146521c36,0x1ce0147521c37,0x1d10148531c37,0x1d70149531c38,0x1d90149541c38,0x1df014a541c39,0x1e2014a551c39,0x1ea014b561c3a,0x1e70143561b3a,0x1ef0143571b3b,0x1f20144581b3b]
  | 64 => #[0x1fa0144591b3c,0x1fc01445a1b3c,0x20101445a1b3d,0x20401445b1b3d,0x201013b5b1a3d,0x203013b5c1a3d,0x20d013b5e1a3e,0x20f013b5f1a3e,0x20c01385f193e,0x216014161193f,0x218014662193f,0x219015064183f,0x217015465173f,0x213015465173e,0x215015966173e,0x211015966163e,0x210015966173d,0x20d015966163d,0x208015966163c,0x200015966153b,0x1fc015966153a,0x1f80159661539,0x1f30159661538,0x1f00159661438,0x1e50154651436,0x1e00154651435,0x1d60150641334,0x1d20150641333,0x1c7014b631331,0x1b1014161122e,0x1a6013d60122c,0x17301235b1025,0x10100d94f0e16,0xeb00ca4d0e13,0xae00a0480d0c,0x96008b460c0a,0xc000b400b01,0x390a09,0x38090a,0x350910,0x340811,0x340812,0x330813,0x330814,0x320815,0x320715,0x310817,0x310717,0x300719,0x2f071b,0x2f071c,0x2e061e,0x2e061f,0x2d0620,0x2d0621,0x2d0622,0x2d0623,0x2c0624,0x2c0524,0x2c0525,0x2c0526,0x2c0527,0x2c0528,0x2c0428]
  | 65 => #[0x2c0429,0x2b0429,0x2b042a,0x2b042b,0x2b042c,0x2b042d,0x2b042e,0x2b032e,0x2b032f,0x2c032f,0x1d00022c0330,0x3400062c0331,0x2c0232,0x4300092c0332,0x50000d2c0333,0x2c0233,0x3800052d0234,0x4400072d0235,0x4f00092d0236,0x2e0136,0x2e0137,0x1500002e0138,0x3100022f0138,0x3b00032f0139,0x2f0039,0x4a0005300139,0x50000630013a,0x30003a,0x31003a,0x31003b,0x32003b,0x32003c,0x33003c,0x34003d,0x35003d,0x36003e,0x37003e,0x38003e,0x3f003f,0x40003f,0x38003841003f,0x4f004f42003e,0x61006143003e,0x70007044003e,0x70007044003d,0x7d007d45003d,0x89008946003d,0x89008946003c,0x94009447003c,0x9e009e48003b,0xa800a849003b,0xa800a849003a,0xb100b14a003a,0xb100b14a0039,0xb900b94b0039,0xb900b94b0038,0xc200c24c0037,0xc200c24c0137,0xc200c24c0136,0xc200c24c0036,0xca00ca4d0136,0xca00ca4d0135,0xca00ca4d0134,0xd100d14e0134]
  | 66 => #[0xd100d14e0133,0xf200d14e0233,0xf200d14e0232,0xf100d14e0231,0xf200d94f0231,0xf200d94f0230,0xf200d94f022f,0x11300d94f032f,0x11200d94f032e,0xf100d94f022e,0x11000d94f032d,0x10f00d94f032c,0x10d00d94f032b,0x11000e050032b,0x10f00e050032a,0x11d00e0500429,0x11b00e0500428,0x11900e0500427,0x11600e0500426,0x11000d94f0425,0x10d00d94f0424,0x10b00d94f0423,0x11300d94f0523,0x11000d94f0522,0x10d00d94f0521,0x10b00d94f0520,0x10300d14e051f,0x10500d14e061e,0x10200d14e061d,0xff00d14e061c,0xf700ca4d061b,0xf300ca4d061a,0xf000ca4d0619,0xe800c24c0618,0xe400c24c0617,0xe700c24c0717,0xd700b94b0714,0xca00b14a0712,0xbf00a8490810,0x93008946080a,0x83007d450908,0x720070440906,0x610061430904,0x3c0b03,0x3a0b06,0x380b08,0x360c0b,0x9d0056151439,0xb0006214143b,0xb8006a14153b,0xc5007314153c,0xd1007b14153d,0xd8008314163d,0xeb008f15163e,0xf5009615163f,0x10800a717173f,0x11900b619183f,0x11e00bb1a183f,0x12400c11a193f,0x12900c51b193f,0x12500c41c193e,0x12a00c81d193e,0x12600c71e193d,0x12b00cd1e1a3d]
  | 67 => #[0x13000d11f1a3d,0x12c00d0201a3c,0x13100d4211a3c,0x12800ce211a3b,0x12d00d2221a3b,0x13100d8221b3b,0x13600dc231b3b,0x12d00d7231b3a,0x13200db241b3a,0x12f00da251b39,0x12b00d9261b38,0x12700d8271b37,0x12b00dd271c37,0x13000e1281c37,0x12d00e0291c36,0x12900df2a1c35,0x12600de2b1c34,0x12300dd2c1c33,0x12600e12c1d33,0x12b00e62d1d33,0x12300e02d1d32,0x11f00e02e1d31,0x11c00df2f1d30,0x11900de301d2f,0x11700dd311d2e,0x11900e1311e2e,0x11600e0321e2d,0x10e00da321e2c,0x11400df331e2c,0x10b00da331e2b,0x10900d9341e2a,0x10600d8351e29,0xfe00d3351e28,0x10600db361f28,0xfe00d5361f27,0xf600cf361f26,0xfc00d5371f26,0xf400cf371f25,0xf200ce381f24,0xea00c8381f23,0xf000ce391f23,0xe800c8391f22,0xe000c2391f21,0xe200c4392021,0xe000c43a2020,0xd800be3a201f,0xdf00c43b201f,0xd700be3b201e,0xcf00b83b201d,0xce00b83c201c,0xc600b13c201b,0xbe00ab3c201a,0xbf00ad3d2119,0xb700a83e2117,0xaf00a13e2116,0xa7009a3e2115,0x9f00933e2114,0xa000953f2113,0x98008e3f2112,0x99008f3f2212,0x9100883f2211,0x8800813f2210,0x7b007640220d,0x73006f40220c]
  | 68 => #[0x6b006740220b,0x63006040220a,0x63006040230a,0x5b0058402309,0x3d2507,0x3d2508,0x900063c250b,0x3700313b250e,0x31002b3a260f,0x44003e3a2610,0x510049392612,0x600057392613,0x5e0055382614,0x5d0053372615,0x6b0060372616,0x78006c372617,0x6d0061362717,0x7a006d362718,0x7b006d352719,0x88007935271a,0x89007934271b,0x95008434271c,0x8b007a33271c,0x97008533271d,0x99008632271e,0xa5009032271f,0x9d008931281f,0xa90094312820,0xaa0093302721,0xac0095302821,0xaf00972f2822,0xba00a12f2823,0xb200992e2823,0xbd00a32e2824,0xc100a52d2825,0xc400a72c2826,0xcf00b02c2827,0xc800a92b2827,0xd500b52b2928,0xce00ae2a2928,0xd900b72a2929,0xd200b1292929,0xdd00ba29292a,0xd600b328292a,0xe100bd28292b,0xe500bf27292c,0xe900c226292d,0xee00c525292e,0xf000c8252a2e,0xf500cb242a2f,0xf200c824292f,0xf900ce232a30,0xfe00d1222a31,0x10300d4212a32,0x10800d7202a33,0x10d00da1f2a34,0x10a00d81e2b34,0x11500e01e2b35,0x10f00db1d2b35,0x11a00e41d2b36,0x11400de1c2b36,0x11f00e71c2b37,0x11a00e21b2b37,0x11f00e51a2b38]
  | 69 => #[0x12500e9192b39,0x12a00ec182b3a,0x12d00f0182c3a,0x12800eb172c3a,0x12d00ee162c3b,0x12e00ed142c3c,0x13400f1132c3d,0x13700f5132d3d,0x13800f4112d3e,0x13e00f8102d3f,0xd200ae1c322f,0xb200941f322b,0xac008f20322a,0xa8008d213329,0xa20088223328,0x9c0084233327,0x90007a253325,0x790066263323,0x730061273322,0x6e005c283321,0x680057293320,0x5f00502b341e,0x4400372b331d,0x4100342c341c,0x3b002f2d341b,0x2e00242f3419,0x500032f3418,0x303417,0x333413,0x343512,0x353410,0x36350f,0x3a3509,0x3d3504,0x840082433609,0x8b008843360a,0xa1009e44360c,0xa2009e44370c,0xa800a444370d,0xc400be453710,0xcb00c5453711,0xd200cb453712,0xe600dd463714,0xed00e3463715,0xf300e9463716,0xfa00ef463717,0x10100f5463718,0x10800fb463719,0x10f010146371a,0x116010746371b,0x11d010d46371c,0x125011446381d,0x12c011946371e,0x12c011a46381e,0x133012046381f,0x13b0126463820,0x142012c463821,0x1490132463822,0x1500138463823,0x157013d463824,0x15e0143463825,0x15a013f453825,0x1620145453826,0x169014b453827]
  | 70 => #[0x1700150453828,0x1740153443829,0x17b015844382a,0x183015e44382b,0x17f015b43382b,0x188016243392c,0x18f016743392d,0x18e016643382d,0x19b016f42392f,0x1a70177413931,0x1ab017a403932,0x1af017c3f3933,0x1b701813f3934,0x1b3017e3e3934,0x1bb01843e3935,0x1b801803d3935,0x1bf01863d3936,0x1bc01833c3936,0x1c401883c3937,0x1c001853b3937,0x1c8018a3b3938,0x1c501873a3938,0x1cb018c393a39,0x1c9018a393939,0x1d30191393a3a,0x1d0018e383a3a,0x1cc018b373a3a,0x1d40191373a3b,0x1d1018e363a3b,0x1d90193363a3c,0x1d60190353a3c,0x1d2018e343a3c,0x1d70190333a3d,0x1d4018d323a3d,0x1d90190313a3e,0x1d6018d303a3e,0x1d2018a2f3a3e,0x1d101872c3a3f,0x1cd01842b3a3f,0x1ca01812a3a3f,0x1c4017d283b3f,0x1c1017a273b3f,0x1b40170263b3e,0x1b0016d253b3e,0x1ad016a243b3e,0x1a30163243b3d,0x19f0160233b3d,0x1960159233b3c,0x1920155223b3c,0x188014e223b3b,0x184014a213b3b,0x17a0143213b3a,0x170013b213b39,0x16c0137203b39,0x162012f203b38,0x1580127203b37,0x14d011f203b36,0x14f0121203c36,0x1430116203b35,0x1450119203c35,0x13a0110203c34,0x138010e203b34,0x12f0107203c33,0x12400fe203c32]
  | 71 => #[0x11900f4203c31,0x11f00fa213c31,0x11400f0213c30,0x10800e6213c2f,0xfc00dc213c2e,0xf700d8223c2d,0xeb00cd223c2c,0xde00c2223c2b,0xd800be233c2a,0xcb00b2233c29,0xbe00a6233c28,0xb800a1243c27,0xa90094243c26,0xa3008f253c25,0x940080253c24,0x8d007b263c23,0x750065273c21,0x59004b283c1f,0x510044293c1e,0x4d0036293c1d,0x4900342a3c1c,0x42002f2b3c1a,0x3600262d3c17,0x3100232e3c16,0x1580147533c1c,0x1780162553c20,0x181016b563c21,0x187016f563c22,0x1a10184583c25,0x1a70189583c26,0x1b10190593c27,0x1b70195593c28,0x1c0019c5a3c29,0x1c701a15a3c2a,0x1d001a85b3c2b,0x1d701ac5b3c2c,0x1e601b85c3c2e,0x1ed01bc5c3c2f,0x1f301c05c3c30,0x1fd01c65d3c31,0x20301ca5d3c32,0x20a01ce5d3c33,0x21001d25d3c34,0x21701d65d3c35,0x21e01da5d3c36,0x22401de5d3c37,0x22301db5d3b37,0x22b01e15d3c38,0x22a01df5d3b38,0x23201e55d3c39,0x23101e25d3b39,0x23501e45c3b3a,0x23c01e75c3b3b,0x24001e95b3b3c,0x24701ec5b3b3d,0x24501eb5a3b3d,0x24901ec593b3e,0x24701ea583b3e,0x24501e9573b3e,0x23d01e1513b3f,0x23c01de513a3f,0x23b01e0503b3f,0x22d01d54e3a3e,0x22b01d34d3a3e]
  | 72 => #[0x22101cd4c3a3d,0x21e01cb4b3a3d,0x21c01c94a3a3d,0x21401c54a3a3c,0x21201c3493a3c,0x20801bd483a3b,0x20501ba473a3b,0x1fe01b6473a3a,0x1fb01b4463a3a,0x1f301af463a39,0x1f101ad453a39,0x1e601a5443a38,0x1e301a3433a38,0x1dc019e433a37,0x1d00194423936,0x1d10197423a36,0x1c5018d413935,0x1a701763f3932,0x1a401733e3932,0x19c016d3e3931,0x19401683e3930,0x19001643d3930,0x189015e3d392f,0x18101583d392e,0x17d01553c392e,0x175014f3c392d,0x16801443b392c,0x160013e3b392b,0x15401333a392a,0x14c012d3a3929,0x14a012b3a3829,0x14301263a3928,0x13b011f3a3927,0x13a011e3a3827,0x12c0112393826,0x124010b393825,0x11b0104393824,0x11300fc393823,0x10a00f5393822,0x10400ef383822,0xfb00e8383821,0xf200e0383820,0xe900d838381f,0xe000cf38381e,0xd600c738381d,0xcd00be38381c,0xc300b538381b,0xb900ac38381a,0xae00a3383819,0xa30098383718,0xa40099383818,0x99008f383817,0x8c0083383716,0x800077383715,0x72006b393713,0x65005e393712,0x560050393711,0x44003f393710,0xe000b3a370d,0x3a370c,0x3a370b,0x3b3709,0x3b3708,0x3c3706]
  | 73 => #[0x3c3606,0x3d3603,0x3a003a413302,0x5d005d423305,0x760075433307,0x870085443208,0x8d008a443209,0x9c009945320a,0xa2009f45320b,0xb000ac46320c,0xb600b146320d,0xc300be47320e,0xc900c347320f,0xd500cf483210,0xdc00d5483211,0xe800e0493212,0xf300ea4a3213,0xf300ea4a3113,0xf900ef4a3114,0x10400f94b3115,0x10a00fe4b3116,0x10f01034c3116,0x11501084c3117,0x12001124d3118,0x12601174d3119,0x12a011b4e3119,0x13001204e311a,0x13b01294f311b,0x145013250311c,0x14b013750311d,0x154013e51301e,0x155013f51311e,0x15f014752311f,0x164014b523020,0x167014e533020,0x16d0152533021,0x1710156543021,0x177015a543022,0x1810162553023,0x1870166553024,0x18a0169563024,0x1930170573025,0x1990174573026,0x19d0177583026,0x1a3017b583027,0x1ac0182593028,0x1b20186593029,0x1b401865a2f29,0x1bd018d5b2f2a,0x1c301905b2f2b,0x1cc01965c2f2c,0x1d5019c5d2f2d,0x1d7019e5e2f2d,0x1dd01a15e2f2e,0x1e601a65f2f2f,0x1ec01a95f2f30,0x1ef01ab602f30,0x1ee01a8602e30,0x1f601ad612e31,0x1fc01b0612e32,0x1ff01b2622e32,0x20501b4622e33,0x20d01b8632e34,0x21601bc642e35]
  | 74 => #[0x21e01bf652e36,0x22501bf662d37,0x22d01c1672d38,0x23601c4682d39,0x23e01c6692d3a,0x25c01c16b2b3f,0x25801bb6a2a3f,0x25201ba6a2a3e,0x24e01b369293e,0x24601b268293d,0x24301b267293d,0x23e01b167293c,0x23b01ab67283c,0x23901aa66283c,0x23301aa66283b,0x23101a965283b,0x22b01a865283a,0x22901a764283a,0x22101a5632839,0x21f01a0632739,0x217019e622738,0x20e019c612737,0x20c019b602737,0x2060199602736,0x1fe01975f2735,0x1fb01955e2735,0x1f501945e2734,0x1f1018d5d2634,0x1eb018c5d2633,0x1e201885c2632,0x1da01855b2631,0x1d701835a2631,0x1d101815a2630,0x1ce017f592630,0x1c8017d59262f,0x1c7017959252f,0x1be017558252e,0x1b5017057252d,0x1b0016e57252c,0x1ac016b56252c,0x1a3016655252b,0x19e016355252a,0x19a016154252a,0x195015e542529,0x193015b542429,0x18b0158532528,0x181014f522427,0x17b014c522426,0x1770149512426,0x16e0142502425,0x168013f502424,0x15f01384f2423,0x15901344f2422,0x15501314e2422,0x14f012d4e2421,0x14501264d2420,0x14401244d2320,0x13e01204d231f,0x13a011c4c231f,0x13401184c231e,0x13001144b231e,0x12a01104b231d,0x124010b4b231c,0x11901034a231b]
  | 75 => #[0x11300fe4a231a,0x10f00fa49231a,0x10900f5492319,0x10800f4492219,0xfd00eb482218,0xf700e6482217,0xeb00dc472216,0xe500d7472215,0xd900cd462214,0xd300c8462213,0xc700bc452212,0xc000b7452211,0xc000b6452111,0xb200aa442110,0xac00a544210f,0x9e009743210e,0x97009243210d,0x91008c43210c,0x81007d42210b,0x7a007742210a,0x730070422109,0x590057412007,0x2d002d402004,0x3f1f03,0x3e1e07,0x1800163e1e08,0x2d002a3e1e09,0x3b00383e1e0a,0x4800433e1e0b,0x53004e3e1e0c,0x5d00573e1e0d,0x4c00463d1e0d,0x66005f3e1d0e,0x6f00683e1d0f,0x7900703e1d10,0x8100783e1d11,0x8a007f3e1d12,0x9200863e1d13,0x9a008e3e1d14,0xa200943e1d15,0xa900993e1c16,0xb100a03e1c17,0xb800a63e1c18,0xc000ae3f1c18,0xc800b33f1c19,0xcf00b93f1c1a,0xd600be3f1c1b,0xdd00c43f1c1c,0xeb00cf401c1d,0xe900cd401b1d,0xf000d2401b1e,0xf700d6401b1f,0x10300e0411b20,0x10900e4411b21,0x11000e8411b22,0x11b00f1421b23,0x12200f4421b24,0x12000f1421a24,0x12b00f9431a25,0x13100fc431a26,0x13c0103441a27,0x1420106441a28,0x14c010c451a29,0x152010f451a2a]
  | 76 => #[0x15a010f46192b,0x160011146192c,0x164011447192c,0x16a011647192d,0x173011a48192e,0x17d011e49192f,0x182011f491930,0x183011a4a1830,0x189011b4a1831,0x192011e4b1832,0x19b01204c1833,0x1a401224d1834,0x1a901224d1835,0x1ac01234e1835,0x1a9011b4e1735,0x1b2011c4f1736,0x1b5011c501736,0x1ba011c501737,0x1c2011d511738,0x1bf0113511638,0x1c5011d521738,0x1ca011d521739,0x1c70114521639,0x1ca0114531639,0x1d2011454163a,0x1d9011455163b,0x1d8010a56153b,0x1e0010c57153c,0x1e3011258153c,0x1e7011258153d,0x1ea011859153d,0x1ec011d5a153d,0x1e8011d5a143d,0x1ef01235b143e,0x1f201285c143e,0x1f4012d5d143e,0x1f9012d5d143f,0x1fb01325e143f,0x1f601325e133f,0x1f901385f133f,0x1fb013d60133f,0x1f6013d60123f,0x1f8014161123f,0x1fb014662123f,0x1f8014b63113f,0x1f4014b63113e,0x1f6015064113e,0x1f2015064113d,0x1ed015064103d,0x1e9015064103c,0x1e00150640f3b,0x1e8015465103b,0x1e6015064103b,0x1df0154650f3a,0x1dd0150640f3a,0x1d90150640f39,0x1d50150640f38,0x1d00150640e38,0x1cd0150640e37,0x1c90150640e36,0x1c7014b630e36,0x1c3014b630e35,0x1bf014b630e34,0x1bb014b630d34]
  | 77 => #[0x1b40146620d33,0x1b10146620d32,0x1ab0141610d31,0x1a60141610c31,0x1a70141610d30,0x19c013d600c2f,0x199013d600c2e,0x19201385f0c2d,0x18801325e0c2b,0x18401325e0b2b,0x17a012d5d0b29,0x17301285c0b28,0x16901235b0b26,0x15e011d5a0a25,0x13e010c570920,0xee00d14e0815,0xb700a849070e,0x9c009447060b,0x740070440607,0x3d0403,0x3c0404,0x3a0407,0x390308,0x38030a,0x37030c,0x36030d,0x35030e,0x340210,0x330212,0x320213,0x320214,0x310215,0x310115,0x310116,0x300117,0x300118,0x2f0119,0x2f011a,0x2e001a,0x2e011b,0x2e011c,0x2d001c,0x2d001d,0x2d001e,0x2c001f,0x2c0020,0x2c0021,0x2c0022,0x2b0022,0x2b0023,0x2b0024,0x2b0025,0x2a0026,0x2a0027,0x2a0028,0x2a0029,0x2a002a,0x2a002b,0x2a002c,0x2a002d,0x2a002e,0x2a002f,0x2a0030,0x2a0031]
  | 78 => #[0x2a0032,0x2a0033,0x2b0034,0x2b0035,0x2b0036,0x2c0036,0x2c0037,0x2c0038,0x2d0038,0x2d003a,0x2e003b,0x2f003c,0x81000c34013e,0x86000c35013e,0x8e000d36013f,0x92000d37013f,0x96000e38013f,0xc9001c38023f,0xcd001d39023f,0xd0001d3a023f,0xd4001d3b023f,0xf5002b3b033f,0xf9002c3c033f,0xd7001d3c023f,0xfc002c3d033f,0xff002c3e033f,0x101002c3f033e,0x119003a3f043e,0x11c003a40043e,0x11f003a41043e,0x11d003a41043d,0x11f004f42043d,0x122006143043d,0x120006143043c,0x135007044053c,0x138007d45053c,0x136007d45053b,0x139008946053b,0x147008946063b,0x147009447063a,0x147009e480639,0x14700a8490638,0x14400a8490637,0x15200b14a0737,0x14f00b14a0736,0x14f00b94b0735,0x14c00b94b0734,0x15800c24c0834,0x15400c24c0833,0x14c00c24c0733,0x15000c24c0832,0x14d00c24c0831,0x15000ca4d0831,0x14d00ca4d0830,0x14900ca4d082f,0x15000ca4d092f,0x14c00ca4d092e,0x14b00d14e092d,0x14700d14e092c,0x14400d14e092b,0x14900d14e0a2b,0x14500d14e0a2a,0x14000d14e092a,0x14100d14e0a29]
  | 79 => #[0x13d00d14e0a28,0x13800d14e0a27,0x13400d14e0a26,0x13000d14e0a25,0x13400d14e0b25,0x13000d14e0b24,0x12c00d14e0b23,0x12800d14e0b22,0x11f00ca4d0b21,0x11b00ca4d0b20,0x11700ca4d0b1f,0x11500ca4d0c1e,0x11100ca4d0c1d,0x10800c24c0c1c,0x10300c24c0c1b,0xff00c24c0c1a,0xfb00c24c0c19,0xfd00c24c0d19,0xf300b94b0d18,0xed00b94b0c17,0xef00b94b0d17,0xeb00b94b0d16,0xe100b14a0d15,0xdc00b14a0d14,0xd200ac490d13,0xce00ac490d12,0xcf00b2490e12,0xcb00b0490e11,0xc000aa480e10,0xbb00a8480e0f,0xac009d470e0d,0xa8009b470e0c,0x9b0091460e0b,0x8b0084450f09,0x3c1103,0x3a1106,0x381108,0x36120b,0x34120e,0xe90099121b3d,0xf400a1121b3e,0x10000ad131c3e,0x10b00b4131c3f,0x11100b9141c3f,0x11c00c3151d3f,0x12100c8161d3f,0x12700cc171d3f,0x12b00d2171e3f,0x13000d6181e3f,0x12b00d4191e3e,0x13100d91a1e3e,0x13500de1a1f3e,0x13a00e21b1f3e,0x13000dc1b1f3d,0x13500e01c1f3d,0x13a00e41d1f3d,0x13100de1d1f3c,0x13600e21e1f3c,0x13f00eb1f203c,0x13500e51f203b,0x13a00ea20203b,0x13f00ee21203b,0x13600e821203a,0x13b00ec22203a]
  | 80 => #[0x13200e6222039,0x13700ea232039,0x13a00ef232139,0x13600ed242138,0x13200eb252137,0x13700ef262137,0x12e00e9262136,0x13300ee272136,0x12f00ec282135,0x12900ea282234,0x12e00ef292234,0x12a00ed2a2233,0x12f00f12b2233,0x12600eb2b2232,0x11d00e52b2231,0x12300ea2c2231,0x11f00e82d2230,0x11e00ea2e232f,0x11b00e92f232e,0x11700e730232d,0x10f00e130232c,0x11400e631232c,0x10c00e031232b,0x11100e532232b,0x10900de32232a,0x10b00e132242a,0x10800e0332429,0x10500df342428,0xfc00d8342427,0xfa00d7352426,0xf100d0352425,0xf700d6362425,0xee00cf362424,0xf500d5372424,0xec00ce372423,0xee00d1372523,0xe500ca372522,0xe200c7382421,0xe300c9382521,0xdb00c2382520,0xe100c8392520,0xd900c139251f,0xd700c13a251e,0xcf00ba3a251d,0xc600b33a251c,0xcd00ba3b251c,0xc500b33b251b,0xbc00ab3b251a,0xc500b43c261a,0xbd00ad3c2619,0xb400a63c2618,0xab009e3c2617,0xb400a63d2617,0xab009f3d2616,0xa300973d2615,0x9a00903d2614,0x9b00913e2613,0x9200893e2612,0x93008a3e2712,0x8a00823e2711,0x81007a3e2710,0x84007d3f270f,0x7b00753f270e,0x72006d3f270d]
  | 81 => #[0x6900653f270c,0x5f005c3f270b,0x5600523f270a,0x540052402708,0x4b004a402807,0x420041402806,0x390038402805,0x2f002e402804,0x250025402803,0x1a001a402802,0xe000e402801,0x402800,0x3e2904,0x3e2905,0x3d2907,0x3d2a08,0x400033d2a09,0x2800253d290a,0x3c2a0a,0x1800153c2a0b,0x32002e3c2a0c,0x2800243b2a0d,0x3d00383b2a0e,0x4d00483b2a0f,0x3700323a2a0f,0x4a00433a2a10,0x5900523a2a11,0x57004f392a12,0x580050392b12,0x66005e392b13,0x65005c382b14,0x730069382b15,0x65005b372b15,0x730068372b16,0x800074372b17,0x730068362b17,0x800074362b18,0x8d007f362b19,0x820074352b19,0x8e0080352b1a,0x900081342b1b,0x9c008b342b1c,0x930083332c1c,0x9f008e332c1d,0xab0099332c1e,0xa20090322c1e,0xad009a322c1f,0xa40091312c1f,0xb0009c312c20,0xb3009e302c21,0xbe00a8302c22,0xb600a02f2c22,0xba00a22e2c23,0xc500ac2e2c24,0xc900ae2d2c25,0xc300a92c2d25,0xce00b32c2d26,0xd900bc2c2d27,0xd200b52b2d27,0xdd00bf2b2d28,0xd600b82a2d28,0xe100c22a2d29,0xda00bb292d29,0xe500c4292d2a]
  | 82 => #[0xdf00be282d2a,0xea00c7282d2b,0xe300c1272d2b,0xee00ca272d2c,0xf300cd262d2d,0xec00c7252d2d,0xf900d3252e2e,0xfe00d6242e2f,0xf800d0232e2f,0x10300d9232e30,0x10800dc222e31,0x10200d7212e31,0x10d00e0212e32,0x11200e3202e33,0x10c00de1f2e33,0x11700e71f2e34,0x11200e11e2e34,0x11400e41e2f34,0x11f00ed1e2f35,0x11900e81d2f35,0x11f00eb1c2f36,0x12400ef1b2f37,0x12a00f31a2f38,0x12500ee192f38,0x13000f6192f39,0x12a00f1182f39,0x13500fa182f3a,0x13300f817303a,0x13900fc16303b,0x13300f815303b,0x13f010015303c,0x13900fb14303c,0x13400f713303c,0x14000ff13303d,0x13a00fb12303d,0x13d00fe12313d,0x14100ff11303e,0x144010211313e,0x13e00fe10313e,0x14a010610313f,0x990082223627,0x8d0077243625,0x740061253623,0x6e005c263622,0x670056273621,0x600050283620,0x47003928361f,0x5400452a361e,0x36002a2a361d,0x3100262b371c,0x28001d2c371b,0x2300182c371a,0x1f00152e3719,0x1a00122e3718,0x16000f2f3717,0x11000c303716,0xd0008313715,0x70005323714,0x20001323713,0x333712,0x343711,0x353710,0x35370f,0x36370e]
  | 83 => #[0x38380c,0x38370b,0x39380a,0x3b3807,0x3c3805,0x470047413804,0x650064423806,0x6c006a423907,0x850083433909,0x8c008943390a,0x9b009844390b,0xa2009f44390c,0xa900a544390d,0xb700b345390e,0xbe00b945390f,0xc500bf453910,0xcc00c6453911,0xd300cc453912,0xd900d2463912,0xe000d8463913,0xe700de463914,0xee00e4463915,0xf500eb463916,0xfc00f1463917,0x10300f7463918,0x10a00fd463919,0x1110104463a1a,0x118010a463a1b,0x118010946391b,0x1200110463a1c,0x1270116463a1d,0x12e011c463a1e,0x1350122463a1f,0x13c0128463a20,0x143012e463a21,0x14b0134463a22,0x152013a463a23,0x1590140463a24,0x15c0142453a25,0x1640148453a26,0x16b014e453a27,0x1720153453a28,0x17a0159453a29,0x1760156443a29,0x17e015b443a2a,0x1850161443a2b,0x181015e433a2b,0x1890163433a2c,0x1900169433a2d,0x18d0166423a2d,0x195016c423a2e,0x19c0171423a2f,0x199016e413a2f,0x1a20176413b30,0x1a80179413a31,0x1a60178403b31,0x1ae017e403b32,0x1aa017a3f3b32,0x1b201803f3b33,0x1ba01863f3b34,0x1b601823e3b34,0x1be01883e3b35,0x1ba01853d3b35,0x1c2018a3d3b36]
  | 84 => #[0x1bf01873c3b36,0x1c7018d3c3b37,0x1c301893b3b37,0x1cb018f3b3b38,0x1c8018c3a3b38,0x1d001913a3b39,0x1cd018e393b39,0x1d10191383b3a,0x1ce018e373b3a,0x1d60193373b3b,0x1d30190363b3b,0x1d80193353b3c,0x1d40190343b3c,0x1dc0196343b3d,0x1d90193333b3d,0x1d60190323b3d,0x1de0195323b3e,0x1db0192313b3e,0x1d7018f303b3e,0x1d4018d2f3b3e,0x1d6018f2f3c3e,0x1cd01862a3c3f,0x1ca0183293c3f,0x1c60180283c3f,0x1c3017d273c3f,0x1bf0179263c3f,0x1b60173263c3e,0x1b20170253c3e,0x1ae016c243c3e,0x1a50166243c3d,0x1a10162233c3d,0x198015b233c3c,0x1940157223c3c,0x18a0150223c3b,0x186014c213c3b,0x17c0145213c3a,0x172013d213c39,0x16e0139203c39,0x1640131203c38,0x15a0129203c37,0x10e00eb203c30,0xf000d2213c2d,0xe400c7213c2c,0xd100b7223c2a,0x7c006b263c22,0x600051273c20,0x4600312a3c1b,0x3a00292c3c18,0x2d00202e3c15,0xfc00f54c3c12,0x12201184f3b16,0x1330127503c18,0x1430135513c1a,0x14d013e523b1b,0x15d014b533b1d,0x16d0159543b1f,0x1770161553b20,0x187016e563b22,0x18d0173563b23,0x197017b573b24,0x1a00183583b25,0x1a60187583b26,0x1ad018c583b27,0x1b0018f593b27]
  | 85 => #[0x1b60194593b28,0x1bc0198593b29,0x1c0019b5a3b29,0x1c6019f5a3b2a,0x1cc01a45a3b2b,0x1d601ab5b3b2c,0x1dc01af5b3b2d,0x1e201b35b3b2e,0x1e501b65c3b2e,0x1ec01ba5c3b2f,0x1f201be5c3b30,0x1f901c25c3b31,0x1ff01c65c3b32,0x20901cc5d3b33,0x20f01d05d3b34,0x20e01ce5d3a34,0x21601d45d3b35,0x21501d25d3a35,0x21b01d55d3a36,0x22201d95d3a37,0x22901dc5d3a38,0x22601da5c3a38,0x22d01de5c3a39,0x23401e15c3a3a,0x23a01e55c3a3b,0x23801e35b3a3b,0x23f01e65b3a3c,0x23c01e45a3a3c,0x24301e85a3a3d,0x24101e6593a3d,0x24801e9593a3e,0x24501e7583a3e,0x24401e458393e,0x24101e357393e,0x24101e154393f,0x23f01df53393f,0x23c01dd52393f,0x23a01db51393f,0x23801da50393f,0x22e01d44f393e,0x22b01d24e393e,0x22a01cf4e383e,0x22901d04d393e,0x22701cd4d383e,0x21e01c84c383d,0x21b01c64b383d,0x21101c04a383c,0x20f01be49383c,0x20501b748383b,0x20201b547383b,0x1fa01b147383a,0x1f801af46383a,0x1ee01a8453839,0x1e301a1443838,0x1e2019e443738,0x1e0019e433838,0x1d90199433837,0x1d40195423737,0x1cd0190423736,0x1c20188413735,0x1b80180403734,0x1b0017b403733,0x1ac01783f3733,0x1a501723f3732]
  | 86 => #[0x1a1016f3e3732,0x199016a3e3731,0x19201643e3730,0x18e01603d3730,0x186015b3d372f,0x17a01513c372e,0x172014b3c372d,0x16d01453b362d,0x165013f3b362c,0x15d01393b362b,0x15501333b362a,0x14801283a3629,0x14001213a3628,0x137011b3a3627,0x1330116393627,0x12a010f393626,0x1220108393625,0x1190101393624,0x11100fa393623,0x10200ed383622,0xf900e5383621,0xf000dd383620,0xef00dc383520,0xe600d438351f,0xdd00cc38351e,0xd300c338351d,0xca00bb38351c,0xc000b238351b,0xb600a938351a,0xab009f383519,0xa10096383518,0x96008b383517,0x8a0081383516,0x7e0075383515,0x7d0075393514,0x710069393513,0x700068393413,0x63005c393512,0x53004d393411,0x41003b393410,0x44003f3a340f,0x2f002a3a340e,0x3a340d,0x3a340c,0x3a340b,0x3b340a,0x3b3409,0x3b3408,0x3c3407,0x3c3406,0x3c3306,0x3d3303]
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
  k < 5556 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5536 : ∀ i : Fin 20, validPacked (5536+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5556) : validPacked i := by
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
  have hh := validCert_5536 ⟨i-5536,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,36,1280,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x2400230022002200210020001f001e001d001c001b001a0019001800170016,0x300030002f002f002e002d002c002b002a0029002800270027002600260025,0x3b003b003a0039003700380037003600360035003500340033003200320031,0x480047004600450044004300430042004100400040003f003e003d003d003c,0x530052005100500050004f004e004e004d004d004c004c004b004a00490049,0x59005900580058005800580057005700560056005600550055005400540053,0x5d005d005c005c005d005c005c005c005c005b005b005b005b005b005a0059,0x600060005f005f005f005f005f005f005f005f005f005e005e005e005d005d,0x65006500650064006400640064006400630062006200620062006200610060,0x6c006b006b006a006900690069006800680068006800670067006700660065,0x77007600760075007500740073007200710071007100700070006f006e006d,0x830082008100800080007f007f007e007e007d007c007b007a007a00790078,0x9100910090008f008e008d008c008b008b008a008900880087008600850084,0x9e009d009d009c009c009b009a009900980097009600950094009300930092,0xaa00aa00a900a800a700a600a500a400a300a300a200a100a100a000a0009f,0xb700b600b500b400b400b300b300b200b100b000af00ae00ad00ad00ac00ab,0xc400c300c200c200c100c000c000bf00be00bd00bd00bc00bb00ba00b900b8,0xd000cf00ce00cd00cd00cc00cb00cb00ca00c900c900c800c700c600c500c4,0xdd00dc00db00da00d900d800d700d600d600d500d400d400d300d200d200d1,0xe700e600e600e500e500e400e400e300e200e200e100e000df00de00de00dd,0xf100f000ef00ef00ee00ee00ed00ed00ec00ec00eb00eb00ea00e900e800e8,0xfb00fb00fa00fa00fa00f900f800f700f700f600f600f500f400f300f200f2,0x10401040103010301020102010201010101010000ff00ff00fe00fd00fd00fc,0x10e010e010d010d010c010b010b010a01090109010801080108010701060105,0x117011601160115011501140113011201120112011101110110010f010f010e,0x11b011b011a011a011a011a0119011901190119011801180118011701170117,0x122012201210120011e011f011e011e011e011d011d011d011c011c011b011b,0x127012701260126012601260125012401250124012301230123012301230122,0x12f012f012e012d012d012d012c012c012a012b012a01290129012901280127,0x137013701370136013501350135013401340133013201310131013101300130,0x14401430142014101410140013f013e013d013c013c013b013a013a01390138,0x153015201510150014f014e014d014c014b014a014901480147014601460145,0x15f015f015e015e015d015c015c015b015a015a015901580157015601550154,0x16e016e016d016c016b016a0169016801670166016501640163016201610160,0x17b017a0179017801770176017601760175017401740173017201710170016f,0x1880187018701860186018501840183018201810180017f017e017d017d017c,0x196019501940193019201910190018f018f018e018d018d018c018b018a0189,0x1a001a0019f019f019e019d019d019c019b019a019901990198019701970196,0x1ac01ab01ab01aa01a901a801a701a601a601a501a501a401a401a301a201a1,0x1b801b701b501b601b501b401b301b201b101b001af01ae01ae01ad01ad01ad,0x1c001c001bf01bf01bf01be01bd01bd01bc01bc01bc01bb01bb01ba01ba01b9,0x1c901c801c801c801c701c601c601c601c501c501c401c301c101c201c101c0,0x1d001cf01cf01ce01ce01ce01cd01cd01cd01cc01cb01cb01cb01ca01ca01c9,0x1d601d601d501d501d501d401d401d301d301d301d301d201d201d101d101d1,0x1dd01dd01dc01dc01db01db01db01da01d901d901d801d801d701d701d701d6,0x1e601e501e501e401e401e301e301e201e201e201e101e001df01df01df01de,0x1f001ef01ee01ed01ec01eb01eb01ea01ea01ea01e901e801e801e701e601e6,0x1fa01f901f801f701f601f601f601f501f501f401f301f201f101f101f101f0,0x203020302020202020102010200020001ff01ff01fe01fe01fd01fd01fc01fb,0x20d020d020c020c020b020a020a020902090208020702060205020502050204,0x218021802170217021602150214021302120212021102110210020f020f020e,0x2260225022402230222022202210220021f021e021d021c021b021a021a0219,0x23302330233023202310230022f022e022d022c022c022b022a022902280227,0x23f023e023d023c023b023b023a023a02390238023702370236017902350234,0x24d024c024b024a024902480247024602450244024302430242024102410240,0x25b025a02590258025702560255025502540253025202510250024f024e024e,0x26a02690268026702660266026502640263026202610260025f025e025d025c,0x276027502740274027302720272027102710270026f026e026d026c026b026a,0x281028002800280027f027f027e027d027c027b027b027a0279027802780277,0x28b028b028a0289028802880288028702860286028602850284028302820282,0x2900290029002900290028f028e028e028e028e028d028d028d028c028c028b,0x295029502940294029402910291029102910291029302920291029002900290,0x29b029a029a0299029802980297029702970296029602960296029602960295,0x2a202a102a102a102a002a0029f029e029e029e029d029c029c029b029b029b,0x2ab02ab02aa02a902a802a702a702a602a602a502a502a402a302a302a202a2,0x2b602b502b502b402b302b302b202b102b002b002af02ae02ad02ac02ac02ab,0x2c302c202c202c102c102c002bf02be02bd02bc02bb02ba02ba02b902b802b7,0x2d002cf02ce02cd02cc02cc02cb02ca02c902c802c702c702c602c502c402c3,0x2dc02db02db02da02d902d802d702d602d502d502d502d402d302d202d102d0,0x2e702e602e602e502e402e402e302e202e200d102e102e002df02de02de02dd,0xbe00bf02f202f102f002f002ef02ee02ed02ed02ec02ec02eb02ea02e902e8,0x2f902f802f702f602f502f402f402f302f300bf00be00be00bd00bd00bd00bd,0x3070306030503040303030203010300030002ff02fe02fd02fc02fb02fb02fa,0x31303120312031103100310030f030e030d030c030b030a0309030903080308,0x32103200320031f031e031d031c031b031a0319031803170316031503140314,0x32e032d032c032b032a03290328032703260326032503250324032403230322,0x33a03390338033703360335033503340334033303330333033203310330032f,0x34503450344034303420342034103400340033f033f033e033d033d033c033b,0x34d034d034c034b034b034a034a034903490348034803470346034603460345,0x35303530352035203510351035103510350034f034f034f034e034e034e034e,0x356035603550355035503550355035403540354035403540354035403540353,0x35c035b035a035a035a03590359035703570357035703570358035703570356,0x3620361036103610360036003600360035f035e035e035e035d035d035c035c,0x36a036a036a0369036803670367036603650365036503640364036403630362,0x37503740374037303720371037103700370036f036e036d036d036c036b036b,0x380037f037f037e037e037d037d037c037c037b037a03790378037703770376,0x38d038c038b038a038903890388038703860385038403830382038203810381,0x39b039a039903980397039603950394039303920392039103900390038f038e,0x3a903a803a703a603a503a403a303a203a103a103a0039f039e039d039d039c,0x3af03ae03ae000403ad00020002000100000000000003ac03ac03ab03aa03aa,0x3bc03bb03bb03ba03b903b803b703b603b503b403b303b203b203b103b003b0,0x3c703c603c603c503c503c403c303c303c203c103c103c003bf03be03bd03bd,0x3d203d103d103d003cf03cf03ce03ce03cd03cc03cb03ca03ca03c903c803c8,0x3db03da03da03da03d903d803d803d703d603d503d503d403d403d303d303d2,0x3e603e603e503e503e403e303e303e203e203e103e003e003df03de03dd03dc,0x3f003ef03ef03ee03ee03ed03ec03ec03eb03ea03e903e903e803e703e703e7,0x3f903f803f803f703f703f703f603f503f503f403f303f303f203f203f103f0,0x4010400040003ff03fe03fe03fe03fd03fd03fc03fc03fb03fa03fa03fa03f9,0x408040804080407040704070406040504040403040304020402040204010401,0x40d040d040d040c040c040c040c040b040b040b040b040a040a040904090409,0x4110411041104100410041004100410040f040f040f040f040e040e040e040e,0x419041804180417041704160416041504150414041404140413041304120412,0x421042104210420041f041f041f041e041e041d041d041c041c041c041b041a,0x42b042b042b042a042904280427042704260426042504250424042304220422,0x4360435043504340433043304320432043104300430042f042e042d042d042c,0x440043f043f043e043d043d043c043b043b043a043a04390438043804370436,0x44d044c044c044b044a04490448044704460446044504440443044204420441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x4680467046604660465046404640463046204610460045f045e045d045c045c,0x474047304730472047204710470046f046e046d046d046c046b046a04690469,0x480047f047f047e047e047d047d047c047b047a047904780477047604760475,0x48b048a048a0489048804870487048604860485048404840483048204810481,0x4940494049304920492049104910490048f048e048e048d048d048c048c048b,0x49a049b049a0499049904980498049804980497049704960496049504950495,0x4a204a104a104a104a104a004a004a004a0049f049f049e049e049d049d049c,0x4a604a604a604a504a504a504a504a404a404a404a404a404a404a304a304a2,0x4ab04ab04ab04aa04aa04aa04a904a904a904a804a804a804a804a704a604a6,0x4b204b204b204b104b104b104b004af04ad04ae04ad04ac04ac04ac04ac04ab,0x4ba04ba04ba04b904b904b804b804b704b604b604b604b504b504b404b304b3,0x4c404c304c204c104c004bf04bf04bf04be04be04be04bd04bd04bc04bc04bb,0x4cc04cb04cb04ca04c904c904c903e603e604c804c704c704c604c504c504c4,0x4d704d604d504d404d304d204d204d104d104d004d004cf04ce04ce04cd04cd,0x4e204e104e104e004e004df04df04de04dd04dc04dc04db04da04da04d904d8,0x4ee04ed04ed04ec04eb04ea04e904e904e804e704e604e504e404e404e304e3,0x4f904f804f804f704f604f504f504f404f304f304f204f104f104f004f004ef,0x5030503050205010501050004ff04fe04fd04fc04fb04fb04fa04f9]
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

def localPhase1 : Phase := ⟨329,37,1280,64⟩
def refs1 : Array ℕ := #[0xb000a0009000903b10007000703af00050004000403ad0002000200010000,0x50a00140014050900130508050700110506000f000f0505000d05040504000b,0x512002405110511051000200020050f001d001d001b050e050d050c050b0016,0x51c0030051b051b051a0519002d0518002a0517051605150515051405140513,0x525003b0524052305220521003705200036051f051f051e051d003300330031,0x49052a0046004605290044004400420042052800400040052705260526003d,0x52c0052005100510051004f004f004f004d004d004d004d004b004b052b0049,0x5a00590058005800580058005800570056005600560056005600540054052c,0x5c005c005c005c005c005c005c005c005c005b005b005b005b005b005a005a,0x610061052d005f005f005f005f005f005f005f005f005f005f005f005c005c,0x53005300065052f052f052f052f00640064052e052e052e0062006200610061,0x534006c006c0533006a006a006a053205320532053205310531053100660530,0x53c00770077053b053a053900740538007200720072053705360535006e006e,0x8405450544054305430542054205410540053f007d053e007b007b053d0079,0x54f054f054e0090054d008e054c054b054a0549008a05480088054705470546,0x5590558009d0557009c05560555055405530097009705520095055105510550,0x56000aa00a900a900a7055f055e00a4055d055d00a2055c055c055b055b055a,0xb700b600b500b400b4056500b300b20564056300af00ae056200ad00ac0561,0x56600c300c200c200c100c000c000bf00be00bd00bd00bc00bb00ba00b900b8,0x2e202e3056b056a056a056905680568056700c900c900c800c700c600c50566,0x577057605750575057405730572057105710570056f056f056e056d056d056c,0x580057f057f057e057e057d057d057c057b057b057a057a0579057805780577,0x58c058c058b058b058a058a0589058805870587058605850584058305820581,0x5960596059505950595059405930592059105900590058f058e058d058d058d,0x5a105a105a005a0059f059e059e059d059c059b059a059a0599059805980597,0x5aa05aa05a905a805a705a605a605a605a505a505a505a405a405a305a205a2,0x5af011801180118011705ae05ad05ac05ac05ac01130113011305ab05ab05ab,0x5b205b205b105b105b105b1011b011b011b011b05b005b005b005af05af05af,0x5b905b905b905b805b605b705b605b505b505b505b505b505b405b305b205b2,0x5be05be05bd05bd05bd05bd05bc05bc05bc05bc05bb05bb05bb05bb05ba05b9,0x12f05c505c405c305c305c305c205c2012b05c105c105c005c005c005bf05be,0x1370137013705c901350135013505c805c80133013205c705c705c705c605c6,0x1440143014201410141013f013f013e013c013c013c05cb013a013a013905ca,0x15301520151014f014f014d014d014c014b014a014901480147014601460145,0x15f015f015e015e015d015c015c015b015a015a015901580158015601550154,0x16e016e016d016c016b016a0169016801670166016501640163016201610160,0x17b017a0179017801770176017601760175017401740173017201710170016f,0x5ce018701870186018601850184018301820181018005cd017e017d017d05cc,0x5d60195019405d5019205d405d3018f05d2018e018d05d1018c05d005cf0189,0x5dd05dd05dc05dc019e05db05db019b019b05da05d905d905d805d705d70196,0x5e805e705e705e605e605e505e405e305e305e205e205e105e105e005df05de,0x5f105f005ef05ef05ef05ee05ee05ed05ed05ec05eb05ea05ea05e905e905e9,0x5fa05fa05f905f905f905f805f705f705f605f605f605f505f505f405f305f2,0x60406040603060306020602060106010600060005ff05fe05fc05fd05fc05fb,0x1d3060906080608060706070607060701cf0606060606050605060506050604,0x1d901d801d801d801d701d701d701d601d601d501d501d501d401d401d401d3,0x60e060e060e060e060d060d01dd01dd060c060b060b060b060a060a01d901d9,0x6150614061306130613061206120612061106110611061006100610060f060f,0x61f061d061e061d061c061b061b061a06190619061806180617061606160615,0x628062706270626062506250625062406240623062206220621062106210620,0x631063106300630062f062f062e062e062d062d062c062c062b062b062a0629,0x63b063b063a063a063906380638063706370636063506340633063306330632,0x2180218064206420641021502140640063f063f063e063e0210063d063d063c,0x648022502240647022202220221021f021f021e06460645021b064406440643,0x64902330233023202310230022f022e022d022c022c022b022a022802280227,0x23f023e023d023c023b023b023a023a02390238064a02370236017902350234,0x24d024c024c024a02490248064e02460245064d064c02430242064b02410240,0x25b025a06510258025702560256025506500253025302510250024f064f024e,0x26a02690268026702660266026502640263026202610260025f025e025d025c,0x276027502740274027302720272027102710270026f026e026d026c026b026a,0x281028002800280027f027f027e027d027c027b027b027a0279027802780277,0x28b028b028a0289028802880288028702860286028602850284028302820282,0x654065406540654065406530652065206520652028c028c028c028c028c028b,0x296029606560656065606560294029402940294065502940291065406540654,0x29c029c029b0658065806580657065706570657065702970297029702970297,0x65f065e065e065d065d065d065c065c029f029f065b065a065906590659029c,0x66a066906680667066606650664066402a70663066306620661066106600660,0x67406730673067206710670066f066e066d066d066c066c066b066b066b066a,0x67f067e067d067c067c067b067b067a067a0679067806770676067606750675,0x68d068c068b068a068906880687068706860686068506840683068206810680,0x69802dc02dc069706960695069406930692069106910690068f068e068e068d,0x6a102e602e602e506a006a0069f069e02e2056c069d069c069b069a069a0699,0xba06a706a606a502f002f002ef02ee02ed02ed02ec02ec02eb06a406a306a2,0x2f902f8056606a902f502f402f402f302f300bf00be00be00bd00bd00bd06a8,0x6b00306030606af06ae030206ad06ac06ac02ff02fe02fe06ab06aa02fb02fa,0x6ba06b906b906b806b706b706b6030f06b506b4030b06b306b2030906b106b1,0x6c706c606c506c506c406c306c306c206c206c106c006bf06be06bd06bc06bb,0x6d306d206d106d106d006d006cf06ce06cd06cd06cc06cb06ca06c906c806c8,0x6dd06dc06db06db06da06da06da06d906d906d806d806d706d606d406d506d4,0x6e706e706e606e506e406e406e306e3034106e206e206e106e006df06df06de,0x6ed06ec06eb06eb06eb06ea06ea06ea034a034a034a06e906e906e9034706e8,0x354035406ef06ef06ef03520352035206ee06ee06ee035003500350034f034f,0x6f106f106f006f006f006f006f006f003550355035503550355035503550355,0x35c035b035a035a035a035903590357035703570357035703570357035706f1,0x3620361036103610360036003600360035f035e035e035e035d035d035c035c,0x36a036a036a0369036803670367036603650365036503640364036403630362,0x37503740374037303720371037103700370036f036e036d036d036c036b036b,0x6f4037f037f037e037e037d037d06f3037c06f2037a03790378037703770376,0x38e038c038c038a06f8038906f70387038703850385038306f6038206f50381,0x6fc039a0399039806fb039603950394039403920392039106fa039006f9038e,0x3a903a803a703a603a503a403a403a206fe03a106fd039f039f039d039d039c,0x3af03ae03ae000403ad00020002000100000000000003ac03ac03ab03aa03aa,0x70003bb03bb03ba06ff03b803b703b603b403b403b303b2000903b103b00007,0x708070707070706070607050704070403c207030703070203be03be03bd0701,0x7140713071307120711071107100710070f070e070d070c070c070b070a0709,0x71d071c071c071c071b071a071a071a07190718071807170717071607160715,0x7270726072507250725072407240723072307220722072207210720071f071e,0x72f072e072e072e072d072c072c072b072a072a072907290729072807280728,0x73a073907390738073807370736073607350735073407330733073207310730,0x403040304030402073f073e073e073e073d073d073d03fe073c073b073b073b,0x743040a040a040a040904090742040904080741074007400740040604060406,0x74a074907490748074807470747074707460746074607450744074407440743,0x75007500750074f074e074e074e074e074d074c074c074c074b074a074a074a,0x759075807580757075607550755075407540753075307530752075207510751,0x7620762076207610760075f075f075e075e075d075d075c075c075c075b075a,0x76b076b076b076a042807690768076807670767076607650764076407630763,0x77404350773077204330771077007700431076f076f042e076e076d076d076c,0x77a043f043f0779043d0778043c07770777043a077604390438077504370774,0x44d044c044c044b044a0448044804470446077c0445044404430442077b0441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x4680467046604660465077d04640463046204610460045f045e045d045c045c,0x474047304730472047204710470046f046e046d046d046c046b046a04690469,0x48007810781047e0780047d047d077f047b04790479047804770476077e0475,0x786048a07850488048807840784048604860783048404840482048204810782,0x78c078c0492078b078b078a078a048f048f0789078907880788048c07870786,0x79207930792079107910790079007900790078f078f078e078e078d078d078d,0x79b079a079a079a079907980798079807980797079707960796079507950794,0x7a007a0079f079f079f079f079f079e079d079d079d079d079c079b079b079b,0x4ad04ad04ad04ac04ac04ac04ab04ab04ab04ab04aa04aa04aa04a907a007a0,0x7a507a407a407a404b304b304b307a307a307a207a107a104af04af04af04af,0x7ac07ab07ab07aa07a907a907a807a807a707a707a707a707a607a607a507a5,0x7b507b407b307b307b207b207b107b107b007b007b007af07ae07ae07ad07ac,0x7bc07bb07bb07ba07b907b907b90727072607b807b803e703e807b707b707b6,0x7c807c707c607c607c507c407c307c207c207c107c007c007bf07be07bd07bd,0x7d207d107d107d007d007cf07cf07ce07cd07cd07cd07cc07cb07cb07ca07c9,0x7dd07dc07dc07db07da07d907d807d807d707d607d607d507d407d407d307d3,0x4f904f807e507e407e307e207e207e104f304f304f207e007e007df07df07de,0x50303ac05020501050107e704ff04fe04fd04fc07e607e604fa04f9]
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

def localPhase2 : Phase := ⟨293,73,1344,64⟩
def refs2 : Array ℕ := #[0x7f507f407f307f207f107f007ef07ee07ed07ec07ec07eb07ea07ea07e907e8,0x8020801080007ff07ff07fe07fd07fd07fc07fb07fa07f907f807f707f707f6,0x80f080e080d080d080c080b080a080908080808080708060805080408040803,0x81c081b081a0819081808170817081708160815081408130812081108110810,0x82a08290828082708260825082508240823082208210820081f081f081e081d,0x833083208320832083108310830082f082f082e082e082e082d082c082b082b,0x83c083b083b083b083a08390839083808370837083608360835083408330833,0x8410841084008400840083f083f083f083e083e083d083d083d006700660066,0x844084408440844084408440844084408440843084308430843084208410841,0x848084708460845084508450845084508450845084508450845084508440844,0x84d084d084c084b084b084b084a084a084a0849084908470847084708470848,0x8550855085508540854085308520851085108510850084f084f084f084e084d,0x85d085d085d085c085c085b085a085908590859085808570857085608560856,0x86a0869086808670866086508640863086208610860085f085f085f085e085e,0x8760875087408730872087208710870086f086e086e086d086d086c086b086a,0x884088308820881088108800880087f087e087d087c087b087a087908780877,0x890088f088e088e088d088c088b088a08890889088808870887088608860885,0x89e089d089c089b089b089a0899089808970896089508940893089308920891,0x8aa08a908a808a808a708a608a608a508a408a308a308a308a208a108a0089f,0x8b408b308b308b208b208b108b008b008af08ae08ae08ad08ac08ab08ab08aa,0x8bf08be08bd08bd08bc08bb08bb08ba08ba08b908b808b808b708b608b608b5,0x8cb08ca08c908c808c808c708c708c608c508c508c408c308c208c108c008bf,0x8d408d308d208d208d108d108d008d008cf08cf08ce08ce08cd08cc08cc08cc,0x8de08de08dd08dd08dd08dc08dc08db08da08d908d808d808d708d608d508d5,0x8ea08ea08e908e808e608e708e608e508e508e408e308e308e208e108e008df,0x8f308f208f208f208f108f108f108f008ef08ef08ee08ee08ed08ec08ec08eb,0x8fb08fb08fa08f908f908f808f708f708f708f608f608f608f508f408f308f3,0x90209010901090109010900090008ff08ff08fe08fd08fd08fc08fc08fc08fc,0x907090709060906090509050904090409040904090409040903090309020902,0x90d090d090c090c090c090c090a090b090b090a090909090909090909080907,0x9150915091409130912091209110911091009100910090f090f090f090e090d,0x91e091e091e091d091c091c091c091b091b091a091909180918091709160916,0x92909280927092609260925092509240923092309230922092109210920091f,0x933093309320931093109300930092f092e092d092c092c092b092a092a0929,0x943094209410940093f093e093d093c093b093a093909380937093609350934,0x95109510950094f094e094d094c094b094a0949094809470946094509450944,0x95f095f095e095d095c095b095a095a09590958095709560955095409530952,0x96d096c096b096a096a09690968096809670966096509640963096209610960,0x97b097a09790978097709760975097409730972097109710970096f096f096e,0x9870986098509850984098309830982098209810980097f097e097d097c097b,0x99109900990098f098f098e098e098d098d098c098c098b098a098909890988,0x999099909980998099809970997099609960995099509940993099209920992,0x9a009a0099f099f099f099e099e099e099d099d099d099c099c099b099a099a,0x1c901c801c801c801c701c601c601c601c501c401c401c401c201c209a109a0,0x9a409a301cf09a209a201ce01cd01cd01cd01cb01cb01cb01cb01ca01ca01c9,0x9ab09aa09a909a909a909a809a809a809a709a709a609a609a609a509a509a5,0x9b409b409b309b309b309b209b109b009af09af09ae09ae09ae09ad09ac09ab,0x9be09bd09bc09bc09bb09ba09b909b909b909b909b809b709b609b609b609b5,0x9c509c409c409c409c309c309c209c109c109c109c009c009c009bf09be09be,0x9d009d009cf09ce09cd09cd09cc09cb09cb09c909ca09c909c809c709c709c6,0x9da09da09d909d909d809d809d709d609d509d409d309d309d209d209d109d1,0x9e409e409e309e309e209e109e109e009e009df09df09de09dd09dd09dc09db,0x9f009f009ef09ef09ee09ed09ec09eb09ea09e909e809e809e709e609e609e5,0x9fe09fd09fc09fb09fa09fa09f909f809f709f609f609f509f409f309f209f1,0xa0c0a0b0a0b0a0a0a090a080a070a060a050a040a040a030a020a010a0009ff,0xa1b0a1a0a190a180a170a170a160a150a140a130a120a110a100a0f0a0e0a0d,0xa280a270a270a260a250a240a230a220a220a210a200a1f0a1e0a1d0a1d0a1c,0xa360a350a340a330a320a310a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a29,0xa450a440a430a420a410a410a400a3f0a3e0a3d0a3c0a3b0a3a0a390a380a37,0xa500a4f0a4e0a4e0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a460a460a45,0xa5a0a590a590a590a580a580a570a570a560a550a550a540a530a520a520a51,0xa630a630a630a620a610a610a610a600a5f0a5f0a5e0a5d0a5c0a5b0a5b0a5b,0xa6a0a6a0a690a690a690a680a680a670a670a670a660a660a660a650a640a63,0xa6e0a6d0a6d0a6d0a6d0a6d0a6c0a6c0a6c0a6c0a6c0a6c0a6c0a6b0a6a0a6b,0xa730a730a720a710a710a710a700a700a700a700a6f0a6e0a6e0a6e0a6e0a6e,0xa7b0a7a0a790a790a790a780a770a770a760a760a760a750a740a740a730a73,0xa860a850a850a840a830a820a810a810a800a7f0a7f0a7e0a7d0a7c0a7c0a7c,0xa900a8f0a8f0a8e0a8d0a8c0a8c0a8b0a8a0a8a0a890a890a880a880a870a86,0xa9c0a9b0a9a0a990a990a980a980a970a960a950a940a930a920a920a910a91,0xaa90aa80aa70aa60aa50aa40aa30aa30aa20aa10aa00aa00a9f0a9e0a9d0a9c,0xab50ab40ab40ab30ab20ab10ab00aaf0aae0aae0aae0aad0aac0aab0aaa0aa9,0xac00abf0abf0abe0abd0abd0abc0abb0abb0aba03050ab90ab80ab70ab70ab6,0xacc0acb0acb0aca0ac90ac90ac80ac70ac60ac60ac50ac40ac30ac20ac20ac1,0xad60ad50ad50ad40ad30ad20ad20ad10ad10ad00acf0acf0ace0ace0acd0acd,0xae30ae20ae10ae00adf0ade0ade0add0add0adc0adb0adb0ada0ad90ad80ad7,0xaf00aef0aee0aed0aec0aec0aeb0aea0ae90ae80ae70ae60ae50ae50ae40ae4,0xafc0afb0afa0afa0af90af80af80af70af70af60af50af40af30af30af20af1,0xb070b070b060b060b050b050b040b030b020b010b000aff0afe0afe0afd0afd,0xb140b130b120b110b100b0f0b0f0b0e0b0e0b0d0b0c0b0b0b0a0b090b080b08,0xb200b200b1f0b1e0b1d0b1d0b1c0b1b0b1b0b1a0b190b180b170b170b160b15,0xb280b270b270b260b260b250b250b240b240b240b230b220b210b210b210b20,0xb2e0b2e0b2e0b2e0b2d0b2d0b2d0b2d0b2c0b2c0b2b0b2b0b2b0b290b2a0b29,0xb2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2e0b2e,0xb340b330b330b330b330b320b320b310b310b310b300b310b310b300b300b2f,0xb3b0b3a0b3a0b3a0b380b380b390b380b370b360b360b360b350b350b340b34,0xb440b440b430b420b410b400b400b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3c0b3b,0xb4f0b4e0b4e0b4d0b4c0b4b0b4b0b4a0b4a0b490b480b470b470b460b450b45,0xb5b0b5a0b590b580b580b570b570b560b560b550b550b540b530b520b510b50,0xb680b670b670b660b650b640b630b620b610b600b600b5f0b5e0b5d0b5c0b5c,0xb770b760b750b740b730b730b720b710b700b6f0b6e0b6d0b6c0b6b0b6a0b69,0xb850b840b840b830b820b810b800b7f0b7e0b7e0b7d0b7c0b7b0b7a0b790b78,0xb8f0b8e0b8e0b8d0b8c0b8b0b8b0b8a0b890b890b890b880b880b870b860b86,0xb9c0b9b0b9b0b9a0b990b980b980b970b960b960b950b940b930b920b910b90,0xba70ba60ba60ba50ba50ba40ba30ba30ba20ba10ba10ba00b9f0b9f0b9e0b9d,0xbb30bb20bb10bb00baf0baf0bae0bae0bad0bac0bac0bab0bab0baa0ba90ba8,0xbbc0bbb0bbb0bbb0bba0bb90bb80bb80bb70bb60bb60bb50bb50bb40bb40bb3,0xbc60bc60bc50bc50bc50bc40bc30bc20bc20bc10bc00bc00bbf0bbe0bbd0bbd,0xbcf0bce0bce0bcd0bcd0bcc0bcb0bcb0bca0bca0bc90bc90bc90bc80bc70bc7,0xbd60bd50bd40bd40bd40bd40bd30bd30bd20bd20bd10bd00bd00bd00bcf0bcf,0xbdf040404040bde0bdd0bdc0bdb0bdb0bda0bda0bd90bd90bd80bd80bd70bd7,0xbe50be50be40be40be40be30be30be20be20be20be10be10be10be104050be0,0xbec0bec0beb0bea0bea0bea0be90be90be90be90be80be70be60be60be60be5,0xbf20bf20bf20bf10bf10bf10bf00bf00bef0bef0bee0bee0bed0bed0bec0bec,0x7590759075907570757075707570bf70bf70bf60bf50bf50bf40bf40bf40bf3,0xbf90bf90bf90bf8075f075f075f075e075e075d075d075c075c075c075a075a,0x76b076b076b076a076907690768076807670bfa076507650764076407630763,0x77407730773077207710771077007700bfc076f076f076e076e076d076d0bfb,0x77a043f0bfd077907780778043c077707770776077604390775077504370774,0x44d044c044c044b044a0448044804470446077c044504440443077b077b0441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x468046704660bff0465046404640463046204600460045f045e0bfe045c045c,0xc050c040c0304720c0204710470046f046e046d046d0c01046b046a04690c00,0xc0d0c0c0c0c0c0b0c0b0c0a0c0a0c090c080c070c07047704770c060c060475,0xc180c170c170c160c150c140c140c130c130c120c110c110c100c0f0c0e0c0e,0xc220c220c210c210c210c200c1f0c1e0c1e0c1d0c1d0c1c0c1b0c1a0c1a0c19,0xc2c0c2c0c2b0c2a0c290c280c280c270c270c260c250c240c240c230c230c23,0xc330c320c320c320c320c310c310c310c310c2f0c2f0c300c2f0c2e0c2d0c2d,0xc380c390c380c370c370c370c370c360c360c360c350c350c350c340c340c33,0xc3e0c3e0c3e0c3d0c3d0c3d0c3d0c3c0c3c0c3c0c3c0c3b0c3b0c3b0c3a0c38,0xc450c440c430c430c420c420c420c410c410c410c400c400c400c400c3f0c3f,0xc4c0c4b0c4b0c4a0c4a0c4a0c490c490c480c480c470c460c460c460c440c45,0xc570c560c550c540c530c520c510c510c500c4f0c4f0c4e0c4e0c4e0c4d0c4c,0xc610c610c600c5f0c5e0c5d0c5d0c5c0c5c0c5b0c5a0c5a0c590c590c580c57,0xc6c0c6b0c6a0c6a0c690c680c670c660c660c650c640c640c630c630c620c62,0xc780c770c760c750c750c740c730c720c710c710c710c700c6f0c6e0c6d0c6d,0xc820c810c810c800c7f0c7f0c7e0c7e0c7d0c7c0c7c0c7b0c7a0c7a0c790c79,0xc8f0c8e0c8e0c8d0c8c0c8b0c8b0c8a0c890c890c880c870c860c850c840c83,0x7e807e80c9a0c990c980c970c970c960c950c940c930c920c910c910c900c8f]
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

def localPhase3 : Phase := ⟨366,36,1280,64⟩
def refs3 : Array ℕ := #[0xb0c9b03b2000903b10007000703af00050004000403ad0002000200010000,0x50a0c9f0c9f0509050905080507050705060c9e000f05050c9d050405040c9c,0xca805120ca705110ca60ca50ca5050f0ca4001d0ca30ca2050d0ca1050b0ca0,0xcb1051c0cb00cb00caf051905190cae0cad0cac05160cab05150caa0caa0ca9,0xcbb05250cba0cb90cb80cb705220cb605200cb50cb50cb40cb3051d051d0cb2,0x52b052a0cbe0cbe0529052905290cbd0cbd05280528052805270cbc0cbc0526,0x52c0cc30cc2005100510cc10cc1004f0cc00cc00cc0004d0cbf004b052b052b,0x5a005a0058005800580058005800580cc500560056005600560cc40cc4052c,0x5c005c005c005c005c005c005c005c005c005b005b005b005b005b005a005a,0x610061052d052d052d052d005f005f005f005f005f005f005f005f005c005c,0xcc8053005300cc70cc7052f052f052f052f052e052e052e052e052e0cc60061,0xccc053405340ccb0533053305330cca0cca0cca05320cc90cc90531083c0cc8,0xcd3053c053c0cd2053b0cd10cd10cd00cd0053805380ccf05370cce0ccd0ccd,0xcdc0cdb0cda0cd90cd90cd80cd80cd705410cd6053f0cd5053e053e0cd4053d,0xce50ce40ce3054e0ce2054d0ce10ce0054b0cdf05490cde05480cdd0cdd0cdc,0xcef055805580cee05570ced0cec0ceb0cea0ce90ce90ce805520ce705510ce6,0x56005600cf700a90cf60cf5055e0cf40cf3055d0cf20cf1055c0cf00cf0055a,0xb700b700b500b400b40565056500b2056405630cf900ae056205620cf80561,0x56600c300c200c200c102f302f300bf00be00bd00bd00bc00bb00ba00b900b8,0x69e069f0d020d01056a0d0005680cff0cfe0cfd0cfd02ea0cfc0cfb0cfa0566,0xd0e0d0d0d0c0d0c0d0b0d0a0d090d080d080d070d060d060d050d040d040d03,0xd180d170d170d160d160d150d150d140d130d120d110d110d100d0f0d0f0d0e,0xd220d220d210d200d1f0d1f0d1e0d1e0d1d0d1d0d1c0d1c0d1b0d1a0d190d19,0xd2c0d2c0d2b0d2b0d2b0d2a0d290d280d270d260d260d250d240d230d230d23,0xd360d360d360d350d340d330d330d320d310d300d2f0d2e0d2e0d2d0d2d0d2d,0xd3f0d3f0d3e0d3d0d3c0d3b0d3b0d3b0d3a0d3a0d3a0d390d390d380d370d37,0x5b005b005b005b005af0d430d420d410d410d4105ad05ad05ad0d400d400d40,0xd460d460d460d460d4605b205b205b205b205b10d450d450d450d440d440d44,0xd4c0d4c0d4c0d4b0d490d4a0d490d490d490d490d4905b60d480d480d470d47,0xd500d500d4f0d4f0d4f0d4f0d4e0d4e0d4e0d4e0d4d0d4d0d4d0d4d0d4d0d4c,0x5c505c50d560d550d550d550d540d5405c10d530d530d520d520d520d510d50,0xd5d0d5d0d5d05c90d5c0d5c0d5c05c80d5b0d5a0d5905c705c70d580d570d57,0x14401430d6301410d62013f013f0d61013c013c0d6005cb013a0d5f0d5e05ca,0x15301520151014f014f014d014d014c014b014a014901480147014601460144,0x15f015f0d64015e015d015c015c015b015a015a015901580158015601550154,0x16e016e016d016c016b016a0169016801670166016501640163016201610160,0x17b017a0179017701770176017601760175017401740173017201710170016f,0x5ce01870d6601860d6501850184018301820181018005cd017e017d017d05cc,0x5d60d6a0d6905d50d6805d405d305d205d2018e05d105d1018c05d005cf0d67,0xd720d720d710d710d700d6f0d6f0d6e0d6e0d6d0d6c0d6c05d80d6b0d6b05d6,0xd7d0d7c0d7c0d7b0d7b0d7a0d790d780d780d770d770d760d760d750d740d73,0xd860d850d840d840d840d830d830d820d820d810d800d7f0d7f0d7e0d7e0d7e,0xd8f0d8f0d8e0d8e0d8e0d8d0d8c0d8c0d8b0d8b0d8b0d8a0d890d880d880d87,0xd960d960d960d960d950d950d950d950d940d940d940d930d910d920d910d90,0x1d50d9c0d9c0d9c0d9b0d9b0d9b060906090d9a0d990d990d980d980d980d97,0x60b060b060b060a060a060a01d901d901d801d801d801d701d701d701d601d6,0xda10da10da10da00da00d9f0d9f0d9f0d9e0d9e0d9e0d9d0d9d060c060c060c,0xda90da80da80da80da70da60da60da50da50da50da40da30da20da20da20da2,0xdb30db10db20db10db00daf0dae0dad0dad0dac0dab0dab0dab0daa0daa0daa,0xdbb0dba0dba0db90db80db80db80db70db70db60db50db50db40db40db40db3,0xdc40dc40dc30dc30dc20dc20dc10dc10dc00dc00dbf0dbf0dbe0dbe0dbd0dbc,0xdce0dce0dcd0dcd0dcc0dcb0dcb0dca0dca0dc90dc80dc70dc60dc60dc60dc5,0xdd80dd806420dd70dd60dd50dd406400dd30dd30dd20dd20dd10dd00dd00dcf,0x64802250224064702220dde0ddd021f0ddc0ddb064606450dda064406440dd9,0x64902330233023202310230022f022e022d022c022c022b022a022802280227,0x23f023e0de0023c023b023b0ddf023a02390238064a02370236017902350234,0xde3024c024c024a0de20248064e02460246064d064c02430de1064b064b0240,0x25b025a06510258025702560256025506500253025302510de4024f064f024e,0x26a02690268026702660266026502640263026202610260025f025e025d025c,0x276027502740274027302720272027102710270026f026e026d026c026b026a,0x281028002800280027f027f027e027d027c027b027b027a0279027802780277,0xde60de60289028902880de50de5028602860286028602850284028302820282,0xdea0dea0dea0dea0dea0de90de80de80de80de80de70de70de70de70de70de6,0x65706570dee0ded0ded0ded0ded0ded065606560dec065606560deb0deb0dea,0x65a065906590df20df10df10df00df00df00def0def0def0def0def06570657,0xdf90df80df80df70df7065e0df60df60df50df50df40df30df30df3065a065a,0xe040e030e020e010e010e000dff0dff06650dfe0dfe0dfd0dfc0dfb0dfa0dfa,0xe0d0e0d0e0d0e0c0e0b0e0a0e090e080e070e070e060e060e050e050e050e04,0xe180e170e170e160e150e140e140e130e130e120e110e100e0f0e0f0e0e0e0e,0xe250e240e230e220e210e210e200e1f0e1e0e1d0e1c0e1c0e1b0e1a0e190e18,0xe2e0698069800d800d90e2d0e2c0e2b0e2a069206920e290e280e270e270e26,0x6a10e350e350e340e330e33069f069e069e0d030e320e31069b0e300e300e2f,0xba06a706a606a50e3a0e3a0e390e380e370e370e360e3602eb06a406a306a2,0x2f902f8056606a90e3b00c102f402f302f300bf00be00be00bd00bd00bd06a8,0x6b00e420e420e4106ae0e400e3f06ac06ac0e3e0e3d0e3d06ab06aa06aa0e3c,0xe4d0e4c0e4c0e4b0e4a0e4a0e4906b60e480e470e460e450e4406b20e430e43,0xe590e580e5806c60e570e560e560e550e540e530e520e510e500e4f0e4e06bc,0xe650e640e630e620e610e600e5f0e5f0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e5a,0xe730e720e710e700e6f0e6e0e6e0e6d0e6c0e6b0e6a0e6a0e690e680e670e66,0xe7a0e7a0e790e7806e506e50e770e760e760e750e750e750e740e740e740e73,0xe810e810e800e7f0e7f0e7e0e7d0e7d0e7d06ea06ea0e7c0e7b0e7b0e7b0e7a,0x35503550e830e830e830e8306ef06ef0e820e820e8206ee06ee06ee06ee0350,0x6f106f106f006f006f006f006f006f006f006f006f006f006f006f003550355,0x35c035b035a035a035a035903590357035703570357035703570357035706f1,0x3620361036103610360036003600360035f035e035e035e035d035d035c035c,0x36a036a036a0369036803670367036603650365036503640364036403630362,0x37503740374037303720371037103700370036f036e036d036d036c036b036b,0x6f40e870e870e86037e0e850e8506f306f306f20e8403790379037703770376,0x38e0e8c038c0e8b06f806f806f70e8a03870e8903850e8806f606f606f506f5,0x6fc0e9303990e9206fb0e9103950e9003940e8f03920e8e06fa06fa06f90e8d,0x3a903a803a803a60e9703a403a403a206fe03a106fd0e96039f0e95039d0e94,0x3af03ae0005000403ad00020002000100000000000003ac03ac03ab03aa03aa,0x7000e9a0e9a0e9906ff03b803b70e9803b403b403b30009000903b103b00007,0xea20ea10ea10ea00ea00e9f0e9e0e9e0e9d070307030e9c0e9b0e9b07010701,0xead0eac0eac0eab0eaa0eaa0ea90ea90ea80ea70ea60ea50ea50ea407090ea3,0xeb60eb50eb50eb50eb40eb30eb30eb30eb20eb10eb00eaf0eaf0eae0eae0ead,0xebf0ebe0ebd0ebd0ebd0ebc0ebc04cc04cc0ebb0ebb0ebb0eba0eb90eb80eb7,0xec80ec70ec70ec70ec60ec50ec50ec50ec40ec40ec30ec20ec20ec10ec00ec0,0xed10ed00ed00ed00ecf0ecf0ece0ecd0ecd0ecc0ecb0ecb0eca0eca0ec90ec8,0x7410740074007400ed40ed40ed40ed30ed3073f073f073f0ed20ed20ed20ed1,0x745074507450744074407440ed6074307430ed50ed50ed50742074207420741,0xedb0edb0edb0eda0eda0eda0ed90ed90ed90ed907480ed80ed80ed70ed70ed7,0xee10ee10ee10ee00edf0edf0edf0edf0ede0ede0edd0edd0edc0edc0edc0edb,0xee90ee80ee80ee70ee70ee60ee60ee50ee50ee40ee40ee40ee30ee20ee20ee2,0xbf90ef10ef10ef00eef0eef0eef0eee0eee0eed0eed0eec0eec0eec0eeb0eea,0x76b0ef80ef80ef707690ef60ef50ef50bfa0bfa07650ef40ef30ef30ef20ef2,0x7740773077307720771077107700efb0bfc0efa0efa076e076e0ef90ef90bfb,0x77a043f0bfd077907780778043c07770777077607760efd077507750efc0774,0x44d044c044c044b044a0448044804470446077c044504440443077b077b0441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x4680467046604660465077d04640463046204610460045f045e045d045c045c,0xc05047304730472047204710470046f046e046d046d046c046b046a04690469,0x48007810781047e0780047d0efe077f047b04790479047704770476077e0475,0xf03078507850f020f02078407840f010f01078304840f0004820eff07820782,0xf090f09078b078b0f080f070f070f060f0607890f050f040f04078707870f03,0xf100f110f100f0f0f0f0f0d0f0d0f0e0f0d0f0c0f0c0f0b0f0b0f0a0f0a0f0a,0xf1a0f190f180f180f180f170f170f170f170f160f160f150f150f140f130f12,0xf1d0f1d0f1c0f1c0f1c0f1c07a00f1b0f1b0f1b0f1b0f1b079e0f1a0f1a0f1a,0x7a107a107a107a104af04af04af04ad04ad04ad04ac04ac04ac04ac0f1d0f1d,0xf230f230f220f2207a507a507a50f210f200f1f0f1e0f1e0f1e07a307a307a3,0xf2b0f2a0f2a0f290f280f280f2807aa0f270f260f260f260f250f250f240f23,0xf340f330f320f320f310f310f310f300f2f0f2e0f2e0f2d0f2c0f2c0f2c0f2b,0xf3a0f390f390f380f370f370f370ebf0ebe0f360f3607280f350f3503e90f34,0xf440f430f420f420f410f400f400f3f0f3f0f3e0f3e0f3e0f3d0f3c0f3b0f3b,0xf4f0f4e0f4e0f4d0f4d0f4c0f4c0f4b0f4a0f4a0f490f480f470f470f460f45,0xf5a0f590f590f580f570f560f550f550f540f530f530f520f510f510f500f50,0xf6007e507e507e407e30f5f0f5f0f5e0f5d0f5d0f5c07e007e007df07df0f5b,0x50303ac05020501050107e704ff04fe04fd0f6107e607e604fa0f60]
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

def localPhase4 : Phase := ⟨402,37,1280,64⟩
def refs4 : Array ℕ := #[0xc9c0c9b03b2000903b103b0000703af03ae0004000403ad0002000200010000,0xf690f680c9f0f6705090f660f6505070f640c9e0c9e0f630c9d0f6205040c9c,0xca80ca80ca70ca70ca60f700f700f6f0f6e0ca40f6d0ca20f6c0ca10f6b0f6a,0xf790cb10f780cb00f770f760f760cae0f750cac0f740f730cab0f720caa0f71,0xcbb0cbb0f7f0cb90f7e0cb70cb80f7d0cb60f7c0cb50f7b0cb30cb30cb30f7a,0x52b0f850f840cbe0f83052905290f820cbd0f810f8105280f800cbc0cbc0cbc,0x52c0cc30cc20cc200510cc10cc10cc10cc00cc00cc00cc00cbf0cbf0f86052b,0x5a00590058005800580058005800580cc500560056005600560cc40cc40f87,0x5c005c005c005c005c005c005c005c005c005b005b005b005b005b005a005a,0xcc60cc60f88052d052d052d052d052d052d052d052d052d052d005f005c005c,0xf8b0cc80cc80f8a0f8a0cc70cc70cc70cc70f890f890f890f890f890cc60cc6,0xf900ccc0ccc0f8f0f8f0ccb0ccb0f8e0f8e0f8e0cca0f8d0f8d0cc90f8c0f8b,0xf980f980cd30f970f970f960f960f950f950cd00cd00f940ccf0f930f920f91,0xfa30fa20fa10fa00f9f0f9e0f9d0f9c0f9c0f9b0f9b0f9a0f9a0cd50f990f99,0xfab0ce50faa0ce30fa90fa90fa80fa70ce00fa60fa60fa50fa50fa40fa40fa3,0xfb60fb50fb50fb40cee0fb30fb20fb10fb00faf0faf0fae0ce80fad0fad0fac,0xfbd05600cf70cf70fbc0cf50fbb0fba0cf30cf30fb90cf10cf10fb80cf00fb7,0xb700b70fc300b400b4056505650fc20fc105630cf90fc00fbf05620cf80fbe,0x56600c300c20fc402f402f302f300bf00be00bd00bd00bc00bb00ba00b900b8,0x69e069f0d020d010d010d000cff0cff0cfe0cfd0cfd02ea0cfc0cfb0cfa0566,0xfcf0fce0fcd0fcd0fcc0fcb0fca0fc90fc90fc80fc70fc70fc60fc50fc50d03,0xfda0fd90fd90fd80fd80fd70fd70fd60fd50fd50fd40fd30fd20fd10fd10fd0,0xfe70fe70fe60fe50fe40fe30fe20fe20fe10fe00fdf0fdf0fde0fdd0fdc0fdb,0xff10ff10ff00ff00ff00fef0fee0fed0fec0feb0fea0fea0fe90fe80fe80fe8,0xffb0ffb0ffb0ffa0ff90ff80ff80ff70ff60ff50ff40ff30ff30ff20ff20ff2,0x100410041003100210011000100010000fff0fff0fff0ffe0ffe0ffd0ffc0ffc,0xd450d450d450d450d44100810071006100610060d420d420d42100510051005,0x100b100b100b100b0d470d470d470d470d470d46100a100a100a100910091009,0x1011101110111010100e100f100e100d100d100d100d100d100c100c100b100b,0x1015101510141014101410141013101310131013101210121012101210121011,0x101a101a0d560d5510191019101810180d530d530d5310171017101710161015,0xd5d0d5d0d5d101d0d5c0d5c0d5c0d5b0d5b0d5a101c0d580d580d580d57101b,0x144101f0d6301410d62013f013f0d61013c0d600d6005cb0d5f0d5f0d5e101e,0x15301520151014f014f014e014d014c014b014a014801480147014601460144,0x15f015f0d64015e1021015c015c015b1020015a015901580158015601550154,0x16e016e016d016c016b016a1023016801670166102201640163016201620160,0x17b017a0179017701770176017601760175102401740173017201710170016f,0x5ce0d660d660d650d6501851026018310250181018005cd017e017d017d05cc,0x10300d6a102f102e0d68102d102c05d2102b102a05d11029102805d010270d67,0x1037103710361036103510341034103310330d6d0d6c103210310d6b0d6b1030,0x10431042104210411040103f103e103d103d103c103c103b103b103a10391038,0x104d104c104b104b104b104a104a104910481047104610451045104410441044,0x1056105510541054105410531052105210511051105110501050104f104f104e,0x1060105f105f105f105e105d105d105d105c105b105b105a1059105810571056,0x1d810651065106410641063106310630d9c1062106210611061106110611060,0xd9e0d9e0d9d0d9d0d9d060c060c060c060b060b060a060a060a01d901d901d9,0x106b106a106a106a1069106910690da110681068106710671067106610660d9e,0x107310721071107110711070107010701070106f106f106e106d106d106d106c,0x107d107c107b107a107910781078107710771077107610751075107410731073,0x108710861086108510841084108310821082108110801080107f107e107e107d,0x1091109110901090108f108f108e108e108d108c108b108b108a108a10891088,0x109b109b109a109a109910981098109710971096109510941093109310931092,0xdd810a40dd70dd70dd610a310a210a10dd310a0109f109f109e0dd0109d109c,0x648022510a706470dde0dde0ddd0ddc0ddc0ddb064610a60dda10a510a50dd9,0x64902330233023202310230022f022e022d022c10aa022b10a90228022810a8,0x10ae023e0de0023c10ad023b0ddf023a10ac0238064a023710ab017902350234,0xde3024c024c024a0de20248064e02460246064d064c02430de1064b064b0240,0x25b025a06510258025702560256025506500253025302510de4024f064f024e,0x26a02690268026702660266026502640263026202610260025f025e025d025c,0x276027502740274027302720272027102710270026f026e026d026c026b026a,0x281028002800280027f027f027e027d027c027b027b027a0279027802780277,0x10b110b110b010b00de50de50de510af10af10af10af02840284028302820281,0x10b50deb0deb0deb0deb10b410b310b310b310b310b210b210b210b210b210b1,0xdef0def10b710b710b70dee0dee0dee0dee0ded10b60ded0ded10b510b510b5,0x10bc0df30df310bb10ba10ba10b910b910b810b810b810b80df00df00df00df0,0x10c310c210c110c110c10df810c010c010bf10bf10be10bd10bd10bc10bc10bc,0x10cd10cc10cb10ca10ca10c910c910c90e0010c810c810c710c610c510c410c4,0x10d510d510d510d410d310d210d110d010d00e0810cf10cf10ce10ce10ce10cd,0x10df10de10de10dd10dd10dc10db10da10da10d910d810d710d70e1010d610d6,0x10ec10eb10ea10e910e810e710e610e610e510e510e410e310e210e110e010df,0x10f50e2e0e2e057310f400db10f310f210f110f10e2a10f010ef10ee10ed10ec,0x10ff10fe10fe0e340e330e3310fd10fc10fc10fb10fa10f910f810f710f710f6,0xba06a706a606a50e3a0e3a0e390e380e370e370e360e361103110211011100,0x11051104056606a90e3b00c100c102f302f300bf00be00be00bd00bd00bd06a8,0x110b110a110a0e41110911080e3f110711070e3e0e3d0e3d110606aa06aa0e3c,0x11171116111511141113111311120e4911111110110f110e110d0e44110c110c,0x112311221122112211211120111f111e0e55111d111c111b111a111911180e4e,0x1130112f112e112e112d112d112c112c112b112a112911281127112611251124,0x113911381137113711361136113611351135113411340e6b1133113111321131,0x114211421141114011400e78113f113f0e77113e113e113d113c113b113b113a,0x1147114711460e800e80114511450e7e0e7e0e7e0e7d114411440e7c0e7c1143,0x6f006f011491149114911490e830e831148114811480e820e820e820e8206ee,0x6f106f106f006f006f006f006f006f006f006f006f006f006f006f006f006f0,0x35c035b035a035a035a035903590357035703570357035703570357035706f1,0x3620361036103610360036003600360035f035e035e035e035d035d035c035c,0x36a036a036a0369036803670367036603650365036503640364036403630362,0x375037503750373037303710371114a0370036f036e036d036d036c036b036b,0x11510e870e8711500e860e850e85114f06f3114e0e84114d0379114c0377114b,0xe8d0e8c0e8c1158115706f8115611550e8a0e890e891154115306f611521152,0x115f0e93115e0e92115d0e91115c0e900e900e8f0e8f0e8e115b06fa115a1159,0x116103a803a803a60e9703a403a4116006fe06fe06fd0e96039f0e950e950e94,0x3af00050005000403ad00020002000100000000000003ac03ac050203aa03aa,0x11670e9a0e9a0e991166116511640e9803b41163116200090009000800070007,0x1170116f116f116e116e116d116c116c116b116a116a0e9c0e9b116911681168,0x117b117a117a1179117811781177117711761175117411731173117211711171,0x118511841183118311821181118111811180117f117f117e117e117d117c117b,0x118b118b118a118a118a1189118907bc07bc11881188118804ce118611871186,0x1196119511951194119411931192119211911190118f118f118e118d118d118c,0x11a0119f119f119e119e119d119c119c119c119b119a11991199119811971196,0xed60ed50ed5074211a411a411a311a311a311a211a20ed411a111a011a011a0,0x11a80ed80ed80ed80ed80ed711a70ed7074511a611a511a511a50ed60ed60ed6,0x11ad11ad11ad11ac11ac11ab11ab11ab11aa11aa11aa11a911a911a911a811a8,0x11b311b311b311b211b211b111b111b111b011b011af11af11ae11ae11ae11ae,0x11bb11ba11ba11b911b911b811b811b711b711b611b611b611b511b411b411b4,0x11c411c411c411c311c211c211c211c111c011bf11bf11be11be11be11bd11bc,0xef811cc11cc11cb0ef611ca11c911c911c811c80ef411c711c611c611c511c5,0x11d4077311d311d2077111d10efb0efb11d00efa0efa11cf11cf0ef911ce11cd,0x77a0bfd0bfd07790778077811d7077711d6077607760efd077511d50efc0774,0x44d044c044c044b044a0448044804470446077c044504440443077b077b0441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x4680467046604660465046404640463046204610460045f045e045d045c045c,0xc0504730c0304720c0204710470046f046e046d046d0c01046b046a04690469,0x11da078111d9078007800efe0efe077f11d80479047904770477077e077e0475,0x11e111e011e00f0211df11de11de0f0111dd11dc0f000f000eff0eff078211db,0x11e711e70f0811e611e611e511e511e411e40f050f0511e311e311e211e20f03,0x11ed11ee11ed11ec11ec11eb11eb11eb11eb11ea11ea11e911e911e811e811e8,0x11f511f411f411f411f411f311f311f311f311f211f211f111f111f011f011ef,0x11f911f911f811f811f811f811f811f711f711f711f711f711f611f511f511f5,0xf200f1e0f1e0f1e0f1e07a307a307a307a107a107a104af04af04af11fa11f9,0x11ff11fe11fe0f240f240f240f2311fd11fd11fc11fb11fb0f210f210f200f20,0x12061205120512041204120312031203120212011201120012000f2711ff11ff,0x120f120e120d120d120c120b120b120b120a120a120912081208120712071206,0x1215121412141213121212111211118b118b0ec10ec10ec1121012101210120f,0x121f121e121d121d121c121b121b121a121a1219121912191218121712161216,0x122a122912291228122812271226122512241224122412231222122212211220,0x12351234123412331232123112301230122f122e122e122d122c122c122b122b,0xf6007e5123c123b123a0f5f0f5f0f5e12391239123812371237123612360f5b,0x50303ac05020501124107e704ff1240123f0f6107e6123e123d0f60]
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

def localPhase5 : Phase := ⟨366,73,1344,64⟩
def refs5 : Array ℕ := #[0x7f61246124507f2124407f007ef124307ed07ec07ec124207ea07ea07e907e8,0x125212511250124f124f124e124d124d124c124b07fb124a1249124812481247,0x125f125e125d125d125c125b125b125a12591258125708071256125512541253,0x126c126c126b126a126912681268126712661265126512641263126212611260,0x127612761275127512741273127312721272127112711270126f126f126e126d,0x1280127f127f127f127e127e127e127d127d127c127b127b127a127912781277,0x661284083b083b083b12831283083912821282083708371281128112801280,0x8410841084008400840084008400840083e083e083e083e083e006700660066,0x844084408440844084408440844084408440843084308430843084208410841,0x1287084912860846084608460846084608460846084608460845084512850844,0x128c128c128b128a1289128912891289084b1288128812881288084908491287,0x12941294129412921292129312921291129112901290128f128e128e128e128d,0x129d129d129d129c129c129b129a129912981298129812971297129612951295,0x12a912a812a812a712a612a512a512a412a412a312a212a112a012a0129f129e,0x12b512b412b312b312b212b212b112b012af12ae12ae12ad12ad12ac12ab12aa,0x12c412c312c212c112c012bf12bf12be12bd12bc12bb12ba12b912b812b712b6,0x12cf089012ce12ce12cd12cc12cb12ca12c912c912c812c712c712c612c612c5,0x89e089e12d6089b089b089a089a12d50897089612d412d312d2089312d112d0,0x12d808a908a808a808a712d712d708a508a408a308a308a308a208a108a0089f,0x12e312e212e212e112e112e012df12de12dd12dc12dc12db12da12d912d912d8,0x12ef12ee12ed12ed12ec12eb12ea12e912e912e812e712e712e612e512e512e4,0x12fa12f912f812f712f712f612f612f512f412f412f312f312f212f112f012ef,0x13031303130213011300130012ff12ff12fe12fe12fd12fd12fc12fb12fb12fb,0x130b130b130a130a130a13091309130813081307130613061305130413041304,0x1317131713161315131413131312131113111310130f130f130f130e130d130c,0x131e131e131d131d131c131b131b131b131a131a131913191319131813181318,0x13261326132513241324132313221322132213211321132113211320131f131e,0x132b132b132b132a132a132a132a132813281329132813281327132713271326,0x13301330132f132f132e132e132e132d132d132d132d132d132c132c132b132b,0x1337133713361336133513351332133413331332133113311331133113311330,0x133f133f133e133d133d133d133c133b133a133a133a13391339133913381337,0x1347134713471346134513451345134413441343134209171341134113401340,0x929134d09270926134c09250925134b0923134a134a0922134913491348091f,0x933093309320931093109300930092f092e134e092c092c092b092a092a0929,0x943094209410940093f093e093d134f093b093b093909380937093609350934,0x95109511352094f094e094d094c094b13510949094809471350094509450944,0x95f1353095e095d095c095b095a095a09590958095709560955095409530952,0x135a096c1359096a135809690968135709671356096513550963096109611354,0x136413631362136213611360135f0973135e135d0971135c0970135b135b096e,0x1370136f136e136e136d136c136c136b136b136a136913681367136613651364,0x1379137813781377137713761376137513751374137413731373137213721371,0x13801380137f137f137f137e137e137d137d137c137c137b137b137a137a137a,0x1387138713861386138613851384138413831383138313821382138113811381,0xd960d960d96138b0d950d950d95138a0d940d940d9413890d920d920d921388,0x138e138d0d9c138c138c0d9b0d9b060906090d9a0d990d990d990d980d980d97,0x13951394139413931393139313921392139213911390138f138f138f138e138e,0x139d139d139d139c139c139b139a139a13991399139913981398139813971396,0x13a713a613a513a413a413a313a313a213a213a213a113a013a0139f139f139e,0x13ad13ac13ac13ac13ab13ab13aa13a913a913a913a813a813a813a713a713a7,0x13b713b713b613b513b413b413b313b213b213b013b113b013af13ae13ae13ad,0x13c113c113c013c013bf13bf13be13bd13bc13bb13ba13ba13b913b913b813b8,0x13cb13cb13ca13ca13c913c813c813c713c713c613c613c513c413c413c313c2,0x13d713d713d613d613d513d413d313d213d113d013cf13cf13ce13cd13cd13cc,0x13e109fd09fc13e009fa13df13de09f709f713dd13dd13dc13db13da13d913d8,0xa0c0a0b0a0b0a0a0a090a080a070a060a050a040a040a030a020a000a0009ff,0x13e50a1a0a190a1813e40a170a160a1513e30a130a120a1113e20a0f0a0e0a0d,0xa280a270a270a260a250a240a230a220a220a210a200a1f13e60a1d0a1d0a1c,0xa360a350a340a330a320a310a310a300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a29,0xa450a440a430a420a410a410a400a3f0a3e0a3d0a3c0a3b0a3a0a390a380a37,0xa500a4f0a4e0a4e0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a460a460a45,0xa5a0a590a590a590a580a580a570a570a560a550a550a540a530a520a520a51,0xa630a630a630a620a610a610a610a600a5f0a5f0a5e0a5d0a5c0a5b0a5b0a5b,0x13e913e913e813e813e813e713e713e713e713e70a650a650a650a650a640a63,0x13ec13ec13ec13ec13ec0a6f13eb13eb13eb13eb13ea13ea13ea13e913e913e9,0x13f113f113f113f013f013f013f013ef13ef13ef13ee13ed13ed13ed13ed13ec,0x13fb13fa13f913f913f813f813f713f613f613f613f513f413f413f313f213f2,0x14051404140414031403140214011400140013ff13fe13fe13fd13fc13fc13fb,0x140f140f140e140d140c140b140b140a140a1409140814081407140714061405,0x141a141914181417141614151414141314131412141214111411141114101410,0x14271426142514241423142214211420141f141e141d141d141c141b141b141a,0x143414331433143214311430142f142e142d142c142c142b142a142914291428,0x1440143f143f143e143d143d143c143b143b143a143914381437143614361435,0x144a14491449144814471447144614451444144414430ac40ac3144214421441,0x144f144e0ad50ad4144d144c144c0ad10ad10ad00acf0acf0ace0ace0acd144b,0x145d145c145b145a145914581457145614561455145414541453145214511450,0x146b146a14691468146714671466146514641463146214611460145f145e145e,0x147814771476147614751474147414731472147114711470146f146e146d146c,0x148614861485148414831483148214811480147f147e147d147c147b147a1479,0x149214911490148f148e148d148d148c148c148b148a148a1489148814871487,0x149b149b149a1499149814981497149614961495149514951494149414941493,0x14a314a214a214a114a114a0149f149f149f149e149e149d149c149c149c149b,0x14a714a714a714a714a714a714a714a714a614a614a614a514a514a514a40b2c,0xb2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f0b2f14a714a7,0xb340b330b330b330b330b320b320b310b310b310b300b310b310b300b300b2f,0xb3b0b3a0b3a0b3a0b380b380b390b380b370b360b360b360b350b350b340b34,0xb440b440b430b420b410b400b400b3f0b3e0b3e0b3e0b3d0b3d0b3d0b3c0b3b,0xb4f0b4e0b4e0b4d0b4c0b4b0b4b0b4a0b4a0b490b480b470b470b460b450b45,0x14aa0b5a0b5a14a90b580b570b5714a80b560b550b550b540b530b520b510b50,0xb6914b314b314b214b10b6514b014af0b6214ae14ae14ad14ac0b5e14ab14ab,0x14be14bd0b7614bc14bb14bb14ba14b90b7114b80b6f14b714b614b614b514b4,0xb8514c414c40b8314c30b810b810b7f14c20b7e14c114c00b7c0b7a0b7a14bf,0xb8f14c514c50b8d0b8c0b8b0b8b0b8a0b890b890b890b880b880b870b860b86,0x14cf14ce14ce14cd14cc14cb14cb14ca0b9614c914c80b930b9314c714c60b90,0x14da14d914d914d814d814d714d614d614d514d414d414d314d214d114d014d0,0x14e514e414e414e314e214e214e114e114e014df14df14de14de14dd14dc14db,0x14ef14ee14ee14ed14ec14eb14eb14ea14e914e814e814e714e714e614e614e5,0x14fa14fa14f914f814f814f714f614f514f514f414f314f314f214f114f014f0,0x15051504150415031503150215011501150014ff14fe14fe14fd14fc14fc14fb,0x150d150c150c150b150b150b150a150a15091509150815071507150715061506,0xbe4040a040a0be315141513151315121511151115111510150f150f150e150e,0x151715171517151615161515151515150be70be70be70be60be60be607430be5,0x151d151d151d151c151b151b151b151b151a151a151a15191518151815181517,0x15231523152315221522152215221521152015201520151f151e151e151e151e,0x11bb11bb11bb11b911b911b911b9152715271526152615261525152515251524,0x11c411c411c411c311c21528152811c011c011bf11bf11be11be11be11bc11bc,0x11cc11cc11cc11cb11ca11ca11c911c9152b152b11c711c711c6152a15291529,0x11d411d311d311d211d111d1152d152d11d0152c152c11cf11cf11ce11ce11cd,0x77a0bfd0bfd07790778153011d7077711d6152f152f0efd11d511d5152e11d4,0x44d044c044c044b044a0448044804470446077c044504440443077b077b0441,0x45b045a045904580457045704560455045404530453045204510450044f044e,0x468046704660bff0465046404640463046204600460045f045e0bfe045c045c,0xc0515320c0304720c020471046f046f1531046d046d0c01046b046a04690c00,0xc0d153815380c0b15370c0a0c0a15360c0815351535047715340c060c061533,0x15431542154115401540153f153e153d153d153c153b153b0c0f153a15391539,0x154b154b154a154a154a15491549154815471546154615451545154415441543,0x155315531553155215521551155115501550154f154e154d154d154c154c154c,0x155a155915591558155815571557155715571556155615561556155515551554,0x155f1560155f155e155e155e155e155d155c155c155c155c155c155b155a155a,0x156315631563156215620c410c410c410c400c400c400c400c3f0c3f1561155f,0x1568156915681567156715671567156615661565156515651564156415641563,0x157015701570156f156f156f156e156e156d156d156d156c156c156c156b156a,0x157a157a15791578157715761575157515741574157415731573157315721571,0x15831583158215811580157f157f157e157d157c157c157c157b157b157b157a,0x158c158b158b158b158a15891589158815881587158615861585158515841584,0x159715961595159415941593159315921591159115911590158f158f158e158d,0x15a115a015a0159f159e159e159d159d159c159b159b159a1599159915981598,0x15ad0c8e15ac15ab15aa15a915a915a815a715a715a615a515a515a415a315a2,0x7e807e80c9a0c990c9815b315b30c960c9515b215b115b00c9115af15ae15ad]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((329:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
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
      · have hR2_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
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
  · have hR0_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1344:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1280:ℝ)*(Real.pi/2048)) ((1344:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((402:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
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
      · have hR2_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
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
