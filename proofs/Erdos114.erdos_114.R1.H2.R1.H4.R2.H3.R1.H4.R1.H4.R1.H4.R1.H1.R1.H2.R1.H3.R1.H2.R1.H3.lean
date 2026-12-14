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
  | 0 => #[0x3f3a00,0x403a00,0xf000f403a01,0x1c001c403a02,0x400040413a03,0x470047413a04,0x4f004e413a05,0x650064423a06,0x6c006b423a07,0x7e007c433a08,0x850083433a09,0x8c0089433a0a,0x950092443a0a,0x9c0099443a0b,0xaa00a7453a0c,0xb100ad453a0d,0xb800b3453a0e,0xbf00ba463a0e,0xc500c0463a0f,0xd200cd473a10,0xd900d3473a11,0xe500de483a12,0xec00e4483a13,0xf100e9493913,0xf800ef493a14,0x10300fa4a3a15,0x10900ff4a3916,0x11501094b3917,0x11b010f4b3918,0x12001134c3918,0x12601194c3919,0x13101234d391a,0x13701284d391b,0x13b012c4e391b,0x14201314e391c,0x14c013b4f391d,0x15301404f391e,0x156014350391e,0x15d014950391f,0x1670151513920,0x16d0156513921,0x171015a523921,0x177015f523922,0x17b0162533922,0x1810167533923,0x18b016f543924,0x1950177553925,0x19b017c553926,0x19e017f563926,0x1a40182563827,0x1a80186573927,0x1ae018b573928,0x1b70191583829,0x1c0019859382a,0x1c6019c59382b,0x1c9019f5a382b,0x1d001a35a382c,0x1d301a65b382c,0x1d901aa5b382d,0x1dc01ac5c382d,0x1e201b05c382e,0x1e501b35d382e,0x1eb01b75d382f,0x1ee01b95e382f]
  | 1 => #[0x1f401bd5e3830,0x1f701bf5f3830,0x1fd01c35f3831,0x20601c9603832,0x20f01ce613833,0x21601d2613834,0x21701d1623734,0x21801d4623834,0x22101d9633835,0x22001d6633735,0x22901db643736,0x22f01de643737,0x23101e0653737,0x23801e3653738,0x23a01e4663738,0x24101e7663739,0x24301e9673739,0x24901eb67373a,0x24c01ed68373a,0x25201ef68373b,0x25401f169373b,0x25a01f369373c,0x25b01f16a363c,0x26101f36a363d,0x26401f46b363d,0x26a01f66b363e,0x26c01f76c363e,0x27201f96c363f,0x27101f56c353f,0x26f01f36b353f,0x26801f26b353e,0x26701ee6b343e,0x26401ed6a343e,0x25e01eb6a343d,0x25c01ea69343d,0x25601e869343c,0x25401e768343c,0x24d01e568343b,0x24b01e367343b,0x24501e167343a,0x24101dc66333a,0x24201e066343a,0x23b01da663339,0x23801d8653339,0x23001d4643338,0x22701d0633337,0x21e01cc623336,0x21801c9623335,0x21601c7613335,0x20d01c2603334,0x20b01c0603234,0x20401bd5f3333,0x1fa01b65e3232,0x1f101b05d3231,0x1e801ab5c3230,0x1df01a55b322f,0x1d901a15b322e,0x1d6019f5a322e,0x1cf019b5a322d,0x1cd019959322d,0x1c6019559322c,0x1c3019258322c,0x1bd018f58322b,0x1b9018a57312b]
  | 2 => #[0x1b3018657312a,0x1a9017f563129,0x1a00178553128,0x1970171543127,0x190016d543126,0x18d016a533126,0x1870165533125,0x17d015e523124,0x1770159523123,0x1730156513123,0x16c0150513022,0x169014e503122,0x1630149503121,0x15801404f3020,0x152013b4f301f,0x14e01374e301f,0x14801324e301e,0x144012e4d301e,0x13e012a4d301d,0x13701254d301c,0x12d011c4c301b,0x12201124b301a,0x11c010d4b3019,0x11701084a3019,0x11101034a3018,0x10600f9493017,0xff00f4493016,0xff00f3492f16,0xf300e8482f15,0xed00e3482f14,0xe100d8472f13,0xda00d2472f12,0xce00c7462f11,0xc800c1462f10,0xba00b4452f0f,0xb400af452f0e,0xac00a7442f0e,0xa600a1442f0d,0x9f009b442f0c,0x8f008c432e0b,0x890086432e0a,0x820080432e09,0x780075422e09,0x71006f422e08,0x6a0068422e07,0x630062422e06,0x550054412e06,0x4d004d412e05,0x460046412e04,0x3f003f412e03,0x260025402e03,0x1b001b402e02,0xf000f402e01,0xf000f402d01,0x402d00,0x3f2d00,0x3f2d01,0x3f2d02,0x3e2d03,0x3e2d04,0x3e2d05,0x3e2d06,0x3d2d07,0x3d2d08]
  | 3 => #[0x3d2c08,0xc000a3d2c09,0x2b00283d2c0a,0x3d003a3d2c0b,0x3400313c2c0c,0x4500413c2c0d,0x54004f3c2c0e,0x60005b3c2c0f,0x6c00663c2c10,0x7700703c2c11,0x82007a3c2c12,0x8c00833c2c13,0x8b00823c2b13,0x95008b3c2b14,0x9e00943c2b15,0xa7009c3c2b16,0xb100a43c2b17,0xb900ac3c2b18,0xc200b43c2b19,0xd200c23d2b1a,0xda00c93d2b1b,0xe200d03d2b1c,0xea00d73d2b1d,0xe900d63d2a1d,0xf100dc3d2a1e,0xf900e33d2a1f,0xff00e93e2a1f,0x10700ef3e2a20,0x10e00f53e2a21,0x11600fb3e2a22,0x12301063f2a23,0x12a010b3f2a24,0x129010a3f2924,0x13201113f2a25,0x13e011b402a26,0x13c0119402926,0x144011e402927,0x14f0127412928,0x156012c412929,0x161013542292a,0x168013942292b,0x173014143292c,0x178014343282d,0x17b014644282d,0x182014b44282e,0x186014e45282e,0x18d015245282f,0x1930156452830,0x1970158462830,0x19e015c462831,0x1a1015f472831,0x1a80163472832,0x1a6015f472732,0x1b10169482833,0x1b00165482733,0x1b9016b492734,0x1c0016e492735,0x1c301704a2735,0x1ca01734a2736,0x1cc01754b2736,0x1cf01784c2736,0x1d6017a4c2737,0x1df017f4d2738,0x1dd017a4d2638]
  | 4 => #[0x1e6017f4e2639,0x1e901804f2639,0x1ef01824f263a,0x1f2018450263a,0x1f9018650263b,0x1fb018751263b,0x1fc018452253b,0x202018552253c,0x204018753253c,0x20d018954253d,0x210018a55253d,0x210018556243d,0x218018d56253e,0x21b018e57253e,0x218018757243e,0x21b018858243e,0x21d018959243e,0x223018a59243f,0x225018b5a243f,0x228018b5b243f,0x22501855b233f,0x22801855c233f,0x22a01865d233f,0x22c01865e233f,0x22a017f5e223f,0x22c017f5f223f,0x229017f60223e,0x229017861213e,0x223017861213d,0x21e017861213c,0x220017862213c,0x218017062203b,0x213017062203a,0x20d0170622039,0x2080170622038,0x2060168621f38,0x2000167621f37,0x1fb0167621f36,0x1f60167621f35,0x1f30167611f35,0x1ee0167611f34,0x1ec015f611e34,0x1e7015e611e33,0x1e1015e611e32,0x1df015e601e32,0x1d9015e601e31,0x1d4015d601e30,0x1cc015c5f1e2f,0x1ca01555f1d2f,0x1c501545f1d2e,0x1bd01535e1d2d,0x1b801535e1d2c,0x1b001515d1d2b,0x1ab01515d1d2a,0x1a2014e5c1d29,0x1a101485c1c29,0x19901465b1c28,0x19301455b1c27,0x18b01435a1c26,0x18601415a1c25,0x183013f591c25,0x17e013e591c24,0x175013a581c23,0x1740136581b23]
  | 5 => #[0x16f0134581b22,0x1660130571b21,0x15e012c561b20,0x159012a561b1f,0x1500125551b1e,0x1470120541b1d,0x13e011a531b1c,0x1380115531a1b,0x12f010f521a1a,0x12a010d521a19,0x1260109511a19,0x1210106511a18,0x11d0102501a18,0x11800ff501a17,0x11300fd501a16,0x10e00f84f1a16,0x10900f54f1a15,0x10000ee4e1a14,0xff00ec4e1914,0xf500e44d1913,0xf000e14d1912,0xeb00dc4c1912,0xe600d84c1911,0xe000d34b1911,0xdc00d04b1910,0xd100c64a190f,0xcc00c34a190e,0xc100b949190d,0xb500ae48190c,0xb500ae48180c,0xb000aa48180b,0xa4009f47180a,0x9c009746180a,0x970093461809,0x930090461808,0x8a0087451808,0x850083451807,0x770075441806,0x670065431805,0x620061431804,0x540053421704,0x50004f421703,0x380038411702,0x380038411701,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1701,0x3d1701,0x3d1602,0x3c1603,0x3b1604,0x3b1605,0x3a1605,0x3a1606,0x391607,0x391608,0x381508,0x381509,0x37150a,0x37150b,0x36150c,0x35150d]
  | 6 => #[0x34150e,0x34150f,0x331510,0x331410,0x331411,0x321412,0x311413,0x311414,0x301414,0x301415,0x2f1416,0x2f1417,0x2e1417,0x2e1318,0x2e1319,0x2d131a,0x2d131b,0x2c131c,0x2c121d,0x2b131e,0x2b121f,0x2a1220,0x2a1221,0x2a1222,0x291222,0x291223,0x291224,0x291124,0x25000d291125,0x281125,0x28000e281126,0x450022281127,0x480023271128,0x5c0032271129,0x6d003f27112a,0x65003727102a,0x75004227102b,0x83004c27102c,0x90005527102d,0x85004d26102d,0x92005626102e,0x8a004e260f2e,0x9e005e26102f,0xa2005d260f30,0xad0064260f31,0xb7006b260f32,0xc10070260f33,0xc2006e270e33,0xcb0073270e34,0xd40078270e35,0xdd007c270e36,0xec0084280e37,0xed007f280d38,0xf50082280d39,0xfb0085290d39,0x1030088290d3a,0xfb007f290c3a,0x108008b2a0d3a,0x110008e2a0d3b,0x10800842a0c3b,0x10d00872b0c3b,0x11400892b0c3c,0x11a008b2c0c3c,0x120008d2c0c3d]
  | 7 => #[0x11800822c0b3d,0x11d00842d0b3d,0x12800882e0b3e,0x12d00892f0b3e,0x131008b300b3e,0x129007f300a3e,0x12f0080300a3f,0x1330082310a3f,0x1370083320a3f,0x132007833093f,0x13c0084330a3f,0x1400085340a3f,0x137007934093f,0x13b007a35093f,0x13f007a36093f,0x143007b37093f,0x139006e37083f,0x13d006f38083f,0x141006f39083f,0x13c006f39083e,0x14000703a083e,0x13500633a073e,0x14400703b083e,0x13900633b073e,0x13d00633c073e,0x13900633c073d,0x13c00633d073d,0x14000633e073d,0x13c00633e073c,0x13400563f063c,0x138005640063c,0x134005640063b,0x137005641063b,0x137005642063a,0x12c006143053a,0x1290061430539,0x12a0070440538,0x12a007d450537,0x11a007d450437,0x11a0089460436,0x1180089460435,0x11b0094470435,0x1190094470434,0x119009e480433,0x106009e480333,0x104009e480332,0x102009e480331,0x10500a8490331,0x10300a8490330,0x10100a849032f,0xe900b14a022f,0x10400b14a032f,0x10200b14a032e,0xe800b14a022e,0xe700b14a022d,0xe600b14a022c,0xe700b94b022b,0xe600b94b022a,0xb900b94b0129,0xb900b94b0128,0xb900b94b0127,0xb900b94b0126,0xb900b94b0125,0xb900b94b0025]
  | 8 => #[0xb900b94b0124,0xb900b94b0023,0xb900b94b0022,0xb900b94b0021,0xb900b94b0020,0xb900b94b001f,0xb900b94b001e,0xb900b94b001d,0xb900b94b001c,0xb100b14a001b,0xb100b14a001a,0xb100b14a0019,0xb100b14a0018,0xa800a8490017,0xa800a8490016,0xa800a8490015,0xa800a8490014,0x9e009e480013,0x9e009e480012,0x9e009e480011,0x940094470010,0x94009447000f,0x94009447000e,0x89008946000e,0x89008946000d,0x89008946000c,0x7d007d45000b,0x7d007d45000a,0x700070440009,0x700070440008,0x700070440007,0x610061430007,0x610061430006,0x610061430005,0x4f004f420004,0x4f004f420003,0x380038410003,0x380038410002,0x380038410001,0x400001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3d0003,0x3c0004,0x3b0004,0x3b0005,0x3b0006,0x3a0007,0x390007,0x390008,0x380009,0x37000a,0x37000b,0x36000c,0x35000d,0x35000e,0x34000f,0x33000f,0x330010,0x320011,0x310012]
  | 9 => #[0x300113,0x300114,0x2f0015,0x2f0115,0x2e0116,0x2e0117,0x2d0117,0x2c0118,0x2c0119,0x2b011a,0x2b021a,0x2a021b,0x2a021c,0x29021c,0x29021d,0x28021e,0x27021f,0x270320,0x260320,0x260221,0x250321,0x250322,0x250323,0x240323,0x240324,0x230324,0x230325,0x220325,0x220426,0x210427,0x210428,0x200428,0x200429,0x1f042a,0x1f042b,0x1e042b,0x1e042c,0x1d052c,0x1d052d,0x1c052e,0x1c052f,0x1b052f,0x1b0630,0x1a0630,0x1a0631,0x190631,0x190632,0x190633,0x180633,0x180634,0x170634,0x170735,0x160736,0x160737,0x150737,0x150838,0x140838,0x140739,0x140839,0x130839,0x13083a,0x13083b,0x12083b,0x12093b]
  | 10 => #[0x12093c,0x11093c,0x11093d,0x110a3d,0x10093d,0x100a3d,0x100a3e,0x110a3e,0x370009110b3e,0x530014110b3f,0x63001c120b3f,0x780029120c3f,0x840030130c3f,0x8f0036140c3f,0x9d0041140d3f,0xa60047150d3f,0x990040150d3e,0xa30046160d3e,0xb70056170e3e,0xbf005c180e3e,0xb40055180e3d,0xbc005b190e3d,0xb10054190e3c,0xb9005a1a0e3c,0xca00691b0f3c,0xbf00631b0f3b,0xc700681c0f3b,0xce006d1d0f3b,0xc400671d0f3a,0xcc006d1e0f3a,0xc9006f1e1039,0xd100751f1039,0xc9006c1f0f39,0xd8007a201039,0xce0074201038,0xd5007a211038,0xcb0074211037,0xd20079221037,0xc80073221036,0xd60081231136,0xd40080241135,0xd10080251134,0xd80085261134,0xce0080261133,0xd60085271133,0xcc0080271132,0xca0080281131,0xcf0087281231,0xd7008c291231,0xcd0086291230,0xcb00862a122f,0xd2008c2b122f,0xc900862b122e,0xd0008c2c122e,0xcc008d2c132d,0xd300932d132d,0xc500872d122c,0xca008d2d132c,0xc8008d2e132b,0xc6008d2f132a,0xc5008e301329,0xbc0087301328,0xc70093311428,0xbe008d311427]
  | 11 => #[0xbd008e321426,0xb40087321425,0xbc008e331425,0xb30088331424,0xb20089341423,0xb1008a351422,0xa80083351421,0xab0087351521,0xab0088361520,0xa1008136151f,0xaa008937151f,0xa1008337151e,0x98007b37151d,0x98007d38151c,0x99007f39151b,0x90007839151a,0x92007b39161a,0x93007d3a1619,0x8a00763a1618,0x80006e3a1617,0x8b00783b1617,0x8200713b1616,0x7900693b1615,0x7d006f3c1714,0x7400673c1713,0x68005c3c1612,0x6a005e3c1712,0x6e00633d1711,0x64005a3d1710,0x5a00513d170f,0x6000583e170e,0x56004f3e170d,0x5700513e180d,0x4d00473e180c,0x42003d3e180b,0x3500313e180a,0x42003e3f1809,0x3700343f1808,0x2b00293f1807,0x1c001a3f1806,0x3f1805,0x3f1904,0x3f1903,0x3f1902,0x3f1901,0x3f1900,0x3f1a02,0x3f1a03,0x3f1a04,0x3f1a05,0x3e1a06,0x3e1a07,0x11000f3e1a08,0x2800253e1a09,0x3700333e1a0a,0x10000d3d1b0a,0x2b00263d1b0b,0x3b00363d1b0c,0x4800423d1b0d,0x40003a3c1b0e,0x4e00473c1b0f,0x4800403b1b10,0x56004c3b1b11,0x6200573b1b12]
  | 12 => #[0x6300593b1c12,0x6000553a1c13,0x6c00603a1c14,0x6a005d391c15,0x750067391c16,0x800071391c17,0x740065381c17,0x7f006f381c18,0x8a0078381c19,0x7f006d371c19,0x8c0079371d1a,0x8c0078361d1b,0x970081361d1c,0x8c0077351d1c,0x970081351d1d,0xa2008a351d1e,0x980080341d1e,0xa30089341d1f,0xa40089331d20,0xaf0092331d21,0xa8008d321e21,0xb30095321e22,0xb50096311e23,0xb70097301e24,0xc1009f301e25,0xb900972f1e25,0xc400a02f1e26,0xc600a12e1e27,0xcc00a52d1f28,0xd600ad2d1f29,0xcf00a72c1f29,0xd900af2c1f2a,0xd200a82b1f2a,0xdc00b02b1f2b,0xd500aa2a1f2b,0xdf00b22a1f2c,0xe300b3291f2d,0xe900b928202e,0xed00ba27202f,0xe600b426202f,0xf100bc262030,0xfb00c4262031,0xf400be252031,0xee00b8242031,0xf800c0242032,0xfd00c2232033,0x10000c6232133,0xfa00c1222133,0x10400c8222134,0xfe00c3212134,0x10800cb212135,0x10200c5202135,0x10d00cd202136,0x10700c81f2136,0x11100cf1f2137,0x10b00ca1e2137,0x10900c91d2237,0x11400d11d2238,0x10e00cc1c2238,0x11800d31c2239,0x11300ce1b2239,0x11d00d61b223a,0x11800d11a223a,0x11d00d419223b]
  | 13 => #[0x12000d819233b,0x11b00d318233b,0x12500db18233c,0x12000d617233c,0x11a00d116233c,0x12500d916233d,0x12000d415233d,0x12300d915243d,0x12900dc14243e,0x12300d713243e,0x11e00d212243e,0x12900da12243f,0x12d00df12253f,0x12700da11253f,0x12300d511243f,0x12200d510253f,0x12600da10263f,0x11a00d210263e,0x11e00d610273e,0x11200ce10273d,0x11800d311273d,0x10c00ca11273c,0x11200cf12273c,0x11600d312283c,0x10a00ca12283b,0x10600c612273b,0x11000d013283b,0x10400c713283a,0xfe00c3142839,0xf100b9142838,0xf800bf152838,0xef00b9152937,0xe900b5162936,0xdc00aa162935,0xe300b1172935,0xd600a6172934,0xdd00ad182934,0xd000a2182933,0xd300a6182a33,0xcd00a1192a32,0xca009e192932,0xbf0096192a31,0xc7009d1a2a31,0xb900911a2a30,0xc100991b2a30,0xb3008d1b2a2f,0xad00881c2a2e,0x9d007a1c2a2d,0xa700841d2a2d,0x9700761d2a2c,0x9a00791d2b2c,0xa400831e2b2c,0x9400741e2b2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26,0x5f0048232b25,0x450030232b24,0x5c0046242c24,0x40002d242c23,0x370025252c22]
  | 14 => #[0x252c21,0x2c001b262c21,0x1e0010272c20,0x272c1f,0x282c1e,0x292c1e,0x292c1d,0x292c1c,0x2a2c1c,0x2b2c1b,0x2b2c1a,0x2b2d1a,0x2c2d19,0x2d2d19,0x2d2d18,0x2d2d17,0x2e2d17,0x2f2d16,0x2f2d15,0x302d15,0x302d14,0x312d14,0x312d13,0x322d12,0x332d11,0x332d10,0x342e10,0x342e0f,0x352e0e,0x352e0d,0x362e0d,0x362e0c,0x372e0c,0x372e0b,0x382e0a,0x392e09,0x392e08,0x3a2e08,0x3a2e07,0x3b2e06,0x3b2e05,0x3b2f05,0x3c2f04,0x3d2f03,0x3d2f02,0x3e2f01,0x3f2f00,0x402f00,0xf000f402f01,0x3a0039412f02,0x40003f412f03,0x570056422f04,0x570056423004,0x5d005c423005,0x630062423006,0x70006f433006,0x760074433007,0x7c007a433008,0x860084443008,0x8c008a443009,0x92009044300a,0xa1009e45300b,0xa700a445300c,0xae00a945300d]
  | 15 => #[0xbb00b646300e,0xc200bc46300f,0xc800c2463110,0xcf00c8463111,0xd500cd473011,0xdb00d4473112,0xe200d9473113,0xe800df473114,0xef00e4473115,0xfb00ef483116,0x10100f5483117,0x10800fa483118,0x10e0100483119,0x115010548311a,0x11c010b48311b,0x120010f49311b,0x123011148321c,0x12e011b49321d,0x135012149321e,0x13b012649321f,0x142012b493220,0x1490131493221,0x1500136493222,0x156013b493223,0x1520137483223,0x15d0140493224,0x1600142483225,0x1680149483326,0x16e014c483227,0x16f014e483327,0x1760153483328,0x17d0158483329,0x1790155473329,0x180015a47332a,0x187015f47332b,0x18e016447332c,0x195016947332d,0x192016646332d,0x199016b46332e,0x1a0017046332f,0x19d016d45332f,0x1a60174453430,0x1ab0176453331,0x1aa0176443431,0x1b1017b443432,0x1b5017d433433,0x1bd0182433434,0x1b9017f423434,0x1c10184423435,0x1c50186413436,0x1cd018a413437,0x1ca0188403437,0x1d3018f403538,0x1ce018a3f3438,0x1cf018c3f3538,0x1d4018e3e3539,0x1d801903d353a,0x1d5018d3c353a,0x1dc01923c353b,0x1d9018f3b353b,0x1de01913a353c,0x1da018f39353c,0x1e2019339353d,0x1df019138353d]
  | 16 => #[0x1de019137363d,0x1e6019637363e,0x1e2019336363e,0x1df019035363e,0x1dc018d34363e,0x1e4019234363f,0x1e1019033363f,0x1dd018d32363f,0x1da018a31363f,0x1d6018730363f,0x1d301842f363f,0x1d501872f373f,0x1d201842e373f,0x1ce01812d373f,0x1cb017e2c373f,0x1c7017b2b373f,0x1be01762b373e,0x1bb01722a373e,0x1b7016f29373e,0x1ae016929373d,0x1ab016628373d,0x1a7016327373d,0x1a9016527383d,0x1a0015f27383c,0x19e015c27373c,0x19c015b26383c,0x193015526383b,0x18f015125383b,0x185014a25383a,0x17c0143253839,0x178013f243839,0x16e0138243838,0x16a0134233838,0x1640131243837,0x1560125233836,0x14c011d233835,0x14e011f233935,0x1440117233934,0x1420115233834,0x139010f233933,0x12f0106233932,0x12400fd233931,0x11900f4233930,0x10e00eb23392f,0x10300e223392e,0xfe00de24392d,0xf200d424392c,0xe600c924392b,0xda00bf24392a,0xe100c525392a,0xd500ba253929,0xc800af253928,0xc300ab263927,0xb5009f263926,0xb700a1263a26,0xa90094263a25,0xa2008d273924,0xa3008f273a24,0x940081273a23,0x8e007d283a22,0x7d006d283a21,0x780068293a20,0x640055293a1f,0x5e00502a3a1e]
  | 17 => #[0x4400372a3a1d,0x3d00302b3a1c,0x3a00292c3a1b,0x3600262c3a1a,0x3200232d3a19,0x2e00202d3a18,0x2a001d2e3a17,0x25001a2f3a16,0x2000172f3a15,0x1b0013303a14,0x16000f303a13,0x16000f313a13,0x11000b313a12,0xb0007323a11,0x40003323a10,0x333a0f,0x343a0f,0x343a0e,0x343a0d,0x353b0d,0x363b0c,0x363a0b,0x363b0b,0x373b0a,0x383b09,0x383b08,0x393b07,0x3a3b07,0x3a3b06,0x3a3b05,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x380038413b01,0x3a003a413b02,0x520052423b03,0x580057423b04,0x6b006a433b05,0x770076443b05,0x7c007b443b06,0x8c008a453b07,0x9a0099463b08,0xa0009e463b09,0xad00ab473b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xcd00c9493b0d,0xd300ce493b0e,0xd900d44a3b0e,0xdf00da4a3b0f,0xe400df4b3b0f,0xea00e54b3b10,0xf600ef4c3b11,0x10100fa4d3b12,0x10700ff4d3b13,0x10c01044e3b13,0x11101094e3b14]
  | 18 => #[0x118010f4e3c15,0x11c01134f3c15,0x12201184f3b16,0x127011c503b16,0x12d0122503c17,0x137012b513c18,0x13d0130513b19,0x13d0130513c19,0x1470139523c1a,0x1510142533c1b,0x1580147533c1c,0x1610150543c1d,0x1680155543c1e,0x171015d553c1f,0x17b0166563c20,0x181016b563c21,0x18b0173573c22,0x1910177573c23,0x194017b583c23,0x19b017f583c24,0x1a40187593c25,0x1aa018c593c26,0x1b401935a3c27,0x1ba01985a3c28,0x1bd019b5b3c28,0x1c3019f5b3c29,0x1ca01a45b3c2a,0x1cd01a65c3c2a,0x1d301ab5c3c2b,0x1d901af5c3c2c,0x1dc01b15d3c2c,0x1e301b65d3c2d,0x1e901ba5d3c2e,0x1f201c15e3c2f,0x1f001be5d3c2f,0x1f901c55e3c30,0x1ff01c95e3c31,0x20801cf5f3c32,0x20f01d35f3c33,0x21601d75f3c34,0x21c01da5f3c35,0x22301de5f3c36,0x22501e0603c36,0x22c01e4603c37,0x22901e25f3c37,0x23301e7603c38,0x23001e55f3c38,0x23701e95f3c39,0x23901eb603c39,0x23e01ec5f3c3a,0x24401f05f3c3b,0x24b01f35f3c3c,0x24901f15e3c3c,0x25001f45e3c3d,0x24d01f35d3c3d,0x25401f65d3c3e,0x25201f45c3c3e,0x24f01f25b3c3e,0x25601f65b3c3f,0x25401f45a3c3f,0x25201f2593c3f,0x24f01f1583c3f,0x24d01ef573c3f,0x24b01ed563c3f]
  | 19 => #[0x24801eb553c3f,0x23f01e6543c3e,0x23d01e4533c3e,0x23a01e2523c3e,0x23001dd513c3d,0x22e01db503c3d,0x22b01d94f3c3d,0x22401d54f3c3c,0x22201d34e3c3c,0x21801cc4d3c3b,0x21501ca4c3c3b,0x20e01c64c3c3a,0x20b01c44b3c3a,0x20101bd4a3c39,0x1ff01bb493c39,0x1f701b6493c38,0x1f401b4483c38,0x1ed01af483c37,0x1ea01ad473c37,0x1e301a8473c36,0x1e001a5463c36,0x1d801a0463c35,0x1d5019e453c35,0x1ce0198453c34,0x1cb0196443c34,0x1c30190443c33,0x1b90188433c32,0x1b50185423c32,0x1ae0180423c31,0x1a6017a423c30,0x1a30177413c30,0x19b0172413c2f,0x1900169403c2e,0x1880163403c2d,0x184015f3f3c2d,0x17d01593f3c2c,0x17501533f3c2b,0x171014f3e3c2b,0x16901493e3c2a,0x16101423e3c29,0x15b013d3d3b29,0x15401383d3c28,0x14c01313d3c27,0x14b01303d3b27,0x14301293d3b26,0x14001263c3c26,0x137011f3c3c25,0x12e01173c3b24,0x12601103c3b23,0x11e01093c3b22,0x11801043b3b22,0x11000fc3b3b21,0x10700f53b3b20,0xff00ed3b3b1f,0xf600e63b3b1e,0xe700d83a3b1d,0xde00cf3a3b1c,0xd400c73a3b1b,0xcb00bf3a3b1a,0xc100b63a3b19,0xb700ad3a3b18,0xad00a43a3b17,0xa3009a3a3b16,0x9800903a3b15]
  | 20 => #[0x8d00863a3b14,0x82007b3a3b13,0x7600703a3b12,0x82007c3b3b12,0x7600703b3b11,0x6a00653b3b10,0x5c00583b3b0f,0x4d00493b3b0e,0x3c00383b3b0d,0x2400213b3b0c,0x3b3b0b,0x600043c3b0a,0x3c3b09,0x3c3b08,0x3d3b07,0x3d3b06,0x3d3a06,0x3d3b05,0x3d3b04,0x3e3a03,0x3e3a02,0x3e3a01,0x3f3a01,0x3f3900,0x403800,0xf000f403801,0x1c001c403802,0x400040413803,0x470047413804,0x4f004e413805,0x650064423806,0x6c006a423807,0x7e007c433808,0x840082433809,0x94009244380a,0x9b009844380b,0xaa00a645380c,0xb000ac45380d,0xbe00ba46380e,0xc500bf46380f,0xd200cc473810,0xd800d1473711,0xe400dd483812,0xf000e8493713,0xf600ee493714,0x10200f84a3715,0x10800fe4a3716,0x11401084b3717,0x11a010d4b3718,0x11f01124c3718,0x12501174c3719,0x129011c4d3719,0x13001214d371a,0x13601264d371b,0x13a012a4e371b,0x14001304e371c,0x14b01394f371d,0x151013e4f371e,0x155014250371e,0x15b014750371f,0x165014f513720,0x16f0158523721,0x1790160533722,0x178015f533622]
  | 21 => #[0x1820167543623,0x188016b543624,0x18c016e553624,0x1920173553625,0x19c017b563626,0x1a50182573627,0x1ae0189583628,0x1b5018e583629,0x1b80190593629,0x1be019559362a,0x1c7019b5a362b,0x1d101a25b362c,0x1da01a85c362d,0x1e301af5d362e,0x1eb01b35e352f,0x1f101b65e3530,0x1f401b95f3530,0x1fd01be603531,0x20301c1603532,0x20501c4613532,0x20c01c7613533,0x20e01c9623533,0x21501cc623534,0x21701ce633534,0x21d01d1633535,0x22001d3643535,0x22601d6643536,0x22801d7653536,0x22d01d7653437,0x23101dc663537,0x23701de663538,0x23601db663438,0x23801dd673438,0x23f01df673439,0x24101e0683439,0x24701e368343a,0x24901e469343a,0x25001e669343b,0x25201e76a343b,0x25801e96a343c,0x25a01ea6b343c,0x25901e66b333c,0x26001ec6b343d,0x25f01e86b333d,0x26101e96c333d,0x26701ea6c333e,0x26901eb6d333e,0x26f01ed6d333f,0x26e01e86d323f,0x27101ee6e333f,0x27001e96e323f,0x26601e26d313e,0x26401e16c313e,0x25e01e06c313d,0x25b01df6b313d,0x25301dd6a313c,0x25101d86a303c,0x24901d669303b,0x24101d368303a,0x23801d0673039,0x23601cf663039,0x23001cd663038,0x22e01cb653038,0x22701c9653037]
  | 22 => #[0x22501c8643037,0x22301c4642f37,0x21d01c2642f36,0x21501be632f35,0x21201bc622f35,0x20c01ba622f34,0x20a01b8612f34,0x20401b5612f33,0x1fb01b1602f32,0x1f801af5f2f32,0x1f201ac5f2f31,0x1f001aa5e2f31,0x1e801a45e2e30,0x1e501a25d2e30,0x1df019f5d2e2f,0x1dd019d5c2e2f,0x1d6019a5c2e2e,0x1ce01945b2e2d,0x1c5018f5a2e2c,0x1bc0189592e2b,0x1b60185592e2a,0x1b20182582e2a,0x1ac017f582e29,0x1a8017a572d29,0x1a20176572d28,0x19f0173562d28,0x1990170562d27,0x196016d552d27,0x1900169552d26,0x1860162542d25,0x180015e542d24,0x17d015b532d24,0x1770157532d23,0x1730153522d23,0x16d014f522d22,0x1630147512d21,0x15a013f502d20,0x159013e502c20,0x153013a502c1f,0x14f01364f2c1f,0x14901314f2c1e,0x145012d4e2c1e,0x13f01294e2c1d,0x13901244e2c1c,0x12e011c4d2c1b,0x12401124c2c1a,0x11901094b2c19,0x11301044b2c18,0x10800fb4a2c17,0x10200f64a2c16,0x10200f54a2b16,0xf600eb492b15,0xeb00e0482b14,0xe500db482b13,0xd800d0472b12,0xd200ca472b11,0xc600bf462b10,0xbf00b9462b0f,0xb900b2452b0f,0xb200ad452b0e,0xac00a7452b0d,0x9e0099442b0c,0x970093442a0b,0x870084432a0a]
  | 23 => #[0x81007e432a09,0x7b0079432a08,0x690067422a07,0x620061422a06,0x4d004c412a05,0x460045412a04,0x3f003f412903,0x250025402a03,0x1a001a402a02,0xf000e402901,0x402900,0x3f2900,0x3f2901,0x3f2902,0x3e2903,0x3e2904,0x3e2905,0x3e2806,0x3d2807,0x3d2808,0x3d2809,0x2700243d280a,0x3900363d280b,0x30002c3c280c,0x41003d3c280d,0x4f004a3c270e,0x5d00573c280f,0x6800613c2710,0x73006b3c2711,0x7d00753c2712,0x87007e3c2713,0x9100873c2714,0x9a008f3c2715,0xa400973c2716,0xad009f3c2717,0xb500a73c2718,0xb400a63c2618,0xbd00ad3c2619,0xc500b43c261a,0xcd00bc3d261a,0xd500c23d261b,0xdd00c93d261c,0xe500d03d261d,0xec00d63d261e,0xf400dc3d261f,0xfa00e23e261f,0x10000e63e2520,0x10800ec3e2521,0x10f00f23e2522,0x11c00fc3f2523,0x12301023f2524,0x12b01073f2525,0x1370110402526,0x135010e402426,0x13e0115402527,0x149011e412528,0x147011b412428,0x14e0120412429,0x159012842242a,0x160012c42242b,0x16a013443242c,0x171013843242d,0x175013b44242d,0x17c013f44242e]
  | 24 => #[0x17d013e45232e,0x184014245232f,0x18a0145452330,0x18e0148462330,0x194014b462331,0x19e0151472332,0x1a80156482333,0x1af0157492234,0x1b60159492235,0x1b9015b4a2235,0x1bf015e4a2236,0x1c201604b2236,0x1c501624c2236,0x1cb01644c2237,0x1d401674d2238,0x1d201624d2138,0x1db01654e2139,0x1de01664f2139,0x1e401684f213a,0x1e7016950213a,0x1f0016b51213b,0x1f0016652203b,0x1f6016752203c,0x1f8016853203c,0x1fb016954203c,0x201016a54203d,0x203016a55203d,0x206016b56203d,0x2030164561f3d,0x2090164561f3e,0x20b0165571f3e,0x20e0165581f3e,0x2100166591f3e,0x2160166591f3f,0x21801665a1f3f,0x215015e5a1e3f,0x218015f5b1e3f,0x21a015f5c1e3f,0x21c015f5d1e3f,0x21c01565e1d3f,0x21e01575f1d3f,0x2200157601d3f,0x21b0157601d3e,0x218014e601c3e,0x21a014e611c3e,0x215014e611c3d,0x218014e621c3d,0x213014e621c3c,0x2100146621b3c,0x20b0146621b3b,0x20d014b631b3b,0x208014b631b3a,0x200014b631a39,0x1fb014b631a38,0x1f40146621a37,0x1f6014b631a37,0x1ef0146621a36,0x1e70146621935,0x1e30146621934,0x1db0141611933,0x1d60141611932,0x1d10141611931,0x1cf0141611831,0x1c7013d601830]
  | 25 => #[0x1c2013d60182f,0x1bb01385f182e,0x1b601385f182d,0x1ae01325e182c,0x1a901325e182b,0x1a701325e172b,0x1a0012d5d172a,0x19b012d5d1729,0x19801285c1729,0x19301285c1728,0x18e01285c1727,0x18901235b1627,0x18601235b1726,0x17c011d5a1625,0x178011d5a1624,0x1740118591624,0x1700118591623,0x1670113581622,0x1630113581621,0x15f0112571621,0x159010c571520,0x151010856151f,0x14c010856151e,0x148010755151e,0x144010755151d,0x140010554151d,0x13b010454151c,0x137010454151b,0x132010153151b,0x12e010053151a,0x12500fc521519,0x12400f7521419,0x11f00f6521418,0x11b00f3511418,0x11200ef501417,0x10d00ed501416,0x10400e84f1415,0xfb00e14e1414,0xf600df4e1413,0xec00d84d1412,0xe200cf4c1311,0xd700c74b1310,0xd300c54b130f,0xcd00bf4a130f,0xc900bc4a130e,0xbe00b349130d,0xb900b049130c,0xb200a848120c,0xae00a648130b,0xa2009c47130a,0xa2009b47120a,0x950090461209,0x91008d461208,0x880084451208,0x840080451207,0x750073441206,0x650064431205,0x610061431204,0x530052421104,0x4f004f421103,0x380038411102,0x380038411101,0x401100,0x3f1100]
  | 26 => #[0x3e1101,0x3d1101,0x3d1102,0x3d1003,0x3c1003,0x3b1004,0x3b1005,0x3a1006,0x391007,0x391008,0x390f08,0x381009,0x38100a,0x370f0a,0x370f0b,0x360f0c,0x350f0d,0x340f0e,0x340f0f,0x330f10,0x330e10,0x330e11,0x320e12,0x320e13,0x310e14,0x300e15,0x300e16,0x2f0e17,0x2f0d18,0x2e0d19,0x2d0d1a,0x2d0d1b,0x2c0d1c,0x2c0c1d,0x2c0d1e,0x2b0d1e,0x2b0c1f,0x2b0c20,0x2a0c21,0x2a0c22,0x290c23,0x290c24,0x290b24,0x290b25,0x280b26,0x280b27,0x280b28,0x100001280b29,0x270b29,0xf0001270b2a,0x270a2a,0x1c0004270a2b,0x3c0012270a2c,0x51001e270a2d,0x620027270a2e,0x52001c27092e,0x70002f270a2f,0x620026260a2f,0x620023260930,0x70002c270930,0x7d0032270931,0x70002b260931,0x880038270932,0x93003e270933]
  | 27 => #[0x850032270833,0x900037270834,0x9a003c270835,0xa30040270836,0x9e0039280736,0xb50048280837,0xa7003c280737,0xaf003f280738,0xbf0045290739,0xc6004729073a,0xbe003e2a063a,0xc500402a063b,0xcc00422b063b,0xd200442b063c,0xd900462c063c,0xdf00472c063d,0xce003a2c053d,0xd4003c2d053d,0xda003d2e053d,0xdf003e2e053e,0xd100322f043e,0xd7003330043e,0xdb003430043f,0xe1003531043f,0xe6003632043f,0xeb003733043f,0xd2002833033f,0xd7002934033f,0xdc002a35033f,0xc0001c36023f,0xe1002a36033f,0xc5001c37023f,0xc9001c38023f,0xcd001d39023f,0xca001d39023e,0xce001d3a023e,0x9c000e3a013e,0x9f000e3b013e,0xa2000e3c013e,0xa1000e3c013d,0xa4000e3d013d,0x3d003d,0xa6000e3e013d,0x3e003c,0x3f003c,0x40003c,0x40003b,0x38003841003b,0x4f004f42003a,0x61006143003a,0x610061430039,0x700070440039,0x700070440038,0x7d007d450037,0x7d007d450036,0x890089460036,0x890089460035,0x940094470034,0x940094470033,0x9e009e480033,0x9e009e480032,0xa800a8490031,0xa800a8490030,0xa800a849002f]
  | 28 => #[0xb100b14a002f,0xb100b14a002e,0xb100b14a002d,0xb100b14a002c,0xb900b94b002b,0xb900b94b002a,0xb900b94b0029,0xb900b94b0028,0xb900b94b0027,0xb900b94b0026,0xb900b94b0024,0xb900b94b001b,0xb100b14a0017,0xa900a8490116,0xa900a8490115,0xa800a8490114,0xa1009e480113,0xa0009e480112,0x9f009e480111,0x970094470110,0x95009447010f,0x9d009447020f,0x9b009447020e,0x93008946020e,0x91008946020d,0x8e008946020c,0x83007d45020b,0x80007d45020a,0x760070440309,0x730070440308,0x700070440207,0x650061430307,0x620061430306,0x610061430305,0x4f004f420304,0x4f004f420303,0x380038410303,0x380038410302,0x380038410401,0xa0009400401,0x400400,0x3f0400,0x3e0401,0x3d0402,0x3d0403,0x3c0404,0x3b0505,0x3b0506,0x3a0507,0x390508,0x380509,0x38050a,0x37060a,0x37060b,0x36060c,0x36060d,0x35060e,0x34060f,0x340610,0x330611,0x320611,0x320612,0x310712,0x310713]
  | 29 => #[0x300714,0x300715,0x2f0715,0x2f0716,0x2e0717,0x2d0717,0x2d0818,0x2c0819,0x2c071a,0x2b081a,0x2b081b,0x2a081c,0x29081c,0x29081d,0x28081e,0x28081f,0x27091f,0x270920,0x260920,0x260921,0x250921,0x250922,0x250923,0x240923,0x240924,0x230a24,0x230a25,0x220925,0x220a26,0x210a27,0x210a28,0x200a28,0x200a29,0x1f0a2a,0x1f0b2a,0x1f0b2b,0x1e0b2b,0x1e0b2c,0x1d0b2c,0x1d0b2d,0x1c0b2e,0x1c0b2f,0x1b0b2f,0x1b0c30,0x1a0c30,0x1a0c31,0x190c31,0x190c32,0x190c33,0x180c33,0x180d34,0x170d34,0x170c34,0x170d35,0x160d36,0x160d37,0x150d37,0x150e37,0x34000c150e38,0x140e38,0x3d000f140e39,0x190003130e39,0x440012130e3a,0x5e001f130e3b]
  | 30 => #[0x4c0016120e3b,0x600022120f3b,0x74002e120f3c,0x660025110f3c,0x790030110f3d,0x87003b11103d,0x97004511103e,0xa2004e11113e,0xb9005d12113f,0xb0005711113f,0xc1006313113f,0xca006c13123f,0xd1007114123f,0xe1007f15133f,0xd9007715123f,0xe7008416133f,0xdc007e16133e,0xe3008317133e,0xea008b17143e,0xf1009018143e,0xe6008918143d,0xed008e19143d,0xf300931a143d,0xe9008d1a143c,0xf000921b143c,0xf600991b153c,0xf200981c153b,0xf8009d1d153b,0xee00971d153a,0xf5009c1e153a,0xf1009b1f1539,0xf700a0201539,0xfd00a6201639,0xf300a0201638,0xf900a5211638,0xef009f211637,0xf600a4221637,0xf200a3231636,0xfd00ae241736,0xf400a8241735,0xf500a7251635,0xf000a7251734,0xf700ad261734,0xed00a7261733,0xf400ac271733,0xea00a6271732,0xe700a5281731,0xeb00aa281831,0xf200b0291831,0xe800a9291830,0xef00af2a1830,0xe500a92a182f,0xec00ae2b182f,0xe300a82b182e,0xe900ae2c182e,0xe000a72c182d,0xe700ad2d182d,0xdd00a72d182c,0xe800b12e192c,0xde00ab2e192b,0xdc00aa2f192a,0xda00aa301929,0xd100a3301928,0xd800aa311928]
  | 31 => #[0xcf00a3311927,0xcd00a3321926,0xc600a0321a25,0xce00a6331a25,0xc400a0331a24,0xcc00a6341a24,0xc300a0341a23,0xc100a0351a22,0xb80099351a21,0xb70099361a20,0xae0092361a1f,0xb8009c371b1f,0xaf0095371b1e,0xa6008d371b1d,0xa6008e381b1c,0xa5008f391b1b,0x9c0088391b1a,0x9c00893a1b19,0x9300813a1b18,0x8a00793a1b17,0x8b007b3a1c17,0x9600853b1c17,0x8c007d3b1c16,0x8300753b1c15,0x8400783c1c14,0x7b006f3c1c13,0x7100673c1c12,0x74006b3d1c11,0x6a00623d1c10,0x61005a3d1d0f,0x66005f3e1d0e,0x5c00563e1d0d,0x52004d3e1d0c,0x4700423e1d0b,0x3a00373e1d0a,0x4600423f1d09,0x3b00383f1d08,0x2f002d3f1e07,0x20001f3f1e06,0x500043f1e05,0x3f1e04,0x3f1e03,0x3f1e02,0x3f1e01,0x3f1e00,0x3f1f00,0x3f1f01,0x3f1f02,0x3f1f03,0x3f1f04,0x700063f1f05,0x2100203f1f06,0x30002e3f1f07,0x3e2007,0x1b00193e2008,0x2f002c3e2009,0x3d003a3e200a,0x4900453e200b,0x5400503e200c,0x41003c3d200c,0x4e00493d200d,0x5a00533d200e,0x64005e3d200f,0x56004f3c210f]
  | 32 => #[0x62005a3c2110,0x6d00643c2111,0x77006e3c2112,0x6a00613b2112,0x75006b3b2113,0x8000743b2114,0x7e00723a2115,0x89007c3a2116,0x88007a392117,0x8a007c392217,0x940085392218,0x9e008e392219,0x940084382219,0x9e008d38221a,0x9f008d37221b,0xa9009537221c,0xaa009536221d,0xb4009e36221e,0xb800a035231f,0xc100a9352320,0xc300a9342321,0xcd00b1342322,0xc500aa332322,0xcf00b2332323,0xc800ab322323,0xd200b3322324,0xdb00bb322325,0xd400b4312325,0xd600b7312425,0xd900b8302426,0xe300c0302427,0xdc00ba2f2427,0xe600c22f2428,0xe900c32e2429,0xec00c52d242a,0xf600cd2d242b,0xf000c72c242b,0xf900ce2c242c,0xf600cc2b252c,0xff00d32b252d,0xf700ca2a242d,0x10300d52a252e,0x10700d729252f,0x10100d228252f,0x10b00d9282530,0x10f00db272531,0x11300de262532,0x11700e0252533,0x11a00e3252633,0x11400de242633,0x11e00e6242634,0x11900e1232634,0x12300e8232635,0x11d00e3222635,0x12700eb222636,0x12200e6212636,0x12c00ed212637,0x12700e8202637,0x12a00ec202737,0x12e00ef1f2738,0x12900ea1e2738,0x13300f11e2739,0x12e00ed1d2739,0x13800f41d273a]
  | 33 => #[0x13300f01c273a,0x13800f21b273b,0x13b00f61b283b,0x13600f21a283b,0x13d00f51a273c,0x14000f91a283c,0x13b00f519283c,0x13600f018283c,0x14100f818283d,0x13c00f317283d,0x14100f616283e,0x14400fa16293e,0x13f00f615293e,0x13a00f214293e,0x14500f914293f,0x14000f513293f,0x14300f9132a3f,0x13b00f112293f,0x13e00f5122a3f,0x13900f0112a3f,0x13c00f4112b3f,0x12c00e7102b3e,0x13100ec112b3e,0x12000de102b3d,0x12600e3112b3d,0x12900e7112c3d,0x11d00de112c3c,0x12300e3122c3c,0x11700da122c3b,0x11d00df132c3b,0x11100d6132c3a,0x10b00d2142c39,0x10e00d6142d39,0x10200cc142d38,0x10800d2152d38,0xfc00c8152d37,0xf600c4162d36,0xe900b9162d35,0xf000c0172d35,0xe300b5172d34,0xea00bb182d34,0xdd00b0182d33,0xe000b4182e33,0xd900af192e32,0xcc00a4192e31,0xd300ab1a2e31,0xc6009f1a2e30,0xcd00a71b2e30,0xbf009b1b2e2f,0xb900961c2e2e,0xaa00891c2e2d,0xb300911d2e2d,0xa400841d2e2c,0xa700871d2f2c,0xb000901e2f2c,0xa000821e2f2b,0x9a007d1f2f2a,0x89006e1f2f29,0x940078202f29,0x820068202f28,0x7b0063212f27,0x74005d222f26,0x6d0057232f25,0x670052242f24]
  | 34 => #[0x6a0055243024,0x52003f243023,0x4a0038253022,0x410030263021,0x380028273020,0x27301f,0x2e002028301f,0x28301e,0x22001529301e,0x29301d,0x2a301c,0x2b301b,0x2b301a,0x2c301a,0x2c3119,0x2d3119,0x2d3018,0x2e3117,0x2f3116,0x303115,0x303114,0x313114,0x323113,0x323112,0x333111,0x343110,0x34310f,0x35310e,0x36310d,0x36320d,0x36320c,0x37320c,0x37320b,0x38320a,0x393209,0x393208,0x3a3208,0x3a3207,0x3b3206,0x3b3205,0x3c3205,0x3c3204,0x3d3203,0x3d3202,0x3e3301,0x3f3200,0x3f3300,0x403300,0xf000f403301,0x3a003a413302,0x40003f413303,0x570057423304,0x5d005d423305,0x70006f433306,0x760075433307,0x870085443308,0x8d008b443309,0x93009144330a,0x9c009945340a,0xa2009f45340b,0xa800a545330c,0xa900a545340c,0xb600b246340d,0xbd00b846340e]
  | 35 => #[0xc300be46340f,0xd000ca473410,0xd600d0473411,0xdd00d5473412,0xe300db483412,0xe900e1483413,0xef00e6483414,0xf600ec483415,0x10200f7493416,0x10800fc493417,0x10f0103493518,0x1150107493419,0x1160108493519,0x11c010e49351a,0x12801184a351b,0x12e011d4a351c,0x13501234a351d,0x13b01284a351e,0x142012d4a351f,0x14901334a3520,0x14f01384a3521,0x156013d4a3522,0x15d01434a3523,0x16401484a3524,0x16b014d4a3525,0x16c014f4a3625,0x17201544a3626,0x17901594a3627,0x180015e4a3628,0x18701634a3629,0x1840160493629,0x18b016549362a,0x192016b49362b,0x199017049362c,0x1a0017549362d,0x19c017248362d,0x1a4017748362e,0x1ab017c48362f,0x1a8017947362f,0x1af017e473630,0x1b60183473631,0x1b70185473731,0x1be018a473732,0x1bb0187463732,0x1c3018c463733,0x1c7018e453734,0x1ce0193453735,0x1cb0190443735,0x1d30195443736,0x1d00192433736,0x1d70197433737,0x1d40195423737,0x1dc0199423738,0x1d90197413738,0x1e1019c413739,0x1de0199403739,0x1e5019e40373a,0x1e701a040383a,0x1e4019e3f383a,0x1e2019b3f373a,0x1eb01a23f383b,0x1e801a03e383b,0x1e5019d3d383b,0x1ed01a23d383c]
  | 36 => #[0x1e9019f3c383c,0x1ee01a13b383d,0x1eb019f3a383d,0x1f301a33a383e,0x1f001a139383e,0x1ec019e38383e,0x1e9019b37383e,0x1f101a037383f,0x1ee019e36383f,0x1ed019e35393f,0x1eb019b35383f,0x1e9019b34393f,0x1e6019833393f,0x1e3019532393f,0x1e0019331393f,0x1dc019030393f,0x1d9018d2f393f,0x1d5018a2e393f,0x1c901812d393e,0x1c6017e2c393e,0x1ba01752b393d,0x1bb01782b3a3d,0x1b801742a3a3d,0x1b601722a393d,0x1ab016b293a3c,0x19e0161283a3b,0x1910157273a3a,0x1880150273a39,0x184014c263a39,0x17a0145263a38,0x171013d263a37,0x1630132253a36,0x159012a253a35,0x14f0122253a34,0x145011a253a33,0x13b0112253a32,0x132010c253b31,0x1260101253a30,0x1280103253b30,0x11d00fa253b2f,0x11200f1253b2e,0x10700e8253b2d,0xfc00de253b2c,0x10200e4263b2c,0xf700da263b2b,0xeb00d0263b2a,0xdf00c5263b29,0xd300ba263b28,0xda00c1273b28,0xce00b6273b27,0xc100ab273b26,0xbc00a6283b25,0xae009a283b24,0xa0008d283b23,0xa90096293b23,0x9a0089293b22,0x8b007a293b21,0x8500762a3b20,0x7400652a3b1f,0x6e00602b3b1e,0x5a004d2b3b1d,0x5400472c3b1c,0x40002d2c3b1b,0x3c002a2d3b1a]
  | 37 => #[0x3800282d3b19,0x3400252e3b18,0x3000222f3b17,0x2b001e2f3b16,0x27001b303b15,0x2d0020303c15,0x28001c313c14,0x1c0014313b13,0x1d0015323c12,0x170010323c11,0xb0007333b10,0x11000c333c10,0xa0007333c0f,0xa0007343c0f,0x30002343c0e,0x353c0d,0x363c0c,0x363c0b,0x373c0b,0x373c0a,0x383c09,0x383c08,0x393c07,0x3a3c07,0x3a3c06,0x3a3c05,0x3b3c05,0x3c3c04,0x3c3c03,0x3d3c02,0x3e3c01,0x3e3c00,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x660065433c04,0x6b006b433c05,0x770076443c05,0x7c007b443c06,0x860085453c06,0x8c008b453c07,0x9a0099463c08,0xa0009e463c09,0xae00ab473c0a,0xbb00b8483c0b,0xc000bd483c0c,0xcd00c9493c0d,0xd900d54a3c0e,0xdf00da4a3c0f,0xe500e04b3c0f,0xf000ea4c3c10,0xf600f04c3c11,0x10100fa4d3c12,0x10700ff4d3c13,0x10c01044e3c13,0x11201094e3c14,0x127011d503c16,0x1310126513c17,0x1410134523c19,0x14b013d533c1a,0x1550146543c1b]
  | 38 => #[0x15b014b543c1c,0x1650154553c1d,0x16b0158553c1e,0x1750161563c1f,0x17f0169573c20,0x185016e573c21,0x18e0176583c22,0x198017e593c23,0x19e0182593c24,0x1a7018a5a3c25,0x1ad018f5a3c26,0x1b701965b3c27,0x1c0019d5c3c28,0x1c601a25c3c29,0x1d001a95d3c2a,0x1d601ad5d3c2b,0x1df01b45e3c2c,0x1e501b85e3c2d,0x1ec01bc5e3c2e,0x1ef01bf5f3c2e,0x1f501c35f3c2f,0x1fb01c75f3c30,0x1fe01c9603c30,0x20501cd603c31,0x20b01d1603c32,0x21401d7613c33,0x21b01db613c34,0x22101df613c35,0x22801e2613c36,0x22e01e6613c37,0x23501e9613c38,0x23c01ed613c39,0x24201f0613c3a,0x24901f3613c3b,0x25001f6613c3c,0x24d01f5603c3c,0x25401f8603c3d,0x25901f95f3c3e,0x25601f75e3c3e,0x25d01fb5e3c3f,0x25b01f95d3c3f,0x25901f75c3c3f,0x24601ec573c3e,0x24401ea563c3e,0x24101e8553c3e,0x24001e5553b3e,0x23d01e3543b3e,0x23601e0543b3d,0x23501e1533c3d,0x23101dc523b3d,0x22a01d8523b3c,0x22801d6513b3c,0x22501d4503b3c,0x21c01ce4f3b3b,0x21901cc4e3b3b,0x21201c84e3b3a,0x20f01c64d3b3a,0x20501bf4c3b39,0x1fb01b94b3b38,0x1f801b64a3b38,0x1f101b24a3b37,0x1ee01af493b37,0x1e701ab493b36,0x1dd01a3483b35]
  | 39 => #[0x1da01a1473b35,0x1d2019c473b34,0x1cf0199463b34,0x1c80194463b33,0x1be018c453b32,0x1b30184443b31,0x1ab017e443b30,0x1a8017c433b30,0x1a10176433b2f,0x196016d423b2e,0x18e0168423b2d,0x18b0164413b2d,0x18a0163413a2d,0x183015f413b2c,0x1770154403a2b,0x16f014e403a2a,0x1670148403a29,0x16301443f3a29,0x15b013d3f3a28,0x15301373f3a27,0x14f01333e3a27,0x147012c3e3a26,0x13f01263e3a25,0x137011f3e3a24,0x132011a3d3a24,0x12a01143d3a23,0x122010d3d3a22,0x11a01063d3a21,0x10c00f93c3a20,0x10400f23c3a1f,0xfb00eb3c3a1e,0xf200e33c3a1d,0xea00db3c3a1c,0xe100d43c3a1b,0xda00cd3b3a1b,0xd100c53b3a1a,0xc800bc3b3a19,0xbf00b43b3a18,0xb500ab3b3a17,0xab00a23b3a16,0xab00a13b3916,0xa100993b3a15,0x97008f3b3a14,0x8b00843b3913,0x80007a3b3912,0x75006f3b3911,0x6800633b3910,0x6a00653c390f,0x5d00593c390e,0x4f004c3c390d,0x3f003c3c390c,0x2c00293c390b,0x3c390a,0x3c3909,0x3d3908,0x3d3907,0x3d3906,0x3d3905,0x3e3904,0x3e3903,0x3e3902,0x3f3901,0x3f3800,0x3a003a413802]
  | 40 => #[0x5e005d423805,0x770076433807,0xa300a045380b,0xb800b446380d,0xcb00c647380f,0xd800d2483810,0xde00d7483711,0xea00e3493812,0xfc00f34a3714,0x10d01034b3716,0x118010d4c3717,0x13401254e371a,0x14501344f371c,0x14f013d50371d,0x159014551371e,0x15f014a51371f,0x1690153523720,0x173015b533721,0x17d0163543722,0x17c0162543622,0x18f0172563624,0x1950176563625,0x19f017e573626,0x1a80185583627,0x1bb01935a3629,0x1c101975a362a,0x1ca019e5b362b,0x1d301a55c362c,0x1dd01ab5d362d,0x1e601b15e362e,0x1ed01b55f352f,0x1f601bb603530,0x1ff01c0613531,0x20801c6623532,0x21a01d0643534,0x22201d5653535,0x22b01d9663536,0x23001d9663437,0x23a01e0673538,0x26b01e76c323f,0x26101e06b313e,0x25901de6a313d,0x24f01d769303c,0x25101dc69313c,0x24701d468303b,0x23e01d267303a,0x23401cd653039,0x22b01ca643038,0x22101c2632f37,0x21b01c0632f36,0x21801be622f36,0x21001ba612f35,0x20701b6602f34,0x20101b4602f33,0x1fe01b25f2f33,0x1f601ad5e2f32,0x1ed01a85d2f31,0x1e301a05c2e30,0x1da019b5b2e2f,0x1d401985b2e2e,0x1d101955a2e2e,0x1cb01925a2e2d,0x1c2018c592e2c,0x1b90186582e2b]
  | 41 => #[0x1af0180572e2a,0x1a60179562e29,0x1a50177562d29,0x19c0171552d28,0x192016a542d27,0x18c0166542d26,0x1890163532d26,0x183015f532d25,0x1790157522d24,0x1700150512d23,0x16a014c512d22,0x1600144502d21,0x156013c4f2d20,0x155013a4f2c20,0x14b01324e2c1f,0x13b01254d2c1d,0x13401204d2c1c,0x12a01174c2c1b,0x11f010e4b2c1a,0x11501054a2c19,0x10e01004a2c18,0x10300f6492c17,0xfd00f0492c16,0xfc00f0492b16,0xf100e5482b15,0xdf00d5472b13,0xcc00c4462b11,0xab00a5442b0e,0xa4009f442b0d,0x8e008a432a0b,0x760074422a09,0x70006d422a08,0x540053412a06,0x3e2807,0x4800443d280c,0x5500503d280d,0x60005a3d270e,0x6c00663d280f,0x75006e3d2710,0x7f00773d2711,0x8900803d2712,0x9200893d2713,0x9b00913d2714,0xa400993d2715,0xac00a03d2716,0xb500a83d2717,0xbd00af3d2718,0xbc00ae3d2618,0xcc00bc3e2619,0xd400c33e261a,0xdc00c93e261b,0xe300cf3e261c,0xeb00d63e261d,0xf900e23f261e,0x10000e83f261f,0x10600ec3f2520,0x11300f6402521,0x11a00fc402522,0x1210101402523,0x12d010a412524,0x134010f412525,0x13b0114412526,0x13f0118422526,0x13e0116422426]
  | 42 => #[0x146011d422527,0x14d0122422528,0x14f0123432428,0x1560127432429,0x15d012b43242a,0x161012f44242a,0x167013344242b,0x172013a45242c,0x178013e45242d,0x183014446242e,0x181014146232e,0x18b014747232f,0x191014b472330,0x195014d482330,0x19b0150482331,0x19e0153492331,0x1a50156492332,0x1ae015b4a2333,0x1b6015b4b2234,0x1bc015d4b2235,0x1bf015f4c2235,0x1c801634d2236,0x1cb01654e2236,0x1d101674e2237,0x1d401694f2237,0x1da016a4f2238,0x1d801654f2138,0x1db0166502138,0x1e10168502139,0x1e30169512139,0x1ec016c52213a,0x1f5016e53213b,0x1f7016f54213b,0x1f5016854203b,0x1fd016a55203c,0x200016a56203c,0x208016c57203d,0x20b016c58203d,0x2080165581f3d,0x21301665a1f3e,0x21501665b1f3e,0x21b01675b1f3f,0x21d01675c1f3f,0x21f015f5e1e3f,0x221015f5f1e3f,0x2230157611d3f,0x2250157621d3f,0x2200157621d3e,0x21d014e621c3e,0x21f014e631c3e,0x21a014e631c3d,0x215014e631c3c,0x2140150641b3c,0x20f0150641b3b,0x20a0150641b3a,0x2030150641a39,0x1fe0150641a38,0x1f90150641a37,0x1f2014b631a36,0x1ea014b631935,0x1e5014b631934,0x1de0146621933,0x1d90146621932,0x1ca0141611830]
  | 43 => #[0x1be013d60182e,0x1b101385f182c,0x1a301325e172a,0x18c01285c1627,0x3c1004,0x3a1007,0x350f0e,0x340f10,0x340e10,0x330e12,0x320e14,0x310e15,0x300e17,0x2f0d19,0x2e0d1a,0x2e0d1b,0x2d0d1c,0x2d0c1d,0x2c0c1f,0x2b0c21,0x2b0c22,0x2a0c23,0x2a0c24,0x2a0b24,0x2a0b25,0x290b26,0x290b27,0x130002290b28,0x380013290b29,0x4e0020290b2a,0x3d0014290a2a,0x3d0013280a2b,0x51001e280a2c,0x620028280a2d,0x700030280a2e,0x62002528092e,0x7d0037280a2f,0x7c0033280930,0x880039280931,0x92003f280932,0x9c0043280933,0x99003e290833,0xa30042290834,0xac0045290835,0xb40049290836,0xaf00412a0736,0xc4004f2a0837,0xb700442a0737,0xbf00462a0738,0xc600492b0738,0xcd004b2b0739,0xd4004d2b073a,0xcc00432c063a,0xd200452c063b,0xd900472d063b,0xdf00482d063c,0xe5004a2e063c,0xf0004c2f063d,0xe0003f2f053d,0xe5004030053d,0xea004130053e,0xef004231053e,0xdc003431043e,0xe1003532043e]
  | 44 => #[0xe6003633043e,0xef003734043f,0xf4003835043f,0xe5002b37033f,0xe9002b38033f,0xed002b39033f,0xd0001d3a023f,0xd4001d3b023f,0xd7001d3c023f,0xd6001d3c023e,0xa5000e3d013e,0xa7000e3e013e,0xa8000e3f013d,0x40003d,0xaa000e40013d,0x38003841003c,0x4f004f42003c,0x61006143003b,0x70007044003b,0x70007044003a,0x7d007d45003a,0x7d007d450039,0x890089460039,0x890089460038,0x940094470038,0x940094470037,0x9e009e480036,0x9e009e480035,0xa800a8490035,0xa800a8490034,0xb100b14a0033,0xb100b14a0032,0xb900b94b0031,0xb900b94b0030,0xb900b94b002f,0xc200c24c002e,0xc200c24c002d,0xc200c24c002c,0xc200c24c002b,0xc200c24c002a,0xca00ca4d0029,0xca00ca4d0028,0xca00ca4d0027,0xca00ca4d0026,0xca00ca4d0025,0xca00ca4d0024,0xca00ca4d0023,0xca00ca4d0022,0xc200c24c0021,0xc200c24c0020,0xc200c24c001f,0xc200c24c001e,0xc200c24c001d,0xc200c24c001c,0xb900b94b001a,0xb900b94b0019,0xb900b94b0018,0xb100b14a0116,0xb100b14a0115,0xb100b14a0015,0xa800a8490113,0xa800a8490112,0x9e009e480110,0x9e009e48010f]
  | 45 => #[0x8c008946020b,0x80007d450309,0x710070440307,0x3e0400,0x3b0404,0x35060d,0x33060f,0x330610,0x310612,0x2b071a,0x2a081b,0x27081f,0x850038120f3d,0x92004212103d,0xa1004b12103e,0xac005512113e,0xc9006914113f,0xe0007c16123f,0xee008917133f,0xea008818133e,0xf1008d19133e,0xf7009419143e,0xfd00991a143e,0xfa00981b143d,0xf600971c143c,0xfc009b1d143c,0x10200a31d153c,0xfe00a21e153b,0x10400a61f153b,0xfb00a11f153a,0x10100a520153a,0xfd00a4211539,0x10900b0221639,0xff00aa221638,0x10500af231638,0xfc00a9231637,0x10200ae241637,0xff00ad251636,0x10300b3251736,0x10000b2261735,0xfb00ac261635,0xfd00b2271734,0x10300b6281734,0xfa00b1281733,0x10000b6291733,0xf700b0291732,0xf400b02a1731,0xf800b52a1831,0xfe00ba2b1831,0xf500b42b1830,0xf200b42c182f,0xf800b92d182f,0xf000b32d182e,0xf600b82e182e,0xed00b32e182d,0xeb00b22f182c,0xee00b72f192c,0xec00b630192b,0xe300b030192a,0xe900b631192a,0xe100b0311929,0xe700b6321929,0xdf00b0321928,0xdd00b0331927]
  | 46 => #[0xd400a9331926,0xdb00b0341926,0xd500ad341a25,0xd300ad351a24,0xca00a6351a23,0xd200ad361a23,0xc900a7361a22,0xc000a0361a21,0xc800a7371a21,0xbf00a0371a20,0xbe00a1381a1f,0xc000a4381b1f,0xb8009d381b1e,0xb7009e391b1d,0xae0097391b1c,0xb7009f3a1b1c,0xae00983a1b1b,0xa500913a1b1a,0xa600923b1b19,0x9d008b3b1b18,0x9400833b1b17,0x9f008f3c1c17,0x9600873c1c16,0x8e00803c1c15,0x8f00823d1c14,0x86007b3d1c13,0x7d00733d1c12,0x8000763e1c11,0x78006f3e1c10,0x6f00683e1d0f,0x62005d3f1d0c,0x5900553f1d0b,0x50004c3f1d0a,0x230023401e03,0x190019401e02,0xe000e401e01,0x401e00,0x3e1f06,0x3e1f07,0x1c00193d200a,0x31002d3d200b,0x4700413c200e,0x55004e3c200f,0x51004a3b2110,0x5e00563b2111,0x68005e3a2113,0x7300683a2114,0x720066392115,0x7d0070392116,0x7e0071382217,0x8a007b382218,0x8a007a372219,0x95008437221a,0x95008336221b,0xa0008d36221c,0xa1008d35221d,0xac009635221e,0xa3008d34221e,0xaf009834231f,0xb10099332320,0xbb00a2332321,0xbe00a3322322,0xc000a4312323,0xca00ac312324]
  | 47 => #[0xcd00ae302325,0xc800a92f2425,0xd200b22f2426,0xd500b32e2427,0xdf00bb2e2428,0xd800b52d2428,0xe200bd2d2429,0xdb00b72c2429,0xe600bf2c242a,0xe900c12b242b,0xe200ba2a242b,0xed00c32a242c,0xef00c62a252c,0xf300c829252d,0xf000c529242d,0xf700ca28252e,0xfb00cc27252f,0xff00ce262530,0x10900d6262531,0x10300d1252531,0x10700d3242532,0x10c00d6232533,0x10f00d9232633,0x11300dc222634,0x10d00d7212634,0x11800de212635,0x11200d9202635,0x11c00e1202636,0x11700dc1f2636,0x12100e41f2637,0x11c00df1e2637,0x11f00e21e2737,0x12400e51d2738,0x12900e81c2739,0x12300e31b2739,0x12e00eb1b273a,0x12900e61a273a,0x13300ee1a273b,0x12e00e919273b,0x13100ed19283b,0x13300ec18273c,0x13100ec17283c,0x13700ef16283d,0x13100ea15283d,0x13c00f215283e,0x13500ed13293e,0x13600ec11293f,0x13400ec102a3f,0x13700f0102b3f,0x8d0073212f28,0x87006e222f27,0x63004f253023,0x5c0049263022,0x550044273021,0x1200082a301d,0x2b301c,0x2e3018,0x2f3117,0x333112,0x35310f,0x38320b,0x39320a,0x640063423306,0x7d007b433308]
  | 48 => #[0x93009144340a,0xaf00ab45340d,0xca00c4463410,0xd000c9463411,0xe300db473413,0xea00e1473414,0xfc00f2483416,0x10300f7483417,0x10a00fe483518,0x1100103483419,0x1110103483519,0x118010948351a,0x11e010f48351b,0x123011349351b,0x12a011949351c,0x130011e49351d,0x137012449351e,0x13e012949351f,0x145012f493520,0x14b0134493521,0x152013a493522,0x159013f493523,0x1600144493524,0x15c0141483524,0x1630146483525,0x1640148483625,0x16b014d483626,0x1720152483627,0x1790158483628,0x180015d483629,0x187016248362a,0x18b016447362b,0x192016947362c,0x199016f47362d,0x196016b46362d,0x19d017146362e,0x1a4017646362f,0x1a80178453630,0x1b0017d453631,0x1b1017f453731,0x1b50181443732,0x1bd0186443733,0x1b90183433733,0x1c10188433734,0x1c5018b423735,0x1ca018d413736,0x1d10192413737,0x1ce018f403737,0x1d60194403738,0x1d301913f3738,0x1da01963f3739,0x1d701933e3739,0x1df01983e373a,0x1dd01983d383a,0x1d801933c373a,0x1e2019a3c383b,0x1de01973b383b,0x1e6019c3b383c,0x1e3019a3a383c,0x1e0019739383c,0x1e8019c39383d,0x1e4019938383d,0x1e1019637383d,0x1e6019936383e]
  | 49 => #[0x1e3019635383e,0x1df019334383e,0x1e8019834383f,0x1e4019533383f,0x1e1019332383f,0x1d201872d393f,0x1cf01842c393f,0x1cb01812b393f,0x1c2017b2b393e,0x1bf01782a393e,0x1bb017529393e,0x1b2016f29393d,0x1b0016e283a3d,0x1ae016b28393d,0x1ad016b273a3d,0x1a40164273a3c,0x1a00161263a3c,0x196015a263a3b,0x1920156253a3b,0x189014f253a3a,0x1800148253a39,0x17b0144243a39,0x172013d243a38,0x1680135243a37,0x15e012e243a36,0x15a0129233a36,0x1500122233a35,0x1450119233a34,0x13b0111233a33,0x1310108233a32,0x1280102233b31,0x11b00f7233a30,0x11d00f9233b30,0x12200fe243b30,0x11800f5243b2f,0x10d00eb243b2e,0x10100e2243b2d,0xf600d8243b2c,0xea00cd243b2b,0xf000d4253b2b,0xe500c9253b2a,0xd800be253b29,0xcc00b3253b28,0xc600af263b27,0xb900a3263b26,0xb3009e273b25,0xa50091273b24,0x960083273b23,0x90007f283b22,0x7a006a293b20,0x660058293b1f,0x6000522a3b1e,0x47003a2a3b1d,0x4300332b3b1c,0x3c002a2c3b1a,0x3400252d3b18,0x3000222e3b17,0x27001b2f3b15,0x28001c303c14,0x1d0015313c12,0xb0007323b10,0x343c0d,0xa800a6473c09,0x20201cb5f3c31]
  | 50 => #[0x21801d9603c34,0x21f01dd603c35,0x24001ee603c3a,0x24701f1603c3b,0x25201f65f3c3d,0x23b01e1533b3e,0x23901e0523b3e,0x22f01da513b3d,0x22c01d8503b3d,0x22301d24f3b3c,0x22001d04e3b3c,0x21e01ce4d3b3c,0x21601ca4d3b3b,0x21401c84c3b3b,0x20c01c44c3b3a,0x20a01c14b3b3a,0x20701bf4a3b3a,0x20001bb4a3b39,0x1f601b4493b38,0x1f301b2483b38,0x1e901aa473b37,0x1e101a6473b36,0x1de01a3463b36,0x1d7019e463b35,0x1d4019b453b35,0x1cc0196453b34,0x1c90194443b34,0x1c2018e443b33,0x1bf018c433b33,0x1b70186433b32,0x1ad017e423b31,0x1a50179423b30,0x1a20176413b30,0x19a0170413b2f,0x192016a413b2e,0x18f0167403b2e,0x1870161403b2d,0x182015c3f3a2d,0x17b01573f3b2c,0x17301503f3a2b,0x16e014c3e3a2b,0x16701463e3a2a,0x15f013f3e3a29,0x15201353d3a28,0x14a012e3d3a27,0x14201283d3a26,0x135011c3c3a25,0x12d01163c3a24,0x125010f3c3a23,0x11701023b3a22,0x10f00fb3b3a21,0x10600f43b3a20,0xfe00ec3b3a1f,0xf500e53b3a1e,0xec00dd3b3a1d,0xdd00ce3a3a1c,0xd300c63a3a1b,0xca00be3a3a1a,0xc000b53a3a19,0xb700ac3a3a18,0xad00a33a3a17,0xa200993a3a16,0xa200983a3916,0x98008f3a3a15]
  | 51 => #[0x8d00853a3a14,0x8000793a3913,0x74006e3a3912,0x5b00563b390f,0x4c00483b390e,0x3a00363b390d,0x21001e3b390c,0x3b390b,0x3c3908,0x3d3904,0x3e3901,0x3a003a413a02,0x5e005d423a05,0x770076433a07,0x880086443a08,0x8e008c443a09,0x9d009b453a0a,0xa400a1453a0b,0xb200ae463a0c,0xb800b4463a0d,0xc500c1473a0e,0xcc00c7473a0f,0xd800d3483a10,0xdf00d8483a11,0xeb00e4493a12,0xf700ef4a3a13,0xf600ee4a3913,0xfd00f44a3a14,0x10800ff4b3a15,0x10e01044b3916,0x11301094c3916,0x119010e4c3917,0x12401184d3918,0x12a011d4d3919,0x12f01224e3919,0x13501274e391a,0x14001304f391b,0x14a013950391c,0x150013e50391d,0x15a014751391e,0x164015052391f,0x16b0155523920,0x16e0158533920,0x175015d533921,0x1780161543921,0x17e0166543922,0x188016e553923,0x18e0172553924,0x1920175563924,0x19b017d573925,0x1a10182573926,0x1a50185583926,0x1aa0188583827,0x1ab0189583927,0x1b40191593928,0x1ba0194593829,0x1bd01965a3829,0x1c6019d5b382a,0x1cc01a15b382b,0x1d501a85c382c,0x1df01af5d382d,0x1e101b15e382d,0x1e801b55e382e,0x1f101bb5f382f]
  | 52 => #[0x1fa01c1603830,0x20301c7613831,0x20901cb613832,0x20c01cd623832,0x21201d0623833,0x21b01d6633834,0x21a01d3633734,0x22401db643835,0x22201d8643735,0x22b01dd653736,0x23401e2663737,0x23d01e6673738,0x24501ea683739,0x24e01ee69373a,0x25d01f46a373c,0x26c01f26a353f,0x26601f16a353e,0x26401ef69353e,0x26201eb69343e,0x25a01e868343d,0x25801e767343d,0x25101e567343c,0x24f01e466343c,0x24901e266343b,0x24601e065343b,0x24001de65343a,0x23f01db65333a,0x23e01dd64343a,0x23401d5633339,0x22b01d1623338,0x22201cd613337,0x22001cb603337,0x21901c8603336,0x21001c35f3335,0x20e01c25e3335,0x20801be5e3334,0x20401ba5d3234,0x1ff01b95d3333,0x1f401b15c3232,0x1eb01ac5b3231,0x1e901a95a3231,0x1e201a65a3230,0x1df01a4593230,0x1d901a059322f,0x1d0019a58322e,0x1c7019457322d,0x1c0019057322c,0x1bd018d56322c,0x1b4018655322b,0x1b3018455312b,0x1ac018055312a,0x1a9017e54312a,0x1a30179543129,0x19a0172533128,0x190016b523127,0x18a0167523126,0x1860163513126,0x17c015c503125,0x1760157503124,0x16c014f4f3123,0x16501494f3022,0x16201474e3122,0x15c01424e3121,0x15101384d3020]
  | 53 => #[0x14a01334d301f,0x146012f4c301f,0x140012b4c301e,0x13c01264b301e,0x13501214b301d,0x12f011c4b301c,0x12401134a301b,0x11e010e4a301a,0x119010949301a,0x1120104493019,0x10700fa483018,0x10100f4483017,0xf500e9473016,0xf400e9472f16,0xee00e3472f15,0xe100d8462f14,0xdb00d2462f13,0xce00c6452f12,0xc700c0452f11,0xba00b3442f10,0xb300ad442f0f,0xa500a0432f0e,0x9e0099432f0d,0x970093432f0c,0x860083422e0b,0x7f007c422e0a,0x5d005b412e07,0x300030402e04,0x3f2d03,0x800073e2d07,0x2700253e2d08,0x2600253e2c08,0x3700353e2c09,0x4500423e2c0a,0x51004e3e2c0b,0x5d00593e2c0c,0x6700633e2c0d,0x5800543d2c0d,0x72006d3e2c0e,0x7b00763e2c0f,0x85007e3e2c10,0x8e00873e2c11,0x97008f3e2c12,0xa000973e2c13,0x9f00963e2b13,0xa8009e3e2b14,0xb000a53e2b15,0xb800ad3e2b16,0xc100b43e2b17,0xc900bb3e2b18,0xd000c23f2b18,0xd800c93f2b19,0xe000d03f2b1a,0xe700d63f2b1b,0xef00dd3f2b1c,0xfd00e9402b1d,0xfc00e8402a1d,0x10300ee402a1e,0x10b00f4402a1f,0x11700fe412a20,0x11e0104412a21,0x1250109412a22,0x1310113422a23,0x1380118422a24]
  | 54 => #[0x1370117422924,0x1430122432a25,0x14a0127432a26,0x1490125432926,0x154012d442927,0x15b0132442928,0x165013a452929,0x16c013f45292a,0x177014746292b,0x17d014b46292c,0x181014e47292c,0x186014f47282d,0x190015648282e,0x19a015d49282f,0x1a10161492830,0x1a401634a2830,0x1aa01674a2831,0x1b4016d4b2832,0x1b201694b2732,0x1be01724c2833,0x1bc016f4c2733,0x1c501744d2734,0x1cc01774d2735,0x1cf01794e2735,0x1d8017e4f2736,0x1db0180502736,0x1e10182502737,0x1ea0186512738,0x1e80182512638,0x1eb0183522638,0x1f10185522639,0x1f40187532639,0x1fd018a54263a,0x206018d55263b,0x206018956253b,0x20f018b57253c,0x211018c58253c,0x217018d58253d,0x21a018e59253d,0x21c018f5a253d,0x21a01895a243d,0x22401915b253e,0x222018b5b243e,0x224018b5c243e,0x227018c5d243e,0x22d018d5d243f,0x22f018d5e243f,0x231018e5f243f,0x22f01875f233f,0x231018760233f,0x233018761233f,0x236018862233f,0x233018062223f,0x235018163223f,0x230018063223e,0x232018164223e,0x230017964213e,0x22a017964213d,0x225017964213c,0x21d017064203b,0x21f017165203b,0x21a017065203a,0x218017064203a,0x2120170642039]
  | 55 => #[0x20d0170642038,0x20b0168641f38,0x2050168641f37,0x2000168641f36,0x1fe0168631f36,0x1f80167631f35,0x1f30167631f34,0x1f1015f631e34,0x1e9015f621e33,0x1e4015f621e32,0x1dc015e611e31,0x1d7015e611e30,0x1cf015d601e2f,0x1cd0155601d2f,0x1c80155601d2e,0x1c001545f1d2d,0x1b301525e1d2b,0x1a601505d1d29,0x1a401495d1c29,0x19c01475c1c28,0x18e01445b1c26,0x161012f571b20,0x10400f14e1a15,0xc600bc49190e,0xa900a347180b,0x7b0079441807,0x3d1603,0x3c1604,0x3a1607,0x391508,0x38150a,0x37150c,0x36150d,0x35150e,0x341510,0x341410,0x331412,0x321413,0x321414,0x311415,0x311416,0x301417,0x301318,0x2f1319,0x2f131a,0x2e131a,0x2e131b,0x2e131c,0x2d131c,0x2d121d,0x2d131e,0x2c121f,0x2c1220,0x2c1221,0x3000172c1222,0x2b1222,0x3100172b1223,0x4a002a2b1224,0x4100222b1124,0x5600312b1125,0x5700312a1126,0x68003e2a1127,0x77004a2a1128,0x8400532a1129]
  | 56 => #[0x91005c2a112a,0x8a00552a102a,0x96005e2a102b,0xa100652a102c,0xac006c2a102d,0xb600732a102e,0xb0006b2a0f2e,0xc000792a102f,0xc300772a0f30,0xcd007c2a0f31,0xd600812a0f32,0xde00852a0f33,0xd8007d2a0e33,0xe700862b0e34,0xef00892b0e35,0xf7008c2b0e36,0xfd00902c0e36,0x10400932c0e37,0x105008d2c0d38,0x10a00902d0d38,0x11100922d0d39,0x11800942d0d3a,0x11e00962e0d3a,0x116008c2e0c3a,0x12400982e0d3b,0x12200902f0c3b,0x12800922f0c3c,0x12d0094300c3c,0x1320095310c3c,0x1380096310c3d,0x130008b310b3d,0x135008d320b3d,0x139008e330b3d,0x13f008f330b3e,0x1430090340b3e,0x1470091350b3e,0x13f0085350a3e,0x1480087360a3f,0x14c0087370a3f,0x1500088380a3f,0x147007c38093f,0x1540089390a3f,0x14b007c39093f,0x14f007d3a093f,0x153007d3b093f,0x157007d3c093f,0x15000703d083f,0x15400713e083f,0x15300713f083e,0x14800633f073e,0x157007140083e,0x14f006341073e,0x14b006341073d,0x14e006342073d,0x151006343073d,0x14e006343073c,0x144007044063c,0x147007d45063c,0x144007d45063b,0x147008946063b,0x147009447063a,0x139009447053a,0x139009e480539,0x13900a8490538]
  | 57 => #[0x13700a8490537,0x12900b14a0437,0x12700b14a0436,0x12700b94b0435,0x12500b94b0434,0x12800c24c0434,0x12600c24c0433,0x11100c24c0333,0x11000c24c0332,0x10e00c24c0331,0x11100ca4d0331,0x10f00ca4d0330,0x10e00ca4d032f,0xef00ca4d022f,0x10c00ca4d032e,0xee00ca4d022e,0xf000d14e022d,0xef00d14e022c,0xee00d14e022b,0xee00d14e022a,0xd100d14e0129,0xd100d14e0128,0xd100d14e0127,0xd100d14e0126,0xd100d14e0125,0xd100d14e0025,0xd100d14e0124,0xd100d14e0023,0xd100d14e0022,0xca00ca4d0021,0xca00ca4d0020,0xca00ca4d001f,0xca00ca4d001e,0xca00ca4d001d,0xc200c24c001b,0xc200c24c001a,0xc200c24c0019,0xb900b94b0017,0xb900b94b0016,0xb100b14a0014,0xa800a8490013,0xa800a8490012,0xa800a8490011,0x9e009e480010,0x9e009e48000f,0x94009447000d,0x94009447000c,0x89008946000b,0x7d007d450009,0x3c0003,0x3a0006,0x380008,0x36000b,0x34000e,0x12093d,0x120a3d,0x260004120a3e,0x43000d130a3e,0x5f001a130b3e,0x710023130b3f,0x7e002a140b3f,0x890031150b3f,0x99003c150c3f,0xa20042160c3f]
  | 58 => #[0xab0048170c3f,0xb80052170d3f,0xb4004d180c3f,0xc00057180d3f,0xbd0057190d3e,0xc4005c1a0d3e,0xcf00661a0e3e,0xd6006a1b0e3e,0xcb00651b0e3d,0xd3006a1c0e3d,0xda006f1d0e3d,0xd000691d0e3c,0xd7006e1e0e3c,0xe6007c1f0f3c,0xdd00771f0f3b,0xe3007c200f3b,0xea0080210f3b,0xe1007b210f3a,0xe70080220f3a,0xe50084221039,0xe50080230f39,0xec0088231039,0xe90088241038,0xe70088251037,0xed008c261037,0xe40088261036,0xf10094271136,0xee0094281135,0xe60090281134,0xec0094291134,0xea00942a1133,0xf000992b1133,0xe800952b1132,0xdf00902b1131,0xeb009c2c1231,0xe9009c2d1230,0xe7009c2e122f,0xe5009c2f122e,0xe700a330132d,0xdb009830122c,0xe600a331132c,0xdd009e31132b,0xe400a432132b,0xdc009f32132a,0xda00a0331329,0xd900a0341328,0xdd00a5341428,0xd400a0341427,0xd300a1351426,0xcb009b351425,0xd200a2361425,0xca009c361424,0xd100a3371424,0xc9009d371423,0xc10098371422,0xc10099381421,0xc3009d381521,0xbb0097381520,0xc3009e391520,0xbb009939151f,0xbb009a3a151e,0xb300943a151d,0xab008e3a151c,0xb300963b151c]
  | 59 => #[0xab00903b151b,0xa3008a3b151a,0xae00953c161a,0xa6008f3c1619,0x9e00893c1618,0x9600823c1617,0x9f008b3d1617,0x9700853d1616,0x8f007e3d1615,0x88007a3d1714,0x8b007d3e1713,0x8100753e1612,0x8300763e1712,0x7a006f3e1711,0x7200683e1710,0x76006d3f170f,0x6e00663f170e,0x66005f3f170d,0x6700603f180d,0x5e00583f180c,0x5500503f180b,0x4c00483f180a,0x4d004a401808,0x450043401807,0x3d003b401806,0x340033401805,0x2c002b401904,0x220022401903,0x180018401902,0xd000d401901,0x401900,0x3e1a04,0x3e1a05,0x3d1a07,0x3d1a08,0x3d1a09,0xc00093d1a0a,0x3c1b0a,0x3c1b0b,0x1700133c1b0c,0x3b1b0d,0x23001d3b1b0e,0x3800313b1b0f,0xf00093a1b0f,0x2f00283a1b10,0x4200393a1b11,0x3c0033391b12,0x3f0035391c12,0x4f0044391c13,0x4c0040381c14,0x5b004e381c15,0x48003c371c15,0x58004b371c16,0x660058371c17,0x570048361c17,0x650055361c18,0x720061361c19,0x650054351c19,0x750063351d1a,0x750062341d1b,0x81006d341d1c,0x750061331d1c,0x82006c331d1d,0x8e0077331d1e]
  | 60 => #[0x83006c321d1e,0x8f0077321d1f,0x85006c311d1f,0x910077311d20,0x930077301d21,0x95007b301e21,0xa10085301e22,0x97007b2f1e22,0x9a007c2e1e23,0xa600862e1e24,0xa800872d1e25,0x9f007f2c1e25,0xab00892c1e26,0xb600922c1e27,0xae008a2b1e27,0xbc00972b1f28,0xb4008f2a1f28,0xbf00982a1f29,0xb70091291f29,0xc3009a291f2a,0xbb0093281f2a,0xc6009c281f2b,0xbe0095271f2b,0xca009e271f2c,0xcd00a0261f2d,0xc60099251f2d,0xd400a625202e,0xd800a824202f,0xd100a123202f,0xdd00aa232030,0xe100ac222031,0xda00a6212031,0xe500af212032,0xe900b1202033,0xed00b5202133,0xe600af1f2133,0xf100b81f2134,0xeb00b21e2134,0xf600ba1e2135,0xf000b51d2135,0xf400b71c2136,0xf900ba1b2137,0xfd00bf1b2237,0x10200c11a2238,0xfc00bc192238,0x10700c4192239,0x10100bf182239,0x10c00c718223a,0x10600c217223a,0x10b00c516223b,0x10f00c916233b,0x10900c415233b,0x11500cc15233c,0x10f00c714233c,0x10900c213233c,0x11400ca13233d,0x10e00c512233d,0x11200ca12243d,0x11800cd11243e,0x11200c810243e,0x11e00d110243f,0x7a0060222b27,0x6e0056242b25,0x580042242b24]
  | 61 => #[0x550040252c23,0x4d003a262c22,0x460034272c21,0x3e002e282c20,0x20000282c1f,0x2e00202a2c1e,0x2a2c1d,0x2b2c1c,0x2c2c1b,0x2c2c1a,0x2c2d1a,0x2e2d19,0x2e2d18,0x2f2d17,0x302d16,0x312d15,0x322d14,0x322d13,0x332d12,0x342d11,0x342d10,0x352e10,0x352e0f,0x362e0e,0x382e0c,0x382e0b,0x392e0a,0x3b2e07,0x3c2e05,0x3c2f05,0x460046412f04,0x460046413004,0x6a0069423007,0x830080433009,0x89008643300a,0x99009644300b,0x9f009c44300c,0xa600a244300d,0xb400af45300e,0xbb00b545300f,0xc200bb453110,0xc800c1453111,0xc800c1453011,0xcf00c7453112,0xd500ce463112,0xdc00d3463113,0xe300d9463114,0xe900df463115,0xf000e5463116,0xf700eb463117,0xfe00f0463118,0x10400f6463119,0x10b00fc46311a,0x112010246311b,0x11a010846321c,0x121010e46321d,0x128011446321e,0x12e011946321f,0x135011f463220,0x13c0125463221,0x143012a463222,0x14a0130463223,0x1510135463224,0x1540137453225]
  | 62 => #[0x15d013e453326,0x1630142453227,0x1640143453327,0x16b0149453328,0x172014e453329,0x16e014b443329,0x176015044332a,0x17d015544332b,0x179015243332b,0x181015743332c,0x188015c43332d,0x184015942332d,0x18c015e42332e,0x193016442332f,0x190016141332f,0x1980168413430,0x19e016b413331,0x19d016a403431,0x1a4016f403432,0x1a0016c3f3432,0x1a801713f3433,0x1b001763f3434,0x1ac01733e3434,0x1b401783e3435,0x1b001753d3435,0x1b8017a3d3436,0x1b401773c3436,0x1bc017c3c3437,0x1b801793b3437,0x1c201813b3538,0x1bd017b3a3438,0x1be017d3a3538,0x1c601833a3539,0x1c30180393539,0x1c7018238353a,0x1c4017f37353a,0x1cc018437353b,0x1c8018136353b,0x1cd018335353c,0x1c9018034353c,0x1d2018534353d,0x1ce018233353d,0x1cd018232363d,0x1d5018832363e,0x1d2018531363e,0x1ce018230363e,0x1cb017f2f363e,0x1d001812e363f,0x1cc017e2d363f,0x1c9017b2c363f,0x1c501782b363f,0x1c201752a363f,0x1c401782a373f,0x1c0017529373f,0x1bc017228373f,0x1b9016f27373f,0x1b5016c26373f,0x1ac016526373e,0x1a8016225373e,0x1a5015f24373e,0x19b015824373d,0x197015523373d,0x199015823383d,0x190015123383c]
  | 63 => #[0x18a014a22373c,0x18c014d22383c,0x182014622383b,0x17e014221383b,0x174013b21383a,0x16b0133213839,0x166012f203839,0x15c0128203838,0x1520120203837,0x1480117203836,0x13d010f203835,0x13f0112203935,0x1350109203934,0x1330107203834,0x12a0100203933,0x11f00f7203932,0x11400ee203931,0x10800e4203930,0x10e00ea213930,0x10300e021392f,0xf700d621392e,0xeb00cb21392d,0xde00c021392c,0xe500c722392c,0xd900bc22392b,0xcb00b022392a,0xc600ac233929,0xb8009f233928,0xb2009b243927,0xa3008d243926,0xa50090243a26,0xa0008b253a25,0x8d007a253924,0x8f007c253a24,0x890077263a23,0x770066263a22,0x710060273a21,0x5b004c273a20,0x530045283a1f,0x4c003e293a1e,0x41002d293a1d,0x3d002b2a3a1c,0x3a00282a3a1b,0x3600262b3a1a,0x3200232c3a19,0x2e00202c3a18,0x2a001d2d3a17,0x25001a2e3a16,0x2000172e3a15,0xfc00f44c3b12,0x1330127503c18,0x1430135513c1a,0x14e013e523c1b,0x15e014c533c1d,0x16e015a543c1f,0x1780162553c20,0x187016f563c22,0x18e0174563c23,0x197017c573c24,0x1a10184583c25,0x1a70189583c26,0x1ae018d583c27,0x1b10190593c27,0x1b70195593c28]
  | 64 => #[0x1bd0199593c29,0x1c0019c5a3c29,0x1c701a15a3c2a,0x1cd01a55a3c2b,0x1d701ac5b3c2c,0x1dd01b15b3c2d,0x1e401b55b3c2e,0x1e601b85c3c2e,0x1ed01bc5c3c2f,0x1f301c05c3c30,0x1fa01c45c3c31,0x20101c85c3c32,0x20a01ce5d3c33,0x21001d25d3c34,0x21701d65d3c35,0x21e01da5d3c36,0x22401de5d3c37,0x22b01e15d3c38,0x22901df5c3c38,0x22f01e35c3c39,0x23601e75c3c3a,0x23d01ea5c3c3b,0x23b01e85b3c3b,0x24201ec5b3c3c,0x23f01ea5a3c3c,0x24601ed5a3c3d,0x24401ec593c3d,0x24b01ef593c3e,0x24801ed583c3e,0x24601ea543c3f,0x24401e8533c3f,0x24101e6523c3f,0x23f01e4513c3f,0x23c01e2503c3f,0x23301dd4f3c3e,0x23001db4e3c3e,0x22e01d94d3c3e,0x22401d34c3c3d,0x22101d14b3c3d,0x21701ca4a3c3c,0x21501c8493c3c,0x20b01c2483c3b,0x20801bf473c3b,0x20101bb473c3a,0x1fe01b8463c3a,0x1f401b1453c39,0x1e901aa443c38,0x1e601a8433c38,0x1df01a3433c37,0x1dc01a0423c37,0x1d4019b423c36,0x1c90193413c35,0x1bf018b403c34,0x1b70185403c33,0x1b301823f3c33,0x1ab017c3f3c32,0x1a801793e3c32,0x1a001733e3c31,0x198016d3e3c30,0x194016a3d3c30,0x18c01643d3c2f,0x180015a3c3c2e,0x17801543c3c2d,0x17401503b3c2d]
  | 65 => #[0x16c01493b3c2c,0x16401433b3c2b,0x15c013c3b3c2a,0x14f01313a3c29,0x14e01303a3b29,0x147012a3a3c28,0x13e01243a3c27,0x138011d393b27,0x1300116393b26,0x1310118393c26,0x1280110393c25,0x11f0108393b24,0x1160100393b23,0x10800f3383b22,0xfe00eb383b21,0xf500e3383b20,0xec00db383b1f,0xe300d3383b1e,0xd900ca383b1d,0xcf00c2383b1c,0xc600b9383b1b,0xbb00af383b1a,0xb100a6383b19,0xa6009c383b18,0x9b0092383b17,0x900087383b16,0x84007b383b15,0x83007b393b14,0x76006f393b13,0x680062393b12,0x5a0054393b11,0x480044393b10,0x4b00463a3b0f,0x3700333a3b0e,0x1900163a3b0d,0x3a3b0c,0x3a3b0b,0x3b3b0a,0x3b3b09,0x3b3b08,0x3c3b07,0x3c3b06,0x3c3a06,0x3d3a03,0x880086443808,0x8e008c443809,0x9d009a45380a,0xb100ae46380c,0xc500c047380e,0xf500ed4a3713,0x10700fd4b3715,0x11201074c3716,0x12301174d3718,0x12e01204e3719,0x13e012e4f371b,0x149013850371c,0x163014e52371f,0x16d0156533720,0x177015e543721,0x186016a553623,0x1990179573625,0x1a20181583626,0x1b2018c593628,0x1c4019a5b362a]
  | 66 => #[0x1df01ad5e362d,0x25601e56a333c,0x26501e96b333e,0x26d01ec6c333f,0x26901e66b323f,0x26701e56a323f,0x25f01df6a313e,0x25d01de69313e,0x25701dd69313d,0x25501dc68313d,0x25201db67313d,0x24c01d967313c,0x24b01d567303c,0x24a01d866313c,0x24201d266303b,0x24001d165303b,0x23a01cf65303a,0x23701ce64303a,0x22f01ca633039,0x22601c7623038,0x21e01c3613037,0x21a01bd602f37,0x21301bb602f36,0x20b01b75f2f35,0x20801b55e2f35,0x20201b25e2f34,0x1ff01b15d2f34,0x1f901ae5d2f33,0x1f001a95c2f32,0x1e701a45b2f31,0x1e501a25a2f31,0x1dd019c5a2e30,0x1da0199592e30,0x1d40196592e2f,0x1cb0190582e2e,0x1c2018b572e2d,0x1bc0187572e2c,0x1b90184562e2c,0x1af017e552e2b,0x1a9017a552e2a,0x1a60177542e2a,0x1a00174542e29,0x19f0172542d29,0x195016b532d28,0x18c0164522d27,0x1850160522d26,0x182015d512d26,0x1780155502d25,0x1720151502d24,0x16801494f2d23,0x16201454f2d22,0x15e01414e2d22,0x158013d4e2d21,0x14e01344d2d20,0x14d01334d2c20,0x147012e4d2c1f,0x143012a4c2c1f,0x13c01264c2c1e,0x13801224b2c1e,0x132011d4b2c1d,0x12c01184b2c1c,0x121010f4a2c1b,0x11b010a4a2c1a,0x1160105492c1a]
  | 67 => #[0x1100100492c19,0x10400f6482c18,0xfe00f1482c17,0xf200e6472c16,0xf200e5472b16,0xeb00e0472b15,0xdf00d5462b14,0xd900cf462b13,0xcc00c3452b12,0xc500be452b11,0xb800b1442b10,0xb100ab442b0f,0xa3009d432b0e,0x9c0097432b0d,0x950091432b0c,0x850081422a0b,0x7d007a422a0a,0x5c005a412a07,0x2f002f402a04,0x250025402903,0x3f2903,0x2300213e2808,0x3500323e2809,0x4300403e280a,0x4f004c3e280b,0x5a00563e280c,0x6500603e280d,0x6e00693e270e,0x7900723e280f,0x81007a3e2710,0x8a00823e2711,0x93008a3e2712,0x9c00923e2713,0xa4009a3e2714,0xad00a13e2715,0xb500a83e2716,0xbd00b03e2717,0xc500b63e2718,0xcc00bd3f2618,0xd300c33f2619,0xdb00c93f261a,0xe200d03f261b,0xea00d63f261c,0xf700e240261d,0xff00e740261e,0x10600ed40261f,0x11100f6412520,0x11800fb412521,0x11f0100412522,0x12a010a422523,0x131010f422524,0x13d0117432525,0x143011c432526,0x142011a432426,0x14e0124442527,0x1550129442528,0x1530126442428,0x15e012e452429,0x165013245242a,0x16f013946242b,0x175013d46242c,0x179014047242c,0x17f014447242d,0x189014a48242e]
  | 68 => #[0x188014748232e,0x191014d49232f,0x1980150492330,0x19b01524a2330,0x1a101554a2331,0x1ab015a4b2332,0x1b4015f4c2333,0x1bc015f4d2234,0x1c201614d2235,0x1c501634e2235,0x1ce01674f2236,0x1d10169502236,0x1d7016a502237,0x1e0016d512238,0x1dd0168512138,0x1e00169522138,0x1e6016a522139,0x1e9016c532139,0x1f2016e54213a,0x1fa017055213b,0x1fa016a56203b,0x202016b57203c,0x205016c58203c,0x20d016d59203d,0x210016e5a203d,0x20d01665a1f3d,0x21701675c1f3e,0x21a01675d1f3e,0x21f01675d1f3f,0x22201675e1f3f,0x223015f601e3f,0x226015f611e3f,0x2270157631d3f,0x2220157631d3e,0x2210150641c3e,0x21c0150641c3d,0x2170150641c3c,0x2120154651b3b,0x20d0154651b3a,0x1f40150641a36,0x18b01235b1727,0x183011e5a1726,0x16c0113581623,0x1550109561520,0x137010253151c,0x12a00fe52151a,0x11f00f5511419,0x11600f0501418,0x10800e94f1416,0xff00e34e1415,0xf100db4d1413,0xe700d34c1412,0xdc00ca4b1311,0xc200b649130e,0xb200a948130c,0xa6009f47130b,0x99009346120a,0x790076441207,0xd000c401101,0x370f0c,0x360f0d,0x310e16,0x300d18,0x2f0d1a]
  | 69 => #[0x2e0d1c,0x2d0d1e,0x2c0c20,0x2c0c21,0x2c0c22,0x2b0c23,0x2b0c24,0x2b0b24,0x2b0b25,0x2a0b26,0x1600032a0b27,0x3900142a0b28,0x4e00212a0b29,0x5f002b2a0b2a,0x5200202a0a2a,0x62002a2a0a2b,0x7000322a0a2c,0x7c00392a0a2d,0x8700402a0a2e,0x7c00362a092e,0x9200462a0a2f,0x9200412a0930,0x9c00452a0931,0xa5004a2a0932,0xae004e2a0933,0xa200432a0833,0xb3004b2b0834,0xbb004e2b0835,0xc300502b0836,0xbe00482c0736,0xd200562c0837,0xc5004a2c0737,0xcd004c2c0738,0xd3004f2d0738,0xda00512d0739,0xe000522d073a,0xe600542e073a,0xd900482e063a,0xdf00492e063b,0xe5004a2f063b,0xea004b2f063c,0xf0004d30063c,0xf5004e31063c,0xfa004f31063d,0xeb004231053d,0xf0004332053d,0xf5004433053d,0xf9004433053e,0xfe004534053e,0xeb003734043e,0xf0003835043e,0xf8003836043f,0xfd003937043f,0x101003938043f,0xf1002b3a033f,0xf5002b3b033f,0xf9002c3c033f,0xdb001d3d023f,0xde001d3e023f,0xdf001d3f023e,0xa9000e3f013e,0xab000e40013e,0xac003841013e,0xac003841013d]
  | 70 => #[0xad004f42013d,0x4f004f42003d,0xae006143013d,0x61006143003c,0x70007044003c,0x7d007d45003c,0x7d007d45003b,0x89008946003b,0x94009447003a,0x9e009e480039,0xa800a8490038,0xa800a8490037,0xb100b14a0037,0xb100b14a0036,0xb900b94b0035,0xb900b94b0034,0xc200c24c0034,0xc200c24c0033,0xc200c24c0032,0xc200c24c0031,0xca00ca4d0031,0xca00ca4d0030,0xca00ca4d002f,0xca00ca4d002e,0xd100d14e002d,0xd100d14e002c,0xd100d14e002b,0xd100d14e002a,0xd100d14e0029,0xd100d14e0028,0xd100d14e0027,0xd100d14e0026,0xd100d14e0024,0xb900b94b0116,0xb100b14a0114,0xa800a8490111,0xa5009e48020f,0x99009447020d,0x97009447020c,0x3c0403,0x3a0506,0x390507,0x380508,0x37050a,0x36060b,0x34060e,0x300713,0x2e0716,0x2c0818,0xaa005213103e,0xb4005b13113e,0xd0006e15113f,0xe7008117123f,0xed008518123f,0xf4008e18133f,0xf700911a133e,0x103009d1b143e,0x100009c1c143d,0x10600a11d143d,0x10200a01e143c,0x10e00ab1f153c,0x10a00ab20153b,0x11000af21153b,0x10700aa21153a]
  | 71 => #[0x10d00ae22153a,0x10300a9221539,0x10900ad231539,0x10e00b4231639,0x10b00b3241638,0x10800b2251637,0x10d00b7261637,0x10500b2261636,0x10a00b6271636,0x10f00bc271736,0x10c00bc281735,0x10700b6281635,0x10900bb291734,0x10600bb2a1733,0x10b00bf2b1733,0x10300ba2b1732,0xfa00b52b1731,0x10400bf2c1831,0x10100be2d1830,0xff00be2e182f,0xfc00be2f182e,0xfa00bd30182d,0xf100b830182c,0xfa00c131192c,0xf200bc31192b,0xf800c132192b,0xf000bc32192a,0xee00bb331929,0xec00bb341928,0xe300b6341927,0xe200b6351926,0xdc00b3351a25,0xe200b9361a25,0xda00b3361a24,0xe100ba371a24,0xd900b4371a23,0xd000ad371a22,0xcf00ae381a21,0xc700a8381a20,0xce00ae391a20,0xc600a8391a1f,0xc800ab391b1f,0xc700ac3a1b1e,0xbf00a53a1b1d,0xbf00a63b1b1c,0xb600a03b1b1b,0xae00993b1b1a,0xb600a13c1b1a,0xae009a3c1b19,0xa600943c1b18,0x9e008d3c1b17,0xa800973d1c17,0xa000913d1c16,0x98008a3d1c15,0x9100853e1c13,0x89007e3e1c12,0x7c00743f1d0f,0x74006d3f1d0e,0x6b00653f1d0d,0x50004d401d08,0x480046401e07,0x3f003e401e06,0x360035401e05,0x2d002c401e04]
  | 72 => #[0x3e1f04,0x3e1f05,0x3d2007,0x3d2008,0x3d2009,0x3c200a,0x3c200b,0x24001f3c200c,0xe000a3b200d,0x2e00293b200e,0x41003a3b200f,0x2600203a210f,0x3c00353a2110,0x4d00453a2111,0x490040392112,0x58004f392113,0x56004b382114,0x640059382115,0x540049372115,0x630057372116,0x700063372117,0x640057362217,0x720064362218,0x7e006f362219,0x720063352219,0x7f006f35221a,0x80006e34221b,0x8c007934221c,0x81006f33221c,0x8e007a33221d,0x99008433221e,0x8f007a32221e,0x9d008732231f,0x93007d31231f,0x9f0088312320,0xa20089302321,0xad0093302322,0xa4008a2f2322,0xa7008c2e2323,0xb200962e2324,0xb500972d2325,0xaf00922c2425,0xbb009c2c2426,0xc600a52c2427,0xbe009e2b2427,0xca00a72b2428,0xc200a02a2428,0xcd00a92a2429,0xc500a2292429,0xd100ab29242a,0xc900a428242a,0xd500ad28242b,0xcd00a727242b,0xd800b027242c,0xdb00b327252c,0xdf00b526252d,0xd500ac25242d,0xe300b825252e,0xe800ba24252f,0xe100b423252f,0xec00bd232530,0xf100c0222531,0xea00ba212531,0xf500c2212532]
  | 73 => #[0xfa00c5202533,0xfd00c9202633,0xf700c31f2633,0x10200cc1f2634,0xfb00c61e2634,0x10600cf1e2635,0x10000c91d2635,0x10500cc1c2636,0x10b00cf1b2637,0x10e00d31b2737,0x11300d61a2738,0x10d00d1192738,0x11800d9192739,0x11300d4182739,0x11e00dd18273a,0x11800d817273a,0x11d00db16273b,0x12100df16283b,0x11b00da15283b,0x12300de15273c,0x12600e215283c,0x12100dd14283c,0x11b00d813283c,0x12700e113283d,0x12100dc12283d,0x12c00e412283e,0x12700e011283e,0x12b00e411293e,0x12500df10293e,0x13100e710293f,0x7b0064242f25,0x4e003e283020,0x4000322a301e,0x2c301b,0x2e3119,0x303116,0x313115,0x323114,0x343111,0x353110,0x36310e,0x38320c,0x3b3207,0x470046413304,0x6b0069423307,0x830081433309,0x8a008743330a,0x9a009744340b,0xa0009d44330c,0xa1009d44340c,0xa700a344340d,0xb600b145340e,0xbc00b745340f,0xc300bd453410,0xca00c3453411,0xd100c9453412,0xd700cf463412,0xdd00d5463413,0xe400db463414,0xeb00e1463415,0xf200e7463416,0xf900ed463417,0x10000f4463518,0x10600f9463419]
  | 74 => #[0x10700fa463519,0x10e010046351a,0x115010646351b,0x11c010b46351c,0x123011146351d,0x12a011746351e,0x131011d46351f,0x1380123463520,0x13f0128463521,0x146012e463522,0x14d0134463523,0x1540139463524,0x158013b453525,0x159013d453625,0x1600142453626,0x1670148453627,0x16e014d453628,0x1750153453629,0x172014f443629,0x179015544362a,0x180015a44362b,0x17d015743362b,0x184015d43362c,0x18c016243362d,0x188015f42362d,0x190016442362e,0x197016a42362f,0x194016741362f,0x19b016c413630,0x1a30171413631,0x1a10170403731,0x1a80176403732,0x1a501723f3732,0x1ac01783f3733,0x1b4017d3f3734,0x1b0017a3e3734,0x1b8017f3e3735,0x1b5017c3d3735,0x1bc01813d3736,0x1b9017e3c3736,0x1c101833c3737,0x1bd01803b3737,0x1c501863b3738,0x1c201823a3738,0x1c901883a3739,0x1c60185393739,0x1cb018738373a,0x1cc018a38383a,0x1c7018437373a,0x1d1018c37383b,0x1ce018936383b,0x1d2018b35383c,0x1cf018834383c,0x1d7018e34383d,0x1d4018b33383d,0x1d0018832383d,0x1d9018d32383e,0x1d5018a31383e,0x1d2018730383e,0x1ce01842f383e,0x1d7018a2f383f,0x1d401872e383f,0x1d001842d383f,0x1c8017e2a393f]
  | 75 => #[0x1c4017b29393f,0x1c0017828393f,0x1bd017527393f,0x1b9017126393f,0x1b0016b26393e,0x1ac016825393e,0x1a9016424393e,0x19f015e24393d,0x1a10160243a3d,0x19d015d233a3d,0x19b015a23393d,0x1940156233a3c,0x1900152223a3c,0x186014b223a3b,0x1820147213a3b,0x1780140213a3a,0x16e0138213a39,0x16a0134203a39,0x160012d203a38,0x1560125203a37,0x14b011c203a36,0x1410114203a35,0x136010b203a34,0x12c0102203a33,0x12100f9203a32,0x11700f2203b31,0x10a00e6203a30,0x10c00e8203b30,0x11200ee213b30,0x10600e4213b2f,0xfb00da213b2e,0xef00d0213b2d,0xe200c5213b2c,0xe900cb223b2c,0xdc00c0223b2b,0xcf00b5223b2a,0xca00b0233b29,0xbc00a4233b28,0xb6009f243b27,0xa70092243b26,0xa1008d253b25,0x92007e253b24,0x8b0079263b23,0x790068263b22,0x730063273b21,0x5d004e273b20,0x560048283b1f,0x4f0041293b1e,0x470032293b1d,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282c3b19,0x3400252c3b18,0x3000222d3b17,0x2b001e2e3b16,0x27001b2e3b15,0x2d00202f3c15,0x1c0014303b13,0x11000c323c10,0x580057423c04,0xb400b1473c0b,0xd300ce493c0e,0xeb00e54b3c10]
  | 76 => #[0xfc00f54c3c12,0x12201184f3c16,0x22f01d84e3b3e,0x22c01d64d3b3e,0x22201d04c3b3d,0x22001ce4b3b3d,0x21601c84a3b3c,0x21301c6493b3c,0x20901bf483b3b,0x20701bd473b3b,0x1ff01b8473b3a,0x1fc01b6463b3a,0x1f201af453b39,0x1e801a8443b38,0x1e501a5433b38,0x1dd01a0433b37,0x1da019e423b37,0x1d30199423b36,0x1c80191413b35,0x1bd0189403b34,0x1b60183403b33,0x1b201803f3b33,0x1aa017a3f3b32,0x1a601773e3b32,0x19f01713e3b31,0x197016c3e3b30,0x19301683d3b30,0x18b01623d3b2f,0x17f01583c3b2e,0x17701523c3b2d,0x172014c3b3a2d,0x16b01483b3b2c,0x16201403b3a2b,0x15901393b3a2a,0x14d012e3a3a29,0x14401283a3a28,0x13c01213a3a27,0x137011c393a27,0x12f0115393a26,0x126010e393a25,0x11e0106393a24,0x11500ff393a23,0x10600f2383a22,0xfd00ea383a21,0xf400e2383a20,0xeb00da383a1f,0xe200d2383a1e,0xd800c9383a1d,0xcf00c1383a1c,0xc500b8383a1b,0xbb00ae383a1a,0xb000a5383a19,0xa5009b383a18,0x9a0091383a17,0x8f0086383a16,0x8e0085383916,0x83007a383a15,0x82007a393a14,0x74006d393913,0x670060393912,0x580052393911,0x460041393910,0x4900443a390f,0x3500313a390e]
  | 77 => #[0x1400113a390d,0x3a390c,0x3a390b,0x3b390a,0x3b3909,0x3b3908,0x3c3907,0x3c3906,0x3d3903]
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
  k < 4937 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4928 : ∀ i : Fin 9, validPacked (4928+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4937) : validPacked i := by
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
  have hh := validCert_4928 ⟨i-4928,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,73,1152,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x180017001600150015001400130013001200110010000f000e000d000d000c,0x25002400230023002200210020001f001e001e001d001c001b001a001a0019,0x3200310030002f002e002d002d002d002c002b002a00290028002700270026,0x3f003e003d003c003b003a003a003900380037003600350034003400340033,0x4a004900490048004700460045004400440043004300430042004100400040,0x53005200520052005100500050004f004e004e004d004d004c004b004a004a,0x59005900580058005800570057005700560056005500550055005400540054,0x5c005c005b005b005b005b005b005b005b005a005a005a005a005900590059,0x5e005e005d005c005c005c005c005c005c005c005c005c005c005c005c005c,0x640064006300620062006200610061006100600060005e005e005f005e005e,0x6c006c006c006b006b006b006a006900690068006700660066006600650064,0x74007400740073007300720071007000700070006f006e006e006d006d006d,0x80007f007e007d007c007b007a007900780077007700760076007600750075,0x8b008a00890088008700870086008500840083008300820082008100810080,0x980097009600950095009400940093009200910090008f008e008d008d008c,0xa400a300a200a200a100a000a0009f009e009e009d009c009c009b009a0099,0xb200b100b000af00af00ae00ad00ac00ab00aa00a900a800a700a700a600a5,0xbe00bd00bc00bc00bb00ba00ba00b900b800b700b700b700b600b500b400b3,0xc900c800c800c700c700c600c500c500c400c300c300c200c100c000bf00be,0xd500d400d300d300d200d100d100d000d000cf00ce00ce00cd00cc00cb00ca,0xe100e000df00de00de00dd00dd00dc00db00db00da00d900d800d700d600d5,0xeb00ea00e900e900e800e800e700e700e600e600e500e500e400e300e300e2,0xf700f700f600f500f500f400f300f200f100f000ef00ef00ee00ed00ec00ec,0x10101010100010000ff00ff00fe00fd00fd00fc00fb00fb00fa00f900f900f8,0x10a010901090109010801080108010701060106010501050104010301030102,0x11201120112011101110110010f010f010f010e010e010d010c010b010a010a,0x119011801170117011701160116011601160115011501150114011401130113,0x11c011c011c011c011b011b011a011a011a011a011a011a0119011901190119,0x12101210120012001200120011f011f011f011f011e011e011e011e011d011c,0x129012901280127012601260125012501240124012401230123012301220121,0x13201320132013101300130012f012e012e012d012d012c012c012b012a012a,0x13d013c013b013a013a01390139013801370137013601350134013401340133,0x147014701460145014501440144014301420142014101410140013f013e013d,0x1570156015501540153015201510150014f014e014d014c014b014a01490148,0x165016501640163016201610160015f015e015d015c015b015a015901590158,0x1730173017201710170016f016e016e016d016c016b016a0169016801670166,0x180017f017f017e017e017d017c017c017b017a017901780177017601750174,0x18e018d018c018b018a01890189018801870186018501850184018301820181,0x198019701960196019501940194019301930192019101910190018f018f018e,0x1a401a301a201a101a101a001a0019f019f019e019e019d019c019b019a0199,0x1ad01ad01ac01ac01ac01ab01ab01aa01aa01a901a801a701a601a501a501a5,0x1b401b401b301b301b301b201b201b201b101b101b101b001b001af01ae01ae,0x1be01bd01bd01bd01bc01bb01bb01ba01b901b801b701b701b601b601b501b4,0x1c601c501c401c301c301c301c201c201c201c101c101c101c101c001bf01be,0x1ce01ce01cd01cd01cd01cc01cc01cb01ca01c901c801c801c801c701c701c7,0x1d801d801d701d601d601d501d401d301d201d201d101d101d101d001cf01ce,0x1e101e001e001e001df01de01dd01dd01dd01dd01dc01db01da01da01da01d9,0x1e801e701e701e701e601e601e501e401e401e401e301e301e301e201e101e1,0x1f301f201f101f001ef01ef01ee01ed01ed01ec01eb01eb01ea01ea01ea01e9,0x1fc01fc01fb01fb01fa01fa01f901f901f801f801f701f701f601f601f501f4,0x2060206020502050204020302030202020202010201020001fe01ff01fe01fd,0x2100210020f020f020e020d020d020c020b020b020a020a0209020802080207,0x21c021b021b021a021902190218021702160215021502140213021202120211,0x22a022902290228022702260225022402230222022202210220021f021e021d,0x237023602360235023402340233023202310230022f022e022d022c022c022b,0x2440243024202410240023f023f023e023e023d023c023b023a023902390238,0x25102500250024f024e024d024d024c024b024a024902480247024602460245,0x260025f025e025d025c025c025b025a02590258025702560255025402530252,0x26b026a02690269026802670267026602660265026402630262026102610260,0x2750274027402740273027302720272027102700270026f026e026d026d026c,0x27f027f027e027d027c027c027c027b027a027a027902780277027602760276,0x28602860286028602860285028402830283028202810281028102800280027f,0x28c028b028a028a028a028a0289028902890289028902890289028802860287,0x29102910290028f028f028f028d028e028e028d028d028c028c028c028c028c,0x299029802970297029702960295029502940294029402930292029202910291,0x2a502a402a402a302a202a102a0029f029e029d029d029c029b029a029a029a,0x2b002af02ae02ad02ac02ab02ab02aa02a902a902a802a802a702a702a602a5,0x2bc02bb02bb02ba02ba02b902b802b702b602b502b402b302b202b202b102b1,0x2c802c702c602c502c402c402c302c302c202c102c002c002bf02be02bd02bc,0x2d402d302d302d202d102d002cf02ce02cd02cd02cd02cc02cb02ca02c902c8,0x2e102e002df02de02dd02dd02dc02db02db02da02d902d802d702d602d602d5,0x2ec02eb02eb02ea02e902e902e802e702e602e602e502e502e402e302e302e2,0x2f402f302f302f202f102f002f002ef02ef02ee02ec02ec02ed02ed02ed02ed,0x301030002ff02fe02fd02fc02fc02fb02fb02fa02f902f902f802f702f602f5,0x30e030d030c030b030a030a0309030803070306030503040303030303020302,0x31a03190318031803170316031603150315031403130312031103110310030f,0x32503250324032403230323032203210320031f031e031d031c031c031b031b,0x332033103310330032f032e032d032c032c032b032a03290328032703260326,0x33e033e033d033c033b033b033a033903390338033703360335033503340333,0x3470347034603450345034403440343034303430342034103400340033f033e,0x34d034d034e034d034c034b034b034b034a034a034903490349034803480348,0x35003500350035003500350034f034f034f034f034f034f034f034f034d034d,0x355035403540354035403530353035203520352035103510351035103510350,0x35d035c035c035c035b035b035b035b035a0358035903580357035603550355,0x3660365036503640363036203620361036003600360035f035f035f035e035d,0x373037203710370036f036e036e036d036d036c036b036a036a036903680367,0x37e037d037c037b037b037a037a037903790378037803770376037503750374,0x38c038b038a03890388038703860385038403830383038203810380037f037f,0x39b039a03990398039703970396039503940393039203910390038f038e038d,0x3aa03a903a803a703a603a503a403a303a203a203a103a0039f039e039d039c,0x3b503b403b303b203b103b003b003af03ae03ae03ae03ad03ad03ac03ab03ab,0x3c203c103c103c003bf03be03be03bd03bc03bc03bb03ba03b903b803b703b6,0x3cd03cc03cc03cb03cb03ca03c903c903c803c703c703c603c503c503c403c3,0x3d903d803d703d603d503d503d403d403d303d203d203d103d103d003cf03ce,0x3e303e203e203e203e103e003df03df03de03dd03dc03db03db03da03da03d9,0x3ed03ed03ec03ec03ec03eb03ea03e903e903e803e703e703e603e503e403e4,0x3f703f603f503f403f403f303f203f203f103f103f003f003f003ef03ee03ee,0x3fe03fd03fc03fc03fc03fc03fb03fb03fa03fa03f903f803f803f803f703f7,0x406040604060405040404040403040304020402040104010400040003ff03ff,0x40d040d040c040c040c040b040a040904090409040804080408040804070407,0x4140414041304120412041204110411041104110410040f040e040e040e040d,0x41c041c041c041b041b041b041a041a04190419041804170416041504140414,0x424042304230422042204220422042104210420041f041f041e041e041e041d,0x42c042c042c042b042a042a042a042904290428042804270427042704260425,0x436043504350434043304330432043204310430042f042f042e042e042d042d,0x44104400440043f043e043e043d043d043c043b043b043a043a043904380437,0x44c044b044a0449044804480447044604460445044504440443044304420441,0x45a04590459045804570456045504540453045204510450044f044e044e044d,0x4680467046604650464046404630462046104600460045f045e045d045c045b,0x475047404730472047104700470046f046e046d046d046c046b046a04690469,0x4840483048204810480047f047e047d047c047b047b047a0479047804770476,0x48f048e048e048d048d048c048c048b048a0489048904880488048704860485,0x49a049904990498049704960496049504950494049304930492049104900490,0x4a404a404a304a304a304a204a104a004a0049f049f049e049d049c049c049b,0x4ac04ac04ab04aa04a904a804a804a804a804a704a704a604a604a504a504a5,0x4b304b204b204b204b204b104b104b104b104af04af04b004af04ae04ad04ad,0x4b804b804b804b704b704b704b704b604b604b604b504b504b504b404b404b3,0x4bd04bd04bd04bc04bc04bc04bc04bb04bb04bb04bb04ba04ba04ba04b904b8,0x4c304c304c204c204c104c104c104c004c004c004bf04bf04bf04bf04be04be,0x4ca04c904c904c804c804c804c704c704c604c604c504c404c404c404c304c3,0x4d404d304d204d104d004d004cf04cf04ce04cd04cd04cc04cc04cc04cb04ca,0x4de04de04dd04dc04db04da04da04d904d904d804d704d704d604d604d504d4,0x4e904e804e704e704e604e504e404e304e304e204e104e104e004e004df04df,0x4f504f404f404f304f304f204f104f004ef04ef04ef04ee04ed04ec04eb04ea,0x4ff04fe04fe04fd04fc04fc04fb04fb04fa04f904f904f804f704f704f604f6,0x50b050a050a0509050805070507050605050505050405030502050105010500,0x5160515051405130513051205110510050f050e050d050d050c050b]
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

def localPhase1 : Phase := ⟨293,36,1216,64⟩
def refs1 : Array ℕ := #[0x522052105200520051f051e051e051d051c051b051b051a0519051905180517,0x52c052b052b052a052a05290528052805270526052605250524052305230522,0x53a05390538053805370536053505340533053205310530052f052e052e052d,0x54505450544054405430542054105410540053f053e053d053d053c053c053b,0x54e054e054d054d054c054c054c054b054b054a054a05490548054705470546,0x55a05590559055805570556055605550554055305530552055105500550054f,0x565056405640563056305620561056105600560055f055e055d055c055b055b,0x56d056d056c056c056c056c056b056a05680569056805670567056605660565,0x57205720570056f05710570056f056f056f056e056e056e056e056e056e056d,0x573057305700570057005700570057005700570057005720572057205720572,0x577057805770576057605760576057605750574057405740574057405740573,0x57e057d057d057c057b057b057b057a057a057a057a05790579057905790577,0x58905880588058705870586058505840583058305830582058205810580057f,0x59405930593059205920591059105900590058f058e058d058c058c058b058a,0x5a205a205a105a0059f059e059d059c059c059b059a05990598059705960595,0x5af05ae05ae05ad05ad05ac05ac05ab05aa05a905a805a705a605a505a405a3,0x5bb05bb05ba05b905b805b705b705b605b505b505b405b305b305b205b105b0,0x5c705c605c505c405c405c305c305c205c105c005c005bf05be05be05bd05bc,0x5d205d105d005d005cf05ce05ce05cd05cc05cb05cb05cb05ca05c905c905c8,0x5dc05db05db05da05da05d905d805d805d705d605d605d505d405d305d305d2,0x5e905e805e705e605e505e405e305e205e205e105e005e005df05de05de05dd,0x5f305f205f205f105f105f005f005ef05ee05ee05ed05ec05eb05ea05ea05e9,0x5fe05fd05fc05fc05fb05fb05fa05fa05f905f905f805f705f605f505f405f4,0x607060706060606060606050605060406040603060306020601060005ff05ff,0x611061106100610060f060f060e060d060d060c060b060b060a060906090608,0x61a061a06190619061806170617061606150615061406140614061306130612,0x624062306220621062106200620061f061f061f061e061e061d061c061b061a,0x628062806270627062706270626062606260626062506250625062406240624,0x62e062e062d062d062c062c062c062c062c062b062a062a0629062906280628,0x6340634063306330633063306320631063206310630063006300630062f062e,0x63a063a063a0639063906390638063806360637063606350635063506350634,0x642064206420641064006400640063f063f063e063d063c063c063c063b063b,0x64e064d064d064c064c064b064a064906480647064706460645064506440643,0x65c065b065a065906580657065606550654065406530652065106500650064f,0x668066806670667066606650665066406630663066206610660065f065e065d,0x67706770676067506740673067206710670066f066e066d066c066b066a0669,0x6840683068206810680067f067f067f067e067d067d067c067b067a06790678,0x69106900690068f068f068e068d068c068b068a068906880687068606860685,0x69d069c069b069b069a06990699069806980697069606960695069406930692,0x6a706a706a606a606a506a406a406a306a206a106a006a0069f069e069e069d,0x6b306b206b106b006af06ae06ae06ad06ad06ac06ac06ab06ab06aa06a906a8,0x6be06be06bc06bd06bc06bb06ba06b906b806b706b606b506b506b406b406b4,0x6c706c706c606c506c506c406c306c306c206c206c206c106c106c006bf06bf,0x6ce06cd06cd06cd06cc06cb06cb06cb06ca06ca06c906c906c806c806c806c7,0x6d606d506d506d406d406d406d306d306d306d206d106d106d106d006cf06ce,0x6de06dd06dc06dc06dc06db06db06da06da06da06d906d806d806d706d706d7,0x6e606e606e506e506e406e406e306e206e106e106e006e006df06df06df06de,0x6f006ef06ef06ee06ee06ed06ed06ec06ec06ec06eb06ea06e806e906e806e7,0x6f806f706f706f606f506f506f506f406f406f406f306f206f206f106f006f0,0x700070006ff06fe06fd06fd06fd06fc06fc06fb06fb06fa06f906f906f906f8,0x708070807070707070607060705070507040704070307030702070207010701,0x2060206020502050204020302030202020202010201070a01ff01ff01ff0709,0x70f070f020f070e070d070c070c020c020b020b020a020a070b020802080207,0x71c071b071b071a071907190718071707160715071407130712071107110710,0x729072907290728072707260725072407230722072207210720071f071e071d,0x7350734073307320731073107300730072f072e072d072d072c072b072b072a,0x743074207410740073f073e073d073c073b073a073907390738073707370736,0x7510750074f074e074d074c074b074b074a0749074807470746074507440744,0x760075f075e075d075c075c075b075a07590758075707560755075407530752,0x76c076b076a076a076907680768076707670766076507640763076207610760,0x77707760776077607750775077407730772077107710770076f076e076e076d,0x78107810780077f077e077e077e077d077c077c077c077b077a077907780778,0x786078607860786078607850784078507850784078307830783078207820781,0x78b078b078a078a078a07880788078807880788078807890788078707860786,0x79107900790078f078d078d078e078d078d078c078c078c078c078c078c078b,0x79a079907980798079707970796079507950795079407930793079207910791,0x7a407a407a307a207a107a0079f079e079e079d079d079c079b079b079a079a,0x7b007af07ae07ad07ac07ac07ab07aa07a907a907a807a707a607a507a507a4,0x7bd07bc07bc07bb07bb07ba07b907b807b707b607b507b407b407b307b207b1,0x7c907c807c807c707c607c607c507c407c307c207c107c107c007bf07be07bd,0x7d507d407d307d207d107d007d007cf07ce07ce07ce07cd07cc07cb07ca07c9,0x7e007df07df07de07dd07dd07dc07db07db07da07da07d907d807d707d707d6,0x7eb07ea07ea07e907e807e807e707e607e507e507e407e407e307e207e207e1,0x7f607f507f407f307f207f107f107f007f007ef07ee07ee07ed07ed07ec07ec,0x804080308020801080007ff07fe07fd07fd07fc07fb07fa07f907f807f807f7,0x810080f080f080e080d080d080c080b080a0809080808070806080608050805,0x81d081c081b081a081908180817081608150814081408130812081208110811,0x8290829082808270826082508240823082208220821082108200820081f081e,0x83408330833083208310830082f082e082e082d082d082d082c082b082a082a,0x8400840083f083e083d083d083c083b083b083a083908380837083708360835,0x849084908490848084808470847084608460845084408430842084108410840,0x850084f084f084f084e084e084e084e084d084c084c084c084b084b084a084a,0x854085408530853085308530853085208520852085208520852085208510850,0x85a085908580858085808570857085508550855085508550856085508550854,0x8610860085f085f085e085e085e085e085d085c085c085c085b085b085a085a,0x86a086a08690868086708660866086508640864086408630863086308620861,0x87608750874087308720871087108700870086f086e086d086d086c086b086b,0x8810880087f087e087e087d087d087c087c087b087b087a0879087808780877,0x88e088d088c088b088a088a0889088808870886088508840883088308820882,0x89a08990899089808970897089608950894089308930892089108910890088f,0x8a908a808a708a608a508a408a308a208a108a108a0089f089e089d089c089b,0x8b408b308b308b208b108b008b008af08ae08ae08ad08ac08ac08ab08aa08aa,0x8c108c008c008bf08be08bd08bc08bb08ba08b908b808b708b708b608b508b5,0x8cd08cc08cb08ca08ca08c908c808c808c708c608c608c508c408c308c208c2,0x8d708d608d608d508d408d408d308d308d208d108d108d008d008cf08ce08ce,0x8e108e008e008e008df08de08de08dd08dc08db08db08da08da08d908d808d7,0x8ec08ec08eb08eb08ea08e908e808e708e708e608e508e508e408e308e308e2,0x8f608f508f508f408f408f308f208f208f108f008ef08ef08ee08ed08ed08ed,0x9010900090008ff08ff08ff08fe08fd08fd08fc08fb08fa08f908f808f708f6,0x909090809080907090609060906090509050904090409030902090209020901,0x90f090f090f090e090e090e090d090d090c090c090c090b090b090b090a0909,0x915091409140913091309130913091209120912091209110911091009100910,0x91a091a091a0919091909190919091909180918091809180916091609170916,0x92009200920091f091f091f091f091e091e091d091d091d091c091c091b091b,0x928092809280927092609260925092409240923092309220922092209210921,0x9320932093209310930092f092e092e092d092d092c092c092b092a09290929,0x93d093c093c093b093a093a0939093909380937093709360935093409340933,0x94809470947094609450944094309420942094109410940093f093f093e093d,0x9560955095509540953095209510950094f094f094e094d094c094b094a0949,0x96409630962096109600960095f095e095d095c095c095b095a095909580957,0x9710970096f096f096e096d096d096c096b096a096909680967096609650965,0x97c097b097b04810481097a0979097809770976097609750974097309720972,0x98509840984098309830982098209810980097f0489097e0488097d097d0485,0x98e098d098d098c0498098b098b098a098a0989098809880987049209860986,0x997099709960995099509940994099309920991099109900990098f098f098e,0x99d099d099d099c099c099b099b099b099b099a099a09990999099809980998,0x9a209a109a109a109a109a009a009a009a0099f099f099f099f099e099e099e,0x9a609a609a609a509a509a509a509a409a409a409a409a409a409a309a309a2,0x4bb04bb04bb04ba04ba04ba09a909a909a909a809a809a809a809a709a609a6,0x9ac09ad09ac09ab09ab09ab09aa04be04bd04bd04bd04bc04bc04bc04bc04bb,0x9b509b509b509b409b409b309b309b209b109b109b109b009b009af09ae04c1,0x9be09be09bd09bc09bb09ba09ba09ba09b909b909b909b809b809b709b709b6,0x9c709c609c609c509c409c409c409c309c309c209c109c109c009bf09bf09be,0x9d209d109d109d009cf09ce09ce09cd09cd09cc09cb09ca09c909c909c809c8,0x9dd09dc09dc09db09db09da09da09d909d809d709d709d609d509d509d409d3,0x9e909e809e709e609e509e509e409e409e309e209e109e009df09df09de09de,0x9f409f309f309f209f109f009f009ef09ee09ee09ed09ec09ec09eb09eb09ea,0x51709fe09fd09fd09fc09fb09fb09fa09f909f809f809f709f609f609f509f4]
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

def localPhase2 : Phase := ⟨329,37,1216,64⟩
def refs2 : Array ℕ := #[0x5220521052005200a01051e051e0a00051c051b051b09ff0519051905180517,0xa08052b052b0a07052a0a060a0505280a04052605260a0305240a020a020522,0xa0e053a0a0d0a0d0a0c053605360a0b05330533053105310a0a0a090a09052d,0xa1705450a160a160a150a140542054205400a130a120a110a110a100a100a0f,0xa1e054e0a1d0a1d0a1c0a1c054c0a1b054b0a1a0a1a0a190a18054805480546,0x55b0a23055905590a2205570557055505550a21055305530a200a1f0a1f0550,0x56605640564056405640562056205620560056005600a26055d0a250a24055b,0x56e056d056c056c056c056c056c056a05680569056805680568056605660566,0x57005700570056f056f0570056f056f056f056e056e056e056e056e056e056e,0x57405740a270570057005700570057005700570057005700570057005700570,0xa2b0a2a05770a290a290a290a29057605760a280a280a280574057405740574,0xa2f057e057e0a2e057c057c057c0a2d0a2d0a2d0a2d0a2c0a2c0a2c05790a2b,0xa37058905890a360a350a3405860a330584058405840a320a310a3005800580,0x5950a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3a058f0a39058d058d0a38058b,0xa4a0a4a0a4905a10a48059f0a470a460a450a44059b0a4305990a420a410a40,0xa540a5305ae0a5205ad0a510a510a500a4f05a905a90a4e05a70a4d0a4c0a4b,0xa5b05bb05ba05ba05b80a5a0a5a05b60a590a5905b40a580a580a570a560a55,0x5c705c605c505c405c40a6005c305c20a5f0a5e05c005bf0a5d05be05bd0a5c,0xa6105d105d005d005cf05ce05ce05cd05cc05cb05cb05cb05ca05c905c905c8,0xa670a660a660a650a650a640a630a630a6205d605d605d505d405d305d30a61,0xa730a720a710a710a700a6f0a6e0a6d0a6d0a6c0a6b0a6b0a6a0a690a690a68,0xa7c0a7b0a7b0a7a0a7a0a790a790a780a770a770a760a760a750a740a740a73,0xa880a880a870a870a860a860a850a840a830a830a820a810a800a7f0a7e0a7d,0xa920a920a910a910a910a900a900a8f0a8e0a8d0a8d0a8c0a8b0a8a0a890a89,0xa9d0a9d0a9c0a9c0a9b0a9a0a990a980a970a960a950a95060c0a940a940a93,0xaa40aa40aa4061b0aa30aa20aa20aa20aa10aa10aa00a9f0a9f0a9e0a9e0a9e,0x62606250aaa0aaa0aa90aa80aa80aa70aa70aa70620062006200aa60aa50aa5,0xaad0aad06290629062906290aac0aac0aac0aac0aab0aab0aab062606260626,0xab20ab20ab20ab20ab10ab10ab10ab00ab00ab00aaf0aaf0aae0aad0aad0aad,0xab70ab70ab60ab60ab60ab60ab50ab50ab50ab50ab40ab40ab40ab40ab30ab2,0x63a0abc0abc0abb0abb0abb0aba0aba06370ab90ab90ab80ab80ab80ab80ab7,0x642064206420ac00640064006400abf0abf063e063d0abe0abe0abe0abd0abd,0x64e064d064d064c064c0ac3064a06490647064706470ac20645064506440ac1,0x65c065b065a065806580656065606550654065406530652065106500650064f,0x668066806670667066606650665066406630663066206610661065f065e065d,0x67706770676067506740673067206710670066f066e066d066c066b066a0669,0x6840683068206810680067f067f067f067e067d067d067c067b067a06790678,0xac606900690068f068f068e068d068c068b068a06890ac50687068606860ac4,0xacd069c069b0acc069a0acb0acb06980aca069706960ac906950ac80ac70692,0xad40ad40ad30ad306a50ad20ad206a206a20ad10ad00ad00acf0ace0ace069d,0xadf0ade0add0adc0adc0adb0adb0ada0ada0ad90ad90ad80ad80ad70ad60ad5,0xae70ae70ae60ae60ae60ae50ae50ae40ae40ae30ae20ae10ae10ae00ae00ae0,0xaf00af00aef0aee0aee0aed0aec0aec0aeb0aeb0aeb0aea0aea0ae90ae80ae8,0xaf80af80af70af70af60af60af50af50af40af40af30af30af20af20af20af1,0x6d90b000aff0aff0afe0afe0afd0afd0afc0afb0afb0afa0afa0afa0af90af8,0xb0506e00b040b040b030b030b0306de06de06dc0b020b020b010b010b0106d9,0xb0b0b0b0b0b0b0b0b0a0b0a0b090b090b080b070b070b070b060b0606e10b05,0xb130b120b110b110b110b100b100b100b0f0b0f0b0f0b0e0b0e0b0d0b0c0b0c,0xb1b0b1a0b1a0b1a0b190b190b190b180b170b170b160b160b150b140b140b13,0xb220b220b220b210b200b200b200b1f0b1f0b1e0b1e0b1e0b1d0b1d0b1d0b1c,0xb2a0b2a0b290b290b280b280b270b270b260b260b250b250b240b240b230b23,0xb330b330b320b320b310b300b300b2f0b2f0b2e0b2e0b2d0b2c0b2c0b2c0b2b,0x70f070f0b3b0b3a0b39070c070c0b380b370b370b360b36070b0b350b350b34,0xb41071b071b0b400719071907180716071607150b3f0b3e07120b3d0b3d0b3c,0xb430729072907280727072607250724072307220722072107200b42071e071d,0x7350734073307320731073107300730072f072e0b44072d072c072b072b072a,0x743074207420740073f073e0b48073c073b0b470b46073907380b4507370736,0x75107500b4b074e074d074c074c074b0b4a07490b4907470746074507450744,0x760075f075e075d075c075c075b075a07590758075707560755075407530752,0x76c076b076a076a076907680768076707670766076507640763076207610760,0x77707760776077607750775077407730772077107710770076f076e076e076d,0x78107810780077f077e077e077e077d077c077c077c077b077a077907780778,0xb4e0b4e0b4e0b4e0b4e0b4d0b4c0b4d0b4d0b4c078207820782078207820781,0x78c078c0b500b500b500b50078a078a078a078a078a078a07880b4f0b4e0b4e,0xb530b5307910b520b520b520b51078f078f0b510b51078e078e078e078e078e,0x79b0b5a0b590b580b580b580b570b570796079607960b560b550b550b540b53,0xb640b630b630b620b610b600b5f0b5f079f0b5e0b5e0b5d0b5c0b5c0b5b0b5b,0xb700b6f0b6e0b6d0b6c0b6b0b6b0b6a0b690b690b680b670b660b650b650b64,0xb7c0b7b0b7a0b790b790b780b770b760b760b750b740b730b720b720b710b71,0xb890b880b870b860b850b840b830b830b820b820b810b800b7f0b7e0b7e0b7d,0xb9507d50b940b930b920b910b910b900b8f0b8e0b8e0b8d0b8c0b8b0b8a0b89,0xb9e07df07df07de0b9d0b9d0b9c0b9b07db0b9a0b9a0b990b980b970b970b96,0xba30ba20ba20ba107e807e807e707e607e507e507e407e407e30ba00ba00b9f,0x7f607f50ba60ba507f207f107f107f007f007ef07ee07ee07ed07ed07ec0ba4,0xbad080308030bac0bab07ff0baa0ba90ba907fc07fb07fb0ba80ba707f807f7,0xbb70bb60bb60bb50bb40bb40bb3080c0bb20bb108080bb00baf08060bae0bae,0xbc20bc10bc00bc00bbf0bbe0bbe0bbd0bbd0bbc0bbc0bbb0bba0bba0bb90bb8,0xbcf0bcf0bce0bcd0bcc0bcb0bca0bc90bc80bc80bc70bc60bc50bc40bc30bc3,0xbd90bd80bd70bd70bd60bd60bd50bd40bd40bd30bd30bd20bd10bd00bd00bd0,0xbe30be30be30be20be10be10be00be0083c0bdf0bde0bdd0bdc0bdb0bdb0bda,0xbeb0bea0bea0bea0bea0be90be90be9084708470be80be70be70be60be50be4,0x8520851085108510851084f084f084f0bed0bed0bed084d084d084d0bec0bec,0xbf00bf00bef0bef0bef0bef0bef0bef0853085308530853085308530bee0853,0x85a085908580858085808570857085508550855085508550855085508550bf0,0x8610860085f085f085e085e085e085e085d085c085c085c085b085b085a085a,0x86a086a08690868086708660866086508640864086408630863086308620861,0x87608750874087308720871087108700870086f086e086d086d086c086b086b,0xbf30880087f087e087e087d087d0bf2087c0bf1087b087a0879087808780877,0x88f088d088d088b0bf7088a0bf6088808880886088608840bf508830bf40882,0xbfb0899089908980bfa08970896089508950893089308920bf908910bf8088f,0x8a908a808a708a608a508a408a408a20bfd08a10bfc089f089f089d089c089b,0x8b408b308b308b208b108b008b008af08ae08ae08ad08ac08ac08ab08aa08aa,0xc0208c008c008bf0c0108bd08bc08bb0c0008b908b808b70bff08b608b50bfe,0xc0b0c0a0c090c080c080c070c060c0608c70c050c050c0408c308c308c20c03,0xc160c150c150c140c130c130c120c120c110c100c100c0f0c0f0c0e0c0d0c0c,0xc200c1f0c1f0c1f0c1e0c1d0c1d0c1d0c1c0c1b0c1b0c1a0c1a0c190c180c17,0xc2a0c290c280c280c280c270c260c250c250c240c240c240c230c220c220c21,0xc320c310c310c310c300c2f0c2f0c2e0c2d0c2d0c2c0c2c0c2c0c2b0c2b0c2b,0xc3c0c3b0c3b0c3a0c3a0c390c380c380c370c370c360c350c350c340c330c33,0x90c0c430c430c420c410c400c400c400c3f0c3f0c3f09060c3e0c3d0c3d0c3d,0xc450911091109110910091009100910090f090f090e090e090e090d0c44090d,0xc4c0c4b0c4b0c4a0c4a0c490c490c490c480c480c480c470c460c460c460c45,0xc530c530c530c520c510c510c510c510c500c4f0c4f0c4f0c4e0c4c0c4d0c4c,0xc5a0c5a0c5a0c590c580c580c580c570c570c560c560c560c550c550c540c54,0xc630c630c630c620c610c600c5f0c5e0c5e0c5d0c5d0c5c0c5c0c5c0c5b0c5b,0xc6c0c6c0c6c0c6b092f0c6a0c690c690c680c680c670c660c650c650c640c64,0xc75093c0c740c73093a0c720c710c7109380c700c7009350c6f0c6e0c6e0c6d,0xc7b094709470c7a09450c7909430c780c7809410c770940093f0c76093e0c75,0x9560955095509540953095109510950094f0c7d094e094d094c094b0c7c0949,0x96409630962096109600960095f095e095d095c095c095b095a095909580957,0x9710970096f096f096e0c7e096d096c096b096a096909680967096609650965,0x97c097b097b04810481097a0979097809770976097609750974097309720972,0x985048e048e0983048d09820982048b098004890489097e0488097d04870485,0x49b098d04990498049804960496098a098a0494098809880492049209860490,0xc7f0c7f099504a304a304a104a109920992049f049f049e049e098f049c049b,0x4ab04ab04ab04aa04aa0c810c810c810c810c800c8004a604a604a504a504a5,0x4b304b204b204b20c830c820c820c820c8204b004b004b004b004ad04ad04ad,0x4b804b804b704b704b704b704b704b604b504b504b504b50c8404b304b304b3,0x4bd04bd04bd04bc04bc04bc04bb04bb04bb04bb04ba04ba04ba09a904b804b8,0x4c30c8504c204c204c104c104c104c004c004bf04bf04bf04be04be04be04be,0xc8d0c8c0c8c0c8b0c8a0c8a0c890c890c880c880c8804c504c40c870c8604c3,0xc950c950c940c940c930c930c920c920c910c910c910c900c8f0c8f0c8e0c8d,0xca00c9f0c9f0c9e0c9d0c9d0c9d0c9c0c9b0c9a0c9a0c990c980c970c970c96,0xcab0caa0caa0caa0ca90ca80ca70ca60ca60ca50ca40ca40ca30ca20ca10ca1,0xcb40cb30cb30cb20cb20cb10cb10cb00caf0caf0caf0cae0cad0cad0cac0cac,0xcbf0cbe0cbd0cbc0cbb0cbb0cba0cba0cb90cb80cb80cb70cb60cb60cb50cb5,0x9f409f30cc70cc60cc50cc40cc40cc309ee09ee09ed0cc20cc20cc10cc10cc0,0x51709fe09fd0cca09fc09fb09fb0cc909f909f809f809f70cc80cc809f509f4]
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

def localPhase3 : Phase := ⟨366,73,1152,64⟩
def refs3 : Array ℕ := #[0xc0ccf0cce00090ccd000700070ccc0005000400040ccb0002000200010000,0xcdb0cda0cd90cd80cd80cd70cd60cd60cd50cd400110cd30cd20cd10cd10cd0,0xce70ce70ce60ce60ce50ce40ce40ce30ce20ce10ce0001d0cdf0cde0cdd0cdc,0xcf50cf40cf30cf20cf10cf00cf00cef0cee0ced0ced0cec0ceb0cea0ce90ce8,0xcff0cff0cfe0cfe0cfd0cfc0cfc0cfb0cfb0cfa0cfa0cf90cf80cf80cf70cf6,0xd090d080d080d070d050d060d050d040d040d030d020d020d010d000d000041,0x540d0d0052005200520d0c0d0c00500d0b0d0b004e004e0d0a0d0a0d090d09,0x590059005800580058005800580058005600560d0e0d0e0d0e005400540054,0x5c005c005b005b005b005b005b005b005b005a005a005a005a005900590059,0xd100d100d0f005d005d005d005d005d005d005d005d005d005c005c005d005c,0xd150d150d150d140d130d130d130d1300620d120d120d110d1100600d100d10,0xd1d0d1d0d1d0d1c0d1c0d1c0d1c0d1b0d1b0d1a0d190d180d170d170d170d16,0xd260d260d260d250d250d240d230d220d210d210d210d200d200d1f0d1e0d1e,0xd320d310d300d2f0d2e0d2d0d2d0d2c0d2c0d2b0d2b0d2a0d290d290d280d27,0xd3d0d3c0d3b0d3b0d3a0d3a0d390d380d370d360d360d350d350d340d340d33,0xd4a0d490d490d480d470d460d460d450d440d430d420d410d400d3f0d3f0d3e,0xd5500a40d540d540d530d520d520d510d500d500d4f0d4e0d4e0d4d0d4c0d4b,0xb200b20d5b00af00af00ae00ae0d5a00ab00aa00aa0d590d5800a70d570d56,0xd5d00bd00bc00bc00bb0d5c0d5c00b900b800b700b700b700b600b500b400b3,0xd690d680d680d670d670d660d650d640d630d620d620d610d600d5f0d5e0d5d,0xd760d750d740d740d730d720d710d700d700d6f0d6e0d6e0d6d0d6c0d6b0d6a,0xd810d800d7f0d7e0d7e0d7d0d7d0d7c0d7b0d7b0d7a0d7a0d790d780d770d76,0xd8b0d8b0d8a0d890d880d880d870d870d860d860d850d850d840d830d830d82,0xd950d950d940d930d930d920d910d900d900d8f0d8e0d8e0d8d0d8c0d8c0d8c,0xd9f0d9f0d9e0d9e0d9d0d9c0d9b0d9a0d9a0d990d980d980d980d970d970d96,0xda60da60da50da50da40da30da30da30da20da20da10da10da10da00da00da0,0xdae0dae0dae0dad0dad0dac0dab0dab0dab0daa0daa0da90da90da80da70da6,0xdb40db40db30db20db20db20db20db10db10db10db10db10db00db00daf0dae,0xdb90db90db90db90db80db80db70db60db60db60db60db60db50db50db40db4,0xdbf0dbf0dbe0dbe0dbd0dbd0dbb0dbb0dbc0dbb0dba0dba0dba0dba0dba0db9,0xdc70dc70dc60dc50dc50dc50dc40dc30dc20dc20dc20dc10dc10dc10dc00dbf,0xdcf0dcf0dcf0dce0dcd0dcd0dcc0dcb0dcb0dca0dca012b0dc90dc90dc80dc8,0x13d013b013b013a0dd4013901390dd301370dd20dd101350dd00dd00dd00133,0x147014701460145014501440144014301420dd5014101410140013f013e013d,0x1570156015501540153015201510dd6014f014f014d014c014b014a01490148,0x16501650dd90163016201610160015f0dd8015d015c015b0dd7015901590158,0x1730dda017201710170016f016e016e016d016c016b016a0169016801670166,0xde1017f0de0017e0ddf017d017c0dde017b0ddd01790ddc0177017501750ddb,0xdeb0dea0de90de90de80de70de701870de60de501850de401840de30de20181,0xdf70df60df50df50df40df30df30df20df20df10df00def0dee0ded0dec0deb,0xe020e010e000dff0dff0dfe0dfe0dfd0dfd0dfc0dfc0dfb0dfb0dfa0df90df8,0xe0a0e0a0e090e090e090e080e080e070e070e060e050e040e040e030e030e03,0xe120e120e110e110e110e100e0f0e0f0e0e0e0e0e0e0e0d0e0d0e0c0e0b0e0b,0xe1b0e1b0e1b0e1a0e190e190e190e180e160e170e160e150e140e140e140e13,0xe250e240e230e220e220e220e220e210e210e200e1f0e1f0e1f0e1e0e1d0e1c,0xe2c0e2c0e2c0e2b0e2b0e2b0e2a0e290e290e280e270e260e260e260e250e25,0xe330e330e330e320e320e310e300e300e2f0e2f0e2f0e2e0e2e0e2e0e2d0e2d,0xe3c0e3b0e3b0e3a0e3a0e390e390e380e380e380e370e360e360e350e350e34,0xe430e420e420e420e410e410e400e3f0e3f0e3f0e3e0e3e0e3e0e3d0e3c0e3c,0xe4c0e4d0e4c0e4b0e4a0e4a0e490e480e480e470e460e460e450e440e440e43,0xe560e560e550e550e540e540e530e530e520e520e510e510e500e500e4f0e4e,0xe600e600e5f0e5f0e5e0e5d0e5d0e5c0e5c0e5b0e5b0e5a0e580e590e580e57,0xe670e670b3b0b3b0e660e650e650b380e640e640e630e630e620b350b350e61,0xe70021b021b0e6f02190e6e0e6d021602160e6c0e6c0e6b0e6a0e690e690e68,0x22a022902290228022702260225022402230222022202210220021e021e021d,0xe740236023602350e730234023302320e720230022f022e0e71022c022c022b,0x2440243024202410240023f023f023e023e023d023c023b0e75023902390238,0x25102500250024f024e024d024d024c024b024a024902480247024602460245,0x260025f025e025d025c025c025b025a02590258025702560255025402530252,0x26b026a02690269026802670267026602660265026402630262026102610260,0x2750274027402740273027302720272027102700270026f026e026d026d026c,0x27f027f027e027d027c027c027c027b027a027a027902780277027602760276,0xe790e790e780e780e780e770e760e770e770e7602800280028002800280027f,0xe7e0e7e0e7d0e7d0e7d0e7c0e7c0e7c0e7c0e7c0e7b0e7b0e7b0e7a0e790e79,0xe840e840e840e830e830e830e820e810e810e800e800e7f0e7f0e7f0e7f0e7e,0xe8e0e8d0e8c0e8c0e8b0e8b0e8a0e890e890e890e880e870e870e860e850e85,0xe980e970e970e960e960e950e940e930e930e920e910e910e900e8f0e8f0e8e,0xea20ea20ea10ea00e9f0e9e0e9e0e9d0e9d0e9c0e9b0e9b0e9a0e9a0e990e98,0xeac0eab0eab0eaa0ea90ea80ea70ea60ea60ea50ea50ea40ea40ea40ea30ea3,0xeb90eb80eb70eb60eb50eb50eb40eb30eb20eb10eb00eb00eaf0eae0ead0eac,0xec60ec50ec50ec40ec30ec20ec10ec00ebf0ebe0ebe0ebd0ebc0ebb0ebb0eba,0xed30ed20ed10ed00ecf0ecf0ece0ecd0ecd0ecc0ecb0eca0ec90ec80ec80ec7,0xedd0edc0edc0edb0eda0eda0ed90ed80ed70ed70ed602e502e40ed50ed50ed4,0xee20ee102f302f20ee00edf0edf02ef02ef02ee02ec02ec02ed02ed02ed0ede,0xef00eef0eee0eed0eec0eeb0eea0ee90ee90ee80ee70ee70ee60ee50ee40ee3,0xefe0efd0efc0efb0efa0efa0ef90ef80ef70ef60ef50ef40ef30ef20ef10ef1,0xf0c0f0b0f0a0f0a0f090f080f080f070f060f050f040f030f020f010f000eff,0xf1a0f1a0f190f180f170f170f160f150f140f130f120f110f100f0f0f0e0f0d,0xf260f250f250f240f230f220f210f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1b,0xf300f300f2f0f2e0f2d0f2d0f2c0f2b0f2b0f2a0f290f290f280f280f280f27,0xf390f390f380f370f370f360f350f350f350f340f340f330f320f320f310f30,0x34f034f0f3c034f034f0f3c0f3c0f3c0f3b0f3b0f3b0f3a0f3a0f3a0f3a034a,0x35003500350035003500350034f034f034f034f034f034f034f034f034f034f,0x355035403540354035403530353035203520352035103510351035103510350,0x35d035c035c035c035b035b035b035b035a0358035903580357035603550355,0x3660365036503640363036203620361036003600360035f035f035f035e035d,0x373037203710370036f036e036e036d036d036c036b036a036a036903680367,0xf40037d0f3f0f3e037b037a037a0f3d03790378037803770376037503750374,0x38d0f4a0f490f480f4703880f460f4503850f440f440f430f4203810f410f41,0xf560f550f540f530f520f520f510f5003950f4f03930f4e0f4d0f4d0f4c0f4b,0x3aa0f5d0f5c03a70f5b03a503a503a30f5a03a20f590f5803a0039e039e0f57,0x3b50f5f0f5e03b203b103b003b003af03ae03ae03ae03ad03ad03ac03ab03ab,0xf680f670f670f660f650f640f640f6303bc0f620f6103b903b90f6003b603b6,0xf740f730f730f720f720f710f700f700f6f0f6e0f6e0f6d0f6c0f6b0f6a0f69,0xf7e0f7d0f7d0f7c0f7b0f7b0f7a0f7a0f790f780f780f770f770f760f750f75,0xf890f880f880f870f860f850f850f840f830f820f810f800f800f7f0f7f0f7e,0xf940f940f930f920f920f910f900f8f0f8f0f8e0f8d0f8d0f8c0f8b0f8a0f8a,0xfa00f9f0f9e0f9d0f9d0f9c0f9b0f9b0f9a0f990f980f980f970f960f960f95,0xfa80fa70fa70fa60fa60fa60fa50fa50fa40fa40fa30fa20fa20fa20fa10fa1,0xfaf0faf0faf040a0fae0fae0fae0fad0fac0fac0fac0fab0faa0faa0fa90fa9,0xfb60fb60fb60fb50fb50fb40fb30fb30fb20fb20fb20fb10fb10fb10fb00fb0,0xfbc0fbc0fbc0fbb0fba0fba0fba0fba0fb90fb90fb90fb80fb70fb70fb70fb6,0xfc40fc40fc40fc30fc30fc30fc30fc20fc10fc10fc00fbf0fbe0fbd0fbd0fbd,0xfcb0fca0fca0fc90fc90fc90fc90fc80fc80fc70fc70fc70fc60fc60fc60fc5,0xfd40fd40fd40fd30fd20fd10fd10fd00fd00fcf0fcf0fce0fce0fce0fcd0fcc,0xfde0fdd0fdd0fdc0fdb0fdb0fda0fda0fd90fd90fd80fd80fd70fd60fd50fd5,0xfe90fe80fe80fe70fe60fe60fe50fe50fe40fe30fe30fe20fe20fe10fe00fdf,0x44c044a044a044904480ff00fef04460fee0fed0fed0fec0feb0feb0fea0fe9,0x45a04590459045804570456045504540453045204510450044f044e044e044d,0x4680467046604650464046404630462046104600460045f045e045d045c045b,0x475047404730472047104700470046f046e046d046d046c046b046a04690469,0x4840482048204810480047f047d047d0ff1047b047b047a0479047804770476,0x48f0ff70ff7048d0ff6048c048c0ff5048a0ff40ff404880ff3048704860ff2,0x1002100110000fff0fff0ffe0ffd0ffc0ffc0ffb0ffa0ffa04910ff90ff80ff8,0x100a100a10091009100910081008100710061005100510041004100310031002,0x101010101010100f100f100e100e100e100e100d100d100c100c100b100b100b,0x1017101610161015101510141014101410141013101310131013101210121011,0x101c101c101c101b101b101b101b101a10191019101910191019101810171017,0x101e101e101e101d101d04c004c004c004bf04bf04bf04bf04be04be09aa101c,0x102310231023102210221022102210211021102010201020101f101f101f101e,0x1029102910291028102810281027102710261026102610251025102510241024,0x1032103210311030102f102e102e102e102d102d102d102c102c102c102b102a,0x103b103b103a1039103810371037103610351034103410341033103310331032,0x104510441043104310421041104110401040103f103e103e103d103d103c103c,0x1050104f104f104e104e104d104d104c104b104b104b104a1049104810471046,0x105a105910591058105710571056105610551054105410531052105210511051,0x1065050a106410631062106110611060105f105f105e105d105d105c105c105b,0x51605150514106b106b05120511106a10691068050d106710661065]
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

def localPhase4 : Phase := ⟨366,73,1216,64⟩
def refs4 : Array ℕ := #[0x522106d106c05200a01051e051e0a00051c051b051b09ff0519051905180517,0xa08107110710a070a070a060a050a050a04107005260a03106f0a020a02106e,0xa0e0a0e0a0d0a0d1077107610760a0b10750533107405310a0a10730a091072,0xa170a17107d0a16107c0a140a140542107b0a130a12107a0a1110790a101078,0xa1e0a1e0a1d0a1d10800a1c0a1c0a1b0a1b0a1a0a1a107f0a180a180548107e,0x55b055905590559055705570557055505550a21055305530a200a1f0a1f0550,0x565056405630563056305620562056105600560055f055e055d0a25055b055b,0x10821082056b056b056b056b056b056a05671081056705670567056505650565,0xa270a270a27108310830a27108310831083056d056d056d056d108210821082,0x1086108610851084108410841084108410841084108410840a270a2710840a27,0x108b108c108b108a108910891089108910881087108710871087108610861086,0x10931093109310921092109210921091109110901090108f108e108e108e108d,0x109c109c109c109b109b109a1099109810971097109710961096109510941094,0x10a710a610a610a510a410a310a310a210a210a110a110a0109f109f109e109d,0x10b310b210b110b110b010b010af10ae10ad10ac10ac10ab10ab10aa10a910a8,0x10c110c010c010bf10be10bd10bd10bc10bb10ba10b910b810b710b610b510b4,0x10cc0a5b10cb10cb10ca10c910c910c810c710c710c610c510c510c410c310c2,0x5c710d310d205c405c40a600a6010d10a5f0a5e0a5e10d010cf0a5d10ce10cd,0xa6105d105d005d005cf10d410d405cd05cc05cb05cb05cb05ca05c905c905c8,0x10de10dd10dd10dc10dc10db0a6310da10d910d810d810d710d610d510d50a61,0x10ea10e910e810e810e710e610e510e410e410e310e210e210e110e010e010df,0x10f310f210f210f110f110f010f010ef10ee10ee10ed10ed10ec10eb10eb10ea,0x10fe10fe10fd10fc10fb10fb10fa10fa10f910f910f810f710f610f510f410f4,0x1107110711061106110611051105110411041103110211021101110010ff10ff,0x1111111111101110110f110e110d110c110c110b110a110a110a110911091108,0x111711170aa50aa5111611151115111511141114111311131113111211121112,0xaab0aab111d111c111c111b111a111a111a0aa80aa80aa80aa8111911181117,0xaae0aae0aae0aad0aad0aad111f111e111e111e111e111e0aac0aac0aac0aab,0x11231123112311231122112211220ab10ab10ab111211121112011200aae0aae,0xab70ab70ab60ab6112611260ab50ab511250ab50ab40ab40ab40ab411241123,0xabc0abc0abc0abb0abb0abb0aba11270ab90ab90ab90ab80ab80ab80ab80ab7,0x642064206420ac00640064006400abf0abf063e063d063c0abe0abe0abd0abd,0x64f064d064d1129064c064b1128064906480647064706460645064506440643,0x65c065c112c06590659065706570655112b0654065306530651112a112a064f,0x11340668113306671132066506651131113011300662112f0661112e065e112d,0x67706771139067506740673113806711137066f1136066d1135066b066b0669,0x6840683068206810680067f067f067f067e113a067d067c067b067a06790678,0xac60690113c068f113b068e068d068c068b068a06890ac50687068606860ac4,0xacd113e0acc0acc113d0acb0acb06980aca069706960ac906950ac80ac70692,0xad411441143114311420ad20ad2114111410ad10ad011400acf0ace113f0acd,0x114f114e114d114c114c114b114b114a114a1149114911481148114711461145,0x1157115711561156115611551155115411541153115211511151115011501150,0x11601160115f115e115e115d115c115c115b115b115b115a115a115911581158,0x1169116911691168116711671167116611651165116411631162116211621161,0x1173117211721171117111711170116f116f116e116d116d116d116c116b116a,0x11770b0711771176117611760b050b050b050b04117511741174117411731173,0x117e117e117e117d117d117c117b117b117a117a117a1179117911790b081178,0x118811871187118611861185118511841184118411831182118211811180117f,0x118e118d118d118d118c118c118b118a118a118a118911891189118811881188,0x1196119611961195119411941193119211921191119111911190118f118f118e,0x119e119e119d119d119c119c119b119b119a119a119911991198119811971197,0xe600e600e5f0e5f0e5e0e5d0e5d0e5c0e5c0e5b0e5b11a00e590e590e59119f,0x11a211a20b3b0b3a11a10e650e650b380e640e640e630e630e620b350b350e61,0xb41071b071b0b40071911a611a50716071611a40b3f0b3e11a30b3d0b3d0b3c,0xb430729072907280727072607250724072307220722072107200b42071e071d,0x11ac073411ab073211aa073111a9073011a8072e0b44072d11a7072b072b072a,0x11af07420742074011ae073e0b48073c073c0b470b46073911ad0b450b450736,0x75107500b4b074e074d074c074c074b0b4a07490b49074711b0074507450744,0x760075f075e075d075c075c075b075a07590758075707560755075407530752,0x76c076b076a076a076907680768076707670766076507640763076207610760,0x77707760776077607750775077407730772077107710770076f076e076e076d,0x78107810780077f077e077e077e077d077c077c077c077b077a077907780778,0x11b111b10b4e0b4e0b4e0b4d0b4c0b4d0b4d0b4c078207820782078207820781,0x78e078e11b311b311b30b500b500b500b500b50078a078a078a11b211b111b1,0xb540b540b5411b611b611b611b50b520b5211b411b40b510b510b510b51078e,0xb5c11bc11bb11bb0b590b5911ba11b911b911b90b5711b811b80b5611b711b7,0x11c611c511c511c411c411c311c211c111c111c011bf11bf11be11bd11bd0b5c,0x11d111d111d011cf11ce11cd11cd11cc11cc0b6a11cb11ca11c911c811c711c6,0x11db11da11da11d911d811d711d611d511d511d411d411d311d311d311d211d2,0x11e611e511e511e411e311e311e211e111e011df11de11de11dd11dc11dc11db,0x11f30b9511f211f111f011ef11ee11ed11ec0b8f0b8f11eb11ea11e911e811e7,0xb9e11fa11fa11f911f811f80b9c0b9b0b9b11f711f711f60b9811f511f511f4,0xba30ba20ba20ba111ff11ff11fe11fd11fc11fc11fb07e407e30ba00ba00b9f,0x120312020ba60ba512011200120007f007f007ef07ee07ee07ed07ed07ec0ba4,0x120f120e120e120d120c120b120a12091209120812071207120612050ba71204,0x121d121c121b121a121912191218121712161215121412131212121112101210,0x122a1229122812281227122612261225122412231223122212211220121f121e,0x12391239123812371236123512341233123212311230122f122e122d122c122b,0x1245124412441243124212411240123f123f123e123d123d123c123b123a123a,0x124f124f124e124d124c124c124b124a124a1249124812481247124712471246,0x125812581258125712571256125512551255125412531252125112501250124f,0xbef125d125d125d125d125d125d125d125c125c125c125b125b125b125a1259,0xbf00bf00bef0bef0bef0bef0bef0bef0bef0bef0bef0bef0bef0bef125d0bef,0x85a085908580858085808570857085508550855085508550855085508550bf0,0x8610860085f085f085e085e085e085e085d085c085c085c085b085b085a085a,0x86a086a08690868086708660866086508640864086408630863086308620861,0x87608750874087308720871087108700870086f086e086d086d086c086b086b,0xbf30880087f125e087e087d087d0bf2087c087b087b087a0879087808780877,0x88f088d088d12610bf7088a0bf61260088808860886125f0bf508830bf40bf4,0xbfb1267089912660bfa0bfa0896126508951264089312630bf90bf90bf81262,0x8a908a808a808a6126a08a408a408a20bfd08a10bfc1269089f089d089c1268,0x8b4126b126b08b208b108b008b008af08ae08ae08ad08ac08ac08ab08aa08aa,0x1275127412741273127212711270126f0c00126e126d0bff0bff126c0bfe0bfe,0x12811280127f127e127e127d127c127c127b127a127a12791278127712761276,0x128b128a128a1289128812881287128712861285128512841284128312821282,0x129612951295129412931292129212911290128f128f128e128e128d128c128b,0x12a112a112a0129f129f129e129d129c129c129b129a129a1299129812971297,0x12ac12ab12ab12aa12aa12a912a812a812a712a612a512a512a412a312a312a2,0x12b512b412b412b312b312b312b212b212b112b112b012af12af12ae12ad12ad,0x91112bd12bd12bc12bb12bb12bb12ba12b912b912b912b812b712b712b612b6,0x12c112c112c112c012c012bf12bf12bf0c470c470c470c460c460c4612be0c45,0x12c812c712c712c612c512c512c512c512c412c412c412c312c212c212c212c1,0x12cf12cf12cf12ce12ce12ce12ce12cd12cc12cc12cc12cb12c912c912ca12c9,0x12d512d512d512d412d412d412d412d312d312d212d212d212d112d112d112d0,0x12de12de12de12dd12dc12db12da12d912d912d812d812d712d712d712d612d6,0x12e712e712e712e612e512e512e412e412e312e312e212e212e112e012df12df,0x12f112f012f012ef12ee12ee12ed12ed12ec12eb12eb12ea12ea12e912e912e8,0xc7b12fa12fa0c7a12f912f812f70c7812f612f512f512f412f312f312f212f1,0x9560955095509540953095109510950094f0c7d094e094d094c12fb0c7c0949,0x96409630962096109600960095f095e095d095c095c095b095a095909580957,0x9710970096f12fd096e096d096d096c096b096909690968096712fc09650965,0x4841301130104810480097a0978097813000976097612ff09740973097212fe,0x48f0ff70ff7048d0ff6048c048c0ff5048a0ff40ff404880ff3048704870ff2,0x1002100110000fff0fff0ffe0ffd0ffc0ffc0ffb0ffa0ffa04910ff90ff80ff8,0x100a100a10091009100910081008100710061005100510041004100310031002,0x101010101010100f100f100e100e100e100e100d100d100c100c100b100b100b,0x1017101610161015101510141014101410141013101310131013101210121011,0x101c101c101c101b101b101b101b101a10191019101910191019101810171017,0x101e101e101e101d101d04c004c004c004bf04bf04bf04bf04be04be09aa101c,0x102313021023102210221022102210211021102010201020101f101f101f101e,0x1308130813081307130713071306130613051305130510251025130413031024,0x131113111310130f130e130d130d130d130c130c130c130b130b130b130a1309,0x131a131a13191318131713161316131513141313131313131312131213121311,0x1323132213221322132113201320131f131f131e131d131d131c131c131b131b,0x132d132c132c132b132b132a132a132913281328132813271326132613251324,0x133813371336133513341334133313331332133113311330132f132f132e132e,0x13430cc7134213411340133f133f133e133d133d133c133b133b133a133a1339,0x51709fe09fd0cca09fc134813480cc909f91347134713460cc8134513441343]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
      by_cases hcut2 : φ ≤ ((329:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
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
      · have hR2_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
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
  · have hR0_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1216:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1152:ℝ)*(Real.pi/2048)) ((1216:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1216:ℝ)*(Real.pi/2048)) ((1280:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
