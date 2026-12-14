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
  | 0 => #[0x3f3000,0x403000,0xf000f402f01,0x1b001b402f02,0x40003f412f03,0x460046412f04,0x4e004d412f05,0x630062422f06,0x6a0068422f07,0x7c007a432f08,0x820080432f09,0x890086432f0a,0x92008f442f0a,0x990095442f0b,0x980095442e0b,0xa700a3452e0c,0xad00a8452e0d,0xb300ae452e0e,0xbb00b5462e0e,0xc100bb462e0f,0xce00c7472e10,0xd400cc472e11,0xe000d8482e12,0xe600dd482e13,0xec00e3492e13,0xf200e8492e14,0xfd00f24a2e15,0x10300f74a2e16,0x10300f64a2d16,0x10e01004b2d17,0x11401054b2d18,0x119010a4c2d18,0x11f010f4c2d19,0x12901184d2d1a,0x12f011d4d2d1b,0x13301214e2d1b,0x13901254e2d1c,0x144012e4f2d1d,0x14a01334f2d1e,0x14e0136502d1e,0x154013b502d1f,0x15d0143512d20,0x15d0142512c20,0x1630146512c21,0x1660149522c21,0x16c014d522c22,0x1700151532c22,0x1760155532c23,0x17f015c542c24,0x1890163552c25,0x18f0167552c26,0x192016a562c26,0x198016e562c27,0x19b0171572c27,0x1a10174572c28,0x1aa017a582c29,0x1a90178582b29,0x1b2017e592b2a,0x1b80181592b2b,0x1bb01845a2b2b,0x1c101875a2b2c,0x1c401895b2b2c,0x1ca018c5b2b2d,0x1cd018f5c2b2d]
  | 1 => #[0x1d301915c2b2e,0x1d501945d2b2e,0x1db01965d2b2f,0x1de01985e2b2f,0x1e4019b5e2b30,0x1e5019a5f2a30,0x1eb019c5f2a31,0x1f401a0602a32,0x1fc01a4612a33,0x20201a5612a34,0x20501a7622a34,0x20d01aa632a35,0x20b01a6632935,0x21501ad642a36,0x21401a8642936,0x21901aa642937,0x21c01ab652937,0x22201ac652938,0x22401ad662938,0x22a01ae662939,0x22c01af672939,0x23201b067293a,0x23401b068293a,0x23201aa68283a,0x23801ab68283b,0x23a01ac69283b,0x24001ac69283c,0x24201ad6a283c,0x24801ad6a283d,0x24601a76a273d,0x24a01ae6b283d,0x24801a76b273d,0x24e01a76b273e,0x25001a76c273e,0x25501a86c273f,0x25301a06c263f,0x25101996c253f,0x24e01996b253f,0x24901996b253e,0x24701916b243e,0x24501916a243e,0x23f01916a243d,0x23d019169243d,0x237019169243c,0x235019068243c,0x230019068243b,0x22b018967233b,0x226018867233a,0x223018866233a,0x21e0188662339,0x21b0187652339,0x2140187642338,0x211017f642238,0x209017f632237,0x202017e622236,0x1fc017d622235,0x1f9017c612235,0x1f1017b602234,0x1ef0174602134,0x1e701735f2133,0x1df01715e2132,0x1d7016f5d2131,0x1ce016d5c2130,0x1c6016a5b212f]
  | 2 => #[0x1c401655b202f,0x1bf01635b202e,0x1bc01625a202e,0x1b601615a202d,0x1b3015f59202d,0x1ae015d59202c,0x1ab015b58202c,0x1a5015a58202b,0x1a2015857202b,0x19d015657202a,0x1940152562029,0x192014e561f29,0x18a0149551f28,0x1810145541f27,0x17b0142541f26,0x1780140531f26,0x172013d531f25,0x1690138521f24,0x1640135521f23,0x1600132511f23,0x159012c511e22,0x1550129501e22,0x1500126501e21,0x14601204f1e20,0x141011c4f1e1f,0x13d01194e1e1f,0x13701164e1e1e,0x13301124d1e1e,0x12d010e4d1e1d,0x128010b4d1e1c,0x11e01034c1e1b,0x11d01014c1d1b,0x11200f94b1d1a,0x10d00f64b1d19,0x10800f14a1d19,0x10200ed4a1d18,0xf800e4491d17,0xf200e0491d16,0xe700d7481d15,0xe100d2481d14,0xd500c7471c13,0xcf00c3471c12,0xc300b8461c11,0xbd00b4461c10,0xb100a8451c0f,0xab00a3451c0e,0xa3009b441c0e,0x9d0096441c0d,0x970092441c0c,0x880083431b0b,0x82007e431b0a,0x7c0079431b09,0x71006e421b09,0x6b0068421b08,0x650063421b07,0x5f005d421b06,0x50004f411b06,0x4a0048411b05,0x430042411b04,0x3d003d411a03,0x220022401a03,0x180018401a02,0xd000d401a01,0x401a00]
  | 3 => #[0x3f1a00,0x3f1a01,0x3f1a02,0x3e1a03,0x3e1903,0x3e1904,0x3e1905,0x3e1906,0x3d1907,0x3d1908,0x3d1909,0x600043d190a,0x2700233d190b,0x2500213d180b,0x900053c180c,0x2a00243c180d,0x3b00343c180e,0x4a00413c180f,0x56004d3c1810,0x6100573c1811,0x6b00603c1812,0x7500693c1813,0x7400673c1713,0x7d006f3c1714,0x8600763c1715,0x8f007d3c1716,0x9700843c1717,0xa0008b3c1718,0x9e00893c1618,0xa800913c1719,0xb8009f3d171a,0xb6009d3d161a,0xbe00a23d161b,0xc500a83d161c,0xcc00ad3d161d,0xd300b23d161e,0xdb00b63d161f,0xe100bc3e161f,0xe600bd3e1520,0xed00c13e1521,0xf300c53e1522,0x10000ce3f1523,0x10600d13f1524,0x10d00d53f1525,0x11900dc401526,0x11600d7401426,0x11c00d9401427,0x12700df411428,0x12d00e1411429,0x13700e642142a,0x13d00e842142b,0x14700ec43142c,0x14a00e643132d,0x14e00e844132d,0x15400e944132e,0x15800eb45132e,0x15d00ec45132f,0x16300ec451330,0x16300e5461230,0x16c00ee461331,0x17000ef471331,0x17200e6471232,0x17b00e7481233,0x18300e8491234]
  | 4 => #[0x18900e8491235,0x18c00e94a1235,0x18800de4a1135,0x18d00de4a1136,0x19000de4b1136,0x19300de4c1136,0x19800de4c1137,0x1a000df4d1138,0x1a800df4e1139,0x1a600d94f1039,0x1ab00d94f103a,0x1ae00e050103a,0x1b300e050103b,0x1b500e751103b,0x1b300ed520f3b,0x1b800ed52103b,0x1bd00ed52103c,0x1ba00f4530f3c,0x1c100fa540f3d,0x1c30100550f3d,0x1c00106560e3d,0x1c40106560e3e,0x1c7010c570e3e,0x1c90112580e3e,0x1cc0118590e3e,0x1cf0118590e3f,0x1d2011d5a0e3f,0x1cb011d5a0d3f,0x1cd01235b0d3f,0x1d001285c0d3f,0x1c801285c0c3f,0x1d2012d5d0d3f,0x1ca012d5d0c3f,0x1cd01325e0c3f,0x1cf01385f0c3f,0x1c601385f0b3f,0x1c6013d600b3e,0x1c80141610b3e,0x1c50141610b3d,0x1bc0141610a3d,0x1b90141610a3c,0x1bc0146620a3c,0x1af014662093b,0x1b90146620a3b,0x1ad014662093a,0x1ab0146620939,0x1a80146620938,0x19e0146620838,0x19c0146620837,0x19a0146620836,0x18c0146620735,0x1980146620835,0x1950141610835,0x1880141610734,0x1860141610733,0x1840141610732,0x182013d600732,0x180013d600731,0x174013d600631,0x173013d600630,0x16e01385f062f,0x16d01385f062e,0x16801325e062d,0x16601325e062c]
  | 5 => #[0x161012d5d062b,0x156012d5d052b,0x154012d5d052a,0x14f01285c0529,0x14b01235b0528,0x14901235b0527,0x13c01235b0427,0x138011d5a0426,0x136011d5a0425,0x1330118590425,0x1320118590424,0x12d0112580423,0x12b0112580422,0x126010c570421,0x1140106560320,0x113010656031f,0x10e010055031e,0x10800fa54031d,0x10300f453031c,0xf400f453021b,0x10100f453031b,0xfb00ed52031a,0xed00ed520219,0xe800e7510219,0xe700e7510218,0xe300e0500218,0xe200e0500217,0xe100e0500216,0xdc00d94f0216,0xdb00d94f0215,0xd400d14e0214,0xd100d14e0114,0xca00ca4d0113,0xca00ca4d0112,0xc200c24c0112,0xc200c24c0111,0xb900b94b0111,0xb900b94b0110,0xb100b14a010f,0xb100b14a000f,0xb100b14a010e,0xa800a849010d,0x9e009e48000c,0x9e009e48000b,0x94009447000a,0x89008946000a,0x890089460009,0x890089460008,0x7d007d450008,0x7d007d450007,0x700070440006,0x610061430005,0x610061430004,0x4f004f420004,0x4f004f420003,0x380038410002,0x380038410001,0x400001,0x400000,0x3f0000,0x3e0001,0x3d0001,0x3d0002,0x3c0003]
  | 6 => #[0x3b0004,0x3b0005,0x3a0005,0x3a0006,0x390007,0x390008,0x380008,0x380009,0x37000a,0x37000b,0x36000c,0x35000d,0x34000e,0x34000f,0x330010,0x330011,0x320012,0x310013,0x310014,0x300014,0x300015,0x2f0016,0x2f0017,0x2e0017,0x2e0018,0x2e0019,0x2d001a,0x2d001b,0x2c001c,0x2c001d,0x2b001e,0x2b001f,0x2a0020,0x2a0021,0x2a0022,0x290022,0x290023,0x290024,0x290025,0x280025,0x280026,0x280027,0x270028,0x270129,0x27002a,0x27012a,0x27012b,0x27012c,0x27012d,0x26012d,0x26012e,0x26022e,0x26022f,0x260230,0x260231,0x260232,0x260332,0x260333,0x260233,0x270333,0x270334,0x270335,0x270336,0x4d000d270436]
  | 7 => #[0x680015280437,0x720018280438,0x7c001b280439,0x86001e290439,0x8e002129043a,0xa5002e29053a,0xad00312a053a,0xb400332a053b,0xbb00352b053b,0xc100372b053c,0xd200442b063c,0xd900462c063c,0xdf00472c063d,0xe500492d063d,0xf0004b2e063e,0x103005a2f073e,0x108005b30073e,0x10e005c30073f,0x112005d31073f,0x123006b32083f,0x117005e32073f,0x128006c33083f,0x12c006c34083f,0x130006d35083f,0x13f007a36093f,0x143007b37093f,0x147007c38093f,0x14b007c39093f,0x1540089390a3f,0x14f0088390a3e,0x14a007c3a093e,0x15300893a0a3e,0x15700893b0a3e,0x15b008a3c0a3e,0x156008a3c0a3d,0x15a008a3d0a3d,0x16200963d0b3d,0x16600973e0b3d,0x16100973e0b3c,0x16500973f0b3c,0x1690097400b3c,0x1640097400b3b,0x1670097410b3b,0x16e00a3410c3b,0x16d00a3420c3a,0x17000a4430c3a,0x16b00a4430c39,0x16a00a4440c38,0x17000b0440d38,0x16900a4450c37,0x16e00b0450d37,0x16d00b0460d36,0x16800b0460d35,0x16c00b0470d35,0x16700b0470d34,0x16c00bc470e34,0x16a00bc480e33,0x16500bc480e32,0x16000bc480e31,0x16400bc490e31,0x15f00bc490e30,0x15a00bc490e2f,0x16200c84a0f2f,0x15d00c84a0f2e]
  | 8 => #[0x15800c74a0f2d,0x15300c74a0f2c,0x15200c84b0f2b,0x15500d34b102b,0x15000d34b102a,0x14d00c84b0f2a,0x14b00d34b1029,0x14600d24b1028,0x14100d24b1027,0x13c00d24b1026,0x13700d24b1025,0x13a00dc4b1125,0x13500db4b1124,0x13000db4b1123,0x12b00da4b1122,0x12600da4b1121,0x12100d94b1120,0x11c00d84b111f,0x11800de4b121e,0x11400dd4b121d,0x10f00dc4b121c,0x10500d74a121b,0x10000d54a121a,0xfb00d44a1219,0xfc00d84a1319,0xf700d54a1318,0xeb00cb491217,0xed00cf491317,0xe800cc491316,0xe300c9491315,0xde00c7491314,0xd300be481313,0xce00bc481312,0xcf00bd481412,0xca00ba481411,0xbe00b1471410,0xba00ad47140f,0xb500aa47140e,0xad00a346140e,0xa8009f46140d,0xa4009c46140c,0x96009045140b,0x92008c45140a,0x92008d45150a,0x84007f441509,0x7f007b441508,0x7a0078441507,0x6f006c431507,0x6a0068431506,0x660064431505,0x540052421504,0x4f004f421503,0x3d003c411503,0x380038411502,0x380038411601,0xd000d401601,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3d1703,0x3c1704,0x3b1604]
  | 9 => #[0x3b1705,0x3b1706,0x3a1707,0x391707,0x391708,0x381709,0x37170a,0x37180a,0x37180b,0x36180c,0x35180d,0x35180e,0x34180f,0x33180f,0x331810,0x321811,0x311812,0x311912,0x301913,0x301914,0x2f1915,0x2e1916,0x2e1917,0x2d1917,0x2c1918,0x2c1919,0x2b191a,0x2b1a1a,0x2a1a1b,0x2a1a1c,0x291a1c,0x291a1d,0x281a1e,0x271a1f,0x271a20,0x261a20,0x261a21,0x251b21,0x251b22,0x251b23,0x241b23,0x241b24,0x231b24,0x231b25,0x221b25,0x221b26,0x211b27,0x180006211b28,0x201c28,0x340019201c29,0x3d00201f1c2a,0x5900371f1c2b,0x4600261e1c2b,0x60003b1e1c2c,0x4e002c1d1c2c,0x6600401d1c2d,0x6d00441c1c2e,0x73004b1c1d2e,0x85005a1c1d2f,0x79004f1b1d2f,0x8b005e1b1d30,0x8000541a1d30,0x9100621a1d31,0x860058191d31]
  | 10 => #[0x970066191d32,0xa60072191d33,0x9d0069181d33,0xa2006f181e33,0xb1007b181e34,0xa80073171e34,0xb6007e171e35,0xbc0082161e36,0xca008c161e37,0xc20085151e37,0xc7008b151f37,0xd40095151f38,0xcc008e141f38,0xd90098141f39,0xd20092131f39,0xdf009c131f3a,0xeb00a5131f3b,0xe5009f121f3b,0xe900a412203b,0xf600ad12203c,0xef00a811203c,0xfb00b111203d,0xf500ab10203d,0xf900b110213d,0x10500b910213e,0x10c00be11213e,0x11700c611213f,0x11b00cc11223f,0x12100d012223f,0x12600d513223f,0x12a00da13233f,0x13000df14233f,0x13500e315233f,0x12a00dc15233e,0x13300e516243e,0x13800e917243e,0x13e00ee18243e,0x13300e718243d,0x13800eb19243d,0x12e00e419243c,0x13700ed1a253c,0x13300e81a243c,0x13c00f11b253c,0x13200ea1b253b,0x13700ef1c253b,0x13c00f31d253b,0x13200ec1d253a,0x13700f11e253a,0x12d00ea1e2539,0x13200ee1f2539,0x13a00f7202639,0x13100f0202638,0x13600f4212638,0x12c00ed212637,0x13100f2222637,0x12700eb222636,0x12d00ef232636,0x12800ed242635,0x12600ee252734,0x12c00f3262734,0x12200ec262733,0x12700f1272733,0x11e00e9272732,0x11a00e7282731]
  | 11 => #[0x11f00ec292731,0x11600e5292730,0x11200e32a272f,0x11400e62a282f,0x11900eb2b282f,0x10e00e12b272e,0x11500e92c282e,0x10c00e22c282d,0x11200e72d282d,0x10800df2d282c,0x10500dd2e282b,0x10100dc2f282a,0xfe00da302829,0xf400d2302828,0xfc00da312928,0xf300d3312927,0xf000d1322926,0xe600c9322925,0xed00d0332925,0xe400c8332924,0xe100c6342923,0xde00c5352922,0xd500bd352921,0xd400be362a20,0xc900b436291f,0xd200bd372a1f,0xc800b5372a1e,0xbf00ac372a1d,0xbd00ac382a1c,0xbc00ab392a1b,0xb200a3392a1a,0xb100a33a2a19,0xa7009a3a2a18,0x9e00923a2a17,0x9f00933a2b17,0xa8009c3b2b17,0x9e00933b2b16,0x95008a3b2b15,0x95008b3c2b14,0x8b00823c2b13,0x8100793c2b12,0x82007b3d2b11,0x7800723d2b10,0x6e00683d2b0f,0x71006c3e2b0e,0x6700623e2b0d,0x6700633e2c0d,0x5d00593e2c0c,0x51004e3e2c0b,0x4500423e2c0a,0x4e004b3f2c09,0x4200403f2c08,0x3600353f2c07,0x2800273f2c06,0x1400143f2c05,0x3f2c04,0x3f2c03,0x3f2c02,0x3f2d02,0x3f2d01,0x3f2d00,0x3f2d03,0x3f2d04,0x1500143f2d05]
  | 12 => #[0x3e2d06,0x800073e2d07,0xa00093e2e07,0x2800263e2e08,0x3900363e2e09,0x4600443e2e0a,0x2d002a3d2e0a,0x3e003b3d2e0b,0x4d00493d2e0c,0x5900553d2e0d,0x5500513c2e0e,0x62005d3c2e0f,0x5f00593b2e10,0x6c00653b2e11,0x7800703b2e12,0x7800713b2f12,0x7800703a2f13,0x83007b3a2f14,0x83007a392f15,0x8f0084392f16,0x99008e392f17,0x8f0084382f17,0x9a008e382f18,0xa50098382f19,0x9c008f372f19,0xa70099372f1a,0xa8009a362f1b,0xb300a3362f1c,0xac009c35301c,0xb700a635301d,0xc100af35301e,0xb900a834301e,0xc400b134301f,0xc600b3333020,0xd100bc333021,0xc900b5323021,0xd400be323022,0xd700c0313023,0xda00c2303024,0xe500cb303025,0xde00c42f3025,0xea00cf2f3126,0xee00d22e3127,0xec00d02e3027,0xf200d42d3128,0xfc00dd2d3129,0xf600d72c3129,0x10000e02c312a,0xfa00da2b312a,0x10400e22b312b,0xfe00dd2a312b,0x10800e52a312c,0x10d00e829312d,0x11100eb28312e,0x11600ee27312f,0x11200eb26322f,0x11d00f4263230,0x12700fc263231,0x12200f7253231,0x11c00f2243231,0x12600fa243232,0x12b00fe233233,0x12600f9223233,0x1310101223234]
  | 13 => #[0x12b00fc213234,0x1360104213235,0x1310100203235,0x13b0108203236,0x13601031f3236,0x13801061f3336,0x143010e1f3337,0x13b01061e3237,0x13901051d3337,0x143010d1d3338,0x13e01081c3338,0x14901111c3339,0x144010c1b3339,0x14e01141b333a,0x14901101a333a,0x14f011319333b,0x14a010f18333b,0x155011718333c,0x150011317333c,0x153011617343c,0x14b010e16333c,0x14e011216343c,0x159011a16343d,0x154011515343d,0x15a011914343e,0x155011513343e,0x151011112343e,0x15c011912343f,0x15e011c12353f,0x15a011811353f,0x157011511343f,0x155011410353f,0x14a010b10353e,0x14c010e10363e,0x141010510363d,0x146010a11363d,0x13a010111363c,0x13f010612363c,0x13400fc12363b,0x139010113363b,0x12d00f813363a,0x13000fb13373a,0x12900f6143739,0x11d00ec143738,0x12300f2153738,0x11700e8153737,0x11000e3163736,0x10400d9163735,0x10a00de173735,0xfe00d4173734,0x10400da183734,0xf700cf183733,0xf100ca193732,0xe400bf193731,0xed00c81a3831,0xdd00ba1a3730,0xe600c31b3830,0xd900b81b382f,0xd300b31c382e,0xc500a61c382d,0xcc00ae1d382d,0xbe00a11d382c,0xc600a91e382c,0xb7009c1e382b]
  | 14 => #[0xb100961f382a,0xa100881f3829,0xab0091203829,0x9b0083203828,0x94007d213827,0x8d0077223826,0x860072233825,0x730060233824,0x80006c243824,0x6f005c243923,0x670056253922,0x640053253822,0x4e003f253921,0x60004f263921,0x580049273920,0x41002d27391f,0x3e002b28391e,0x49003b29391e,0x3b002929391d,0x37002629391c,0x3700262a391c,0x3400242b391b,0x3000212b391a,0x2c001e2c3919,0x2c001e2d3919,0x28001b2d3918,0x2300182d3917,0x2300182e3917,0x1f00152f3916,0x1a00122f3915,0x1a0012303915,0x15000e303914,0x15000e313914,0x10000b313913,0xa0007323912,0x40003333911,0x333910,0x343910,0x343a0f,0x353a0e,0x35390d,0x363a0d,0x363a0c,0x373a0c,0x373a0b,0x383a0a,0x393a09,0x393a08,0x3a3a08,0x3a3a07,0x3b3a06,0x3b3a05,0x3c3a04,0x3d3a03,0x3d3a02,0x3e3a01,0x3f3a00,0x403a00,0xf000f403a01,0x3a003a413a02,0x400040413a03,0x580057423a04,0x5e005d423a05,0x650064423a06]
  | 15 => #[0x710070433a06,0x770076433a07,0x7e007c433a08,0x880086443a08,0x8e008c443a09,0x950092443a0a,0x950093443b0a,0xa400a1453b0b,0xaa00a7453a0c,0xab00a7453b0c,0xb100ad453b0d,0xbf00bb463b0e,0xc600c1463b0f,0xcc00c7463b10,0xd300cd463b11,0xd900d3473b11,0xe000d9473b12,0xe700df473b13,0xed00e5473b14,0xf400eb473b15,0x10000f6483b16,0x10700fc483b17,0x10e0102483b18,0x1150108483b19,0x11b010e483b1a,0x1220114483b1b,0x1270118493b1b,0x129011a483b1c,0x1350124493b1d,0x13b012a493b1e,0x1420130493b1f,0x1490135493b20,0x150013b493b21,0x1570141493b22,0x15e0146493b23,0x15a0143483b23,0x165014c493b24,0x169014e483b25,0x1700154483b26,0x1770159483b27,0x17e015f483b28,0x1850165483b29,0x1820161473b29,0x18a0168473c2a,0x191016e473c2b,0x190016c473b2b,0x1990173473c2c,0x1a00179473c2d,0x19f0177473b2d,0x19d0176463c2d,0x1a4017b463c2e,0x1ac0181463c2f,0x1a8017e453c2f,0x1b00183453c30,0x1b70189453c31,0x1b40186443c31,0x1bc018b443c32,0x1c0018e433c33,0x1c80193433c34,0x1c50190423c34,0x1cc0196423c35,0x1d10198413c36,0x1d9019d413c37,0x1d6019b403c37]
  | 16 => #[0x1de01a0403c38,0x1da019d3f3c38,0x1df019f3e3c39,0x1e301a23d3c3a,0x1e0019f3c3c3a,0x1e801a43c3c3b,0x1e501a13b3c3b,0x1ea01a43a3c3c,0x1e601a1393c3c,0x1ef01a6393c3d,0x1eb01a3383c3d,0x1e801a1373c3d,0x1f001a6373c3e,0x1ed01a3363c3e,0x1ea01a0353c3e,0x1e7019e343c3e,0x1ef01a3343c3f,0x1ec01a0333c3f,0x1e8019d323c3f,0x1e5019b313c3f,0x1e20198303c3f,0x1de01952f3c3f,0x1db01922e3c3f,0x1d8018f2d3c3f,0x1d4018c2c3c3f,0x1d101892b3c3f,0x1c801832b3c3e,0x1c401802a3c3e,0x1c1017d293c3e,0x1b80176293c3d,0x1b40173283c3d,0x1b00170273c3d,0x1a70169273c3c,0x1a30166263c3c,0x19a015f263c3b,0x196015b253c3b,0x18d0154253c3a,0x183014d253c39,0x17f0149243c39,0x1750142243c38,0x171013e233c38,0x16c013a243c37,0x15d012e233c36,0x1530126233c35,0x149011e233c34,0x13f0115233c33,0x134010d233c32,0x12a0104233c31,0x11f00fb233c30,0x11400f1233c2f,0x10800e8233c2e,0x10300e4243c2d,0xf800da243c2c,0xec00cf243c2b,0xdf00c5243c2a,0xe600cb253c2a,0xda00c0253c29,0xcd00b5253c28,0xc800b1263c27,0xbb00a5263c26,0xac0098263c25,0xa70093273c24,0x980085273c23,0x920081283c22]
  | 17 => #[0x810071283c21,0x7c006c293c20,0x68005a293c1f,0x6200542a3c1e,0x4d003d2a3c1d,0x4900362b3c1c,0x4600312c3c1b,0x42002f2c3c1a,0x3e002c2d3c19,0x3a00292d3c18,0x3600262e3c17,0x3100232f3c16,0x2d00202f3c15,0x28001c303c14,0x230018303c13,0x1c0014313b13,0x1d0015313c12,0x170010323c11,0xb0007323b10,0xa0007333c0f,0xa0007343c0f,0x343b0e,0x343b0d,0x353b0d,0x363b0c,0x363b0b,0x373b0a,0x383b09,0x383b08,0x393b07,0x3a3b07,0x3a3b06,0x3a3b05,0x3b3b05,0x3c3b04,0x3c3b03,0x3d3b02,0x3e3b01,0x3e3b00,0x3f3b00,0x403b00,0xf000f403b01,0x380038413b01,0x3a003a413b02,0x520052423b03,0x580057423b04,0x6b006a433b05,0x770076443b05,0x7c007b443b06,0x8c008a453b07,0x9a0099463b08,0xa0009e463b09,0xad00ab473b0a,0xb300b0473b0b,0xba00b8483b0b,0xc000bd483b0c,0xcd00c9493b0d,0xd300ce493b0e,0xd900d44a3b0e,0xdf00da4a3b0f,0xe400df4b3b0f,0xea00e54b3b10,0xf600ef4c3b11,0xf500ef4c3a11]
  | 18 => #[0x10100fa4d3b12,0x10700ff4d3b13,0x10b01034e3a13,0x11101084e3a14,0x117010d4e3a15,0x11c01124f3a15,0x12201174f3a16,0x126011c503a16,0x12c0121503a17,0x136012a513a18,0x13c012f513a19,0x1460138523a1a,0x1500141533a1b,0x1560146533a1c,0x160014e543a1d,0x1660153543a1e,0x170015c553a1f,0x17a0164563a20,0x1800168563a21,0x1890170573a22,0x1900175573a23,0x1930178583a23,0x199017d583a24,0x1a30185593a25,0x1a90189593a26,0x1b201915a3a27,0x1b801955a3a28,0x1bb01985b3a28,0x1c2019c5b3a29,0x1c1019b5b3929,0x1c801a05b3a2a,0x1cb01a35c3a2a,0x1d001a65c392b,0x1d601aa5c392c,0x1d901ac5d392c,0x1e001b15d392d,0x1e601b55d392e,0x1ef01bb5e392f,0x1ec01b95d392f,0x1f501bf5e3930,0x1fc01c35e3931,0x20501c95f3932,0x20b01cc5f3933,0x21201d05f3934,0x21801d35f3935,0x21f01d75f3936,0x22101d9603936,0x22801dc603937,0x22401d85f3837,0x22501da5f3937,0x22f01df603938,0x22d01dd603838,0x22b01db5f3838,0x23101de5f3839,0x23401e0603839,0x23801e15f383a,0x23e01e45f383b,0x24501e75f383c,0x24301e55e383c,0x24901e85e383d,0x24701e75d383d,0x24e01e95d383e,0x24c01e65d373e,0x24a01e55c373e]
  | 19 => #[0x24801e35b373e,0x24e01e65b373f,0x24c01e45a373f,0x24a01e359373f,0x24701e158373f,0x24501df57373f,0x24301de56373f,0x23f01d955363f,0x23501d454363e,0x23301d253363e,0x23001d052363e,0x22701cb51363d,0x22401c950363d,0x22201c84f363d,0x21b01c44f363c,0x21801c24e363c,0x20f01bc4d363b,0x20d01b94d353b,0x20a01b74c353b,0x20301b44c353a,0x20101b24b353a,0x1f701ab4a3539,0x1f401a9493539,0x1ed01a5493538,0x1ea01a3483538,0x1e3019e483537,0x1e0019c473537,0x1d90198473536,0x1d60195463536,0x1ce0191463535,0x1ca018c453435,0x1cb018e453535,0x1c40189453534,0x1c30187453434,0x1c00184443434,0x1b80180443433,0x1ae0178433432,0x1ab0175423432,0x1a30170423431,0x19c016b423430,0x1980168413430,0x191016341342f,0x186015a40342e,0x17f015540342d,0x179014f3f332d,0x173014b3f342c,0x16a01443f332b,0x16601403e332b,0x15e013a3e332a,0x15601343e3329,0x15201303d3329,0x14a012a3d3328,0x14201243d3327,0x13b011d3d3326,0x13601193c3326,0x12e01123c3325,0x126010c3c3324,0x11e01053c3323,0x11500fe3c3322,0x10f00f83b3222,0x10800f23b3321,0xfe00ea3b3220,0xf600e23b321f,0xed00db3b321e]
  | 20 => #[0xde00cd3a321d,0xd500c53a321c,0xcc00bd3a321b,0xc300b53a321a,0xb900ad3a3219,0xb000a43a3218,0xa6009b3a3217,0x9c00923a3216,0x9b00913a3116,0x9000873a3115,0x85007d3a3114,0x7a00723a3113,0x6d00663a3112,0x7a00733b3112,0x6e00683b3111,0x62005c3b3110,0x54004f3b310f,0x4500403b310e,0x32002e3b310d,0x12000f3b310c,0x3b310b,0x3b300b,0x3c310a,0x3c3009,0x3c3008,0x3d3007,0x3d3006,0x3d3005,0x3d3004,0x3e3003,0x3e3002,0x3e3001,0x3f3001,0x3f2c00,0x402c00,0xf000f402b01,0x1b001a402b02,0x3f003f412b03,0x460045412b04,0x4d004c412b05,0x630061422b06,0x690067422b07,0x7b0079432b08,0x81007f432b09,0x880085432b0a,0x91008e442b0a,0x970094442b0b,0x970093442a0b,0xa500a1452a0c,0xac00a7452a0d,0xb200ac452a0e,0xb900b3462a0e,0xbf00b9462a0f,0xcc00c5472a10,0xd200ca472a11,0xde00d5482a12,0xe400da482a13,0xe900df492913,0xf000e5492a14,0xfb00ef4a2a15,0x10000f34a2916,0x10b00fd4b2917,0x11101014b2918,0x11601064c2918]
  | 21 => #[0x11c010b4c2919,0x12601144d291a,0x12c01184d291b,0x130011c4e291b,0x13601214e291c,0x14001294f291d,0x145012c4f281e,0x149013050281e,0x14f013450281f,0x159013b512820,0x15f013f512821,0x1620143522821,0x1680147522822,0x16c014a532822,0x172014e532823,0x17b0155542824,0x17a0152542724,0x184015b552825,0x18a015f552826,0x18c015f562726,0x1920162562727,0x1950165572727,0x19b0168572728,0x1a4016e582729,0x1ad017359272a,0x1b3017659272b,0x1b601795a272b,0x1bc017b5a272c,0x1bf017d5b272c,0x1c401805b272d,0x1c3017c5b262d,0x1c6017e5c262d,0x1cb01815c262e,0x1ce01835d262e,0x1d401855d262f,0x1d701865e262f,0x1dd01885e2630,0x1df018a5f2630,0x1e5018c5f2631,0x1ed018f602632,0x1ec018a602532,0x1f4018c612533,0x1fa018e612534,0x1fc018f622534,0x2040191632535,0x20c0192642536,0x210018d642437,0x2150194652537,0x21a0195652538,0x218018e652438,0x21b018f662438,0x220018f662439,0x222018f672439,0x228019067243a,0x22a019068243a,0x232019169243b,0x230018969233b,0x235018969233c,0x23701896a233c,0x23d01896a233d,0x23f01896b233d,0x24201816b223e,0x24401826c223e,0x24901826c223f]
  | 22 => #[0x24701796c213f,0x24401736c203f,0x24201716b203f,0x23d01716b203e,0x23a016f6b1f3e,0x238016b6a1f3e,0x233016b6a1f3d,0x2300168691f3d,0x22b0168691f3c,0x2260162681e3c,0x2210162681e3b,0x21f0160671e3b,0x21a0160671e3a,0x2170160661e3a,0x2120160661e39,0x20d0157651d39,0x2060157641d38,0x1fe0157631d37,0x1f60157621d36,0x1f10156621d35,0x1ec014e611c35,0x1e5014d601c34,0x1dd014d5f1c33,0x1d5014d5e1c32,0x1cd014c5d1c31,0x1c301435c1b30,0x1bb01425b1b2f,0x1b501425b1b2e,0x1b201425a1b2e,0x1ad01415a1b2d,0x1aa0140591b2d,0x1a50140591b2c,0x1a2013f581b2c,0x19d013e581b2b,0x1970136571a2b,0x1920135571a2a,0x18a0133561a29,0x1810130551a28,0x179012e541a27,0x173012c541a26,0x170012a531a26,0x16b0129531a25,0x1600120521924,0x15b011e521923,0x157011c511923,0x152011a511922,0x14e0117501922,0x1490115501921,0x14001104f1920,0x13a010e4f191f,0x136010a4e191f,0x13101084e191e,0x12b01014d181e,0x12600fe4d181d,0x12100fc4d181c,0x11700f54c181b,0x10d00ee4b181a,0x10800eb4b1819,0x10300e74a1819,0xfd00e34a1818,0xf300db491817,0xed00d8491816,0xec00d6491716,0xe100cd481715]
  | 23 => #[0xdc00ca481714,0xd100c0471713,0xcb00bc471712,0xbf00b2461711,0xbe00b1461611,0xba00ae461710,0xad00a345170f,0xac00a245160f,0xa7009e45160e,0x9f009644160e,0x9a009144160d,0x94008d44160c,0x85007f43160b,0x80007b43160a,0x7a0076431609,0x6e006a421509,0x690065421508,0x630060421507,0x5d005b421506,0x4e004c411506,0x480047411505,0x420041411504,0x210021401503,0x170017401502,0xd000d401501,0xd000d401401,0x401400,0x3f1400,0x3f1401,0x3f1402,0x3e1403,0x3e1404,0x3e1405,0x3e1306,0x3d1307,0x3d1308,0x3d1309,0x3d130a,0x1900143d130b,0x1600113d120b,0x3c130c,0x1b00153c130d,0x1700103c120d,0x2e00263c120e,0x3e00343c120f,0x4b00403c1210,0x56004a3c1211,0x6100533c1212,0x6b005b3c1213,0x6900593c1113,0x7200603c1114,0x7b00673c1115,0x83006e3c1116,0x8c00743c1117,0x94007a3c1118,0x9c00803c1119,0xac008d3d111a,0xb1008e3d101b,0xb800923d101c,0xbf00973d101d,0xc6009b3d101e,0xcc009e3d101f,0xd300a43e101f,0xd700a23e0f20]
  | 24 => #[0xda00a73e1020,0xe000aa3e1021,0xe400a73e0f22,0xf000ae3f0f23,0xf600b03f0f24,0xfc00b23f0f25,0x10800b7400f26,0x10400af400e26,0x10a00b0400e27,0x11500b3410e28,0x11a00b4410e29,0x12400b6420e2a,0x12a00b7420e2b,0x13300b9430e2c,0x13400ae430d2d,0x13900af440d2d,0x13e00af440d2e,0x14200af450d2e,0x14700af450d2f,0x14c00af450d30,0x14b00a4460c30,0x15400b0460d31,0x15800b0470d31,0x15800a4470c32,0x16000a4480c33,0x16800a8490c34,0x16d00a8490c35,0x17000b14a0c35,0x16a00b14a0b35,0x16f00b14a0b36,0x17200b94b0b36,0x17500c24c0b36,0x17900c24c0b37,0x18000ca4d0b38,0x18700d14e0b39,0x18300d94f0a39,0x18700d94f0a3a,0x18a00e0500a3a,0x18d00e0500a3b,0x19000e7510a3b,0x18a00ed52093b,0x19300ed520a3b,0x19600ed520a3c,0x19000f453093c,0x19500fa54093d,0x198010055093d,0x18f010656083d,0x192010656083e,0x194010c57083e,0x196011258083e,0x18b011859073e,0x19b011859083f,0x18f011d5a073f,0x19101235b073f,0x19201285c073f,0x18101285c063f,0x182012d5d063f,0x18401325e063f,0x18501385f063f,0x16e01385f053f,0x16e013d60053e,0x14f014161043e,0x14f014161043d,0x14f014161043c]
  | 25 => #[0x14f014662043c,0x146014662033b,0x146014662033a,0x1460146620239,0x1460146620339,0x1460146620238,0x1460146620237,0x1460146620236,0x1460146620135,0x1410141610135,0x1410141610134,0x1410141610133,0x1410141610032,0x13d013d600132,0x13d013d600031,0x13d013d600030,0x13801385f002f,0x13801385f002e,0x13201325e002d,0x13201325e002c,0x12d012d5d002b,0x12d012d5d002a,0x12801285c0029,0x12301235b0028,0x12301235b0027,0x11d011d5a0026,0x11d011d5a0025,0x1180118590025,0x1180118590024,0x1120112580023,0x1120112580022,0x10c010c570021,0x1060106560020,0x106010656001f,0x100010055001e,0xfa00fa54001d,0xf400f453001c,0xf400f453001b,0xed00ed52001a,0xed00ed520019,0xe700e7510019,0xe700e7510018,0xe000e0500018,0xe000e0500017,0xe000e0500016,0xd900d94f0016,0xd900d94f0015,0xd100d14e0014,0xca00ca4d0013,0xca00ca4d0012,0xc200c24c0012,0xc200c24c0011,0xb900b94b0011,0xb900b94b0010,0xb100b14a000e,0xa800a849000d,0x3e0101,0x3d0101,0x3c0103,0x3b0104,0x3b0105,0x3a0105,0x3a0106,0x390107]
  | 26 => #[0x390108,0x380208,0x380209,0x37020a,0x37020b,0x36020c,0x35020d,0x34030e,0x34030f,0x330210,0x330310,0x330311,0x320312,0x310313,0x310314,0x300314,0x300315,0x300415,0x2f0416,0x2f0417,0x2e0417,0x2e0418,0x2e0419,0x2d041a,0x2d041b,0x2c041c,0x2c051d,0x2b051e,0x2b051f,0x2a0520,0x2a0521,0x2a0622,0x290622,0x290623,0x290624,0x290625,0x280625,0x280626,0x280627,0x270628,0x270728,0x270729,0x27072a,0x27072b,0x27072c,0x1d000427082d,0x26082d,0x26072e,0x1a000326082e,0x3b000e26082f,0x4f0017260830,0x5f001f260831,0x7d0032260932,0x890038260933,0x93003e270933,0x9d0043270934,0xa70047270935,0xb20052270a35,0xbb0056270a36,0xb0004b270936,0xcb005e280a37,0xd30061280a38,0xdb0064280a39,0xeb0072290b39]
  | 27 => #[0xf20074290b3a,0xf800772a0b3a,0x100007a2a0b3b,0x105007c2b0b3b,0x10c007e2b0b3c,0x11400892b0c3c,0x11a008b2c0c3c,0x120008d2c0c3d,0x125008f2d0c3d,0x138009d2e0d3e,0x13000922e0c3e,0x13d009f2f0d3e,0x14100a1300d3e,0x14700a2300d3f,0x14c00a3310d3f,0x15300ae310e3f,0x15700af320e3f,0x15b00b1330e3f,0x15f00b2340e3f,0x16300b3350e3f,0x16d00bf360f3f,0x17100c0370f3f,0x17500c1380f3f,0x17900c2390f3f,0x17f00cc39103f,0x17900cc39103e,0x17700c23a0f3e,0x17d00cd3a103e,0x18000ce3b103e,0x18400ce3c103e,0x17f00ce3c103d,0x18200cf3d103d,0x18800d93d113d,0x18b00da3e113d,0x18600d93e113c,0x18900da3f113c,0x18d00db40113c,0x18700db40113b,0x18b00db41113b,0x18f00e541123b,0x18d00e642123a,0x19000e643123a,0x18b00e6431239,0x18800e6441238,0x18c00f0441338,0x18600e7451237,0x18a00f0451337,0x18800f1461336,0x18200f0461335,0x18600f1471335,0x18000f1471334,0x18400fa471434,0x18200fa481433,0x17c00fa481432,0x17700f9481431,0x17a00fa491431,0x17500fa491430,0x16f00f949142f,0x17501034a152f,0x17001024a152e,0x16a01014a152d,0x16501004a152c,0x16301014b152b,0x15e01004b152a]
  | 28 => #[0x15b01064b1629,0x15501054b1628,0x15001034b1627,0x14a01024b1626,0x14501004b1625,0x14701064b1725,0x14101044b1724,0x13a00fd4b1623,0x13c01024b1723,0x13601004b1722,0x13100fd4b1721,0x12b00fb4b1720,0x12600f94b171f,0x12200fa4b181e,0x11d00f74b181d,0x11700f44b181c,0x10d00ed4a181b,0x10800ea4a181a,0xf400dd491917,0xee00da491916,0xe900d6491915,0xe400d2491914,0xd900c9481913,0xd300c5481912,0xce00c1481911,0xc200b7471910,0xbd00b347190f,0xbe00b4471a0f,0xb800b0471a0e,0xb100a9461a0e,0xac00a5461a0d,0xa700a0461a0c,0x990094451a0b,0x940090451a0a,0x860082441a09,0x81007e441a08,0x7c0079441a07,0x71006f431b07,0x6c006a431b06,0x670066431b05,0x540054421b04,0x50004f421b03,0x3e003d411b03,0x380038411b02,0x380038411b01,0xe000d401b01,0x401b00,0x3f1b00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3d1c03,0x3c1c04,0x3b1c04,0x3b1c05,0x3b1c06,0x3a1c07,0x391c07,0x391d08,0x381d09,0x371d0a,0x371d0b,0x361d0c]
  | 29 => #[0x351d0d,0x351d0e,0x341d0f,0x331d0f,0x331e10,0x321e11,0x311e12,0x301e13,0x301e14,0x2f1e15,0x2e1e16,0x2e1e17,0x2d1e17,0x2d1f17,0x2c1f18,0x2c1f19,0x2b1f1a,0x2a1f1b,0x2a1f1c,0x291f1c,0x291f1d,0x281f1e,0x271f1f,0x27201f,0x272020,0x262020,0x262021,0x252021,0x252022,0x252023,0x242023,0x242024,0x232024,0x232025,0x222025,0x2b0016222126,0x36001e212127,0x540038212128,0x400026202128,0x5b003d202129,0x6200431f212a,0x7700541f212b,0x6900481e212b,0x7d00591e212c,0x7500521d222c,0x8800621d222d,0x8e00661c222e,0x9e00741c222f,0x94006b1b222f,0xa400781b2230,0x9a006f1a2230,0xa9007c1a2231,0xa00073192231,0xa40078192331,0xb30085192332,0xc20090192333,0xb90089182333,0xc70094182334,0xbf008d172334,0xcd0098172335,0xd3009b162336,0xd700a0162436,0xe400aa162437,0xdd00a4152437]
  | 30 => #[0xe900ae152438,0xe200a8142438,0xef00b1142439,0xe800ab132439,0xf500b513243a,0xf900ba13253a,0x10500c313253b,0xfb00b912243b,0xff00bd12253b,0x10b00c612253c,0x10500c111253c,0x11000ca11253d,0x10a00c410253d,0x10e00c910263d,0x11a00d210263e,0x12000d711263e,0x12b00df11263f,0x12f00e311273f,0x13400e812273f,0x13900ec13273f,0x13d00f113283f,0x13e00f114273f,0x14200f514283f,0x14700f915283f,0x13c00f215283e,0x14100f616283e,0x14900ff17293e,0x14e010318293e,0x14400fc18293d,0x149010019293d,0x13e00f919293c,0x14300fd1a293c,0x14801011b293c,0x14100fe1b2a3b,0x14601021c2a3b,0x14300ff1c293b,0x14b01071d2a3b,0x14100ff1d2a3a,0x14601041e2a3a,0x13c00fc1e2a39,0x14101011f2a39,0x1460105202a39,0x13c00fe202a38,0x1410103212a38,0x13700fb212a37,0x13a00ff212b37,0x13e0103222b37,0x13500fc222b36,0x13a0100232b36,0x13500fe242b35,0x13000fb252b34,0x1350100262b34,0x12c00f8262b33,0x13100fd272b33,0x12700f6272b32,0x12300f3282b31,0x12500f6282c31,0x12a00fb292c31,0x12100f4292c30,0x11c00f12a2c2f,0x12200f62b2c2f,0x11800ef2b2c2e,0x11e00f42c2c2e,0x11400ec2c2c2d]
  | 31 => #[0x11a00f12d2c2d,0x11000ea2d2c2c,0x10d00e82e2c2b,0x10900e52f2c2a,0x10b00e82f2d2a,0x10700e5302d29,0xfd00de302d28,0x10300e3312d28,0xfa00dc312d27,0xf700da322d26,0xed00d2322d25,0xf300d8332d25,0xea00d0332d24,0xe700ce342d23,0xe400cc352d22,0xdb00c4352d21,0xdc00c6352e21,0xd900c5362e20,0xd000bc362e1f,0xd700c3372e1f,0xce00bb372e1e,0xc400b3372e1d,0xc200b2382e1c,0xc000b1392e1b,0xb700a8392e1a,0xb500a83a2e19,0xac009f3a2e18,0xa200963a2e17,0xa300983a2f17,0xac00a03b2f17,0xa200983b2f16,0x98008f3b2f15,0x98008f3c2f14,0x8e00863c2f13,0x84007d3c2f12,0x85007f3d2f11,0x7b00753d2f10,0x71006b3d2f0f,0x73006f3e2f0e,0x6900653e2f0d,0x6a00663e300d,0x5f005b3e300c,0x5400513e300b,0x4700453e300a,0x4f004d3f3009,0x4400423f3008,0x3800363f3007,0x2a00293f3006,0x1700163f3005,0x3f3004,0x3f3003,0x3f3002,0x3f3101,0x3f3100,0x3f3102,0x3f3103,0x3f3104,0x1700163f3105,0x3e3106,0xf000e3e3107,0x2a00283e3108,0x3a00383e3109,0x4800453e310a,0x30002e3d320a]
  | 32 => #[0x41003e3d320b,0x4f004c3d320c,0x5c00583d320d,0x5800543c320e,0x6500603c320f,0x63005d3b3210,0x6f00693b3211,0x7b00743b3212,0x7b00733a3213,0x86007e3a3214,0x86007d393215,0x87007e393315,0x930089393316,0x9c0092393217,0x940089383317,0x9f0093383318,0xa9009d383319,0xa00094373319,0xab009e37331a,0xad009f36331b,0xb800a936331c,0xb000a135331c,0xba00aa35331d,0xc500b435331e,0xbd00ac34331e,0xc800b634331f,0xca00b7333320,0xd500c1333321,0xce00ba323321,0xd900c4323422,0xdb00c5313323,0xdd00c7313423,0xe000c9303424,0xeb00d2303425,0xe400cc2f3425,0xef00d52f3426,0xf300d82e3427,0xf700da2d3428,0x10100e32d3429,0xfb00dd2c3429,0x10500e62c342a,0xff00e02b342a,0x10900e92b342b,0x10300e32a342b,0x10e00ec2a342c,0x11000ee2a352c,0x11400f129352d,0x11200ef29342d,0x11900f428352e,0x11e00f827352f,0x11800f226352f,0x12200fb263530,0x12d0103263531,0x12700fe253531,0x12200f9243531,0x12c0102243532,0x1320105233533,0x12c0100223533,0x1370109223534,0x1320104213534,0x13c010c213535,0x1370108203535,0x1410110203536,0x13f010e1f3636]
  | 33 => #[0x14901161f3637,0x14401121e3637,0x13f010d1d3637,0x14a01151d3638,0x14501111c3638,0x14f01191c3639,0x14b01151b3639,0x155011d1b363a,0x15001181a363a,0x156011c19363b,0x152011818363b,0x15c012018363c,0x158011c17363c,0x153011816363c,0x155011b16373c,0x160012316373d,0x15b011f15373d,0x162012314373e,0x15d011f13373e,0x158011a12373e,0x163012312373f,0x15f011e11373f,0x15a011a10373f,0x15d011d10383f,0x151011510383e,0x146010b10383d,0x14b011011383d,0x142010a11393c,0x13f010711383c,0x147010e12393c,0x13b010512393b,0x140010a13393b,0x134010113393a,0x12e00fc143939,0x12200f2143938,0x12800f7153938,0x11c00ed153937,0x11500e9163936,0x10900de163935,0x10f00e4173935,0x10200d9173934,0x10800df183934,0xfc00d4183933,0xfe00d7183a33,0xf800d2193a32,0xf500d0193932,0xea00c7193a31,0xf100cd1a3a31,0xe400c21a3a30,0xeb00c81b3a30,0xdd00bd1b3a2f,0xd700b81c3a2e,0xc900ab1c3a2d,0xd100b21d3a2d,0xc200a61d3a2c,0xca00ad1e3a2c,0xbc00a11e3a2b,0xb5009b1f3a2a,0xa6008d1f3a29,0xaf0096203a29,0x9f0088203a28,0x980082213a27,0x92007c223a26,0x8b0077233a25]
  | 34 => #[0x780065233a24,0x840071243a24,0x71005f243a23,0x6a0059253a22,0x520042253a21,0x620052263a21,0x5b004c273a20,0x470032273a1f,0x4a0034283b1e,0x4f0041293b1e,0x41002d293a1d,0x430030293b1c,0x4300302a3b1c,0x40002d2b3b1b,0x3c002a2b3b1a,0x3800282c3b19,0x3800282d3b19,0x3400252d3b18,0x3000222d3b17,0x3000222e3b17,0x2b001e2f3b16,0x27001b2f3b15,0x27001b303b15,0x220018303b14,0x220018313b14,0x170010323b12,0x11000c333b11,0xb0007333b10,0xb0007343b10,0x40003343b0f,0x353b0e,0x363b0d,0x373b0c,0x373b0b,0x383b0a,0x393b09,0x393b08,0x3a3b08,0x3b3b06,0x3d3b03,0x3a003a413c02,0x400040413c03,0x5e005e423c05,0x650064423c06,0x710070433b06,0x780076433c07,0x7e007d433c08,0x880087443c08,0x8f008d443c09,0x950093443c0a,0xa400a1453c0b,0xab00a8453c0c,0xb200ae453c0d,0xbf00bb463c0e,0xc600c1463c0f,0xcd00c7463c10,0xd300cd463c11,0xda00d3473c11,0xe000d9473c12,0xe700e0473c13,0xee00e6473c14,0xf500ec473c15,0x10100f7483c16,0x10700fd483c17]
  | 35 => #[0x10e0103483c18,0x1150109483c19,0x11c010f483c1a,0x1230115483c1b,0x1280119493c1b,0x12a011b483c1c,0x1350125493c1d,0x13c012b493c1e,0x1430131493c1f,0x14a0136493c20,0x151013c493c21,0x1580142493c22,0x15f0148493c23,0x15b0144483c23,0x166014d493c24,0x16a014f483c25,0x1710155483c26,0x178015b483c27,0x17f0160483c28,0x1860166483c29,0x1830163473c29,0x1510124233b35,0x147011c233b34,0x13d0113233b33,0x132010b233b32,0x1280102233b31,0x11d00f9233b30,0x11200ef233b2f,0x10700e6233b2e,0x10100e2243b2d,0xf600d8243b2c,0xea00cd243b2b,0xde00c3243b2a,0xe500c9253b2a,0xd800be253b29,0xcc00b3253b28,0xc600af263b27,0xb900a3263b26,0xab0096263b25,0xa50091273b24,0x960083273b23,0x90007f283b22,0x7f006f283b21,0x7a006a293b20,0x660058293b1f,0x6000522a3b1e,0x47003a2a3b1d,0x4300332b3b1c,0x40002d2c3b1b,0x3c002a2c3b1a,0x2e00202d3a18,0x25001a2f3a16,0x2000172f3a15,0x1b0013303a14,0x16000f303a13,0x16000f313a13,0x11000b313a12,0xb0007323a11,0x40003323a10,0x333a0f,0x343a0e,0x343a0d,0x353a0d,0x363a0b]
  | 36 => #[0x373a0a,0x383a09,0x383a08,0x393a07,0x3a3a06,0x3a3a05,0x3c3a03,0x3e3a00,0x380038413901,0x520052423a03,0x520052423903,0x580057423904,0x6b006a433905,0x770076443905,0x7c007b443906,0x8b008a453907,0x9a0098463908,0x9f009d463909,0xad00ab47390a,0xb300b047390b,0xba00b748390b,0xc000bc48390c,0xcc00c849390d,0xd200cd49390e,0xd800d44a390e,0xde00d94a390f,0xe400df4b390f,0xea00e44b3910,0xf500ee4c3911,0x10000f94d3912,0x10600fe4d3913,0x10b01034e3913,0x11101084e3914,0x117010d4e3915,0x11b01114f3915,0x12101174f3916,0x125011a503816,0x12c0120503917,0x1360129513918,0x13b012d513819,0x145013652381a,0x14f013f53381b,0x155014453381c,0x15f014c54381d,0x165015154381e,0x16f015a55381f,0x1780162563820,0x17e0166563821,0x188016e573822,0x18e0173573823,0x1910176583823,0x198017a583824,0x1a10182593825,0x1a70186593826,0x1b0018e5a3827,0x1af018c5a3727,0x1b701925a3828,0x1ba01955b3828,0x1bf01975b3729,0x1c5019c5b372a,0x1c8019e5c372a,0x1ce01a25c372b,0x1d401a65c372c,0x1d701a95d372c]
  | 37 => #[0x1de01ad5d372d,0x1e401b15d372e,0x1ed01b75e372f,0x1ea01b55d372f,0x1f301bb5e3730,0x1fa01be5e3731,0x20301c45f3732,0x20901c85f3733,0x20f01cb5f3734,0x20e01c95f3634,0x21501cc5f3635,0x21b01cf5f3636,0x21d01d1603636,0x22401d4603637,0x22101d25f3637,0x22a01d7603638,0x22801d55f3638,0x22e01d85f3639,0x23101da603639,0x23501db5f363a,0x23b01de5f363b,0x23a01db5f353b,0x24001dd5f353c,0x23e01dc5e353c,0x24501de5e353d,0x24201dd5d353d,0x24901df5d353e,0x24701de5c353e,0x24401dc5b353e,0x24901db5b343f,0x24b01df5b353f,0x24701da5a343f,0x24401d859343f,0x24201d658343f,0x24001d557343f,0x23d01d356343f,0x23901ce55333f,0x23b01d255343f,0x23001ca54333e,0x22e01c853333e,0x22b01c652333e,0x22201c251333d,0x21f01c050333d,0x21d01be4f333d,0x21601bb4f333c,0x21101b64e323c,0x21301b94e333c,0x20801b04d323b,0x20501ae4c323b,0x1fe01ab4c323a,0x1fc01a94b323a,0x1f201a34a3239,0x1ef01a1493239,0x1e8019d493238,0x1e5019a483238,0x1de0196483237,0x1db0194473237,0x1d2018d473136,0x1cf018b463136,0x1c80186463135,0x1c50184453135,0x1be017f453134,0x1bb017d443134,0x1b40178443133]
  | 38 => #[0x1a90171433132,0x1a6016e423132,0x19f0169423131,0x1980164423130,0x193015f413030,0x1940161413130,0x18d015c41312f,0x18b015a41302f,0x181015240302e,0x179014d40302d,0x17501493f302d,0x16e01433f302c,0x166013e3f302b,0x162013a3e302b,0x15a01343e302a,0x153012f3e3029,0x14e012a3d3029,0x14601253d3028,0x13f011f3d3027,0x13601173d2f26,0x13101123c2f26,0x129010c3c2f25,0x12101053c2f24,0x11900ff3c2f23,0x11100f83c2f22,0x10b00f33b2f22,0x10300ec3b2f21,0xfb00e53b2f20,0xf300de3b2f1f,0xea00d73b2f1e,0xda00c83a2e1d,0xd100c03a2e1c,0xc800b83a2e1b,0xbf00b03a2e1a,0x98008d3a2e16,0x8d00843a2e15,0x8200793a2e14,0x77006f3a2e13,0x76006e3a2d13,0x6900623a2d12,0x77006f3b2d12,0x6b00643b2d11,0x5e00583b2d10,0x51004b3b2d0f,0x41003c3b2d0e,0x2c00283b2d0d,0x3b2d0c,0x3b2d0b,0x3c2d0a,0x3c2d09,0x3c2c08,0x3d2c07,0x3d2c06,0x3d2c05,0x3d2c04,0x3e2c03,0x3e2c02,0x3e2c01,0x3f2c01,0x3a0039412f02,0x5d005c422f05,0x760074432f07,0x860084442f08,0x8c008a442f09]
  | 39 => #[0x9b0098452f0a,0xa1009e452f0b,0xa1009d452e0b,0xae00aa462e0c,0xb400b0462e0d,0xc100bc472e0e,0xc700c1472e0f,0xd400cd482e10,0xda00d2482e11,0xe600dd492e12,0xf100e84a2e13,0xf700ed4a2e14,0x10200f74b2e15,0x10800fc4b2e16,0x10d01004c2d16,0x11301054c2d17,0x11d010e4d2d18,0x12301134d2d19,0x12801184e2d19,0x12e011c4e2d1a,0x13801254f2d1b,0x142012d502d1c,0x1480132502d1d,0x152013a512d1e,0x15b0142522d1f,0x1610146522d20,0x1640149532c20,0x16a014d532c21,0x16e0150542c21,0x1730154542c22,0x17d015b552c23,0x183015f552c24,0x1860162562c24,0x18f0169572c25,0x195016d572c26,0x1990170582c26,0x19e0173582c27,0x1a7017a592c28,0x1ad017d592c29,0x1af017d5a2b29,0x1b801835b2b2a,0x1be01865b2b2b,0x1c7018c5c2b2c,0x1d001915d2b2d,0x1d201935e2b2d,0x1d801965e2b2e,0x1e1019b5f2b2f,0x1e7019d5f2b30,0x1ea019f602b30,0x1e8019b602a30,0x1f1019f612a31,0x1f601a2612a32,0x1f901a3622a32,0x1ff01a5622a33,0x20701a8632a34,0x21001ab642a35,0x20e01a7642935,0x21801ae652a36,0x21601a9652936,0x21e01ac662937,0x22701ae672938,0x22f01b0682939,0x23501ab69283a,0x25101a06b263f]
  | 40 => #[0x24c01996a253f,0x24701996a253e,0x245019869253e,0x242019169243e,0x23b019168243d,0x238019067243d,0x233019067243c,0x231019066243c,0x22b019066243b,0x229018866233b,0x226018865233b,0x221018865233a,0x21f018764233a,0x2170186632339,0x20f0185622338,0x20c017e622238,0x204017d612237,0x202017d602237,0x1fc017c602236,0x1f4017b5f2235,0x1f2017a5e2235,0x1ec01795e2234,0x1e701725d2134,0x1e201715d2133,0x1d9016f5c2132,0x1d1016d5b2131,0x1ce016b5a2131,0x1c9016a5a2130,0x1c60168592130,0x1c0016759212f,0x1be016259202f,0x1b6015f58202e,0x1ad015b57202d,0x1a8015a57202c,0x1a5015856202c,0x19c015455202b,0x196015155202a,0x193014f54202a,0x18d014d542029,0x18c0149541f29,0x1830144531f28,0x17a013f521f27,0x174013d521f26,0x171013a511f26,0x1670134501f25,0x1620132501f24,0x158012c4f1f23,0x15101264f1e22,0x14d01224e1e22,0x148011f4e1e21,0x13e01184d1e20,0x13801154d1e1f,0x13401114c1e1f,0x12e010e4c1e1e,0x12a010a4b1e1e,0x12401064b1e1d,0x11f01034b1e1c,0x11400fa4a1e1b,0x11300f94a1d1b,0x10e00f54a1d1a,0x10900f0491d1a,0x10300ec491d19,0xf800e3481d18,0xf200df481d17]
  | 41 => #[0xe700d5471d16,0xe100d1471d15,0xd500c7461d14,0xcf00c1461c13,0xc200b6451c12,0xbc00b1451c11,0xaf00a5441c10,0xa900a0441c0f,0x9b0093431c0e,0x95008e431c0d,0x8e0089431c0c,0x7e0079421b0b,0x770073421b0a,0x570055411b07,0x2c002b401b04,0x3f1a03,0x3f1903,0x3e1907,0xf000c3e1908,0x2700243e1909,0x3600323e190a,0x43003e3e190b,0x42003d3e180b,0x4d00473e180c,0x5700513e180d,0x44003e3d180d,0x6100593e180e,0x6a00623e180f,0x7300693e1810,0x7c00713e1811,0x8400783e1812,0x8c007f3e1813,0x8b007d3e1713,0x9300843e1714,0x9b008a3e1715,0xa200903e1716,0xaa00963e1717,0xb1009c3e1718,0xb800a13f1618,0xc000a93f1719,0xc700ae3f171a,0xc600ab3f161a,0xcd00b03f161b,0xd400b53f161c,0xe100bf40161d,0xe800c440161e,0xee00c840161f,0xf800cc411520,0xfe00d0411521,0x10400d3411522,0x11000da421523,0x11600dd421524,0x12000e3431525,0x12600e6431526,0x12400e1431426,0x12e00e6441427,0x13400e8441428,0x13e00ec451429,0x14400ed45142a,0x14e00f146142b,0x15300f246142c,0x15700f447142c,0x15a00ed47132d,0x16300ef48132e]
  | 42 => #[0x16c00f049132f,0x17100f1491330,0x17200e84a1230,0x17a00f24a1331,0x17f00e94b1232,0x18800e94c1233,0x19000e94d1234,0x19500e94d1235,0x19800e94e1235,0x19500df4e1135,0x19d00df4f1136,0x1a000e0501136,0x1a400e0501137,0x1ac00e7511138,0x1af00ed521138,0x1b400ed521139,0x1b200f4531039,0x1b900fa54103a,0x1c0010055103b,0x1be0106560f3b,0x1c3010656103b,0x1ca010c57103c,0x1c4010c570f3c,0x1c70112580f3c,0x1cb0112580f3d,0x1ce0118590f3d,0x1d0011d5a0f3d,0x1ca011d5a0e3d,0x1d001235b0e3e,0x1d301285c0e3e,0x1d5012d5d0e3e,0x1d9012d5d0e3f,0x1db01325e0e3f,0x1d401325e0d3f,0x1d601385f0d3f,0x1d8013d600d3f,0x1d1013d600c3f,0x1d30141610c3f,0x1d50146620c3f,0x1ce014b630b3f,0x1cc014b630b3e,0x1ce0150640b3e,0x1cb0150640b3d,0x1c20150640a3d,0x1c00150640a3c,0x1b3015064093b,0x1bf0154650a3b,0x1bd0150640a3b,0x1b3015465093a,0x1b1015064093a,0x1af0150640939,0x1ad0150640938,0x1a20150640838,0x1a00150640837,0x19e0150640836,0x19c014b630836,0x18f014b630735,0x19a014b630835,0x18d014b630734,0x1890146620733,0x1870146620732,0x1820141610731,0x1770141610631,0x1750141610630]
  | 43 => #[0x171013d60062f,0x16f013d60062e,0x16b01385f062d,0x16401325e062b,0x15801325e052b,0x152012d5d0529,0x14e01285c0528,0x13b01235b0426,0x117010c570320,0xd500d14e0215,0xa800a849010e,0x94009447000b,0x700070440007,0x3d0003,0x3c0004,0x3a0007,0x38000a,0x37000c,0x36000d,0x35000e,0x340010,0x330012,0x320013,0x320014,0x310015,0x310016,0x300017,0x300018,0x2f0019,0x2f001a,0x2e001a,0x2e001b,0x2e001c,0x2d001c,0x2d001d,0x2d001e,0x2c001f,0x2c0020,0x2c0021,0x2c0022,0x2b0022,0x2b0023,0x2b0024,0x2b0025,0x2a0026,0x2a0027,0x2a0028,0x2a0129,0x2a002a,0x2a012a,0x2a012b,0x2a012c,0x2a012d,0x2a012e,0x2a022e,0x2a022f,0x2a0230,0x2a0231,0x2a0232,0x2a0332,0x2300022a0333,0x2a0233,0x4c000b2b0334,0x57000e2b0335]
  | 44 => #[0x6200112b0336,0x8a00222c0436,0x9200242c0437,0x9900262c0438,0xa100282d0438,0xa8002a2d0439,0xae002b2d043a,0xb5002d2e043a,0xc9003b2e053a,0xcf003c2e053b,0xd5003d2f053b,0xda003e2f053c,0xe0004030053c,0xf0004d30063c,0xf5004e31063c,0xfa004f31063d,0xff005032063d,0x104005133063d,0x109005133063e,0x10e005234063e,0x11b005f34073e,0x120006035073e,0x129006136073f,0x12d006137073f,0x139006e37083f,0x131006238073f,0x13d006f38083f,0x141006f39083f,0x14500703a083f,0x14800703b083f,0x153007d3b093f,0x157007d3c093f,0x15a007d3d093f,0x15e007e3e093f,0x167008a3e0a3f,0x166008a3f0a3e,0x15d007e3f093e,0x16a008b400a3e,0x16d008b410a3e,0x169008b410a3d,0x16c008b420a3d,0x1740097420b3d,0x1770097430b3d,0x1720097430b3c,0x1760097440b3c,0x1790097450b3c,0x1740097450b3b,0x1770097460b3b,0x17e00a4460c3b,0x17d00a4470c3a,0x17c00a4480c39,0x17a00a8490c38,0x18000b0490d38,0x17600a8490c37,0x17f00b14a0d37,0x17a00b14a0d36,0x17900b94b0d35,0x17400b94b0d34,0x17900bc4b0e34,0x17c00c24c0e34,0x17800c24c0e33,0x17300c24c0e32,0x16e00c24c0e31,0x17200ca4d0e31]
  | 45 => #[0x16d00ca4d0e30,0x16800ca4d0e2f,0x16c00ca4d0f2f,0x16800ca4d0f2e,0x16600d14e0f2d,0x16200d14e0f2c,0x15d00d14e0f2b,0x16000d34e102b,0x15b00d34e102a,0x15800d14e0f2a,0x15600d34e1029,0x15200d34e1028,0x14d00d34e1027,0x14800d34e1026,0x14300d34e1025,0x14600de4e1125,0x14100de4e1124,0x13c00de4e1123,0x13700de4e1122,0x12e00dd4d1121,0x12900dc4d1120,0x12500dc4d111f,0x12200e34d121e,0x11d00e24d121d,0x11300df4c121c,0x10e00de4c121b,0x10a00dc4c121a,0x10500db4c1219,0x10600df4c1319,0xfc00da4b1318,0xf600d44b1217,0xf800d84b1317,0xf300d54b1316,0xe800ce4a1315,0xe400cc4a1314,0xd900c4491313,0xd400c1491312,0xd500c3491412,0xd000c0491411,0xc500b7481410,0xc000b448140f,0xb000a647140d,0xab00a347140c,0x9f009846140b,0x8d0089451509,0x3c1703,0x3a1706,0x381708,0x36180b,0x34180e,0x10200b612203d,0x10600bb12213d,0x11100c312213e,0x11700c813213e,0x12200d013213f,0x12c00da14223f,0x13100de15223f,0x13600e216223f,0x13a00e716233f,0x13f00ec17233f,0x14400f018233f,0x13f00ed19233e,0x14300f219243e,0x14700f61a243e]
  | 46 => #[0x14c00fa1b243e,0x14200f41b243d,0x14700f81c243d,0x14c00fc1d243d,0x14200f51d243c,0x14600fa1d253c,0x14b00fe1e253c,0x14700fa1e243c,0x14f01021f253c,0x14600fc1f253b,0x14b010020253b,0x14f010421253b,0x14600fd21253a,0x14b010222253a,0x14100fb222539,0x14600ff232539,0x1490103232639,0x1450101242638,0x14000ff252637,0x1450103262637,0x13c00fd262636,0x1410101272636,0x13d00ff282635,0x13600fc282734,0x13b0100292734,0x13700fe2a2733,0x13c01032b2733,0x13300fc2b2732,0x12a00f62b2731,0x12f00fa2c2731,0x12b00f92d2730,0x12700f72e272f,0x12900fa2e282f,0x12400f52f272e,0x12600f82f282e,0x12200f630282d,0x11900ef30282c,0x11f00f431282c,0x11600ed31282b,0x11b00f232282b,0x11200ec32282a,0x10f00ea332829,0x10c00e9342828,0x10e00eb342928,0x10500e4342927,0x10200e3352926,0xf900db352925,0xff00e1362925,0xf700da362924,0xfd00e0372924,0xf400d9372923,0xeb00d2372922,0xe900d1382921,0xe200cb382a20,0xe800d1392a20,0xde00c939291f,0xe000ca392a1f,0xde00c93a2a1e,0xd500c23a2a1d,0xcc00bb3a2a1c,0xd300c23b2a1c,0xcb00ba3b2a1b,0xc200b33b2a1a,0xca00ba3c2a1a]
  | 47 => #[0xc100b33c2a19,0xb800ab3c2a18,0xb000a33c2a17,0xb100a43c2b17,0xb900ac3d2b17,0xb000a53d2b16,0xa7009d3d2b15,0x9e00953d2b14,0x9f00963e2b13,0x96008e3e2b12,0x8d00863e2b11,0x84007e3e2b10,0x8600803f2b0f,0x7d00783f2b0e,0x7400703f2b0d,0x7500703f2c0d,0x6c00683f2c0c,0x62005f3f2c0b,0x5800553f2c0a,0x560054402c08,0x4d004b402c07,0x430042402c06,0x3a0039402c05,0x30002f402c04,0x260025402c03,0x1b001a402c02,0x1b001b402d02,0xf000f402d01,0x402d00,0x3e2d04,0x3e2d05,0x3d2e07,0x3d2e08,0x11000f3d2e09,0x3c2e0a,0x1f001c3c2e0b,0x3600333c2e0c,0x2e002a3b2e0d,0x42003d3b2e0e,0x52004c3b2e0f,0x3d00383a2e0f,0x4e00493a2e10,0x5d00573a2e11,0x5c0054392e12,0x5d0056392f12,0x6b0063392f13,0x6a0062382f14,0x77006e382f15,0x6a0061372f15,0x78006e372f16,0x85007a372f17,0x79006e362f17,0x86007a362f18,0x920085362f19,0x87007b352f19,0x940086352f1a,0x960087342f1b,0xa10092342f1c,0x99008a33301c,0xa5009533301d,0xb1009f33301e,0xa8009732301e,0xb400a132301f,0xab009931301f]
  | 48 => #[0xb700a3313020,0xba00a5303021,0xc500af303022,0xbd00a82f3022,0xc100aa2e3023,0xcc00b42e3024,0xd000b72d3025,0xc800af2c3025,0xd500bb2c3126,0xe100c52c3127,0xd800bc2b3027,0xe500c82b3128,0xde00c12a3128,0xe900cb2a3129,0xe200c4293129,0xed00ce29312a,0xe700c728312a,0xf200d128312b,0xeb00cb27312b,0xf600d427312c,0xfb00d726312d,0xf500d125312d,0x10000db25312e,0x10500de24312f,0x10100db23322f,0x10c00e4233230,0x11100e7223231,0x10b00e2213231,0x11600eb213232,0x11b00ee203233,0x11600e91f3233,0x12100f21f3234,0x11b00ed1e3234,0x12600f61e3235,0x12100f11d3235,0x12600f41c3236,0x12900f71c3336,0x12e00fb1b3337,0x12c00f81b3237,0x13400ff1a3338,0x12f00fa193338,0x13a0103193339,0x13500fe183339,0x140010718333a,0x13b010217333a,0x141010616333b,0x13b010115333b,0x147010a15333c,0x144010914343c,0x142010514333c,0x13f010413343c,0x14a010d13343d,0x145010812343d,0x14c010c11343e,0x147010810343e,0x152011110343f,0x9e0087223827,0x91007c243825,0x7c0069253923,0x750063263922,0x730061263822,0x6e005e273921,0x680058283920,0x51004228391f]
  | 49 => #[0x5b004d2a391e,0x4100342a391d,0x39002d2b391c,0x3400252c391b,0x3000212c391a,0x2c001e2e3919,0x28001b2e3918,0x2300182f3917,0x1f0015303916,0x1a0012313915,0x15000e323914,0x10000b323913,0xa0007333912,0x40003343911,0x353910,0x353a0f,0x363a0e,0x36390d,0x383a0c,0x383a0b,0x393a0a,0x3b3a07,0x3c3a05,0x470047413a04,0x6c006b423a07,0x850083433a09,0x8c0089433a0a,0x9c0099443b0b,0xa2009f443a0c,0xa3009f443b0c,0xaa00a6443b0d,0xb800b4453b0e,0xbf00ba453b0f,0xc600c0453b10,0xcd00c7453b11,0xd400cd453b12,0xda00d3463b12,0xe100d9463b13,0xe800df463b14,0xef00e6463b15,0xf600ec463b16,0xfd00f2463b17,0x10400f8463b18,0x10b00ff463b19,0x1120105463b1a,0x119010b463b1b,0x1200111463b1c,0x1270117463b1d,0x12f011d463b1e,0x1360123463b1f,0x13d0129463b20,0x144012f463b21,0x14b0135463b22,0x153013b463b23,0x15a0141463b24,0x15d0143453b25,0x1650149453b26,0x16c014f453b27,0x1730155453b28,0x17b015b453b29,0x1770157443b29,0x180015e443c2a,0x1870164443c2b,0x183015f433b2b]
  | 50 => #[0x18b0167433c2c,0x193016c433c2d,0x192016b433b2d,0x18f0169423c2d,0x197016f423c2e,0x19f0175423c2f,0x19b0172413c2f,0x1a30177413c30,0x1ab017d413c31,0x1a7017a403c31,0x1af0180403c32,0x1ab017c3f3c32,0x1b301823f3c33,0x1bb01883f3c34,0x1b801843e3c34,0x1bf018a3e3c35,0x1bc01873d3c35,0x1c4018c3d3c36,0x1c001893c3c36,0x1c8018f3c3c37,0x1c5018c3b3c37,0x1cd01913b3c38,0x1c9018e3a3c38,0x1d101943a3c39,0x1ce0191393c39,0x1d30193383c3a,0x1cf0190373c3a,0x1d80196373c3b,0x1d40193363c3b,0x1d90195353c3c,0x1d60192343c3c,0x1de0198343c3d,0x1db0195333c3d,0x1d70192323c3d,0x1e00198323c3e,0x1dd0195313c3e,0x1d90192303c3e,0x1d6018f2f3c3e,0x1cd01862a3c3f,0x1ca0183293c3f,0x1c60180283c3f,0x1c3017d273c3f,0x1bf0179263c3f,0x1b60173263c3e,0x1b20170253c3e,0x1ae016c243c3e,0x1a50166243c3d,0x1a10162233c3d,0x198015b233c3c,0x1940157223c3c,0x18a0150223c3b,0x186014c213c3b,0x17c0145213c3a,0x172013d213c39,0x16e0139203c39,0x1640131203c38,0x15a0129203c37,0x14f0121203c36,0x1450119203c35,0x13a0110203c34,0x12f0107203c33,0x12400fe203c32,0x11900f4203c31,0x10e00eb203c30]
  | 51 => #[0x11400f0213c30,0x10800e6213c2f,0xfc00dc213c2e,0xf000d2213c2d,0xe400c7213c2c,0xeb00cd223c2c,0xde00c2223c2b,0xd100b7223c2a,0xcb00b2233c29,0xbe00a6233c28,0xb800a1243c27,0xa90094243c26,0xa3008f253c25,0x940080253c24,0x8d007b263c23,0x7c006b263c22,0x750065273c21,0x600051273c20,0x59004b283c1f,0x510044293c1e,0x4d0036293c1d,0x4900342a3c1c,0x4600312a3c1b,0x42002f2b3c1a,0x3e002c2c3c19,0x3a00292c3c18,0x3600262d3c17,0x3100232e3c16,0x2d00202e3c15,0x1c0014303b13,0xfc00f44c3b12,0x10600fe4d3a13,0x1320126503a18,0x1420134513a1a,0x14c013d523a1b,0x15c014b533a1d,0x16c0158543a1f,0x1760160553a20,0x186016d563a22,0x18c0172563a23,0x196017a573a24,0x19f0182583a25,0x1a60186583a26,0x1ac018b583a27,0x1af018e593a27,0x1b50192593a28,0x1bc0197593a29,0x1be01985a3929,0x1c5019e5a3a2a,0x1ca01a05a392b,0x1d401a75b392c,0x1da01ac5b392d,0x1e001b05b392e,0x1e301b25c392e,0x1ea01b65c392f,0x1f001ba5c3930,0x1f701be5c3931,0x1fd01c25c3932,0x20601c85d3933,0x20d01cc5d3934,0x21301cf5d3935,0x21a01d35d3936,0x22101d65d3937,0x21f01d45d3837]
  | 52 => #[0x22701da5d3938,0x22301d55c3838,0x22a01d95c3839,0x23101dc5c383a,0x23701df5c383b,0x23501dd5b383b,0x23c01e05b383c,0x23901df5a383c,0x24001e25a383d,0x23e01e059383d,0x24401e359383e,0x24301e059373e,0x24001de58373e,0x23e01dc57373e,0x24001dc55373f,0x23e01da54373f,0x23b01d953373f,0x23901d752373f,0x23701d551373f,0x23501d251363f,0x23201d050363f,0x22901cb4f363e,0x22601c94e363e,0x22401c74d363e,0x21a01c24c363d,0x21801c04b363d,0x20e01ba4a363c,0x20b01b849363c,0x20101b248363b,0x20001af48353b,0x1fd01ad47353b,0x1f601a947353a,0x1f301a646353a,0x1e901a0453539,0x1df0199443538,0x1dc0197433538,0x1d40192433537,0x1d10190423537,0x1ca018b423536,0x1bf0183413535,0x1be0181413435,0x1b5017c403534,0x1b30179403434,0x1ac0174403433,0x1a801713f3433,0x1a0016c3f3432,0x19d01693e3432,0x19501633e3431,0x18d015e3e3430,0x189015a3d3430,0x18201553d342f,0x176014b3c342e,0x16e01453c342d,0x16801403b332d,0x162013b3b342c,0x15901343b332b,0x151012d3b332a,0x14401233a3329,0x13c011c3a3328,0x13401163a3327,0x12f0111393327,0x126010a393326,0x11e0103393325,0x11600fc393324]
  | 53 => #[0x10d00f5393323,0xff00e8383322,0xfe00e7383222,0xf600e1383321,0xec00d8383220,0xe300d038321f,0xd900c838321e,0xd000bf38321d,0xc600b738321c,0xbd00ae38321b,0xb300a538321a,0xa8009c383219,0x9e0092383218,0x930088383217,0x87007d383216,0x86007c383116,0x7a0071383115,0x790071393114,0x6d0065393113,0x5f0058393112,0x4f0049393111,0x3d0037393110,0x40003c3a310f,0x2a00263a310e,0x3a310d,0x3a310c,0x3a310b,0x3b310a,0x3b3009,0x3b3008,0x3c3007,0x3c3006,0x3d3003,0x390039412b02,0x5c005b422b05,0x750073432b07,0x850083442b08,0x8b0088442b09,0x9a0097452b0a,0xa0009c452b0b,0x9f009c452a0b,0xad00a9462a0c,0xb300ae462a0d,0xc000ba472a0e,0xc600bf472a0f,0xd200cb482a10,0xd800d0482a11,0xe400db492a12,0xef00e54a2a13,0xef00e44a2913,0xf500ea4a2a14,0x10000f44b2a15,0x10500f84b2916,0x10a00fd4c2916,0x11001014c2917,0x11b010a4d2918,0x120010f4d2919,0x12501134e2919,0x12b01184e291a,0x13501204f291b,0x13f012950291c,0x144012d50291d,0x14d013351281e,0x157013b52281f]
  | 54 => #[0x15d013f522820,0x1610142532820,0x1660146532821,0x16a014a542821,0x170014d542822,0x1790154552823,0x17f0158552824,0x182015b562824,0x1810159562724,0x18b0161572825,0x1910164572826,0x1930165582726,0x1990168582727,0x1a2016e592728,0x1a70171592729,0x1aa01735a2729,0x1b301785b272a,0x1b9017b5b272b,0x1c201805c272c,0x1ca01845d272d,0x1c901805d262d,0x1cc01825e262d,0x1d101845e262e,0x1da01885f262f,0x1e2018c602630,0x1ea018f612631,0x1f00190612632,0x1f1018d622532,0x1f7018e622533,0x1ff0190632534,0x2070192642535,0x20f0193652536,0x215018e662437,0x2170195662537,0x21d0195662538,0x21d018f672438,0x2250190682439,0x22d019069243a,0x24401796b213f,0x23f01716a203f,0x23a01716a203e,0x2350168691f3e,0x22e0168681f3d,0x22c0168671f3d,0x2270168671f3c,0x2240160671e3c,0x2220160661e3c,0x21d0160661e3b,0x21a0160651e3b,0x2150160651e3a,0x2130160641e3a,0x20b015f631e39,0x2080157631d39,0x2010157621d38,0x1f90156611d37,0x1f70156601d37,0x1f10156601d36,0x1e901565f1d35,0x1e7014d5f1c35,0x1e4014d5e1c35,0x1df014d5e1c34,0x1dc014d5d1c34,0x1d7014d5d1c33,0x1cf014c5c1c32]
  | 55 => #[0x1c7014b5b1c31,0x1c4014a5a1c31,0x1bd01425a1b30,0x1ba0142591b30,0x1b50141591b2f,0x1ac0140581b2e,0x1a4013e571b2d,0x19f013d571b2c,0x19b013c561b2c,0x193013a551b2b,0x1910133551a2b,0x18c0132551a2a,0x1880131541a2a,0x1830130541a29,0x17a012d531a28,0x1720129521a27,0x16c0128521a26,0x1690126511a26,0x1600121501a25,0x159011b501924,0x14f01164f1923,0x14a01144f1922,0x14601114e1922,0x141010f4e1921,0x13701094d1920,0x13201074d191f,0x12d01034c191f,0x12801014c191e,0x10300e549181a,0xfd00e2491819,0xf300da481818,0xed00d6481817,0xe200cd471816,0xe100cb471716,0xdb00c8471715,0xd000be461714,0xca00ba461713,0xbe00b0451712,0xb800ab451711,0xb700aa451611,0xab00a0441710,0xa6009b44170f,0xa5009a44160f,0x97008e43160e,0x91008943160d,0x8b008443160c,0x7b007542160b,0x75007042160a,0x6f006b421609,0x550052411507,0x2a0029401504,0x3f1403,0x3e1307,0x3e1308,0x1e001a3e1309,0x2f002a3e130a,0x3c00363e130b,0x3a00343e120b,0x4700403e130c,0x51004a3e130d,0x3b00333d120d,0x5900503e120e,0x6300583e120f,0x6b005f3e1210]
  | 56 => #[0x7300663e1211,0x7c006d3e1212,0x8300733e1213,0x8200713e1113,0x8900763e1114,0x91007c3e1115,0x9800813e1116,0x9f00873e1117,0xa6008b3e1118,0xaf00933f1118,0xb600983f1119,0xbc009c3f111a,0xc1009c3f101b,0xc7009f3f101c,0xd500a940101d,0xdb00ac40101e,0xe100ae40101f,0xea00af410f20,0xed00b5411020,0xf300b8411021,0xf600b3410f22,0x10100b8420f23,0x10600b9420f24,0x11100bd430f25,0x11600be430f26,0x11300b5430e26,0x11d00b8440e27,0x12200b8440e28,0x12c00b9450e29,0x13100ba450e2a,0x13a00bb460e2b,0x14000bb460e2c,0x14400bb470e2c,0x14500b0470d2d,0x14d00b0480d2e,0x15600b0490d2f,0x15b00b0490d30,0x15900b14a0c30,0x16300b14a0d31,0x16600b94b0c32,0x16e00c24c0c33,0x17600ca4d0c34,0x17a00ca4d0c35,0x17d00d14e0c35,0x17700d14e0b35,0x17e00d94f0b36,0x18100e0500b36,0x18500e0500b37,0x18c00e7510b38,0x18f00ed520b38,0x19300ed520b39,0x18e00f4530a39,0x19400fa540a3a,0x19a0100550a3b,0x194010656093b,0x19d0106560a3b,0x1a3010c570a3c,0x19a010c57093c,0x19c011258093c,0x19f011258093d,0x1a1011859093d,0x1a3011d5a093d,0x198011d5a083d,0x19c01235b083e]
  | 57 => #[0x19e01285c083e,0x192012d5d073e,0x1a2012d5d083f,0x19601325e073f,0x19701385f073f,0x199013d60073f,0x186013d60063f,0x187014161063f,0x188014662063f,0x170014b63053f,0x170014b63053e,0x170015064053e,0x150015064043e,0x150015064043d,0x150015064043c,0x150015064033b,0x154015465033b,0x154015465033a,0x150015064033a,0x1500150640239,0x1500150640339,0x1500150640238,0x1500150640237,0x1500150640236,0x14b014b630236,0x14b014b630135,0x14b014b630134,0x1460146620133,0x1460146620032,0x1460146620132,0x1410141610132,0x1410141610031,0x1410141610030,0x13d013d60002f,0x13d013d60002e,0x13801385f002d,0x13201325e002b,0x12d012d5d0029,0x12801285c0028,0x12301235b0026,0x10c010c570020,0xd100d14e0015,0xa800a849000e,0x3d0103,0x3c0104,0x3a0107,0x390208,0x38020a,0x37020c,0x36020d,0x35030e,0x340210,0x340310,0x330312,0x320313,0x320314,0x310315,0x310415,0x310416,0x300417,0x300418,0x2f0419,0x2f041a,0x2e041a]
  | 58 => #[0x2e041b,0x2e041c,0x2d041c,0x2d051d,0x2d051e,0x2c051f,0x2c0520,0x2c0521,0x2c0622,0x2b0622,0x2b0623,0x2b0624,0x2b0625,0x2a0626,0x2a0627,0x2a0628,0x2a0728,0x2a0729,0x2a072a,0x2300052a072b,0x3d000f2a072c,0x6200242a082d,0x5e001f2a072e,0x6f002a2a082e,0x7a00302a082f,0x8500362a0830,0x90003b2a0831,0xa5004a2a0932,0xae004e2a0933,0xbe00562b0934,0xc600592b0935,0xd000632b0a35,0xd800662b0a36,0xce005c2b0936,0xde006a2c0a36,0xe6006c2c0a37,0xed006e2c0a38,0xf300712d0a38,0xfa00732d0a39,0x102007e2d0b39,0x10900802d0b3a,0x10e00822e0b3a,0x11500842e0b3b,0x11a00862f0b3b,0x12000872f0b3c,0x1250089300b3c,0x12d0094300c3c,0x1320095310c3c,0x1380096310c3d,0x13d0098320c3d,0x1410099330c3d,0x14e00a5330d3e,0x14b009c340c3e,0x15200a6340d3e,0x15600a8350d3e,0x16000a9360d3f,0x16b00b5370e3f,0x16f00b6380e3f,0x17300b7390e3f,0x17600b83a0e3f,0x17a00b93b0e3f,0x18000c33b0f3f,0x18400c43c0f3f,0x18700c53d0f3f]
  | 59 => #[0x18b00c53e0f3f,0x19100d03e103f,0x18f00d03f103e,0x18900c63f0f3e,0x19200d140103e,0x19600d141103e,0x19000d141103d,0x19300d242103d,0x19900dc42113d,0x19c00dd43113d,0x19600dd43113c,0x19900dd44113c,0x19c00dd45113c,0x19700dd45113b,0x19a00de46113b,0x19f00e846123b,0x19d00e847123a,0x19a00e9481239,0x19800e9491238,0x19c00f3491338,0x19300e9491237,0x19a00f34a1337,0x19500f34a1336,0x19300f34b1335,0x18d00f34b1334,0x19100fd4b1434,0x19400fd4c1434,0x18f00fd4c1433,0x18900fd4c1432,0x18400fd4c1431,0x18700fd4d1431,0x18200fd4d1430,0x17d00fd4d142f,0x18001064d152f,0x17a01054d152e,0x17901064e152d,0x17301054e152c,0x16e01054e152b,0x16901044e152a,0x166010b4e1629,0x161010a4e1628,0x15b01094e1627,0x15601084e1626,0x15101074e1625,0x153010d4e1725,0x14d010c4e1724,0x14601054e1623,0x148010a4e1723,0x14301084e1722,0x13901044d1721,0x13401024d1720,0x12f00ff4d171f,0x11c00f84c181c,0x11200f24c181a,0x10c00f04c1819,0x10200e84b1818,0xfd00e54b1817,0xfe00e74b1917,0xf900e44b1916,0xef00db4a1915,0xe900d84a1914,0xde00cf491913,0xd900cb491912,0xd400c7491911]
  | 60 => #[0xc900be481910,0xc400ba48190f,0xc400bb481a0f,0xb300ac471a0d,0xae00a8471a0c,0xa2009c461a0b,0x8f008b451a09,0x7c007a441b07,0x3c1c03,0x3a1c06,0x381d08,0x361d0b,0x341d0e,0x11600cf12253d,0x11a00d312263d,0x12500dc12263e,0x12b00e013263e,0x13600e813263f,0x14300f515273f,0x14800f916273f,0x14c00fe16283f,0x14d00fe17273f,0x150010217283f,0x155010618283f,0x150010319283e,0x15501071a283e,0x158010b1a293e,0x15c010f1b293e,0x15201081b293d,0x157010d1c293d,0x15c01111d293d,0x152010a1d293c,0x157010e1e293c,0x15b01121f293c,0x154010f1f2a3b,0x156010f20293b,0x1590113202a3b,0x15e0117212a3b,0x1540110212a3a,0x1590114222a3a,0x14f010e222a39,0x1540112232a39,0x14f010f242a38,0x14b010d252a37,0x14d0110252b37,0x1520114262b37,0x148010e262b36,0x14d0112272b36,0x1490110282b35,0x13f0109282b34,0x144010d292b34,0x140010b2a2b33,0x145010f2b2b33,0x13c01092b2b32,0x13301022b2b31,0x13a01092c2c31,0x13601072d2c30,0x13101052e2c2f,0x12e01022f2c2e,0x12a0100302c2d,0x12100f9302c2c,0x12600fe312c2c,0x11d00f7312c2b,0x12200fc322c2b]
  | 61 => #[0x11a00f5322c2a,0x11b00f7322d2a,0x11800f5332d29,0x11500f4342d28,0x10c00ec342d27,0x10800eb352d26,0x10000e3352d25,0x10500e9362d25,0xfd00e2362d24,0x10300e7372d24,0xfa00e0372d23,0xf100d9372d22,0xee00d8382d21,0xf000d9382e21,0xe700d2382e20,0xed00d8392e20,0xe500d0392e1f,0xe200cf3a2e1e,0xd800c73b2e1c,0xcf00bf3b2e1b,0xc600b83b2e1a,0xce00bf3c2e1a,0xc500b73c2e19,0xbc00b03c2e18,0xb300a83c2e17,0xb400a93c2f17,0xbc00b13d2f17,0xb400a93d2f16,0xab00a13d2f15,0xa200993d2f14,0xa2009a3e2f13,0x9900923e2f12,0x9000893e2f11,0x8700813e2f10,0x8800833f2f0f,0x80007b3f2f0e,0x7600723f2f0d,0x7700733f300d,0x6d006a3f300c,0x6400613f300b,0x5a00573f300a,0x570055403008,0x4e004c403007,0x440043403006,0x3b003a403005,0x310030403004,0x260026403003,0x1b001b403002,0xf000f403101,0x403100,0x3e3104,0x3e3105,0x3d3107,0x3d3108,0x1600143d3109,0x2f002d3d310a,0x3c320a,0x2400213c320b,0x3a00373c320c,0x33002f3b320d,0x4600413b320e,0x5500503b320f,0x42003d3a320f,0x53004d3a3210]
  | 62 => #[0x61005b3a3211,0x600059393212,0x6e0066393213,0x6e0066383214,0x7b0072383215,0x6f0066373315,0x7d0073373316,0x88007e373217,0x7e0074363317,0x8b0080363318,0x97008b363319,0x8c0081353319,0x99008c35331a,0x9b008d34331b,0xa7009834331c,0x9d008f33331c,0xa9009a33331d,0xb500a433331e,0xac009c32331e,0xb800a632331f,0xaf009e31331f,0xbb00a8313320,0xbe00ab303321,0xcb00b6303422,0xc300af2f3422,0xc600b02e3323,0xc700b22e3423,0xd200bc2e3424,0xd600be2d3425,0xcf00b72c3425,0xdb00c12c3426,0xe600cb2c3427,0xdf00c42b3427,0xea00ce2b3428,0xe300c82a3428,0xee00d12a3429,0xe800cb293429,0xf300d429342a,0xec00ce28342a,0xf700d828342b,0xf100d127342b,0xfc00db27342c,0xfe00dd27352c,0x10300e126352d,0xfb00d825342d,0x10800e425352e,0x10d00e824352f,0x10700e223352f,0x11200eb233530,0x11700ef223531,0x11100ea213531,0x11c00f3213532,0x12200f6203533,0x11c00f11f3533,0x12700fa1f3534,0x12200f51e3534,0x12d00fe1e3535,0x12700f91d3535,0x12d00fd1c3536,0x12f01001c3636,0x13501031b3637,0x13b01071a3638,0x1360103193638,0x141010c193639]
  | 63 => #[0x13c0107183639,0x147011018363a,0x142010b17363a,0x148010f16363b,0x143010b15363b,0x14e011315363c,0x149010f14363c,0x147010d13373c,0x152011613373d,0x14d011212373d,0x154011611373e,0x14f011110373e,0xa2008b223a27,0x960081243a25,0x7e006b253a23,0x770066263a22,0x710060273a21,0x6a005b283a20,0x530045283a1f,0x4400372a3a1d,0x3800282e3b19,0x3400252e3b18,0x3000222f3b17,0x2b001e303b16,0x27001b313b15,0x220018323b14,0x1c0014323b13,0x170010333b12,0x11000c343b11,0xb0007353b10,0x40003353b0f,0x363b0e,0x383b0c,0x383b0b,0x393b0a,0x3b3b07,0x3c3b05,0x480047413b04,0x650064423b06,0x6c006b423c07,0x850083433c09,0x8c008a433c0a,0x9c0099443c0b,0xa300a0443c0c,0xaa00a6443c0d,0xb800b4453c0e,0xbf00ba453c0f,0xc600c1453c10,0xcd00c7453c11,0xd400ce453c12,0xda00d4463c12,0xe100da463c13,0xe800e0463c14,0xef00e6463c15,0xf600ed463c16,0xfd00f3463c17,0x10400f9463c18,0x10b00ff463c19,0x1130105463c1a,0x11a010c463c1b,0x1210112463c1c,0x1280118463c1d,0x12f011e463c1e,0x1360124463c1f]
  | 64 => #[0x13e012a463c20,0x1450130463c21,0x14c0136463c22,0x153013c463c23,0x15b0142463c24,0x15e0144453c25,0x166014a453c26,0x16d0150453c27,0x1740156453c28,0x17c015c453c29,0x1780159443c29,0x1840161433c2b,0x1430116203b35,0x138010e203b34,0x12e0105203b33,0x12300fc203b32,0x11700f2203b31,0x10c00e8203b30,0x11200ee213b30,0x10600e4213b2f,0xfb00da213b2e,0xef00d0213b2d,0xe200c5213b2c,0xe900cb223b2c,0xdc00c0223b2b,0xcf00b5223b2a,0xca00b0233b29,0xbc00a4233b28,0xb6009f243b27,0xa70092243b26,0xa1008d253b25,0x92007e253b24,0x8b0079263b23,0x790068263b22,0x730063273b21,0x5d004e273b20,0x560048283b1f,0x470032293b1d,0x40002d2a3b1b,0x3400252c3b18,0x2e00202c3a18,0x25001a2e3a16,0x2000172e3a15,0xfb00f44c3912,0x12101164f3816,0x1310125503918,0x141013251381a,0x14b013b52381b,0x15b014953381d,0x16b015654381f,0x175015e553820,0x185016b563822,0x18b0170563823,0x1940177573824,0x19e017f583825,0x1a40183583826,0x1aa0188583827,0x1ac0189593727,0x1b3018f593828,0x1b90192593729,0x1bc01955a3729,0x1c201995a372a,0x1c8019d5a372b,0x1d201a45b372c]
  | 65 => #[0x1d801a85b372d,0x1de01ac5b372e,0x1e101ae5c372e,0x1e701b25c372f,0x1ee01b65c3730,0x1f401ba5c3731,0x1fb01be5c3732,0x20401c35d3733,0x20a01c75d3734,0x20901c45d3634,0x20f01c85d3635,0x21601cb5d3636,0x21c01ce5d3637,0x22301d25d3638,0x22001d05c3638,0x22701d35c3639,0x22e01d65c363a,0x23401d95c363b,0x23201d75b363b,0x23001d45b353b,0x23701d75b353c,0x23401d55a353c,0x23b01d85a353d,0x23901d659353d,0x23f01d959353e,0x23d01d758353e,0x23b01d657353e,0x24201d957353f,0x23f01d756353f,0x23901d054343f,0x23601ce53343f,0x23401cd52343f,0x23101cb51343f,0x23001c851333f,0x22f01c950343f,0x22401c14f333e,0x22101bf4e333e,0x21f01bd4d333e,0x21501b84c333d,0x21201b64b333d,0x20901b14a333c,0x20401ac49323c,0x20601af49333c,0x1fa01a648323b,0x1f801a447323b,0x1f101a047323a,0x1ee019e46323a,0x1e40197453239,0x1da0191443238,0x1d7018f433238,0x1cf018a433237,0x1cc0188423237,0x1c30181423136,0x1b90179413135,0x1ae0172403134,0x1a7016d403133,0x1a3016a3f3133,0x19c01653f3132,0x19801623e3132,0x191015c3e3131,0x18901573e3130,0x18401513d3030,0x18501543d3130,0x17d014e3d312f]
  | 66 => #[0x17c014c3d302f,0x17001433c302e,0x168013d3c302d,0x16401393b302d,0x15c01343b302c,0x155012e3b302b,0x14d01283b302a,0x140011d3a3029,0x13801173a3028,0x13001113a3027,0x12b010c393027,0x1210103392f26,0x11900fd392f25,0x11100f6392f24,0x10800ef392f23,0xfa00e2382f22,0xf100db382f21,0xe800d3382f20,0xdf00cb382f1f,0xd600c4382f1e,0xcb00ba382e1d,0xb800a9382e1b,0xae00a0382e1a,0xa40097382e19,0x99008d382e18,0x8e0083382e17,0x830078382e16,0x76006d382e15,0x76006e392e14,0x6a0062392e13,0x680060392d13,0x5a0053392d12,0x4a0044392d11,0x370031392d10,0x3c00363a2d0f,0x23001f3a2d0e,0x3a2d0d,0x3a2d0c,0x3a2d0b,0x3b2d0a,0x3b2d09,0x3b2c08,0x3c2c07,0x3c2c06,0x3d2c03]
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
  k < 4269 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 13, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4269) : validPacked i := by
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
def localPhase0 : Phase := ⟨293,73,1408,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1900180017001600160015001400140013001200110010000f000e000d000c,0x27002600250025002400230022002100200020001f001e001d001c001b001a,0x350034003300320031003000300030002f002e002d002c002b002a00290028,0x43004200410040003f003e003e003d003c003b003a00390038003800370036,0x4d004c004b004b004a004a0049004800480047004700470046004500440044,0x58005700560056005500540054005300520052005100510050004f004e004d,0x600060005f005e005e005d005c005c005b005b005a005a005a005900590059,0x63006300630063006300630062006200620061006100610061006000600060,0x66006600650064006400640064006400640064006300630063006300630063,0x6c006c006b006a006a006a0069006900690068006800660066006700660066,0x74007400730072007200720071007000700070006f006e006e006e006d006c,0x7c007c007c007b007b007a0079007800780078007700760076007500750075,0x89008800870086008500840083008200810080007f007e007e007e007d007d,0x95009400930092009100910090008f008e008d008d008c008c008b008a0089,0xa300a200a100a000a0009f009e009d009c009b009a00990098009700970096,0xae00ad00ac00ac00ab00aa00aa00a900a800a800a700a600a600a500a500a4,0xbc00bb00ba00b900b900b800b700b600b500b400b300b200b100b100b000af,0xc800c700c600c600c500c400c300c200c100c000c000c000bf00be00be00bd,0xd300d200d200d100d100d000cf00cf00ce00cd00cc00cb00ca00c900c900c8,0xe100e000df00de00dd00dc00db00da00da00d900d800d800d700d600d500d4,0xeb00ea00ea00e900e900e800e800e700e600e600e500e400e300e200e200e1,0xf500f400f300f300f200f200f100f100f000f000ef00ef00ee00ed00ec00ec,0xff00ff00fe00fe00fe00fd00fd00fc00fb00fa00f900f900f800f700f600f6,0x109010901080108010701070107010601060105010401040103010201010100,0x1130112011201120111011101110110010f010e010d010d010c010b010b010a,0x11b011b011a0119011901180117011701170116011601160115011401130113,0x122012101210121012101200120011f011f011e011d011d011c011c011c011c,0x127012701260126012501250124012401240124012401240123012301220122,0x12d012d012c012c012c012c012a012b012b012a012901290129012901280127,0x1350135013501340133013201310131013001300130012f012f012f012e012d,0x13e013e013e013d013c013c013c013b013b013a013901380138013701360136,0x14a01490148014701470146014501440143014301430142014101410140013f,0x154015301520151015101500150014f014e014e014d014d014c014b014b014a,0x1640163016201610160015f015e015d015c015b015a01590158015701560155,0x172017201710170016f016e016d016c016b016a016a01690168016701660165,0x17f017f017e017d017c017b017b017b017a0179017801770176017501740173,0x18c018b018b018a018a01890188018801870186018501840183018201810180,0x19901980197019601950194019401930192019101900190018f018e018e018d,0x1a301a201a101a101a0019f019f019e019e019d019c019c019b019a019a0199,0x1ae01ad01ac01ab01ab01aa01aa01a901a901a801a801a701a601a501a501a4,0x1b801b701b601b601b601b501b501b401b401b301b201b101b001af01af01af,0x1c101c101c001c001c001bf01be01be01bd01bd01bd01bc01bc01bb01ba01b9,0x1cb01ca01c901c901c801c701c701c701c601c501c401c401c301c301c201c1,0x1d101d001d001cf01cf01cf01ce01ce01ce01cd01cd01cd01cd01cc01cc01cb,0x1d801d801d701d701d701d601d601d601d501d501d401d301d301d201d201d2,0x1e101e101e001e001e001df01de01dd01dc01db01da01da01da01d901d901d8,0x1ec01eb01ea01ea01e901e801e701e701e701e701e601e501e401e401e301e2,0x1f401f301f301f301f201f201f101f001f001ef01ee01ee01ee01ed01ec01ec,0x1fe01fe01fd01fc01fb01fb01fa01f901f901f801f801f801f701f701f601f5,0x208020802070207020602060205020402030202020102010200020001ff01ff,0x2120212021102110210020f020f020e020e020d020d020c020b020b020a0209,0x21e021e021d021d021c021b021a021902180217021602160215021402140213,0x22c022b022a022902280228022702260225022402240223022202210220021f,0x23a023902390238023702360235023402330232023202310230022f022e022d,0x248024702460245024402440243024202410240023f023e023d023c023c023b,0x255025402540253025202510250024f024f024e024d024c024b024a024a0249,0x262026102610260025f025e025e025d025c025b025a02590258025702570256,0x2710270026f026e026d026d026c026b026a0269026802670266026502640263,0x27d027c027b027b027a02790278027702770276027502740273027202720271,0x288028702870287028602860285028502840283028202810280027f027f027e,0x292029202910290028f028f028f028e028d028d028d028c028b028a02890289,0x298029802980298029802970296029502950295029402940294029302930292,0x29d029c029c029c029c029c029b029b029b029b029a029a029a029902980299,0x2a202a202a102a002a002a0029f029f029f029f029f029e029e029e029d029d,0x2ab02aa02a902a802a802a702a602a602a502a502a502a402a302a302a202a2,0x2b602b502b502b402b302b202b102b102b002af02af02ae02ad02ac02ac02ac,0x2c002bf02bf02be02bd02bc02bc02bb02ba02ba02b902b902b802b802b702b6,0x2cc02cb02cb02ca02ca02c902c902c802c702c602c502c402c302c202c102c1,0x2d702d602d602d502d402d402d302d302d202d102d002d002cf02ce02cd02cc,0x2e302e202e102e002df02de02de02dd02dc02dc02dc02db02da02d902d802d7,0x2ef02ee02ed02ec02eb02eb02ea02e902e902e802e802e702e602e502e502e4,0x2fb02fa02f902f802f702f702f602f502f402f402f302f302f202f102f102f0,0x30303020301030002ff02fe02fe02fd02fd02fa02fb02fb02fc02fc02fc02fc,0x310030f030e030d030c030b030b030a030a0309030803080307030603050304,0x31d031c031b031a031903190318031703160315031403130312031203110311,0x3290328032703270326032503250324032403230322032103200320031f031e,0x33503350334033403330333033203310330032f032e032d032c032c032b032a,0x34103400340033f033e033d033d033c033c033b033a03390338033703360336,0x34e034e034d034c034b034b034a034903490348034703460345034403430342,0x35703570357035603560355035403530353035203510350034f034f034f034e,0x35d035d035e035d035c035b035b035b035a035a035903590359035803580358,0x35f035f035f035f035f035f035f035f035f035f035f035f035f035f035d035d,0x36403630363036303630362036203610361036103610361036103610360035f,0x36b036a036a036a036903690368036803670366036603660365036503640364,0x373037303730372037103700370036f036e036e036e036d036d036d036c036b,0x37e037d037d037c037b037a037a037903790378037703760376037503740374,0x38903880387038603860385038503840384038303830382038103800380037f,0x39703960396039503940393039203910390038f038f038e038d038c038b038a,0x3a603a503a403a303a203a203a103a0039f039e039d039c039b039a03990398,0x3b403b303b303b203b103b003af03ae03ad03ad03ac03ab03aa03a903a803a7,0x3be03bd03bd03bc03bb03ba03ba03b903b803b803b803b703b703b603b503b5,0x3cd03cc03cc03cb03ca03c903c803c703c603c503c403c303c203c103c003bf,0x3d803d703d703d603d603d503d403d403d303d203d203d103d003d003cf03ce,0x3e403e303e203e103e003e003df03df03de03dd03dd03dc03dc03db03da03d9,0x3ee03ed03ed03ec03eb03ea03e903e903e803e703e703e603e603e503e503e4,0x3f903f903f803f803f803f703f603f503f503f403f303f303f203f103f003ef,0x402040104010400040003ff03fe03fe03fd03fd03fc03fc03fc03fb03fa03fa,0x409040804070407040704070406040604050405040404030403040304020402,0x411041104110410040f040f040e040e040d040d040c040c040b040b040a040a,0x417041704160416041604150415041404140414041304130413041304120412,0x41e041e041d041c041c041c041b041b041b041b041a04190418041804180417,0x42404240424042304230423042204220421042104200420041f041f041e041e,0x42b042b042b042a042a042a042a042904290428042704270426042604260425,0x432043204320431043004300430042f042f042e042e042d042d042d042c042c,0x43b043b043b043a043904390438043804370436043504350434043404330433,0x44504440444044304420442044104410440043f043f043e043e043d043d043c,0x450044f044e044d044c044c044b044a044a0449044904480447044704460445,0x45d045c045c045b045a04590459045804570456045504540453045204520451,0x46b046a046904680467046704660465046404630463046204610460045f045e,0x4780477047604750474047304730472047104700470046f046e046d046c046c,0x48804870486048504840483048204810480047f047e047d047c047b047a0479,0x4920491049104900490048f048f048e048d048c048c048b048b048a048a0489,0x49e049d049c049b049a04990499049804980497049604960495049404930493,0x4a804a804a704a704a704a604a504a404a404a304a304a204a104a004a0049f,0x4b104b004af04ae04ad04ac04ac04ac04ac04ab04ab04aa04aa04a904a904a9,0x4b904b804b804b804b804b704b704b704b704b504b504b604b504b404b304b2,0x4bf04bf04bf04bd04bd04be04bd04bc04bc04bc04bb04bb04bb04ba04ba04b9,0x4c404c404c404c304c304c304c304c204c204c204c204c104c104c104c004bf,0x4ca04ca04c904c904c804c804c804c704c704c704c604c604c604c604c504c5,0x4d204d104d004cf04cf04cf04ce04ce04cd04cd04cc04cb04cb04cb04ca04ca,0x4dc04db04da04d904d804d804d704d704d604d504d504d404d404d404d304d2,0x4e804e804e704e604e504e404e404e304e304e204e104e004df04de04dd04dc,0x4f304f204f104f104f004ef04ee04ed04ed04ec04eb04eb04ea04ea04e904e9,0x4fe04fd04fd04fc04fc04fb04fa04f904f804f804f804f704f604f504f404f4,0x509050805070506050505050504050405030502050205010500050004ff04ff,0x5160515051405130512051105110510050f050f050e050d050c050b050b050a,0x520051f051e051d051d051c051b051a051a05190518051805170516]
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

def localPhase1 : Phase := ⟨293,73,1472,64⟩
def refs1 : Array ℕ := #[0x52c052b052a052a052905280528052705260525052505240523052305220521,0x53a053905380537053705360535053505340533053205310530052f052e052d,0x547054605450545054405430542054105400540053f053e053d053c053c053b,0x55505540553055205510550054f054f054e054d054c054b054a054905490548,0x563056205610560055f055e055d055c055b055a055905580557055705570556,0x56d056c056c056c056b056b056a056905690568056705670566056505640564,0x6d05760576057605750574057405730572057205710570056f056e056d056d,0x57d057d057c057c057c057b057b057b057a057a057905790579057805770577,0x58005800580058005800580057f057f057f057e057e057e057e057d057d057d,0x583058305820581058105810581058105810581058005800580058005800580,0x589058905880587058705870586058605860585058505840584058405830583,0x59005900590058f058f058f058e058d058d058d058c058b058b058b058a0589,0x597059705970596059605950595059405940594059305920592059105910591,0x5a305a205a105a0059f059e059d059c059b059a059a05990599059905980598,0x5ae05ad05ac05ab05aa05aa05a905a805a705a605a605a505a505a405a405a3,0x5bb05ba05b905b805b805b705b705b605b505b405b305b205b105b005b005af,0x5c905c805c705c605c505c405c305c205c105c105c005bf05bf05be05bd05bc,0x5d6023405d505d405d405d305d205d105d005cf05ce05cd05cc05cc05cb05ca,0x5e205e105e005e005df05de05de05dd05dc05db05db05db05da05d905d805d7,0x5ee05ed05ed05ec05ec05eb05ea05e905e805e705e605e505e405e305e305e2,0x5fa05f905f805f805f705f605f605f505f505f405f305f305f205f105f005ef,0x6050604060406030603060206020601060005ff05fe05fd05fc05fb05fb05fa,0x60f060e060d060d060c060c060b060b060a060a060906090608060706060606,0x619061906180618061806170617061606150614061306130612061106100610,0x62306230622062206210621062106200620061f061e061e061d061c061b061a,0x62d062c062c062c062b062b062b062a06290628062706270626062506250624,0x63406340634063306330632063106310631063006300630062f062e062d062d,0x63a063906390639063906380638063806380637063606360635063506350635,0x63e063e063e063e063d063d063c063c063c063c063c063c063b063b063a063a,0x6440643064206420642064206410641064106410640064006400640063f063e,0x64a064a064a0649064806480647064706460646064606450645064506450644,0x652065206520651065006500650064f064f064e064e064d064d064c064b064b,0x65c065b065a0659065906580658065706560656065606550654065406540653,0x665066506640663066306620662066106600660065f065f065e065d065d065c,0x6740673067206710670066f066f066e066d066c066b066a0669066806670666,0x172017201710170016f016e016d016c016b016a016a06770676016701670675,0x67a067a017e06790678017b017b017b017a0179017801770176017501740173,0x6870686068606850685068406830683068206810680067f067e067d067c067b,0x696069506940693069206910690068f068e068d068c068c068b068a06890688,0x6a0069f069e069e069d069c069c069b069b069a069906990698069706970696,0x6ab06aa06aa06a906a906a806a706a606a606a506a506a406a306a206a206a1,0x6b406b406b306b306b306b206b206b106b106b006af06ae06ad06ac06ac06ac,0x6bd06bd06bc06bc06bc06ba06bb06ba06b906b806b806b706b706b606b506b5,0x6c606c506c406c406c306c206c206c206c106c006c006c006bf06bf06be06bd,0x6cd06cc06cc06cb06cb06cb06ca06c906c906c806c806c806c806c706c706c6,0x6d406d406d306d306d306d206d206d206d106d106d006d006d006cf06ce06ce,0x6dd06dd06dc06dc06dc06db06da06d906d806d706d606d606d606d506d506d4,0x6e806e706e606e606e506e406e306e306e306e306e206e106e006e006df06de,0x6f006ef06ef06ef06ee06ee06ed06ec06ec06eb06ea06ea06ea06e906e806e8,0x6fa06fa06f906f806f706f706f606f506f506f406f406f406f306f306f206f1,0x7020702070107010700070006ff06ff06fe06fe06fd06fd06fc06fc06fb06fb,0x70d070d070c070c070b070a070a070907090708070707060705070407040703,0x7150715071407140713071205bc05bb05ba05ba071107110710070f070f070e,0x722072107210720071f071f071e071d071c071b071a07190718071707170716,0x7310730072f072e072d072c072b072a07290728072807270726072507240723,0x73e073d073d073c073b073b073a073907380737073607350734073307330732,0x74a07490749074807470746074607450745074407430742074107400740073f,0x7580757075607550754075307530752075107500750074f074e074d074c074b,0x76707660765076407630763076207610760075f075e075d075c075b075a0759,0x772077107700770076f076e076e076d076d076c076b076a0769076807680767,0x77e077d077c077c077b077b077a077a07790778077807770776077507740773,0x788078807870786078507840784078307820782078207810780077f077f077f,0x78e078e078e078e078e078d078c078b078b078b078a078a078a078907890788,0x793079207920792079207920791079107910791079007900790078f078e078f,0x799079907980797079707970796079607960796079507940794079307930793,0x7a107a0079f079f079f079e079d079d079c079c079c079b079a079a07990799,0x7ae07ad07ac07ab07aa07a907a807a807a707a607a607a507a407a207a307a2,0x7b907b807b707b607b507b407b407b307b207b207b107b107b007b007af07ae,0x7c507c407c307c207c207c107c107c007bf07be07bd07bc07bb07bb07ba07ba,0x7d107d007cf07ce07cd07cd07cc07cc07cb07ca07c907c907c807c707c607c5,0x7dd07dc07db07da07d907d807d807d707d607d607d607d507d407d307d207d1,0x7e907e807e707e607e507e507e407e307e307e207e207e107e007df07df07de,0x7f407f307f307f207f107f107f007ef07ee07ee07ed07ed07ec07eb07eb07ea,0x7fc07fb07fb07fa07f907f807f807f707f707f607f407f407f507f5000007f5,0x80808070807080608050804080408030803080208010801080007ff07fe07fd,0x8160815081408130812081208110810080f080e080d080c080b080a08090809,0x8230822082108210820081f081e081d081d081c081b081a0819081908180817,0x8300830082f082e082d082c082b082a08290828082708260825082508240824,0x83c083b083b083a083908380838083708370836083508340833083208310831,0x84808480847084608450845084408430843084208410840083f083f083e083d,0x85008500850084f084f084e084d084c084c084c084b084a0849084908490848,0x855085508550855085408540854085408530853085208520852085108510851,0x857085708570857085708570857085708570857085608570857085608550855,0x85b085a085a085a085a08590859085808580858085808580858085808580857,0x8620861086108610860086008600860085f085e085e085e085d085d085c085b,0x86b086a086a0869086808670867086608650865086508640864086408630862,0x8770876087608750874087308730872087208710870086f086f086e086d086c,0x88208810880087f087f087e087e087d087d087c087c087b087a087908790878,0x88f088e088e088d088c088b088a088908880887088708860885088408830883,0x89d089c089b089a08990899044f089808970896089508940893089208910890,0x4620461046108a6045e08a508a408a308a208a208a108a00458089f0457089e,0x8aa046d046d08a908a804690469046804670467046704650465046408a708a7,0x8b708b608b608b508b408b308b308b208b108b108b008af08ae08ad08ac08ab,0x8c208c108c108c008c008bf08be08be08bd08bc08bc08bb08ba08ba08b908b8,0x8ce08cd08cc08cb08ca08ca08c908c908c808c708c708c608c608c508c408c3,0x3ee03ec03ec03ec03eb08d408d308d308d208d108d108d008d008cf08cf08ce,0x3f903f903f803f803f803f703f603f503f503f403f303f303f203f103ef03ef,0x402040104010400040003ff03fe03fe03fd03fd03fc03fc03fc03fb03fa03fa,0x409040804070407040704070406040604050405040404030403040304020402,0x411041104110410040f040f040e040e040d040d040c040c040b040b040a040a,0x417041704160416041604150415041404140414041304130413041304120412,0x41e041e041d041c041c041c041b041b041b041b041a04190418041804180417,0x42404240424042304230423042204220421042104200420041f041f041e041e,0x42b08d5042b042a042a042a042a042904290428042704270426042604260425,0x8dc08dc08dc08db08da08da08da08d908d908d808d8042d042d08d708d6042c,0x8e508e508e508e408e308e308e208e208e108e008df08df08de08de08dd08dd,0x8ef08ee08ee08ed08ec08ec08eb08eb08ea08e908e908e808e808e708e708e6,0x8f808f708f608f508f408f408f30893089308f20891089008f108f108f008ef,0x903090209020901090008ff08ff03aa08fe08fd08fc03a608fb08fa08fa08f9,0x3bb090803ba03b903b803b8090703b703b60906090603b403b30905090403b1,0x9160915091409130912091109110910090f090e090e090d090c090b090a0909,0x92509240923092209210920091f091e091d091c091c091b091a091909180917,0x92f092e092e092d092d092c092c092b092a0929092909280928092709270926,0x93b093a093a0939093809370936093509350934093309330932093109300930,0x9450945094409440944094309420941094109400940093f093e093d093d093c,0x94e094e094d094c094b094a094a094a094a0949094809470947094609460946,0x9560955095409540954095309530953095309510951095209510950094f094f,0x95b095b095b095a095a095a095a095909590959095809580958095709570956,0x961096109610960096009600960095f095f095f095f095e095e095d095c095b,0x968096809670967096609660966096509650964096309630963096309620962,0x970096f096f096e096e096d096c096c096b096b096a09690969096909680968,0x97a097909780977097609760975097509740973097309720972097209710970,0x985098409830982098109800980097f097f097e097d097d097c097c097b097a,0x9910990098f098f098e098d098c098b098b098a098909890988098809870986,0x99c099b099b099a099a09990998099709960996099609950994099309920992,0x9a309a209a207db07da07da07d907d909a109a009a0099f099e099e099d099d,0x9b009af09af09ae09ad09ac09ac09ab09aa09aa09a909a809a709a609a509a4,0x521052109ba09b909b809b709b709b609b509b409b409b309b209b209b109b0]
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

def localPhase2 : Phase := ⟨366,73,1408,64⟩
def refs2 : Array ℕ := #[0xc09bf09be000909bd0007000709bc00050004000409bb0002000200010000,0x9cb09ca09ca09c909c909c809c709c709c609c5001209c409c309c209c109c0,0x9d709d709d609d609d509d409d409d309d209d109d0001f09cf09ce09cd09cc,0x9e409e409e309e209e109e009e009df09de09dd09dd09dc09db09da09d909d8,0x9ee09ee09ed09ed09ec09eb09eb09ea09ea09e909e909e809e709e709e609e5,0x9f909f809f709f709f609f609f609f509f509f409f309f309f209f109f009ef,0x5909fe00560056005609fd09fd005409fc09fc0052005209fb09fb09fa09f9,0x600060005f005e005e005f005e005e005b005b005b005b005b005900590059,0x63006300630063006300630062006200620061006100610061006000600060,0xa010a010a00006500650065006500650065006509ff09ff0063006309ff0063,0xa060a060a060a050a040a040a040a04006a0a030a030a020a0200680a010a01,0xa0f0a0f0a0e0a0d0a0d0a0d0a0d0a0c0a0c0a0b0a0b0a0a0a090a090a080a07,0xa180a180a180a170a170a160a150a140a130a130a130a120a120a110a100a10,0xa240a230a230a220a210a200a200a1f0a1f0a1e0a1d0a1c0a1b0a1b0a1a0a19,0xa300a2f0a2e0a2e0a2d0a2d0a2c0a2b0a2a0a290a290a280a280a270a260a25,0xa3e0a3d0a3d0a3c0a3b0a3a0a390a380a370a360a350a340a330a320a320a31,0xa4800ae0a470a470a460a450a450a440a430a430a420a410a410a400a400a3f,0xbc00bc0a4e00b900b900b800b80a4d00b500b400b40a4c0a4b00b10a4a0a49,0xa5100c700c600c600c50a500a4f00c200c100c000c000c000bf00be00be00bd,0xa5d0a5c0a5c0a5b0a5b0a5a0a590a580a570a560a550a540a530a520a520a51,0xa6b0a6a0a690a680a670a660a650a640a640a630a620a620a610a600a5f0a5e,0xa740a730a730a720a720a710a710a700a6f0a6f0a6e0a6e0a6d0a6c0a6c0a6b,0xa7e0a7e0a7d0a7c0a7b0a7b0a7a0a7a0a790a790a780a780a770a760a750a75,0xa860a860a850a850a850a840a840a830a830a820a810a810a800a7f0a7f0a7f,0xa900a900a8f0a8f0a8e0a8d0a8d0a8c0a8c0a8b0a8a0a8a0a8a0a890a880a87,0xa990a990a980a980a970a960a960a950a940a930a920a920a920a910a910a91,0xaa10aa10aa00a9f0a9f0a9e0a9d0a9d0a9d0a9c0a9c0a9c0a9c0a9b0a9a0a99,0xaa60aa60aa60aa50aa50aa50aa50aa30aa30aa40aa30aa30aa20aa20aa20aa1,0xaab0aab0aaa0aaa0aa90aa90aa90aa80aa80aa80aa80aa80aa70aa70aa60aa6,0xab20ab20ab10ab10ab00ab00aad0aaf0aae0aad0aac0aac0aac0aac0aac0aab,0xaba0aba0aba0ab90ab90ab80ab70ab60ab50ab50ab50ab40ab40ab40ab30ab2,0xac20ac20ac20ac10ac00ac00ac00abf0abf0abe0abd01370abc0abc0abb0abb,0x14a0148014801470ac7014601450ac601430ac50ac501420ac40ac40ac3013f,0x154015301520151015101500150014f014e0ac8014d014d014c014b014b014a,0x1640163016201610160015f015e0ac9015c015c015a01590158015701560155,0x17201720acc0170016f016e016d016c0acb016a016a01690aca016701660165,0x17f0acd017e017d017c017b017b017b017a0179017801770176017501740173,0xad3018b0ad2018a0ad1018901880ad00187018501850acf0183018101810ace,0xadc0adb0ada0ada0ad90ad80ad801920ad70ad601900ad5018f0ad40ad4018d,0xae80ae70ae60ae60ae50ae40ae40ae30ae30ae20ae10ae00adf0ade0add0adc,0xaf20af10af00aef0aef0aee0aee0aed0aed0aec0aec0aeb0aeb0aea0aea0ae9,0xafb0afa0af90af90af90af80af80af70af70af60af50af40af40af30af30af3,0xb030b030b020b020b020b010b000b000aff0aff0aff0afe0afe0afc0afd0afc,0xb0d0b0d0b0c0b0b0b0a0b0a0b0a0b090b080b080b070b060b050b050b050b04,0xb160b150b150b140b140b140b130b120b120b110b100b100b100b0f0b0f0b0e,0xb1e0b1e0b1d0b1c0b1c0b1c0b1b0b1b0b1b0b1a0b190b180b180b170b160b16,0xb260b260b260b250b250b230b240b230b220b210b210b200b200b200b1f0b1f,0xb310b300b2f0b2e0b2e0b2d0b2d0b2c0b2c0b2c0b2b0b2a0b2a0b290b280b27,0xb380b370b370b370b360b360b350b340b340b330b320b320b320b310b310b31,0xb420b420b410b400b3f0b3f0b3e0b3d0b3d0b3c0b3c0b3c0b3b0b3a0b390b38,0xb4c0b4c0b4b0b4b0b4a0b4a0b490b480b470b460b450b450b440b440b430b43,0xb560b560b550b550b540b530b530b520b520b510b510b500b4f0b4f0b4e0b4d,0xb620b620b610b610b600b5f0b5e0b5d0b5c0b5b0b5a0b5a0b590b580b580b57,0xb6c022b022a0b6b02280b6a0b69022502250b680b680b670b660b650b640b63,0x23a023902390238023702360235023402330232023202310230022e022e022d,0xb700247024602450b6f0244024302420b6e0240023f023e0b6d023c023c023b,0x255025402540253025202510250024f024f024e024d024c0b71024a024a0249,0x262026102610260025f025e025e025d025c025b025a02590258025702570256,0x2710270026f026e026d026d026c026b026a0269026802670266026502640263,0x27d027c027b027b027a02790278027702770276027502740273027202720271,0x288028702870287028602860285028502840283028202810280027f027f027e,0x292029202910290028f028f028f028e028d028d028d028c028b028a02890289,0xb750b750b740b740b740b730b720b720b720b72029302930293029302930292,0xb780b780b780b780b780b770b770b770b770b770b760b760b760b750b750b75,0xb7e0b7e0b7d0b7c0b7c0b7c0b7c0b7b0b7b0b7b0b7b0b7a0b7a0b7a0b790b78,0xb890b880b870b860b850b840b830b820b820b820b810b800b800b7f0b7f0b7f,0xb930b920b920b910b910b900b8f0b8e0b8e0b8d0b8c0b8c0b8b0b8a0b8a0b89,0xb9d0b9d0b9c0b9b0b9a0b990b990b980b980b970b960b960b950b950b940b93,0xba90ba80ba80ba70ba60ba50ba40ba30ba30ba20ba10ba00ba00b9f0b9e0b9e,0xbb50bb40bb40bb30bb20bb20bb10bb00baf0bae0bad0bad0bac0bab0baa0ba9,0xbc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bbb0bba0bb90bb80bb70bb6,0xbd00bcf0bce0bcd0bcc0bcc0bcb0bca0bca0bc90bc90bc80bc70bc60bc60bc5,0xbdb0bda0bd90bd80bd70bd70bd60bd50bd40bd40bd302f302f20bd20bd20bd1,0xbe00bdf030103000bde0bdd0bdd02fd02fd02fa02fb02fb02fc02fc02fc0bdc,0xbed0bec0beb0bea0be90be80be70be60be60be50be40be40be30be203060be1,0xbfb0bfa0bf90bf80bf70bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bee,0xc080c070c060c060c050c040c040c030c020c010c010c000bff0bfe0bfd0bfc,0xc160c160c150c140c130c130c120c110c100c0f0c0e0c0d0c0c0c0b0c0a0c09,0xc210c200c200c1f0c1e0c1d0c1d0c1c0c1c0c1b0c1a0c1a0c190c180c170c17,0xc2c0c2c0c2b0c2a0c290c290c280c270c270c250c260c250c240c230c230c22,0xc340c340c340c330c330c320c310c300c300c2f0c2f0c2e0c2d0c2d0c2d0c2c,0x35f035f0c37035f035f0c370c370c370c360c360c360c350c350c350c35035a,0x35f035f035f035f035f035f035f035f035f035f035f035f035f035f035f035f,0x36403630363036303630362036203610361036103610361036103610360035f,0x36b036a036a036a036903690368036803670366036603660365036503640364,0x373037303730372037103700370036f036e036e036e036d036d036d036c036b,0x37e037d037d037c037b037a037a037903790378037703760376037503740374,0xc3a038803880c390386038503850c380384038303830382038103800380037f,0x3980c440c440c430c4203940c410c4003910c3f0c3f0c3e0c3d038d0c3c0c3b,0xc4f0c4e03a50c4d0c4c0c4c0c4b0c4a03a00c49039e0c480c470c470c460c45,0x3b40c560c5603b20c5503b003b003ae0c5403ad0c530c5203ab03a90c510c50,0x3be0c570c5703bc03bb03ba03ba03b903b803b803b803b703b703b603b503b5,0xc610c600c600c5f0c5e0c5d0c5c0c5b03c60c5a0c5903c203c20c5803bf03bf,0xc6c0c6b0c6b0c6a0c6a0c690c680c680c670c660c660c650c640c630c620c62,0xc760c750c750c740c730c730c720c720c710c700c700c6f0c6f0c6e0c6d0c6d,0xc800c7f0c7f0c7e0c7d0c7c0c7c0c7b0c7a0c790c790c780c780c770c770c76,0xc8c0c8c0c8b0c8a0c8a0c890c880c870c870c860c850c850c840c830c820c81,0xc970c960c960c950c950c940c930c930c920c910c900c900c8f0c8e0c8e0c8d,0xc9f0c9e0c9e0c9d0c9d0c9d0c9c0c9c0c9b0c9b0c9a0c990c990c990c980c98,0x4160416041604150ca50ca50ca50ca40ca30ca30ca30ca20ca10ca10ca00ca0,0xca80ca80ca80ca70ca70ca60ca60ca604190419041904180418041804170417,0xcae0cae0cae0cad0cac0cac0cac0cac0cab0cab0cab0caa0ca90ca90ca90ca8,0xcb40cb40cb40cb30cb30cb30cb30cb20cb10cb10cb10cb00caf0caf0caf0caf,0xcba0cba0cba0cb90cb90cb90cb90cb80cb80cb70cb70cb70cb60cb60cb60cb5,0xcc20cc20cc20cc10cc00cbf0cbf0cbe0cbe0cbd0cbd0cbc0cbc0cbc0cbb0cbb,0xccb0ccb0ccb0cca0cc90cc90cc80cc80cc70cc70cc60cc60cc50cc40cc30cc3,0xcd50cd40cd40cd30cd20cd20cd10cd10cd00ccf0ccf0cce0cce0ccd0ccd0ccc,0x4500cdd044e044d044c0cdc0cdb044a0cda0cd90cd90cd80cd70cd70cd60cd5,0x45d045c045c045b045a04590459045804570456045504540453045204520451,0x46b046a046904680467046704660465046404630463046204610460045f045e,0x4780477047604750474047304730472047104700470046f046e046d046c046c,0x488048604860485048404830cdf04810cde047f047e047d047c047b047a0479,0x4920ce50ce504900ce4048f048f0ce3048d0ce20ce2048b0ce1048a048a0ce0,0xcf00cef0cee0ced0ced0cec0ceb0cea0cea0ce90ce80ce804940ce70ce60ce6,0xcf80cf80cf70cf70cf70cf60cf60cf50cf40cf30cf30cf20cf20cf10cf10cf0,0xcfe0cff0cfe0cfd0cfd0cfc0cfc0cfc0cfc0cfb0cfb0cfa0cfa0cf90cf90cf9,0xd060d050d050d040d040d030d030d030d030d020d020d020d020d010d010d00,0xd0c0d0c0d0c0d0a0d0a0d0b0d0a0d090d080d080d080d080d080d070d060d06,0xd100d100d100d0f0d0f0d0e0d0e0d0e04c604c604c604c604c504c50d0d0d0c,0xd160d160d160d150d150d150d150d140d140d130d120d120d110d110d110d10,0xd1d0d1d0d1c0d1b0d1b0d1b0d1a0d1a0d190d190d190d180d180d180d170d17,0xd260d260d250d240d230d220d220d220d210d210d210d200d200d200d1f0d1e,0xd310d310d300d2f0d2e0d2d0d2d0d2c0d2b0d2a0d2a0d290d270d280d270d26,0xd3a0d390d390d390d380d370d370d360d360d350d340d340d330d330d320d32,0xd450d440d440d430d430d420d410d400d3f0d3f0d3f0d3e0d3d0d3d0d3c0d3b,0xd500d4f0d4e0d4d0d4c0d4c0d4b0d4b0d4a0d490d490d480d470d470d460d46,0xd5b05150d5a0d590d580d570d570d560d550d550d540d530d530d520d520d51,0x520051f051e0d600d60051c051b0d5f0d5f0d5e05180d5d0d5c0d5b]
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

def localPhase3 : Phase := ⟨366,73,1472,64⟩
def refs3 : Array ℕ := #[0x52d0d650d64052a0d63052805280d620526052505250d610523052305220521,0xd720d710d700d6f0d6f0d6e0d6d0d6d0d6c0d6b05330d6a0d690d680d670d66,0xd7e0d7e0d7d0d7d0d7c0d7b0d7b0d7a0d790d780d77053f0d760d750d740d73,0xd8c0d8c0d8b0d8a0d890d880d870d860d850d840d840d830d820d810d800d7f,0xd970d970d960d960d950d940d930d920d920d910d910d900d8f0d8f0d8e0d8d,0xd9f0d9e0d9e0d9e0d9d0d9d0d9d0d9c0d9c0d9b0d9a0d9a0d990d980d980565,0x5770da50576057605760da40da405740da30da305720da20da10da00d9f0d9f,0x57d057d057c057c057c057c057c057c057a057a057a057a057a057805770577,0x58005800580058005800580057f057f057f057e057e057e057e057d057d057d,0xda80da80da705820582058205820582058205820da60da6058005800da60580,0xdad0dad0dac0dab0daa0daa0daa0daa05870da90da90da90da905850da80da8,0xdb50db50db50db40db40db40db30db20db20db10db10db00daf0daf0daf0dae,0xdbf0dbf0dbf0dbe0dbe0dbd0dbc0dbb0dba0dba0db90db80db80db70db60db6,0xdcb0dca0dc90dc80dc70dc60dc60dc50dc50dc40dc40dc30dc20dc20dc10dc0,0xdd60dd50dd40dd40dd30dd30dd20dd10dd00dcf0dcf0dce0dce0dcd0dcd0dcc,0xdde0ddd0ddd0ddc071107100710070f070e070d0ddb0dda0dd90dd80dd80dd7,0xdeb05c90dea0de90de80de70de60de50de40de40de30de20de20de10de00ddf,0x5d605d60df205d405d405d305d30df105d005cf0df00def0dee05cc0ded0dec,0xdf405e105e005e005df0df30df305dd05dc05db05db05db05da05d905d805d7,0xe000dff0dff0dfe0dfe0dfd0dfc0dfb0dfa0df90df80df70df60df50df50df4,0xe0d0e0c0e0b0e0b0e0a0e090e080e070e070e060e050e050e040e030e020e01,0xe170e160e160e150e150e140e140e130e120e110e100e100e0f0e0e0e0e0e0d,0xe210e210e200e1f0e1e0e1e0e1d0e1d0e1c0e1c0e1b0e1b0e1a0e190e180e18,0xe290e290e280e280e280e270e270e260e260e250e240e240e230e220e220e22,0xe330e330e320e320e310e300e300e2f0e2f0e2e0e2d0e2d0e2d0e2c0e2b0e2a,0xe3c0e3c0e3b0e3b0e3a0e390e390e380e370e360e350e350e350e340e340e34,0xe430e430e430e420e420e410e400e400e400e3f0e3f0e3f0e3f0e3e0e3d0e3c,0xe480e480e480e470e470e470e470e460e460e460e450e450e440e440e440e43,0xe4d0e4d0e4d0e4d0e4c0e4c0e4b0e4a0e4a0e4a0e4a0e4a0e490e490e480e48,0xe540e530e520e520e510e510e4f0e4f0e500e4f0e4e0e4e0e4e0e4e0e4e0e4d,0xe5a0e5a0e5a0e590e590e590e580e570e560e560e560e550e550e550e550e54,0xe630e630e630e620e610e610e610e600e600e5f0e5f0e5e0e5d0e5c0e5b0e5b,0x65c065a065a06590e67065806580e6606560e650e6506550e640e640e640653,0x665066506640663066306620662066106600e68065f065f065e065d065d065c,0x6740673067206710670066f066f0e69066d066d066b066a0669066806670666,0x17201720acc0170016f016e016d016c0acb016a016a06770e6a016701670675,0x67a0e6b017e06790678017b017b017b017a0179017801770176017501740173,0xe7206860e7106850e70068406830e6f06820e6e06800e6d067e067c067c0e6c,0xe7d0e7c0e7b0e7b0e7a0e790e78068e0e770e76068c0e75068b0e740e730688,0xe890e880e870e870e860e850e850e840e840e830e820e810e800e7f0e7e0e7d,0xe930e920e920e910e910e900e8f0e8e0e8e0e8d0e8d0e8c0e8c0e8b0e8b0e8a,0xe9b0e9b0e9a0e9a0e9a0e990e990e980e980e970e960e950e950e940e940e94,0xea40ea40ea30ea30ea30ea20ea10ea00e9f0e9e0e9e0e9d0e9d0e9c0e9c0e9c,0xeae0eae0ead0eac0eab0eab0eab0eaa0ea90ea90ea90ea80ea70ea70ea60ea5,0xeb70eb60eb60eb50eb50eb50eb40eb30eb30eb20eb10eb10eb10eb00eb00eaf,0xebd0ebd0ebc0ebb0ebb0ebb0eba0eba0eba0eb90eb90eb80eb80eb80eb70eb7,0xec50ec50ec50ec40ec40ec20ec30ec20ec10ec00ec00ebf0ebf0ebf0ebe0ebe,0xed00ecf0ece0ecd0ecd0ecc0ecc0ecb0ecb0ecb0eca0ec90ec90ec80ec70ec6,0xed70ed60ed60ed60ed50ed50ed40ed30ed30ed20ed10ed10ed10ed00ed00ed0,0xee10ee10ee00edf0ede0ede0edd0edc0edc0edb0edb0edb0eda0ed90ed80ed7,0xee90ee90ee80ee80ee70ee70ee60ee60ee50ee50ee40ee40ee30ee30ee20ee2,0x5b405b40ef30ef30ef20ef10ef10ef00ef00eef0eee0eed0eec0eeb0eeb0eea,0xefc0efc0efb0efb0efa0ef90ef80ef70ef60ef60ef50ef505b70ef40ef405b5,0xf06072107210f05071f0f040f03071c071c0f020f010f000eff0efe0efe0efd,0x7310730072f072e072d072c072b072a072907280728072707260f0707240723,0xf0b073d073d073c0f0a073b073a07390f090737073607350f08073307330732,0x74a074907490748074707460746074507450744074307420f0c07400740073f,0x7580757075607550754075307530752075107500750074f074e074d074c074b,0x76707660765076407630763076207610760075f075e075d075c075b075a0759,0x772077107700770076f076e076e076d076d076c076b076a0769076807680767,0x77e077d077c077c077b077b077a077a07790778077807770776077507740773,0x788078807870786078507840784078307820782078207810780077f077f077f,0xf100f100f0f0f0f0f0f0f0e0f0d0f0d0f0d0f0d078907890789078907890788,0xf120f120f120f120f12079507950795079507950f110f110f110f100f100f10,0xf180f180f180f170f170f170f170f160f160f160f150f140f140f130f130f12,0xf220f210f200f200f1f0f1f0f1e0f1d0f1d0f1d0f1c0f1b0f1b0f1a0f190f19,0xf2d0f2c0f2b0f2a0f2a0f290f290f280f280f270f260f260f250f240f230f22,0xf370f370f360f350f340f330f330f320f320f310f300f300f2f0f2f0f2e0f2d,0xf420f410f400f3f0f3e0f3d0f3c0f3b0f3b0f3a0f3a0f390f390f390f380f38,0xf4e0f4d0f4c0f4b0f4a0f4a0f490f480f470f460f450f450f440f430f430f42,0xf5a0f590f580f570f560f550f540f530f52099f099f099e0f510f500f500f4f,0xf660f650f640f630f620f620f610f600f600f5f0f5f0f5e0f5d0f5c0f5c0f5b,0xf700f6f0f6f0f6e0f6d0f6d0f6c0f6b0f6a0f6a0f6907ed07ec0f680f680f67,0xf750f7407fb07fa0f730f720f7207f707f707f607f407f407f507f500000f71,0xf820f810f810f800f7f0f7e0f7d0f7c0f7c0f7b0f7a0f7a0f790f780f770f76,0xf900f8f0f8e0f8d0f8c0f8c0f8b0f8a0f890f880f870f860f850f840f830f83,0xf9e0f9d0f9c0f9c0f9b0f9a0f990f980f970f960f960f950f940f930f920f91,0xfad0fad0fac0fab0faa0fa90fa80fa70fa60fa50fa40fa30fa20fa10fa00f9f,0xfb80fb70fb70fb60fb50fb40fb40fb30fb30fb20fb10fb10fb00faf0fae0fae,0xfc20fc20fc10fc00fbf0fbf0fbe0fbd0fbd0fbc0fbc0fbc0fbb0fbb0fba0fb9,0xfc90fc90fc90fc80fc80fc70fc60fc60fc60fc50fc50fc40fc30fc30fc30fc2,0x85608560856085608560856085608560fcb0fcb0fcb0fca0fca0fca0fca0853,0x857085708570857085708570857085708570857085608570857085608560856,0x85b085a085a085a085a08590859085808580858085808580858085808580857,0x8620861086108610860086008600860085f085e085e085e085d085d085c085b,0x86b086a086a0869086808670867086608650865086508640864086408630862,0x8770876087608750874087308730872087208710870086f086f086e086d086c,0xfce088108810fcd087f087e087e0fcc087d087c087c087b087a087908790878,0x89008f108f108f008ef088c0fd308ed08890fd20fd20fd10fd008850fcf0fcf,0xfde0fdd089c0fdc0fdb0fdb0fda0fd908980fd808960fd70fd60fd60fd50fd4,0x4620fe40fe408a60fe308a508a508a30fe208a20fe10fe008a0089f089f0fdf,0x8aa0fe50fe508a908a804690469046804670467046704650465046408a708a7,0xfef0fee0fee0fed0fec0feb0feb0fea08b10fe90fe808ae08ae0fe70fe608ab,0xffa0ff90ff90ff80ff80ff70ff60ff60ff50ff40ff40ff30ff20ff10ff00ff0,0x100410031003100210011001100010000fff0ffe0ffe0ffd0ffd0ffc0ffb0ffb,0xc80100b100b0c7e0c7d100a100a100910081007100710061006100510051004,0xc8c0c8c0c8b0c8a0c8a0c890c880c870c870c860c850c850c840c830c810c81,0xc970c960c960c950c950c940c930c930c920c910c900c900c8f0c8e0c8e0c8d,0xc9f0c9e0c9e0c9d0c9d0c9d0c9c0c9c0c9b0c9b0c9a0c990c990c990c980c98,0x4160416041604150ca50ca50ca50ca40ca30ca30ca30ca20ca10ca10ca00ca0,0xca80ca80ca80ca70ca70ca60ca60ca604190419041904180418041804170417,0xcae0cae0cae0cad0cac0cac0cac0cac0cab0cab0cab0caa0ca90ca90ca90ca8,0xcb40cb40cb40cb30cb30cb30cb30cb20cb10cb10cb10cb00caf0caf0caf0caf,0xcba100c0cba0cb90cb90cb90cb90cb80cb80cb70cb70cb70cb60cb60cb60cb5,0x101410141014101310121011101110101010100f100f0cbc0cbc100e100d0cbb,0x101d101d101d101c101b101b101a101a10191019101810181017101610151015,0x88c102510250889102410241023102310221021102110201020101f101f101e,0x8f808f608f608f508f4102a10290893089210281027088f088e088e1026088c,0x903090209020901090008ff08ff03aa08fe08fd08fc03a608fb08fa08fa08f9,0x3bb090803ba03b903b803b8090703b703b60906090603b403b30905090403b1,0x9160915091409130912091109110910090f090e090e090d090c090b090a0909,0x925102c0923092209210920091e091e102b091c091c091b091a091909180917,0x92f10321032092d1031092c092c1030092a102f102f0928102e09270927102d,0x103d103c103b103a103a10391038103710371036103510350931103410331033,0x10451045104410441044104310431042104110401040103f103f103e103e103d,0x104c104c104c104b104b104a104a104a104a1049104810471047104610461046,0x105410531052105110511050105010501050104f104f104f104f104e104e104d,0x1059105910591058105810581058105710561056105610561056105510541054,0x105e105e105e105d105d096509650965096309630963105c105b0962105a1059,0x106410641064106310631063106310621062106110601060105f105f105f105e,0x106b106b106b106a106a10691068106810671067106710661066106610651065,0x10741074107310721071107010701070106f106f106f106e106e106e106d106c,0x107e107d107c107b107a10791079107810771076107610761075107510751074,0x108810871087108710861085108510841084108310821082108110811080107f,0x10921091109110901090108f108f108e108d108d108d108c108b108b108a1089,0x109b109a109a1099109810981097109710961095109507d61094109410931093,0x10a709af10a610a510a410a310a310a210a110a110a0109f109f109e109d109c,0x521052109ba09b909b810ac10ac09b609b510ab10ab10aa09b210a910a810a7]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  · have hR0_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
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
