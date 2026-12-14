import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
  | 0 => #[0x3f2200,0x402200,0xe000e402101,0x190019402102,0x3e003e412103,0x440044412104,0x4b004a412105,0x61005f422106,0x670065422107,0x780076432108,0x7e007b432009,0x84008043200a,0x8e008a44200a,0x93008f44200b,0xa2009c45200c,0xa700a145200d,0xad00a645200e,0xb400ad46200e,0xba00b246200f,0xc700be472010,0xcc00c1471f11,0xd800cd482012,0xdd00d0481f13,0xe300d6491f13,0xe800da491f14,0xf300e44a1f15,0xf900e84a1f16,0x10400f14b1f17,0x10900f54b1f18,0x10e00fa4c1f18,0x11400fd4c1f19,0x11e01064d1f1a,0x12301094d1f1b,0x127010b4e1e1b,0x12c010f4e1e1c,0x13601164f1e1d,0x13b01194f1e1e,0x13f011d501e1e,0x1450120501e1f,0x14e0126511e20,0x1540129511e21,0x157012d521e21,0x15d012f521e22,0x15f012f531d22,0x1650131531d23,0x16e0136541d24,0x176013b551d25,0x17c013d551d26,0x17f013f561d26,0x1840141561d27,0x1880143571d27,0x18d0145571d28,0x1960148581d29,0x1940142581c29,0x19c0145591c2a,0x1a20146591c2b,0x1a501475a1c2b,0x1aa01485a1c2c,0x1ad01495b1c2c,0x1b201495b1c2d,0x1b5014a5c1c2d,0x1ba014b5c1c2e,0x1bd014b5d1c2e,0x1c001435d1b2f]
  | 1 => #[0x1c301445e1b2f,0x1c801445e1b30,0x1cb01445f1b30,0x1d001445f1b31,0x1d80144601b32,0x1e00144611b33,0x1e50144611b34,0x1e50146621a34,0x1ed014b631a35,0x1f40150641a36,0x1f90150641a37,0x1fb0154651a37,0x2000154651a38,0x2000159661938,0x2050159661939,0x207015e671939,0x20c015e67193a,0x20e016268193a,0x213016268193b,0x215016669193b,0x212016669183b,0x216016669183c,0x219016b6a183c,0x21d016b6a183d,0x21f016f6b183d,0x220016f6b173e,0x22201736c173e,0x21e01736c163e,0x22601736c173f,0x22201736c163f,0x21e01736c153f,0x21c016f6b153f,0x214016f6b143e,0x212016b6a143e,0x20e016b6a143d,0x207016669133d,0x203016669133c,0x201016268133c,0x1fd016268133b,0x1fb015e67133b,0x1f6015e67133a,0x1f0015966123a,0x1ec0159661239,0x1e90154651239,0x1e30150641238,0x1dc014b631237,0x1d8014b631137,0x1d20146621136,0x1ce0146621135,0x1cb0141611135,0x1c4013d601134,0x1c0013d601034,0x1bd01385f1133,0x1b301325e1032,0x1ac012d5d1031,0x1a501285c1030,0x19d01235b102f,0x19a01235b0f2f,0x19601235b0f2e,0x193011d5a0f2e,0x18e011d5a0f2d,0x18b0118590f2d,0x1870118590f2c,0x1840112580f2c]
  | 2 => #[0x1800112580f2b,0x17c010c570f2b,0x178010c570f2a,0x1700106560f29,0x16d0106560e29,0x1650100550e28,0x15e00fa540e27,0x15900fa540e26,0x15600f4530e26,0x15100f4530e25,0x14600ed520d24,0x14900ed520e24,0x14500ed520e23,0x13e00e7510d23,0x13a00e7510d22,0x13600e0500d22,0x13200e0500d21,0x12900d94f0d20,0x12500d94f0d1f,0x12000d14e0d1f,0x11c00d14e0d1e,0x11500ca4d0c1e,0x11100ca4d0c1d,0x10c00ca4d0c1c,0x10300c24c0c1b,0xfa00b94b0c1a,0xf600b94b0c19,0xf000b14a0c19,0xec00b14a0c18,0xe200a8490c17,0xde00a8490c16,0xdc00a8490b16,0xd1009e480b15,0xcd009e480b14,0xc20096470b13,0xbe0096470b12,0xb20092460b11,0xb1008a460a11,0xae0091460b10,0xa2008a450b0f,0xa00085450a0f,0x9c0084450a0e,0x93007e440a0e,0x8f007c440a0d,0x8a007a440a0c,0x7c006f430a0b,0x77006d430a0a,0x73006a430a09,0x66005d420909,0x61005a420908,0x5d0057420907,0x590054420906,0x480044410906,0x430040410905,0x3f003d410904,0x3a0039410903,0x1d001c400903,0x140014400902,0xb000b400901,0xb000b400801,0x400800,0x3f0800,0x3f0801,0x3f0802]
  | 3 => #[0x3e0803,0x3e0703,0x3e0804,0x3e0805,0x3e0705,0x3e0706,0x3d0707,0x3d0708,0x3d0709,0x3d070a,0x3d070b,0x3d060b,0x3c060c,0x3c060d,0x3c060e,0x3c060f,0x1100053c0610,0x2700153c0611,0x35001f3c0612,0x4100263c0613,0x39001e3c0513,0x4400243c0514,0x4d002a3c0515,0x56002e3c0516,0x5e00323c0517,0x6500353c0518,0x5d002a3c0418,0x64002c3c0419,0x7700343d041a,0x7d00353d041b,0x8300353d041c,0x8900363d041d,0x8e00373d041e,0x9400373d041f,0x9d00393e041f,0x97002b3e0320,0x9b002b3e0321,0xa0002b3e0322,0xac002c3f0323,0xb0002c3f0324,0xa0001d3f0224,0xb4002c3f0325,0xbf002c400326,0xad001d400226,0xb0001d400227,0xb90038410228,0xbc0038410229,0xc3004f42022a,0xa1004f42012b,0xa6006143012c,0xa6006143012d,0xa9007044012d,0xaa007044012e,0x7d007d45002e,0xac007d45012f,0xac007d450130,0x7d007d450030,0x890089460030,0x890089460031,0x940094470031,0x940094470032,0x9e009e480033,0xa800a8490034,0xa800a8490035]
  | 4 => #[0xb100b14a0035,0xb100b14a0036,0xb900b94b0036,0xc200c24c0036,0xc200c24c0037,0xca00ca4d0038,0xd100d14e0039,0xd900d94f0039,0xd900d94f003a,0xe000e050003a,0xe000e050003b,0xe700e751003b,0xed00ed52003b,0xed00ed52003c,0xf400f453003c,0xfa00fa54003d,0x100010055003d,0x106010656003d,0x106010656003e,0x10c010c57003e,0x112011258003e,0x118011859003e,0x118011859003f,0x11d011d5a003f,0x12301235b003f,0x12801285c003f,0x12d012d5d003f,0x13201325e003f,0x13801385f003f,0x13d013d60003e,0x141014161003e,0x141014161003d,0x141014161003c,0x146014662003c,0x146014662003b,0x146014662003a,0x1460146620039,0x1460146620038,0x1460146620037,0x1460146620036,0x1460146620035,0x1410141610035,0x1410141610034,0x1410141610033,0x1410141610032,0x13d013d600032,0x13d013d600031,0x13d013d600030,0x13801385f002f,0x13801385f002e,0x13201325e002d,0x13201325e002c,0x12d012d5d002b,0x12d012d5d002a,0x12801285c0029,0x12301235b0028,0x12301235b0027,0x11d011d5a0126,0x11d011d5a0025,0x1180118590125,0x1180118590124,0x1120112580123,0x1120112580122,0x10c010c570121]
  | 5 => #[0x1060106560220,0x106010656021f,0x100010055021e,0xfa00fa54021d,0xf400f453021c,0xf400f453021b,0x10100f453031b,0xfb00ed52031a,0xed00ed520219,0xf500e7510319,0xf300e7510318,0xee00e0500318,0xec00e0500317,0xea00e0500316,0xe500d94f0316,0xe300d94f0315,0xdb00d14e0314,0xe000d14e0414,0xd800ca4d0413,0xd500ca4d0412,0xcf00c24c0412,0xcd00c24c0411,0xc600b94b0411,0xc400b94b0410,0xbb00b14a040f,0xb800b14a040e,0xae00a849040d,0xa4009e48040c,0xa6009e48050c,0xa3009e48050b,0x98009447050a,0x90008946050a,0x8d0089460509,0x8a0089460508,0x80007d450508,0x7e007d450507,0x710070440606,0x610061430605,0x610061430604,0x50004f420604,0x4f004f420603,0x380038410602,0x380038410601,0xa000a400601,0x400600,0x3f0600,0x3f0700,0x3e0701,0x3d0701,0x3d0702,0x3c0703,0x3b0704,0x3b0705,0x3a0705,0x3a0806,0x390807,0x390708,0x380808,0x380809,0x37080a,0x37080b,0x36080c,0x35080d,0x35090d]
  | 6 => #[0x34090e,0x34090f,0x330910,0x330911,0x320912,0x310913,0x310914,0x300914,0x300915,0x300a15,0x2f0a16,0x2f0a17,0x2e0a17,0x2e0a18,0x2e0a19,0x2d0a1a,0x2d0b1b,0x2c0b1c,0x2c0a1c,0x2c0b1d,0x2b0b1e,0x2b0b1f,0x2a0b20,0x2a0b21,0x2a0c22,0x290c22,0x290c23,0x290c24,0x290c25,0x280c25,0x280c26,0x280c27,0x270c28,0x270d28,0x25000a270d29,0x43001a270d2a,0x570028270d2b,0x680033270d2c,0x800045270e2d,0x74003c260e2d,0x78003c260d2e,0x820045260e2e,0x8e004e260e2f,0x9a0055260e30,0xa5005c260e31,0xb7006b260f32,0xc10070260f33,0xc90076270f33,0xd2007b270f34,0xdb0080270f35,0xe40084270f36,0xeb008c271036,0xf90095281037,0x1020099281038,0x10a009c281039,0x10f00a0291039,0x11500a8291139,0x11d00ab29113a,0x11700a329103a,0x12200af2a113a,0x12a00b22a113b,0x12f00b52b113b,0x13600b72b113c,0x13c00bf2b123c]
  | 7 => #[0x14000c22c123c,0x14800c52c123d,0x14c00c72d123d,0x15700cc2e123e,0x16100d62f133e,0x16500d930133e,0x16c00da30133f,0x17000dc31133f,0x17400de32133f,0x17d00e933143f,0x18100ea34143f,0x18400ec35143f,0x18800ee36143f,0x18c00ef37143f,0x19100f837153f,0x19400f938153f,0x19800fb39153f,0x19200fa39153e,0x19500fb3a153e,0x19d01053b163e,0x19900fd3b153e,0x1a101063c163e,0x19b01053c163d,0x19e01073d163d,0x1a201083e163d,0x19c01073e163c,0x19f01083f163c,0x1a301113f173c,0x1a6011240173c,0x1a0011140173b,0x1a4011241173b,0x1a1011242173a,0x1a7011b43183a,0x1a1011a431839,0x19e011b441838,0x19c011b451837,0x199011b461836,0x19c0122461936,0x1960121461935,0x1990123471935,0x1930121471934,0x1910122481933,0x18b0120481932,0x185011f481931,0x18b0127491a31,0x1850125491a30,0x17f0124491a2f,0x18201264a1a2f,0x17c01244a1a2e,0x17701224a1a2d,0x17101204a1a2c,0x17101264b1b2b,0x16b01244b1b2a,0x16501214b1b29,0x15f011f4b1b28,0x159011c4b1b27,0x154011a4b1b26,0x14e01174b1b25,0x150011b4b1c25,0x14a01184b1c24,0x14401154b1c23,0x13e01124b1c22,0x139010f4b1c21,0x133010c4b1c20]
  | 8 => #[0x12d01084b1c1f,0x12901084b1d1e,0x12301044b1d1d,0x11e01004b1d1c,0x11300f94a1d1b,0x10e00f54a1d1a,0x10800f14a1d19,0x10200ed4a1d18,0xf800e4491d17,0xf800e6491e17,0xf300e2491e16,0xed00dd491e15,0xe800d9491e14,0xdc00cf481e13,0xd700cb481e12,0xd100c7481e11,0xc500bc471e10,0xc000b8471e0f,0xc100b8471f0f,0xbb00b4471f0e,0xb400ad461f0e,0xae00a8461f0d,0xa900a4461f0c,0x9c0097451f0b,0x960092451f0a,0x880084441f09,0x820080441f08,0x7d007b441f07,0x720070431f07,0x6d006b432006,0x680067432005,0x550054421f04,0x550054422004,0x500050422003,0x3e003e412003,0x390039412002,0x380038412001,0xe000e402001,0x402000,0x3f2000,0x3e2000,0x3e2001,0x3d2002,0x3d2102,0x3d2103,0x3c2104,0x3b2104,0x3b2105,0x3b2106,0x3a2107,0x392107,0x392108,0x382109,0x37210a,0x37220a,0x37220b,0x36220c,0x35220d,0x35220e,0x34220f,0x33220f,0x332210,0x322211,0x312212]
  | 9 => #[0x312312,0x302313,0x302314,0x2f2315,0x2e2316,0x2e2317,0x2d2317,0x2c2318,0x2c2319,0x2b231a,0x2a241b,0x2a241c,0x29231c,0x29241c,0x29241d,0x28241e,0x27241f,0x272420,0x262420,0x262421,0x252421,0x252422,0x260014252423,0x242423,0x390024242524,0xe0003232524,0x41002b232525,0x240011222525,0x4a0032222526,0x520038212527,0x69004d212528,0x5a003e202528,0x700052202529,0x7600571f252a,0x8c006b1f262b,0x8100601e262b,0x8f006b1e252c,0x8800651d262c,0x9800741d262d,0x9e00781c262e,0xae00851c262f,0xa5007d1b262f,0xb4008a1b2630,0xab00811a2630,0xb9008e1a2631,0xb10086192631,0xb5008a192731,0xc30096192732,0xd100a1192733,0xc9009a182733,0xd600a5182734,0xcf009e172734,0xdc00a9172735,0xe200ad162736,0xef00b7162737,0xe800b1152737,0xeb00b5152837,0xf800bf152838,0xf100b9142838,0xfe00c3142839,0xf800bd132839,0x10400c713283a,0x11000d013283b,0x10a00ca12283b]
  | 10 => #[0x10d00ce12293b,0x11600d312283c,0x11900d712293c,0x11300d211293c,0x11f00db11293d,0x11900d610293d,0x12500df10293e,0x12900e3102a3e,0x12e00e8112a3e,0x13900f0112a3f,0x13e00f5122a3f,0x14700fd132b3f,0x14300f9132a3f,0x14b0101142b3f,0x1500106152b3f,0x14600fe152b3e,0x14b0102162b3e,0x14e0106162c3e,0x152010a172c3e,0x157010f182c3e,0x14d0107182c3d,0x152010b192c3d,0x1470104192c3c,0x14c01081a2c3c,0x151010d1b2c3c,0x14a01091b2d3b,0x14e010d1c2d3b,0x14c01091c2c3b,0x15301111d2d3b,0x149010a1d2d3a,0x14e010e1e2d3a,0x14401071e2d39,0x149010b1f2d39,0x14d010f202d39,0x1440108202d38,0x148010d212d38,0x13e0105212d37,0x143010a222d37,0x13a0102222d36,0x141010a232e36,0x13c0107242e35,0x1370104252e34,0x13c0109262e34,0x1320101262e33,0x1380106272e33,0x12e00fe272e32,0x12900fc282e31,0x12f0100292e31,0x12500f9292e30,0x12100f62a2e2f,0x12300f92a2f2f,0x12800fe2b2f2f,0x11c00f42b2e2e,0x12400fb2c2f2e,0x11a00f32c2f2d,0x11f00f92d2f2d,0x11600f12d2f2c,0x11200ee2e2f2b,0x10e00ec2f2f2a,0x10a00ea302f29,0x10100e2302f28,0x10700e8312f28,0xfd00e0312f27,0xfa00de322f26]
  | 11 => #[0xf200d7323025,0xf800dd333025,0xee00d5333024,0xeb00d3343023,0xe800d2353022,0xdf00c9353021,0xdc00c8363020,0xd200bf36301f,0xd900c637301f,0xd000be37301e,0xc600b537301d,0xc400b438301c,0xc200b339301b,0xb900ab39301a,0xba00ac39311a,0xb800ab3a3119,0xaf00a33a3118,0xa5009a3a3117,0xae00a33b3117,0xa4009a3b3116,0x9a00913b3115,0x9a00913c3114,0x9000883c3113,0x86007f3c3112,0x8700803d3111,0x7d00773d3110,0x72006d3d310f,0x7500703e310e,0x6a00663e310d,0x60005d3e320c,0x5500523e320b,0x4800453e310a,0x4900463e320a,0x50004e3f3209,0x4500433f3208,0x3800373f3207,0x2a00293f3206,0x1800173f3205,0x3f3204,0x3f3203,0x3f3202,0x3f3201,0x3f3200,0x3f3302,0x3f3303,0x3f3304,0x1800173f3305,0x3e3306,0x1200103e3307,0x2b00293e3308,0x3b00393e3309,0x4900473e330a,0x31002f3d330a,0x42003f3d330b,0x50004d3d330c,0x5d00593d330d,0x5900553c330e,0x6600613c330f,0x64005e3b3310,0x70006a3b3311,0x7c00753b3312,0x7d00763b3412,0x7c00753a3413,0x8800803a3414]
  | 12 => #[0x88007f393415,0x94008a393416,0x9e0094393417,0x95008a383417,0xa00095383418,0xaa009e383419,0xa10095373419,0xac009f37341a,0xae00a136341b,0xb900aa36341c,0xb100a235341c,0xbb00ac35341d,0xc600b535341e,0xbe00ae34341e,0xc900b734341f,0xcc00b9333420,0xd600c2333421,0xcf00bb323421,0xdb00c6323522,0xdd00c7313423,0xde00c8313523,0xe200cb303524,0xec00d4303525,0xe600ce2f3525,0xf000d72f3526,0xf400d92e3527,0xf800dc2d3528,0x10200e52d3529,0xfc00df2c3529,0x10700e82c352a,0x10100e22b352a,0x10b00eb2b352b,0x10500e52a352b,0x11000ee2a352c,0x11400f129352d,0x11900f428352e,0x11e00f827352f,0x11800f226352f,0x12400fd263630,0x12f0106263631,0x12700fe253531,0x12400fc243631,0x12e0104243632,0x1340108233633,0x12e0103223633,0x139010b223634,0x1340106213634,0x13e010f213635,0x139010a203635,0x1440112203636,0x13f010e1f3636,0x14901161f3637,0x14401121e3637,0x13f010d1d3637,0x14a01151d3638,0x14501111c3638,0x14f01191c3639,0x14b01151b3639,0x155011d1b363a,0x15001181a363a,0x156011c19363b,0x152011818363b,0x15c012018363c,0x158011c17363c]
  | 13 => #[0x15a011f17373c,0x153011816363c,0x155011b16373c,0x160012316373d,0x15b011f15373d,0x162012314373e,0x15d011f13373e,0x158011a12373e,0x163012312373f,0x15f011e11373f,0x15a011a10373f,0x15d011d10383f,0x14f011110373e,0x151011510383e,0x146010b10383d,0x14b011011383d,0x13f010711383c,0x144010c12383c,0x139010212383b,0x13e010713383b,0x13200fe13383a,0x12c00f9143839,0x12000ef143838,0x12500f5153838,0x11900eb153837,0x11300e6163836,0x10600db163835,0x10c00e1173835,0x10000d7173834,0x10600dc183834,0xf900d2183833,0xf300cd193832,0xe600c2193831,0xed00c81a3831,0xdf00bd1a3830,0xe600c31b3830,0xdb00ba1b392f,0xd300b31c382e,0xc700a91c392d,0xce00b01d392d,0xbe00a11d382c,0xc000a31d392c,0xc800ab1e392c,0xba009e1e392b,0xb300991f392a,0xa4008b1f3929,0xad0094203929,0x9d0085203928,0x96007f213927,0x8f007a223926,0x890074233925,0x760063233924,0x82006f243924,0x6f005c243923,0x670056253922,0x4e003f253921,0x60004f263921,0x580049273920,0x41002d27391f,0x3e002b28391e,0x49003b29391e,0x3b002929391d,0x37002629391c,0x3700262a391c]
  | 14 => #[0x3400242b391b,0x3000212b391a,0x2c001e2c3919,0x2c001e2d3919,0x28001b2d3918,0x2300182d3917,0x2300182e3917,0x1f00152f3916,0x1a00122f3915,0x1a0012303915,0x15000e303914,0x15000e313914,0x10000b313913,0xa0007323912,0x40003333911,0x333910,0x343910,0x34390f,0x35390e,0x35390d,0x36390d,0x36390c,0x37390c,0x37390b,0x38390a,0x393909,0x393908,0x3a3908,0x3a3907,0x3b3906,0x3b3905,0x3c3904,0x3d3903,0x3d3902,0x3e3901,0x3f3900,0x403900,0xf000f403901,0x3a003a413902,0x400040413903,0x580057423904,0x5e005d423905,0x650064423906,0x710070433906,0x770076433907,0x7e007c433908,0x880086443908,0x8e008c443909,0x95009244390a,0xa400a145390b,0xaa00a745390c,0xb100ad45390d,0xbe00ba46390e,0xc500c046390f,0xcc00c6463910,0xd200cc463911,0xd800d2473911,0xdf00d8473912,0xe600de473913,0xec00e4473914,0xf300ea473915,0xff00f5483916,0x10600fb483917,0x10d0101483918]
  | 15 => #[0x1130107483919,0x11a010c48391a,0x121011248391b,0x126011749391b,0x128011848391c,0x133012249391d,0x13a012849391e,0x141012e49391f,0x1480133493920,0x14f0139493921,0x156013e493922,0x15d0144493923,0x1590140483923,0x164014a493924,0x167014c483925,0x16e0151483926,0x1750157483927,0x17c015c483928,0x1830162483929,0x180015e473929,0x187016447392a,0x18e016947392b,0x195016f47392c,0x19d017447392d,0x199017146392d,0x1a1017646392e,0x1a8017b46392f,0x1a5017845392f,0x1ac017e453930,0x1b40183453931,0x1b00180443931,0x1b80185443932,0x1bc0188433933,0x1c4018d433934,0x1bf0188423834,0x1c8018f423935,0x1c7018d423835,0x1cb018f413836,0x1cd0192413936,0x1d40197413937,0x1d30194413837,0x1d00192403837,0x1d80197403838,0x1d401943f3838,0x1d901963e3839,0x1dd01983d383a,0x1da01953c383a,0x1e2019a3c383b,0x1de01973b383b,0x1e3019a3a383c,0x1e0019739383c,0x1e8019c39383d,0x1e4019938383d,0x1e1019637383d,0x1e9019b37383e,0x1e6019936383e,0x1e3019635383e,0x1df019334383e,0x1e8019834383f,0x1e4019533383f,0x1e1019332383f,0x1de019031383f,0x1da018d30383f,0x1d7018a2f383f]
  | 16 => #[0x1d401872e383f,0x1ce01812d373f,0x1d001842d383f,0x1cb017e2c373f,0x1c7017b2b373f,0x1be01762b373e,0x1bb01722a373e,0x1b7016f29373e,0x1ae016929373d,0x1ab016628373d,0x1a7016327373d,0x19e015c27373c,0x19a015926373c,0x191015226373b,0x18d014e25373b,0x183014825373a,0x17a0141253739,0x176013d243739,0x16c0136243738,0x166012f233638,0x162012e243737,0x1520120233636,0x1480118233635,0x13e0110233634,0x12900ff233632,0x11f00f7233631,0x11400ee233630,0x10900e423362f,0xfe00db23362e,0xf800d724362d,0xed00cd24362c,0xe100c324362b,0xd400b824362a,0xdc00bf25362a,0xcf00b4253629,0xc000a6253528,0xc200a9253628,0xbd00a5263627,0xae0096263526,0x9f0089263525,0x9a0085273524,0x8a0076273523,0x840072283522,0x720061283521,0x6d005c293520,0x57004829351f,0x5100422a351e,0x3200262a351d,0x28001d2b351c,0x1d00132c351b,0x15000e2c351a,0x11000b2d3519,0xc00082d3518,0x500032d3418,0x800052e3517,0x2f3416,0x2f3415,0x303414,0x303413,0x313413,0x313412,0x323411,0x323410,0x33340f]
  | 17 => #[0x34340f,0x34340e,0x34340d,0x35340d,0x36340c,0x36340b,0x37340a,0x383409,0x383408,0x393407,0x3a3407,0x3a3406,0x3a3305,0x3b3305,0x3c3304,0x3c3303,0x3d3302,0x3e3301,0x3e3300,0x3f3300,0x403300,0xf000f403301,0x380038413301,0x3a003a413302,0x520051423303,0x570057423304,0x6a006a433305,0x760075443305,0x7b007a443306,0x8b0089453307,0x990097463308,0x9e009c463309,0x9e009c463209,0xac00a947320a,0xb100ae47320b,0xb800b548320b,0xbe00ba48320c,0xca00c649320d,0xd000cb49320e,0xd600d14a320e,0xdc00d64a320f,0xe200dc4b320f,0xe700e14b3210,0xf200eb4c3211,0xfd00f54d3212,0x10300fa4d3213,0x10800ff4e3213,0x10e01044e3214,0x11301094e3215,0x118010d4f3215,0x11e01124f3216,0x1220116503116,0x128011b503217,0x1320124513218,0x1370128513119,0x141013052311a,0x14b013953311b,0x151013d53311c,0x15a014654311d,0x160014a54311e,0x16a015255311f,0x173015a563120,0x179015e563121,0x1820165573122]
  | 18 => #[0x188016a573123,0x18c016d583123,0x1920171583124,0x19a0176593025,0x1a0017a593026,0x1a901815a3027,0x1af01855a3028,0x1b201875b3028,0x1b8018b5b3029,0x1be018f5b302a,0x1c101915c302a,0x1c701955c302b,0x1cd01985c302c,0x1d0019b5d302c,0x1d6019e5d302d,0x1dc01a15d302e,0x1e501a75e302f,0x1e101a25d2f2f,0x1e901a75e2f30,0x1f001aa5e2f31,0x1f801af5f2f32,0x1fe01b25f2f33,0x20501b45f2f34,0x20b01b75f2f35,0x20901b35f2e35,0x21101b95f2f36,0x21301bb602f36,0x21801ba602e37,0x21501b85f2e37,0x21e01bc602e38,0x21c01ba5f2e38,0x22201bc5f2e39,0x22401be602e39,0x22801be5f2e3a,0x22e01c05f2e3b,0x22c01bc5f2d3b,0x23301be5f2d3c,0x23001bc5e2d3c,0x23601be5e2d3d,0x23401bd5d2d3d,0x23a01bf5d2d3e,0x23801bd5c2d3e,0x23601b95c2c3e,0x23401b75b2c3e,0x23a01b95b2c3f,0x23801b85a2c3f,0x23501b7592c3f,0x23301b5582c3f,0x23101b0582b3f,0x23001b4572c3f,0x22e01af572b3f,0x22c01ae562b3f,0x22901ad552b3f,0x22101a9542b3e,0x21e01a8532b3e,0x21a01a2522a3e,0x21c01a7522b3e,0x211019e512a3d,0x20e019d502a3d,0x20b019b4f2a3d,0x20501994f2a3c,0x20201974e2a3c,0x1f901934d2a3b,0x1f7018f4d293b]
  | 19 => #[0x1f601914c2a3b,0x1ee018a4c293a,0x1eb01894b293a,0x1e101844a2939,0x1df0182492939,0x1d8017f492938,0x1d5017d482938,0x1ce017a482937,0x1cb0177472937,0x1c20170472836,0x1c10172462936,0x1b9016b462835,0x1b60168452835,0x1af0165452834,0x1ac0162442834,0x1a5015f442833,0x19b0158432832,0x1970155422832,0x1900151422831,0x189014d422830,0x1840147412730,0x17d014341272f,0x172013b40272e,0x16b013740272d,0x16701333f272d,0x160012f3f272c,0x159012a3f272b,0x15401263e272b,0x14d01213e272a,0x146011c3e2729,0x13f01153d2629,0x13801103d2628,0x131010a3d2627,0x12901053d2626,0x12401003c2626,0x11c00fb3c2625,0x11500f53c2624,0x10d00ef3c2623,0x10500e93c2622,0xfe00e13b2522,0xf800dd3b2621,0xee00d53b2520,0xe600ce3b251f,0xde00c83b251e,0xcf00ba3a251d,0xc600b33a251c,0xbd00ab3a251b,0xb400a33a251a,0xab009b3a2519,0xa000923a2418,0x9700893a2417,0x8d00803a2416,0x8200773a2415,0x77006d3a2414,0x6c00623a2413,0x5f00573a2412,0x6e00653b2412,0x62005a3b2411,0x54004d3b2310,0x55004e3b2410,0x4600403b240f,0x34002e3b230e,0x1900153b230d,0x3b230c]
  | 20 => #[0x3b230b,0x3c230a,0x3c2309,0x3c2308,0x3d2307,0x3d2306,0x3d2206,0x3d2205,0x3d2204,0x3e2203,0x3e2202,0x3e2201,0x3f2201,0x390039412102,0x5b005a422105,0x730071432107,0x830080442108,0x880085442009,0x96009345200a,0x9c009745200b,0xa900a446200c,0xaf00a946200d,0xbc00b447200e,0xc100b947200f,0xcd00c4482010,0xd200c8481f11,0xde00d3492012,0xe900dc4a1f13,0xee00e04a1f14,0xf900e94b1f15,0xfe00ed4b1f16,0x10300f24c1f16,0x10900f64c1f17,0x11300fe4d1f18,0x11801024d1f19,0x11d01064e1f19,0x122010a4e1f1a,0x12c01114f1f1b,0x12b010f4f1e1b,0x1350117501e1c,0x13a011a501e1d,0x1430121511e1e,0x14d0127521e1f,0x152012a521e20,0x156012d531e20,0x15b0130531e21,0x15f0133541e21,0x1640135541e22,0x1630132541d22,0x16c0137551d23,0x1710139551d24,0x175013c561d24,0x17d0140571d25,0x1830142571d26,0x1860144581d26,0x18b0145581d27,0x1940149591d28,0x199014a591d29,0x19a01455a1c29,0x1a301485b1c2a,0x1a801485b1c2b,0x1b0014a5c1c2c,0x1b8014b5d1c2d,0x1bb014c5e1c2d]
  | 21 => #[0x1c0014c5e1c2e,0x1c601445f1b2f,0x1ce0144601b30,0x1d60144611b31,0x1db0144611b32,0x1de0146621b32,0x1e30146621b33,0x1ea014b631b34,0x1e8014b631a34,0x1ef0150641a35,0x1f70154651a36,0x1fe0159661a37,0x2030159661a38,0x202015e671938,0x2090162681939,0x210016669193a,0x220016f6b163f,0x21a016b6a153f,0x20f016669143e,0x20b016669143d,0x209016268143d,0x205016268133d,0x203015e67133d,0x1ff015e67133c,0x1fc015966133c,0x1f8015966133b,0x1f6015465133b,0x1f2015465133a,0x1ee015465123a,0x1eb015064123a,0x1e5014b631239,0x1de0146621238,0x1d70141611237,0x1d1013d601137,0x1cd013d601136,0x1c601385f1135,0x1c301325e1135,0x1bf01325e1134,0x1b8012d5d1034,0x1b8012d5d1133,0x1ad01285c1032,0x1a601235b1031,0x1a3011d5a1031,0x19f011d5a1030,0x19c0118591030,0x197011859102f,0x1940118590f2f,0x18c0112580f2e,0x185010c570f2d,0x181010c570f2c,0x17d0106560f2c,0x1760100550f2b,0x1710100550f2a,0x16e00fa540f2a,0x16900fa540f29,0x16600fa540e29,0x15e00f4530e28,0x15600ed520e27,0x15200ed520e26,0x14e00e7510e26,0x14600e0500e25,0x13e00e0500d24,0x14100e0500e24,0x13900d94f0e23]
  | 22 => #[0x13600d94f0d23,0x13200d94f0d22,0x12d00d14e0d22,0x12900d14e0d21,0x12000ca4d0d20,0x11c00ca4d0d1f,0x11700c24c0d1f,0x11300c24c0d1e,0x10c00b94b0c1e,0x10700b94b0c1d,0x10300b94b0c1c,0xf900b14a0c1b,0xf500b14a0c1a,0xef00a8490c1a,0xeb00a8490c19,0xe100a3480c18,0xdc00a3480c17,0xd200a1470c16,0xd00097470b16,0xcb0097470b15,0xc00094460b14,0xbb0094460b13,0xb0008f450b12,0xab008d450b11,0xa90087450a11,0x9e0086440b10,0x990084440b0f,0x98007f440a0f,0x8a0077430a0e,0x860074430a0d,0x810072430a0c,0x710065420a0b,0x6c0062420a0a,0x67005f420a09,0x4e0048410907,0x250023400904,0x3f0803,0x3f0703,0x3e0707,0x3e0708,0x3e0709,0x3e070a,0x1e00143e070b,0x18000e3e060b,0x27001b3e060c,0x3300243e060d,0x3d060d,0x3d002b3e060e,0x4600313e060f,0x4e00363e0610,0x56003a3e0611,0x5d003e3e0612,0x6400413e0613,0x5f00393e0513,0x66003b3e0514,0x6c003d3e0515,0x72003f3e0516,0x7900403e0517,0x7e00423e0518,0x8300393f0418,0x8800393f0419,0x8d00393f041a,0x9200393f041b,0x9700393f041c]
  | 23 => #[0xa5003a40041d,0xa9003a40041e,0xad003a40041f,0xaf0038410320,0xb20038410321,0xb60038410322,0xc0004f420323,0xc3004f420324,0xb3004f420224,0xcc0061430325,0xd00061430326,0xbe0061430226,0xc60070440227,0xc80070440228,0xcf007d450229,0xd1007d45022a,0xac008946012b,0xad008946012c,0xae009447012c,0xae009447012d,0xaf009e48012e,0x9e009e48002e,0xb000a849012f,0xb000a8490130,0xa800a8490030,0xb100b14a0030,0xb100b14a0031,0xb900b94b0032,0xc200c24c0033,0xca00ca4d0034,0xca00ca4d0035,0xd100d14e0035,0xd900d94f0036,0xe000e0500036,0xe000e0500037,0xe700e7510038,0xed00ed520038,0xed00ed520039,0xf400f4530039,0xfa00fa54003a,0x100010055003b,0x106010656003b,0x10c010c57003c,0x112011258003c,0x112011258003d,0x118011859003d,0x11d011d5a003d,0x12301235b003e,0x12801285c003e,0x12d012d5d003e,0x13d013d60003f,0x141014161003f,0x146014662003f,0x14b014b63003f,0x14b014b63003e,0x150015064003e,0x150015064003d,0x150015064003c,0x150015064003b,0x154015465003b,0x154015465003a,0x150015064003a,0x1500150640039,0x1500150640038]
  | 24 => #[0x1500150640037,0x1500150640036,0x14b014b630036,0x14b014b630035,0x14b014b630034,0x1460146620033,0x1460146620032,0x1410141610031,0x1410141610030,0x13d013d60002f,0x13d013d60002e,0x13801385f002d,0x13201325e002b,0x12d012d5d0029,0x12801285c0028,0x12301235b0126,0x11d011d5a0125,0x10c010c570220,0xdd00d14e0315,0xb100a849040e,0x9b009447050b,0x730070440507,0x3d0703,0x3c0704,0x3a0807,0x390808,0x38080a,0x37080c,0x36080d,0x35090e,0x340910,0x330912,0x320913,0x320914,0x310915,0x310a15,0x310a16,0x300a17,0x300a18,0x2f0a19,0x2f0a1a,0x2e0a1a,0x2e0b1b,0x2e0b1c,0x2d0a1c,0x2d0b1d,0x2d0b1e,0x2c0b1f,0x2c0b20,0x2c0b21,0x2c0c22,0x2b0c22,0x2b0c23,0x2b0c24,0x2b0c25,0x2a0c26,0x3100102a0c27,0x49001f2a0c28,0x5500292a0d28,0x6500342a0d29,0x74003e2a0d2a,0x8000462a0d2b,0x8c004e2a0d2c,0x9f005d2a0e2d]
  | 25 => #[0xa2005b2a0d2e,0xa900642a0e2e,0xb300692a0e2f,0xbd006f2a0e30,0xc600742a0e31,0xd600812a0f32,0xde00852a0f33,0xed008e2b0f34,0xf500922b0f35,0xfd00952b0f36,0x10900a12c1036,0x11000a42c1037,0x11800a72c1038,0x11d00aa2d1038,0x12400ad2d1039,0x12a00b52d1139,0x13100b82d113a,0x13000b22e103a,0x13600bb2e113a,0x13d00bd2e113b,0x14200bf2f113b,0x14900c22f113c,0x14d00c430113c,0x15200cc30123c,0x15700cf31123c,0x15d00d031123d,0x16200d232123d,0x16600d433123d,0x16c00d633123e,0x17000d834123e,0x17500e034133e,0x17900e235133e,0x18300e536133f,0x18700e637133f,0x18b00e838133f,0x19000f138143f,0x19300f239143f,0x19700f33a143f,0x19b00f53b143f,0x19e00f63c143f,0x1a601003d153f,0x1a901013e153f,0x1a701013f153e,0x1af010b40163e,0x1ad010341153e,0x1b2010c41163e,0x1ac010b41163d,0x1af010c42163d,0x1b2010d43163d,0x1ac010d43163c,0x1af010e44163c,0x1b3011644173c,0x1b2010e45163c,0x1b6011745173c,0x1b0011645173b,0x1b3011746173b,0x1b0011847173a,0x1b3012047183a,0x1b10120481839,0x1ae0120491838,0x1a80120491837,0x1ab01214a1837,0x1a601204a1836,0x1a901284a1936]
  | 26 => #[0x1a601284b1935,0x1a001274b1934,0x1a301284c1934,0x19e01274c1933,0x19801264c1932,0x19201254c1931,0x198012e4d1a31,0x192012c4d1a30,0x18c012b4d1a2f,0x187012a4d1a2e,0x185012a4e1a2d,0x17f01294e1a2c,0x17b012d4e1b2b,0x176012b4e1b2a,0x17001294e1b29,0x16a01274e1b28,0x16501254e1b27,0x15f01234e1b26,0x15a01204e1b25,0x15b01244e1c25,0x15601224e1c24,0x150011f4e1c23,0x14b011c4e1c22,0x14101164d1c21,0x13b01134d1c20,0x13601104d1c1f,0x132010f4d1d1e,0x12c010c4d1d1d,0x12201054c1d1c,0x11d01014c1d1b,0x11700fe4c1d1a,0x11200fa4c1d19,0x10700f24b1d18,0x10200ee4b1d17,0x10300f04b1e17,0xfd00ec4b1e16,0xf300e34a1e15,0xed00df4a1e14,0xe200d5491e13,0xdd00d1491e12,0xd800cd491e11,0xcc00c2481e10,0xc700be481e0f,0xc700bf481f0f,0xb600af471f0d,0xb100ab471f0c,0xa4009f461f0b,0x91008e451f09,0x3c2103,0x3a2106,0x382108,0x36220b,0x34220e,0x12500e012293d,0x13000e812293e,0x13500ed13293e,0x13800f1132a3e,0x14800fd142a3f,0x14d0102152a3f,0x1520106162a3f,0x155010a162b3f,0x15a010e172b3f,0x15e0112182b3f,0x159010f192b3e]
  | 27 => #[0x15c0113192c3e,0x16001171a2c3e,0x15e01131a2b3e,0x165011b1b2c3e,0x15b01141b2c3d,0x16001181c2c3d,0x164011c1d2c3d,0x15a01151d2c3c,0x15f01191e2c3c,0x163011d1f2c3c,0x15c01191f2d3b,0x15e011a202c3b,0x161011d202d3b,0x1650121212d3b,0x15c011b212d3a,0x160011f222d3a,0x1570118222d39,0x15b011c232d39,0x1570119242d38,0x1520117252d37,0x156011b262d37,0x14d0114262d36,0x154011b272e36,0x14f0118282e35,0x1460112282e34,0x14b0116292e34,0x14601132a2e33,0x14b01182b2e33,0x14201112b2e32,0x139010a2b2e31,0x13e010e2c2e31,0x139010c2d2e30,0x135010a2e2e2f,0x137010c2e2f2f,0x13101072f2e2e,0x133010a2f2f2e,0x12f0107302f2d,0x1260100302f2c,0x12b0105312f2c,0x12200fe312f2b,0x1280103322f2b,0x11f00fc322f2a,0x11b00fa332f29,0x11800f8342f28,0x10f00f0342f27,0x10b00ee352f26,0x10400e9353025,0x10a00ee363025,0x10100e7363024,0x10700ed373024,0xfe00e5373023,0xf500de373022,0xf200dc383021,0xe900d5383020,0xf000db393020,0xe700d339301f,0xe500d23a301e,0xdc00cb3a301d,0xd300c33a301c,0xda00ca3b301c,0xd100c23b301b,0xc800ba3b301a,0xd100c23c311a,0xc800bb3c3119]
  | 28 => #[0xbf00b33c3118,0xb600ab3c3117,0xbe00b33d3117,0xb500ab3d3116,0xac00a33d3115,0xa3009a3d3114,0xa3009b3e3113,0x9a00933e3112,0x91008b3e3111,0x8800823e3110,0x8a00843f310f,0x81007c3f310e,0x7700733f310d,0x6e006b3f320c,0x6500623f320b,0x5a00583f310a,0x5b00583f320a,0x580056403208,0x4e004d403207,0x450044403206,0x3b003a403205,0x310030403204,0x260026403203,0x1b001b403202,0xf000f403201,0x403200,0x3e3304,0x3e3305,0x3d3307,0x3d3308,0x1800163d3309,0x3c330a,0x2500233c330b,0x3b00373c330c,0x3400303b330d,0x4700423b330e,0x5600513b330f,0x43003e3a330f,0x54004e3a3310,0x62005c3a3311,0x61005a393312,0x62005b393412,0x700068393413,0x700068383414,0x7d0074383415,0x700068373415,0x7e0074373416,0x8a0080373417,0x7f0075363417,0x8c0081363418,0x98008c363419,0x8e0082353419,0x9a008d35341a,0x9c008f34341b,0xa8009934341c,0x9f009033341c,0xab009b33341d,0xb600a633341e,0xae009d32341e,0xb900a832341f,0xb100a031341f,0xbc00aa313420,0xc000ac303421,0xcc00b8303522]
  | 29 => #[0xc500b12f3522,0xc700b22e3423,0xc900b32e3523,0xd400bd2e3524,0xd800c02d3525,0xd100b92c3525,0xdc00c32c3526,0xe700cd2c3527,0xe000c62b3527,0xeb00d02b3528,0xe500ca2a3528,0xf000d32a3529,0xe900cd293529,0xf400d629352a,0xee00d028352a,0xf900da28352b,0xf300d427352b,0xfe00dd27352c,0x10300e126352d,0xfd00db25352d,0x10800e425352e,0x10d00e824352f,0x10700e223352f,0x11900f1223631,0x11700ef223531,0x11300ec213631,0x11e00f5213632,0x12400f9203633,0x11e00f41f3633,0x12900fd1f3634,0x12400f81e3634,0x12f01001e3635,0x12a00fc1d3635,0x12f01001c3636,0x13501031b3637,0x13b01071a3638,0x1360103193638,0x141010c193639,0x13c0107183639,0x147011018363a,0x142010b17363a,0x148010f16363b,0x143010b15363b,0x14e011315363c,0x14c011214373c,0x149010f14363c,0x147010d13373c,0x152011613373d,0x14d011212373d,0x154011611373e,0xa00089223927,0x94007f243925,0x7c0069253923,0x750063263922,0x6e005e273921,0x680058283920,0x51004228391f,0x5b004d2a391e,0x4100342a391d,0x39002d2b391c,0x3400252c391b,0x3000212c391a,0x2c001e2e3919,0x28001b2e3918]
  | 30 => #[0x2300182f3917,0x1f0015303916,0x1a0012313915,0x15000e323914,0x10000b323913,0xa0007333912,0x40003343911,0x353910,0x35390f,0x36390e,0x38390c,0x38390b,0x39390a,0x3b3907,0x3c3905,0x470047413904,0x6c006a423907,0x850083433909,0x8c008943390a,0x9b009844390b,0xa2009f44390c,0xa900a544390d,0xb700b345390e,0xbe00b945390f,0xc500bf453910,0xcc00c6453911,0xd300cc453912,0xd900d2463912,0xe000d8463913,0xe700de463914,0xee00e4463915,0xf500eb463916,0xfc00f1463917,0x10300f7463918,0x10a00fd463919,0x111010346391a,0x118010946391b,0x11f010f46391c,0x126011546391d,0x12d011b46391e,0x134012146391f,0x13b0127463920,0x143012d463921,0x14a0133463922,0x1510139463923,0x158013f463924,0x15b0141453925,0x1630146453926,0x16a014c453927,0x1710152453928,0x1790158453929,0x1750154443929,0x17c015a44392a,0x184015f44392b,0x180015c43392b,0x188016243392c,0x18f016743392d,0x18c016442392d,0x193016a42392e,0x19b016f42392f,0x198016c41392f,0x19f0172413930,0x1a70177413931,0x1a30174403931]
  | 31 => #[0x1ab017a403932,0x1a701763f3932,0x1af017c3f3933,0x1b701813f3934,0x1b3017e3e3934,0x1b2017c3e3834,0x1bb01843e3935,0x1b801803d3935,0x1b6017e3d3835,0x1be01843d3836,0x1bc01833c3936,0x1c401883c3937,0x1c201863c3837,0x1bf01833b3837,0x1c701883b3838,0x1c301853a3838,0x1cb018a3a3839,0x1c80187393839,0x1cc018a38383a,0x1c9018737383a,0x1d1018c37383b,0x1ce018936383b,0x1d2018b35383c,0x1cf018834383c,0x1d7018e34383d,0x1d4018b33383d,0x1d0018832383d,0x1d9018d32383e,0x1d5018a31383e,0x1d2018730383e,0x1ce01842f383e,0x1cd01812c383f,0x1c9017e2b383f,0x1c6017b2a383f,0x1c2017829383f,0x1be017528383f,0x1bc017228373f,0x1b9016f27373f,0x1b5016c26373f,0x1ac016526373e,0x1a8016225373e,0x1a5015f24373e,0x19b015824373d,0x197015523373d,0x18e014e23373c,0x18a014a22373c,0x180014322373b,0x17c014021373b,0x172013821373a,0x1690131213739,0x164012d203739,0x15a0125203738,0x1580122203638,0x150011d203737,0x12f0102203634,0x11900f0203632,0x10e00e6203631,0x10200dd203630,0x10800e3213630,0xfd00d921362f,0xf100cf21362e,0xe500c421362d,0xd800b921362c,0xdf00c022362c]
  | 32 => #[0xd300b522362b,0xc500a922362a,0xc000a5233629,0xb00096233528,0xb20099233628,0xac0094243627,0x9b0084243526,0x95007f253525,0x840070253524,0x7e006b263523,0x6b0059263522,0x640053273521,0x4c003c273520,0x44003528351f,0x3b002e29351e,0x20001529351d,0x1c00132a351c,0x1900102a351b,0x15000e2b351a,0x11000b2c3519,0xc00082c3518,0x500032c3418,0x800052d3517,0x2e3416,0x2e3415,0xf800f04c3212,0x11d01114f3116,0x12e0120503218,0x13d012c51311a,0x147013552311b,0x157014253311d,0x166014e54311f,0x1700156553120,0x17f0162563122,0x1850166563123,0x18e016e573124,0x1970173583025,0x19d0177583026,0x1a3017b583027,0x1a6017e593027,0x1ac0182593028,0x1b20186593029,0x1b501885a3029,0x1bb018c5a302a,0x1c101905a302b,0x1ca01965b302c,0x1d001995b302d,0x1d6019d5b302e,0x1d9019f5c302e,0x1df01a25c302f,0x1de01a05c2f2f,0x1e401a35c2f30,0x1ea01a65c2f31,0x1f001a95c2f32,0x1f901ae5d2f33,0x1ff01b15d2f34,0x20501b35d2f35,0x20401b05d2e35,0x20c01b65d2f36,0x21001b55d2e37,0x21701b75d2e38,0x21401b55c2e38,0x21a01b85c2e39,0x22101ba5c2e3a]
  | 33 => #[0x22701bc5c2e3b,0x22401bb5b2e3b,0x22301b65b2d3b,0x22901b85b2d3c,0x22701b75a2d3c,0x22d01b95a2d3d,0x22a01b7592d3d,0x23101b9592d3e,0x22e01b8582d3e,0x22c01b4582c3e,0x22a01b2572c3e,0x22e01b3562c3f,0x22c01b1552c3f,0x22901b0542c3f,0x22701af532c3f,0x22501aa532b3f,0x22201a9522b3f,0x22001a7512b3f,0x21d01a6502b3f,0x21401a24f2b3e,0x21201a04e2b3e,0x20f019c4e2a3e,0x20f019f4d2b3e,0x20d019a4d2a3e,0x20401964c2a3d,0x20101954b2a3d,0x1f801904a2a3c,0x1f5018e492a3c,0x1eb018a482a3b,0x1e9018648293b,0x1e80188472a3b,0x1e0018147293a,0x1dd017f46293a,0x1d30179452939,0x1c90174442938,0x1c60172432938,0x1bf016e432937,0x1bc016c422937,0x1b30165422836,0x1b50168422936,0x1a9015e412835,0x19f0158402834,0x1980154402833,0x19401513f2833,0x18d014c3f2832,0x18901493e2832,0x18201453e2831,0x17a01403e2830,0x174013a3d2730,0x16d01353d272f,0x161012d3c272e,0x15a01283c272d,0x15601243b272d,0x14e011f3b272c,0x14701193b272b,0x13f01143b272a,0x132010a3a2729,0x13101083a2629,0x12901023a2628,0x12100fc3a2627,0x11c00f7392627,0x11400f1392626,0x10c00eb392625,0x10400e5392624]
  | 34 => #[0xfc00de392623,0xed00d2382622,0xec00d0382522,0xe500cb382621,0xdb00c2382520,0xd200bb38251f,0xc900b338251e,0xc000ab38251d,0xb600a338251c,0xad009b38251b,0xa3009238251a,0x990089382519,0x8d007e382418,0x810074382417,0x76006a382416,0x69005e382415,0x6a0060392414,0x5d0054392413,0x4e0046392412,0x3c0035392411,0x21001b392310,0x24001e392410,0x2d00273a240f,0x3a230e,0x3a230d,0x3a230c,0x3a230b,0x3b230a,0x3b2309,0x3b2308,0x3c2307,0x3c2306,0x3c2206,0x3d2203,0x3f1700,0x401700,0xd000d401701,0x180018401702,0x3d003c411703,0x3d003c411603,0x430042411704,0x490047411705,0x5e005c421606,0x630061421607,0x750071431608,0x7a0076431609,0x80007b43160a,0x89008444160a,0x8f008944160b,0x8e008844150b,0x9d009545160c,0xa2009945160d,0xa6009c45150e,0xae00a446150e,0xb300a846150f,0xbf00b2471510,0xc400b6471511,0xd000bf481512,0xd500c3481513,0xda00c6491413,0xdf00c9491414,0xea00d14a1415,0xee00d44a1416,0xf900db4b1417]
  | 35 => #[0xfe00dd4b1418,0x10300e14c1418,0x10800e34c1419,0x11100e94d141a,0x11600eb4d141b,0x11900e94e131b,0x11e00ea4e131c,0x12700ee4f131d,0x12c00ee4f131e,0x13100f050131e,0x13500f150131f,0x13e00f3511320,0x14300f3511321,0x14700f4521321,0x14c00f4521322,0x14e00f4531222,0x15200f4531223,0x15b00fa541224,0x1630100551225,0x1670100551226,0x16b0106561226,0x16f0106561227,0x173010c571227,0x177010c571228,0x17f0112581229,0x17d0112581129,0x184011859112a,0x189011859112b,0x18c011d5a112b,0x190011d5a112c,0x19401235b112c,0x19801235b112d,0x19501235b102d,0x19b01285c112d,0x19f01285c112e,0x19f012d5d102e,0x1a3012d5d102f,0x1a601325e102f,0x1aa01325e1030,0x1ad01385f1030,0x1b101385f1031,0x1b8013d601032,0x1b4013d600f32,0x1bb0141610f33,0x1bf0141610f34,0x1c10146620f34,0x1c8014b630f35,0x1ce0150640f36,0x1cd0150640e37,0x1cf0154650e37,0x1d30154650e38,0x1d50159660e38,0x1d80159660e39,0x1db015e670e39,0x1d5015e670d39,0x1de015e670e3a,0x1e00162680e3a,0x1da0162680d3a,0x1dd0162680d3b,0x1df0166690d3b,0x1e20166690d3c,0x1dd016b6a0c3c,0x1df016b6a0c3d,0x1e1016f6b0c3d]
  | 36 => #[0x1e4016f6b0c3e,0x1db016f6b0b3e,0x1dd01736c0b3e,0x1df01736c0b3f,0x1d401736c0a3f,0x1c801736c093f,0x1c6016f6b093f,0x1c5016f6b093e,0x1b6016f6b083e,0x1b5016b6a083e,0x1b4016b6a083d,0x1a2016669073d,0x1b3016669083d,0x1a1016669073c,0x1a0016268073c,0x19f016268073b,0x19e015e67073b,0x19d015e67073a,0x189015966063a,0x1880159660639,0x1870154650639,0x1850150640638,0x182014b630637,0x16d014b630537,0x16c0146620536,0x16b0146620535,0x16a0141610535,0x168013d600534,0x14e013d600434,0x14d01385f0433,0x14b01325e0432,0x14a012d5d0431,0x14701285c0430,0x14501235b042f,0x12601235b032f,0x12601235b032e,0x125011d5a032e,0x125011d5a032d,0x124011859032d,0x124011859032c,0x123011258032c,0x122011258032b,0x10c010c57022b,0x120010c57032a,0x1060106560229,0x1000100550228,0xfa00fa540227,0xfa00fa540226,0xf400f4530226,0xf400f4530225,0xed00ed520124,0xed00ed520123,0xe700e7510123,0xe700e7510122,0xe000e0500122,0xe000e0500121,0xd900d94f0120,0xd900d94f0020,0xd900d94f011f,0xd100d14e011f,0xd100d14e001e,0xca00ca4d001e,0xca00ca4d001d,0xca00ca4d001c]
  | 37 => #[0xc200c24c001b,0xb900b94b001a,0xb900b94b0019,0xb100b14a0019,0xb100b14a0018,0xa800a8490017,0xa800a8490016,0x9e009e480015,0x9e009e480014,0x940094470013,0x940094470012,0x890089460011,0x890089460010,0x7d007d45000f,0x7d007d45000e,0x70007044000e,0x70007044000d,0x70007044000c,0x61006143000b,0x61006143000a,0x610061430009,0x4f004f420009,0x4f004f420008,0x4f004f420007,0x4f004f420006,0x380038410006,0x380038410005,0x380038410004,0x380038410003,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x3f0001,0x3f0002,0x3e0003,0x3e0004,0x3e0005,0x3e0006,0x3d0007,0x3d0008,0x3d0009,0x3d000a,0x3d000b,0x3c000c,0x3c000d,0x3c000e,0x3c000f,0x3c0010,0x3c0011,0x3c0012,0x3c0013,0x3c0014,0x3c0015,0x3c0016,0x3c0017,0x3c0018,0x3c0019,0x3d001a,0x3d001b,0x3d001c,0x3d001d,0x3d001e]
  | 38 => #[0x3d001f,0x3e001f,0x3e0020,0x3e0021,0x3e0022,0x3f0023,0x3f0024,0x3f0025,0x400026,0x400027,0x380038410028,0x380038410029,0x4f004f42002a,0x4f004f42002b,0x61006143002c,0x61006143002d,0x70007044002d,0x70007044002e,0x7d007d45002f,0xca00ca4d0138,0xd100d14e0139,0xd900d94f0139,0xd900d94f013a,0xe000e050013a,0xe000e050013b,0xe700e751013b,0xf400ed52023b,0xf400ed52023c,0xf400f453023c,0xfa00fa54023d,0x125010055033d,0x100010055023d,0x126010656033d,0x126010656033e,0x126010c57033e,0x126011258033e,0x14c011859043e,0x14c011859043f,0x14d011d5a043f,0x14d01235b043f,0x14e01285c043f,0x16b01285c053f,0x16c012d5d053f,0x16d01325e053f,0x18401325e063f,0x18501385f063f,0x185013d60063e,0x199014161073e,0x198014161073d,0x196014161073c,0x198014662073c,0x1a6014662083c,0x1a4014662083b,0x1a2014662083a,0x1ab0146620939,0x1a80146620938,0x1a60146620937,0x1a30146620936,0x1a90146620a35,0x1a60141610a35,0x1a30141610a34,0x1a00141610a33,0x19d0141610a32,0x1a1013d600b32]
  | 39 => #[0x198013d600a31,0x19e013d600b31,0x19a013d600b30,0x19401385f0b2f,0x19101385f0b2e,0x18b01325e0b2d,0x18f01325e0c2d,0x18c01325e0c2c,0x185012d5d0c2b,0x181012d5d0c2a,0x17a01285c0c29,0x17301235b0c28,0x17001235b0c27,0x17301235b0d27,0x16c011d5a0d26,0x168011d5a0d25,0x1640118590d25,0x1610118590d24,0x1590112580d23,0x1580112580e22,0x150010c570e21,0x14e010c570d21,0x1480106560e20,0x1440106560e1f,0x13c0100550e1e,0x13400fa540e1d,0x12c00f4530e1c,0x12a00f4530f1b,0x12100ed520f1a,0x11d00ed520f19,0x11800e7510f19,0x11400e7510f18,0x11000e0500f18,0x10c00e0500f17,0x10800e0500f16,0x10300d94f0f16,0xff00d94f0f15,0xf500d14e0f14,0xf600d14e1014,0xed00cd4d1013,0xe900cc4d1012,0xe300c84c1012,0xdf00c64c1011,0xd900c24b1011,0xd500c04b1010,0xcb00b94a100f,0xc700b94a110e,0xbc00b049110d,0xb000a648100c,0xb100a748110c,0xad00a448110b,0xa1009a47110a,0x99009246110a,0x95008f461109,0x91008c461108,0x870083451108,0x830080451107,0x750073441206,0x650064431205,0x610061431204,0x530052421204,0x4f004f421203,0x380038411202,0x380038411201]
  | 40 => #[0xd000d401201,0x401200,0x3f1200,0x3f1300,0x3e1301,0x3d1301,0x3d1302,0x3c1303,0x3b1304,0x3b1305,0x3a1305,0x3a1306,0x391307,0x391308,0x381408,0x381409,0x37140a,0x37140b,0x36140c,0x35140d,0x34140e,0x34140f,0x331410,0x331510,0x331511,0x321512,0x311513,0x311514,0x301514,0x301515,0x2f1616,0x2f1617,0x2e1517,0x2e1618,0x2e1619,0x2d161a,0x2d161b,0x2c161c,0x2c161d,0x2b171e,0x2b161f,0x2b171f,0x2a1720,0x2a1721,0x2800132a1722,0x291722,0x2c0015291723,0x49002d291724,0x500033291824,0x640044291825,0x540035281825,0x670045281826,0x780053281827,0x7b0055271828,0x890061271829,0x97006b27182a,0x9b007127192a,0xa8007a27192b,0xb4008427192c,0xbf008c27192d,0xb7008526192d,0xc2008d26192e,0xcd009526192f,0xd8009d261930]
  | 41 => #[0xdc00a2261a30,0xe600a9261a31,0xf000b0261a32,0xfa00b7261a33,0x10000bc271a33,0x10900c2271a34,0x11200c8271a35,0x11600cd271b35,0x11f00d2271b36,0x12d00dc281b37,0x13500e1281b38,0x13e00e6281b39,0x14600ef291c39,0x14e00f3291c3a,0x15300f72a1c3a,0x15b00fb2a1c3b,0x15f00fe2b1c3b,0x16701022b1c3c,0x16b01082b1d3c,0x16f010b2c1d3c,0x177010f2c1d3d,0x17b01122d1d3d,0x18701182e1d3e,0x18e01202f1e3e,0x1920123301e3e,0x1990126301e3f,0x19d0129311e3f,0x1a1012b321e3f,0x1a80133331f3f,0x1ab0136341f3f,0x1af0138351f3f,0x1b2013a361f3f,0x1b6013d371f3f,0x1bd014438203f,0x1b9013f381f3f,0x1c0014739203f,0x1b9014439203e,0x1bc01463a203e,0x1c001483b203e,0x1c3014a3c203e,0x1bc01483c203d,0x1c0014a3d203d,0x1c301503d213d,0x1c601523e213d,0x1bf014f3e213c,0x1c301513f213c,0x1c6015440213c,0x1bf015140213b,0x1c2015341213b,0x1c5015841223b,0x1c1015842223a,0x1c4015a43223a,0x1be0157432239,0x1ba0157442238,0x1b60156452237,0x1b9015b452337,0x1b5015a462336,0x1af0157462335,0x1b2015a472335,0x1ab0157472334,0x1a80156482333,0x1a30157482432,0x19b0150482331,0x1a00157492431]
  | 42 => #[0x19a0153492430,0x193015049242f,0x19701534a242f,0x19001504a242e,0x18a014c4a242d,0x18401494a242c,0x182014b4b252b,0x17c01484b252a,0x17601444b2529,0x16f01404b2528,0x169013c4b2527,0x16301384b2526,0x15d01344b2525,0x15e01374b2625,0x15801334b2624,0x150012c4b2523,0x151012e4b2623,0x14b012a4b2622,0x14501264b2621,0x13f01224b2620,0x139011d4b261f,0x13301194b261e,0x12d01144b261d,0x12701104b261c,0x12801114b271c,0x11d01084a271b,0x11701044a271a,0x11100ff4a2719,0x10b00fa4a2718,0x10000f1492717,0xfa00ec492716,0xf400e7492715,0xee00e2492714,0xe200d8482713,0xdc00d3482712,0xdd00d4482812,0xd700cf482811,0xcb00c3472810,0xc500be47280f,0xbf00b947280e,0xb800b246280e,0xb200ad46280d,0xac00a846280c,0x9f009b45280b,0x99009645280a,0x8a0088442909,0x850083442908,0x7f007d442807,0x740073432907,0x6f006d432906,0x690068432905,0x560056422904,0x510051422903,0x3f003f412903,0x390039412902,0x380038412901,0xf000e402901,0x402900,0x3f2900,0x3e2a00,0x3e2a01,0x3d2902,0x3d2a02,0x3d2a03]
  | 43 => #[0x3c2a04,0x3b2a04,0x3b2a05,0x3b2a06,0x3a2a07,0x392a07,0x392a08,0x382a09,0x372a0a,0x372b0b,0x362b0c,0x352a0d,0x352b0d,0x352b0e,0x342b0f,0x332b0f,0x332b10,0x322b11,0x312b12,0x302b13,0x302b14,0x2f2b15,0x2e2c16,0x2e2c17,0x2d2b17,0x2d2c17,0x2c2c18,0x2c2c19,0x2b2c1a,0x2a2c1b,0x2a2c1c,0x292c1c,0x292c1d,0x282c1e,0x272c1f,0x260018272d20,0x262d20,0x2c001b262c21,0x252d21,0x3c002a252d22,0x590044252d23,0x450032242d23,0x60004a242d24,0x4e003a232d24,0x670050232d25,0x570041222d25,0x6e0056222d26,0x74005b212d27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a,0x97007a1f2e2a,0xa700881f2e2b,0x9d007f1e2e2b,0xad008d1e2e2c,0xa400841d2e2c,0xb300911d2e2d,0xb900961c2e2e,0xc700a21c2e2f,0xbf009b1b2e2f,0xcd00a71b2e30,0xc6009f1a2e30,0xd300ab1a2e31]
  | 44 => #[0xcc00a4192e31,0xdc00b3192f32,0xe900be192f33,0xe000b4182e33,0xe200b7182f33,0xef00c2182f34,0xe900bc172f34,0xf500c6172f35,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0x10e00d9152f38,0x10800d3142f38,0x11400dd142f39,0x11700e0143039,0x11100db133039,0x11d00e513303a,0x12900ee13303b,0x12300e912303b,0x12f00f212303c,0x12a00ed11303c,0x13500f611303d,0x13000f110303d,0x13300f510313d,0x13e00fe10313e,0x144010211313e,0x14f010b11313f,0x154010f12313f,0x15b011713323f,0x158011313313f,0x160011b14323f,0x164011f15323f,0x15a011715323e,0x15e011b16323e,0x163011f17323e,0x167012318323e,0x15d011c18323d,0x160011f18333d,0x164012319333d,0x15a011b19333c,0x15e01201a333c,0x16301241b333c,0x159011c1b333b,0x15d01201c333b,0x16201241d333b,0x158011d1d333a,0x15c01211e333a,0x15201191e3339,0x157011e1f3339,0x15c0122203339,0x152011a203338,0x156011e213338,0x14c0117213337,0x14e011a213437,0x153011e223437,0x1490116223436,0x14e011b233436,0x1490117243435,0x1440114253434,0x1490119263434,0x13f0111263433,0x1440115273433,0x13a010e273432,0x135010b283431]
  | 45 => #[0x13a010f293431,0x1300108293430,0x12c01052a342f,0x13101092b342f,0x12701022b342e,0x12c01062c342e,0x12401012c352d,0x12a01062d352d,0x11e00fc2d342c,0x12000fe2d352c,0x11c00fb2e352b,0x11800f82f352a,0x11400f6303529,0x10a00ed303528,0x11000f3313528,0x10600eb313527,0x10200e8323526,0xf900e0323525,0xff00e6333525,0xf500de333524,0xf200dc343523,0xef00d9353522,0xe500d1353521,0xe200cf363520,0xd800c736351f,0xdf00cd37351f,0xd700c637361e,0xcd00bd37361d,0xca00bb38351c,0xcb00bc38361c,0xc800bb39361b,0xbf00b239361a,0xbd00b13a3619,0xb300a83a3618,0xa9009f3a3617,0xb200a73b3617,0xa8009f3b3616,0x9e00953b3615,0x9e00963c3614,0x94008c3c3613,0x8900833c3612,0x8a00843d3611,0x80007a3d3610,0x7500703d360f,0x7700733e360e,0x6d00693e360d,0x62005f3e360c,0x5700543e360b,0x4b00483e360a,0x52004f3f3609,0x4600453f3608,0x3a00393f3607,0x3a00393f3707,0x2c002b3f3706,0x1900193f3605,0x3f3704,0x3f3703,0x3f3702,0x3f3701,0x3f3700,0x1a00193f3705,0x3e3706,0x1600143e3707,0x2d002c3e3708]
  | 46 => #[0x3d003b3e3709,0x4b00493e370a,0x3400313d370a,0x4400423d370b,0x52004f3d370c,0x5f005b3d370d,0x5c00583c370e,0x6900643c370f,0x6700623b3710,0x73006d3b3711,0x7f00783b3712,0x8000793a3813,0x8b00833a3814,0x8a00823a3714,0x8c0083393815,0x97008e393816,0xa20098393817,0x99008f383817,0xa40099383818,0xae00a3383819,0xa5009a373819,0xb000a437381a,0xb300a636381b,0xbd00af36381c,0xb500a735381c,0xc000b135381d,0xcb00bb35381e,0xc300b334381e,0xce00bd34381f,0xd100bf333820,0xdb00c8333821,0xd400c1323821,0xdf00cb323822,0xe200cd313823,0xe600d0303824,0xf000d9303825,0xea00d32f3825,0xf400dc2f3826,0xf800df2e3827,0xfd00e22d3828,0x10700eb2d3829,0x10100e52c3829,0x10b00ee2c382a,0x10600e82b382a,0x11000f12b382b,0x10a00eb2a382b,0x11400f42a382c,0x11900f729382d,0x11e00fb28382e,0x12300fe27382f,0x11d00f926382f,0x1280102263830,0x132010a263831,0x12d0105253831,0x1280100243831,0x134010b243932,0x137010c233833,0x134010a223933,0x13f0112223934,0x138010b213834,0x13a010e213934,0x1440116213935,0x13f0112203935,0x14a011a203936]
  | 47 => #[0x14501151f3936,0x14f011e1f3937,0x14a01191e3937,0x14501151d3937,0x150011d1d3938,0x14b01191c3938,0x15601211c3939,0x151011d1b3939,0x15c01251b393a,0x15701211a393a,0x15d012519393b,0x158012018393b,0x163012918393c,0x15f012517393c,0x15a012016393c,0x165012916393d,0x160012415393d,0x166012914393e,0x162012413393e,0x15d012012393e,0x168012912393f,0x164012511393f,0x15f012010393f,0x154011810393e,0x148010e10393d,0x14d011311393d,0x142010a11393c,0x147010e12393c,0x13b010512393b,0x140010a13393b,0x134010113393a,0x12e00fc143939,0x12200f2143938,0x12800f7153938,0x11c00ed153937,0x11500e9163936,0x10900de163935,0x10f00e4173935,0x10200d9173934,0x10800df183934,0xfc00d4183933,0xf500d0193932,0xe800c4193931,0xef00cb1a3931,0xe200bf1a3930,0xe900c61b3930,0xd500b51c392e,0x1d00142d3817,0x13000d2f3815,0x13000d303815,0x90006313813,0x30002323812,0x333811,0x333810,0x343810,0x34380f,0x35380e,0x35380d,0x36380d,0x36380c,0x37380c,0x37380b,0x38380a,0x393809]
  | 48 => #[0x393808,0x3a3808,0x3a3807,0x3b3806,0x3b3805,0x3c3804,0x3d3803,0x3d3802,0x3e3801,0x3f3800,0x403800,0xf000f403801,0x3a003a413802,0x400040413803,0x580057423804,0x5e005d423805,0x650064423806,0x710070433806,0x770076433807,0x7e007c433808,0x880086443808,0x8e008c443809,0x94009244380a,0xa300a045380b,0xaa00a645380c,0xb000ac45380d,0xbe00ba46380e,0xc500bf46380f,0xc400bf46370f,0xcb00c5463810,0xd200cb463811,0xd800d1473711,0xde00d7473712,0xe500dd473713,0xeb00e3473714,0xf200e9473715,0xfe00f4483716,0x10500f9483717,0x10b00ff483718,0x1120105483719,0x119010b48371a,0x120011148371b,0x124011549371b,0x127011648371c,0x132012049371d,0x139012649371e,0x13f012c49371f,0x1460131493720,0x14d0137493721,0x154013c493722,0x15b0142493723,0x157013e483723,0x1620147493724,0x1650149483725,0x16c014e483726,0x1730154483727,0x1720152483627,0x17a0159483728,0x181015f483729,0x180015d483629,0x17d015a473629,0x184015f47362a,0x18b016447362b,0x192016947362c]
  | 49 => #[0x199016f47362d,0x196016b46362d,0x19d017146362e,0x1a4017646362f,0x1a1017345362f,0x1a80178453630,0x1b0017d453631,0x1ac017a443631,0x1b4017f443632,0x1b80181433633,0x1bf0186433634,0x1bc0184423634,0x1c40188423635,0x1c8018b413636,0x1d00190413637,0x1cb018a403537,0x1d40192403638,0x1cf018c3f3538,0x1d4018e3e3539,0x1d801903d353a,0x1d5018d3c353a,0x1dc01923c353b,0x1d9018f3b353b,0x1de01913a353c,0x1da018f39353c,0x1e2019339353d,0x1df019138353d,0x1dc018e37353d,0x1e4019337353e,0x1de018d36343e,0x1e0019036353e,0x1dd018d35353e,0x1db018a35343e,0x1d8018734343e,0x1e0018c34343f,0x1dd018a33343f,0x1d9018732343f,0x1d6018431343f,0x1d2018130343f,0x1cf017e2f343f,0x1cc017b2e343f,0x1c801782d343f,0x1c501752c343f,0x1c201722c333f,0x1bf016f2b333f,0x1b6016a2b333e,0x1b301672a333e,0x1af016329333e,0x1a6015e29333d,0x1a2015a28333d,0x19e015727333d,0x196015127333c,0x192014d26333c,0x188014726333b,0x182014025323b,0x179013a25323a,0x1700133253239,0x16b012f243239,0x1620128243238,0x15d0124233238,0x1580121243237,0x14a0115233236,0x140010e233235,0x13e010b233135]
  | 50 => #[0x1360106233234,0x1340103233134,0x12900fb233133,0x11f00f3233132,0x11400ea233131,0x10a00e1233130,0xff00d823312f,0xf300cf23312e,0xee00cb24312d,0xe300c124312c,0xd700b724312b,0xc800aa24302a,0xd000b125302a,0xc300a6253029,0xb6009a253028,0xb10097263027,0xa3008a263026,0x94007d263025,0x8f0078273024,0x7e0069273023,0x790065283022,0x650053283021,0x60004f293020,0x440034292f1f,0x3d002e2a2f1e,0x2a2f1d,0x2b2f1c,0x2c2f1b,0x2c2f1a,0x2d2f19,0x2d2f18,0x2e2f17,0x2f2f16,0x2f2e15,0x2f2f15,0x302f14,0x302e13,0x312e13,0x312e12,0x322e11,0x322e10,0x332e0f,0x342e0f,0x342e0e,0x342e0d,0x352e0d,0x362e0c,0x362e0b,0x372e0a,0x382e09,0x382e08,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05,0x3b2d05,0x3c2d04,0x3c2d03,0x3d2d02,0x3e2d01,0x3e2d00,0x3f2d00,0x402d00]
  | 51 => #[0xf000f402d01,0x380038412c01,0x390039412d02,0x510051422d03,0x510051422c03,0x570056422c04,0x6a0069432c05,0x750074442c05,0x7a0079442c06,0x8a0088452c07,0x980096462c08,0x9d009a462c09,0xaa00a7472c0a,0xb000ac472c0b,0xb700b3482c0b,0xbc00b8482b0c,0xc800c3492c0d,0xce00c8492c0e,0xd400ce4a2b0e,0xd900d34a2b0f,0xdf00d94b2b0f,0xe400dd4b2b10,0xef00e74c2b11,0xfa00f14d2b12,0x10000f64d2b13,0x10500fb4e2b13,0x10a00ff4e2b14,0x11001034e2b15,0x11401084f2b15,0x11a010d4f2b16,0x11e0110502a16,0x1240115502b17,0x12e011e512b18,0x1330121512a19,0x13d0129522a1a,0x1460131532a1b,0x14c0135532a1c,0x155013d542a1d,0x15b0141542a1e,0x1640149552a1f,0x16d0150562a20,0x16d014e562920,0x1730154562a21,0x17c015b572a22,0x17b0159572922,0x181015c572923,0x184015f582923,0x18a0163582924,0x1930169592925,0x199016c592926,0x1a101725a2927,0x1a701755a2928,0x1aa01785b2928,0x1b0017b5b2929,0x1af01785b2829,0x1b6017e5b292a,0x1b901805c292a,0x1bd01805c282b,0x1c301835c282c,0x1c601855d282c,0x1cc01885d282d,0x1d1018a5d282e,0x1da018e5e282f,0x1d7018c5d282f]
  | 52 => #[0x1e001905e2830,0x1e4018e5e2731,0x1ec01925f2732,0x1f201935f2733,0x1f801955f2734,0x1fe01975f2735,0x20301985f2736,0x2060199602736,0x20c019b602737,0x20701945f2637,0x2100196602638,0x20d01955f2638,0x21301965f2639,0x2150197602639,0x21901975f263a,0x21701915f253a,0x21f01985f263b,0x21c01925f253b,0x22201935f253c,0x22001925e253c,0x22601935e253d,0x22301925d253d,0x22901935d253e,0x227018c5d243e,0x224018b5c243e,0x222018b5b243e,0x228018b5b243f,0x225018b5a243f,0x22301845a233f,0x221018359233f,0x21e018358233f,0x21c018257233f,0x219018156233f,0x214017a55223f,0x20c017854223e,0x209017753223e,0x207017652223e,0x1fc016e51213d,0x1f9016d50213d,0x1f6016b4f213d,0x1f0016a4f213c,0x1ee01694e213c,0x1e501664d213b,0x1e201604d203b,0x1df015f4c203b,0x1d9015e4c203a,0x1d6015c4b203a,0x1cd01594a2039,0x1ca0158492039,0x1c40156492038,0x1bf014f481f38,0x1c10154482038,0x1bb0152482037,0x1b5014b471f37,0x1af0149471f36,0x1ac0147461f36,0x1a60145461f35,0x1a20143451f35,0x19c0140451f34,0x199013e441f34,0x192013b441f33,0x1880136431f32,0x1860132431e32,0x183012f421e32]
  | 53 => #[0x17c012c421e31,0x1760129421e30,0x1720127411e30,0x16b0123411e2f,0x161011d401e2e,0x15a011a401e2d,0x15401123f1d2d,0x14d010f3f1d2c,0x146010b3f1d2b,0x14201073e1d2b,0x13b01033e1d2a,0x13400ff3e1d29,0x12f00fb3d1d29,0x12800f63d1d28,0x12100f23d1d27,0x11800ea3d1c26,0x11300e53c1c26,0x10b00e13c1c25,0x10400dc3c1c24,0xfd00d73c1c23,0xf500d23c1c22,0xef00cc3b1c22,0xe800c63b1c21,0xe000c13b1c20,0xde00be3b1b20,0xd600b83b1b1f,0xcf00b33b1b1e,0xbf00a53a1b1d,0xb7009f3a1b1c,0xae00983a1b1b,0xa500913a1b1a,0x9c00893a1b19,0x91007f3a1a18,0x8800773a1a17,0x7e006f3a1a16,0x7300653a1a15,0x68005c3a1a14,0x5c00513a1a13,0x4f00453a1a12,0x6000553b1a12,0x54004a3b1a11,0x44003c3b1910,0x34002c3b190f,0x1d00163b190e,0x3b190d,0x3b190c,0x3b190b,0x3c190a,0x3c1909,0x3c1808,0x3d1807,0x3d1806,0x3d1805,0x3d1804,0x3e1803,0x3e1802,0x3e1801,0x3f1801,0x380038411702,0x590057421705,0x70006d431607,0x7f007c441608,0x840080441609,0x93008d45160a]
  | 54 => #[0x98009145160b,0x97009145150b,0xa5009d46160c,0xaa00a146160d,0xb500ab47150e,0xba00af47150f,0xc600b9481510,0xcb00bc481511,0xd600c5491512,0xe100ce4a1513,0xe000cc4a1413,0xe500ce4a1414,0xef00d64b1415,0xf400d84b1416,0xf900dd4c1416,0xfe00df4c1417,0x10800e54d1418,0x10d00e74d1419,0x11100eb4e1419,0x11600ed4e141a,0x11f00f14f141b,0x11e00ec4f131b,0x12700ef50131c,0x12c00f050131d,0x13500f251131e,0x13e00f352131f,0x14200f3521320,0x14600f4531320,0x14b00f4531321,0x14f00fa541321,0x15300fa541322,0x15100fa541222,0x15a0100551223,0x15e0100551224,0x1620106561224,0x16a010c571225,0x16e010c571226,0x1720112581226,0x1760112581227,0x17e0118591228,0x1830118591229,0x183011d5a1129,0x18b01235b112a,0x18f01235b112b,0x19701285c112c,0x19e012d5d112d,0x19b012d5d102d,0x1a101325e112d,0x1a501325e112e,0x1a201325e102e,0x1a901385f102f,0x1b0013d601030,0x1b70141611031,0x1bb0141611032,0x1ba0146620f32,0x1be0146620f33,0x1c4014b630f34,0x1ca0150640f35,0x1d10154650f36,0x1d20159660e37,0x1d7015e670e38,0x1dd0162680e39,0x1d70162680d39,0x1dc0166690d3a]
  | 55 => #[0x1e4016b6a0d3c,0x1d3016f6b0a3f,0x1c5016b6a093f,0x1c3016b6a093e,0x1b4016669083e,0x1b1016268083d,0x1a1016268073d,0x1b0015e67083d,0x19f015e67073c,0x19e015966073c,0x19c015966073b,0x19b015465073b,0x19a015465073a,0x188015465063a,0x187015064063a,0x185014b630639,0x1820146620638,0x17f0141610637,0x16a013d600537,0x169013d600536,0x16701385f0535,0x16501325e0535,0x16401325e0534,0x14b012d5d0434,0x14b012d5d0433,0x14901285c0432,0x14701235b0431,0x145011d5a0431,0x144011d5a0430,0x1420118590430,0x141011859042f,0x125011859032f,0x124011258032e,0x122010c57032d,0x121010c57032c,0x120010656032c,0x11d010055032b,0x100010055022b,0x11c010055032a,0x11a00fa54032a,0xfa00fa540229,0xf400f4530228,0xf300ed520227,0xf300ed520226,0xf100e7510226,0xef00e0500225,0xe000e0500124,0xd900d94f0123,0xd900d94f0122,0xd100d14e0122,0xd100d14e0121,0xca00ca4d0120,0xca00ca4d0020,0xca00ca4d011f,0xc200c24c011f,0xc200c24c001e,0xb900b94b001e,0xb900b94b001d,0xb900b94b001c,0xb100b14a001b,0xb100b14a001a,0xa800a849001a,0xa800a8490019,0x9e009e480018]
  | 56 => #[0x9e009e480017,0x940094470016,0x940094470015,0x890089460014,0x890089460013,0x7d007d450012,0x7d007d450011,0x700070440010,0x70007044000f,0x61006143000e,0x61006143000d,0x61006143000c,0x4f004f42000b,0x4f004f42000a,0x380038410007,0x400004,0x3f0003,0x3e0007,0x3e0008,0x3e0009,0x3e000a,0x3e000b,0x3e000c,0x3e000d,0x3d000d,0x3e000e,0x3e000f,0x3e0010,0x3e0011,0x3e0012,0x3e0013,0x3e0014,0x3e0015,0x3e0016,0x3e0017,0x3e0018,0x3f0018,0x3f0019,0x3f001a,0x3f001b,0x3f001c,0x40001d,0x40001e,0x40001f,0x380038410020,0x380038410021,0x380038410022,0x4f004f420023,0x4f004f420024,0x610061430025,0x610061430026,0x700070440027,0x700070440028,0x7d007d450029,0x7d007d45002a,0x89008946002b,0x89008946002c,0x94009447002c,0x94009447002d,0xa800a849002f,0xed00ed520138,0xed00ed520139,0xf400f4530139,0xfa00fa54013a]
  | 57 => #[0x100010055013b,0x106010656023b,0x10c010c57023c,0x112011258023c,0x112011258023d,0x118011859023d,0x126011859033d,0x11d011d5a023d,0x126011d5a033d,0x12601235b033e,0x12801285c033e,0x14e012d5d043e,0x14e012d5d043f,0x14e01325e043f,0x14f01385f043f,0x14f013d60043f,0x16e013d60053f,0x16f014161053f,0x16f014662053f,0x188014662063f,0x189014b63063f,0x189014b63063e,0x18a015064063e,0x19d015064073e,0x19c015064073d,0x19b015064073c,0x1a9015064083c,0x1a8015064083b,0x1a9015465083b,0x1a8015465083a,0x1a6015064083a,0x1af0150640939,0x1ad0150640938,0x1aa0150640937,0x1a80150640936,0x1a6014b630936,0x1ab014b630a35,0x1a8014b630a34,0x1a30146620a33,0x1a00146620a32,0x1a60146620b32,0x1a40141610b32,0x19a0141610a31,0x1a00141610b31,0x19d0141610b30,0x197013d600b2f,0x194013d600b2e,0x18e01385f0b2d,0x19201385f0c2d,0x18801325e0c2b,0x17e012d5d0c29,0x17701285c0c28,0x16f01235b0d26,0x14c010c570e20,0xf900d14e0f15,0xc100b349110e,0xa5009d47110b,0x790076441107,0x3d1303,0x3c1304,0x3a1307,0x391408,0x38140a,0x37140c]
  | 58 => #[0x36140d,0x35140e,0x341410,0x341510,0x331512,0x321513,0x321514,0x311515,0x311616,0x301617,0x301517,0x301618,0x2f1619,0x2f161a,0x2e161a,0x2e161b,0x2e161c,0x2d161c,0x2d161d,0x2d171e,0x2c161f,0x2c171f,0x22000f2c1720,0x4200292c1721,0x57003b2c1722,0x44002a2b1722,0x59003c2b1723,0x6b004a2b1724,0x7000502b1824,0x7f005c2b1825,0x81005d2a1826,0x8f00682a1827,0x9b00722a1828,0xa7007b2a1829,0xb300842a182a,0xb600892a192a,0xc100912a192b,0xcc00992a192c,0xd600a02a192d,0xe000a72a192e,0xe900ae2a192f,0xf200b42a1930,0xf600b92a1a30,0xff00bf2a1a31,0x10800c52a1a32,0x11100ca2a1a33,0x11f00d42b1a34,0x12800d92b1a35,0x12b00de2b1b35,0x13300e32b1b36,0x13800e72c1b36,0x14000ec2c1b37,0x14900f02c1b38,0x14d00f42d1b38,0x15500f82d1b39,0x15800fd2d1c39,0x16001012d1c3a,0x16501042e1c3a,0x16c01082e1c3b,0x171010b2f1c3b,0x178010f2f1c3c,0x17c0111301c3c,0x1800117301d3c,0x184011a311d3c]
  | 59 => #[0x18b011d311d3d,0x18f0120321d3d,0x1930122331d3d,0x19a0125331d3e,0x19e0128341d3e,0x1a1012d341e3e,0x1a50130351e3e,0x1af0135361e3f,0x1b30137371e3f,0x1b60139381e3f,0x1bd0141391f3f,0x1c001433a1f3f,0x1c401453b1f3f,0x1c701473c1f3f,0x1ca01493d1f3f,0x1cd014f3d203f,0x1ce014b3e1f3f,0x1d101513e203f,0x1cd01503f203e,0x1d1015240203e,0x1d3015441203e,0x1cd015241203d,0x1d0015442203d,0x1d2015942213d,0x1d5015b43213d,0x1cf015943213c,0x1d2015b44213c,0x1d5015c45213c,0x1ce015a45213b,0x1d1015c46213b,0x1d4016146223b,0x1d0016147223a,0x1cc0161482239,0x1c90160492238,0x1c3015e492237,0x1c801654a2337,0x1c101624a2336,0x1be01624b2335,0x1b801604b2334,0x1bb01624c2334,0x1b4015f4c2333,0x1b001614c2432,0x1a8015a4c2331,0x1ad01604d2431,0x1a7015d4d2430,0x1a0015a4d242f,0x19a01574d242e,0x19701574e242d,0x19101544e242c,0x18c01544e252b,0x18601504e252a,0x180014d4e2529,0x17a01494e2528,0x17401464e2527,0x16e01424e2526,0x168013e4e2525,0x16901414e2625,0x163013d4e2624,0x15c01374e2523,0x15d01394e2623,0x15701354e2622,0x14d012d4d2621,0x14701294d2620,0x14101254d261f]
  | 60 => #[0x13b01214d261e,0x135011d4d261d,0x12b01144c261c,0x12c01164c271c,0x12601114c271b,0x120010d4c271a,0x11a01084c2719,0x11000ff4b2718,0x10a00fb4b2717,0x10400f64b2716,0xf900ec4a2715,0xf300e84a2714,0xe800dd492713,0xe200d9492712,0xe300d9492812,0xdd00d5492811,0xd100ca482810,0xcb00c548280f,0xb900b447280d,0xb400af47280c,0xa700a346280b,0x940091452909,0x7f007d442907,0x3c2a03,0x3a2a06,0x382a08,0x362b0b,0x342b0e,0x13a00fb12303d,0x13d00fe12313d,0x149010712313e,0x14d010b13313e,0x15d011714313f,0x162011c15313f,0x166012016313f,0x169012316323f,0x16d012717323f,0x172012b18323f,0x16c012719323e,0x170012b1a323e,0x175012f1b323e,0x16b01281b323d,0x171012f1c333d,0x17601331d333d,0x16c012c1d333c,0x17001301e333c,0x17501341f333c,0x16b012c1f333b,0x16f013020333b,0x174013421333b,0x16a012d21333a,0x16e013122333a,0x165012a223339,0x169012e233339,0x164012b243338,0x15f0128253337,0x161012b253437,0x165012f263437,0x15c0127263436,0x160012c273436,0x15b0129283435,0x1520121283434,0x1570126293434,0x15201232a3433]
  | 61 => #[0x15701272b3433,0x14d01202b3432,0x14401182b3431,0x149011d2c3431,0x144011a2d3430,0x14001172e342f,0x13c01152f342e,0x139011430352d,0x12e010b30342c,0x135011231352c,0x12c010a31352b,0x131010f32352b,0x128010832352a,0x1240105333529,0x1200103343528,0x11700fb343527,0x11400f9353526,0x10b00f1353525,0x11000f7363525,0x10700ef363524,0x10d00f5373524,0x10400ed373523,0xfb00e5373522,0xf800e4383521,0xef00dc383520,0xf500e2393520,0xec00da39351f,0xeb00da3a361e,0xe200d23a361d,0xd800c93a351c,0xd900ca3a361c,0xe000d13b361c,0xd700c93b361b,0xce00c13b361a,0xd500c83c361a,0xcc00c03c3619,0xc300b83c3618,0xba00b03c3617,0xc200b73d3617,0xb900af3d3616,0xb000a73d3615,0xa7009f3d3614,0xa7009f3e3613,0x9e00973e3612,0x94008e3e3611,0x8b00853e3610,0x8c00873f360f,0x83007f3f360e,0x7a00763f360d,0x70006d3f360c,0x6600633f360b,0x5c005a3f360a,0x590057403608,0x4f004e403607,0x50004e403707,0x460045403706,0x3c003b403605,0x320031403704,0x270027403703,0x1c001c403702,0xf000f403701,0x403700,0x3e3704,0x3e3705]
  | 62 => #[0x3d3707,0x3d3708,0x1d001b3d3709,0x3c370a,0x2a00273c370b,0x3e003b3c370c,0x3800343b370d,0x4a00463b370e,0x5900553b370f,0x4700423a370f,0x5700523a3710,0x6600603a3711,0x65005e393712,0x73006c393813,0x74006c383814,0x73006b383714,0x810078383815,0x75006c373815,0x820079373816,0x8e0085373817,0x84007a363817,0x900086363818,0x9c0091363819,0x920087353819,0x9e009235381a,0xa1009434381b,0xad009f34381c,0xa4009633381c,0xb000a133381d,0xbb00ab33381e,0xb300a332381e,0xbe00ae32381f,0xb600a631381f,0xc200b0313820,0xc500b3303821,0xd100bd303822,0xc900b62f3822,0xcd00b92e3823,0xd800c32e3824,0xdd00c62d3825,0xd500bf2c3825,0xe100c92c3826,0xec00d22c3827,0xe500cc2b3827,0xf000d62b3828,0xea00cf2a3828,0xf500d92a3829,0xee00d3293829,0xf900dc29382a,0xf300d628382a,0xfe00e028382b,0xf800da27382b,0x10300e327382c,0x10800e726382d,0x10200e125382d,0x10d00eb25382e,0x11200ee24382f,0x10d00e923382f,0x11800f2233830,0x11d00f6223831,0x11700f1213831,0x12400fc213932,0x12800fe203833,0x12400fb1f3933]
  | 63 => #[0x12f01041f3934,0x12800fd1e3834,0x12a00ff1e3934,0x13501081e3935,0x13001031d3935,0x13601071c3936,0x13c010b1b3937,0x14101101a3938,0x13c010b193938,0x1470114193939,0x143010f183939,0x14e011818393a,0x149011317393a,0x14f011816393b,0x14a011315393b,0x155011c15393c,0x150011814393c,0x14c011313393c,0x157011c13393d,0x152011712393d,0x158011c11393e,0x1d00142f3817,0x13000d313815,0x90006323813,0x30002333812,0x343811,0x353810,0x35380f,0x36380e,0x38380c,0x38380b,0x39380a,0x3b3807,0x3c3805,0x470047413804,0x6c006a423807,0x840082433809,0x8b008943380a,0x9b009844380b,0xa2009e44380c,0xa900a544380d,0xb700b345380e,0xbe00b945380f,0xbd00b845370f,0xc500bf453810,0xcb00c5453811,0xcb00c5453711,0xd200cb453712,0xd800d1463712,0xdf00d7463713,0xe600dd463714,0xed00e3463715,0xf300e9463716,0xfa00ef463717,0x10100f5463718,0x10800fb463719,0x10f010146371a,0x116010746371b,0x11d010d46371c,0x124011346371d,0x12c011946371e,0x133011f46371f,0x13a0125463720,0x141012b463721]
  | 64 => #[0x1480131463722,0x14f0136463723,0x156013c463724,0x15a013e453725,0x1610144453726,0x1680149453727,0x1670148453627,0x16f014f453728,0x1770155453729,0x172014f443629,0x179015544362a,0x180015a44362b,0x17d015743362b,0x184015d43362c,0x18c016243362d,0x188015f42362d,0x190016442362e,0x197016a42362f,0x194016741362f,0x19b016c413630,0x1a30171413631,0x19f016e403631,0x1a70174403632,0x1a301703f3632,0x1ab01763f3633,0x1b3017b3f3634,0x1af01783e3634,0x1b7017d3e3635,0x1b3017a3d3635,0x1bb017f3d3636,0x1b7017c3c3636,0x1bf01813c3637,0x1ba017b3b3537,0x1c301833b3638,0x1be017d3a3538,0x1c601833a3539,0x1c30180393539,0x1c7018238353a,0x1c4017f37353a,0x1cc018437353b,0x1c8018136353b,0x1cd018335353c,0x1c9018034353c,0x1d2018534353d,0x1ce018233353d,0x1cb017f32353d,0x1d3018532353e,0x1d0018231353e,0x1ce017f31343e,0x1cc017f30353e,0x1c701792f343e,0x1c101722b343f,0x1bd016f2a343f,0x1ba016c29343f,0x1b6016928343f,0x1b2016627343f,0x1b0016327333f,0x1ad016026333f,0x1a4015a26333e,0x1a0015625333e,0x19c015324333e,0x193014d24333d,0x18f014923333d,0x185014323333c]
  | 65 => #[0x181013f22333c,0x178013822333b,0x171013121323b,0x168012a21323a,0x15e0123213239,0x159011f203239,0x14f0117203238,0x1450110203237,0x13b0108203236,0x1310100203235,0x12e00fd203135,0x12600f7203234,0x12400f4203134,0x11900ec203133,0x10e00e3203132,0x10300da203131,0xf700d0203130,0xfe00d6213130,0xf200cc21312f,0xe600c221312e,0xda00b821312d,0xcd00ad21312c,0xd500b422312c,0xc800a922312b,0xb8009a22302a,0xb20096233029,0xa40089233028,0x9f0085243027,0x8f0077243026,0x890072253025,0x770062253024,0x71005d263023,0x5c0049263022,0x550044273021,0x380028273020,0x28001a282f1f,0x1a000e292f1e,0x292f1d,0x2a2f1c,0x2a2f1b,0x2b2f1a,0x2c2f19,0x2c2f18,0x2d2f17,0x2e2f16,0x2e2e15,0xf500ec4c2b12,0x119010c4f2a16,0x12a011a502b18,0x1380125512a1a,0x142012e522a1b,0x151013a532a1d,0x1600145542a1f,0x16a014c552a20,0x169014b552920,0x1790157562a22,0x1780156562922,0x17d0159562923,0x1870160572924,0x1900166582925,0x195016a582926,0x19b016d582927,0x19e0170592927,0x1a40173592928]
  | 66 => #[0x1aa0176592929,0x1ac01765a2829,0x1b3017c5a292a,0x1b7017c5a282b,0x1c001815b282c,0x1c601835b282d,0x1cb01865b282e,0x1ce01885c282e,0x1d4018a5c282f,0x1da018d5c2830,0x1de018b5c2731,0x1e4018d5c2732,0x1ed01905d2733,0x1f301925d2734,0x1f801945d2735,0x1fe01955d2736,0x20401975d2737,0x20201925d2637,0x20801935d2638,0x20601925c2638,0x20b01935c2639,0x21101945c263a,0x20f018e5c253a,0x21701955c263b,0x213018e5b253b,0x219018f5b253c,0x216018e5a253c,0x21c018f5a253d,0x21a018e59253d,0x220018f59253e,0x21d018959243e,0x21b018858243e,0x218018757243e,0x21e018857243f,0x21c018756243f,0x219018755243f,0x217018055233f,0x214017f54233f,0x212017e53233f,0x20f017d52233f,0x20d017c51233f,0x20a017651223f,0x208017550223f,0x1ff01734f223e,0x1fc01724e223e,0x1fa01714d223e,0x1ee01684c213d,0x1ec01674b213d,0x1e301644a213c,0x1e0016249213c,0x1d7015f48213b,0x1d4015948203b,0x1d1015847203b,0x1cb015647203a,0x1c8015446203a,0x1bf0151452039,0x1b5014d442038,0x1b30147441f38,0x1b2014b432038,0x1ab0148432037,0x1a60141421f37,0x19f013f421f36,0x195013a411f35,0x18b0135401f34]
  | 67 => #[0x1850132401f33,0x181012f3f1f33,0x17a012c3f1f32,0x17801273f1e32,0x17401243e1e32,0x16d01213e1e31,0x166011d3e1e30,0x162011a3d1e30,0x15b01163d1e2f,0x14f010f3c1e2e,0x148010b3c1e2d,0x14201033b1d2d,0x13a00ff3b1d2c,0x13300fb3b1d2b,0x12c00f73b1d2a,0x12000ed3a1d29,0x11800e93a1d28,0x11100e43a1d27,0x10b00df391d27,0x10200d6391c26,0xfa00d1391c25,0xf200cc391c24,0xea00c6391c23,0xdc00ba381c22,0xd300b4381c21,0xcb00ad381c20,0xc900aa381b20,0xc000a4381b1f,0xb8009d381b1e,0xaf0096381b1d,0xa6008e381b1c,0x9c0086381b1b,0x92007e381b1a,0x880076381b19,0x7b006a381a18,0x700060381a17,0x640055381a16,0x560049381a15,0x59004d391a14,0x4b0040391a13,0x3a0030391a12,0x22001a391a11,0x391910,0x3a190f,0x3a190e,0x3a190d,0x3a190c,0x3a190b,0x3b190a,0x3b1909,0x3b1808,0x3c1807,0x3c1806,0x3d1803]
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
  k < 4342 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4320 : ∀ i : Fin 22, validPacked (4320+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4342) : validPacked i := by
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
def localPhase0 : Phase := ⟨293,73,1536,128⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x180017001600150015001400130013001200110010000f000e000d000d000c,0x25002400230023002200210020001f001e001e001d001c001b001a001a0019,0x3200310030002f002e002d002d002d002c002b002a00290028002700270026,0x40003f003e003d003c003b003b003a00390038003700360035003500340033,0x49004800480048004700470046004500450044004400440043004200410041,0x520051005100510050004f004f004e004d004d004c004c004b004a00490049,0x59005900580058005800570057005700560056005500550055005400530053,0x5d005d005d005d005d005d005d005c005c005b005a005a005a005900590059,0x600060005f005e005e005e005e005e005e005e005e005d005d005e005d005d,0x65006500640063006300630062006200620061006100600060006000600060,0x6c006c006c006b006b006b006a006900690069006800670067006700660065,0x750075007500740074007300720071007100710070006f006f006e006d006d,0x8200810080007f007e007d007c007b007a0079007800770077007700760076,0x8f008e008d008c008b008a0089008800870086008600850085008400830082,0x9c009b009a0099009900980098009700960095009400930092009100910090,0xaa00a900a800a700a600a500a400a300a200a200a100a000a0009f009e009d,0xb800b700b600b500b500b400b300b200b100b000af00ae00ad00ad00ac00ab,0xc600c500c400c300c200c100c000bf00be00bd00bd00bd00bc00bb00ba00b9,0xd100d000d000cf00cf00ce00cd00cd00cc00cb00ca00c900c800c700c700c6,0xde00dd00dc00dc00db00da00d900d800d800d700d600d600d500d400d300d2,0xe900e800e700e600e600e500e500e400e300e300e200e100e000df00df00de,0xf300f200f100f100f000f000ef00ef00ee00ee00ed00ed00ec00eb00eb00ea,0xfe00fe00fd00fd00fd00fc00fc00fb00fa00f900f800f700f600f500f400f4,0x1070107010601060105010501050104010401030102010201010100010000ff,0x110010f010f010f010e010e010e010d010c010c010b010b010a010901090108,0x117011701170116011601150114011401140113011301130112011101100110,0x11c011b011b011b011b011a011a011a011a0119011901190118011801180118,0x11f011f011f011f011e011e011d011d011d011d011d011d011c011c011c011c,0x12401240123012301230123012201220122012201210121012101210120011f,0x12a012a012a0129012801280127012701260126012601250125012501250124,0x132013201320131013001300130012f012f012e012e012d012d012c012b012b,0x13c013b013a0139013901380138013701360136013601350134013401340133,0x146014501440143014301420142014101400140013f013f013e013d013d013c,0x156015501540153015201510150014f014e014d014c014b014a014901480147,0x16401640163016201610160015f015e015d015c015b015a0159015801580157,0x172017201710170016f016e016d016d016c016b016a01690168016701660165,0x180017f017e017d017d017c017b017b017a0179017801770176017501740173,0x18e018d018c018b018a01890188018701860185018401840183018201820181,0x199019801970197019601950195019401940193019201910190018f018f018e,0x1a401a301a301a201a201a101a0019f019f019e019e019d019c019b019b019a,0x1ad01ad01ac01ac01ac01ab01ab01aa01aa01a901a801a701a601a501a501a5,0x1b501b501b401b401b401b301b201b201b101b101b101b001b001af01ae01ae,0x1c001bf01be01be01bd01bc01bc01bc01bb01b901ba01b901b801b701b601b5,0x1c601c501c501c401c401c401c301c301c301c201c201c201c201c101c101c0,0x1cc01cc01cb01cb01cb01ca01ca01ca01c901c901c801c801c801c701c701c7,0x1d501d501d401d301d301d201d201d101d001d001cf01cf01cf01ce01cd01cc,0x1df01de01de01de01dd01dc01da01db01db01da01d901d801d701d701d701d6,0x1e601e501e401e401e301e301e301e201e201e201e101e101e101e001df01df,0x1ef01ef01ee01ed01ec01ec01eb01ea01ea01e901e901e901e801e801e801e7,0x1f701f701f601f601f501f501f401f401f301f301f201f201f101f101f001f0,0x20102010200020001ff01fe01fe01fd01fd01fc01fc01fb01fa01fa01f901f8,0x20c020c020b020b020a02090208020702060206020502050204020302030202,0x21902180218021702160216021502140213021202110210020f020e020e020d,0x228022702270226022502240223022202210220021f021e021d021c021b021a,0x23702360235023402330233023202310230022f022e022d022c022b022a0229,0x24402430243024202410240023f023e023e023d023c023b023a023902390238,0x25102500250024f024e024d024c024b024a0249024902480247024602460245,0x260025f025e025d025c025c025b025a02590258025702560255025402530252,0x26b026a02690269026802670267026602660265026402630262026102610260,0x27602750275027502740274027302730272027102710270026f026e026d026c,0x280027f027f027e027d027d027d027c027b027b027b027a0279027802770277,0x287028602860286028602850285028402840284028302830283028202810280,0x28b028a028a028a028a028a0289028902890289028902890289028802860288,0x2910290028f028e028e028e028d028d028d028d028d028b028b028b028c028b,0x299029802970297029702960295029502940294029402930292029202900291,0x2a502a402a402a302a202a102a002a0029f029e029e029d029c029a029b029a,0x2af02ae02ae02ad02ac02ab02ab02aa02a902a902a802a802a702a702a602a5,0x2bb02ba02ba02b902b902b802b802b702b602b502b402b302b202b102b002b0,0x2c602c502c502c402c302c302c202c202c102c002bf02bf02be02bd02bc02bb,0x2d202d102d102d002cf02ce02cd02cc02cb02cb02cb02ca02c902c802c702c6,0x2dd02dc02dc02db02da02da02d902d802d802d702d702d602d502d402d402d3,0x2e902e802e802e702e602e602e502e402e302e302e202e202e102e002df02de,0x2f102f002f002ef02ee02ed02ed02ec02ec02eb02e902e902ea02ea02ea02ea,0x2fe02fd02fc02fb02fa02f902f902f802f802f702f602f602f502f402f302f2,0x30b030a03090308030703070306030503040303030203010300030002ff02ff,0x3180317031603160315031403130312031203110310030f030e030e030d030c,0x323032303220322032103210320031f031e031d031c031b031a031a03190319,0x32f032e032e032d032c032b032b032a032a0329032803270326032503240324,0x33b033b033a0339033803380337033603360335033403330332033203310330,0x34403440344034303430342034103400340033f033e033d033c033c033c033b,0x349034903490349034803480348034803470347034603460346034503450345,0x34b034a034a034a034a034a034a034a034a034a034a034a034a034a03490349,0x350034f034f034f034f034e034e034d034d034d034d034d034d034d034c034b,0x356035503550355035403540354035403530352035203520351035103500350,0x35e035e035e035d035c035b035b035a03590359035903580358035803570356,0x36a0369036803670366036503650364036403630362036103610360035f035f,0x37503740373037203720371037103700370036f036f036e036d036c036c036b,0x382038103810380037f037e037d037c037b037a037a03790378037703760376,0x3910390038f038e038d038d038c038b038a0389038803870386038503840383,0x39f039e039e039d039c039b039a039903980398039703960395039403930392,0x3a903a803a803a703a603a503a503a403a303a303a303a203a203a103a003a0,0x3b603b503b503b403b303b203b203b103b003b003af03ae03ad03ac03ab03aa,0x3c103c003c003bf03bf03be03bd03bd03bc03bb03bb03ba03b903b903b803b7,0x3cd03cc03cb03ca03c903c903c803c803c703c603c603c503c503c403c303c2,0x3d603d503d503d503d403d303d203d203d103d003d003cf03cf03ce03ce03cd,0x3e003e003df03df03df03de03dd03dc03dc03db03da03da03d903d803d703d7,0x3ec03eb03eb03ea03ea03e903e803e703e603e503e403e303e303e203e103e1,0x3f303f203f103f103f103f103f003f003ef03ef03ee03ed03ed03ed03ec03ec,0x3fb03fb03fb03fa03f903f903f803f803f703f703f603f603f503f503f403f4,0x402040104000400040003ff03ff03fe03fe03fe03fd03fd03fd03fd03fc03fc,0x409040904080407040704070406040604060406040504040403040304030402,0x40f040f040f040e040e040e040d040d040c040c040b040b040a040a04090409,0x416041604160415041504150415041404140413041204120411041104110410,0x41c041c041c041b041a041a041a0419041904180418032b032b032b04170417,0x426042604260425042404230422042204210420041f041f041e041e041d041d,0x430042f042f042e042d042d042c042c042b042a042a04290429042804280427,0x43c043b043a0439043804380437043604360435043404330432043204310430,0x44904480448044704460445044504440443044204410440043f043e043e043d,0x45704560455045404530453045204510450044f044f044e044d044c044b044a,0x46504640463046204610460045f045e045d045c045c045b045a045904580458,0x4740473047204710470046f046e046d046c046b046b046a0469046804670466,0x47e047d047d047c047c047b047b047a04790478047804770477047604760475,0x4890488048804870486048504850484048404830482048204810480047f047f,0x493049304920492049204910490048f048f048e048e048d048c048b048b048a,0x49c049c049b049a049904980497049704970496049604950495049404940494,0x4a404a304a204a204a204a104a104a104a1049f049f04a0049f049e049d049d,0x4a904aa04a904a804a804a804a804a704a704a704a604a604a604a504a504a4,0x4af04b004af04ae04ae04ae04ae04ad04ad04ad04ad04ac04ac04ac04ab04a9,0x4b804b704b604b604b504b504b504b404b404b404b304b304b304b304b204b1,0x4c004bf04be04bd04bd04bd04bc04bc04bb04bb04ba04b904b904b904b704b8,0x4ca04c904c804c704c604c604c504c504c404c304c304c204c204c204c104c0,0x4d404d404d304d204d104d004d004cf04cf04ce04cd04cd04cc04cc04cb04ca,0x4df04de04dd04dd04dc04db04da04d904d904d804d704d704d604d604d504d5,0x4ea04e904e904e804e804e704e604e504e404e404e404e304e204e104e004e0,0x4f404f304f304f204f104f104f004f004ef04ee04ee04ed04ec04ec04eb04eb,0x5010500050004ff04fe04fd04fd04fc04fb04fa04f904f804f704f604f604f5,0x50c050b050a05090509050805070506050505040503050305020501]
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

def localPhase1 : Phase := ⟨366,73,1536,128⟩
def refs1 : Array ℕ := #[0xc051105100009050f00070007050e000500040004050d0002000200010000,0x51c051b051b051a051a05190518051805170516001105150514051305130512,0x5290529052805280527052605250524052305220521001d0520051f051e051d,0x537053705360535053405330533053205310530052f052e052d052c052b052a,0x541054105400540053f053e053e053d053d053c053c053b053a053a05390538,0x54a054905490549054805480547054605460545054405440543054205420042,0x53054f005100510051054e054e004f054d054d054c054c054b054b054a054a,0x59005900580058005800580058005800560056005600560056005400530053,0x5d005d005d005d005d005d005d005c005c005b005a005a005a005900590059,0x6100610551005f005f005f005f005f005f005f005f0550005d005e0550005d,0x557055705570556055505550554055405530552055205520552006100610061,0x55f055f055f055e055e055e055e055d055d055c055b055a0559055905590558,0x568056805680567056705660565056405630563056305620562056105600560,0x574057305730572057105700570056f056f056e056d056c056b056b056a0569,0x58205810580057f057e057d057c057b057a0579057905780578057705760575,0x58f058e058e058d058c058b058b058a05890588058705860585058405840583,0x59c00aa059b059a059905980597059605950595059405930593059205910590,0xb800b805a300b500b500b400b405a200b100b005a105a0059f00ad059e059d,0x5a600c500c400c300c205a505a400bf00be00bd00bd00bd00bc00bb00ba00b9,0x5b205b105b105b005b005af05ae05ad05ac05ab05aa05a905a805a705a705a6,0x5bf05be05bd05bd05bc05bb05ba05b905b905b805b705b705b605b505b405b3,0x5c905c805c705c605c605c505c505c405c305c305c205c205c105c005c005bf,0x5d305d305d205d105d005d005cf05cf05ce05ce05cd05cd05cc05cb05cb05ca,0x5dd05dd05dc05dc05dc05db05db05da05da05d905d805d705d605d505d405d4,0x5e605e605e505e505e405e305e305e205e205e105e005e005e005df05df05de,0x5ed05ed05ec05ec05eb05ea05ea05ea05e905e905e805e805e805e705e705e7,0x11b011b011b011a011a05f105f005f005f005ef05ef05ef05ef05ee05ee05ed,0x5f405f405f405f305f305f305f305f205f205f205f205f2011c011c011c011b,0x5f805f805f805f805f705f705f705f605f605f605f605f605f505f505f405f4,0x5fe05fe05fd05fd05fc05fc05fa05fa05fb05fa05f905f905f905f905f905f8,0x604060406040603060306030602060106000600060005ff05ff05ff05ff05fe,0x60b060b060b060a0609060906090608060806070607012c0606060606050605,0x13c0610013a0139060f01380138060e0136060d060d0135060c060c060c0133,0x146014501440143014301420142014101400611013f013f013e013d013d013c,0x1560155015401530152015101500612014e014e014c014b014a014901480147,0x16401640615016201610160015f015e0614015c015b015a0613015801580157,0x172061601710170016f016e016d016d016c016b016a01690168016701660165,0x61d017f061c017d061b017c017b061a017a0619017806180176017401740617,0x6270626062506250624062306220186062106200184061f0183061e061e0181,0x6330632063106310630062f062f062e062e062d062c062b062a062906280627,0x63d063c063c063b063b063a0639063806380637063706360636063506350634,0x6450645064406440644064306430642064206410640063f063f063e063e063e,0x64c064c064b064b064b064a0649064906480648064806470647064606460646,0x65706570656065506540654065406530652065206510650064f064e064e064d,0x660065f065f065e065e065e065d065c065c065b065a065a065a065906590658,0x666066606660665066506650664066406640663066206610661066106600660,0x66d066d066c066b066b066a066a066a06690669066906680668066806670667,0x678067706770676067606750674067306730672067106700670066f066f066e,0x680067f067e067e067d067d067c067b067b067b067a067a067a067906780678,0x688068806880687068606860685068406840683068306830682068106810680,0x6900690068f068f068e068e068d068d068c068c068b068b068a068a06890689,0x69a069a06990699069806970697069606960695069506940693069306920691,0x6a506a506a406a406a306a206a106a0069f069f069e069e069d069c069c069b,0x6af0218021806ae021606ad06ac0213021306ab06aa06a906a806a706a706a6,0x228022702270226022502240223022202210220021f021e021d021b021b021a,0x6b302360235023406b202330232023106b1022f022e022d06b0022b022a0229,0x24402430243024202410240023f023e023e023d023c023b06b4023902390238,0x25102500250024f024e024d024c024b024a0249024902480247024602460245,0x260025f025e025d025c025c025b025a02590258025702560255025402530252,0x26b026a02690269026802670267026602660265026402630262026102610260,0x27602750275027502740274027302730272027102710270026f026e026d026c,0x280027f027f027e027d027d027d027c027b027b027b027a0279027802770277,0x6b806b706b606b606b606b506b506b506b506b5028202820282028202810280,0x28e06ba06ba06ba06ba06b906b906b906b906b9028c028c028c06b806b706b8,0x6c006bf06bf06be06be06be06be06bd06bd06bd06bd06bc06bc06bc06bb028e,0x6ca06c906c806c806c706c706c606c506c506c506c406c306c306c106c206c1,0x6d406d306d306d206d206d106d106d006d006cf06ce06ce06cd06cc06cb06ca,0x6de06de06dd06dc06db06da06da06d906d906d806d706d706d606d606d506d4,0x6ea06e906e906e806e706e606e506e406e406e306e206e106e106e006df06df,0x6f506f406f406f306f206f206f106f006ef06ee06ed06ed06ec06eb06eb06ea,0x70207010701070006ff06fe06fd06fc06fb06fa06fa06f906f806f706f706f6,0x70d070c070c070b070a070a0709070807080707070707060705070407040703,0x718071707170716071507150714071307120712071102e202e10710070f070e,0x71d071c02f002ef071b071a071a02ec02ec02eb02e902e902ea02ea02ea0719,0x72a072907280727072607250724072307230722072107210720071f02f4071e,0x738073707360735073407340733073207310730072f072e072d072c072b072b,0x7460745074407440743074207410740073f073e073e073d073c073b073a0739,0x754075407530752075107510750074f074e074d074c074b074a074907480747,0x75f075e075e075d075c075b075b075a075a075907580757041a075607550755,0x768076807670766076507650764076307630762076207620761076107610760,0x77007700770076f076f076e076d076c076c076b076b076a0769076907690768,0x34a034a034a034a034a034a034a034a034c034c034c07710771077107710347,0x34b034a034a034a034a034a034a034a034a034a034a034a034a034a034a034a,0x350034f034f034f034f034e034e034d034d034d034d034d034d034d034c034b,0x356035503550355035403540354035403530352035203520351035103500350,0x35e035e035e035d035c035b035b035a03590359035903580358035803570356,0x36a0369036803670366036503650364036403630362036103610360035f035f,0x77403740374077303720371037107720370036f036f036e036d036c036c036b,0x383077d077d077c077b037f077a0779037c0778077807770776037807750775,0x7880787039007860785078507840783038b07820389078107800780077f077e,0x39f078e078e039d078d039b039b0399078c0398078b078a0396039403940789,0x3a9078f078f03a703a603a503a503a403a303a303a303a203a203a103a003a0,0x798079707970796079507940794079303b00792079103ad03ad079003aa03aa,0x7a307a207a207a107a107a0079f079f079e079d079d079c079b079a07990799,0x7ad07ac07ac07ab07aa07aa07a907a907a807a707a707a607a607a507a407a4,0x7b707b607b607b507b407b307b307b207b107b007b007af07af07ae07ae07ad,0x7c207c207c107c007c007bf07be07bd07bd07bc07bb07bb07ba07b907b807b8,0x7d007cf07cf07ce07ce07cd07cc07cb07ca07c907c807c707c607c507c407c3,0x7d807d707d707d607d607d607d507d507d407d407d307d207d207d207d107d1,0x4000400040003ff07de07de07de07dd07dc07dc07dc07db07da07da07d907d9,0x7e307e407e307e207e207e107e107e107e007e007e007df07df07df04020402,0x7ea07ea07ea07e907e807e807e807e807e707e707e707e607e507e507e507e3,0x7f007f007f007ef07ef07ef07ef07ee07ed07ed07ed07ec07eb07eb07eb07eb,0x33003300330033103310331033107f507f507f407f307f307f207f207f207f1,0x7fc07fc07fc07fb07fa07f907f907f807f807f707f7075b075b075b07f607f6,0x8060806080608050804080308020802080108010800080007ff07fe07fd07fd,0x810080f080f080e080d080d080c080c080b080a080a08090809080808080807,0x43c043a043a0439043808180817043608160815081408130812081208110810,0x44904480448044704460445044504440443044204410440043f043e043e043d,0x45704560455045404530453045204510450044f044f044e044d044c044b044a,0x46504640463046204610460045f045e045d045c045c045b045a045904580458,0x474081a047204710470046f046d046d0819046b046b046a0469046804670466,0x47e08200820047c081f047b047b081e0479081d081d0477081c04760476081b,0x82b082a08290828082808270826082508250824082308230480082208210821,0x8340834083308330833083208310830082f082e082e082d082d082c082c082b,0x83b083b083b083a083a08390838083808380837083708360836083508350835,0x8430842084108400840083f083f083f083f083e083e083e083e083d083d083c,0x848084908480847084708470847084608450845084508450845084408430843,0x84e084f084e084d084d084c084c084c084b084b084b084b04b104b1084a0848,0x85408550854085308530853085308520852085108510851085008500850084e,0x85c085d085c085b085b085b085a085a08590859085908580858085808570856,0x8670866086508640863086208620862086108610861086008600860085f085e,0x8700870086f086e086d086c086c086b086a0869086908690868086808680867,0x87a087908780878087708760876087508750874087308730872087208710871,0x8850884088408830883088208810880087f087f087f087e087d087d087c087b,0x88f088e088e088d088c088c088b088b088a0889088908880887088708860886,0x89b0500089a0899089808970897089608950894089308920892089108910890,0x50c050b050a08a108a10508050708a0089f089e0503089d089c089b]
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

def localPhase2 : Phase := ⟨293,73,1664,128⟩
def refs2 : Array ℕ := #[0x8ae08ad08ac08ac08ab08aa08aa08a908a808a708a608a508a408a408a308a2,0x8bc08bb08ba08b908b908b808b708b708b608b508b408b308b208b108b008af,0x8c908c808c708c708c608c508c408c308c208c208c108c008bf08be08be08bd,0x8d608d508d408d308d208d108d108d108d008cf08ce08cd08cc08cb08cb08ca,0x8e508e408e308e208e108e008df08de08dd08dc08db08da08d908d908d808d7,0x8ef08ee08ee08ee08ed08ed08ec08eb08eb08ea08e908e908e808e708e608e6,0x8fa08f908f908f808f708f608f508f408f308f308f208f208f108f008ef08ef,0x900090008ff08ff08ff08fe08fe08fe08fd08fd08fc08fc08fc08fb08fb08fb,0x904090409040903090309040903090309030902090209020902090109000900,0x907090709060905090509050905090509050905090409040904090409040904,0x90e090e090d090c090c090b090a090a090a0909090909080908090809070907,0x9150915091509140914091409130912091209120911091009100910090f090e,0x91e091e091e091d091d091c091b091a091a091a091909180918091709160916,0x92b092a092909280927092609250924092309220921092009200920091f091f,0x9360935093409330932093209310930092f092e092e092d092d092c092c092b,0x944094309420941094109400940093f093e093d093c093b093a093909380937,0x94f094e094d094d094c094b094b094a09490949094809470947094609460945,0x95d095c095b095a095a09590958095709560955095409530952095209510950,0x968096709660966096509640964096309620961096109610960095f095f095e,0x9720971097109700970096f096e096e096d096c096c096b096a096909690968,0x97d097c097b097b097a09790979097809780977097609760975097409740973,0x98709860986098509850984098409830982098209810980097f097e097e097d,0x990098f098e098e098d098d098c098c098b098b098a098a0989098809880988,0xfe00fe00fd00fd00fd00fc00fc00fb00fa00f900f800f8099200f509910991,0x9950995010609940993010501050104010401030102010201010100010000ff,0x99e099d099d099d099c099c099c099b099a099a099909990998099709970996,0x9a609a609a609a509a509a409a309a309a309a209a209a209a109a0099f099e,0x9ad09ac09ab09ab09ab09aa09aa09aa09aa09a909a809a809a709a709a709a7,0x9b009b009b009b009af09af09ae09ae09ae09ae09ae09ae09ad09ad09ad09ad,0x9b609b609b509b509b509b509b409b409b409b409b209b309b309b209b109b0,0x9bc09bc09bc09bb09ba09ba09b909b909b809b809b809b709b709b709b709b6,0x9c609c609c509c409c309c309c309c209c209c109c009bf09bf09be09bd09bd,0x9d109d009cf09ce09ce09cd09cc09cb09ca09ca09ca09c909c809c809c809c7,0x9db09db09da09d909d909d809d809d709d609d609d509d409d309d209d209d1,0x9eb09ea09e909e809e709e609e509e409e309e209e109e009df09de09dd09dc,0x9f909f909f809f709f609f509f409f309f209f109f009ef09ee09ed09ed09ec,0xa070a070a060a050a040a030a020a020a010a0009ff09fe09fd09fc09fb09fa,0xa140a130a130a120a120a110a100a100a0f0a0e0a0d0a0c0a0b0a0a0a090a08,0xa220a210a200a1f0a1e0a1d0a1d0a1c0a1b0a1a0a190a190a180a170a160a15,0xa2d0a2c0a2b0a2b0a2a0a290a280a270a270a260a250a250a240a230a230a22,0xa390a380a370a360a360a350a350a340a340a330a330a320a310a300a2f0a2e,0xa420a420a410a410a410a400a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3a0a3a0a3a,0xa4a0a4a0a490a490a490a480a480a480a470a470a460a450a450a440a430a43,0xa530a520a510a510a500a4f0a4f0a4f0a4e0a4d0a4d0a4d0a4c0a4c0a4b0a4a,0xa590a580a580a570a570a570a560a560a560a550a550a550a550a540a540a53,0xa5f0a5f0a5e0a5e0a5e0a5d0a5d0a5d0a5c0a5c0a5b0a5b0a5b0a5a0a5a0a5a,0xa670a670a660a660a660a650a650a640a630a630a620a610a610a600a600a5f,0xa720a710a700a700a6f0a6e0a6d0a6d0a6d0a6d0a6c0a6b0a6a0a6a0a690a68,0xa790a780a780a780a770a770a760a750a750a750a740a740a740a730a720a72,0xa820a820a810a800a7f0a7f0a7e0a7d0a7d0a7c0a7c0a7c0a7b0a7b0a7b0a7a,0xa8a0a8a0a890a890a880a880a870a870a860a860a850a850a840a840a830a83,0xa950a950a940a940a930a920a920a910a910a900a8f0a8e0a8d0a8c0a8c0a8b,0xaa00aa00a9f0a9f0a9e0a9d0a9d0a9c0a9b0a9b0a9a0a9a0a990a980a970a96,0xaad0aac0aac0aab0aaa0aaa0aa90aa80aa70aa60aa60aa50aa40aa30aa20aa1,0xabb0aba0aba0ab90ab80ab70ab60ab50ab40ab30ab30ab20ab10ab00aaf0aae,0xac90ac80ac80ac70ac60ac60ac50ac40ac30ac20ac10ac00abf0abe0abd0abc,0xad60ad50ad50ad40ad30ad20ad20ad10ad10ad00acf0ace0acd0acc0acb0aca,0xae30ae20ae20ae10ae00adf0adf0ade0add0adc0adc0adb0ada0ad90ad80ad7,0xaf20af10af00aef0aee0aee0aed0aec0aeb0aea0ae90ae80ae70ae60ae50ae4,0xafe0afd0afc0afc0afb0afa0afa0af90af90af80af70af60af50af40af30af2,0xb090b080b080b080b070b070b060b060b050b040b030b020b010b000b000aff,0xb120b120b120b110b100b100b100b0f0b0e0b0e0b0d0b0c0b0b0b0a0b0a0b0a,0xb180b180b180b180b180b170b160b150b150b150b140b140b140b130b130b12,0xb1c0b1b0b1b0b1b0b1b0b1b0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b190b180b19,0xb210b210b200b1f0b1f0b1f0b1e0b1e0b1e0b1e0b1e0b1c0b1c0b1c0b1d0b1c,0xb2a0b290b280b280b280b270b260b260b250b250b240b230b220b220b210b21,0xb360b350b340b330b320b310b300b300b2f0b2e0b2e0b2d0b2c0b2b0b2b0b2b,0xb400b3f0b3f0b3e0b3d0b3c0b3c0b3b0b3a0b3a0b390b390b380b380b370b36,0xb4c0b4b0b4b0b4a0b4a0b490b480b470b460b450b440b430b420b420b410b41,0xb570b560b560b550b540b540b530b530b520b510b500b500b4f0b4e0b4d0b4c,0xb630b620b620b610b600b5f0b5f0b5e0b5d0b5d0b5c0b5b0b5a0b590b580b57,0xb6e0b6d0b6d0b6c0b6b0b6b0b6a0b690b690b680b680b670b660b650b650b64,0xb7a0b790b790b780b770b770b760b750b740b730b720b720b710b700b700b6f,0xb7f0b7e0b7e0b7d0b7c0b770b770b780b780b790b7a0b7a0b7b0b7b0b7b0b7b,0xb8b0b8a0b8a0b890b880b870b870b860b860b850b840b840b830b820b810b80,0xb990b980b970b960b950b950b940b930b920b910b900b8f0b8e0b8e0b8d0b8c,0xba50ba40ba30ba30ba20ba10ba10ba00ba00b9f0b9e0b9d0b9c0b9c0b9b0b9a,0xbb00bb00baf0baf0bae0bae0bad0bac0bab0baa0ba90ba80ba70ba70ba60ba6,0xbbd0bbc0bbb0bba0bb90bb80bb80bb70bb70bb60bb50bb40bb30bb20bb10bb1,0xbc90bc90bc80bc70bc60bc60bc50bc40bc40bc30bc20bc10bc00bc00bbf0bbe,0xbd00bd00bd00bcf0bcf0bce0bce0bcd0bcd0bcd0bcc0bcb0bca0bca0bca0bc9,0xbd50bd50bd50bd50bd40bd40bd40bd40bd30bd30bd20bd20bd20bd10bd10bd1,0xbd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd50bd5,0xbda0bd90bd90bd90bd90bd80bd80bd70bd70bd70bd70bd70bd70bd70bd70bd6,0xbe00bdf0bdf0bdf0bde0bde0bde0bde0bdd0bdc0bdc0bdc0bdb0bdb0bda0bda,0xbe80be80be80be70be60be50be50be40be30be30be30be20be20be20be10be0,0x36a03690369036703660bee0bee036403640bed0bec0beb0beb0bea0be90be9,0x37503740373037203720371037103700370036f036f036e036d036c036c036b,0x382038103810380037f037e037d037c037b037a037a03790378037703760376,0xbf70bf60bf50bf40bf30bf30bf2038b038a0bf10bf0038703860bef03840383,0xc050c040c040c030c020c010c000bff0bfe0bfe0bfd0bfc0bfb0bfa0bf90bf8,0xc0f0c0e0c0e0c0d0c0c0c0b0c0b0c0a0c090c090c090c080c080c070c060c06,0xc1d0c1c0c1b0c1a0c190c180c180c170c160c160c150c140c130c120c110c10,0xc280c270c270c260c260c250c240c240c230c220c220c210c200c200c1f0c1e,0xc340c330c320c310c300c300c2f0c2f0c2e0c2d0c2d0c2c0c2c0c2b0c2a0c29,0xc3f0c3e0c3e0c3e0c3d0c3c0c3b0c3a0c390c380c370c360c360c350c350c34,0xc490c490c480c480c480c470c460c450c450c440c430c430c420c410c400c40,0xc520c510c510c500c500c4f0c4e0c4e0c4d0c4d0c4c0c4c0c4c0c4b0c4a0c4a,0xc590c580c570c570c570c570c560c560c550c550c540c530c530c530c520c52,0xc630c630c630c620c610c610c600c5f0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c5a,0xc690c690c680c680c680c670c670c660c660c660c650c650c650c650c640c64,0xc710c710c700c6f0c6f0c6f0c6e0c6e0c6e0c6e0c6d0c6c0c6b0c6b0c6a0c69,0xc770c770c770c760c760c760c750c750c740c740c730c730c720c720c710c71,0xc7e0c7f0c7e0c7d0c7d0c7d0c7d0c7c0c7c0c7b0c7a0c7a0c790c790c790c78,0xc870c870c870c860c850c850c850c840c840c830c830c820c820c820c810c80,0xc900c900c900c8f0c8e0c8e0c8d0c8d0c8c0c8b0c8a0c8a0c890c890c880c88,0xc9a0c990c990c980c970c970c960c960c950c940c940c930c930c920c920c91,0xca60ca50ca40ca30ca20ca10ca00c9f0c9f0c9e0c9e0c9d0c9c0c9c0c9b0c9a,0xcb40cb30cb20cb10cb00caf0caf0cae0cad0cac0cab0caa0ca90ca80ca80ca7,0xcc20cc10cc00cbf0cbe0cbe0cbd0cbc0cbb0cba0cba0cb90cb80cb70cb60cb5,0xcd00ccf0cce0ccd0ccc0ccb0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc3,0xcdf0cde0cdd0cdc0cdb0cda0cd90cd80cd70cd60cd60cd50cd40cd30cd20cd1,0xcea0ce90ce80ce70ce70ce60ce60ce50ce40ce30ce30ce20ce20ce10ce10ce0,0xcf70cf60cf50cf40cf30cf20cf20cf10cf10cf00cef0cef0cee0ced0cec0ceb,0xd010d010d000d000d000cff0cfe0cfd0cfd0cfc0cfc0cfb0cfa0cf90cf90cf8,0xd090d090d080d070d060d050d050d050d050d040d040d030d030d020d020d02,0xd120d110d110d100d100d0f0d0e0d0e0d0e0d0c0d0c0d0d0d0c0d0b0d0a0d0a,0xd180d180d180d170d170d170d160d150d150d150d140d140d140d130d130d12,0xd1e0d1e0d1e0d1d0d1d0d1d0d1d0d1b0d1b0d1c0d1b0d1a0d1a0d1a0d190d18,0xd240d240d230d230d220d220d220d210d210d210d200d200d200d200d1f0d1f,0xd2c0d2b0d2a0d290d290d290d280d280d270d270d260d250d250d250d240d24,0xd370d360d350d340d330d320d310d310d300d2f0d2f0d2e0d2e0d2e0d2d0d2c,0xd420d420d410d400d3f0d3e0d3d0d3c0d3c0d3b0d3a0d3a0d390d390d380d37,0xd4d0d4c0d4b0d4b0d4a0d490d480d470d470d460d450d450d440d440d430d43,0xd590d580d570d560d560d550d540d530d520d520d520d510d500d4f0d4e0d4e,0xd630d620d620d610d600d600d5f0d5f0d5e0d5d0d5d0d5c0d5b0d5b0d5a0d5a,0xd6f0d6e0d6e0d6d0d6c0d6b0d6b0d6a0d690d690d680d670d660d650d650d64,0x8a208a20d790d780d770d760d760d750d740d730d730d720d710d710d700d6f]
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

def localPhase3 : Phase := ⟨366,73,1664,128⟩
def refs3 : Array ℕ := #[0x8af0d7e0d7d08ac0d7c08aa08aa0d7b08a808a708a60d7a08a408a408a308a2,0xd8b0d8a0d890d880d880d870d860d860d850d8408b50d830d820d810d800d7f,0xd980d980d970d970d960d950d940d930d920d910d9008c10d8f0d8e0d8d0d8c,0xda60da60da50da40da30da20da20da10da00d9f0d9e0d9d0d9c0d9b0d9a0d99,0xdb20db20db10db00daf0dae0dad0dac0dac0dab0dab0daa0da90da90da80da7,0xdba0db90db90db90db80db80db80db70db70db60db50db50db40db30db308e7,0x8fb0dbf08f908f808f80dbe0dbd08f50dbc0dbc08f308f30dbb0dbb0dba0dba,0x900090008ff08ff08ff08ff08ff08ff08fd08fd0dc00dc00dc008fb08fb08fb,0x904090409040903090309040903090309030902090209020902090109000900,0xdc30dc30dc209060906090609060906090609060dc10dc1090409040dc10904,0xdc80dc80dc80dc70dc50dc60dc50dc5090c0dc40dc40dc40dc409090dc30dc3,0xdd00dd00dd00dcf0dcf0dcf0dcf0dce0dce0dcd0dcc0dcb0dca0dca0dca0dc9,0xdd90dd90dd90dd80dd80dd70dd60dd50dd40dd40dd40dd30dd30dd20dd10dd1,0xde60de50de40de30de20de10de10de00de00ddf0dde0ddd0ddc0ddc0ddb0dda,0xdf10df00def0def0dee0dee0ded0dec0deb0dea0dea0de90de90de80de80de7,0xdff0dfe0dfe0dfd0dfc0dfb0dfb0dfa0df90df80df70df60df50df40df30df2,0xe09094f0e080e080e070e060e060e050e040e040e030e020e020e010e010e00,0x95d095d0e0f095a095a095909590e0e0956095509550e0d0e0c09520e0b0e0a,0xe1109670966096609650e100e10096309620961096109610960095f095f095e,0xe1c0e1b0e1b0e1a0e1a0e190e180e170e160e150e150e140e130e120e120e11,0xe280e270e260e260e250e240e230e220e220e210e200e200e1f0e1e0e1e0e1d,0xe310e300e300e2f0e2f0e2e0e2e0e2d0e2c0e2c0e2b0e2b0e2a0e290e290e28,0xe3a0e3a0e390e380e370e370e360e360e350e350e340e340e330e320e320e32,0x5dd05dd05dc05dc05dc05db05db05da05da05d905d805d80e3b05d505d505d5,0xe3e0e3e05e50e3d0e3c05e305e305e205e205e105e005e005e005df05df05de,0xe460e450e440e440e430e420e420e420e410e410e400e400e400e3f0e3f0e3f,0xe4d0e4d0e4d0e4c0e4c0e4b0e4a0e4a0e4a0e490e490e490e490e480e470e46,0xe530e530e520e510e510e510e510e500e500e500e4f0e4f0e4e0e4e0e4e0e4d,0xe580e580e580e580e570e570e560e550e550e550e550e550e540e540e530e53,0xe5f0e5f0e5e0e5e0e5d0e5d0e5b0e5b0e5c0e5b0e590e5a0e5a0e590e590e58,0xe650e650e650e640e640e640e630e620e610e610e610e600e600e600e600e5f,0xe700e700e6f0e6e0e6d0e6d0e6d0e6c0e6c0e6b0e6a0e690e680e670e660e66,0x9d109cf09cf09ce0e7409cd09cc0e7309ca0e720e7209c90e710e710e7109c7,0x9db09db09da09d909d909d809d809d709d60e7509d509d409d309d209d209d1,0x9eb09ea09e909e809e709e609e50e7609e309e309e109e009df09de09dd09dc,0x9f909f90e7909f709f609f509f409f30e7809f109f009ef0e7709ed09ed09ec,0xa070e7a0a060a050a040a030a020a020a010a0009ff09fe09fd09fc09fb09fa,0xe810a130e800a120e7f0a110a100e7e0a0f0e7d0a0d0e7c0a0b0a090a090e7b,0xe8c0e8b0e8a0e890e880e870e870a1b0e860e850a190e840a180e830e820a15,0xe990e980e970e970e960e950e940e930e930e920e910e900e8f0e8e0e8d0e8c,0xea40ea30ea20ea10ea10ea00ea00e9f0e9f0e9e0e9e0e9d0e9d0e9c0e9b0e9a,0xeac0eac0eab0eab0eab0eaa0ea90ea80ea80ea70ea70ea60ea60ea50ea50ea5,0xeb40eb40eb30eb30eb30eb20eb10eb10eb00eb00eaf0eae0eae0ead0ead0ead,0xebe0ebe0ebd0ebc0ebb0ebb0ebb0eba0eb90eb90eb90eb80eb70eb70eb60eb5,0xec70ec60ec60ec50ec50ec50ec40ec30ec30ec20ec10ec10ec10ec00ec00ebf,0xecc0ecc0ecc0ecb0ecb0ecb0eca0eca0eca0a620ec90ec80ec80ec80ec70ec7,0xed40ed40ed40ed30ed30ed20ed20ed20ed10ed10ed00ecf0ecf0ece0ecd0ecd,0xedf0ede0edd0edc0edc0edb0edb0eda0eda0eda0ed90ed80ed80ed70ed60ed5,0xee50ee40ee40ee40ee30ee30ee20ee10ee10ee10ee00ee00ee00edf0edf0edf,0xeed0eed0eed0eec0eeb0eeb0eea0ee90ee90ee80ee80ee80ee70ee60ee60ee5,0xef50ef50ef40ef40ef30ef30ef20ef20ef10ef10ef00ef00eef0eef0eee0eee,0xf000f000eff0eff0efe0efd0efd0efc0efc0efb0efa0ef90ef80ef70ef70ef6,0xf0b0f0b0f0a0f0a0f090f080f080f070f060f060f050f050f040f030f020f01,0xf150aac0aac0f140aaa0f130f120aa70aa70f110f110f100f0f0f0e0f0d0f0c,0xabb0aba0aba0ab90ab80ab70ab60ab50ab40ab30ab30ab20ab10f160aaf0aae,0xf1a0ac80ac80ac70f190ac60ac50ac40f180ac20ac10ac00f170abe0abd0abc,0xad60ad50ad50ad40ad30ad20ad20ad10ad10ad00acf0ace0f1b0acc0acb0aca,0xae30ae20ae20ae10ae00adf0adf0ade0add0adc0adc0adb0ada0ad90ad80ad7,0xaf20af10af00aef0aee0aee0aed0aec0aeb0aea0ae90ae80ae70ae60ae50ae4,0xafe0afd0afc0afc0afb0afa0afa0af90af90af80af70af60af50af40af30af2,0xb090b080b080b080b070b070b060b060b050b040b030b020b010b000b000aff,0xb120b120b120b110b100b100b100b0f0b0e0b0e0b0d0b0c0b0b0b0a0b0a0b0a,0xf1f0f1f0f1e0f1e0f1e0f1d0f1c0f1c0f1c0f1c0b130b130b130b130b130b12,0xb1f0f210f210f210f210f200f200f200f200f200b1d0b1d0b1d0f1f0f1f0f1f,0xf260f260f260f250f250f250f250f240f240f240f240f230f230f230f220b1f,0xf2f0f2e0f2d0f2d0f2c0f2c0f2b0f2a0f2a0f2a0f290f280f280f270f270f27,0xf390f380f370f360f360f350f350f340f340f330f320f320f310f300f300f2f,0xf430f430f420f410f400f3f0f3f0f3e0f3e0f3d0f3c0f3c0f3b0f3b0f3a0f39,0xf4d0f4c0f4c0f4b0f4a0f490f480f470f470f460f460f450f450f450f440f44,0xf580f570f570f560f550f550f540f530f520f510f500f500f4f0f4e0f4e0f4d,0xf660f650f650f640f630f620f610f600f5f0f5e0f5d0f5c0f5b0f5a0f5a0f59,0xf710f700f700f6f0f6e0f6e0f6d0f6c0f6c0f6b0f6b0f6a0f690f680f680f67,0xf7c0f7b0f7b0f7a0f790f790f780f770f760f750f740b720b710f730f730f72,0xf810f800b7e0b7d0f7f0f7e0f7e0b780b780b790b7a0b7a0b7b0b7b0b7b0f7d,0xf8d0f8c0f8c0f8b0f8a0f890f880f870f870f860f850f850f840f830b820f82,0xf9c0f9b0f9a0f990f980f980f970f960f950f940f930f920f910f900f8f0f8e,0xfa90fa80fa70fa70fa60fa50fa50fa40fa30fa20fa20fa10fa00f9f0f9e0f9d,0xfb70fb70fb60fb50fb40fb40fb30fb20fb10fb00faf0fae0fad0fac0fab0faa,0xfc30fc20fc10fc00fbf0fbe0fbe0fbd0fbd0fbc0fbb0fbb0fba0fb90fb80fb8,0xfcc0fcc0fcb0fca0fc90fc90fc80fc70fc70fc60fc60fc60fc50fc50fc50fc4,0xfd30fd30fd30fd20fd20fd10fd00fd00fd00fcf0fcf0fce0fcd0fcd0fcd0fcc,0xbd60bd60bd60bd60bd60bd60bd60bd60bd70bd70bd70fd40fd40fd40fd40bd3,0xbd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd60bd6,0xbda0bd90bd90bd90bd90bd80bd80bd70bd70bd70bd70bd70bd70bd70bd70bd6,0xbe00bdf0bdf0bdf0bde0bde0bde0bde0bdd0bdc0bdc0bdc0bdb0bdb0bda0bda,0xbe80be80be80be70be60be50be50be40be30be30be30be20be20be20be10be0,0x36a03690369036703660bee0bee036403640bed0bec0beb0beb0bea0be90be9,0x77403740374077303720371037107720370036f036f036e036d036c036c036b,0x383077d077d077c077b037f077a0779037c0778077807770776037807750775,0xfdb0fda0bf60fd90fd80fd80fd70783038b0fd60bf1078107800fd5077f077e,0xc050fe10fe10c030fe00c010c010bff0fdf0bfe0fde0fdd0bfc0bfa0bfa0fdc,0xc0f0fe20fe20c0d0c0c0c0b0c0b0c0a0c090c090c090c080c080c070c060c06,0xfec0feb0fea0fe90fe80fe70fe70fe60c160fe50fe40c130c130fe30c100c10,0xff80ff70ff70ff60ff60ff50ff40ff40ff30ff20ff20ff10ff00fef0fee0fed,0x10021001100110000fff0fff0ffe0ffe0ffd0ffc0ffc0ffb0ffb0ffa0ff90ff9,0x100d100c100c100b100a10091009100810071006100510041004100310031002,0x1018101810171016101610151014101310131012101110111010100f100e100e,0x102310221022102110211020101f101f101e101d101c101c101b101a101a1019,0x102b102a102a1029102910291028102810271027102610251025102510241024,0xc680c680c680c671032103210321031102f1030102f102e102d102d102c102c,0x103610361036103510351034103410341033103310330c6a0c6a0c6a0c690c69,0x103d103d103d103c103b103b103b103b103a103a103a10391038103810371036,0x1043104310431042104210420f311041104010401040103f103e103e103e103e,0x1049104a10491048104810481048104710471046104610461045104510451044,0x1053105310531052105110501050104f104f104e104e104d104d104d104c104b,0x105c105c105c105b105a105a1059105910581058105710571056105510541054,0x10661065106510641063106310621062106110601060105f105f105e105e105d,0xca60ca40ca40ca30ca2106d106c0c9f106b106a106a10691068106810671066,0xcb40cb30cb20cb10cb00caf0caf0cae0cad0cac0cab0caa0ca90ca80ca80ca7,0xcc20cc10cc00cbf0cbe0cbe0cbd0cbc0cbb0cba0cba0cb90cb80cb70cb60cb5,0xcd00ccf0cce0ccd0ccc0ccb0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc3,0xcdf106f0cdd0cdc0cdb0cda0cd80cd8106e0cd60cd60cd50cd40cd30cd20cd1,0xcea107610750ce710740ce60ce610730ce4107210720ce210710ce10ce11070,0x108210811080107f107f107e107d107c107c107b107a107a0ced107910781077,0x108a108a10891089108910881088108710861085108510841084108310831082,0x109110911090108f108f108e108e108e108e108d108d108c108c108b108b108b,0x1099109810981097109710961095109510951094109410941094109310931092,0x109f109f109f109e109e109e109d109c109b109b109b109b109b109a10991099,0x10a610a610a610a510a510a410a410a310a20d2010a210a210a110a110a0109f,0x10ac10ac10ac10ab10ab10ab10ab10aa10aa10a910a810a810a710a710a710a6,0x10b310b310b210b110b110b110b010b010af10af10af10ae10ae10ae10ad10ad,0x10bd10bd10bc10bb10ba10b910b810b810b710b710b710b610b610b610b510b4,0x10c710c710c610c510c410c310c210c110c010bf10bf10bf10be10be10be10bd,0x10d010cf10cf10cf10ce10cd10cd10cc10cc10cb10ca10ca10c910c910c810c8,0x10db10da10d910d810d810d710d710d610d510d510d510d410d310d310d210d1,0x10e510e410e410e310e210e210e110e110e010df10df10de10dd10dd10dc10dc,0x10f00d6e10ef10ee10ed10ec10ec10eb10ea10ea10e910e810e810e710e710e6,0x8a208a20d790d780d7710f510f50d750d7410f410f410f30d7110f210f110f0]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((1664:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((1536:ℝ)*(Real.pi/2048)) ((1664:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((366:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL0_g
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
    · have hR1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR1_p hL0_g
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
  · have hR0_g : γ ∈ Icc ((1664:ℝ)*(Real.pi/2048)) ((1792:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((366:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hR0_g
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
