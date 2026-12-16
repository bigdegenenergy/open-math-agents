import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
  | 0 => #[0x3f3900,0x403800,0xf000f403901,0x3a003a413902,0x400040413903,0x580057423904,0x5e005d423905,0x710070433906,0x770076433907,0x880086443908,0x8e008c443909,0x9d009b45390a,0xab00a846390b,0xb200ae46390c,0xbf00bb47390d,0xc500c147390e,0xd200cd48390f,0xd800d2483910,0xde00d8493910,0xe400de493911,0xf000e94a3912,0xfc00f44b3913,0x10200fa4b3a14,0x10d01044c3a15,0x11301094c3916,0x118010e4d3a16,0x11e01134d3a17,0x129011d4e3a18,0x12f01224e3a19,0x13401274f3a19,0x13a012c4f3a1a,0x1440135503a1b,0x14f013e513a1c,0x1550143513a1d,0x1590147523a1d,0x15f014c523a1e,0x1630150533a1e,0x1690154533a1f,0x173015d543a20,0x1790162543a21,0x17c0165553a21,0x183016a553a22,0x186016d563a22,0x18c0172563a23,0x196017a573a24,0x19f0182583a25,0x1a60186583a26,0x1a90189593a26,0x1af018e593a27,0x1b201915a3a27,0x1b801955a3a28,0x1c2019c5b3a29,0x1cb01a35c3a2a,0x1d101a75c3a2b,0x1d401aa5d3a2b,0x1db01b05d3b2c,0x1de01b25e3b2c,0x1e301b55e3a2d,0x1e401b75e3b2d,0x1e701b95f3b2d,0x1ee01bd5f3b2e,0x1f701c3603b2f,0x20001ca613b30,0x20901d0623b31]
  | 1 => #[0x20f01d3623b32,0x21201d6633b32,0x21801d9633b33,0x22101df643b34,0x22a01e4653b35,0x23001e8653b36,0x23301e9663b36,0x23901ed663b37,0x23c01ee673b37,0x24201f2673b38,0x24401f3683b38,0x24b01f6683b39,0x25101f9683b3a,0x25301fb693b3a,0x25a01fd693b3b,0x25c01ff6a3b3b,0x26302026a3b3c,0x26902046a3b3d,0x26b02056b3b3d,0x26d02096b3c3d,0x27202086b3b3e,0x273020b6b3c3e,0x27a020e6b3c3f,0x278020c6a3c3f,0x275020b693c3f,0x26f0208693c3e,0x26d0207683c3e,0x26b0205673c3e,0x2640203673c3d,0x2620201663c3d,0x25f0200653c3d,0x25901fd653c3c,0x25701fb643c3c,0x25001f8643c3b,0x24e01f7633c3b,0x24501f2623c3a,0x24201f0613c3a,0x23c01ed613c39,0x23901eb603c39,0x23301e7603c38,0x23001e55f3c38,0x22901e25f3c37,0x22701e05e3c37,0x22001dc5e3c36,0x21e01da5d3c36,0x21701d65d3c35,0x21401d45c3c35,0x21201d25b3c35,0x20b01ce5b3c34,0x20201c85a3c33,0x1f801c1593c32,0x1ef01bb583c31,0x1e801b6583c30,0x1e601b4573c30,0x1dc01ad563c2f,0x1d501a8563c2e,0x1d201a6553c2e,0x1cc01a1553c2d,0x1c9019e543c2d,0x1c2019a543c2c,0x1bf0197533c2c,0x1b80192533c2b,0x1ae018a523c2a,0x1a40182513c29]
  | 2 => #[0x19e017d513c28,0x19a017a503c28,0x1940175503c27,0x19001724f3c27,0x18a016d4f3c26,0x18601694e3c26,0x17f01644e3c25,0x178015f4e3c24,0x175015b4d3c24,0x16e01564d3c23,0x16a01524c3c23,0x164014d4c3c22,0x15901444b3c21,0x152013e4b3c20,0x14701354a3c1f,0x140012f4a3c1e,0x13c012b493c1e,0x1350125493c1d,0x12e011f493c1c,0x1230115483c1b,0x11c010f483c1a,0x117010a473c1a,0x1100104473c19,0x10400f9463c18,0xfd00f3463c17,0xf600ed463c16,0xea00e1453c15,0xe200da453c14,0xd500ce443c13,0xce00c7443c12,0xc700c1443c11,0xc000ba433c11,0xb800b3433c10,0xb100ac433c0f,0xa2009d423c0e,0x9a0096423c0d,0x92008f423c0c,0x8a0088423c0b,0x81007e413c0b,0x780076413c0a,0x70006e413c09,0x680066413c08,0x60005e413c07,0x470046403c06,0x3d003c403c05,0x320032403c04,0x280027403c03,0x1c001c403c02,0x10000f403c01,0x403c00,0x3f3c00,0x3f3c01,0x3f3c02,0x3f3c03,0x3f3c04,0x1c001b3f3c05,0x2e002d3f3c06,0x3c003b3f3c07,0x4800473f3c08,0x5400523f3c09,0x5e005c3f3c0a,0x6900663f3c0b,0x7300703f3c0c,0x7c00793f3c0d]
  | 3 => #[0x8600823f3c0e,0x8f008a3f3c0f,0x9800933f3c10,0x9800923f3b10,0xa1009b3f3c11,0xaa00a43f3c12,0xb200ab3f3b13,0xba00b3403b13,0xc300bb403c14,0xcb00c3403c15,0xcb00c2403b15,0xd300ca403b16,0xdb00d1403b17,0xe900de413b18,0xf100e5413b19,0xf900ec413b1a,0x10000f3413b1b,0x10d00fe423b1c,0x1150105423b1d,0x11c010b423b1e,0x1290116433b1f,0x130011d433b20,0x13c0127443b21,0x143012d443b22,0x14b0133443b23,0x14f0137453b23,0x156013d453b24,0x1610147463b25,0x168014d463b26,0x16c0150473b26,0x1730156473b27,0x17b015c473b28,0x17e015f483b28,0x1850165483b29,0x190016d493b2a,0x1970173493b2b,0x1a2017b4a3b2c,0x1ac01834b3b2d,0x1b301884b3b2e,0x1b6018b4c3b2e,0x1bd01904c3b2f,0x1c701984d3b30,0x1c901994e3a30,0x1d1019f4e3b31,0x1da01a54f3a32,0x1e101a94f3a33,0x1e401ac503a33,0x1ee01b3513a34,0x1f501b7513a35,0x1f801b9523a35,0x20101c0533a36,0x20401c2543a36,0x20b01c6543a37,0x20d01c8553a37,0x21401cc553a38,0x21701ce563a38,0x21e01d2563a39,0x22001d4573a39,0x22a01da583a3a,0x23301df593a3b,0x23501e15a3a3b,0x23f01e65b3a3c,0x24101e85c3a3c,0x24801eb5c3a3d]
  | 4 => #[0x24901ea5d393d,0x24a01ed5d3a3d,0x24b01eb5e393d,0x25201ee5e393e,0x25401f05f393e,0x25601f160393e,0x25f01f661393f,0x26101f762393f,0x26401f863393f,0x26601fa64393f,0x26801fb65393f,0x26601f865383f,0x26901f966383f,0x26201f766383e,0x25c01f466383d,0x25e01f667383d,0x25801f367383c,0x25101f167383b,0x24f01ef66383b,0x24701ea66373a,0x24801ed66383a,0x24101e7663739,0x23a01e4663738,0x23801e3653738,0x23101e0653737,0x22b01dd653736,0x22501da653735,0x22201d8643735,0x21c01d5643734,0x21301d0633733,0x20d01cd633732,0x20a01cb623732,0x20401c7623731,0x20301c5623631,0x1fd01c1623630,0x1fa01bf613630,0x1f401bc61362f,0x1f101b960362f,0x1eb01b660362e,0x1e501b260362d,0x1e201b05f362d,0x1dc01ac5f362c,0x1d301a65e362b,0x1ca019f5d362a,0x1c4019b5d3629,0x1c101995c3629,0x1bb01955c3628,0x1b501905c3627,0x1b2018e5b3627,0x1ac01895b3626,0x1a801875a3626,0x1a201825a3625,0x1a201815a3525,0x198017a593524,0x18f0172583523,0x189016e583522,0x1800166573521,0x176015e563520,0x16d015655351f,0x167015255351e,0x15d014a54351d,0x153014153351c,0x14d013d53351b,0x149013952351b]
  | 5 => #[0x144013452351a,0x13a012b513519,0x139012a513419,0x1340126513518,0x12f0122503518,0x12501184f3417,0x11f01134f3416,0x114010a4e3415,0x10e01054e3414,0x10a01004d3414,0x10400fb4d3413,0xf900f14c3412,0xee00e74b3411,0xe200dc4a3410,0xdc00d74a340f,0xd000cc49340e,0xc400c048340d,0xbe00bb48340c,0xbe00ba48330c,0xb200ae47340b,0xac00a947340a,0xa400a146330a,0x9e009c463309,0x90008e453308,0x81007f443307,0x7b007a443306,0x70006f433306,0x6a006a433305,0x570057423304,0x520051423303,0x3a003a413302,0x380038413301,0xf000f403301,0x403300,0x3f3300,0x3f3200,0x3e3301,0x3d3202,0x3d3203,0x3c3203,0x3c3204,0x3b3205,0x3a3206,0x3a3207,0x393208,0x393209,0x38320a,0x38320b,0x37320c,0x36320d,0x36310d,0x36310e,0x35310f,0x353110,0x343111,0x343112,0x333112,0x333113,0x333114,0x323115,0xb0005323116,0x13000b313117,0x3a002f313018,0x540049313119]
  | 6 => #[0x400035303119,0x55004930301a,0x68005b30301b,0x78006a30301c,0x6b005d2f301c,0x7c006c2f301d,0x8b007a2f301e,0x8e007d2e301f,0x9c00892e3020,0xa900952e3021,0xb500a02e3022,0xc100aa2e3023,0xc400ad2d3024,0xc300ab2d2f24,0xce00b52d2f25,0xd900be2d2f26,0xe400c72d2f27,0xee00d02d2f28,0xf800d92d2f29,0x10200e12d2f2a,0x10c00e92d2f2b,0x11600f12d2f2c,0x11400ef2d2e2c,0x11e00f62d2e2d,0x12700fe2d2e2e,0x13001052d2e2f,0x139010c2d2e30,0x14201132d2e31,0x14701172e2e31,0x150011e2e2e32,0x15901242e2e33,0x15701222e2d33,0x16001282e2d34,0x164012c2f2d34,0x16d01322f2d35,0x17501382f2d36,0x179013b302d36,0x1820141302d37,0x18e014a312d38,0x196014f312d39,0x198014f322c39,0x1a00154322c3a,0x1a40158332c3a,0x1ac015c332c3b,0x1af015f342c3b,0x1bb0167352c3c,0x1be016a362c3c,0x1c6016e362c3d,0x1c4016a362b3d,0x1c7016d372b3d,0x1cb0170382b3d,0x1d20174382b3e,0x1d50176392b3e,0x1d901793a2b3e,0x1dc017b3b2b3e,0x1e3017f3b2b3f,0x1e701813c2b3f,0x1e4017d3c2a3f,0x1e8017f3d2a3f,0x1eb01823e2a3f,0x1ee01843f2a3f,0x1f10186402a3f,0x1ef018240293f,0x1f40188412a3f]
  | 7 => #[0x1f4018642293f,0x1f7018743293f,0x1fa018944293f,0x1f3018644293e,0x1f5018845293e,0x1f8018a46293e,0x1f6018646283e,0x1f2018547283d,0x1f5018748283d,0x1ee018448283c,0x1f1018649283c,0x1f301884a283c,0x1f101834a273c,0x1ed01854a283b,0x1ed01824b273b,0x1e701804b273a,0x1e901824c273a,0x1e3017f4c2739,0x1e601814d2739,0x1df017f4d2738,0x1dc017e4e2737,0x1da017a4e2637,0x1d301774e2636,0x1d601794f2636,0x1d001774f2635,0x1c901744f2634,0x1c60174502633,0x1c40170502533,0x1be016d502532,0x1b8016b502531,0x1b5016a512530,0x1af016851252f,0x1a9016551252e,0x1a1015e51242d,0x1a3016251252d,0x19d015f51252c,0x19b015c51242c,0x195015951242b,0x18f015651242a,0x1890153512429,0x183014f512428,0x17d014c512427,0x1770149512426,0x16e0142502425,0x1700143512325,0x16d0140502325,0x167013d502324,0x1610139502323,0x15b0136502322,0x1560132502321,0x14c012b4f2320,0x14601274f231f,0x14001224f221e,0x136011a4e221d,0x13001164e221c,0x12b01124e221b,0x125010f4e221a,0x120010a4d221a,0x11b01064d2219,0x11501024d2218,0x10b00fa4c2217,0x10a00f84c2117,0x10500f44c2116,0xff00f04c2115]
  | 8 => #[0xfa00eb4b2115,0xf500e74b2114,0xea00de4a2113,0xe500d94a2112,0xdf00d54a2111,0xd400cb492110,0xcf00c749210f,0xce00c649200f,0xc200bb48200e,0xb600b047200d,0xb100ac47200c,0xa4009f46200b,0x9f009b46200a,0x91008e452009,0x8c0089452008,0x7d007b442007,0x7d007b441f07,0x780077441f06,0x680067431f05,0x630062431f04,0x550054421f04,0x500050421f03,0x3e003e411f03,0x390038411f02,0x380038411f01,0xe000e401f01,0x401f00,0x3f1f00,0x3f1e00,0x3e1e00,0x3e1e01,0x3d1e02,0x3c1e03,0x3c1e04,0x3b1e04,0x3b1e05,0x3a1e06,0x3a1e07,0x391e07,0x391d08,0x381d08,0x381d09,0x371d0a,0x361d0b,0x361d0c,0x351d0d,0x341d0e,0x341d0f,0x331d0f,0x331c10,0x321c11,0x311c12,0x301c13,0x301c14,0x2f1c15,0x2e1c16,0x2e1c17,0x2d1c17,0x2d1b17,0x2c1b18,0x2c1b19,0x2b1b1a,0x2a1b1b,0x2a1b1c]
  | 9 => #[0x291b1c,0x291b1d,0x281b1e,0x271b1f,0x271a1f,0x271a20,0x261a20,0x261a21,0x251a21,0x251a22,0x251a23,0x241a23,0x241a24,0x231a24,0x231a25,0x221a25,0x221926,0x211927,0x211928,0x201928,0x201929,0x1f192a,0x3e001f1f192b,0x1e00081e192b,0x4600241e192c,0x1500041d182c,0x4300201d182d,0x4b00261c182e,0x6300381c182f,0x53002b1b182f,0x69003c1b1830,0x5a00301a1830,0x7000401a1831,0x610034191831,0x57002c191731,0x6d003c191732,0x80004b191733,0x730040181733,0x86004e181734,0x790044171734,0x83004a171635,0x8b0051171735,0x910055161736,0x89004d161636,0x990059161637,0x8e0050151637,0x9e005c151638,0xad0066151639,0xa5005e151539,0xb3006815153a,0xb8006a14153b,0xc5007314153c,0xbd006b14143c,0xc5007115143c,0xd1007915143d,0xdd008015143e,0xd5007815133e,0xdc007e16133e,0xe7008416133f,0xe7008117123f,0xee008917133f,0xed008518123f,0xf3008a19123f,0xec008219113f]
  | 10 => #[0xf200861a113f,0xf9008a1b113f,0xff008f1c113f,0xf5008a1c113e,0xf400851d103e,0xfa008a1e103e,0x100008e1f103e,0xf700891f103d,0xf60084200f3d,0xfd008d20103d,0xfc0088210f3d,0xf30084210f3c,0xf90088220f3c,0xff008c230f3c,0xf60088230f3b,0xfc008c240f3b,0xf50083240e3b,0xfb0087250e3b,0xf30083250e3a,0xf90087260e3a,0xf00084260e39,0xf70087270e39,0xf40088280e38,0xf30088290e37,0xeb007f290d37,0xf200832a0d37,0xea00802a0d36,0xf000842b0d36,0xee00842c0d35,0xdf00782c0c34,0xed00852d0d34,0xe5007d2e0c33,0xe4007e2f0c32,0xdc007b2f0c31,0xe3007f300c31,0xe20080310c30,0xd40074310b2f,0xda0078320b2f,0xda0079330b2e,0xd30076330b2d,0xd9007a340b2d,0xd20078340b2c,0xd20079350b2b,0xd2007b360b2a,0xcc0072360a2a,0xc5006f360a29,0xcc0073370a29,0xc60071370a28,0xc60073380a27,0xbf0071380a26,0xba0069390925,0xc00073390a25,0xb90070390a24,0xbc006c3a0924,0xb5006a3a0923,0xaf00673a0922,0xb0006a3b0921,0xaa00683b0920,0xb2006d3c0920,0xac006b3c091f,0xa700613c081f,0xa000603c081e,0xa300633d081d,0x9d00613d081c]
  | 11 => #[0x96005f3d081b,0x9a00623e081a,0x9500593e071a,0x9300603e0819,0x8d005e3e0818,0x8300543e0717,0x8d005a3f0717,0x8800583f0716,0x8200563f0715,0x7c00543f0714,0x7500523f0713,0x6f004f3f0712,0x78004f400612,0x73004e400611,0x6d004d400610,0x67004b40060f,0x62004840060e,0x5c004640060d,0x56004340060c,0x50004040060b,0x4a003d40060a,0x47003840050a,0x410035400509,0x3b0031400508,0x35002d400507,0x2f0029400506,0x280024400505,0x20001d400404,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3f0400,0x3f0401,0x3f0302,0x3e0303,0x3e0304,0x3d0305,0x3d0306,0x3d0307,0x3d0207,0x3c0308,0x3c0309,0x3c020a,0x3b020b,0x3b020c,0x3a020d,0x3a020e,0x39020f,0x39010f,0x390110,0x380111,0x380112,0x370113,0x370114,0x360114,0x360015,0x360115,0x350116,0x350017,0x340018,0x340019,0x330019,0x33001a]
  | 12 => #[0x32001b,0x32001c,0x31001c,0x31001d,0x30001e,0x30001f,0x2f001f,0x2e0020,0x2e0021,0x2d0022,0x2c0023,0x2b0024,0x2b0025,0x2a0025,0x2a0026,0x290027,0x280027,0x280028,0x270029,0x26002a,0x25002b,0x24002c,0x23002d,0x22002e,0x21002f,0x200030,0x200031,0x1f0031,0x1e0032,0x1d0033,0x1c0034,0x1b0034,0x1b0035,0x1a0035,0x1a0036,0x190036,0x190037,0x180037,0x180038,0x170038,0x170039,0x160039,0x15003a,0x14003a,0x14003b,0x13003b,0x13003c,0x12003c,0x11003c,0x11013d,0x11003d,0x10013d,0x10013e,0x10023e,0x10023f,0x10033f,0x10043f,0x10043e,0x10053e,0x10053d,0x11053d,0x11063d,0x11063c,0x12063c]
  | 13 => #[0x12063b,0x13063b,0x13063a,0x13073a,0x140739,0x140738,0x150738,0x150737,0x150837,0x160736,0x160836,0x160835,0x170835,0x170834,0x180834,0x180833,0x180933,0x190932,0x190931,0x1a0931,0x1a0930,0x1b0930,0x1b0a2f,0x1c092e,0x1c0a2e,0x1d0a2d,0x1e0a2c,0x1f0a2c,0x1f0a2b,0x200a2a,0x200b2a,0x200b29,0x210b29,0x210b28,0x220b28,0x220b27,0x230b27,0x230b26,0x240b26,0x240b25,0x250b25,0x250b24,0x260c24,0x260c23,0x270c22,0x280c21,0x290c20,0x290c1f,0x2a0c1f,0x2a0d1e,0x2b0d1e,0x2b0c1d,0x2c0d1c,0x2d0d1b,0x2d0d1a,0x2e0d1a,0x2e0d19,0x2f0d19,0x2f0d18,0x300e17,0x310e16,0x310e15,0x320e15,0x320e14]
  | 14 => #[0x330e14,0x330e13,0x340e12,0x350e11,0x350e10,0x350f10,0x360f0f,0x370f0e,0x370f0d,0x380f0c,0x390f0b,0x390f0a,0x39100a,0x3a1009,0x3a0f08,0x3b1008,0x3b1007,0x3c1006,0x3c1005,0x3d1004,0x3d1003,0x3e1102,0x3e1101,0x3f1101,0x3f1100,0x401100,0xd000c401101,0x380038411102,0x3c003b411103,0x410040411104,0x410040411204,0x470045411205,0x5c005a421206,0x62005f421207,0x670063421208,0x780073431209,0x7d007743120a,0x7e007843130a,0x83007d43130b,0x88008043120c,0x89008143130c,0x8f008543130d,0x94008a43130e,0xa2009644130f,0xa8009a441310,0xad009e441311,0xb400a4441412,0xba00a8441413,0xbf00ac441414,0xc500b0441415,0xcb00b4441416,0xd100b8441417,0xd700bb441418,0xdc00bf441419,0xde00c2441519,0xe400c544151a,0xea00c944151b,0xf000cc44151c,0xf600d044151d,0xfb00d344151e,0x10100d644151f,0x10700d9441520,0x10a00dc431621,0x11000df431622]
  | 15 => #[0x11600e2431623,0x11d00e5431624,0x11800e2421624,0x11e00e5421625,0x12600ec421726,0x12a00ea421627,0x12d00ef421727,0x12f00ef411728,0x13500f2411729,0x13700f140172a,0x13d00f440172b,0x14000f940182b,0x14100f93f182c,0x14800fb3f182d,0x14a00fb3e182e,0x15000fe3e182f,0x15200fd3d1830,0x15500fd3c1831,0x15701023c1931,0x15e01053c1932,0x15a01023b1932,0x16001053b1933,0x16301053a1934,0x1660105391935,0x1610102381935,0x16b010a381a36,0x16e010a371a37,0x171010a361a38,0x16d0108351a38,0x174010a351a39,0x1700108341a39,0x17a0111341b3a,0x176010e331b3a,0x172010b321b3a,0x179010e321b3b,0x175010b311b3b,0x17d010e311b3c,0x179010c301b3c,0x17501092f1b3c,0x178010f2f1c3c,0x18001122f1c3d,0x17c010f2e1c3d,0x178010c2d1c3d,0x17b010d2c1c3e,0x177010a2b1c3e,0x177010d2a1d3e,0x17a010d291d3f,0x176010a281d3f,0x1720107271d3f,0x16e0104261d3f,0x172010a261e3f,0x16d0107251e3f,0x1690103241e3f,0x1650100231e3f,0x1640102221f3f,0x15700f9211f3e,0x15200f6201f3e,0x14900f0201f3d,0x14800f11f203d,0x13a00e71e203c,0x13000e11e203b,0x13400e61e213b,0x12e00e11d213b,0x12400db1d213a]
  | 16 => #[0x11a00d41d2139,0x11000cc1d2138,0x11400d11d2238,0x10900c91d2237,0xfe00c11d2236,0xf300b91d2235,0xe800b01d2234,0xe000ab1d2333,0xd300a21d2332,0xce009f1e2331,0xc200941e2330,0xb400891e232f,0xa6007d1e232e,0xb3008a1f242e,0xa4007e1f242d,0x9500711f242c,0x9f007a20242c,0x90006d20242b,0x7f005e20242a,0x8a006921242a,0x79005a212429,0x650048212428,0x77005a222528,0x630048222527,0x44002c222426,0x5c0043232526,0x41002b232525,0x390024242524,0x242523,0x2f001c252523,0x252522,0x262521,0x262520,0x272520,0x27261f,0x28261f,0x28261e,0x29261d,0x29261c,0x2a261c,0x2a261b,0x2b261a,0x2c2619,0x2c2618,0x2c2718,0x2d2717,0x2e2717,0x2e2716,0x2e2715,0x2f2715,0x302714,0x302713,0x312712,0x322711,0x322710,0x33280f,0x34280f,0x34270e,0x34280d,0x35280d,0x36280c,0x36280b,0x37280a,0x382809]
  | 17 => #[0x382808,0x392807,0x3a2807,0x3a2806,0x3a2905,0x3b2905,0x3c2904,0x3c2903,0x3d2902,0x3e2901,0x3e2900,0x3f2900,0x402900,0xf000e402901,0x380038412901,0x390039412a02,0x510051422a03,0x510051422903,0x560056422a04,0x690068432a05,0x750074442a05,0x7a0079442a06,0x890087452a07,0x8e008c452a08,0x9c009a462a09,0xaa00a7472a0a,0xaf00ab472a0b,0xb600b3482a0b,0xbc00b8482b0c,0xc800c3492b0d,0xcd00c8492b0e,0xd400ce4a2b0e,0xd900d34a2b0f,0xe400dd4b2b10,0xea00e24b2b11,0xef00e74c2b11,0xf500ec4c2b12,0xfa00f04c2b13,0x10000f64d2b13,0x10500fa4d2b14,0x11001034e2b15,0x11a010d4f2b16,0x11a010d4f2c16,0x12001124f2c17,0x12a011b502c18,0x130011f502c19,0x13a0128512c1a,0x13f012c512c1b,0x1440130522c1b,0x1490134522c1c,0x14f0138522c1d,0x1590140532c1e,0x15e0144532c1f,0x1620148542c1f,0x168014c542c20,0x169014d542d20,0x1720155552d21,0x1780159552d22,0x17e015d552d23,0x1810160562d23,0x1870164562d24,0x18d0168562d25,0x196016f572d26,0x19c0173572d27]
  | 18 => #[0x1a20176572d28,0x1a50179582d28,0x1ab017d582d29,0x1ac017f582e29,0x1b20182582e2a,0x1b90186582e2b,0x1bc0189592e2b,0x1c2018c592e2c,0x1c8018f592e2d,0x1ce0193592e2e,0x1d40196592e2f,0x1dd019c5a2e30,0x1e501a25a2f31,0x1eb01a55a2f32,0x1f101a85a2f33,0x1f701ab5a2f34,0x1fe01ae5a2f35,0x20401b05a2f36,0x20101ae592f36,0x20a01b35a2f37,0x20901b5593037,0x21001b7593038,0x21601ba593039,0x21d01bd59303a,0x21a01bb58303a,0x22101be58303b,0x21e01bc57303b,0x22601c257313c,0x22501be57303c,0x22b01c356313d,0x22801c155313d,0x22f01c455313e,0x22c01c254313e,0x22a01c153313e,0x23001c652323f,0x22e01c451323f,0x22b01c250323f,0x22901c14f323f,0x22601bf4e323f,0x22401bd4d323f,0x22601c14d333f,0x22301bf4c333f,0x22101bb4c323f,0x22101bd4b333f,0x21a01ba4b333e,0x21701b84a333e,0x21401b649333e,0x21201b448333e,0x20801ae47333d,0x20501ac46333d,0x20701b046343d,0x1fd01aa45343c,0x1fb01a645333c,0x1fa01a744343c,0x1f001a143343b,0x1ed019f42343b,0x1e6019a42343a,0x1e3019841343a,0x1dc0194413439,0x1d90191403439,0x1ce018a3f3438,0x1cf018c3f3538,0x1c401853e3537,0x1c301823e3437]
  | 19 => #[0x1bd01803e3536,0x1b9017c3d3536,0x1b201773d3535,0x1ae01743c3535,0x1a6016f3c3534,0x1a2016b3b3534,0x19b01663b3533,0x19301603b3532,0x18f015d3a3532,0x18701573a3531,0x17f01513a3530,0x17b014e393530,0x173014839352f,0x16c014339362e,0x168013f38362e,0x160013938362d,0x157013338362c,0x153012e37362c,0x14a012837362b,0x142012137362a,0x13a011a373629,0x12c010e363628,0x1230107363627,0x11a0100363626,0x11100f8363625,0x10800f1363624,0xff00e9363623,0xf600e1363622,0xf700e2363722,0xee00da363721,0xe700d4353721,0xe400d2363720,0xdb00c936371f,0xc900b935371e,0xd100c036371e,0xc700b736371d,0xbc00ae36371c,0xb200a436371b,0xa7009a36371a,0x9b0090363719,0x8f0085363718,0x820079363717,0x75006c363716,0x810078373716,0x74006b373715,0x65005d373714,0x55004e373713,0x43003d373812,0x560050383812,0x42003d383711,0x2b0026383810,0x38380f,0x39380e,0x39380d,0x39380c,0x39380b,0x3a380b,0x3a380a,0x3b3809,0x3b3808,0x3b3807,0x3c3806,0x3c3805,0x3d3804]
  | 20 => #[0x3d3803,0x3e3802,0x3e3801,0x3f3800,0x403b00,0x3a003a413c02,0x400040413c03,0x580057423c04,0x5e005e423c05,0x710070433c06,0x780076433c07,0x880087443c08,0x8f008d443c09,0x9e009b453c0a,0xac00a9463c0b,0xb200af463c0c,0xc000bc473c0d,0xc600c2473c0e,0xcd00c8483c0e,0xd300ce483c0f,0xdf00da493c10,0xe500df493c11,0xf100ea4a3c12,0xfd00f54b3c13,0x10801004c3c14,0x10e01054c3c15,0x119010f4d3c16,0x11f01154d3c17,0x12a011e4e3c18,0x13501284f3c19,0x13f0131503c1a,0x1450137503c1b,0x1500140513d1c,0x15a0149523d1d,0x15a0149523c1d,0x160014e523c1e,0x1640152533d1e,0x16b0157533d1f,0x174015f543c20,0x1750160543d20,0x17e0168553d21,0x1880170563d22,0x1920179573d23,0x198017d573d24,0x19b0180583d24,0x1a20185583d25,0x1ab018d593d26,0x1b501945a3d27,0x1be019c5b3d28,0x1c401a05b3d29,0x1c701a35c3d29,0x1d001aa5d3d2a,0x1d701af5d3d2b,0x1e001b65e3d2c,0x1e901bc5f3d2d,0x1f201c3603d2e,0x1f901c7603d2f,0x1fb01c9613d2f,0x20201cd613d30,0x20401d0623d30,0x20b01d4623d31,0x21401da633d32,0x21d01e0643d33,0x22601e5653d34]
  | 21 => #[0x22f01eb663d35,0x23501ee663d36,0x23801f0673d36,0x23e01f3673d37,0x24001f5683d37,0x24701f9683d38,0x24901fa693d38,0x25001fd693d39,0x25802026a3d3a,0x26002086a3e3b,0x26202096b3e3b,0x26102066b3d3b,0x269020c6b3e3c,0x26802096b3d3c,0x26b020e6c3e3c,0x27202106c3e3d,0x270020d6c3d3d,0x27802136c3e3e,0x27a02146d3e3e,0x28102176d3e3f,0x27f02156c3e3f,0x27d02146b3e3f,0x27402106a3e3e,0x272020f693e3e,0x269020a683e3d,0x2670209673e3d,0x2600206673e3c,0x25e0204663e3c,0x2570201663e3b,0x25501ff653e3b,0x24c01fa643e3a,0x24a01f9633e3a,0x24301f5633e39,0x24101f3623e39,0x23a01f0623e38,0x23801ee613e38,0x23101ea613e37,0x22e01e8603e37,0x22501e35f3e36,0x21f01df5f3e35,0x21c01dd5e3e35,0x21901db5d3e35,0x21301d75d3e34,0x20901d05c3e33,0x20001ca5b3e32,0x1fd01c75a3e32,0x1f701c35a3e31,0x1ed01bc593e30,0x1ea01ba583e30,0x1e401b5583e2f,0x1da01ae573e2e,0x1d101a7563e2d,0x1c7019f553e2c,0x1c0019b553e2b,0x1bd0198543e2b,0x1b60193543e2a,0x1b30190533e2a,0x1ad018b533e29,0x1a30183523e28,0x199017b513e27,0x1980179513d27,0x18f0172503e26,0x187016c503d25,0x17d01634f3d24]
  | 22 => #[0x17e01644f3e24,0x173015c4e3e23,0x173015b4e3d23,0x16c01554e3d22,0x16901534d3e22,0x162014d4d3e21,0x15701434c3d20,0x150013d4c3d1f,0x14c01394b3d1f,0x14501344b3d1e,0x13a012a4a3d1d,0x13301244a3d1c,0x128011a493d1b,0x1210114493d1a,0x11d0110483d1a,0x116010a483d19,0x10a00ff473d18,0x10300f9473d17,0xfc00f2473d16,0xf700ed463d16,0xf000e7463d15,0xe300db453d14,0xdc00d4453d13,0xd500ce453d12,0xc700c1443d11,0xc000ba443d10,0xb900b4443d0f,0xb100ad433d0f,0xaa00a6433d0e,0xa2009f433d0d,0x92008f423d0c,0x8b0088423d0b,0x830081423d0a,0x70006e413d09,0x680066413d08,0x60005e413d07,0x580057413d06,0x50004f413d05,0x3d003c403d05,0x330032403d04,0x280027403d03,0x1c001c403d02,0x100010403d01,0x403d00,0x3f3d00,0x3f3d01,0x3f3d02,0x3f3d03,0x3f3d04,0x1c001c3f3d05,0x3c003b3f3d07,0x5400523f3d09,0x5f005c3f3d0a,0xb300ac3f3c13,0xd400ca403c16,0xdc00d2403c17,0xe400d9403c18,0xea00df413c18,0xf100e6413c19,0xf900ed413c1a,0x10100f3413c1b,0x10e00ff423c1c,0x1150106423c1d,0x11d010c423c1e]
  | 23 => #[0x1290117433c1f,0x131011e433c20,0x13d0128443c21,0x144012e443c22,0x14f0138453c23,0x157013e453c24,0x1620148463c25,0x169014e463c26,0x19a01764a3b2b,0x1c001934d3b2f,0x1db01a74f3b32,0x1e501ae503b33,0x1ef01b5513b34,0x1f901bc523b35,0x23801e35b3a3b,0x24d01ee5e3a3d,0x25901f361393e,0x26401f867383e,0x25601f067373c,0x25001ee67373b,0x24901eb67373a,0x24301e9673739,0x23d01e6673738,0x23401e2663737,0x22e01df663736,0x22401d7653635,0x21d01d4653634,0x21b01d2643634,0x21501cf643633,0x20e01cc643632,0x20c01ca633632,0x20601c7633631,0x1f701be62362f,0x1ee01b861362e,0x1e801b561362d,0x1e401b060352d,0x1df01af60362c,0x1d501a65f352b,0x1cc01a05e352a,0x1c6019c5e3529,0x1c3019a5d3529,0x1bd01965d3528,0x1b4018f5c3527,0x1ae018b5c3526,0x1ab01885b3526,0x1a501845b3525,0x19c017d5a3524,0x1920175593523,0x1920174593423,0x183016a583521,0x17f0165573421,0x1790161573420,0x170015956341f,0x16a015456341e,0x166015155341e,0x160014c55341d,0x15c014954341d,0x157014454341c,0x151014054341b,0x14d013c53341b,0x147013753341a,0x13d012e523419,0x1330126513418,0x129011d503417]
  | 24 => #[0x1230117503316,0x11e01134f3316,0x118010e4f3315,0x10e01044e3314,0x10300fb4d3313,0xfe00f64d3312,0xf800f14c3312,0xf300ec4c3311,0xed00e64b3311,0xe800e14b3310,0xdc00d64a330f,0xd000cb49330e,0xcb00c649330d,0xb100ae47330b,0xac00a947330a,0x9e009c463209,0x990097463208,0x90008e453208,0x81007f443207,0x7b007a443206,0x6a0069433205,0x650064433204,0x570057423204,0x520051423203,0x3a003a413202,0x380038413201,0xf000f403201,0x403200,0x3f3100,0x3e3101,0x3d3102,0x3d3103,0x3c3103,0x3c3104,0x3b3105,0x3b3106,0x3a3107,0x3a3108,0x393108,0x393109,0x38310a,0x38300b,0x37310c,0x36300d,0x36300e,0x35300f,0x353010,0x343011,0x343012,0x333013,0x333014,0x323015,0x322f15,0x323016,0x37002d323017,0x312f17,0x37002c312f18,0x500044312f19,0x530046302f1a,0x660058302f1b,0x770068302f1c,0x69005b2f2f1c,0x7a006a2f2f1d,0x8900782f2f1e]
  | 25 => #[0x9700852f2f1f,0x9500832f2e1f,0x9a00872e2f20,0xa700932e2f21,0xa500912e2e21,0xb1009c2e2e22,0xbd00a62e2e23,0xc900b02e2e24,0xc100a92d2e24,0xcc00b22d2e25,0xd700bc2d2e26,0xe200c52d2e27,0xec00ce2d2e28,0xeb00cc2d2d28,0xf700d62d2e29,0xff00dc2d2d2a,0x10900e42d2d2b,0x11200ec2d2d2c,0x11c00f42d2d2d,0x12500fb2d2d2e,0x12e01022d2d2f,0x13701092d2d30,0x13601072d2c30,0x14301122e2c31,0x14c01182e2c32,0x155011f2e2c33,0x16201292f2c34,0x16b012f2f2c35,0x1770138302c36,0x1750135302b36,0x17d013b302b37,0x18a0144312b38,0x1920149312b39,0x196014c322b39,0x19e0151322b3a,0x19f0151332a3a,0x1a10154332b3a,0x1a90159332b3b,0x1ab0158342a3b,0x1b60160352a3c,0x1ba0162362a3c,0x1c10167362a3d,0x1c50169372a3d,0x1c6016838293d,0x1cd016c38293e,0x1d1016e39293e,0x1d401713a293e,0x1df01773b293f,0x1e201793c293f,0x1e001753c283f,0x1e5017b3d293f,0x1e301773d283f,0x1e601793e283f,0x1e9017b3f283f,0x1ec017d40283f,0x1ef017f41283f,0x1ef017d42273f,0x1f2017e43273f,0x1f5018044273f,0x1ee017e44273e,0x1f1017f45273e,0x1f4018146273e,0x1f1017c46263e,0x1ed017c47263d]
  | 26 => #[0x1f0017d48263d,0x1e9017b48263c,0x1ec017d49263c,0x1ef017e4a263c,0x1ec01794a253c,0x1e8017c4a263b,0x1eb017e4b263b,0x1e901794b253b,0x1e201774b253a,0x1e501794c253a,0x1df01764c2539,0x1e101784d2539,0x1d901714d2438,0x1db01764d2538,0x1de01784e2538,0x1d501714e2437,0x1cf016f4e2436,0x1d201714f2436,0x1cc016e4f2435,0x1c6016c4f2434,0x1c9016e502434,0x1c2016c502433,0x1c10167502333,0x1ba0165502332,0x1b40163502331,0x1b70165512331,0x1b10162512330,0x1ab016051232f,0x1a5015d51232e,0x19e015751222d,0x198015551222c,0x192015251222b,0x18c014f51222a,0x186014c512229,0x1800149512228,0x1790143512127,0x1730141512126,0x16e013e512125,0x1640137502124,0x15f0134502123,0x1590131502122,0x153012e502121,0x152012b502021,0x14d0128502020,0x14301214f201f,0x13d011e4f201e,0x138011a4f201d,0x12e01134e201c,0x129010f4e201b,0x123010b4e201a,0x11f01074d201a,0x11801024d1f19,0x11300fe4d1f18,0x10900f64c1f17,0x10300f24c1f16,0xfe00ee4c1f15,0xf900e94b1f15,0xf300e54b1f14,0xee00e14b1f13,0xe300d84a1f12,0xe300d74a1e12,0xde00d34a1e11,0xd200c9491e10,0xcd00c4491e0f]
  | 27 => #[0xc100ba481e0e,0xb500af471e0d,0xb000aa471e0c,0xa3009e461e0b,0x9e009a461e0a,0x9e009a461d0a,0x90008d451d09,0x8b0089451d08,0x7d007a441d07,0x780076441d06,0x670066431d05,0x630062431d04,0x550054421d04,0x500050421d03,0x390038411d02,0x380038411c01,0xe000e401c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x3b1c04,0x3b1b05,0x3a1b06,0x3a1b07,0x391b07,0x391b08,0x381b08,0x381b09,0x371b0a,0x361b0b,0x361b0c,0x351b0d,0x351a0d,0x341a0e,0x341a0f,0x331a0f,0x331a10,0x321a11,0x311a12,0x311912,0x301a13,0x301a14,0x2f1915,0x2e1916,0x2e1917,0x2d1917,0x2c1918,0x2c1919,0x2b191a,0x2b181a,0x2a181b,0x2a181c,0x29181c,0x29181d,0x28181e,0x27181f,0x271820,0x261820,0x261821,0x251721]
  | 28 => #[0x251722,0x251723,0x241723,0x241724,0x231724,0x231725,0x221725,0x221726,0x211727,0x211728,0x201628,0x201629,0x1f162a,0x1f162b,0x1e162b,0x1500041e162c,0x1d152c,0x25000b1d162d,0x1900051c152e,0x44001e1c152f,0x28000c1b152f,0x4b00221b1530,0x3300121a1530,0x5200271a1531,0x3d0017191531,0x2a000c191431,0x4d0021191432,0x650032191433,0x540025181433,0x6a0035181434,0x5b0029171434,0x700038171435,0x830045171436,0x79003d171336,0x7e0040161337,0x8f004b161338,0x9e0055161339,0x94004e151339,0xa3005815133a,0x99004f15123a,0xa8005815123b,0xb5006115123c,0xac005815113c,0xb8006015113d,0xcc006d16113e,0xc3006416103e,0xd6006f17103f,0xdd007418103f,0xd4006b180f3f,0xdb0070190f3f,0xe200741a0f3f,0xd9006b1a0e3f,0xe0006f1b0e3f,0xe600741c0e3f,0xed00781d0e3f,0xe300731d0e3e,0xda006a1d0d3e,0xe1006e1e0d3e,0xe700721f0d3e,0xde006e1f0d3d,0xe50072200d3d,0xeb0076210d3d,0xd90068210c3c,0xe0006c220c3c]
  | 29 => #[0xe60070230c3c,0xde006c230c3b,0xe40070240c3b,0xdb0066240b3b,0xe1006a250b3b,0xd90066250b3a,0xe0006a260b3a,0xd80067260b39,0xde006b270b39,0xdd006b280b38,0xe3006f290b38,0xdb006c290b37,0xd20062290a37,0xd900652a0a37,0xd800662b0a36,0xd700672c0a35,0xc6005a2c0934,0xd600682d0a34,0xcc005f2e0933,0xd300622f0933,0xcc00602f0932,0xc5005d2f0931,0xcc0061300931,0xcc0062310930,0xbb005531082f,0xc3005932082f,0xc3005a33082e,0xbc005833082d,0xc3005c34082d,0xbd005a34082c,0xbd005c35082b,0xbe005d36082a,0xb6005236072a,0xaf0051360729,0xb70054370729,0xb00053370728,0xb20054380727,0xab0053380726,0x9c0046380625,0xa5004a390625,0x9f0048390624,0xa7004c3a0624,0xa1004a3a0623,0x9b00493a0622,0x9e004b3b0621,0x97004a3b0620,0xa0004e3c0620,0x9a004d3c061f,0x9300413c051f,0x8d00403c051e,0x9100433d051d,0x8b00423d051c,0x8500413d051b,0x8a00433e051a,0x8300373e041a,0x7d00363e0419,0x7800363e0418,0x7200353e0417,0x7e00383f0417,0x7800383f0416,0x7300373f0415,0x6e00373f0414,0x6800363f0413,0x6200353f0412]
  | 30 => #[0x6a002c400312,0x65002b400311,0x60002b400310,0x5c002b40030f,0x56002b40030e,0x51002b40030d,0x4c001d40020d,0x4c002a40030c,0x47002a40030b,0x3d001d40020a,0x38001d400209,0x33001c400208,0x2d001c400207,0x28001b400206,0x220019400205,0x19000e400104,0x14000d400103,0xe000b400102,0x80007400101,0x400100,0x3f0100,0x3f0000,0x3f0101,0x3f0001,0x3f0002,0x3f0003,0x3e0003,0x3e0004,0x3e0005,0x3e0006,0x3d0007,0x3d0008,0x3d0009,0x3c000a,0x3c000b,0x3b000c,0x3b000d,0x3b000e,0x3a000e,0x3a000f,0x390010,0x390011,0x390012,0x380012,0x380013,0x380014,0x370014,0x370015,0x360016,0x360017,0x350018,0x350019,0x34001a,0x33001b,0x33001c,0x32001d,0x32001e,0x31001e,0x31001f,0x300020,0x2f0021,0x2e0022,0x2e0023,0x2d0023]
  | 31 => #[0x2d0124,0x2c0125,0x2c0025,0x2b0125,0x2b0126,0x2a0127,0x2a0128,0x290128,0x290129,0x280129,0x28022a,0x27022a,0x27022b,0x26022b,0x26022c,0x25022c,0x25022d,0x24022d,0x24022e,0x24032e,0x23032f,0x23022f,0x22032f,0x220330,0x210331,0x200332,0x1f0333,0x1f0433,0x1e0433,0x1e0434,0x1d0434,0x1d0435,0x1c0435,0x1c0436,0x1b0436,0x1b0437,0x1a0437,0x1a0537,0x190538,0x180539,0x17053a,0x17063a,0x16063a,0x16063b,0x15063b,0x15063c,0x14063c,0x13063c,0x13073c,0x13073d,0x12073d,0x12073e,0x11073e,0x11083e,0x10083e,0x10083f,0x10093f,0x100a3f,0x100a3e,0x30000100b3e,0x100b3d,0x110b3d,0x39000b110c3d,0x110c3c]
  | 32 => #[0x300008120c3c,0x120c3b,0x2f0008120d3b,0x480013130d3b,0x230005130d3a,0x120001140d39,0x140d38,0x150d38,0x150e37,0x160e36,0x160e35,0x170e35,0x170f34,0x180f34,0x180e33,0x180f33,0x190f32,0x190f31,0x1a0f31,0x1b0f31,0x1b0f30,0x1b1030,0x1c102f,0x1d102e,0x1d102d,0x1e102d,0x1e102c,0x1f102c,0x20102b,0x20102a,0x20112a,0x211129,0x221129,0x221128,0x231127,0x241126,0x251225,0x261124,0x261224,0x271223,0x271222,0x281222,0x281221,0x291221,0x291220,0x2a121f,0x2a131f,0x2b131e,0x2c131d,0x2c131c,0x2d131c,0x2d131b,0x2e131a,0x2f1319,0x301318,0x301417,0x311417,0x311416,0x321415,0x321414,0x331414,0x331413,0x341412,0x351411]
  | 33 => #[0x351410,0x361510,0x36150f,0x37150e,0x37150d,0x38150c,0x39150b,0x39150a,0x3a160a,0x3a1609,0x3a1508,0x3b1608,0x3b1607,0x3c1606,0x3c1605,0x3d1604,0x3d1603,0x3e1702,0x3e1701,0x3f1701,0x3f1700,0x401700,0xd000d401701,0x380038411702,0x3d003c411703,0x430042411704,0x430042411804,0x590058421805,0x5e005c421806,0x640061421807,0x6a0067421808,0x750072431808,0x7b0077431809,0x81007c43180a,0x86008143180b,0x95008f44180c,0x96008f44190c,0x9b009444190d,0xa1009944190e,0xa7009e44190f,0xad00a2441910,0xba00ae451911,0xc000b2451912,0xc100b4451a12,0xc600b8451a13,0xcb00bb451914,0xcc00bd451a14,0xd200c1451a15,0xd800c6451a16,0xde00ca451a17,0xe400ce451a18,0xea00d3451a19,0xeb00d5451b19,0xf200d9451b1a,0xf800dd451b1b,0xfe00e1451b1c,0x10400e5451b1d,0x10a00e9451b1e,0x11000ed451b1f,0x11600f1451b20,0x11e00f8451c21,0x12400fc451c22,0x12b00ff451c23,0x12600fc441c23]
  | 34 => #[0x12c00ff441c24,0x1330103441c25,0x1390107441c26,0x13b0107431c27,0x13d010a431d27,0x143010e431d28,0x14a0111431d29,0x146010e421d29,0x14c0112421d2a,0x1530115421d2b,0x1560115411d2c,0x15c0119411d2d,0x15e011d411e2d,0x161011d401e2e,0x1680121401e2f,0x16a01213f1e30,0x17101243f1e31,0x16d01213e1e31,0x17401243e1e32,0x17901293d1f33,0x180012c3d1f34,0x17c01293c1f34,0x17f01293b1f35,0x186012d3b1f36,0x182012a3a1f36,0x189012d3a1f37,0x185012a391f37,0x187012f392037,0x18f0132392038,0x18b012f382038,0x18e0130372039,0x191013136203a,0x18e012e35203a,0x198013635213b,0x194013334213b,0x190013033213b,0x198013433213c,0x194013132213c,0x198013231213d,0x194012f30213d,0x197013430223d,0x19301312f223d,0x19b01352f223e,0x19701322e223e,0x193012f2d223e,0x18f012c2c223e,0x19701302c223f,0x19a01352c233f,0x19601322b233f,0x192012f2a233f,0x18e012c29233f,0x18b012928233f,0x18e012e28243f,0x18a012b27243f,0x186012726243f,0x182012425243f,0x17d012124243f,0x175011c24243e,0x174011d23253e,0x170011823243e,0x16f011922253e,0x166011422253d,0x162011021253d,0x165011421263d]
  | 35 => #[0x15c010e21263c,0x159010a21253c,0x157010a20263c,0x14e010420263b,0x14901001f263b,0x13f00f91f263a,0x13500f21f2639,0x13800f61f2739,0x12e00ef1f2738,0x12400e71f2737,0x11a00e01f2736,0x10f00d81f2735,0x11200db1f2835,0x10700d31f2834,0xfc00ca1f2833,0xf100c11f2832,0xe500b81f2831,0xe000b5202830,0xe300b8202930,0xd700ae20292f,0xc800a020282e,0xcb00a420292e,0xc600a021292d,0xb8009521292c,0xaa008921292b,0xb3009122292b,0xa5008522292a,0x960078222929,0xa00081232929,0x940077232a28,0x830068232a27,0x7d0064242a26,0x6a0053242a25,0x64004e252a24,0x4c0038252a23,0x5e0049262a23,0x450031262a22,0x410030272b21,0x120007272b20,0x272a20,0x282b1f,0x292b1e,0x292b1d,0x2a2b1c,0x2b2b1b,0x2b2b1a,0x2c2b19,0x2c2b18,0x2c2c18,0x2d2c17,0x2e2c17,0x2e2c16,0x2e2c15,0x2f2c15,0x302c14,0x302c13,0x312c12,0x322c11,0x322c10,0x332c0f,0x342c0f,0x342c0e,0x342d0d,0x352d0d]
  | 36 => #[0x362d0c,0x362d0b,0x372d0a,0x382d09,0x382d08,0x392d07,0x3a2d07,0x3a2d06,0x3a2d05,0x3b2e05,0x3c2e04,0x3c2d03,0x3c2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3f2e00,0x402e00,0xf000f402e01,0x380038412e01,0x3a0039412e02,0x510051422e03,0x650064432e04,0x6a0069432f05,0x760075442f05,0x7b0079442e06,0x850084452f06,0x8a0088452f07,0x980096462f08,0x9e009b462f09,0xab00a8472f0a,0xb800b4482f0b,0xbd00b9482f0c,0xc900c5492f0d,0xcf00ca492f0e,0xd500d04a2f0e,0xdb00d54a2f0f,0xe100db4b300f,0xe600e04b3010,0xf100ea4c2f11,0xf200ea4c3011,0xfc00f44d3012,0x10200f94d3013,0x10d01024e3014,0x11201074e3015,0x117010c4f3015,0x11d01104f3016,0x127011a503017,0x12d011e503018,0x1370127513019,0x13d012c51311a,0x141013052311a,0x146013452301b,0x147013552311b,0x151013d53311c,0x157014253311d,0x160014a54311e,0x166014e54311f,0x16a015255311f,0x1700156553120,0x179015e563121,0x17f0162563122,0x1850166563123,0x188016a573123]
  | 37 => #[0x18e016e573124,0x1950173573225,0x19e017b583226,0x1a5017f583227,0x1ae0185593228,0x1b40189593229,0x1ba018d59322a,0x1bd01905a322a,0x1c301945a322b,0x1c901985a322c,0x1d2019e5b322d,0x1d301a05b332d,0x1da01a45b332e,0x1e001a75b332f,0x1e601ab5b3330,0x1ed01ae5b3331,0x1f601b45c3332,0x1fc01b75c3333,0x20201ba5c3334,0x20901be5c3335,0x20a01c05c3435,0x21101c45c3436,0x21701c75c3437,0x21401c55b3437,0x21b01c85b3438,0x22201cb5b3439,0x22801ce5b343a,0x22601cc5a343a,0x22e01d25a353b,0x22c01cf5a343b,0x23201d359353c,0x23901d659353d,0x23601d558353d,0x23b01d657353e,0x23801d456353e,0x23a01d756363e,0x23601d255353e,0x23f01d955363f,0x23c01d754363f,0x23a01d553363f,0x23701d452363f,0x23501d251363f,0x23201d050363f,0x23001ce4f363f,0x22f01d04e373f,0x22601ca4d373e,0x22301c84c373e,0x22101c74b373e,0x21e01c54a373e,0x21701c14a373d,0x21401bf49373d,0x21201bd48373d,0x20a01b948373c,0x20801b747373c,0x20901b947383c,0x20701b746383c,0x1fe01b046373b,0x1ff01b346383b,0x1fc01b145383b,0x1f501ac45383a,0x1f201aa44383a,0x1ef01a843383a,0x1e801a3433839,0x1e501a1423839]
  | 38 => #[0x1dd019c423838,0x1db0199413838,0x1d30194413837,0x1d00192403837,0x1c8018d403836,0x1c5018a3f3836,0x1bd01853f3835,0x1ba01813e3835,0x1b2017c3e3834,0x1b3017e3e3934,0x1a801753d3933,0x1a001703d3932,0x19c016c3c3932,0x19401673c3931,0x18c01613c3930,0x189015d3b3930,0x18101573b392f,0x17901513b392e,0x174014d3a392e,0x16c01473a392d,0x160013c39392c,0x157013639392b,0x14f012f39392a,0x1470128393929,0x1420124383929,0x13b011e383a28,0x1320117383a27,0x1310116383927,0x12a0110383a26,0x1210109383a25,0x11300fc373a24,0x10a00f4373a23,0x10100ec373a22,0xf700e4373a21,0xee00dc373a20,0xe500d4373a1f,0xdb00cb373a1e,0xd100c2373a1d,0xc700b9373a1c,0xbd00b0373a1b,0xb200a6373a1a,0xa7009c373a19,0x9c0092373a18,0x900087373a17,0x84007b373a16,0x84007b383b15,0x77006f383b14,0x680061383a13,0x690062383b13,0x590053383b12,0x5a0054393b11,0x480044393b10,0x33002f393b0f,0xa0007393b0e,0x1900163a3b0d,0x3a3b0c,0x3a3b0b,0x3a3b0a,0x3b3b0a,0x3b3b09,0x3b3b08,0x3c3b07,0x3c3b06,0x3d3b05]
  | 39 => #[0x3d3b04,0x3d3b03,0x3e3b02,0x3e3b01,0x3f3b00,0x780077433d07,0x890087443d08,0x9e009c453d0a,0xac00a9463d0b,0xb300af463d0c,0xc000bc473d0d,0xc600c2473d0e,0xcd00c9483d0e,0xd300ce483d0f,0xdf00da493d10,0xe600e0493d11,0xf200eb4a3d12,0xfd00f64b3d13,0x10801004c3d14,0x10f01064c3d15,0x11a01104d3d16,0x12001154d3d17,0x12b011f4e3d18,0x13501294f3d19,0x1400132503d1a,0x1460137503d1b,0x161014f523d1e,0x1fc01cb613e2f,0x20301cf613e30,0x20c01d6623e31,0x21501dc633e32,0x21e01e2643e33,0x22701e7653e34,0x23001ed663e35,0x23601f1663e36,0x23901f2673e36,0x23f01f6673e37,0x24201f8683e37,0x24801fb683e38,0x24a01fd693e38,0x2510200693e39,0x25a02056a3e3a,0x21b01db5e3d35,0x21201d45d3d34,0x1ff01c85b3d32,0x1f601c15a3d31,0x1ec01ba593d30,0x1e901b8583d30,0x1e301b4583d2f,0x1d901ac573d2e,0x1d001a5563d2d,0x1c6019e553d2c,0x1bf0199553d2b,0x1bc0196543d2b,0x1b50191543d2a,0x1b2018f533d2a,0x1ac018a533d29,0x1a20182523d28,0x18e0171503d26,0x16801524d3d22,0x161014c4d3d21,0xaa00a5433c0e,0x570056413c06,0x4f004f413c05]
  | 40 => #[0xc300bb403b14,0xe300d8403b18,0x155013c453a24,0x167014b463a26,0x1720155473a27,0x17a015a473a28,0x17d015e483a28,0x1840163483a29,0x18f016c493a2a,0x1960171493a2b,0x19901744a3a2b,0x1a001794a3a2c,0x1ab01824b3a2d,0x1b201874b3a2e,0x1b501894c3a2e,0x1bf01914d3a2f,0x1c601964d3a30,0x1d0019e4e3a31,0x1ed01b1513934,0x1f601b7523935,0x20001be533936,0x20301c0543936,0x20901c4543937,0x20c01c6553937,0x21301ca553938,0x21501cc563938,0x21c01d0563939,0x21f01d2573939,0x22801d758393a,0x23201dc59393b,0x23401de5a393b,0x23601e05b393b,0x23d01e35b393c,0x23c01e05b383c,0x23e01e25c383c,0x24501e55c383d,0x24701e75d383d,0x24901e85e383d,0x25201ed5f383e,0x25501ee60383e,0x25701f061383e,0x25e01f261383f,0x26001f462383f,0x26201f563383f,0x26001f163373f,0x26401f664383f,0x26301f364373f,0x26501f465373f,0x26701f566373f,0x26101f366373e,0x26301f567373e,0x26101f167363e,0x25b01ef67363d,0x25401ed67363c,0x24e01ea67363b,0x24801e867363a,0x24001e2673539,0x24101e6673639,0x23a01e0673538,0x23701de663538,0x23101dc663537,0x22b01d9663536,0x22801d7653536,0x22201d5653535]
  | 41 => #[0x21c01d2653534,0x21a01d0643534,0x21301cd643533,0x20c01c7643432,0x20d01ca643532,0x20b01c8633532,0x20301c2633431,0x1fb01bd623430,0x1f401ba62342f,0x1f201b761342f,0x1ec01b461342e,0x1e601b061342d,0x1e301ae60342d,0x1dd01ab60342c,0x1d401a55f342b,0x1cb019e5e342a,0x1c5019a5e3429,0x1c401995e3329,0x1c101965d3329,0x1bb01925d3328,0x1b2018c5c3327,0x1ac01885c3326,0x1a901855b3326,0x1a301815b3325,0x19a017a5a3324,0x1910173593323,0x187016b583322,0x1820167583321,0x17e0164573321,0x178015f573320,0x16f015856331f,0x169015356331e,0x165014f55321e,0x15f014a55321d,0x15b014754321d,0x155014254321c,0x150013e54321b,0x14c013a53321b,0x146013553321a,0x13c012d523219,0x1320124513218,0x128011b503217,0x1220116503216,0x11e01124f3216,0x118010d4f3215,0x10e01044e3214,0x10d01034e3114,0x10200f94d3113,0xfd00f54d3112,0xf800ef4c3112,0xf200eb4c3111,0xec00e54b3111,0xe700e04b3110,0xdb00d64a310f,0xd000ca49310e,0xca00c549310d,0xbe00ba48310c,0xb100ae47310b,0xab00a947310a,0xa400a146310a,0x9e009b463009,0x990097463108,0x90008e453108,0x80007f443007]
  | 42 => #[0x7b007a443006,0x6a0069433005,0x650064433004,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0xf000f403001,0x403000,0x3f3000,0x3f2f00,0x3e3001,0x3d2f02,0x3d2f03,0x3c2f03,0x3c2f04,0x3b2f05,0x3b2f06,0x3a2f07,0x3a2f08,0x392f08,0x392f09,0x382f0a,0x382e0b,0x372f0c,0x362e0d,0x362e0e,0x352e0f,0x352e10,0x342e11,0x342e12,0x332e13,0x332e14,0x322e15,0x322d15,0x322e16,0x310027322e17,0x312d17,0x300026312d18,0x4b003f312d19,0x4e0041302d1a,0x620054302d1b,0x730064302d1c,0x6500562f2d1c,0x7600662f2d1d,0x8500742f2d1e,0x9300812f2d1f,0x91007e2f2c1f,0x9400812e2c20,0xa1008c2e2c21,0xae00972e2c22,0xba00a22e2c23,0xc500ac2e2c24,0xbd00a42d2c24,0xc900ae2d2c25,0xd400b82d2c26,0xde00c12d2c27,0xe900c92d2c28,0xe700c72d2b28,0xf100d02d2b29,0xfb00d82d2b2a,0x10500e02d2b2b,0x10e00e72d2b2c,0x11800ef2d2b2d]
  | 43 => #[0x12100f62d2b2e,0x11f00f32d2a2e,0x12a00fd2d2b2f,0x13101012d2a30,0x13f010c2e2a31,0x14801132e2a32,0x15101192e2a33,0x15e01232f2a34,0x16601292f2a35,0x16401262f2935,0x171012f302936,0x1790134302937,0x185013d312938,0x18d0142312939,0x18f0142322839,0x1910145322939,0x199014a32293a,0x197014632283a,0x19b014a33283a,0x1a2014e33283b,0x1a6015134283b,0x1b1015835283c,0x1b5015b36283c,0x1bd015f36283d,0x1ba015b36273d,0x1be015d37273d,0x1c1016038273d,0x1c9016438273e,0x1cc016639273e,0x1cf01683a273e,0x1cd01643a263e,0x1d701693b263f,0x1db016c3c263f,0x1de016e3d263f,0x1e101703e263f,0x1e401723f263f,0x1e2016d3f253f,0x1e7017440263f,0x1e5016f40253f,0x1e8017141253f,0x1ea017342253f,0x1ed017543253f,0x1eb016f43243f,0x1f0017644253f,0x1e9017444253e,0x1e7016f44243e,0x1e9017045243e,0x1ec017246243e,0x1e8017247243d,0x1eb017348243d,0x1e5017148243c,0x1e5016e49233c,0x1e8016f4a233c,0x1e1016d4a233b,0x1e4016f4b233b,0x1de016d4b233a,0x1e1016f4c233a,0x1de01694c223a,0x1d801674c2239,0x1db01694d2239,0x1d401674d2238,0x1d701694e2238,0x1d101674e2237,0x1cb01654e2236]
  | 44 => #[0x1cc01624f2136,0x1c601604f2135,0x1c0015e4f2134,0x1c30160502134,0x1bd015e502133,0x1b7015c502132,0x1b1015a502131,0x1af0155502031,0x1b20157512031,0x1ac0155512030,0x1a6015351202f,0x1a0015151202e,0x19a014f51202d,0x194014d51202c,0x18d0146511f2b,0x1870144511f2a,0x1810142511f29,0x17c013f511f28,0x176013d511f27,0x171013a511f26,0x16b0137511f25,0x1690134511e25,0x160012e501e24,0x15b012c501e23,0x1550129501e22,0x1500126501e21,0x14a0123501e20,0x141011c4f1e1f,0x13a01174f1d1e,0x13501144f1d1d,0x12b010d4e1d1c,0x12601094e1d1b,0x12001064e1d1a,0x11c01024d1d1a,0x11600fe4d1d19,0x11100fb4d1d18,0x10700f34c1d17,0x10600f14c1c17,0x10100ee4c1c16,0xfc00ea4c1c15,0xf600e54b1c15,0xf100e14b1c14,0xec00de4b1c13,0xe100d44a1c12,0xdc00d14a1c11,0xd100c7491c10,0xcc00c3491c0f,0xcc00c2491b0f,0xc000b8481b0e,0xb400ad471b0d,0xaf00a9471b0c,0xa2009d461b0b,0x9d0099461b0a,0x90008c451b09,0x8b0088451b08,0x7c007a441b07,0x7c0079441a07,0x770075441a06,0x670066431a05,0x630062431a04,0x540053421a04,0x50004f421a03,0x380038411a02,0x380038411901]
  | 45 => #[0xd000d401a01,0x401a00,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3b1904,0x3b1805,0x3a1806,0x3a1807,0x391807,0x391808,0x381808,0x381809,0x37180a,0x36180b,0x36180c,0x35180d,0x35170d,0x34170e,0x34170f,0x33170f,0x331710,0x321711,0x311712,0x301713,0x301714,0x2f1715,0x2f1615,0x2e1616,0x2e1617,0x2d1617,0x2c1618,0x2c1619,0x2b161a,0x2b151a,0x2a161b,0x2a161c,0x29151c,0x29151d,0x28151e,0x27151f,0x271520,0x261520,0x261521,0x251421,0x251422,0x251423,0x241423,0x241424,0x231424,0x231425,0x221425,0x221426,0x211427,0x211428,0x201328,0x201329,0x1f132a,0x1f132b,0x1e132b,0x1e132c]
  | 46 => #[0x1d132c,0x1d132d,0x1c132e,0x1c122e,0x1c122f,0x1b122f,0x1b1230,0x1a1230,0x1900041a1231,0x191231,0x191131,0x28000a191232,0x4b001d191233,0xf0001181133,0x410016181134,0x220007171134,0x48001a171135,0x610029171136,0x52001e171036,0x580021161037,0x6d002e161038,0x7f003a161039,0x720031151039,0x84003c15103a,0x770031150f3a,0x87003c150f3b,0x960045150f3c,0x8a003a150e3c,0x980043150e3d,0xaf0050160e3e,0xa30046160d3e,0xb80052170d3f,0xc00057180d3f,0xb4004d180c3f,0xbc0052190c3f,0xc400571a0c3f,0xb8004c1a0b3f,0xbf00511b0b3f,0xc700551c0b3f,0xce00591d0b3f,0xc500551d0b3e,0xb8004a1d0a3e,0xc0004e1e0a3e,0xc700521f0a3e,0xbe004e1f0a3d,0xb9004720093d,0xc50053200a3d,0xcd0057210a3d,0xc0004b21093d,0xb7004821093c,0xbf004c22093c,0xc6005023093c,0xbd004c23093b,0xc5005024093b,0xb8004524083b,0xbf004925083b,0xb7004525083a,0xbe004926083a,0xb60046260839,0xbe004a270839,0xbd004b280838,0xc4004e290838,0xbc004c290837,0xaf0040290737]
  | 47 => #[0xb700442a0737,0xb700452b0736,0xb700462c0735,0xa100372c0634,0xa9003b2d0634,0xaa003c2e0633,0xb200402f0633,0xab003e2f0632,0xa3003b2f0631,0xab003f300631,0xac0040310630,0x97003231052f,0xa0003632052f,0xa1003733052e,0x9b003533052d,0xa3003934052d,0x9d003734052c,0x8d002a34042c,0x90002c35042b,0x93002e36042a,0x8c002c360429,0x960030370429,0x8f002e370428,0x930030380427,0x8c002f380426,0x760021380325,0x810024390325,0x7b0023390324,0x8500263a0324,0x8000253a0323,0x7a00243a0322,0x7f00263b0321,0x6d00183b0221,0x7900253b0320,0x8400283c0320,0x6e001a3c021f,0x6900193c021e,0x70001b3d021d,0x6b001b3d021c,0x65001a3d021b,0x6d001c3e021a,0x59000d3e011a,0x54000d3e0119,0x50000d3e0118,0x4b000d3e0117,0x5b000e3f0117,0x56000e3f0116,0x52000e3f0115,0x3f0015,0x4e000e3f0114,0x4a000e3f0113,0x3f0012,0x400012,0x400011,0x400010,0x40000f,0x40000e,0x40000d,0x40000c,0x40000b,0x40000a,0x400009,0x400008,0x400007]
  | 48 => #[0x400006,0x400005,0x400004,0x400003,0x400002,0x400001,0x400000,0x390111,0x380113,0x380114,0x370115,0x360116,0x360117,0x360217,0x350218,0x350219,0x340219,0x34021a,0x33021b,0x33021c,0x32021c,0x32031d,0x32031e,0x31021e,0x31031f,0x30031f,0x300320,0x2f0321,0x2e0322,0x2e0323,0x2d0423,0x2d0424,0x2c0425,0x2b0425,0x2b0426,0x2a0427,0x2a0428,0x290428,0x290429,0x280429,0x28052a,0x27052a,0x27052b,0x26052b,0x26052c,0x25052c,0x25052d,0x24052d,0x24062e,0x23062f,0x22062f,0x220630,0x210631,0x200632,0x1f0633,0x1f0733,0x1e0733,0x1e0734,0x1d0734,0x1d0735,0x1c0735,0x1c0736,0x1b0836,0x1b0837]
  | 49 => #[0x1a0837,0x190838,0x180839,0x17083a,0x17093a,0x16093a,0x16093b,0x15093b,0x15093c,0x14093c,0x90000140a3c,0x13093c,0x130a3c,0x1b0002130a3d,0x120a3d,0x260004120a3e,0x110a3e,0x370009110b3e,0x3e000c100b3f,0x5b0019100c3f,0x700026100d3f,0x5b001b100d3e,0x6f0027100e3e,0x5a001c100e3d,0x790030110f3d,0x690025110e3d,0x660025110f3c,0x74002e120f3c,0x600022120f3b,0x70002d12103b,0x7d003613103b,0x6a002a13103a,0x640027141039,0x4c0019141038,0x5e0024151038,0x560021151137,0x50001d161136,0x2f000c161135,0x3c0014171234,0x520021181234,0x33000f181233,0x3c00151b1231,0x2a000c1b1330,0x1e00061c132f,0x800001d132e,0x1e132d,0x1f132c,0x20132b,0x20132a,0x20142a,0x211429,0x221429,0x221428,0x231427,0x241426,0x251425,0x261424,0x261524,0x271523,0x271522,0x281522,0x281521,0x291521,0x291520]
  | 50 => #[0x2a151f,0x2b161e,0x2c151d,0x2c161c,0x2d161c,0x2d161b,0x2e161a,0x2f1619,0x301618,0x301717,0x311717,0x311716,0x321715,0x321714,0x331714,0x331713,0x341712,0x351711,0x351710,0x361810,0x36180f,0x37180e,0x37180d,0x38180c,0x39180b,0x39180a,0x3a180a,0x3a1809,0x3a1808,0x3b1908,0x3b1907,0x3c1906,0x3c1905,0x3d1904,0x3d1903,0x3e1902,0x3e1a01,0x3f1a01,0x3f1a00,0x3d003d411a03,0x430042411a04,0x430042411b04,0x5a0058421b05,0x5f005d421b06,0x650063421b07,0x6b0068421b08,0x770074431b08,0x7c0079431b09,0x82007e431b0a,0x880083431b0b,0x970091441b0c,0x970092441c0c,0x9d0096441c0d,0xa3009b441c0e,0xa900a0441c0f,0xaf00a5441c10,0xbc00b1451c11,0xc200b6451c12,0xc800bb451c13,0xce00c0451c14,0xcf00c1451d14,0xd500c6451d15,0xdb00ca451d16,0xe100cf451d17]
  | 51 => #[0xe800d4451d18,0xee00d8451d19,0xf400dd451d1a,0xfa00e1451d1b,0x10200e8451e1c,0x10800ec451e1d,0x10e00f0451e1e,0x11400f5451e1f,0x11b00f9451e20,0x12100fd451e21,0x1270101451e22,0x12e0105451e23,0x12b0104441f23,0x1310108441f24,0x138010c441f25,0x13e0110441f26,0x1410111431f27,0x1470114431f28,0x14e0118431f29,0x14b0118422029,0x152011c42202a,0x159012042202b,0x15c012041202c,0x162012441202d,0x165012540202e,0x16c012840202f,0x16e012c40212f,0x171012d3f2130,0x17801303f2131,0x174012d3e2131,0x17b01313e2132,0x17d01313d2133,0x18401353d2134,0x18001323c2134,0x18301363c2234,0x18601363b2235,0x18d013a3b2236,0x18901373a2236,0x190013b3a2237,0x18d0138392237,0x194013b392238,0x1900138382238,0x192013d382338,0x196013d372339,0x19a013e36233a,0x196013b35233a,0x19d013f35233b,0x19a013c34233b,0x196013933233b,0x1a0014233243c,0x19c013f32243c,0x1a0014031243d,0x19c013d30243d,0x199013a2f243d,0x1a0013e2f243e,0x19d013b2e243e,0x1a001402e253e,0x19901382d243e,0x19c013d2d253e,0x198013a2c253e,0x1a0013e2c253f,0x19c013b2b253f,0x19801382a253f,0x19b013d2a263f]
  | 52 => #[0x197013a29263f,0x194013529253f,0x193013728263f,0x190013327263f,0x18c013026263f,0x188012d25263f,0x18a013125273f,0x186012e24273f,0x17e012924273e,0x179012523273e,0x175012222273e,0x16c011c22273d,0x16f012022283d,0x16b011c21283d,0x161011621283c,0x15d011220283c,0x153010c20283b,0x152010b1f293b,0x156010f20293b,0x14501011f283a,0x14801041f293a,0x13e00fd1f2939,0x13400f61f2938,0x12a00ef1f2937,0x12000e71f2936,0x12200ea1f2a36,0x11800e21f2a35,0x10d00da1f2a34,0x10200d11f2a33,0xf700c81f2a32,0xee00c21f2b31,0xe600bb202a30,0xe900bf202b30,0xdd00b5202b2f,0xd000aa202b2e,0xcb00a7212b2d,0xbe009b212b2c,0xb0008f212b2b,0xb90098222b2b,0xae008f222c2a,0x9f0082222c29,0xa8008b232c29,0x99007e232c28,0x89006f232c27,0x84006b242c26,0x71005a242c25,0x6b0055252c24,0x550040252c23,0x650050262c23,0x4d003a262c22,0x51003e262d22,0x4a0038272d21,0x260018272d20,0x17000b282d1f,0x292d1e,0x292d1d,0x2a2d1c,0x2b2d1b,0x2b2d1a,0x2b2e1a,0x2c2e19,0x2c2d18,0x2c2e18,0x2d2e17]
  | 53 => #[0x2e2e17,0x2e2e16,0x2e2e15,0x2f2e15,0x302e14,0x302e13,0x312e12,0x322e11,0x322e10,0x332f0f,0x342f0f,0x342e0e,0x342f0d,0x352f0d,0x362f0c,0x362f0b,0x372f0a,0x382f09,0x382f08,0x392f07,0x3a2f06,0x3a2f05,0x3b3005,0x3c3004,0x3c3003,0x3d3002,0x3e3000,0x6a0069433105,0x760075443105,0x850084453106,0x8a0089453107,0x9e009c463109,0xb800b548310b,0xd600d14a310e,0xe100db4b310f,0xf200eb4c3211,0xfd00f54d3212,0x10300fa4d3213,0x11301094e3215,0x12e0120503218,0x1380129513219,0x13e012d51321a,0x142013152321a,0x148013652321b,0x148013752331b,0x152013f53331c,0x158014453331d,0x162014c54331e,0x168015154331f,0x16b015455331f,0x1710159553320,0x17b0160563321,0x1810165563322,0x1870169563323,0x18a016c573323,0x1900171573324,0x1960175573325,0x19f017c583326,0x1a50180583327,0x1a60182583427,0x1b00189593428,0x1b6018d593429,0x1bc019159342a,0x1bf01945a342a]
  | 54 => #[0x1c501985a342b,0x1cb019c5a342c,0x1d501a25b342d,0x1db01a65b342e,0x1e101a95b342f,0x1e901af5b3530,0x1e701ad5b3430,0x1ef01b35b3531,0x1f801b95c3532,0x1ff01bc5c3533,0x20501c05c3534,0x20b01c35c3535,0x21201c65c3536,0x21801ca5c3537,0x21601c85b3537,0x21701ca5b3637,0x21e01ce5b3638,0x21c01cb5b3538,0x22501d15b3639,0x22b01d45b363a,0x22901d25a363a,0x22f01d55a363b,0x23401d759363c,0x23a01da59363d,0x23801d858363d,0x23a01db58373d,0x23e01dc57373e,0x23c01db56373e,0x23901d955373e,0x24001dc55373f,0x23e01da54373f,0x23b01d953373f,0x23b01da52383f,0x23901d752373f,0x23801d851383f,0x23601d750383f,0x23301d54f383f,0x23101d34e383f,0x22701cd4d383e,0x22501cb4c383e,0x22201ca4b383e,0x22001c84a383e,0x21801c44a383d,0x21601c249383d,0x21801c449393d,0x21501c248393d,0x20e01be48393c,0x20b01bc47393c,0x20801ba46393c,0x20101b646393b,0x1fe01b345393b,0x1f701af45393a,0x1f401ac44393a,0x1f101aa43393a,0x1e901a5433939,0x1e701a3423939,0x1df019e423938,0x1dc019c413938,0x1d40197413937,0x1d10194403937,0x1ca018f403936,0x1cb0191403a36,0x1c8018e3f3a36,0x1bf01873f3935]
  | 55 => #[0x1c001893f3a35,0x1bd01863e3a35,0x1b501803e3a34,0x1a901773d3a33,0x1a101723d3a32,0x19e016e3c3a32,0x19601683c3a31,0x18e01633c3a30,0x18a015f3b3a30,0x18201593b3a2f,0x17a01533b3a2e,0x176014f3a3a2e,0x16e01483a3a2d,0x161013e393a2c,0x1590137393a2b,0x1500131393a2a,0x148012a393a29,0x1430125383a29,0x13c0120383b28,0x1330119383b27,0x12b0111383b26,0x122010a383b25,0x11400fd373b24,0x10b00f6373b23,0x10200ee373b22,0xf800e6373b21,0xef00dd373b20,0xe600d5373b1f,0xdc00cc373b1e,0xd200c3373b1d,0xc800ba373b1c,0xbe00b1373b1b,0xb300a7373b1a,0xa8009d373b19,0x9d0093373b18,0x910088373b17,0x85007c373b16,0x84007c383c15,0x770070383c14,0x6a0063383c13,0x5a0054383c12,0x5a0055393c11,0x490045393c10,0x340030393c0f,0xe000b393c0e,0x1b00183a3c0d,0x3a3c0c,0x3a3c0b,0x3a3c0a,0x3b3c0a,0x3b3c09,0x3b3c08,0x3c3c07,0x3c3c06,0x3d3c05,0x3d3c04,0x3d3c03,0x3e3c02,0x3e3c01,0x980096453c09,0xa600a4463c0a,0xba00b6473c0c,0xd900d4493c0f,0xeb00e54a3c11]
  | 56 => #[0xf700f04b3c12,0x10200fa4c3c13,0x113010a4d3c15,0x12401194e3c17,0x12f01234f3c18,0x139012c503c19,0x14a013b513c1b,0x1540144523d1c,0x15e014c533c1d,0x1640151533c1e,0x1680156543d1e,0x16e015b543d1f,0x1780163553d20,0x182016c563d21,0x18c0174573d22,0x1a50188593d25,0x1ae01905a3d26,0x1b801975b3d27,0x1ca01a65d3d29,0x1da01b15e3d2b,0x1e301b85f3d2c,0x1ec01bf603d2d,0x1f501c5613d2e,0x20d01d6633d31,0x21601dc643d32,0x21f01e2653d33,0x22801e7663d34,0x27b02136a3e3f,0x270020d683e3e,0x26d020c673e3e,0x2650207663e3d,0x25c0203653e3c,0x25301fe643e3b,0x24701f7623e3a,0x23e01f2613e39,0x23501ec603e38,0x23301ea5f3e38,0x22c01e65f3e37,0x22901e45e3e37,0x22301e15e3e36,0x21701d85c3e35,0x21001d45c3e34,0x20e01d25b3e34,0x20701ce5b3e33,0x20401cc5a3e33,0x1fb01c5593e32,0x1f401c1593e31,0x1f101be583e31,0x1e801b7573e30,0x1e101b3573e2f,0x1de01b0563e2f,0x1d701ac563e2e,0x1d401a9553e2e,0x1ce01a4553e2d,0x1cb01a1543e2d,0x1c4019d543e2c,0x1ba0195533e2b,0x1b0018d523e2a,0x1a60185513e29,0x19f0180513e28,0x19c017d503e28,0x1950178503e27,0x19101734f3d27,0x18b016f4f3e26]
  | 57 => #[0x18001654e3d25,0x17901604e3d24,0x177015e4d3e24,0x17001584d3e23,0x16f01574d3d23,0x164014e4c3d22,0x165014f4c3e22,0x15e01494c3e21,0x153013f4b3d20,0x14801354a3d1f,0x14101304a3d1e,0x13d012c493d1e,0x1360126493d1d,0x12f0120493d1c,0x1240116483d1b,0x118010b473d1a,0x1110105473d19,0x10500fa463d18,0xfe00f3463d17,0xf100e8453d16,0xea00e1453d15,0xd600ce443d13,0xce00c8443d12,0xc000ba433d11,0xb900b4433d10,0xa2009e423d0e,0x9a0097423d0d,0x81007e413d0b,0x790076413d0a,0x470046403d06,0x990094403c0f,0xa2009c403c10,0xaa00a4403c11,0xb300ac403c12,0xbb00b4403c13,0xd200c9413c15,0xda00d0413c16,0xe200d8413c17,0xef00e4423c18,0xf700eb423c19,0xff00f2423c1a,0x10b00fd433c1b,0x1130104433c1c,0x11a010a433c1d,0x1260115443c1e,0x12e011c443c1f,0x1350122443c20,0x1390126453c20,0x141012c453c21,0x1480132453c22,0x14c0136463c22,0x153013c463c23,0x15b0142463c24,0x15e0145473b24,0x166014c473c25,0x1710155483c26,0x1700154483b26,0x17b015d493b27,0x1820162493b28,0x1890168493b29,0x18c016b4a3b29,0x19301704a3b2a,0x19701744b3b2a,0x19e01794b3b2b]
  | 58 => #[0x1a801814c3b2c,0x1af01864c3b2d,0x1b201894d3b2d,0x1b9018e4d3b2e,0x1bc01914e3b2e,0x1c301964e3b2f,0x1cd019d4f3b30,0x1d701a5503b31,0x1e101ac513b32,0x1e801b0513b33,0x1eb01b3523b33,0x1f301b7533a34,0x1f501ba533b34,0x1fc01be533b35,0x1fd01be543a35,0x20601c4553a36,0x20901c7563a36,0x21001ca563a37,0x21301cd573a37,0x21901d0573a38,0x21c01d2583a38,0x22301d6583a39,0x22501d8593a39,0x22f01de5a3a3a,0x23a01e55c3a3b,0x24301ea5d3a3c,0x24601eb5e3a3c,0x24d01ed5f393d,0x24f01f05f3a3d,0x25101f2603a3d,0x25001ef60393d,0x25b01f462393e,0x26a01fd66393f,0x26b01fa67383f,0x26d01fc68383f,0x26701f968383e,0x26001f768383d,0x25a01f568383c,0x25801f268373c,0x25201ef68373b,0x24c01ed68373a,0x24501ea683739,0x23601e3673737,0x22601d9663635,0x21701d1653633,0x1ff01c4633630,0x143013352341a,0x12f0121503418,0x11401094e3315,0x39310a,0x38310c,0x37300d,0x36300f,0x353011,0x353012,0x343013,0x343014,0x333015,0x332f15,0x35002c333016,0x34002a322f17,0x4d0042322f18,0x610055322f19,0x630056312f1a]
  | 59 => #[0x740066312f1b,0x830074312f1c,0x860076302f1d,0x930082302f1e,0xa0008e302f1f,0x9f008c302e1f,0xac0099302f20,0xb0009b2f2f21,0xae00992f2e21,0xba00a42f2e22,0xc500ae2f2e23,0xd000b72f2e24,0xdb00c02f2e25,0xde00c32e2e26,0xe500c92f2e26,0xef00d22f2e27,0xf300d42e2e28,0xf100d22e2d28,0xfd00dc2e2e29,0x10500e22e2d2a,0x10b00e82f2d2a,0x11400ef2f2d2b,0x11d00f72f2d2c,0x11800f12e2d2c,0x12600fe2f2d2d,0x12f01052f2d2e,0x138010c2f2d2f,0x14101122f2d30,0x13f01102f2c30,0x14d011b302c31,0x1550121302c32,0x15e0127302c33,0x162012b312c33,0x16b0131312c34,0x1730136312c35,0x17f0140322c36,0x17d013d322b36,0x1850142322b37,0x1890145332b37,0x191014a332b38,0x195014e342b38,0x19d0153342b39,0x1a9015a352b3a,0x1a70157352a3a,0x1ad015d362b3a,0x1b40162362b3b,0x1b2015e362a3b,0x1b60161372a3b,0x1bd0165372a3c,0x1c10168382a3c,0x1cc016f392a3d,0x1cf01713a2a3d,0x1cd016d3a293d,0x1d701733b293e,0x1db01763c293e,0x1de01783d293e,0x1e8017e3e293f,0x1ec01803f293f,0x1f2018142283f,0x1f5018343283f,0x1f7018544283f,0x1f8018245273f,0x1fa018346273f,0x1f6018347273e]
  | 60 => #[0x1f9018448273e,0x1f9018149263e,0x1f3017f49263d,0x1f501814a263d,0x1f801824b263d,0x1f201804b263c,0x1f401824c263c,0x1f2017d4c253c,0x1f001814d263b,0x1ee017c4d253b,0x1eb017c4e253a,0x1e7017c4f2539,0x1df01754f2438,0x1e3017b502538,0x1db0174502437,0x1d50172502436,0x1d80174512436,0x1d20172512435,0x1cc0170512434,0x1ce0172522434,0x1c80170522433,0x1c6016b522333,0x1c00169522332,0x1ba0167522331,0x1b40165522330,0x1ae016252232f,0x1b2016453232f,0x1ac016253232e,0x1a8016052232e,0x1a4015c53222d,0x19e015953222c,0x19b015752222c,0x198015753222b,0x193015453222a,0x18f015252222a,0x18a014f522229,0x184014c522228,0x17d0146522127,0x1770143522126,0x1710141522125,0x16c013e522124,0x1620137512123,0x15d0134512122,0x1570131512121,0x156012f512021,0x151012c512020,0x147012550201f,0x142012150201e,0x13301174f201c,0x12d01134f201b,0x12801104f201a,0x11d01064e1f19,0x11801034e1f18,0x10e00fa4d1f17,0x10800f74d1f16,0xf900ea4c1f14,0xe900dd4b1f12,0xd800cf4a1e10,0xc800c0491e0e,0xbc00b6481e0d,0xb700b2481e0c,0xab00a6471e0b,0x990096461d09,0x45001c1a1431]
  | 61 => #[0x780040191434,0x7d0043181435,0x8e004e181436,0x8a0048171337,0x990053171338,0xa7005d171339,0xac005f16133a,0xa3005616123a,0xb0005f16123b,0xbd006716123c,0xb4005e16113c,0xc5006d17123c,0xc8006b17113d,0xd4007217113e,0xcb006917103e,0xd2006e18103e,0xe4007919103f,0xe900791b0f3f,0xef007d1c0f3f,0xf3007c1e0e3f,0xf0007b1f0e3e,0xee0076200d3e,0xf40079210d3e,0xf10079220d3d,0xf7007d230d3d,0xed0073240c3c,0xf30077250c3c,0xeb0074250c3b,0xf10077260c3b,0xe8006d260b3b,0xee0071270b3b,0xe6006e270b3a,0xec0071280b3a,0xeb0072290b39,0xf100752a0b39,0xe900722a0b38,0xf000762b0b38,0xe800732b0b37,0xdf00692b0a37,0xe6006c2c0a37,0xde006a2c0a36,0xe5006d2d0a36,0xe4006e2e0a35,0xda00642f0934,0xe3006f2f0a34,0xda0065300933,0xe00068310933,0xda0067310932,0xd30065310931,0xd90068320931,0xd90069330930,0xca005c33082f,0xd1005f34082f,0xca005e34082e,0xd1006135082e,0xcb005f35082d,0xd1006236082d,0xcb006136082c,0xcc006237082b,0xc5006137082a,0xc5005938072a,0xbe0057380729,0xc00059390728,0xba0058390727]
  | 62 => #[0xbb005a3a0726,0xad004d3a0625,0xb500503b0625,0xaf004f3b0624,0xaa004e3b0623,0xb200503c0623,0xac00503c0622,0xa6004f3c0621,0xa900513d0620,0xa300503d061f,0x9c00443d051f,0xa000463e051e,0x9a00453e051d,0x9500453e051c,0x9900463f051b,0x9400463f051a,0x8d00393f041a,0x8800393f0419,0x8300393f0418,0x89003a400417,0x84003a400416,0x7f003a400415,0x7a0039400414,0x750039400413,0x700039400412,0x6d0038410310,0x68003841030f,0x64003841030e,0x60003841030d,0x5b003841020d,0x5b003841030c,0x57003841030b,0x4f003841020a,0x4b0038410209,0x480038410208,0x440038410207,0x3d0005,0x3d0006,0x3c0008,0x3c0009,0x3b000b,0x3a000d,0x39000f,0x380011,0x370013,0x350016,0x2f0020,0x2c0124,0x2a0125,0x2a0126,0x290127,0x280128,0x270129,0x26022a,0x25022b,0x24022c,0x23022d,0x23022e,0x22032e,0x21022f,0x21032f,0x210330,0x200331,0x1f0331]
  | 63 => #[0x1f0332,0x1e0332,0x1e0333,0x1d0433,0x1c0434,0x1b0435,0x1a0436,0x190437,0x180537,0x180538,0x170538,0x170539,0x160539,0x16053a,0x15063a,0x14063b,0x12073c,0x11073d,0x10073e,0x190f33,0x1a0f32,0x1c1030,0x1d102f,0x1f102d,0x20102c,0x21102a,0x21112a,0x231128,0x241127,0x251126,0x261225,0x271124,0x271224,0x281223,0x2a1220,0x2b131f,0x2c131e,0x2e131b,0x2f131a,0x301319,0x321416,0x341414,0x341413,0x351412,0x361410,0x37150f,0x38150d,0x39150c,0x3b1508,0x3e1603,0x490048411805,0x8c008643180c,0x8d008743190c,0x93008c43190d,0xb300a7441911,0xb900ac441912,0xba00ad441a12,0xc000b2441a13,0xc500b5441914,0xc600b6441a14,0xcc00bb441a15,0xd200c0441a16,0xd800c4441a17,0xde00c9441a18]
  | 64 => #[0xe500cd441a19,0xe600cf441b19,0xec00d4441b1a,0xf200d8441b1b,0xf900dc441b1c,0xff00e1441b1d,0x10500e5441b1e,0x10b00e9441b1f,0x11200ed441b20,0x11500f0431c21,0x11b00f4431c22,0x12200f8431c23,0x12800fc431c24,0x12a00fc421c25,0x13000ff421c26,0x1370103421c27,0x1350103411d27,0x13b0107411d28,0x142010b411d29,0x144010b401d2a,0x14b010f401d2b,0x14d010f3f1d2c,0x15401123f1d2d,0x15201123e1e2d,0x15801163e1e2e,0x15f011a3e1e2f,0x15b01163d1e2f,0x162011a3d1e30,0x169011e3d1e31,0x164011a3c1e31,0x16b011e3c1e32,0x167011b3b1e32,0x17101223b1f33,0x17401233a1f34,0x16f0120391f34,0x1770123391f35,0x17a0124381f36,0x17d0124371f37,0x17c0126362037,0x1830129362038,0x17f0126352038,0x186012a352039,0x1820127342039,0x186012833203a,0x18c012d32213b,0x188012a31213b,0x18c012b30213c,0x18801282f213c,0x190012c2f213d,0x18c01292e213d,0x18b012b2d223d,0x18b01292b223e,0x18701262a223e,0x18f012a2a223f,0x18b012729223f,0x187012627233f,0x182012326233f,0x17e012025233f,0x179011e23243f,0x175011a22243f,0x16c011522243e,0x168011121243e,0x16b011621253e,0x167011220253e]
  | 65 => #[0x15d010c20253d,0x15901081f253d,0x15c010c1f263d,0x15201061f263c,0x14f01021f253c,0x14e01021e263c,0x14400fb1e263b,0x13a00f51e263a,0x13500f01d263a,0x12b00e91d2639,0x12e00ed1d2739,0x12400e51d2738,0x11900dd1d2737,0x10e00d51d2736,0x10300cd1d2735,0x10600d11d2835,0xfb00c81d2834,0xf000bf1d2833,0xf600c51e2833,0xeb00bb1e2832,0xdf00b21e2831,0xd200a71e2830,0xdc00b21f2930,0xd000a71f292f,0xc000991f282e,0xc3009c1f292e,0xbe009920292d,0xb0008d20292c,0x9c007c21292a,0x8b006e212929,0x89006d222a28,0x710058232a26,0x54003e242a24,0x240015262b21,0x272b1f,0x282b1e,0x292b1c,0x2a2b1b,0x7b007a442f06,0xf700ef4c3012,0x10800fe4d3014,0x1320123503019,0x14d013a52311c,0x15c014653311e,0x16c0153543120,0x176015b553121,0x17b015f553122,0x18b016b563124,0x19b0178573226,0x1a1017c573227,0x1ab0183583228,0x1b10187583229,0x1b7018b58322a,0x1c0019159322b,0x1c6019559322c,0x1cd019959322d,0x1ce019b59332d,0x1d701a15a332e,0x1dd01a55a332f,0x1e301a85a3330,0x1ea01ac5a3331,0x1f001af5a3332,0x1f701b35a3333,0x1fd01b65a3334]
  | 66 => #[0x20301ba5a3335,0x20501bc5a3435,0x20b01c05a3436,0x21201c35a3437,0x21801c65a3438,0x21601c4593438,0x21d01c7593439,0x22301ca59343a,0x22101c858343a,0x22901cf58353b,0x22701cb58343b,0x22601cd57353b,0x22d01d057353c,0x23201d156353d,0x22f01cf55353d,0x23401d154353e,0x23101cf53353e,0x23301d253363e,0x22e01cd4e363f,0x22b01cb4d363f,0x22901c94c363f,0x22a01cc4c373f,0x22801ca4b373f,0x21b01c349373e,0x21901c148373e,0x20f01bb47373d,0x20c01b946373d,0x20201b245373c,0x20001b044373c,0x20101b344383c,0x1f501a943373b,0x1f701ac43383b,0x1f401aa42383b,0x1ed01a542383a,0x1ea01a341383a,0x1e2019e413839,0x1df019c403839,0x1d80197403838,0x1d401943f3838,0x1c9018c3e3837,0x1c101873e3836,0x1be01843d3836,0x1b6017e3d3835,0x1b3017b3c3835,0x1ab01753c3834,0x1a801743b3934,0x1a0016f3b3933,0x19901693b3932,0x19501653a3932,0x18d015f3a3931,0x18501593a3930,0x1810156393930,0x178014f39392f,0x16c014538392e,0x164013f38392d,0x15b013838392c,0x157013437392c,0x14e012d37392b,0x146012637392a,0x13d011f373929,0x138011a363929,0x1310115363a28,0x128010d363a27,0x127010c363927]
  | 67 => #[0x11f0106363a26,0x11600fe363a25,0x10d00f6363a24,0x10400ef363a23,0xfb00e6363a22,0xf500e0353a22,0xf100de363a21,0xe800d6363a20,0xe100cf353a20,0xde00cd363a1f,0xd400c4363a1e,0xc200b4353a1d,0xca00bb363a1d,0xbf00b2363a1c,0xb500a8363a1b,0xaa009e363a1a,0x9e0093363a19,0x920088363a18,0x86007c363a17,0x780070373b15,0x690062373b14,0x580052373a13,0x590053373b13,0x470041373b12,0x470042383b11,0x30002b383b10,0x40003383b0f,0x393b0d,0x393b0c,0x3b3b07,0x3c3b05,0xa600a4463d0a,0xba00b7473d0c,0xd900d4493d0f,0xeb00e54a3d11,0xf700f04b3d12,0x10200fb4c3d13,0x113010a4d3d15,0x124011a4e3d17,0x12f01234f3d18,0x13a012d503d19,0x14a013b513d1b,0x15e014d533d1d,0x20501d2623e30,0x20f01d8633e31,0x22001e4653e33,0x22901e9663e34,0x21801d85d3d35,0x20f01d25c3d34,0x20c01d05b3d34,0x1fc01c55a3d32,0x1fa01c3593d32,0x1f001bc583d31,0x1e701b6573d30,0x1e001b1573d2f,0x1dd01ae563d2f,0x1d601aa563d2e,0x1d301a7553d2e,0x1cd01a3553d2d,0x1ca01a0543d2d,0x1c3019b543d2c,0x1b90193533d2b,0x1af018c523d2a,0x1a50184513d29]
  | 68 => #[0x19f017f513d28,0x19b017b503d28,0x1950176503d27,0x18a016e4f3d26,0x176015d4d3d24,0x15e01484c3d21,0xa1009c403b10,0xd100c9413b15,0xd900d0413b16,0xe100d7413b17,0xef00e3423b18,0xf600ea423b19,0xfe00f1423b1a,0x10b00fd433b1b,0x1120103433b1c,0x11a010a433b1d,0x1260114443b1e,0x12d011b443b1f,0x1340121443b20,0x1390125453b20,0x140012b453b21,0x1470131453b22,0x14b0135463b22,0x153013b463b23,0x15a0141463b24,0x15d0144473a24,0x165014b473b25,0x16f0152483a26,0x17a015b493a27,0x1810161493a28,0x1880166493a29,0x18b016a4a3a29,0x192016f4a3a2a,0x19601724b3a2a,0x19d01774b3a2b,0x1a7017f4c3a2c,0x1ae01844c3a2d,0x1b101874d3a2d,0x1b8018c4d3a2e,0x1bb018f4e3a2e,0x1c201944e3a2f,0x1cc019b4f3a30,0x1d601a3503a31,0x1e001aa513a32,0x1e701ae513a33,0x1ea01b1523a33,0x1f201b5533934,0x1fa01bc533a35,0x1fc01bc543935,0x20501c2553936,0x20801c4563936,0x20f01c8563937,0x21101ca573937,0x21801ce573938,0x21b01d0583938,0x22101d4583939,0x22401d6593939,0x22d01db5a393a,0x23901e25c393b,0x24201e75d393c,0x24001e45d383c,0x24301e55e383c,0x24c01ea5f383d,0x24e01eb60383d]
  | 69 => #[0x25901f162383e,0x26901f767373f,0x26b01f868373f,0x26501f668373e,0x26301f268363e,0x25d01f068363d,0x25701ee68363c,0x25001ec68363b,0x24a01ea68363a,0x24201e4683539,0x24401e7683639,0x23401dd673537,0x22501d6663535,0x21601cf653533,0x1fd01bf633430,0x1a0017e5a3325,0x165015055331e,0x392f0a,0x382f0c,0x372e0d,0x362e0f,0x352e11,0x352e12,0x342e13,0x342e14,0x332e15,0x332d15,0x2f0026332e16,0x2d0024322d17,0x49003e322d18,0x5d0051322d19,0x5f0052312d1a,0x700062312d1b,0x7f0070312d1c,0x820072302d1d,0x90007e302d1e,0x9d008a302d1f,0x9b0088302c1f,0xa70093302c20,0xaa00952f2c21,0xb600a02f2c22,0xc200aa2f2c23,0xcd00b32f2c24,0xd700bc2f2c25,0xdb00be2e2c26,0xe200c52f2c26,0xec00cd2f2c27,0xef00d02e2c28,0xed00cd2e2b28,0xf700d62e2b29,0x10100dd2e2b2a,0x10700e32f2b2a,0x11000ea2f2b2b,0x11a00f22f2b2c,0x11400ed2e2b2c,0x12300f92f2b2d,0x12c01002f2b2e,0x12a00fd2f2a2e,0x13501072f2b2f,0x13b010a2f2a30,0x1490115302a31,0x151011b302a32,0x15a0121302a33,0x15e0125312a33]
  | 70 => #[0x167012b312a34,0x16f0130312a35,0x16d012d312935,0x1790136322936,0x181013b322937,0x185013f332937,0x18d0144332938,0x1910147342938,0x199014c342939,0x1970148342839,0x1a4015335293a,0x1a2015035283a,0x1a6015336283a,0x1ad015736283b,0x1b1015a37283b,0x1b9015e37283c,0x1bc016038283c,0x1c7016739283d,0x1c5016339273d,0x1c801653a273d,0x1d3016b3b273e,0x1d6016d3c273e,0x1d9016f3d273e,0x1d7016b3d263e,0x1ea017641263f,0x1ed017842263f,0x1f3017845253f,0x1f3017446243f,0x1f5017946253f,0x1f1017947253e,0x1ef017447243e,0x1f2017548243e,0x1f4017749243e,0x1ee017549243d,0x1f101764a243d,0x1f301784b243d,0x1ed01764b243c,0x1ea01714b233c,0x1ed01724c233c,0x1ea01724d233b,0x1e601724e233a,0x1e4016c4e223a,0x1e0016c4f2239,0x1da016a4f2238,0x1dd016c502238,0x1d7016a502237,0x1d10169502236,0x1d10165512136,0x1cb0163512135,0x1c50161512134,0x1c80163522134,0x1c20161522133,0x1bd0160522132,0x1b7015e522131,0x1b50159522031,0x1af0157522030,0x1a9015552202f,0x1ac015753202f,0x1a6015553202e,0x1a3015352202e,0x1a1015353202d,0x19b015153202c,0x198014f52202c,0x194014b531f2b]
  | 71 => #[0x18e0149531f2a,0x18b0146521f2a,0x1850144521f29,0x17f0142521f28,0x17a013f521f27,0x174013d521f26,0x16f013a521f25,0x16d0137521e25,0x1680134521e24,0x15e012f511e23,0x159012c511e22,0x1540129511e21,0x14e0126511e20,0x1450120501e1f,0x13e011a501d1e,0x12f01114f1d1c,0x12a010d4f1d1b,0x125010a4f1d1a,0x11b01034e1d19,0x11600ff4e1d18,0x10c00f74d1d17,0x10b00f64d1c17,0x10600f24d1c16,0xf700e64c1c14,0xe700da4b1c12,0xd700cd4a1c10,0xc700be491b0e,0xbb00b4481b0d,0xb600b0481b0c,0xaa00a5471b0b,0x980095461b09,0x1a1131,0x390012191133,0x550023191134,0x5b0026181135,0x700033181136,0x68002c171037,0x7a0037171038,0x8a0042171039,0x8f004416103a,0x83003a160f3a,0x920043160f3b,0xa0004b160f3c,0x950041160e3c,0xaa0052170f3c,0xab004f170e3d,0xb70056170e3e,0xac004c170d3e,0xb40051180d3e,0xc7005c190d3f,0xcb005b1b0c3f,0xd5005d1e0b3f,0xd3005d1f0b3e,0xcf0056200a3e,0xd5005a210a3e,0xc8004f22093d,0xd4005b220a3d,0xda005e230a3d,0xcf005323093d,0xcd005324093c,0xd4005725093c,0xcc005425093b,0xd3005826093b,0xc6004c26083b]
  | 72 => #[0xcd004f27083b,0xc6004d27083a,0xcd005028083a,0xcc0051290839,0xd300542a0839,0xcb00522a0838,0xd200552b0838,0xcb00532b0837,0xbe00472b0737,0xc5004a2c0737,0xbe00482c0736,0xc5004b2d0736,0xc5004c2e0735,0xb900412f0634,0xb90043300633,0xc10045310633,0xba0044310632,0xb30042310631,0xbb0045320631,0xbc0047330630,0xa8003933052f,0xb0003b34052f,0xaa003a34052e,0xb2003d35052e,0xab003c35052d,0xb3003e36052d,0xad003d36052c,0x9f003036042c,0xa2003237042b,0x9c003137042a,0xa4003338042a,0x9e0032380429,0xa10034390428,0x9c0033390427,0x9f00353a0426,0x8b00273a0325,0x9400283b0325,0x8f00283b0324,0x8a00283b0323,0x9300293c0323,0x8e00293c0322,0x8900293c0321,0x78001b3c0221,0x8e002a3d0320,0x79001c3d021f,0x80001d3e021e,0x7b001c3e021d,0x77001c3e021c,0x7d001d3f021b,0x79001d3f021a,0x66000e3f011a,0x62000e3f0119,0x5e000e3f0118,0x68000e400117,0x64000e400116,0x61000e400115,0x400015,0x5e000e400114,0x5a000e400113,0x380038410010,0x38003841000f,0x38003841000e,0x38003841000d,0x38003841000c]
  | 73 => #[0x38003841000b,0x38003841000a,0x380038410009,0x380038410008,0x380038410007,0x350117,0x350217,0x340218,0x330219,0x33021a,0x32021b,0x31021c,0x31031d,0x30031e,0x30021e,0x2f031f,0x2f0320,0x2e0321,0x2d0322,0x2c0323,0x2c0423,0x2c0424,0x2a0425,0x2a0426,0x290427,0x280428,0x270429,0x26052a,0x25052b,0x24052c,0x23052d,0x23062e,0x22062e,0x21062f,0x210630,0x200631,0x1f0631,0x1f0632,0x1e0632,0x1e0633,0x1d0733,0x1c0734,0x1b0735,0x1a0736,0x1a0836,0x190837,0x180837,0x180838,0x170838,0x170839,0x160839,0x16083a,0x15093a,0x14093b,0x12093c,0x120a3c,0x110a3d,0x4400191a1232,0x45001d1c1330,0x3f00191d132f,0x3000101f132d,0x27000c20132c,0x21132a,0x21142a]
  | 74 => #[0x231428,0x241427,0x251426,0x261425,0x271424,0x271524,0x281523,0x2a1520,0x2b151f,0x2c161e,0x2e161b,0x2f161a,0x301619,0x321716,0x341714,0x341713,0x351712,0x361710,0x37180f,0x38180d,0x39180c,0x3b1808,0x3e1903,0x4a0048411b05,0x8e0088431b0c,0x8e0089431c0c,0x95008e431c0d,0xb500aa441c11,0xbb00af441c12,0xc100b4441c13,0xc800b9441c14,0xc900bb441d14,0xcf00c0441d15,0xd500c4441d16,0xdb00c9441d17,0xe200ce441d18,0xe800d3441d19,0xee00d8441d1a,0xf500dc441d1b,0xfc00e3441e1c,0x10300e7441e1d,0x10900ec441e1e,0x11000f0441e1f,0x11600f5441e20,0x11800f5431e21,0x11e00f9431e22,0x12500fd431e23,0x1260100431f23,0x12d0104431f24,0x12f0105421f25,0x1360109421f26,0x13c010d421f27,0x1380109411f27,0x13f010d411f28,0x1460111411f29,0x1470115412029,0x14a011540202a,0x151011940202b,0x153011a3f202c,0x15a011d3f202d,0x156011a3e202d,0x15d011e3e202e,0x16401223e202f,0x16101223d212f]
  | 75 => #[0x16801263d2130,0x16f012a3d2131,0x16b01263c2131,0x172012a3c2132,0x16e01273b2132,0x175012b3b2133,0x178012b3a2134,0x177012c392234,0x17e0130392235,0x1810131382236,0x1850132372237,0x181012e362237,0x1880132362238,0x1870134352338,0x18e0138352339,0x18a0135342339,0x18e013633233a,0x192013732233b,0x18e013431233b,0x195013930243c,0x19101362f243c,0x19501372e243d,0x19101342d243d,0x19501362c243e,0x19401372b253e,0x19101322b243e,0x19001342a253e,0x191013228253f,0x18d012f27253f,0x183012a24263f,0x17f012623263f,0x17e012722273f,0x171011e21273e,0x16d011a20273e,0x163011420273d,0x16201141f283d,0x158010e1f283c,0x154010a1e283c,0x14a01031e283b,0x14d01071e293b,0x14000fc1e283a,0x13e00fc1d293a,0x13400f41d2939,0x12a00ed1d2938,0x11f00e51d2937,0x11400dd1d2936,0x11700e01d2a36,0x10c00d81d2a35,0x10100cf1d2a34,0xf600c61d2a33,0xfc00cb1e2a33,0xf000c21e2a32,0xe700bc1e2b31,0xd800ae1e2a30,0xdb00b21e2b30,0xe200b81f2b30,0xd600ae1f2b2f,0xc900a31f2b2e,0xc3009f202b2d,0xb60093202b2c,0xa50086212c2a,0x950078212c29,0x8f0074222c28,0x78005f232c26]
  | 76 => #[0x5c0046242c24,0x320022262d21,0x272d1f,0x282d1e,0x292d1c,0x2a2d1b,0x7b007a443106,0xf800f04c3212,0x10900ff4d3214,0x1340125503219,0x14e013c52331c,0x15e014953331e,0x16e0155543320,0x177015d553321,0x17d0162553322,0x18d016e563324,0x19c0179573326,0x1a2017d573327,0x1a3017f573427,0x1ad0186583428,0x1b3018a583429,0x1b9018e58342a,0x1c2019559342b,0x1c9019959342c,0x1cf019d59342d,0x1d801a35a342e,0x1de01a75a342f,0x1e601ad5a3530,0x1e501ab5a3430,0x1ec01b15a3531,0x1f301b45a3532,0x1f901b85a3533,0x20001bc5a3534,0x20601bf5a3535,0x20d01c25a3536,0x21301c65a3537,0x21501c85a3637,0x21b01cc5a3638,0x21a01c95a3538,0x21901ca593638,0x22001cd593639,0x22601d059363a,0x22401cf58363a,0x22a01d258363b,0x22801d057363b,0x22f01d357363c,0x23301d456363d,0x23501d856373d,0x23201d655373d,0x23701d754373e,0x23401d553373e,0x23701d551373f,0x23401d350373f,0x23201d24f373f,0x22f01d14d383f,0x22c01cf4c383f,0x22a01cd4b383f,0x21d01c649383e,0x21b01c448383e,0x21101bd47383d,0x20e01bb46383d,0x21001be46393d,0x20601b845393c,0x20301b544393c]
  | 77 => #[0x1f901af43393b,0x1f601ac42393b,0x1ee01a842393a,0x1eb01a541393a,0x1e401a1413939,0x1e1019e403939,0x1d90199403938,0x1d601963f3938,0x1cb018e3e3937,0x1c301893e3936,0x1c101883d3a36,0x1b801803d3935,0x1b5017f3c3a35,0x1ae017a3c3a34,0x1aa01763b3a34,0x1a201713b3a33,0x19a016b3b3a32,0x19601673a3a32,0x18e01613a3a31,0x186015b3a3a30,0x1820157393a30,0x17a0151393a2f,0x16d0147383a2e,0x1650140383a2d,0x15d013a383a2c,0x1580136373a2c,0x150012f373a2b,0x1470128373a2a,0x13f0121373a29,0x13a011c363a29,0x1320116363b28,0x129010f363b27,0x1200107363b26,0x1170100363b25,0x10e00f8363b24,0x10500f0363b23,0xfc00e8363b22,0xf600e2353b22,0xf200df363b21,0xe900d7363b20,0xe200d1353b20,0xdf00ce363b1f,0xd500c5363b1e,0xc300b5353b1d,0xcb00bc363b1d,0xc000b3363b1c,0xb600a9363b1b,0xab009f363b1a,0x9f0094363b19,0x930089363b18,0x87007d363b17,0x790071373c15,0x6a0063373c14,0x5a0054373c13,0x480042373c12,0x480043383c11,0x31002d383c10,0xa0007383c0f,0x393c0d,0x393c0c,0x3b3c07,0x3c3c05]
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
  k < 4990 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4960 : ∀ i : Fin 30, validPacked (4960+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4990) : validPacked i := by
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
  have hh := validCert_4960 ⟨i-4960,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,768,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150015001400140013001200110010000f000f000e000d000c000c000b,0x240023002200210020001f001f001e001d001c001b001b001a001900180017,0x310030002f002e002d002c002c002c002b002a002900280027002600260025,0x3d003d003c003c003b003a0039003800370036003500340033003300330032,0x4500440044004400430043004300420042004100400040003f003e003e003e,0x4e004d004d004d004c004b004b004b004a0049004900490048004700460046,0x55005400520053005300520051005100500050005000500050004f004e004e,0x56005600560056005600560056005600560055005500550055005500540055,0x5a005900580058005800580058005700570057005700570057005700570057,0x60005f005f005e005d005d005d005d005c005b005b005b005a005a005a005a,0x68006800670066006500650065006400630063006300620062006100610060,0x72007200720071007100700070006f006e006e006d006c006b006a006a0069,0x7e007d007d007c007b007a0079007800770076007600750075007400730073,0x8b008b008a0089008800870086008500840083008200810080007f007f007e,0x97009600960095009400930093009200910090008f008e008e008d008d008c,0xa200a200a100a100a0009f009e009d009c009c009b009a009a009900990098,0xae00ae00ad00ac00ac00ab00ab00aa00a900a800a800a700a600a500a400a3,0xb900b800b700b700b600b500b500b400b300b200b200b200b100b000b000af,0xc400c300c200c100c100c000bf00bf00be00bd00bd00bc00bb00ba00ba00b9,0xd100d000cf00cf00ce00cd00cd00cc00cc00cb00ca00c900c800c700c600c5,0xdb00da00da00d900d800d700d700d600d500d500d400d400d300d200d200d1,0xe500e500e400e400e300e300e200e200e100e100e000df00de00dd00dc00dc,0xef00ef00ee00ee00ed00ec00ec00eb00eb00ea00e900e900e800e700e700e6,0xf900f900f800f800f700f600f600f500f400f300f200f200f200f100f100f0,0x101010000ff00ff00fe00fd00fd00fd00fc00fc00fb00fb00fb00fa00fa00fa,0x107010701060106010601050105010501040104010401040103010201020101,0x10a010b010a010a010901090109010901090108010801080108010801070107,0x10f010f010e010e010d010d010d010d010d010d010d010d010c010c010b010a,0x11501150113011401140113011201120111011101100110011001100110010f,0x11c011c011c011b011b011a0119011901180118011801170116011601160115,0x1280127012701260125012401240123012201210120011f011e011e011d011d,0x13501340133013201310130012f012e012d012c012c012b012a012a012a0129,0x13f013e013d013c013c013b013b013a01390139013801380137013601360135,0x14c014c014b014b014a01490148014701460146014501440143014201410140,0x15a01590158015701570156015501540153015201510150014f014e014e014d,0x167016601650164016401630162016201610160015f015e015d015c015c015b,0x1730172017101700170016f016e016e016d016c016c016b016a016901690168,0x17f017e017d017d017c017b017b017a017a0179017801770176017501750174,0x18a018a01890189018801870187018601860185018401830182018101810180,0x19401930193019201920191019101900190018f018f018e018e018d018c018b,0x19d019d019c019c019b019a019a019901990198019801970197019601950195,0x1a601a601a501a501a501a401a401a301a201a201a201a101a0019f019e019e,0x1ad01ad01ad01ad01ac01ac01ac01ab01aa01aa01a901a901a801a801a701a6,0x1b701b601b501b501b401b401b401b301b301b201b101b101b101b001af01ae,0x1bf01be01bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01b901b901b801b7,0x1c601c601c501c401c401c401c301c301c201c101c101c101c001c001c001bf,0x1cf01ce01ce01cd01cd01cc01cb01ca01ca01ca01c901c801c801c701c701c7,0x1d801d701d601d601d501d501d401d301d301d301d201d201d101d001d001d0,0x1df01df01df01de01dd01dd01dd01dc01dc01db01da01da01d901d901d901d8,0x1e901e901e801e801e701e701e601e601e501e501e401e301e201e101e001e0,0x1f401f401f301f301f201f101f101f001f001ef01ef01ee01ed01ec01eb01ea,0x2010201020001ff01fe01fd01fc01fb01fa01fa01f901f801f701f601f601f5,0x20d020c020c020b020a020a0209020802080207020602050204020302030202,0x21d021c021b021a0219021802170216021502140213021202110210020f020e,0x22b022a022a0229022802270226022502240223022202210220021f021f021e,0x2370236023602350234023302330232023202310230022f022e022d022d022c,0x245024402430242024102400240023f023e023d023d023c023b023a02390238,0x25402530252025102500250024f024e024d024c024b024a0249024802470246,0x25f025e025d025d025c025b025b025a025a0259025802570256025502550254,0x26c026b026b026a026902680267026702660265026502640263026202610260,0x272027202720272027102710271027002700270026f026e026e026d026d026d,0x278027802770277027702760276027602760276027402750274027402730272,0x27e027d027d027d027d027d027b027c027c027b027a027a027a027902790279,0x284028402830282028202820281028102810280028002800280027f027e027e,0x28e028d028c028c028b028b028a028902890288028702860285028502850284,0x2980298029702960296029502950295029402930292029202910290028f028e,0x2a202a202a102a0029f029f029f029e029e029d029c029c029b029b029a0299,0x2ad02ac02ab02aa02aa02a902a902a802a702a602a602a502a502a402a302a3,0x2b902b802b802b702b602b602b502b402b302b202b102b102b002af02af02ae,0x2c602c602c502c402c302c202c102c002bf02bf02bf02be02bd02bc02bb02ba,0x2d202d102d102d002cf02cf02ce02cd02cd02cc02cb02ca02c902c802c802c7,0x2de02dd02dd02dc02db02db02da02d902d802d802d702d702d602d502d402d3,0x2e902e802e702e602e502e402e402e302e302e202e102e102e002e002e002df,0x2f502f402f402f302f202f102f002ef02ef02ee02ed02ed02ec02eb02eb02ea,0x30303020301030002ff02ff02fe02fd02fc02fb02fb02fa02f902f802f702f6,0x30e030d030d030c030b030a030a030903090308030803070306030503040304,0x31703170316031603150315031403140313031303120312031103110310030f,0x320031f031e031e031d031d031d031c031c031b031b031a0319031803180318,0x32a032a032a0329032903280327032703260325032503240323032203220321,0x333033303320331033103300330032f032f032f032e032d032d032c032c032b,0x337033603360336033603360336033603350335033403340334033403340334,0x338033803380338033803380337033703370337033703370337033703360337,0x33e033d033c033c033c033b033b033a033a033a033903390339033903390338,0x34503440344034403430343034203420341034003400340033f033f033e033e,0x3500350034f034e034d034c034c034b034a034a034903480348034703460345,0x35b035a035a0359035903580357035603560355035403530353035203510351,0x36b036a0369036803670366036503640363036203610360035f035e035d035c,0x378037703760375037403740373037203710370036f036e036d036d036c036c,0x3860385038403830382038203810380037f037e037d037c037b037b037a0379,0x3930392039203910390038f038e038d038c038b038a03890389038803880387,0x39f039e039d039c039b039a039a039903980398039803970396039503940394,0x3ac03ab03ab03aa03a903a803a703a603a503a403a303a203a203a103a003a0,0x3b703b603b503b403b403b303b203b203b103b003b003af03ae03ae03ad03ad,0x3c103c003c003bf03be03be03bd03bd03bc03bb03bb03ba03ba03b903b803b8,0x3cc03cb03ca03ca03c903c803c803c803c703c603c503c403c403c303c303c2,0x3d503d503d403d403d303d203d103d003d003cf03cf03cf03ce03cd03cd03cd,0x3dd03dc03dc03db03db03da03da03da03d903d903d803d703d703d603d603d6,0x3e803e703e603e503e503e403e303e303e203e203e103e003e003df03de03de,0x3ee03ee03ee03ee03ed03ed03ec03ec03eb03eb03eb03eb03ea03ea03e903e9,0x3f503f403f403f403f303f303f303f303f203f203f103f003f003ef03ef03ef,0x3fa03fa03f903f803f803f803f803f703f703f703f703f603f603f603f503f5,0x3ff03ff03ff03fe03fe03fd03fc03fc03fb03fb03fb03fb03fa03fa03fa03fa,0x405040504050404040404040404040304030402040104010400040004000400,0x40d040d040c040b040a040a040a040904090408040804070407040704060406,0x419041904180417041604150414041404130412041104110410040f040e040e,0x4260425042504240423042204210420041f041e041e041d041c041b041b041a,0x43404330433043204310430042f042e042d042c042b042a0429042904280427,0x44104400440043f043e043d043d043c043b043a043904380437043604360435,0x44f044e044d044c044b044b044a044904480447044704460445044404430442,0x45d045c045b045a045904580458045704560455045504540453045204510450,0x46b046a046904680468046704660465046404630462046104600460045f045e,0x478047704760475047404730473047204710470046f046e046e046d046d046c,0x4840483048204810480047f047f047e047e047d047c047c047b047a04790479,0x48c048c048b048b048b048a048a048904890488048804870487048604850484,0x49404940493049204910490049004900490048f048f048e048e048d048d048d,0x49b049a049a0499049904980498049804970496049604960496049504950495,0x4a104a004a004a004a0049f049f049e049e049d049d049d049d049b049c049b,0x4a604a504a504a504a404a404a404a404a304a304a304a204a204a204a104a1,0x4ae04ae04ae04ae04ad04ad04ac04ab04ab04a904aa04a904a804a704a704a6,0x4b604b604b604b504b504b304b404b304b204b104b104b104b004b004af04af,0x4c104c004bf04be04bd04bc04bc04bc04bb04bb04ba04b904b904b804b804b7,0x4cb04cb04ca04c904c804c804c704c604c604c504c404c404c304c204c204c1,0x4d504d404d404d404d304d204d204d104d004cf04cf04cf04ce04cd04cc04cc,0x4e004df04df04de04dd04dc04db04da04d904d904d904d804d704d704d604d6,0x4ec04eb04ea04e904e804e804e704e704e604e504e504e404e304e304e204e1,0x4f904f804f704f604f504f404f404f304f204f204f104f004ef04ee04ee04ed,0x5030502050205010500050004ff04fe04fd04fd04fc04fb04fb04fa04f9]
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

def localPhase1 : Phase := ⟨439,36,832,32⟩
def refs1 : Array ℕ := #[0x50d050c050b050b050a050905090508050705060506050500b000b0050400b2,0x51805170517051605160515051405140513051205110510050f050e050e050d,0x5240523052205210520051f051f051e051d051d051c051c051b051a051a0519,0x52f052f052e052e052d052c052c052b052a0529052905280528052705260525,0x539053805370537053605360536053505350534053405330532053105310530,0x541054005400540053f053f053f053e053e053d053d053d053c053b053b053a,0x549054805480548054805470547054705460545054505450544054305420542,0x5510551054f054f054f054f0550054f054e054d054d054c054c054b054b054a,0x554055405540553055405540553055305530552055205520552055105520552,0x556055605550555055505550555055505550554055405540554055405540554,0x55b055a055a0559055905580558055805580557055705570557055605560556,0x563056305620561056105600560055f055e055e055e055d055d055d055c055b,0x56d056c056c056b056b056a056a056905680568056705660566056505650564,0x57705760575057405740573057305720572057105710570056f056f056e056e,0x5840583058205810580057f057e057d057d057c057b057a057a057905790578,0x590058f058f058e058d058c058c058b058a0589058905880587058605860585,0x59c059c059b059a059905980598059705960596059505940594059305920591,0x5a805a805a705a605a505a405a405a305a205a105a105a0059f059f059e059d,0x5b200b805b105b105b005af05af05ae05ad05ac05ac05ac05ab05aa05aa05a9,0xc400c200c200c100c100c000bf00bf00be00bd00bd05b405b300ba00ba05b2,0x5bd05bc05bb05bb05ba05b905b805b705b705b600c900c900c805b505b500c5,0x5c600da05c505c405c405c305c305c205c105c105c005c005bf05be05be05bd,0xe500e500e400e405c800e300e200e200e100e100e000df00de00dc00dc05c7,0x5cc00ef05cb05cb05cb05ca05ca00eb00eb00e900e900e905c900e700e700e6,0xf900f900f900f800f700f600f600f500f400f300f300f200f200f100f105cd,0x1010100010100ff00fe00fd00fd00fd05ce00fc00fc00fb00fb00fa00fa00fa,0x107010701070106010605d005d00105010501040104010401040102010205cf,0x10c010b010b010b010b010b010a010901090109010901090108010801080108,0x10f010f010f010f05d105d105d105d105d1010d010d010d010c010c010c010c,0x5d505d505d405d405d405d405d305d305d305d305d20110011005d20110010f,0x5db05da05da05d905d905d9011905d805d705d705d70116011605d605d605d5,0x12705e305e205e1012405e005e00122012205df05df05de05dd05dd05dc05dc,0x5ee05ed05ed05ec05eb05ea05ea05e905e805e705e705e605e505e505e505e4,0x5fb05fa05f905f805f705f605f505f405f305f305f205f1013705f005ef05ee,0x60806070606060506040603060306020601060005ff05fe05fe05fd05fd05fc,0x6130613061206110610060f0155060e060d01520152060c060b060a060a0609,0x620061f061e061d061d061c01630163061b061a061906180617061606150614,0x62c062b062b062a062a06290628062806270626062506240623062206220621,0x63906380637063606350634063306320632063106300630062f062e062e062d,0x645064506440643064206410640063f063f063e063d063c063b063a063a0639,0x650064f064f064e064e064d064c064b064b064a064a06490649064806470646,0x658065806570657065706560655065406540653065306520652065106510651,0x65f065f065e065e065e065d065c065c065b065b065b065a065a065906590659,0x66706670667066706660666066606650664066306620662066106610660065f,0x66f066e066e066e066e066d066d066c066c066b066a066a066a066906690668,0x67706760676067606750675067506740674067306730672067006710670066f,0x67e067e067d067c067c067c067b067b067a0679067906790678067806770677,0x688068706870686068506840683068206820682068106800680067f067f067f,0x692069106900690068f068f068f068e068d068c068b068b068a068906890689,0x69b069b069b069a069906980698069706970696069506950694069306930692,0x6a306a306a206a206a106a106a006a0069f069f069e069e069d069d069c069c,0x6ad06ad06ac06ac06ab06aa06a906a806a806a706a706a606a506a506a506a4,0x6b906b906b806b706b606b506b506b406b306b306b206b106b006af06af06ae,0x6c606c506c406c306c206c206c106c006c006bf06bf06be06bd06bc06bb06ba,0x6d306d206d206d106d006cf06ce06cd06cd06cc06cb06ca06c906c806c806c7,0x6e106e006e006df06de06dd06dc06db06da06d906d806d706d606d506d506d4,0x6ef06ee06ee06ed06ec06eb06ea06e906e906e806e706e606e506e406e306e2,0x6fc06fb06fb06fa06f906f806f806f706f606f506f406f306f206f106f106f0,0x70b070a0709070807070707070607050704070307020701070006ff06fe06fd,0x716071507140714071307120712071107110710070f070e070d070c070c070b,0x722072107200720071f071f071e071d071d071c071c071b071a071907180717,0x728072807280728072707270726072507240724072407230723072207220722,0x72d072d072c072c072c072b072b072b072b072b072a07290729072a07290728,0x73107310731073007300730072f072f072e072e072e072e072e072d072d072d,0x738073807370736073507350735073407340734073407320732073307320731,0x7410740073f073f073f073e073d073d073c073c073b073a073a073907390739,0x74d074c074b074a074907480748074807470746074607450744074307420742,0x756075607550754075307520752075107510750074f074f074e074e074e074d,0x7610760075f075e075e075d075d075c075b075a075a07590759075807570757,0x76d076c076c076b076a076a0769076807670766076507650764076307630762,0x77a0779077907780777077607750774077307730773077207710770076f076e,0x787078607850784078307830782078107810780077f077e077d077c077c077b,0x792079107910790078f078f078e078d078c078c078b078b078a078907890788,0x79f079e079e079d079c079b079b079a07990798079707960794079507940793,0x7ac07ab07aa07a907a807a707a707a607a507a407a307a307a207a107a107a0,0x7b7030107b607b507b407b402fd07b307b207b107b107b007af07af07ae07ad,0x7c407c307c207c107c007bf07be07bd07bd07bc07bc07bb030507ba07b907b8,0x7d307d207d107d007cf07ce07cd07cc07cb07ca07c907c807c707c607c507c5,0x7df07de07de07dd07dc07db07da07d907d907d807d807d807d707d607d507d4,0x7ea07e907e807e707e707e707e607e607e607e507e407e307e207e207e107e0,0x7f207f207f207f107f107f007ef07ee07ee07ee07ed07ec07ec07eb07eb07ea,0x7f807f807f707f707f707f707f707f707f607f607f507f507f507f507f407f3,0x7f907f907f907f907f907f907f807f907f907f807f807f807f807f807f807f8,0x7ff07fe07fd07fd07fd07fc07fc07fb07fb07fb07fb07fb07fb07fb07fa07f9,0x806080508050805080408040804080408030802080108010800080007ff07ff,0x80f080f080e080d080c080b080b080a08090809080908080808080808070806,0x81b081b081a0819081808170817081608160815081408130812081108100810,0x82708260825082408240823082308220822082108210820081f081e081d081c,0x835083408340833083208310830082f082f082e082d082c082b082a08290828,0x84208410840083f083e083e083d083c083b083a083a08390838083708360835,0x84f084e084e084d084c084b084a084908480847084608450845084408440843,0x85b085a08590858085708560856085508540854085408530852085108500850,0x8680867086708660865086408630862086108610860085f085e085d085c085c,0x8750874087308720872087108700870086f086e086d086c086b086a08690869,0x880087f087e087d087c087c087b087b087a0879087908780878087708760876,0x88a088908890889088808870886088608850884088308820882088108810880,0x893089308920892089208910890088f088f088e088e088e088d088c088b088b,0x89e089d089d089d089c089b089a089908980897089608960896089508950894,0x8a608a508a508a508a408a408a308a208a208a108a008a0089f089f089e089e,0x8b008af08ae08ae08ad08ac08ac08ab08ab08ab08aa08aa08a908a808a708a6,0x8b608b608b508b508b508b408b308b308b308b208b208b208b108b108b008b0,0x8be08bd08bd08bc08bc08ba08bb08ba08ba08b908b908b808b808b708b708b6,0x8c508c508c508c308c408c308c308c308c208c208c108c008bf08be08be08be,0x8cc08cc08cb08ca08ca08ca08ca08c908c908c808c808c808c708c708c608c6,0x8d508d508d408d308d208d108d108d008d008cf08cf08ce08ce08ce08cd08cd,0x8df08df08df08de08dd08dd08dc08db08da08da08d908d808d708d708d608d6,0x8eb08ea08ea08e908e808e808e708e608e508e408e408e308e208e108e108e0,0x8f808f708f708f608f508f408f308f208f108f008ef08ee08ed08ed08ec08eb,0x905090409040903090209010901090008ff08fe08fd08fc08fb08fa08fa08f9,0x91409130912091109100910090f090e090d090c090b090a0909090809070906,0x9210920091f091f091e091d091d091c091b091a091909180917091609150915,0x92f092e092e092d092c092b092a092a09290928092709260925092409230922,0x93c093b093b093a093909380938093709360935093409330932093109310930,0x94609450945094409440943094309420942094109400940093f093e093d093d,0x94f094f094e094e094e094d094d094c094c094b094a09490949094809480947,0x957095709560955095509540953095309530952095209510951095009500950,0x95e095c095d095c095c095b095b095a095a0959095909590959095809580958,0x96309620962096109610961096109600960096009600960095f095e095e095e,0x969096909680968096809670967096709670966096609660965096509640963,0x96f096e096e096e096e096d096d096c096c096c096b096b096b096a096a096a,0x97a09790978097709760975097509740973097209720972097209710970096f,0x9840984098309820981098109800980097f097e097e097d097c097c097b097a,0x98f098f098e098d098c098b098b098a098a0989098809880987098609860985,0x999099809980997099609950995099409940993099309930992099109900990,0x9a309a209a209a109a109a009a0099f099e099e099e099d099c099c099b099a,0x9ad09ac09ac09ab09aa09aa09a909a909a809a709a709a609a509a509a409a4,0x9b909b809b809b709b609b509b509b409b309b309b209b109b109b009af09ae,0xb209c409c309c309c209c109c109c009bf09be09be09bd09bc09bc09bb09ba]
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

def localPhase2 : Phase := ⟨439,36,864,32⟩
def refs2 : Array ℕ := #[0x9c7050c050b09c609c5050905090508050705060506050500b000b000b100b2,0x9d209d109d109d009d009cf09ce09ce09cd09cc09cb09ca09c909c8050e09c7,0x52409da05210521052009d909d909d809d709d709d609d609d509d409d409d3,0x52f052f052e052e052d052c052c052b052a0529052905280528052705270525,0x9db053805370537053605360536053505350534053405330532053105310530,0x9e209e109e109e109e009e0053f09df09df053d053d09de09dd053b053b09dc,0x54909e909e909e909e909e809e809e809e709e609e609e609e509e409e309e3,0x5510551054f054f054f054f054f054f054e054c054c054c054c054a054a054a,0x554055405540553055405540553055305530552055205520552055105520552,0x556055605550555055505550555055505550554055405540554055405540554,0x55b055a055a0559055905580558055805580557055705570557055605560556,0x563056305620561056105600560055f055e055e055e055d055d055d055c055b,0x56d09ec09ec056b056b09eb09eb0569056809ea056705660566056505650564,0x9f609f509f409f309f309f209f209f109f109f009f009ef09ee09ee09ed056e,0x9fb058305820582057f057f057e09fa09fa057c057c09f909f909f809f809f7,0x590058f058f058e058d058c058c058b058a05890589058805870586058609fc,0x59c09fd059b059a059905980598059705960596059505940594059305920591,0xae00ae00ad00ac09ff09fe09fe00aa00a900a800a805a0059f00a500a4059d,0xb900b800b700b700b600b500b500b400b300b200b200b200b100b000b000af,0xc400c300c200c100c100c000bf00bf00be00bd00bd00bc00bb00ba00ba00b9,0xd100d000cf00cf00ce00cd0a0100cc00cc00cb00ca00ca0a0000c600c600c5,0xdb0a0200da00d900d900d700d700d600d500d500d400d400d300d200d200d1,0xa0c0a0c0a0b0a0b0a0a0a090a080a080a070a070a060a050a040a030a0300dc,0xef0a1200ee00ee00ee00ec00ec0a110a110a100a100a100a0f0a0e0a0e0a0d,0xa1b0a1b0a1b0a1a0a190a180a180a170a160a150a150a140a140a130a1300f1,0xa240a240a240a230a220a210a200a200a1f0a1e0a1e0a1d0a1d0a1c0a1c0a1c,0xa2a0a2a0a2a0a290a290a280a280a270a270a260a260a260a260a250a250a25,0xa300a2f0a2f0a2f0a2f0a2f0a2f0a2e0a2e0a2e0a2e0a2d0a2b0a2c0a2b0a2b,0xa340a340a340a340a330a330a320a320a320a310a310a310a300a300a300a30,0xa390a380a370a370a370a370a360a360a360a360a350a350a350a350a350a34,0xa410a400a400a3f0a3f0a3f0a3e0a3d0a3c0a3c0a3c0a3b0a3b0a3a0a3a0a39,0xa4c0a4c0a4b0a4a0a490a480a480a470a470a460a460a450a440a430a420a42,0xa580a570a570a560a550a540a540a530a520a510a500a4f0a4e0a4e0a4e0a4d,0xa650a640a630a620a610a600a5f0a5e0a5d0a5d0a5c0a5b0a5a0a590a590a58,0xa730a720a710a700a6f0a6e0a6d0a6c0a6b0a6a0a690a680a680a670a670a66,0xa800a800a7f0a7e0a7d0a7c0a7b0a7a0a790a780a780a770a760a750a750a74,0xa8e0a8d0a8c0a8b0a8b0a8a0a890a890a880a870a860a850a840a830a820a81,0xa9a0a990a990a980a980a970a960a960a950a940a930a920a910a900a900a8f,0xaa70aa60aa50aa40aa30aa20aa10aa00aa00a9f0a9e0a9e0a9d0a9c0a9c0a9b,0xab20ab20ab10ab10ab00aaf0aae0aad0aad0aac0aab0aaa0aa90aa80aa80aa7,0xabd0abc0abc0abb0abb0aba0ab90ab80ab80ab70ab70ab60ab60ab50ab40ab3,0xac50ac50ac40ac40ac40ac30ac30ac20ac20ac10ac00abf0abf0abe0abe0abe,0xacc0acc0acb0acb0acb0aca0aca0aca0ac90ac90ac80ac70ac70ac60ac60ac6,0xad50ad50ad50ad50ad40ad40ad40ad30ad20ad20ad10ad00acf0ace0acd0acc,0xadf0ade0add0add0add0adc0adc0adb0adb0ada0ad90ad90ad90ad80ad70ad6,0xae70ae60ae60ae50ae30ae40ae30ae20ae20ae10ae10ae10ae00ae00ae00adf,0xaef0aef0aef0aee0aee0aee0aed0aec0aeb0aea0ae90ae90ae80ae80ae70ae7,0xaf70af60af60af60af50af40af40af30af30af30af20af10af10af00af00af0,0xb010b000aff0aff0afe0afe0afe0afd0afc0afc0afb0afb0afa0af90af80af8,0xb0a0b0a0b0a0b090b080b070b060b050b050b040b040b040b030b020b020b01,0xb120b120b110b110b100b100b0f0b0f0b0e0b0e0b0d0b0d0b0c0b0c0b0b0b0b,0xb1c0b1c0b1b0b1b0b1a0b190b190b180b180b170b170b160b150b150b140b13,0xb290b290b280b270b260b250b240b230b220b220b210b200b1f0b1e0b1e0b1d,0xb350b340b340b330b320b320b310b300b300b2f0b2e0b2d0b2c0b2b0b2b0b2a,0xb430b420b420b410b400b3f0b3e0b3d0b3d0b3c0b3b0b3a0b390b380b370b36,0xb510b500b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b460b450b450b44,0xb5f0b5e0b5d0b5c0b5b0b5a0b5a0b590b590b580b570b560b550b540b530b52,0xb6c0b6b0b6b0b6a0b690b680b680b670b660b650b640b630b620b610b610b60,0xb7b0b7a0b790b780b770b770b760b750b740b730b720b710b700b6f0b6e0b6d,0xb870b860b850b850b840b830b820b810b810b800b7f0b7e0b7d0b7c0b7c0b7b,0xb930b920b910b910b900b900b8f0b8e0b8e0b8d0b8d0b8c0b8b0b8a0b890b88,0xb990b990b990b990b980b980b970b960b950b950b950b940b940b930b930b93,0xb9e0b9e0b9d0b9d0b9d0b9c0b9c0b9c0b9c0b9c0b9b0b9a0b9a0b9b0b9a0b99,0xba20ba20ba20ba10ba10ba10ba00ba00b9f0b9f0b9f0b9f0b9f0b9e0b9e0b9e,0xba90ba90ba80ba70ba60ba60ba60ba50ba50ba50ba50ba40ba40ba40ba30ba2,0xbb40bb30bb20bb20bb20bb10bb00baf0bae0bad0bac0bab0bab0baa0baa0baa,0xbc00bbf0bbe0bbd0bbc0bbb0bbb0bbb0bba0bb90bb90bb80bb70bb60bb50bb5,0xbc90bc90bc80bc70bc60bc50bc50bc40bc40bc30bc20bc20bc10bc10bc10bc0,0xbd40bd30bd30bd20bd20bd10bd00bcf0bce0bcd0bcd0bcc0bcc0bcb0bca0bca,0xbe10be00bdf0bde0bdd0bdd0bdc0bdb0bda0bd90bd80bd80bd70bd60bd60bd5,0xbed0bec0bec0beb0bea0be90be80be70be60be60be60be50be40be30be30be2,0xbfa0bf90bf90bf80bf70bf70bf60bf50bf50bf40bf30bf20bf10bf00bef0bee,0xc050c040c040c030c020c020c010c000bff0bff0bfe0bfe0bfd0bfc0bfc0bfb,0x79f079e079e079d079c079b079b079a07990798079707970795079507950c06,0xc0802f407aa0c0702f207a707a707a607a507a407a307a307a207a107a107a0,0xc150c140c130c120c110c110c100c0f0c0e0c0d0c0c0c0b0c0a0c0a02f60c09,0xc220c210c200c200c1f0c1e0c1d0c1c0c1c0c1b0c1b0c1a0c190c180c170c16,0xc300c300c2f0c2e0c2d0c2c0c2b0c2a0c290c280c270c260c250c240c230c23,0xc3b0c3a0c3a0c390c380c370c360c350c350c340c340c340c330c320c310c31,0xc450c440c430c420c420c420c410c410c410c400c400c3f0c3e0c3e0c3d0c3c,0xc4e0c4e0c4e0c4d0c4d0c4c0c4b0c4a0c4a0c490c480c470c470c460c460c45,0xc530c530c520c520c520c520c520c5207fb07fb0c510c510c510c510c500c4f,0xc540c540c540c540c540c540c540c540c540c540c530c530c530c530c530c53,0xc5a0c580c590c580c580c570c570c560c560c560c560c560c560c560c550c54,0xc610c600c600c600c5f0c5f0c5f0c5f0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c5a,0xc680c680b8d0c670c660b900b900c650c640c640c640c630c630c630c620c61,0xc6e0c6e0b7f0c6d0b810c6c0c6c0c6b0c6b0c6a0b860c690b880b890b8b0b8b,0xc7a0c790c780c770c770c760c760c750c750c740c740c730c720c710c700c6f,0xc870c860c860c850c840c830c820c810c810c800c800c7f0c7e0c7d0c7c0c7b,0xc940c930c920c910c900c900c8f0c8e0c8d0c8c0c8c0c8b0c8a0c890c880c87,0xca10ca00ca00c9f0c9e0c9d0c9c0c9b0c9a0c990c980c970c970c960c960c95,0xcaa0ca90ca80ca70b3e0b400b400b410ca60ca60b420ca50ca40ca30ca20ca2,0xcb70cb60cb60cb50cb40cb30cb20cb10cb00cb00caf0cae0cad0cac0cab0cab,0xcc20cc10cc10cc00cc00cbf0cbe0cbe0cbd0cbc0cbb0cba0cb90cb90cb80cb8,0xccd0ccc0ccb0cca0cc90cc90cc80cc80cc70cc60cc60cc50cc50cc40cc30cc3,0xcd60cd50cd50cd50cd40cd30cd20cd20cd10cd00cd00ccf0ccf0cce0cce0ccd,0xcdf0cdf0cde0cde0cde0cdd0cdc0cdb0cdb0cda0cd90cd90cd80cd70cd70cd7,0xceb0cea0ce90ce90ce80ce70ce70ce60ce50ce40ce30ce30ce30ce20ce10ce0,0xcf30cf20cf20cf20cf10cf10cf00cef0cef0cee0ced0ced0cec0cec0ceb0ceb,0xcfd0cfc0cfc0cfc0cfb0cfa0cf90cf80cf80cf70cf60cf60cf50cf40cf40cf3,0xd040d040d030d030d030d020d020d020d020d000d010d000cff0cfe0cfd0cfd,0xd0d0d0c0d0b0d0a0d0a0d090d090d090d090d080d080d070d070d060d050d04,0xd140d140d130d120d110d100d100d100d0f0d0f0d0e0d0e0d0d0d0d0d0d0d0d,0xd1a0d1a0d1a0d190d190d190d180d170d170d160d160d160d150d150d150d15,0xd220d220d220d210d200d200d1f0d1e0d1e0d1d0d1d0d1c0d1c0d1c0d1b0d1b,0xd2c0d2c0d2c0d2b0d2a0d2a0d290d280d270d270d260d250d240d240d230d23,0xd380d370d370d360d350d350d340d340d330d320d310d300d2f0d2e0d2e0d2d,0xd460d450d450d440d430d420d410d400d3f0d3e0d3d0d3c0d3b0d3a0d390d38,0xd530d520d520d510d500d4f0d4f0d4e0d4d0d4c0d4b0d4a0d490d480d480d47,0xa850a860a870a880a890a890d5a0a8b0d590d580a8e0d570d560d550d540a92,0xa770a780d600d600a7a0d5f0d5f0a7d0d5e0d5d0a800d5c0d5b0a820a840a84,0xa690a6b0a6b0a6c0d660a6d0d650d650d640d630a720a740d620a750d610a76,0xd730d720d720d710d700d6f0d6f0d6e0d6d0d6c0d6b0d6a0d690d680d680d67,0xd7e0d7d0d7d0d7c0d7c0d7b0d7a0d790d790d780d770d770d760d750d740d74,0xd870d870d860d850d850d840d840d830d830d820d820d810d810d800d800d7f,0xd8f0d8e0d8d0d8c0d8c0d8b0d8b0d8b0d8b0d8a0d8a0d890d890d880d880d88,0xd960d950d950d950d950d940d940d930d930d920d920d920d920d900d910d90,0xd9b0d9b0d9b0d9a0d9a0d9a0d9a0d990d990d990d980d980d970d960d960d96,0xda20da20da10da00da00d9f0d9f0d9f0d9f0d9e0d9e0d9e0d9d0d9d0d9c0d9b,0xda80da70da70da70da70da60da60da50da50da50da40da40da40da30da30da3,0xdb20db10db10db00daf0daf0daf0dae0dad0dac0dab0dab0dab0daa0da90da8,0xdbd0dbc0dbb0dba0db90db90db80db80db70db60db60db50db40db40db30db2,0xdc80dc80dc70dc60dc50dc40dc40dc30dc30dc20dc20dc20dc10dc00dbf0dbe,0xdd20dd10dd10dd00dcf0dce0dce0dcd0dcd0dcc0dcc0dcc0dcb0dca0dc90dc9,0xddb0dda0dda0dd90dd90dd80dd80dd70dd60dd60dd60dd50dd40dd4099a0dd3,0xde50de40de40de30de20de20de10de10de00ddf0ddf0dde0ddd0ddd0ddc0ddc,0xdf00def0def0dee0ded0dec0dec0deb0dea0dea0de90de80de80de709b00de6,0xb200b20dfa0dfa0df90df80df80df70df60df50df50df40df30df30df20df1]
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

def localPhase3 : Phase := ⟨475,37,832,32⟩
def refs3 : Array ℕ := #[0x50d0dfb050b050b050a050905090508050705060506050500b000b0050400b2,0x5180e0105170e0005160dff051405140dfe0512051205100dfd050e050e0dfc,0xe0a0e090e0805210e070e060e06051e0e05051d0e04051c0e03051a051a0e02,0xe11052f0e100e100e0f052c052c052c052a0e0e05290e0d05280e0c05260e0b,0x53905390e1605370e15053605360e1405350e13053405330e12053205320530,0x5420540054005400e1a053f053f0e19053e0e180e18053d0e17053b053b053b,0x549054805480548054805470547054705460545054505450544054305420542,0x5510551054f054f054f054f0550054f054c054d054d054c054c054b054b054a,0x554055405540554055405540554055405540551055105510551055105510551,0x55705570e1b0e1b0e1b0e1b0e1b055505550555055505550555055505550554,0xe1f0e1f055b0e1e0e1e0e1e0559055905590e1d0e1c0e1c0e1c0e1c05570557,0xe240e230e230e220e220e2205610e210e21055f055f0e200e200e200e200e1f,0xe2d0e2d056d0e2c0e2b0e2a0e290e280e28056905690e270e270e260e250e25,0xe390e380e380e370e370e360e350e340e330e320e310e300e3005700e2f0e2e,0xe460e450e440e430e420e410e400e3f0e3f0e3e0e3d0e3c0e3b0e3a0e3a0e39,0xe510e500e500e4f058e0e4e0e4e0e4d0e4c0e4b0e4a0e490e490e480e480e47,0xe590e59059b059b0e580e5705980e560e550e5505950e540e540e5305930e52,0x5a805a805a705a605a60e5d0e5d05a305a205a105a10e5c0e5b059f059e0e5a,0x5b200b805b105b105b005af05af05ae05ad05ac05ac05ac05ab05aa05aa05a9,0xe600e5f0e5f0e5e0e5e00c000bf00bf00be00bd00bd05b405b300ba00ba05b2,0xe6a0e690e680e680e670e6605b90e650e650e640e630e6300c80e620e620e61,0xe760e750e740e730e730e720e710e700e6f0e6e0e6d0e6d0e6c0e6b0e6b0e6a,0xe820e810e800e800e7f0e7f0e7e0e7d0e7c0e7b0e7a0e7a0e790e780e780e77,0xe8c0e8b0e8a0e8a0e890e880e880e870e870e860e860e860e850e840e830e83,0xe960e960e960e950e940e930e930e920e910e900e8f0e8f0e8f0e8e0e8e0e8d,0xe9c0e9b05cf05cf0e9a0e990e990e990e980e980e9805ce05ce0e970e970e97,0x10901090108010801080e9f0e9f0e9f0e9f05d005d005d001050e9e0e9e0e9d,0xea10ea10ea10ea1010c010c0ea00ea00ea0010a010a010a010a010a01090109,0xea40ea40ea40ea40ea30ea30ea30ea30ea30ea30ea30ea30ea20ea10ea10ea1,0xea90ea90ea80ea80ea80ea80ea70ea70ea70ea70ea60ea50ea50ea60ea50ea4,0x5da05da05da0eab0eab0eab05d805d805d70eaa0eaa05d605d605d605d60ea9,0x12705e305e205e105e005e005e001220ead05df05df05dd05dd05dd05dc0eac,0x5ee013405ed05ec05eb05ea05ea05e905e805e705e705e605e505e505e505e4,0x5fb05fb05f905f805f705f605f605f405f305f305f205f1013705f005ef05ee,0x6080607060606050604060306030eb00601060105ff0eaf05fe014205fd0eae,0x6130613061206110611060f0155060e060d01520152060c060b060a060a0609,0x620061f061e061d061d061c01630163061b061a061906180617061606160614,0x62c0eb30eb3062a0eb2062906280eb106270625062506240623062206220621,0xebe0ebd0ebc06360ebb0eba0eb906320eb80eb706300eb60eb5062e062e0eb4,0xec90ec90ec80ec70ec60ec50ec40ec30ec30ec2063c0ec10ec00ebf0ebf0639,0xed50ed40ed30ed20ed20ed10ed00ecf0ecf0ece0ecd0ecc0ecc0ecb0ecb0eca,0xede0ede0edd0edd0edd0edc0edb0eda0eda0ed90ed90ed80ed80ed60ed70ed6,0xee70ee70ee60ee60ee50ee40ee30ee30ee20ee20ee20ee10ee10ee00edf0edf,0xef10ef10ef00ef00eef0eee0eee0eed0eec0eeb0eea0eea0ee90ee90ee90ee8,0xef80ef70ef70ef60ef60ef60ef50ef50ef50ef40ef30ef30ef20ef20ef20ef1,0xefb0efb0efb0efa0efa0efa067706770677067606760ef90ef906750ef80ef8,0xf010f010f000f000f000eff0eff0eff0efe0efe0efd0efd0efd0efd0efc0efc,0xf0a0f090f090f080f080f070f060f060f050f050f050f040f030f030f020f02,0xf110f100f0f0f0f0f0e0f0e0f0e0f0d0f0d0f0c0f0b0f0b0f0b0f0a0f0a0f0a,0xf1a0f190f190f180f170f170f170f160f160f150f140f140f130f120f120f11,0xf250f250f240f240f230f230f220f210f200f200f1f0f1e0f1d0f1d0f1c0f1b,0xf2f0f2f0f2e0f2e0f2d0f2c0f2b0f2a0f2a0f290f290f280f270f270f270f26,0x6b90f3706b706b70f360f350f350f340f330f3306b10f320f310f300f3006ae,0xf3e06c506c40f3d06c20f3c0f3b06c00f3a06bf06bf0f3906bd06bc0f3806ba,0x6d306d206d206d106d006cf06ce06cd06cd06cb06cb06ca06c906c806c806c7,0x6e106e006e006df06de06dd06dc06db06da06d906d806d706d606d506d506d4,0x6ef06ee06ee06ed06ec06eb06ea06e906e906e806e706e606e506e406e306e2,0x6fc06fb06fb06fa06f906f806f806f706f606f506f406f306f206f106f106f0,0x70b070a0709070807070707070607050704070307020701070006ff06fe06fd,0x716071507140714071307120712071107110710070f070e070d070c070c070b,0xf43072107200f420f410f41071d071d0f40071b071b071b071a0f3f07170717,0xf480f480f480f480f470f470f4607240f450f4507240f440f440f430f430f43,0xf4f0f4e0f4d0f4d0f4d0f4c0f4c0f4c0f4c0f4c0f4a0f4b0f490f4a0f490f48,0xf510f5107320732073207320f500f500f500f50072f072f072f0f4f0f4f0f4f,0x73a073a0f540f530f530f53073607360736073607350f520f5207350f510f51,0xf5b0f5a0f590f590f5907400f580f580f570f57073d0f560f560f550f550f55,0xf670f660f650f640f630f620f610f610f610f600f600f5f0f5e0f5d0f5c0f5c,0xf710f710f700f6f0f6e0f6d0f6d0f6c0f6c0f6b0f6a0f6a0f690f690f680f67,0xf7d0f7c0f7b0f7a0f7a0f790f790f780f770f760f750f740f740f730f720f72,0xf880f870f870f860f850f840f830f830f820f810f800f800f7f0f7e0f7e0f7d,0xf930f93077a0f920f910f900f8f0f8e0f8d0f8d0f8d0f8c0f8b0f8a0f890f88,0xf9e0f9d0f9c0f9b0f9a0f9a0f990781078107800f980f970f960f950f950f94,0x792079107910790078f078f078e078d0fa30fa30fa20fa20fa10fa00fa00f9f,0xfa6079e079e0fa50fa4079b079b079a079a0798079707960794079507940793,0xfac07ab07ab0fab07a80faa0faa07a607a60fa907a307a30fa807a107a10fa7,0x30303020301030002ff02ff02fe02fd02fc02fb02fb0fad02f802f807ae07ae,0xfb10fb0030c07c30faf030a030a03090309030803080fae0306030503040304,0xfba0fb90fb807d10fb707cf0fb607cd0fb50fb50fb40fb40fb30fb30fb20fb2,0xfc50fc40fc407de0fc30fc30fc20fc10fc00fbf0fbe0fbe0fbd0fbc0fbb07d6,0xfce07ea0fcd0fcc0fcb0fcb0fca0fc90fc90fc80fc70fc70fc60fc60fc60fc5,0xfd10fd10fd107f207f20fd0033f07ef07ef07ef07ef0fcf0fcf0fcf07ec0fce,0x7f807f807f707f707f707f707f707f707f607f607f607f607f607f60fd207f4,0x7f907f907f907f907f907f907f807f907f907f807f807f807f807f807f807f8,0x7ff07fe07fd07fd07fd07fc07fc07fb07fb07fb07fb07fb07fb07fb07fa07f9,0x806080508050805080408040804080408030802080108010800080007ff07ff,0xfd30fd3080e080d080d080b080b080b08090809080908080808080808070806,0xfd8081b081b0fd70819081708170fd608160fd508140813081308120fd40fd4,0xfe10fe00fdf0fde0fde0fdd0fdd0fdc0fdc0fdb0fdb082008200fda0fd9081c,0x8350fe608340fe50832083208300fe4082f0fe3082d0fe2082b082b08290829,0xfed08410fec083f0feb083e0fea0fe9083c083a083a0fe80838083808360fe7,0x84f084e084e084d084c084b0ff008490848084708460fef08450fee08440843,0xff2085a0859085808570856085608550854085408540853085208510ff10850,0x8680867086708660ff50ff40ff30862086108610860085e085e085d085c085c,0x1002100110000fff0fff0ffe0ffd0ffd0ffc0ffb0ffa0ff90ff80ff70ff60ff6,0x100c100b100b100a100910091008100810071006100610051005100410031003,0x1015101410141014101310121012101210111010100f100e100e100d100d100c,0x10201020101f101e101e101d101c101b101b101a101910191018101710161016,0x1029102810271027102710261025102510241024102310231023102210211021,0x1030102f102f102e102e102e102d102d102c102c102b102b102b102b102a102a,0x8b208b2103610351034103410331033103308ad08ad08ac1032103210311031,0x103a08b808b808b708b708b71039103810381038103710371037103708b308b3,0x104110411040103f103f103f103d103e103e103d103c103b103b103b103a103a,0x1048104810471046104610461046104610451045104410431042104110411041,0x104f104f104e104d104d104d104d104c104c104b104b104b104a104a10491049,0x1059105910581057105610551055105410541053105310521052105110501050,0x105f105f105f08de105e105e08db105d105c105c08d808d8105b105b105a105a,0x106408ea08ea106308e8106208e708e6106108e408e408e208e21060106008e0,0x8f808f708f708f608f508f408f308f208f108f008ef08ee08ed08ed106508eb,0x905090409040903090209010901090008ff08fe08fd08fc08fb08fa08fa08f9,0x91409130912091109100910090f090e090d090c090b090a0909090809070906,0x9210920091f091f091e091d091d091c091b1066091909180917091609150915,0x92f092e092e092c092c1068092a092a10670928092709260925092409230922,0x106d106c106c09390939106b106b0937106a0935093409320932106910690930,0x10741073107310721072107110711070107009410940106f093e093e093d106e,0x107c107c107b107b107b107a107a107910791078107710761076107510750946,0x108310831083108210821081108010801080107f107f107e107e107d107d107d,0x108c108b108a1089108910881088108710871086108610861086108510841084,0x10911090108f108f108f09640964108e108d108d108d108d108d108c108c108c,0x10921092096b096b096a096a096a096909690969096809680968096810901091,0x109810971097097009700970096f109610961095109410931093109310921092,0x109f109f109e109d109d109c109b109b109a109a109a10991099109910981098,0x10a910a810a710a710a610a610a610a510a410a410a310a210a210a210a110a0,0x10b310b310b210b110b010b010af10ae10ae10ad10ac10ac10ab10ab10aa10a9,0x10bd10bc10bb10bb10ba10b910b910b810b710b610b610b610b510b510b410b4,0x10c910c810c710c610c610c510c410c310c210c210c210c110c010c010bf10be,0x10d309ac09ac10d210d110d110d010d010cf10ce10ce10cd10cc10cb10ca10ca,0x9b909b809b810dc10db09b509b510da10d910d910d809b110d710d610d510d4,0xb209c409c309c309c209c109c109c010de09be09be10dd09bc09bc09bb09b9]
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

def localPhase4 : Phase := ⟨475,37,864,32⟩
def refs4 : Array ℕ := #[0x9c70dfb050b09c609c5050905090508050705060506050500b000b000b100b2,0x9d210e409d110e309d010e209ce09ce10e109cc09cc09ca10e009c8050e10df,0xe0a052410ea05210e0710e910e909d810e809d710e709d610e609d409d410e5,0xe11052f0e100e100e0f052c052c052c052a0e0e05290e0d05280e0c05270e0b,0x9db05390e1605370e15053605360e1405350e13053405330e12053205320530,0x9e309e109e109e110ee09e0053f10ed09df0e180e1809de10ec053b053b10eb,0x54909e909e909e909e909e809e809e809e709e609e609e609e509e409e309e3,0x5510551054f054f054f054f054f054f054c054c054c054c054c054a054a054a,0x554055405540554055405540554055405540551055105510551055105510551,0x55705570e1b0e1b0e1b0e1b0e1b055505550555055505550555055505550554,0xe1f0e1f055b0e1e0e1e0e1e0559055905590e1d0e1c0e1c0e1c0e1c05570557,0xe240e230e230e220e220e2205610e210e21055f055f0e200e200e200e200e1f,0xe2d10f310f20e2c0e2b10f110f00e280e2810ef05690e270e270e260e250e25,0x10fe10fd10fd10fc10fc10fb10fa10f910f810f710f610f510f509ef10f40e2e,0xe450e450e440e4411040e410e40110311030e3e11021101110010ff10ff10fe,0xe510e500e500e4f058e0e4e0e4e0e4d0e4c0e4b0e4a0e490e490e480e481105,0xe5900a2059b059b0e580e5705980e560e550e5505950e540e540e5305930e52,0xae00ae00ad00ac00ac00ab00ab00aa00a900a800a80e5c0e5b00a500a40e5a,0xb900b800b700b700b600b500b500b400b300b200b200b200b100b000b000af,0xe6011060e5f0e5e0e5e00c000bf00bf00be00bd00bd00bc00bb00ba00ba00b9,0x110e110d110c110c110b110a00cd110911091108110711070a0000c700c70e61,0x111a111911181117111711161115111411131112111111111110110f110f110e,0x11251124112311231122112211211120111f111e111d111d111c111b111b0e78,0xe8b112e112d112d112c112b112b112a112a1129112911291128112711261126,0x113811381138113711361135113511341133113211311131113111301130112f,0x113e113e0a250a25113d113c113b113b113a113a113a0a1f0a1f113911391139,0xa2d0a2d0a2b0a2b0a2b11401140114011400a280a280a280a27113f113f113f,0x11411141114111410a300a300a300a300a300a2f0a2f010b010b0a2f0a2d0a2d,0x1145114511451145114411441143114311431143114311431142114111411141,0x114a114911481148114811481147114711471147114611461146114611461145,0xa400a400a40114c114c114c0a3d0a3d0a3c114b114b0a3a0a3a0a3a0a3a114a,0xa4c0a4c0a4b0a4a0a480a480a480a47114e0a460a460a440a440a430a42114d,0xa58114f0a570a560a550a540a540a530a520a510a500a4f0a4e0a4e0a4e0a4d,0xa650a650a630a620a610a6011500a5e0a5d0a5d0a5c0a5b0a5a0a590a590a58,0xa730a720a710a700a6f0a6e0a6d0d660a6b0a6b0a690d670a680d680a670d6a,0xa800a800a7f0a7e0a7e0a7c0a7b0a7a0a790a780a780a770a760a750a750a74,0xa8e0a8d0a8c0a8b0a8b0a8a0a890a890a880a870a860a850a840a830a830a81,0xa9a115311530a9811520a970a9611510a950a930a930a920a910a900a900a8f,0x115e115d115c0aa4115b115a11590aa0115811570a9e115611550a9c0a9c1154,0x11681168116711671166116511641163116311620aaa11611160115f115f0aa7,0x117411731172117111711170116f116e116e116d116c116b116b116a116a1169,0x117d117d117c117c117c117b117b117a117a1179117811771177117511761175,0x1186118611851185118411831183118311821182118111801180117f117e117e,0x11901190118f118f118e118d118d118d118c118b118b118a1188118911881187,0xae2119711961195119511951194119411941193119311931192119211911190,0xae90ae90ae9119911990ae81198119811980ae50ae50ae30ae30ae30ae20ae2,0x11a011a0119f119f119f119e119e119d119c119b119a119a119a119a0aeb0aeb,0x11a811a711a711a711a711a611a611a611a511a511a411a311a211a211a111a1,0x11b011af11ae11ae11ad11ad11ad11ac11ac11ab11aa11aa11aa11a911a811a8,0x11b911b811b811b711b611b611b511b411b411b311b311b311b211b111b111b0,0x11c411c411c311c311c211c211c111c011bf11bf11be11bd11bc11bc11bb11ba,0x11ce11ce11cd11cd11cc11cb11cb11ca11ca11c911c911c811c711c711c611c5,0xb2911d70b270b2711d611d511d411d311d211d20b2011d111d011cf11cf0b1d,0x11de0b340b3411dd0b3211dc11db0b3011da0b2f0b2e11d90b2c0b2b11d80b2a,0xb430b420b420b410b400b3f0b3e0b3d0b3d0b3b0b3b0b3a0b390b380b370b36,0xb510b500b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b460b450b450b44,0xb5f0b5e0b5d0b5c0b5b0b5a0b5a0b590b590b580b570b560b550b540b530b52,0xb6c0b6b0b6b0b6a0b690b680b680b670b660b650b640b630b620b610b610b60,0xb7b0b7a0b790b780b770b770b760b750b740b730b720b710b700b6f0b6e0b6d,0xb870b860b850b850b840b830b820b810b810b800b7f0b7e0b7d0b7c0b7c0b7b,0x11e40b920b9111e311e211e20b8e0b8e11e111e011e00b8c0b8b11df0b880b88,0x11e911e911e911e911e811e811e70b9511e611e60b9511e511e511e411e411e4,0x11f011ef11ee11ee11ee11ed11ed11ed11ed11ed11eb11ec11ea11eb11ea11e9,0x11f211f20ba30ba30ba30ba311f111f111f111f10ba00ba00ba011f011f011f0,0xbab0bab11f411f311f311f30ba70ba70ba70ba70ba60ba60ba60ba611f211f2,0x11fd11fc11fb11fb11fb0bb311fa11f911f811f70baf11f611f611f511f511f5,0x120912081207120612051204120312031203120212021201120011ff11fe11fe,0x1212121212111210120f120e120e120d120d120d120c120c120b120b120a1209,0x121f121e121d121c121c121b121a121912181217121612151215121412131213,0x122b122a1229122812271226122512251224122312221222122112201220121f,0x123512350bed12341233123212311230122f122f122f122e122d122c122c122b,0x123f123e123e123d123c123c123b0bf50bf50bf40bf4123a1239123812371236,0xc050c040c040c030c020c020c010c0012441244124312431242124112411240,0xfa6079e079e0fa50fa4079b079b079a079a0798079707970795079507950c06,0x2f502f407ab02f302f20faa0faa07a607a60fa907a307a30fa807a107a10fa7,0x124c124b0c14124a1249124912480c1012471246124502fa02f902f902f602f6,0x125712560c210c2112551254125312521252125112511250124f0c19124e124d,0x1260125f125e0c2f125d0c2d125c0c2b125b125b125a125a1259125912581258,0x126a126912690c3a126812681267126612651264126312631262126112610c32,0x12740c4512731272127112711270126f126f126e126d126d126c126c126b126a,0x1278127812780c4e0c4e127712760c4c0c4c0c4b0c4b1275127512750c471274,0xc530c530c520c520c520c520c520c5207fb07fb07fb07fb07fb07fb07fa0c50,0xc540c540c540c540c540c540c540c540c540c540c530c530c530c530c530c53,0xc5a0c580c590c580c580c570c570c560c560c560c560c560c560c560c550c54,0xc610c600c600c600c5f0c5f0c5f0c5f0c5e0c5d0c5c0c5c0c5b0c5b0c5a0c5a,0xb8c0b8c0b8d0c670c670b900b900b900c640c640c640c630c630c630c620c61,0x127d0c6e0c6e127c0c6d0c6c0c6c127b0c6b127a0b860c690c690b8812791279,0x128612851284128312831282128212811281128012800c730c73127f127e0c6f,0xc87128b0c86128a0c840c840c8212890c8112880c8012870c7e0c7e0c7c0c7c,0x12920c9312910c9112900c90128f128e0c8e0c8c0c8c128d0c8a0c8a0c88128c,0xca10ca00ca00c9f0c9e0c9d12950c9b0c9a0c990c9812940c9712930c960c95,0x12970ca90ca80ca70b3e0b400b400b410ca60ca60b420ca50ca40ca312960ca2,0xcb70cb60cb60cb5129a129912980cb10cb00cb00caf0cad0cad0cac0cab0cab,0x12a512a412a412a312a312a212a112a112a0129f129e129d129c129c129b129b,0x12b012af12ae12ad12ac12ac12ab12ab12aa12a912a912a812a812a712a612a6,0x12ba12b912b912b912b812b712b612b612b512b412b312b212b212b112b112b0,0x12c512c512c412c312c312c212c112c012c012bf12be12be12bd12bc12bb12bb,0x12ce12cd12cc12cc12cc12cb12ca12ca12c912c912c812c812c812c712c612c6,0xcf512d412d412d312d312d312d212d212d112d112d012d012d012d012cf12cf,0xd010d010d010cfe12da12da12d912d812d812d712d70cf912d612d612d512d5,0x12de12dd12dd0d050d050d050d050d040d040d0412dc0d030d0312dc12db12db,0x12e312e312e212e112e112e112e012e012e012e00d0a12df12df12df12de12de,0x12e912e912e812e712e712e612e612e612e512e512e412e412e312e312e312e3,0x12ef12ef12ef12ee12ee12ee12ed12ec12ec12eb12eb12eb12ea12ea12ea12ea,0x12f912f912f912f812f712f612f512f412f412f312f312f212f212f112f012f0,0x12ff12ff12ff0d2b12fe12fe0d2812fd12fc12fc0d250d2512fb12fb12fa12fa,0x13040d370d3713030d3513020d340d3413010d320d310d2f0d2f130013000d2d,0xd460d450d450d440d430d420d410d400d3f0d3e0d3d0d3c0d3b0d3a13050d38,0xd530d520d520d510d500d4f0d4f0d4e0d4d0d4c0d4b0d4a0d490d480d480d47,0xa850a860a870a880a890a890d5a0a8b0d590d580a8e0d570d560d550d540a92,0xa770a780d600d600a7a0d5f0d5f0a7d0d5e13060a800d5c0d5b0a820a840a84,0xa690a6b0a6b0d660d6613080d650d6513070d630a720a740d620a750d610a76,0x130d130c130c0d700d70130b130b0d6e130a0d6c0d6b0d690d69130913090d67,0x1315131413141313131313121311131013100d780d77130f0d750d750d74130e,0x131d131d131c131b131b131a131a131913191318131813171317131613160d7e,0x13241323132313221322132113211321132113201320131f131f131e131e131e,0x132d132c132b132b132b132a132a132913291328132813281328132713261325,0x133213321331133113310d9c0d9c1330132f132f132e132e132e132d132d132d,0xda50da513350da40da3133413341333133313330da10da10da10da113321332,0x133a133913390da90da90da90da813381338133713371336133613360da50da5,0x134013401340133f133f133f133e133e133d133d133c133b133b133b133a133a,0x134a134913481348134713471347134613451345134413431343134313421341,0x1354135413531352135113511350134f134f134e134d134d134c134c134b134a,0x135e135d135c135c135b135a135a135913581357135713571356135613551355,0x1369136813671366136613651364136313621362136213611360136010be135f,0x13730de40de413721371137113701370136f136e136e136d136c136b136a136a,0xdf00def0def137b137a0dec0dec13791378137813770de81376137510d61374,0xb200b20dfa0dfa0df90df80df80df7137d0df50df5137c0df30df30df20df0]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((832:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((768:ℝ)*(Real.pi/2048)) ((832:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
      simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL0_g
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
  · have hR0_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((475:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/2048)) ((864:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((864:ℝ)*(Real.pi/2048)) ((896:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR1_p hR2_g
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
