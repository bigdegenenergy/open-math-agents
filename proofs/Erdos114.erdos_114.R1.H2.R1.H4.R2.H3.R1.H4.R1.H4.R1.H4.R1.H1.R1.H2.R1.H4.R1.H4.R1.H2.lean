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
  | 0 => #[0x3f3d00,0x403d00,0x100010403d01,0x3a003a413d02,0x410040413d03,0x580058423d04,0x5e005e423d05,0x710070433d06,0x780077433d07,0x890087443d08,0x8f008d443d09,0x9e009c453d0a,0xac00a9463d0b,0xb300af463d0c,0xc000bc473d0d,0xc600c2473d0e,0xcd00c9483d0e,0xd300ce483d0f,0xdf00da493d10,0xe600e0493d11,0xf200eb4a3d12,0xfd00f64b3d13,0x10801004c3d14,0x10f01064c3d15,0x11a01104d3d16,0x12001154d3d17,0x12b011f4e3d18,0x13501294f3d19,0x1400132503d1a,0x1460137503d1b,0x1500140513d1c,0x15a0149523d1d,0x161014f523d1e,0x1650153533e1e,0x16b0158533e1f,0x1750160543d20,0x17f0169553e21,0x1880170563d22,0x193017a573e23,0x199017e573e24,0x19b0180583d24,0x19c0182583e24,0x1a20186583e25,0x1ac018e593e26,0x1b501965a3e27,0x1bf019d5b3e28,0x1c501a25b3e29,0x1c801a55c3e29,0x1d101ac5d3e2a,0x1d801b05d3e2b,0x1e101b75e3e2c,0x1ea01be5f3e2d,0x1f301c5603e2e,0x1fa01c9603e2f,0x1fc01cb613e2f,0x20301cf613e30,0x20501d2623e30,0x20c01d6623e31,0x21501dc633e32,0x21e01e2643e33,0x22701e7653e34,0x23001ed663e35,0x23601f1663e36,0x23901f2673e36]
  | 1 => #[0x23f01f6673e37,0x24201f8683e37,0x24801fb683e38,0x24a01fd693e38,0x2510200693e39,0x25a02056a3e3a,0x26002086a3e3b,0x26202096b3e3b,0x269020c6b3e3c,0x26b020e6c3e3c,0x27202106c3e3d,0x27802136c3e3e,0x27a02146d3e3e,0x28102176d3e3f,0x27f02156c3e3f,0x27d02146b3e3f,0x27402106a3e3e,0x272020f693e3e,0x270020b693d3e,0x269020a683e3d,0x2680207683d3d,0x2670209673e3d,0x25f0203673d3c,0x25e0204663e3c,0x25601fe663d3b,0x25401fd653d3b,0x24b01f8643d3a,0x24801f6633d3a,0x24201f3633d39,0x23f01f1623d39,0x23901ee623d38,0x23601ec613d38,0x23001e8613d37,0x22d01e6603d37,0x22401e05f3d36,0x21d01dd5f3d35,0x21b01db5e3d35,0x21801d85d3d35,0x21201d45d3d34,0x20801ce5c3d33,0x1ff01c85b3d32,0x1fc01c55a3d32,0x1f601c15a3d31,0x1ec01ba593d30,0x1e901b8583d30,0x1e301b4583d2f,0x1d901ac573d2e,0x1d001a5563d2d,0x1c6019e553d2c,0x1bf0199553d2b,0x1bc0196543d2b,0x1b50191543d2a,0x1b2018f533d2a,0x1ac018a533d29,0x1a20182523d28,0x1980179513d27,0x18e0171503d26,0x187016c503d25,0x17d01634f3d24,0x173015b4e3d23,0x16b01544e3c22,0x16801524d3d22,0x161014c4d3d21,0x15601424c3c20]
  | 2 => #[0x150013d4c3d1f,0x14c01394b3d1f,0x14501334b3c1e,0x13a01294a3c1d,0x13301234a3c1c,0x1280119493c1b,0x1210113493c1a,0x11c010f483c1a,0x1150109483c19,0x10900fe473c18,0x10200f8473c17,0xfb00f2473c16,0xf600ed463c16,0xef00e6463c15,0xe200da453c14,0xdb00d4453c13,0xd400ce453c12,0xc700c1443c11,0xbf00ba443c10,0xb800b3443c0f,0xb100ac433c0f,0xaa00a5433c0e,0xa2009e433c0d,0x92008f423c0c,0x8a0088423c0b,0x830080423c0a,0x70006e413c09,0x680066413c08,0x60005e413c07,0x570056413c06,0x4f004f413c05,0x3d003c403c05,0x320032403c04,0x270027403b03,0x280027403c03,0x1c001c403c02,0xf000f403b01,0x403b00,0x3f3b00,0x3f3b01,0x3f3b02,0x3f3b03,0x3f3b04,0x1b001b3f3b05,0x2d002d3f3b06,0x3c003a3f3b07,0x4800463f3b08,0x5300513f3b09,0x5e005c3f3b0a,0x6800663f3b0b,0x72006f3f3b0c,0x7c00783f3b0d,0x8500813f3b0e,0x8f008a3f3b0f,0x9800923f3b10,0x9700923f3a10,0xa1009b3f3b11,0xa900a33f3b12,0xb200aa3f3a13,0xc200ba403a14,0xca00c2403a15,0xd200c9403a16,0xda00d0403a17,0xe200d7403a18]
  | 3 => #[0xe800dd413a18,0xf000e4413a19,0xf800eb413a1a,0x10000f2413a1b,0x10c00fd423a1c,0x1140104423a1d,0x11c010a423a1e,0x1280115433a1f,0x12f011c433a20,0x13b0126443a21,0x142012c443a22,0x14e0136453a23,0x155013c453a24,0x154013b453924,0x1600146463a25,0x167014b463a26,0x167014a463926,0x1710153473927,0x1790159473928,0x17c015c483928,0x1830162483929,0x18e016a49392a,0x195016f49392b,0x19801734a392b,0x19f01784a392c,0x1aa01804b392d,0x1b101854b392e,0x1b401884c392e,0x1be018f4d392f,0x1c501944d3930,0x1cf019c4e3931,0x1d901a34f3932,0x1d801a14f3832,0x1e101a8503833,0x1eb01ae513834,0x1f501b5523835,0x1fe01bb533836,0x20101bd543836,0x20801c1543837,0x20b01c3553837,0x21101c7553838,0x21401c9563838,0x21b01cd563839,0x21d01cf573839,0x22701d458383a,0x22501d158373a,0x23001da59383b,0x23101d85a373b,0x23301da5b373b,0x23a01dd5b373c,0x23c01df5c373c,0x24301e25c373d,0x24601e35d373d,0x24801e55e373d,0x25101e95f373e,0x25301eb60373e,0x25501ec61373e,0x25401e961363e,0x25a01eb61363f,0x25d01ec62363f,0x25f01ee63363f,0x26101ef64363f,0x26301f065363f,0x26101ec65353f]
  | 4 => #[0x26501f266363f,0x26401ee66353f,0x25d01ec66353e,0x26001ed67353e,0x25901eb67353d,0x25301e967353c,0x25101e567343c,0x24b01e367343b,0x24501e167343a,0x23f01df673439,0x23801dd673438,0x23601db663438,0x23001d9663437,0x22e01d5663337,0x22801d3663336,0x22601d1653336,0x22001cf653335,0x21901cc653334,0x21701ca643334,0x21101c7643333,0x20b01c4643332,0x20801c2633332,0x20201bf633331,0x1f901ba623330,0x1f301b762332f,0x1f201b562322f,0x1ef01b361322f,0x1e901af61322e,0x1e301ac61322d,0x1e101aa60322d,0x1db01a660322c,0x1d201a05f322b,0x1c9019a5e322a,0x1c301975e3229,0x1c001945d3229,0x1ba01905d3228,0x1b1018a5c3227,0x1b001885c3127,0x1aa01845c3126,0x1a701825b3126,0x1a1017e5b3125,0x19801775a3124,0x18f0170593123,0x1860169583122,0x1800164583121,0x17d0161573121,0x177015d573120,0x16d015556311f,0x168015156311e,0x163014c55301e,0x15e014955311d,0x15a014654311d,0x154014054301c,0x14e013c54301b,0x14a013853301b,0x145013453301a,0x13b012b523019,0x1310122513018,0x127011a503017,0x1210115503016,0x11d01104f3016,0x117010c4f3015,0x10d01024e3014,0x10c01024e2f14]
  | 5 => #[0x10200f94d3013,0xfc00f44d3012,0xf700ee4c2f12,0xf100ea4c2f11,0xec00e44b2f11,0xe600df4b2f10,0xdb00d54a2f0f,0xcf00ca492f0e,0xc900c5492f0d,0xbd00b9482f0c,0xb000ad472f0b,0xab00a8472f0a,0xa300a0462f0a,0x9d009b462e09,0x980096462f08,0x8f008d452f08,0x80007e442e07,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x570056422e04,0x510051422e03,0x3a0039412e02,0x380038412e01,0xf000f402e01,0x402e00,0x3f2e00,0x3f2d00,0x3e2e01,0x3d2d02,0x3d2d03,0x3c2d03,0x3c2d04,0x3b2d05,0x3b2d06,0x3a2d07,0x3a2d08,0x392d08,0x392d09,0x382d0a,0x382c0b,0x372c0c,0x362c0d,0x362c0e,0x352c0f,0x352c10,0x342c11,0x342c12,0x332c13,0x332c14,0x322c15,0x322b15,0x322b16,0x26001c322b17,0x312b17,0x28001e312b18,0x46003a312b19,0x48003b302b1a,0x5d004f302b1b,0x6f005f302b1c,0x6000512f2b1c,0x6f005f2f2a1d,0x81006f2f2b1e,0x8d007a2f2a1f]
  | 6 => #[0x90007c2e2a20,0x9d00882e2a21,0xaa00932e2a22,0xb6009d2e2a23,0xc100a72e2a24,0xb900a02d2a24,0xc500a92d2a25,0xd000b32d2a26,0xce00b12d2926,0xd800ba2d2927,0xe300c22d2928,0xed00cb2d2929,0xf700d32d292a,0x10100db2d292b,0x10a00e22d292c,0x10800df2d282c,0x11400ea2d292d,0x11b00ee2d282e,0x12400f52d282f,0x12d00fc2d2830,0x13b01072e2831,0x144010d2e2832,0x14c01132e2833,0x14a01102e2733,0x157011a2f2734,0x160011f2f2735,0x16c0128302736,0x174012d302737,0x17e0132312638,0x1860137312639,0x18a013a322639,0x192013f32263a,0x196014233263a,0x19e014633263b,0x1a1014934263b,0x19f014534253b,0x1ad015035263c,0x1aa014c35253c,0x1ae014e36253c,0x1b5015236253d,0x1b9015537253d,0x1ba015338243d,0x1c3015b38253e,0x1c4015839243e,0x1c8015b3a243e,0x1d201603b243f,0x1d501623c243f,0x1d901643d243f,0x1d6015f3d233f,0x1d901613e233f,0x1dc01633f233f,0x1e0016540233f,0x1e2016741233f,0x1e2016342223f,0x1e5016443223f,0x1e8016644223f,0x1e1016444223e,0x1e4016645223e,0x1e7016746223e,0x1e4016146213e,0x1e1016147213d,0x1e3016348213d,0x1dd016148213c,0x1e0016249213c]
  | 7 => #[0x1e301644a213c,0x1e0015e4a203c,0x1da015c4a203b,0x1dd015e4b203b,0x1d6015c4b203a,0x1d9015e4c203a,0x1d3015c4c2039,0x1d6015e4d2039,0x1cd01564d1f38,0x1d001584e1f38,0x1ca01564e1f37,0x1c401554e1f36,0x1c701564f1f36,0x1c101554f1f35,0x1bb01534f1f34,0x1b9014e4f1e34,0x1bc014f501e34,0x1b6014e501e33,0x1b0014c501e32,0x1aa014b501e31,0x1ae014c511e31,0x1a8014b511e30,0x1a20149511e2f,0x1a00144511d2f,0x19a0142511d2e,0x1950141511d2d,0x18f013f511d2c,0x189013d511d2b,0x184013b511d2a,0x17c0135511c29,0x1770133511c28,0x1710131511c27,0x16c012f511c26,0x166012d511c25,0x15d0127501c24,0x1580125501c23,0x1560121501b23,0x151011f501b22,0x14c011d501b21,0x146011a501b20,0x13d01144f1b1f,0x13801124f1b1e,0x132010f4f1b1d,0x12901084e1b1c,0x12801054e1a1c,0x12201034e1a1b,0x11d01004e1a1a,0x11900fc4d1a1a,0x11300f94d1a19,0x10e00f54d1a18,0x10400ee4c1a17,0x10300ec4c1917,0xff00ea4c1a16,0xfa00e74c1a15,0xf400e04b1915,0xef00dd4b1914,0xea00da4b1913,0xdf00d14a1912,0xda00cd4a1911,0xcf00c4491910,0xca00c049190f,0xca00bf49180f,0xbe00b548180e,0xb200aa47180d]
  | 8 => #[0xad00a747180c,0xa1009b46180b,0x9c009746180a,0x8f008b451809,0x8a0087451808,0x7b0079441807,0x7b0078441707,0x770074441706,0x660065431705,0x620061431704,0x540053421704,0x50004f421703,0x380038411702,0x380038411701,0xd000d401701,0x401700,0x3f1700,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x3b1604,0x3b1505,0x3a1606,0x3a1607,0x391507,0x391508,0x381508,0x381509,0x37150a,0x36150b,0x36150c,0x35150d,0x35140d,0x34140e,0x34140f,0x33140f,0x331410,0x321411,0x311412,0x301413,0x301414,0x2f1415,0x2f1315,0x2e1316,0x2e1317,0x2d1317,0x2c1318,0x2c1319,0x2b131a,0x2a131b,0x2a131c,0x29131c,0x29121c,0x29121d,0x28121e,0x27121f,0x271220,0x261220,0x261221,0x251121,0x251222]
  | 9 => #[0x251223,0x241123,0x241124,0x231124,0x231125,0x221125,0x221126,0x211127,0x211128,0x201028,0x201029,0x1f102a,0x1f102b,0x1e102b,0x1e102c,0x1d102c,0x1d102d,0x1c102e,0x1c0f2e,0x1c0f2f,0x1b0f2f,0x1b0f30,0x1a0f30,0x1a0f31,0x190f31,0x190e31,0x190f32,0x190f33,0x180e33,0x180e34,0x170e34,0x170e35,0x1f0004170e36,0x170d36,0x160d37,0x32000a160d38,0x500018160d39,0x3a000d150d39,0x55001a150d3a,0x3c000d150c3a,0x560019150c3b,0x6b0024150c3c,0x550017150b3c,0x690021150b3d,0x860030160b3e,0x730024160a3e,0x8e0031170a3f,0x7a002417093f,0x980036180a3f,0x86002a18093f,0x90003019093f,0x9a00351a093f,0x8700281a083f,0x92002d1b083f,0x9b00321c083f,0xa400371d083f,0x9900321d083e,0x8600261d073e,0x90002a1e073e,0x99002f1f073e,0x8f002b1f073d,0x83002220063d,0x8d002721063d,0x83002321063c]
  | 10 => #[0x8d002722063c,0x96002b23063c,0x8d002823063b,0x96002c24063b,0x80001f24053b,0x8a002325053b,0x80002025053a,0x8a002426053a,0x810021260539,0x8b0025270539,0x710017270439,0x720018280438,0x7d001c290438,0x740019290437,0x7f001d2a0437,0x81001e2b0436,0x8200202c0435,0x5b000f2c0334,0x6800132d0334,0x6b00152e0333,0x7700182f0333,0x6f00162f0332,0x6600142f0331,0x4c000a300231,0x720018300331,0x760019310330,0x52000b310230,0x49000931022f,0x58000d32022f,0x5e000f33022e,0x56000d33022d,0x63001034022d,0x5c000f34022c,0x14000034012c,0x28000235012b,0x36000436012a,0x2c0003360129,0x410006370129,0x390005370128,0x370028,0x430007380127,0x3c0006380126,0x380026,0x380025,0x390025,0x390024,0x3a0024,0x3a0023,0x3a0022,0x3b0021,0x3b0020,0x3c0020,0x3c001f,0x3c001e,0x3d001d,0x3d001c,0x3d001b,0x3e001a,0x3e0019,0x3e0018,0x3e0017,0x3f0017,0x3f0016,0x3f0015]
  | 11 => #[0x3f0014,0x3f0013,0x3f0012,0x400012,0x400011,0x400010,0x40000f,0x40000e,0x40000d,0x40000c,0x40000b,0x40000a,0x400009,0x400008,0x400007,0x400006,0x400005,0x400004,0x19000e400104,0x14000d400103,0x400002,0xe000b400102,0x80007400101,0x400100,0x3f0100,0x3f0101,0x3f0202,0x3f0203,0x3e0203,0x3e0204,0x3e0205,0x3e0206,0x3d0207,0x3d0308,0x3d0309,0x3c020a,0x3c030a,0x3c030b,0x3b030c,0x3b030d,0x3b030e,0x3a030e,0x3a030f,0x3a040f,0x390410,0x390411,0x390412,0x380412,0x380413,0x380414,0x370414,0x370415,0x360416,0x360417,0x360517,0x350518,0x350519,0x340519,0x34051a,0x33051b,0x33051c,0x32061c,0x32061d,0x32061e]
  | 12 => #[0x31061e,0x31061f,0x30061f,0x300620,0x2f0621,0x2e0622,0x2e0623,0x2d0723,0x2d0724,0x2c0725,0x2b0725,0x2b0726,0x2a0727,0x2a0828,0x290828,0x290829,0x280829,0x28082a,0x27082a,0x27082b,0x26082b,0x26082c,0x25082c,0x25082d,0x24082d,0x24092e,0x23092f,0x22092f,0x220930,0x210931,0x260006200a32,0x1f0933,0x2900071f0a33,0x1e0a33,0x2d00081e0a34,0x1d0a34,0x3000091d0a35,0x1c0a35,0x34000a1c0a36,0x3a000d1b0b36,0x5300191b0b37,0x3e000f1a0b37,0x430010190b38,0x480012180b39,0x4c0014170b3a,0x620020170c3a,0x510017160c3a,0x660022160c3b,0x6f0027140d3c,0x60001f130d3c,0x730029130d3d,0x650021120d3d,0x78002b120d3e,0x6b0023110d3e,0x7c002f110e3e,0x6f0027100e3e,0x810031100e3f,0x8f003c100f3f,0x9c004710103f,0x8c003d10103e,0x98004710113e,0x88003d10113d,0x9e004f11123d,0x93004511113d]
  | 13 => #[0x8f004411123c,0x99004c12123c,0x89004212123b,0x94004b12133b,0x9e005313133b,0x8e004813133a,0x890045141339,0x770039141338,0x830042151338,0x7c003f151437,0x76003c161436,0x62002d161435,0x700038171435,0x5b0029171434,0x6a0035181434,0x540025181433,0x60002f181533,0x59002b191532,0x3d0017191531,0x5200271a1531,0x6300341b1531,0x4b00221b1530,0x5000271c162f,0x3c00191d152e,0x4900231d162e,0x25000b1d162d,0x42001e1e162d,0x1500041e162c,0x3b001a1f162c,0x33001520162b,0x20162a,0xf000220172a,0x211729,0x310015221729,0x221728,0x231727,0x241726,0x251725,0x261724,0x261824,0x271823,0x271822,0x281822,0x281821,0x291821,0x291820,0x2a181f,0x2b181e,0x2c181d,0x2c191c,0x2d191c,0x2d191b,0x2e191a,0x2f1919,0x301918,0x301917,0x311a17,0x311a16,0x321915,0x321a15,0x321a14,0x331a14,0x331a13,0x341a12]
  | 14 => #[0x351a11,0x351a10,0x361b10,0x361b0f,0x371b0e,0x371b0d,0x381b0c,0x391b0b,0x391b0a,0x3a1b0a,0x3a1b09,0x3a1b08,0x3b1c08,0x3b1c07,0x3c1c06,0x3c1c05,0x3d1c04,0x3d1c03,0x3e1c02,0x3e1c01,0x3f1c01,0x3f1c00,0x3f1d00,0x401d00,0xe000e401d01,0x390038411d02,0x3e003d411d03,0x440043411d04,0x5a0059421d05,0x60005e421d06,0x660064421e07,0x6c0069421e08,0x770075431e08,0x7d007a431e09,0x83007f431e0a,0x890085431e0b,0x980093441e0c,0x9e0098441e0d,0xa4009d441e0e,0xaa00a2441e0f,0xab00a3441f0f,0xb100a8441f10,0xbe00b4451f11,0xc400b9451f12,0xcb00be451f13,0xd100c3451f14,0xd700c8451f15,0xdd00cd451f16,0xe400d3452017,0xeb00d8452018,0xf100dd452019,0xf700e245201a,0xfe00e745201b,0x10400eb45201c,0x10a00f045201d,0x11100f545201e,0x11200f745211e,0x11800fb45211f,0x11f0100452120,0x1250104452121,0x12c0109452122,0x132010d452123,0x12e0109442123,0x134010d442124]
  | 15 => #[0x13b0112442125,0x13c0114442225,0x1430118442226,0x1460119432227,0x14c011d432228,0x1530122432229,0x14f011e422229,0x156012242222a,0x15c012642222b,0x15e012942232b,0x161012a41232c,0x168012e41232d,0x16b012f40232e,0x172013340232f,0x17501343f2330,0x17c01383f2331,0x17a01383e2431,0x181013c3e2432,0x184013d3d2433,0x18b01413d2434,0x187013d3c2434,0x18b013e3b2435,0x19201423b2436,0x19001433a2536,0x19701473a2537,0x1910140392437,0x1940144392537,0x19b0148392538,0x1970145382538,0x19b0146372539,0x19f014736253a,0x1a1014b36263a,0x19d014835263a,0x19b014435253a,0x1a5014c35263b,0x1a5014a33263c,0x1a1014732263c,0x1a6014931263d,0x1a2014630263d,0x1a4014a30273d,0x1a101472f273d,0x1a9014b2f273e,0x1a501482e273e,0x1a101452d273e,0x19d01422c273e,0x1a601472c273f,0x1a8014b2c283f,0x1a501482b283f,0x1a101452a283f,0x19d014229283f,0x199013f28283f,0x198014027293f,0x195013c27283f,0x194013d26293f,0x190013925293f,0x18c013624293f,0x183013024293e,0x17f012d23293e,0x1820131232a3e,0x17e012d222a3e,0x1750127222a3d,0x1700124212a3d,0x167011d212a3c,0x163011a202a3c]
  | 16 => #[0x165011d202b3c,0x15c0117202b3b,0x1590113202a3b,0x15701131f2b3b,0x14d010c1f2b3a,0x14301041f2b39,0x13900fd1f2b38,0x13c01001f2c38,0x13200f91f2c37,0x12800f11f2c36,0x11d00e91f2c35,0x11200e01f2c34,0x10700d81f2c33,0xfc00cf1f2c32,0xff00d21f2d32,0xf300c81f2d31,0xee00c5202d30,0xe200bb202d2f,0xd600b0202d2e,0xd000ad212d2d,0xc300a1212d2c,0xc600a4212e2c,0xb80099212e2b,0xbe009e222d2b,0xb30095222e2a,0xa40088222e29,0xae0091232e29,0x9f0084232e28,0x8f0075232e27,0x890071242e26,0x780061242e25,0x72005c252e24,0x60004c252f23,0x6e005a262f23,0x550042262e22,0x590046262f22,0x520040272f21,0x330023272f20,0x28001a282f1f,0x1a000e292f1e,0x292f1d,0x2a2f1c,0x2b2f1b,0x2b2f1a,0x2b301a,0x2c3019,0x2c2f18,0x2c3018,0x2d3017,0x2e3017,0x2e3016,0x2e3015,0x2f3015,0x303014,0x303013,0x313012,0x323011,0x323010,0x33310f,0x34310f,0x34300e,0x34310d,0x35310d,0x36310c]
  | 17 => #[0x36310b,0x37310a,0x383109,0x383108,0x393107,0x3a3107,0x3a3106,0x3a3105,0x3b3105,0x3c3104,0x3c3103,0x3c3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0x380038413201,0x3a003a413202,0x520051423203,0x650064433204,0x6a0069433205,0x760075443205,0x7b007a443206,0x850084453306,0x8b0089453307,0x990097463308,0x9e009c463309,0xac00a947330a,0xb900b548330b,0xbe00ba48330c,0xcb00c649330d,0xd000cb49330e,0xd600d14a330e,0xdc00d64a330f,0xe200dc4b330f,0xe800e14b3310,0xf300ec4c3311,0xfe00f64d3312,0x10300fb4d3313,0x10e01054e3414,0x114010a4e3415,0x119010e4f3415,0x11f01134f3416,0x129011d503417,0x12f0121503418,0x139012a513419,0x13f012f51341a,0x143013352341a,0x149013852341b,0x153014053341c,0x159014553341d,0x162014d54341e,0x169015354351f,0x16d015655351f,0x172015a553420,0x173015b553520,0x17c0163563521,0x1820167563522,0x188016c563523,0x18c016f573523,0x1920173573524,0x1980178573525]
  | 18 => #[0x1a1017f583526,0x1a70183583527,0x1b1018b593528,0x1b7018f593529,0x1be019559362a,0x1c101975a362a,0x1c6019a5a352b,0x1c7019b5a362b,0x1ce019f5a362c,0x1d701a65b362d,0x1dd01aa5b362e,0x1e301ae5b362f,0x1ea01b25b3630,0x1f001b55b3631,0x1f901bb5c3632,0x20001bf5c3633,0x20601c25c3634,0x20801c55c3734,0x20e01c85c3735,0x21501cc5c3736,0x21b01cf5c3737,0x21901cd5b3737,0x21f01d15b3738,0x22601d45b3739,0x22d01d75b373a,0x22a01d55a373a,0x23201db5a383b,0x23701dd59383c,0x23e01e059383d,0x23b01de58383d,0x24001e057383e,0x23d01de56383e,0x23b01dc55383e,0x24201df55383f,0x24001de54383f,0x24101e154393f,0x23f01df53393f,0x23c01dd52393f,0x23a01db51393f,0x23801da50393f,0x23501d84f393f,0x23301d64e393f,0x22901d04d393e,0x22601ce4c393e,0x22601cf4b3a3e,0x22101ca4a393e,0x21c01c94a3a3d,0x21901c7493a3d,0x21701c5483a3d,0x20f01c1483a3c,0x20c01bf473a3c,0x20a01bd463a3c,0x20201b8463a3b,0x20001b6453a3b,0x1f801b1453a3a,0x1f501af443a3a,0x1f301ad433a3a,0x1eb01a8433a39,0x1e801a5423a39,0x1e001a1423a38,0x1de019e413a38,0x1d60199413a37,0x1d30196403a37,0x1cb0191403a36]
  | 19 => #[0x1cd0193403b36,0x1c901903f3b36,0x1c001893f3a35,0x1c1018b3f3b35,0x1be01883e3b35,0x1b601823e3b34,0x1ab01793d3b33,0x1a301743d3b32,0x19f01703c3b32,0x197016a3c3b31,0x18f01643c3b30,0x18b01613b3b30,0x183015b3b3b2f,0x17b01543b3b2e,0x17701513a3b2e,0x16f014a3a3b2d,0x1620140393b2c,0x15a0139393b2b,0x1520132393b2a,0x149012b393b29,0x1450127383b29,0x13d0121383c28,0x135011a383c27,0x1330119383b27,0x12c0113383c26,0x123010b383c25,0x11500ff373c24,0x10c00f7373c23,0x10300ef373c22,0xf900e7373c21,0xf000df373c20,0xe700d6373c1f,0xdd00cd373c1e,0xd300c5373c1d,0xc900bb373c1c,0xbf00b2373c1b,0xb400a8373c1a,0xa9009e373c19,0x9e0094373c18,0x920089373c17,0x86007d373c16,0x84007c383c15,0x770070383c14,0x6a0063383c13,0x5a0054383c12,0x5a0055393c11,0x490045393c10,0x340030393c0f,0xe000b393c0e,0x1d001a3a3d0d,0x3a3d0c,0x3a3c0b,0x3a3d0a,0x3b3d0a,0x3b3c09,0x3b3d08,0x3c3d07,0x3c3d06,0x3d3d05,0x3d3d04,0x3d3d03,0x3e3d02,0x3e3d01,0x9e009c453e0a]
  | 20 => #[0xb300b0463e0c,0xc000bd473e0d,0xd300cf483e0f,0xe000da493e10,0xe600e0493e11,0xf200eb4a3e12,0xfe00f64b3e13,0x10901014c3e14,0x10f01064c3e15,0x11a01104d3e16,0x12001164d3e17,0x12b01204e3e18,0x13601294f3e19,0x1400133503e1a,0x1470138503e1b,0x1510141513e1c,0x15b014a523e1d,0x161014f523e1e,0x1750161543e20,0x1890171563e22,0x27902116d3d3e,0x27f02136d3d3f,0x27d02126c3d3f,0x27b02116b3d3f,0x273020d6a3d3e,0x2650206673d3d,0x25d0201663d3c,0x1fe01c65b3c32,0x1f401bf5a3c31,0x1eb01b9593c30,0x1e201b2583c2f,0x1d801ab573c2e,0x1cf01a4563c2d,0x1c5019c553c2c,0x1be0198553c2b,0x1bb0195543c2b,0x1b50190543c2a,0x1b1018d533c2a,0x1ab0188533c29,0x1a10180523c28,0x1970178513c27,0x18d0170503c26,0x186016b503c25,0x17c01624f3c24,0x17201594e3c23,0x16701514d3c22,0x161014b4d3c21,0x14f013c4c3c1f,0x14b01384b3c1f,0x1150108483b19,0xfb00f1473b16,0xf600ec463b16,0xef00e6463b15,0xe200da453b14,0xdb00d3453b13,0xd400cd453b12,0xc600c0443b11,0xbf00ba443b10,0xb800b3443b0f,0xb100ac433b0f,0xa900a5433b0e,0xa2009e433b0d,0x92008f423b0c,0x8a0087423b0b]
  | 21 => #[0x820080423b0a,0x70006e413b09,0x680066413b08,0x5f005e413b07,0x570056413b06,0x4f004f413b05,0x3d003c403b05,0x320032403b04,0x270027403a03,0x1c001c403b02,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3f3a04,0x1b001a3f3a05,0x2d002c3f3a06,0x3b003a3f3a07,0x4800463f3a08,0x5300513f3a09,0x5e005b3f3a0a,0x6800653f3a0b,0x72006f3f3a0c,0x7c00783f3a0d,0x8500813f3a0e,0x8e00893f3a0f,0x9700913f3910,0xa0009a3f3a11,0xa900a23f3a12,0xb100aa3f3913,0xc100b9403914,0xca00c1403915,0xd200c8403916,0xda00cf403917,0xe200d7403918,0xe800dc413918,0xef00e3413919,0xf700ea41391a,0xff00f141391b,0x10c00fc42391c,0x113010342391d,0x11b010942391e,0x127011443391f,0x12e011b433920,0x13a0125443921,0x141012b443922,0x141012a443822,0x14c0134453823,0x153013a453824,0x15e0143463825,0x1660149463826,0x1700152473827,0x1780157473828,0x17b015b483828,0x1820160483829,0x18d016949382a,0x194016e49382b,0x19701714a382b,0x19e01764a382c,0x1a9017e4b382d,0x1b001834b382e,0x1b301864c382e]
  | 22 => #[0x1b201844c372e,0x1bd018e4d382f,0x1c401924d3830,0x1c301904d3730,0x1cd01984e3731,0x1d6019f4f3732,0x1e001a5503733,0x1ea01ac513734,0x1f401b2523735,0x1fd01b9533736,0x20001bb543736,0x20701bf543737,0x20901c1553737,0x21001c5553738,0x20f01c2553638,0x21101c4563638,0x21801c7563639,0x21a01c9573639,0x22401cf58363a,0x22d01d459363b,0x22f01d55a363b,0x23201d75b363b,0x23901da5b363c,0x23b01dc5c363c,0x24201de5c363d,0x24401e05d363d,0x24201dd5d353d,0x24601e25e363d,0x24501de5e353d,0x24d01e25f353e,0x25001e460353e,0x25201e561353e,0x25901e761353f,0x25b01e962353f,0x25d01ea63353f,0x25b01e663343f,0x25f01eb64353f,0x25e01e764343f,0x26001e865343f,0x26201ea66343f,0x25c01e866343e,0x25a01e466333e,0x25c01e567333e,0x25601e367333d,0x25001e167333c,0x24901df67333b,0x24201da67323a,0x23b01d8673239,0x23501d6673238,0x23301d4663238,0x22d01d2663237,0x22701d0663236,0x22401ce653236,0x21d01c8653135,0x21701c6653134,0x21401c4643134,0x20e01c1643133,0x20801bf643132,0x20601bd633132,0x20001ba633131,0x1f701b5623130,0x1f101b262312f,0x1f001b062302f,0x1ee01b061312f]
  | 23 => #[0x1e801ad61312e,0x1e101a761302d,0x1de01a560302d,0x1d801a260302c,0x1d0019c5f302b,0x1c701965e302a,0x1c101935e3029,0x1be01905d3029,0x1b8018d5d3028,0x1af01865c3027,0x1ae01855c2f27,0x1a901835c3026,0x1a601805b3026,0x19f017a5b2f25,0x19601745a2f24,0x18d016d592f23,0x1840166582f22,0x17e0162582f21,0x17b015f572f21,0x175015a572f20,0x16c0153562f1f,0x166014f562f1e,0x162014a552e1e,0x15d0147552f1d,0x1590143542f1d,0x153013e542e1c,0x14d013a542e1b,0x1490136532e1b,0x1430132532e1a,0x13a0129522e19,0x1300121512e18,0x1260118502e17,0x1200113502e16,0x11c010f4f2e16,0x116010a4f2e15,0x10c01014e2e14,0x10b01004e2d14,0x10100f84d2e13,0xfc00f34d2e12,0xf600ed4c2d12,0xf000e84c2d11,0xeb00e34b2d11,0xe500de4b2d10,0xda00d44a2d0f,0xce00c9492d0e,0xc900c4492d0d,0xbd00b8482d0c,0xb000ac472d0b,0xaa00a7472d0a,0xa300a0462d0a,0x9d009a462c09,0x980096462c08,0x8f008d452c08,0x80007e442c07,0x7a0079442c06,0x6a0069432c05,0x640064432c04,0x570056422c04,0x510051422c03,0x390039412c02,0x380038412c01,0xf000f402c01,0x402c00,0x3f2c00]
  | 24 => #[0x3f2b00,0x3e2b01,0x3d2b02,0x3d2b03,0x3c2b03,0x3c2b04,0x3b2b05,0x3b2b06,0x3a2b07,0x3a2b08,0x392a08,0x392b09,0x382b0a,0x382a0a,0x382a0b,0x372a0c,0x362a0d,0x362a0e,0x352a0f,0x352a10,0x342a11,0x342a12,0x332913,0x332914,0x322915,0x322916,0x1b0012322917,0x312917,0x1e0014312918,0x400034312919,0x42003530291a,0x3f003230281a,0x58004a30291b,0x6a005a30291c,0x5800492f281c,0x6b005a2f281d,0x7a00682f281e,0x8900752f281f,0x8c00772e2820,0x9900832e2821,0xa6008e2e2822,0xb200992e2823,0xbd00a32e2824,0xb300982d2724,0xbf00a22d2725,0xca00ac2d2726,0xd400b42d2727,0xdf00bd2d2728,0xe900c52d2729,0xf300cd2d272a,0xf100cb2d262a,0xfa00d22d262b,0x10400da2d262c,0x10d00e12d262d,0x11700e82d262e,0x12000ef2d262f,0x12900f52d2630,0x12600f22d2530,0x13701002e2631,0x13400fd2e2531,0x13d01032e2532,0x14501092e2533,0x15301132f2534,0x15b01182f2535]
  | 25 => #[0x15801152f2435,0x1670121302536,0x165011d302436,0x16d0122302437,0x179012b312438,0x181012f312439,0x1850132322439,0x18d013732243a,0x18e013633233a,0x196013933233b,0x19a013c34233b,0x1a5014335233c,0x1a8014636233c,0x1b0014936233d,0x1ad014436223d,0x1b1014737223d,0x1b4014938223d,0x1bb014c38223e,0x1bf014f39223e,0x1c201513a223e,0x1bf014c3a213e,0x1ca01503b213f,0x1cd01523c213f,0x1d001543d213f,0x1d401563e213f,0x1d701583f213f,0x1d401523f203f,0x1d7015440203f,0x1da015641203f,0x1dd015742203f,0x1e0015943203f,0x1dd0153431f3f,0x1df0154441f3f,0x1d90152441f3e,0x1dc0154451f3e,0x1df0155461f3e,0x1db0155471f3d,0x1d8014f471e3d,0x1db0150481e3d,0x1d5014f481e3c,0x1d80150491e3c,0x1da01514a1e3c,0x1d401504a1e3b,0x1d701514b1e3b,0x1d4014a4b1d3b,0x1ce01494b1d3a,0x1d1014b4c1d3a,0x1cb01494c1d39,0x1ce014b4d1d39,0x1c8014a4d1d38,0x1cb014b4e1d38,0x1c5014a4e1d37,0x1c301434e1c37,0x1bd01424e1c36,0x1c001434f1c36,0x1ba01424f1c35,0x1b401414f1c34,0x1b70142501c34,0x1b20141501c33,0x1af013b501b33,0x1a9013a501b32,0x1a40139501b31,0x1a7013a511b31,0x1a10139511b30]
  | 26 => #[0x19c0138511b2f,0x1960137511b2e,0x18f012f511a2d,0x189012e511a2c,0x184012d511a2b,0x17e012c511a2a,0x1770124511929,0x179012a511a29,0x1730129511a28,0x1710123511928,0x16c0122511927,0x1670120511926,0x162011f511925,0x159011b501924,0x1530119501923,0x1520114501823,0x14c0113501822,0x1470111501821,0x142010f501820,0x139010a4f181f,0x13401084f181e,0x12f01064f181d,0x12501004e181c,0x12400fc4e171c,0x11f00fa4e171b,0x11a00f84e171a,0x11500f44d171a,0x11000f14d1719,0x10b00ef4d1718,0x10100e74c1717,0xfc00e54c1716,0xf700e24c1715,0xf200dd4b1715,0xec00d84b1614,0xe700d54b1613,0xdd00cc4a1612,0xd800c94a1611,0xcd00c0491610,0xc800bd49160f,0xc800bc49150f,0xbd00b348160e,0xb100a847150d,0xac00a447150c,0x9f009946150b,0x9b009546150a,0x8d0089451509,0x890085451508,0x7a0078441507,0x7a0077441407,0x760074441406,0x660064431405,0x620061431404,0x530052421404,0x4f004f421403,0x380038411402,0x380038411401,0xd000d401401,0x401400,0x3f1400,0x3f1300,0x3e1300,0x3e1301,0x3d1302,0x3c1303]
  | 27 => #[0x3c1304,0x3b1304,0x3b1305,0x3a1306,0x3a1307,0x391307,0x391208,0x381208,0x381209,0x37120a,0x36120b,0x36120c,0x35120d,0x35110d,0x34120e,0x34120f,0x33110f,0x331110,0x321111,0x311112,0x301113,0x301114,0x2f1115,0x2f1015,0x2e1016,0x2e1017,0x2d1017,0x2c1018,0x2c1019,0x2b101a,0x2a101b,0x2a101c,0x29101c,0x290f1c,0x290f1d,0x280f1e,0x270f1f,0x270f20,0x260f20,0x260f21,0x250e21,0x250f22,0x250f23,0x240e23,0x240e24,0x230e24,0x230e25,0x220e25,0x220e26,0x210e27,0x210e28,0x200d28,0x200d29,0x1f0d2a,0x1f0d2b,0x1e0d2b,0x1e0d2c,0x1d0d2c,0x1d0d2d,0x1c0d2e,0x1c0c2e,0x1c0c2f,0x1b0c2f,0x1b0c30]
  | 28 => #[0x1a0c30,0x1a0c31,0x190c31,0x190b31,0x190b32,0x190b33,0x180b33,0x180b34,0x170b34,0x170b35,0x170b36,0x170a36,0x160a37,0x160a38,0x160a39,0x160939,0x150a39,0x15093a,0x15093b,0x15093c,0x15083c,0x15083d,0x3a000916083e,0x16073e,0x3f000917073f,0x17063f,0x1c000118063f,0x3c000819063f,0x50000e1a063f,0x1a053f,0x3200051b053f,0x48000a1c053f,0x1c043f,0x1600001d043f,0x1d043e,0x1a00011e043e,0x3a00061f043e,0x1e00011f043d,0x20033d,0x21033d,0x21033c,0x22033c,0x23023c,0x23033b,0x29000324033b,0x24023b,0x25023b,0x25023a,0x26023a,0x260239,0x270239,0x270139,0x280138,0x290138,0x290137,0x2a0137,0x2b0136,0x2b0036,0x2c0135,0x2c0035,0x2c0034,0x2d0034,0x2e0033,0x2f0033]
  | 29 => #[0x2f0032,0x2f0031,0x300031,0x310030,0x31002f,0x32002f,0x33002e,0x33002d,0x34002d,0x34002c,0x35002b,0x36002a,0x360029,0x370029,0x380027,0x54000d3e0119,0x50000d3e0118,0x4b000d3e0117,0x5b000e3f0117,0x56000e3f0116,0x52000e3f0115,0x4e000e3f0114,0x4a000e3f0113,0x45000e3f0112,0x63001d400212,0x5e001d400211,0x5a001d400210,0x55001d40020f,0x50001d40020e,0x4c001d40020d,0x4c002a40030c,0x47002a40030b,0x3d001d40020a,0x41002940030a,0x3c0028400309,0x360026400308,0x310024400307,0x2b0022400306,0x25001e400305,0x20001d400404,0x190017400403,0x120011400402,0xa0009400401,0x400400,0x3f0400,0x3f0401,0x3f0502,0x3f0503,0x3e0503,0x3e0504,0x3e0505,0x3e0506,0x3d0507,0x3d0607,0x3d0608,0x3d0609,0x3c060a,0x3c060b,0x3b060c,0x3b060d,0x3b060e,0x3a060e,0x3a060f,0x3a070f]
  | 30 => #[0x390710,0x390711,0x390712,0x380712,0x380713,0x380714,0x370714,0x370815,0x360816,0x360817,0x350818,0x350819,0x340819,0x34081a,0x33081b,0x33081c,0x32091c,0x32091d,0x32091e,0x31091e,0x31091f,0x30091f,0x300920,0x2f0921,0x2e0a22,0x2e0923,0x2d0a23,0x2d0a24,0x2c0a25,0x2b0a25,0x2b0a26,0x2a0a27,0x3900142a0b28,0x130002290b28,0x380013290b29,0x100001280b29,0x380012280b2a,0xf0001270b2a,0x380011270b2b,0x100001260b2b,0x390011260b2c,0x110001250b2c,0x3a0011250b2d,0x140002240b2d,0x4e001d240c2e,0x50001e230c2f,0x3a0011220c2f,0x52001e220c30,0x54001f210c31,0x63002a210d31,0x66002b200d32,0x68002c1f0d33,0x5900221e0d33,0x6b002d1e0d34,0x5c00231d0d34,0x6e002e1d0d35,0x6000241c0d35,0x72002f1c0d36,0x7200311b0e36,0x82003b1b0e37,0x7600321a0e37,0x7a0034190e38,0x7e0035180e39,0x8a0040180f39]
  | 31 => #[0x820037170e3a,0x8e0041170f3a,0x83003a160f3a,0x920043160f3b,0x87003c150f3b,0x960045150f3c,0x98004814103c,0x8d004013103c,0x9c004a13103d,0x92004212103d,0xa1004b12103e,0x97004511103e,0xa2004e11113e,0xa7005110113f,0xb1005a10123f,0xbb006310133f,0xad005a10133e,0xb6006310143e,0xa8005910143d,0xb1006011143d,0xb9006911153d,0xab005f11153c,0xb4006612153c,0xa6005c12153b,0xb7006b13163b,0xa9006113163a,0xa1005913153a,0xa3005e141639,0x940053141638,0x9e005c151638,0x960058151737,0x910055161736,0x800048161735,0x8b0051171735,0x790044171734,0x86004e181734,0x730040181733,0x7c0048181833,0x760044191832,0x610034191831,0x7000401a1831,0x7d004b1b1831,0x69003c1b1830,0x6300381c182f,0x5d00341d182e,0x65003c1d192e,0x4e00291d192d,0x5f00381e192d,0x4600241e192c,0x5900341f192c,0x53003020192b,0x36001920192a,0x39001d211a29,0x4f002f221a29,0x23000c221928,0x310017221a28,0x280011231a27,0x1d000a241a26,0xc0002251a25,0x261a24,0x160007261b24,0x271b23,0x271b22,0x281b22]
  | 32 => #[0x281b21,0x291b21,0x291b20,0x2a1b1f,0x2b1b1e,0x2c1b1d,0x2c1c1c,0x2d1c1c,0x2d1c1b,0x2e1c1a,0x2f1c19,0x301c18,0x301c17,0x311c17,0x311c16,0x321c15,0x321d15,0x321d14,0x331d14,0x331d13,0x341d12,0x351d11,0x351d10,0x361d10,0x361d0f,0x371d0e,0x371d0d,0x371e0d,0x381e0c,0x391e0b,0x391e0a,0x3a1e0a,0x3a1e09,0x3a1e08,0x3b1e08,0x3b1e07,0x3c1e06,0x3c1e05,0x3c1f05,0x3d1f04,0x3d1f03,0x3e1f02,0x3e1f01,0x3f1f01,0x3f1f00,0x401f00,0xe000e401f01,0xe000e402001,0x390039412002,0x3e003e412003,0x440043412004,0x5b0059422005,0x60005f422006,0x660064422007,0x6d006a422008,0x780076432008,0x7e007b432009,0x84008143210a,0x8b008643210b,0x9a009544210c,0xa0009a44210d,0xa6009f44210e,0xac00a544210f,0xb200aa442110]
  | 33 => #[0xc000b6452111,0xc700bc452212,0xcd00c1452213,0xd300c7452214,0xd900cc452215,0xe000d1452216,0xe600d6452217,0xec00db452218,0xf300e0452219,0xf400e1452319,0xfa00e645231a,0x10100eb45231b,0x10700f045231c,0x10e00f545231d,0x11400fa45231e,0x11b00ff45231f,0x1210104452320,0x129010a452421,0x130010f452422,0x1360114452423,0x1320110442423,0x1390114442424,0x13f0119442425,0x146011d442426,0x149011e432427,0x1510125432528,0x158012a432529,0x1560127432429,0x1540126422529,0x15b012b42252a,0x162012f42252b,0x165013041252c,0x16c013441252d,0x171013940262e,0x178013d40262f,0x176013a40252f,0x17b013e3f2630,0x18201423f2631,0x17e013f3e2631,0x18501433e2632,0x18801443d2633,0x18f01483d2634,0x18b01453c2634,0x18e01483c2734,0x19101493b2735,0x198014d3b2736,0x195014a3a2736,0x19c014e3a2737,0x198014b392737,0x1a0014f392738,0x19c014c382738,0x19e0150382838,0x1a20151372839,0x1a6015336283a,0x1a2015035283a,0x1aa015435283b,0x1a6015134283b,0x1a2014e33283b,0x1aa015233283c,0x1ad015633293c,0x1a9015332293c,0x1a7014f32283c,0x1ad015531293d,0x1a9015230293d]
  | 34 => #[0x1a6014f2f293d,0x1ae01532f293e,0x1aa01502e293e,0x1a6014d2d293e,0x1a901512d2a3e,0x1a5014e2c2a3e,0x1ad01532c2a3f,0x1aa01502b2a3f,0x1a6014d2a2a3f,0x1a2014a292a3f,0x1a1014b282b3f,0x19e0147282a3f,0x19d0147272b3f,0x1990144262b3f,0x1950141252b3f,0x191013e242b3f,0x1890138242b3e,0x18b013c242c3e,0x1870138232c3e,0x1830135222c3e,0x17a012f222c3d,0x176012b212c3d,0x16c0125212c3c,0x16a0124202d3c,0x161011d202d3b,0x15c01191f2d3b,0x15301121f2d3a,0x149010b1f2d39,0x14b010e1f2e39,0x14101071f2e38,0x13f01041f2d38,0x13700ff1f2e37,0x12d00f71f2e36,0x12200ef1f2e35,0x11700e71f2e34,0x10c00de1f2e33,0x10f00e11f2f33,0x10100d51f2e32,0x10400d81f2f32,0xf800ce1f2f31,0xf300ca202f30,0xe700c1202f2f,0xdb00b6202f2e,0xd500b2212f2d,0xc800a7212f2c,0xcb00aa21302c,0xbd009e21302b,0xc300a3222f2b,0xb8009a22302a,0xaa008e223029,0xb20096233029,0xa40089233028,0x95007b233027,0x8f0077243026,0x7d0067243025,0x770062253024,0x660053253123,0x740060263123,0x5c0049263022,0x5f004d263122,0x590047273121,0x3d002d273120,0x33002528311f,0x29001b29311e]
  | 35 => #[0x1000129311d,0x2a311c,0x2b311b,0x2b311a,0x2c3119,0x2c3118,0x2c3218,0x2d3217,0x2e3217,0x2e3216,0x2e3215,0x2f3215,0x303214,0x303213,0x313212,0x323211,0x323210,0x33320f,0x34320f,0x34320e,0x34330d,0x35330d,0x36330c,0x36330b,0x37330a,0x383309,0x383308,0x393307,0x3a3307,0x3a3306,0x3a3305,0x3b3305,0x3c3304,0x3c3303,0x3d3302,0x3e3301,0x3e3300,0x3f3400,0x403400,0xf000f403401,0x380038413401,0x3a003a413402,0x520051423403,0x650065433404,0x6a006a433405,0x760075443405,0x7b007a443406,0x860084453406,0x8b0089453407,0x990097463408,0x9f009c463409,0xac00aa47350a,0xb900b648350b,0xb900b648340b,0xbf00bb48350c,0xcb00c749350d,0xd100cc49350e,0xd700d24a350e,0xdd00d74a350f,0xe300dd4b350f,0xe800e24b3510,0xf300ed4c3511,0xfe00f74d3512,0x10400fc4d3513]
  | 36 => #[0x10f01064e3514,0x115010a4e3515,0x119010f4f3515,0x11f01144f3516,0x12a011e503617,0x1300123503618,0x13a012b513519,0x13a012c513619,0x140013151361a,0x144013552361a,0x14a013a52361b,0x154014253361c,0x15a014753361d,0x164014f54361e,0x16a015454361f,0x16d015855361f,0x173015c553620,0x17d0164563621,0x1830169563622,0x189016d563623,0x18c0170573623,0x1930175573624,0x19a017b573725,0x1a30182583726,0x1a90186583727,0x1b3018e593728,0x1b90192593729,0x1bf019659372a,0x1c201995a372a,0x1c8019d5a372b,0x1cf01a15a372c,0x1d801a85b372d,0x1de01ac5b372e,0x1e501b05b372f,0x1ec01b65b3830,0x1eb01b45b3730,0x1f301ba5b3831,0x1fc01c05c3832,0x20201c45c3833,0x20901c75c3834,0x20f01cb5c3835,0x21601ce5c3836,0x21d01d25c3837,0x21a01d05b3837,0x22101d35b3838,0x22701d75b3839,0x22901d95b3939,0x23001dd5b393a,0x22d01db5a393a,0x23401de5a393b,0x23801e059393c,0x23f01e359393d,0x23d01e158393d,0x24101e357393e,0x23f01e156393e,0x24101e4563a3e,0x23d01df55393e,0x24501e6553a3f,0x24301e4543a3f,0x24001e2533a3f,0x23e01e0523a3f,0x23c01de513a3f,0x23901dd503a3f,0x23701db4f3a3f]
  | 37 => #[0x23401d94e3a3f,0x22b01d34d3a3e,0x22801d14c3a3e,0x22701d24b3b3e,0x22301cd4a3a3e,0x21d01cc4a3b3d,0x21b01ca493b3d,0x21801c8483b3d,0x21101c4483b3c,0x20e01c1473b3c,0x20b01bf463b3c,0x20401bb463b3b,0x20101b8453b3b,0x1fa01b4453b3a,0x1f701b1443b3a,0x1f401af433b3a,0x1ec01aa433b39,0x1ea01a8423b39,0x1e201a3423b38,0x1df01a0413b38,0x1d7019b413b37,0x1d40199403b37,0x1ce0196403c36,0x1cb01923f3c36,0x1c3018d3f3c35,0x1bf018a3e3c35,0x1b801843e3c34,0x1ac017b3d3c33,0x1a401763d3c32,0x1a001723c3c32,0x198016c3c3c31,0x19001663c3c30,0x18c01633b3c30,0x184015c3b3c2f,0x17c01563b3c2e,0x17801523a3c2e,0x170014c3a3c2d,0x1630141393c2c,0x15b013b393c2b,0x1530134393c2a,0x14a012d393c29,0x1460128383c29,0xfb00e8373d21,0xe800d7373d1f,0xde00cf373d1e,0xd400c6373d1d,0xca00bd373d1c,0xc000b3373d1b,0xb500a9373d1a,0xaa009f373d19,0x9f0095373d18,0x93008a373d17,0x87007e373d16,0x85007d383d15,0x780071383d14,0x6a0064383d13,0x5b0055383d12,0x5b0056393d11,0x4a0046393d10,0x360031393d0f,0x12000f393d0e,0x3a3d0b,0x3b3d09,0x980096453d09]
  | 38 => #[0xa600a4463d0a,0xba00b7473d0c,0xd900d4493d0f,0xeb00e54a3d11,0xf700f04b3d12,0x10200fb4c3d13,0x113010a4d3d15,0x124011a4e3d17,0x12f01234f3d18,0x13a012d503d19,0x14a013b513d1b,0x1540144523d1c,0x15e014d533d1d,0x1640152533d1e,0x1690157543e1e,0x16f015c543e1f,0x1780163553d20,0x183016d563e21,0x18c0174573d22,0x1a60189593e25,0x1af01915a3e26,0x1b801995b3e27,0x1cb01a75d3e29,0x1db01b35e3e2b,0x1e401ba5f3e2c,0x1ed01c0603e2d,0x1f601c7613e2e,0x20f01d8633e31,0x21701de643e32,0x22001e4653e33,0x22901e9663e34,0x27b02136a3e3f,0x270020d683e3e,0x26c0209673d3e,0x2630204663d3d,0x2650207663e3d,0x25a0200653d3c,0x25c0203653e3c,0x25101fb643d3b,0x24601f4623d3a,0x23d01ef613d39,0x23401ea603d38,0x23101e85f3d38,0x22b01e45f3d37,0x22801e25e3d37,0x22101de5e3d36,0x21601d65c3d35,0x20f01d25c3d34,0x20c01d05b3d34,0x20601cc5b3d33,0x20301ca5a3d33,0x1fa01c3593d32,0x1f301bf593d31,0x1f001bc583d31,0x1e701b6573d30,0x1e001b1573d2f,0x1dd01ae563d2f,0x1d601aa563d2e,0x1d301a7553d2e,0x1cd01a3553d2d,0x1ca01a0543d2d,0x1c3019b543d2c,0x1b90193533d2b,0x1af018c523d2a]
  | 39 => #[0x1a50184513d29,0x19f017f513d28,0x19b017b503d28,0x1950176503d27,0x19101734f3d27,0x18a016e4f3d26,0x18001654e3d25,0x17901604e3d24,0x176015d4d3d24,0x16f01574d3d23,0x164014d4c3c22,0x164014e4c3d22,0x15e01484c3d21,0x152013e4b3c20,0x14801354a3d1f,0x140012f4a3c1e,0x13c012b493c1e,0x1350125493c1d,0x12e011f493c1c,0x1230115483c1b,0x117010a473c1a,0x1100104473c19,0x10400f9463c18,0xfd00f3463c17,0xf100e7453c16,0xea00e1453c15,0xd500ce443c13,0xce00c7443c12,0xc000ba433c11,0xb800b3433c10,0xa2009d423c0e,0x9a0096423c0d,0x81007e413c0b,0x780076413c0a,0x470046403c06,0x990094403b0f,0xa1009c403b10,0xa1009b403a10,0xaa00a4403b11,0xb200ac403b12,0xba00b3403a13,0xd100c8413a15,0xd900cf413a16,0xe000d6413a17,0xee00e3423a18,0xf600e9423a19,0xfd00f0423a1a,0x10a00fc433a1b,0x1110102433a1c,0x1190109433a1d,0x1250113443a1e,0x12c011a443a1f,0x1340120443a20,0x1380124453a20,0x13f012a453a21,0x1460130453a22,0x14b0134463a22,0x152013a463a23,0x1590140463a24,0x15c0142473924,0x1640149473a25,0x16f0152483a26,0x16e0151483926,0x179015a493927]
  | 40 => #[0x1800160493928,0x1870165493929,0x18a01684a3929,0x191016d4a392a,0x19501714b392a,0x19c01764b392b,0x1a6017e4c392c,0x1ad01834c392d,0x1b001864d392d,0x1b7018b4d392e,0x1ba018d4e392e,0x1c101924e392f,0x1cb019a4f3930,0x1d501a1503931,0x1df01a8513932,0x1dd01a6513832,0x1e401aa513833,0x1e701ac523833,0x1f101b3533834,0x1f801b7533835,0x1fa01b9543835,0x20401c0553836,0x20601c2563836,0x20d01c6563837,0x21001c8573837,0x21701cb573838,0x21901cd583838,0x22001d1583839,0x22201d3593839,0x22c01d85a383a,0x23501dd5b383b,0x23601dc5c373b,0x23f01e15d373c,0x24101e25e373c,0x24a01e75f373d,0x24c01e860373d,0x25801ee62373e,0x25601ea62363e,0x26801f367363f,0x26601ef67353f,0x26801f068353f,0x26201ee68353e,0x25b01ec68353d,0x25501ea68353c,0x25401e768343c,0x24d01e568343b,0x24701e368343a,0x24101e0683439,0x23201da673437,0x23101d7673337,0x22201d0663335,0x21301c9653333,0x1fc01bc633330,0x19e017b5a3125,0x164014e55311e,0x141013052301a,0x1370127513019,0x12d011e503018,0x11201074e3015,0x392d0a,0x382c0c,0x372c0d,0x362c0f,0x352c11]
  | 41 => #[0x352c12,0x342c13,0x342c14,0x332c15,0x332b15,0x24001b332b16,0x440038322b18,0x59004c322b19,0x5b004d312b1a,0x6c005e312b1b,0x7b006c312b1c,0x7c006b302a1d,0x8c007a302b1e,0x970084302a1f,0xa4008f302a20,0xa700912f2a21,0xb3009b2f2a22,0xbe00a52f2a23,0xc900af2f2a24,0xd400b82f2a25,0xd700ba2e2a26,0xdc00be2f2926,0xe600c72f2927,0xea00c92e2928,0xf300d12e2929,0xfd00d82e292a,0x10300de2f292a,0x10c00e52f292b,0x11600ed2f292c,0x11000e72e292c,0x11400ea2f282c,0x11f00f42f292d,0x12600f82f282e,0x12f00fe2f282f,0x13701052f2830,0x145010f302831,0x14d0115302832,0x156011b302833,0x158011c312733,0x1600121312734,0x1680127312735,0x1750130322736,0x17d0134322737,0x1810138332737,0x1860139332638,0x18a013c342638,0x1920141342639,0x1a9014f36263b,0x1a6014b36253b,0x1ac015237263b,0x1b4015537263c,0x1b1015137253c,0x1b5015438253c,0x1c0015a39253d,0x1c3015c3a253d,0x1c001583a243d,0x1ce01623b253e,0x1cb015d3b243e,0x1ce015f3c243e,0x1d201623d243e,0x1dc01663e243f,0x1df01683f243f,0x1e2016a40243f,0x1e5016842233f]
  | 42 => #[0x1e8016a43233f,0x1eb016c44233f,0x1eb016745223f,0x1ed016946223f,0x1ea016947223e,0x1ec016a48223e,0x1ec016649213e,0x1e6016449213d,0x1e901654a213d,0x1ec01674b213d,0x1e501654b213c,0x1e801674c213c,0x1e501604c203c,0x1e201604d203b,0x1df01604e203a,0x1dc01604f2039,0x1d301594f1f38,0x1d6015a501f38,0x1d00159501f37,0x1ca0158501f36,0x1cd0159511f36,0x1c70158511f35,0x1c10157511f34,0x1bf0151511e34,0x1c20152521e34,0x1bc0151521e33,0x1b60150521e32,0x1b1014e521e31,0x1ab014d521e30,0x1a5014b521e2f,0x1a30146521d2f,0x1a60147531d2f,0x1a10146531d2e,0x19e0144521d2e,0x19b0144531d2d,0x1960143531d2c,0x1920141521d2c,0x1900141531d2b,0x18b0140531d2a,0x187013e521d2a,0x1800137521c29,0x17a0135521c28,0x1750133521c27,0x1700131521c26,0x16a012f521c25,0x165012d521c24,0x15c0128511c23,0x15a0124511b23,0x1550122511b22,0x1500120511b21,0x14a011d511b20,0x1410118501b1f,0x13c0115501b1e,0x12d010c4f1b1c,0x12c01094f1a1c,0x12701074f1a1b,0x12201044f1a1a,0x11800fd4e1a19,0x11300fa4e1a18,0x10900f24d1a17,0x10800f04d1917,0x10400ef4d1a16,0xf900e54c1915,0xf400e24c1914]
  | 43 => #[0xe500d64b1912,0xd500ca4a1910,0xc500bc49180e,0xb900b148180d,0xb500ae48180c,0xa900a347180b,0x970093461809,0x1a0e31,0x190e33,0x190e34,0xd0000180e35,0x3f0012180e36,0x290007170d37,0x4a0016170d38,0x610022170d39,0x650024160d3a,0x78002b160c3c,0x65001f160b3c,0x730027170b3c,0x83002f170b3d,0x910036170b3e,0x80002a170a3e,0x8b0030180a3e,0xa1003c190a3f,0xa3003a1b093f,0xac003b1e083f,0xab003b1f083e,0xa2003320073e,0xab003721073e,0xa1003321073d,0x97002b22063d,0xa0002e23063d,0x9f002f24063c,0xa8003325063c,0x9f003025063b,0xa8003426063b,0x93002726053b,0x9c002a27053b,0x94002727053a,0x9c002b28053a,0x9d002c290539,0x8f00222a0439,0x8700202a0438,0x9100232b0438,0x8900212b0437,0x9200242c0437,0x8a00222c0436,0x9400252d0436,0x9500262e0435,0x7e001a2f0334,0x81001b300333,0x8a001e310333,0x84001d310332,0x7d001b310331,0x670010320231,0x87001e320331,0x8a001f330330,0x6c0011330230,0x65001033022f,0x70001334022f,0x6a001234022e,0x75001435022e,0x6f001335022d,0x79001636022d]
  | 44 => #[0x73001536022c,0x46000636012c,0x4e000837012b,0x48000737012a,0x56000938012a,0x500008380129,0x58000a390128,0x390028,0x530009390127,0x5b000b3a0126,0x3a0026,0x3a0025,0x3b0025,0x3b0024,0x3b0023,0x3c0023,0x3c0022,0x3c0021,0x3d0020,0x3d001f,0x3e001e,0x3e001d,0x3e001c,0x3f001b,0x3f001a,0x3f0019,0x3f0018,0x400017,0x400016,0x400015,0x400014,0x400013,0x380038410010,0x38003841000f,0x38003841000e,0x38003841000d,0x38003841000c,0x38003841000b,0x38003841000a,0x380038410009,0x380038410008,0x380038410007,0x3d0205,0x3d0206,0x3c0308,0x3c0309,0x3b030b,0x3a030d,0x39030f,0x39040f,0x380411,0x370413,0x360415,0x350416,0x350417,0x350517,0x340518,0x330519,0x33051a,0x32051b,0x32051c,0x31061c,0x31061d,0x30061e]
  | 45 => #[0x2f061f,0x2f0620,0x2e0621,0x2d0622,0x2c0623,0x2c0723,0x2c0724,0x2a0725,0x2a0726,0x290727,0x280828,0x270829,0x26082a,0x25082b,0x24082c,0x23082d,0x23092e,0x22092e,0x21092f,0x210930,0x200931,0x1f0931,0x1f0a32,0x1e0a32,0x1e0933,0x1d0a33,0x1c0a34,0x1b0a35,0x1a0a36,0x1300011a0b36,0x1e0003190b37,0x180b37,0x270006180b38,0x170b38,0x2e0008170b39,0x160b39,0x35000a160b3a,0x430010140c3b,0x490012130c3c,0x4f0016120d3c,0x550018110d3d,0x5b001b100d3e,0x6f003a191533,0x6900371a1532,0x5d00301c1530,0x6100351d162f,0x56002e1f162d,0x51002a20162c,0x2a001021162a,0x39001a21172a,0x290010231728,0x20000b241727,0x150005251726,0x261725,0x271724,0x160006271824,0x40000281823,0x2a1820,0x2b181f,0x2c181e,0x2e191b,0x2f191a,0x301919,0x311917]
  | 46 => #[0x321a16,0x341a14,0x341a13,0x351a12,0x361a10,0x371b0f,0x381b0d,0x391b0c,0x3b1b08,0x3e1c03,0x4a0049411d05,0x8f008a431e0c,0x960090431e0d,0xb700ad441f11,0xbe00b3441f12,0xc400b8441f13,0xca00bd441f14,0xd100c2441f15,0xd700c7441f16,0xde00ce442017,0xe500d3442018,0xeb00d8442019,0xf200dd44201a,0xf800e244201b,0xff00e644201c,0x10500eb44201d,0x10c00f044201e,0x10d00f244211e,0x11400f744211f,0x11a00fb442120,0x11c00fc432121,0x1230100432122,0x1290105432123,0x1300109432124,0x132010a422125,0x134010c422225,0x13b0111422226,0x1410115422227,0x13d0112412227,0x1440116412228,0x14b011b412229,0x14e011b40222a,0x155012040222b,0x156012340232b,0x15901233f232c,0x16001273f232d,0x15c01243e232d,0x16301283e232e,0x16a012c3e232f,0x16601293d232f,0x16d012d3d2330,0x17401313d2331,0x17201313c2431,0x17901353c2432,0x17501323b2432,0x17c01363b2433,0x17f01373a2434,0x17b0134392434,0x1830138392435,0x1860139382436,0x188013d382536,0x18c013e372537,0x18a013a372437,0x188013a362537]
  | 47 => #[0x190013f362538,0x18c013c352538,0x1930140352539,0x18f013d342539,0x193013e33253a,0x19a014332263b,0x196014031263b,0x19a014130263c,0x196013e2f263c,0x19e01432f263d,0x19a01402e263d,0x19901412d273d,0x19a013f2b273e,0x196013c2a273e,0x19e01412a273f,0x19a013e29273f,0x191013926283f,0x18d013525283f,0x189013224283f,0x188013323293f,0x184012f22293f,0x17b012922293e,0x177012621293e,0x1750126202a3e,0x16c0120202a3d,0x168011c1f2a3d,0x15e01161f2a3c,0x15901121e2a3c,0x15c01151e2b3c,0x152010e1e2b3b,0x150010b1e2a3b,0x14901071e2b3a,0x14401031d2b3a,0x13900fb1d2b39,0x12f00f41d2b38,0x13200f71d2c38,0x12700ef1d2c37,0x11d00e71d2c36,0x11200de1d2c35,0x10700d51d2c34,0xfb00cc1d2c33,0x10100d21e2c33,0xf600c91e2c32,0xf800cc1e2d32,0xed00c21e2d31,0xe000b81e2d30,0xe700be1f2d30,0xdb00b41f2d2f,0xce00a91f2d2e,0xc900a5202d2d,0xbb009a202d2c,0xbe009d202e2c,0xb60096212d2b,0xaa008c212e2a,0x9b007f212e29,0x95007a222e28,0x7e0066232e26,0x63004e242e24,0x3d002c262f21,0x272f1f,0x282f1e,0x292f1c,0x2a2f1b,0x7b007a443306]
  | 48 => #[0xf800f14c3312,0x10a01004d3414,0x1350126503419,0x14f013d52341c,0x15f014a53341e,0x16e0156543420,0x16f0158543520,0x1790160553521,0x17f0164553522,0x18e0170563524,0x19e017c573526,0x1a40181573527,0x1ae0188583528,0x1b4018c583529,0x1bb019258362a,0x1c3019759352b,0x1c4019959362b,0x1cb019d59362c,0x1d101a159362d,0x1da01a75a362e,0x1e101ab5a362f,0x1e701af5a3630,0x1ee01b35a3631,0x1f401b75a3632,0x1fb01ba5a3633,0x20101be5a3634,0x20201c05a3734,0x20901c45a3735,0x21001c85a3736,0x21601cb5a3737,0x21d01cf5a3738,0x21a01cd593738,0x22101d0593739,0x22801d359373a,0x22e01d858383b,0x22c01d558373b,0x22b01d657383b,0x23201d957383c,0x23601db56383d,0x23401d955383d,0x23901da54383e,0x23601d953383e,0x23b01da52383f,0x23001d44d393f,0x22e01d24c393f,0x22b01d04b393f,0x22401cc4b393e,0x21f01c849393e,0x21e01c9483a3e,0x21c01c648393e,0x21401c3473a3d,0x21101c1463a3d,0x20701ba453a3c,0x20401b8443a3c,0x1fa01b1433a3b,0x1f701af423a3b,0x1f001aa423a3a,0x1ed01a8413a3a,0x1e501a3413a39,0x1e201a0403a39,0x1db019b403a38,0x1d701993f3a38,0x1cc01903e3a37,0x1c4018b3e3a36]
  | 49 => #[0x1c2018a3d3b36,0x1b901833d3a35,0x1b701813c3b35,0x1af017c3c3b34,0x1ab01783b3b34,0x1a301733b3b33,0x19b016d3b3b32,0x19701693a3b32,0x18f01633a3b31,0x187015d3a3b30,0x1830159393b30,0x17b0153393b2f,0x16f0149383b2e,0x1660142383b2d,0x15e013b383b2c,0x1590137373b2c,0x1510130373b2b,0x1480129373b2a,0x1400122373b29,0x13b011e363b29,0x1330118363c28,0x12a0110363c27,0x129010f363b27,0x1210109363c26,0x1180101363c25,0x10f00f9363c24,0x10600f1363c23,0xfd00e9363c22,0xf700e3353c22,0xf300e1363c21,0xea00d8363c20,0xe300d2353c20,0xe000d0363c1f,0xd600c7363c1e,0xc400b6353c1d,0xcc00bd363c1d,0xc100b4363c1c,0xb700aa363c1b,0xac00a0363c1a,0xa00095363c19,0x94008a363c18,0x88007e363c17,0x790071373c15,0x6a0063373c14,0x5a0054373c13,0x480042373c12,0x480043383c11,0x31002d383c10,0xa0007383c0f,0x20001393d0d,0x393d0c,0x3b3d07,0x3c3d05,0xa600a4463e0a,0xba00b7473e0c,0xda00d5493e0f,0xec00e64a3e11,0xf700f14b3e12,0x10300fb4c3e13,0x114010b4d3e15,0x125011a4e3e17,0x13001244f3e18,0x13a012e503e19,0x14b013c513e1b]
  | 50 => #[0x1550145523e1c,0x15f014e533e1d,0x1790164553e20,0x18c0175573e22,0x27702106c3d3e,0x279020f6a3d3f,0x26e020a683d3e,0x1f801c1593c32,0x1ef01bb583c31,0x1e801b6583c30,0x1df01af573c2f,0x1dc01ad563c2f,0x1d501a8563c2e,0x1d201a6553c2e,0x1cc01a1553c2d,0x1c9019e543c2d,0x1c2019a543c2c,0x1b80192533c2b,0x1ae018a523c2a,0x1a40182513c29,0x19e017d513c28,0x19a017a503c28,0x1940175503c27,0x19001724f3c27,0x18a016d4f3c26,0x17f01644e3c25,0x178015f4e3c24,0x175015b4d3c24,0x16e01564d3c23,0x15d01474c3c21,0x14701354a3c1f,0x1100103473b19,0xf000e7453b16,0xe900e0453b15,0xd500cd443b13,0xcd00c7443b12,0xbf00b9433b11,0xb800b3433b10,0xa1009d423b0e,0x990096423b0d,0x80007d413b0b,0x780076413b0a,0x470046403b06,0x980093403a0f,0xa0009b403910,0xa900a3403a11,0xb200ab403a12,0xb900b2403913,0xd000c7413915,0xd800ce413916,0xe000d5413917,0xed00e2423918,0xf500e9423919,0xfc00ef42391a,0x10900fb43391b,0x111010143391c,0x118010843391d,0x124011244391e,0x12b011944391f,0x133011f443920,0x1370123453920,0x13e0129453921,0x146012f453922,0x1490132463822]
  | 51 => #[0x1500138463823,0x157013d463824,0x15b0141473824,0x1620147473825,0x16d0150483826,0x1780159493827,0x17f015e493828,0x1860163493829,0x18901674a3829,0x190016c4a382a,0x194016f4b382a,0x19b01744b382b,0x1a5017c4c382c,0x1ac01814c382d,0x1af01844d382d,0x1b601894d382e,0x1b8018a4e372e,0x1c001904e382f,0x1ca01984f3830,0x1c901964f3730,0x1d2019d503731,0x1dc01a4513732,0x1e301a8513733,0x1e601aa523733,0x1ef01b1533734,0x1f601b5533735,0x1f901b7543735,0x20201bd553736,0x20501bf563736,0x20c01c3563737,0x20e01c5573737,0x21501c9573738,0x21401c6573638,0x21601c8583638,0x21d01cb583639,0x22001cd593639,0x22901d25a363a,0x23401d95c363b,0x23d01dd5d363c,0x24001df5e363c,0x24701e05f353d,0x24901e35f363d,0x24b01e560363d,0x24901e160353d,0x25401e662353e,0x26401eb67343f,0x26601ec68343f,0x26001ea68343e,0x25e01e668333e,0x25801e468333d,0x25201e368333c,0x24c01e168333b,0x24401db68323a,0x23e01d9683239,0x22f01d3673237,0x21f01ca663135,0x21101c3653133,0x1fa01b7633130,0x19c01775a2f25,0x162014b552f1e,0x13f012e522e1a,0x1350125512e19,0x12b011c502e18,0x11101064e2e15]
  | 52 => #[0x3a2a08,0x392b0a,0x382a0c,0x372a0d,0x362a0f,0x352a11,0x352a12,0x342913,0x342914,0x332915,0x1a0011332916,0x3e0032322918,0x540047322919,0x56004831291a,0x53004631281a,0x68005931291b,0x77006731291c,0x68005830281c,0x78006730281d,0x86007430281e,0x93008030281f,0xa0008b302820,0xa3008c2f2821,0xaf00972f2822,0xba00a12f2823,0xc500aa2f2824,0xc300a82f2724,0xce00b12f2725,0xd100b32e2726,0xd800b92f2726,0xe200c22f2727,0xe600c42e2728,0xef00cc2e2729,0xf900d32e272a,0xfd00d62f262a,0x10600de2f262b,0x11000e52f262c,0x10a00df2e262c,0x11900eb2f262d,0x12100f22f262e,0x12a00f82f262f,0x13300ff2f2630,0x13100fc2f2530,0x1400109302631,0x13e0106302531,0x147010c302532,0x14f0111302533,0x1530115312533,0x15c011b312534,0x1640120312535,0x161011c312435,0x1700128322536,0x16e0125322436,0x1750129322437,0x17a012d332437,0x1810131332438,0x1850134342438,0x18d0139342439,0x198014035243a,0x196013b35233a,0x19a013e36233a,0x1a1014236233b,0x1a5014537233b,0x1ac014837233c]
  | 53 => #[0x1b0014b38233c,0x1ba015139233d,0x1b8014c39223d,0x1bb014e3a223d,0x1c601533b223e,0x1c901553c223e,0x1cc01573d223e,0x1c901523d213e,0x1da015a40213f,0x1dd015c41213f,0x1e2015a44203f,0x1e5015c45203f,0x1e50157461f3f,0x1e10156471f3e,0x1e40158481f3e,0x1e70159491f3e,0x1e10158491f3d,0x1e101524a1e3d,0x1e301534b1e3d,0x1dd01524b1e3c,0x1e001534c1e3c,0x1dd01534d1e3b,0x1da014d4d1d3b,0x1d7014d4e1d3a,0x1d4014d4f1d39,0x1ce014c4f1d38,0x1d1014d501d38,0x1cb014c501d37,0x1c80145501c37,0x1c30144501c36,0x1c60145511c36,0x1c00145511c35,0x1ba0144511c34,0x1bd0145521c34,0x1b80144521c33,0x1b5013d521b33,0x1b0013c521b32,0x1aa013b521b31,0x1a4013a521b30,0x19f0139521b2f,0x1a2013b531b2f,0x19d013a531b2e,0x1990138521b2e,0x1950132531a2d,0x1900131531a2c,0x18c0130521a2c,0x18a0130531a2b,0x185012f531a2a,0x182012e521a2a,0x17a0126521929,0x17c012c521a29,0x177012b521a28,0x1750125521928,0x1700124521927,0x16a0123521926,0x1650121521925,0x1600120521924,0x157011c511923,0x1550117511823,0x1500115511822,0x14b0114511821,0x1460112511820,0x13d010d50181f,0x138010b50181e]
  | 54 => #[0x12a01034f181c,0x12801004f171c,0x12300fe4f171b,0x11f00fb4f171a,0x11500f54e1719,0x11000f34e1718,0x10600ec4d1717,0x10100e94d1716,0xf200dd4c1614,0xe300d24b1612,0xd300c64a1610,0xc400ba49160e,0xb800af48150d,0xb300ab48150c,0xa700a147150b,0x960092461509,0x1a0b31,0x190b34,0x180b35,0x180b36,0x170a37,0x170a38,0x170939,0x170a39,0x16093a,0x16093b,0x26000416093c,0x16083c,0x17083c,0x36000817083d,0x4f001017083e,0x1c000217073e,0x3d000918073e,0x53001018073f,0x6000131b063f,0x59000f1d053f,0x3800051e043f,0x4d000a20043e,0x5d000f21043e,0x4f000b21043d,0x1b000122033d,0x39000523033d,0x22000223033c,0x3d000624033c,0x25023c,0x41000725033b,0x52000b26033b,0x26023b,0x9000027023b,0x27023a,0x1c000128023a,0x270002290239,0x2a0139,0x2a0138,0x2b0138,0x2b0137,0x2c0137,0x2c0136,0x2d0036,0x2d0136,0x2e0135,0x2e0035,0x2f0034,0x300033]
  | 55 => #[0x310033,0x310032,0x310031,0x320031,0x330030,0x33002f,0x34002f,0x34002e,0x35002e,0x35002d,0x36002d,0x36002c,0x37002b,0x37002a,0x38002a,0x380029,0x390027,0x62000e3f0119,0x5e000e3f0118,0x68000e400117,0x64000e400116,0x61000e400115,0x5e000e400114,0x5a000e400113,0x56000e400112,0x670038410210,0x63003841020f,0x5f003841020e,0x5b003841020d,0x5b003841030c,0x57003841030b,0x4f003841020a,0x53003841030a,0x4f0038410309,0x4a0038410308,0x460038410307,0x3d0505,0x3d0506,0x3c0608,0x3c0609,0x3b060b,0x3a060d,0x39060f,0x39070f,0x380711,0x370713,0x360815,0x350816,0x350817,0x340818,0x330819,0x33081a,0x32081b,0x32081c,0x31091c,0x31091d,0x30091e,0x2f091f,0x2f0920,0x2e0921,0x2d0a22,0x2c0923,0x2c0a23,0x2c0a24]
  | 56 => #[0x2a0a25,0x2a0a26,0x290a27,0x280b28,0x270b29,0x260b2a,0x250b2b,0x240b2c,0x230b2d,0x370010230c2e,0xc0000220c2e,0x140002210c2f,0x3d0012210c30,0x400013200c31,0x3e00131f0d31,0x5600201f0d32,0x4200141e0d32,0x4600161d0d33,0x4a00181c0d34,0x4f001a1b0d35,0x53001c1a0d36,0x6400271a0e36,0x680029190e37,0x59001f180e37,0x6d002b180e38,0x5e0022170e38,0x71002d170e39,0x7f0038170f39,0x72002f160f39,0x75002f160e3a,0x770031150f3a,0x7c0034140f3b,0x810036130f3c,0x82003812103c,0x87003b11103d,0x880052191833,0x82004f1a1832,0x7700481c1830,0x7200441d182f,0x6e00451f192d,0x69004120192c,0x4d002c21192a,0x410023231928,0x4a002b231a28,0x440027241a27,0x3e0023251a26,0x38001e261a25,0x32001a271a24,0x3b0022271b24,0x36001e281b23,0x2a1b20,0x2b1b1f,0x2c1b1e,0x2e1c1b,0x2f1c1a,0x301c19,0x321c16,0x341d14,0x341d13,0x351d12,0x371d0f,0x381e0d,0x391e0c,0x3e1f03]
  | 57 => #[0x4b004a412005,0x91008c43210c,0x97009243210d,0xb900af442111,0xc000b6442212,0xc600bb442213,0xcd00c0442214,0xd300c6442215,0xda00cb442216,0xe000d0442217,0xe700d6442218,0xed00db442219,0xee00dc442319,0xf500e144231a,0xfc00e644231b,0x10200ec44231c,0x10900f144231d,0x10f00f644231e,0x11600fb44231f,0x11d00ff442320,0x1200102432421,0x1270107432422,0x12e010c432423,0x1340110432424,0x1370111422425,0x13e0116422426,0x145011b422427,0x1400117412427,0x149011e412528,0x1500123412529,0x14e0120412429,0x153012440252a,0x15a012840252b,0x15d01293f252c,0x164012e3f252d,0x15f012a3e252d,0x16801313e262e,0x16f01363e262f,0x16e01333e252f,0x16b01323d262f,0x17301373d2630,0x17a013b3d2631,0x17601383c2631,0x17d013c3c2632,0x17901393b2632,0x180013d3b2633,0x184013e3a2634,0x182013e392734,0x1890143392735,0x18d0144382736,0x1900145372737,0x18d0142362737,0x1940146362738,0x1930147352838,0x19a014b352839,0x1970148342839,0x19b014a33283a,0x19f014b32283b,0x19b014831283b,0x19f014930283c,0x1a1014d30293c,0x19b01462f283c,0x19e014a2f293c,0x1a2014c2e293d]
  | 58 => #[0x19e01492d293d,0x1a3014a2c293e,0x19f01472b293e,0x19e01482a2a3e,0x19b0144272a3f,0x1970140262a3f,0x193013d252a3f,0x18e013a232b3f,0x1890137222b3f,0x1800131222b3e,0x17f0131212c3e,0x17b012e202c3e,0x1710127202c3d,0x16d01231f2c3d,0x163011d1f2c3c,0x162011c1e2d3c,0x15801151e2d3b,0x14e010e1e2d3a,0x149010a1d2d3a,0x13f01021d2d39,0x14101061d2e39,0x13700fe1d2e38,0x13400fa1d2d38,0x12d00f61d2e37,0x12200ed1d2e36,0x11700e51d2e35,0x10c00dc1d2e34,0x10000d31d2e33,0x10900db1e2f33,0xfb00cf1e2e32,0xfd00d21e2f32,0xf200c81e2f31,0xe500be1e2f30,0xec00c41f2f30,0xe000ba1f2f2f,0xd300af1f2f2e,0xce00ab202f2d,0xc100a0202f2c,0xc300a320302c,0xbb009c212f2b,0xaf009221302a,0xa00085213029,0x9a0080223028,0x84006c233026,0x6a0055243024,0x450035263121,0x8000527311f,0x5000328311e,0x29311c,0x2a311b,0xf900f24c3512,0x10a01014d3514,0x1350127503519,0x1360128503619,0x150013e52361c,0x160014c53361e,0x1700159543620,0x1790161553621,0x1800165553622,0x18f0172563624,0x1a0017f573726,0x1a60184573727,0x1af018b583728,0x1b6018f583729]
  | 59 => #[0x1bc019358372a,0x1c5019a59372b,0x1cc019f59372c,0x1d201a359372d,0x1db01a95a372e,0x1e201ad5a372f,0x1e901b35a3830,0x1e801b15a3730,0x1f001b75a3831,0x1f601bb5a3832,0x1fd01bf5a3833,0x20401c35a3834,0x20a01c75a3835,0x21101ca5a3836,0x21801ce5a3837,0x21e01d15a3838,0x21c01cf593838,0x22401d6593939,0x22b01d959393a,0x22801d758393a,0x22f01db58393b,0x22d01d957393b,0x23401dc57393c,0x23801de56393d,0x23601dc55393d,0x23a01dd54393e,0x23801dc53393e,0x23901df533a3e,0x23201d74d3a3f,0x22f01d54c3a3f,0x22d01d34b3a3f,0x22101cb493a3e,0x22001cc483b3e,0x21601c6473b3d,0x21301c4463b3d,0x20901bd453b3c,0x20601bb443b3c,0x1fc01b4433b3b,0x1f901b1423b3b,0x1f101ad423b3a,0x1ee01aa413b3a,0x1e701a5413b39,0x1e401a3403b39,0x1dc019e403b38,0x1d9019b3f3b38,0x1ce01933e3b37,0x1c6018d3e3b36,0x1c4018c3d3c36,0x1ba01853d3b35,0x1b801843c3c35,0x1b0017e3c3c34,0x1ad017a3b3c34,0x1a501753b3c33,0x19d016f3b3c32,0x199016b3a3c32,0x19101653a3c31,0x189015f3a3c30,0x185015b393c30,0x17c0155393c2f,0x170014a383c2e,0x1670144383c2d,0x15f013d383c2c,0x15b0139373c2c,0x1520132373c2b]
  | 60 => #[0x14a012b373c2a,0x1410124373c29,0x13c011f363c29,0xf400e2363d21,0xe100d1363d1f,0xd700c8363d1e,0xc500b7353d1d,0xcd00bf363d1d,0xc200b5363d1c,0xb800ab363d1b,0xad00a1363d1a,0xa10096363d19,0x95008b363d18,0x89007f363d17,0x7a0072373d15,0x6b0064373d14,0x5b0055373d13,0x490043373d12,0x490044383d11,0x33002e383d10,0x11000c383d0f,0x3f3e00,0x403e00,0x100010403e01,0x3a003a413e02,0x410040413e03,0x580058423e04,0x5f005e423e05,0x720071433e06,0x780077433e07,0x890087443e08,0x8f008d443e09,0xad00aa463e0b,0xc700c2473e0e,0xcd00c9483e0e,0x24701f9683d38,0x25001fd693d39,0x25802026a3d3a,0x26102066b3d3b,0x26802096b3d3c,0x26a020b6c3d3c,0x270020d6c3d3d,0x25d0200673c3c,0x25501fc663c3b,0x25201fa653c3b,0x24901f5643c3a,0x24701f3633c3a,0x24001f0633c39,0x23e01ee623c39,0x23701eb623c38,0x23501e9613c38,0x22e01e6613c37,0x22c01e4603c37,0x22301de5f3c36,0x21c01da5f3c35,0x21a01d85e3c35,0x21701d65d3c35,0x21001d25d3c34,0x20701cc5c3c33,0x1fb01c45a3c32,0x1ba0193543b2b,0x1aa0187533b29,0x1a0017f523b28,0x1960177513b27]
  | 61 => #[0x18c016f503b26,0x185016a503b25,0x17b01614f3b24,0x17101584e3b23,0x16a01534e3b22,0x167014f4d3b22,0x160014a4d3b21,0x15501414c3b20,0x14f013b4c3b1f,0x14b01384b3b1f,0x14401324b3b1e,0x13901284a3b1d,0x13201234a3b1c,0x1270118493b1b,0x1200113493b1a,0x11b010e483b1a,0x1140107483a19,0x10900fd473b18,0x10200f7473b17,0xfa00f1473a16,0xf500eb463a16,0xee00e5463a15,0xe100d9453a14,0xda00d3453a13,0xd300cc453a12,0xc600c0443a11,0xbf00b9443a10,0xb700b3443a0f,0xb000ab433a0f,0xa900a4433a0e,0xa1009e433a0d,0x91008e423a0c,0x8a0087423a0b,0x820080423a0a,0x70006e413a09,0x670066413a08,0x5f005e413a07,0x570056413a06,0x4f004e413a05,0x3d003c403a05,0x320032403a04,0x270027403903,0x1c001c403a02,0xf000f403901,0x403900,0x3f3900,0x3f3901,0x3f3902,0x3f3903,0x3f3904,0x1b001a3f3905,0x2d002c3f3906,0x3b003a3f3907,0x4700463f3908,0x5300513f3909,0x5d005b3f390a,0x6800653f390b,0x71006e3f390c,0x7b00773f390d,0x8400803f380e,0x8d00883f380f,0x9600913f3810,0x9f00993f3811,0xa800a13f3812]
  | 62 => #[0xb000a93f3813,0xc100b9403814,0xc900c0403815,0xd100c7403816,0xd900cf403817,0xe100d6403818,0xe700db413818,0xef00e2413819,0xf600e941381a,0xfe00f041381b,0x10b00fb42381c,0x112010242381d,0x112010142371d,0x11a010842381e,0x126011343381f,0x125011243371f,0x12d0118433720,0x1380123443721,0x1400129443722,0x14b0132453723,0x1520138453724,0x15d0142463725,0x1650147463726,0x16f0150473727,0x1770156473728,0x17a0159483728,0x181015f483729,0x18c016749372a,0x192016b49362b,0x195016e4a362b,0x19c01734a362c,0x1a6017b4b362d,0x1ad017f4b362e,0x1b001824c362e,0x1ba018a4d362f,0x1c1018e4d3630,0x1cb01954e3631,0x1d5019c4f3632,0x1df01a3503633,0x1e701a7513534,0x1e901aa513634,0x1f201b0523635,0x1f101ae523535,0x1fa01b4533536,0x1fd01b6543536,0x20401b9543537,0x20601bc553537,0x20d01bf553538,0x21001c1563538,0x21601c4563539,0x21901c6573539,0x22201cc58353a,0x22101c858343a,0x22b01d059353b,0x22c01cf5a343b,0x22f01d15b343b,0x23501d35b343c,0x23801d55c343c,0x23e01d85c343d,0x24101d95d343d,0x24301db5e343d,0x24c01de5f343e,0x24a01db5f333e,0x24c01dc60333e]
  | 63 => #[0x24f01dd61333e,0x25501df61333f,0x25701e162333f,0x25a01e263333f,0x25c01e364333f,0x25e01e465333f,0x25c01e065323f,0x25e01e166323f,0x25801e066323e,0x25a01e167323e,0x25901dc67313e,0x25201db67313d,0x24c01d967313c,0x24601d767313b,0x23e01d267303a,0x24001d667313a,0x23801d0673039,0x23201ce673038,0x23001cd663038,0x22a01cb663037,0x22401c9663036,0x22101c7653036,0x21a01c1652f35,0x21b01c5653035,0x21401bf652f34,0x21101bd642f34,0x20b01bb642f33,0x20501b9642f32,0x20301b7632f32,0x1fd01b4632f31,0x1f401b0622f30,0x1ee01ad622f2f,0x1ed01aa622e2f,0x1ec01ab612f2f,0x1e601a8612f2e,0x1df01a2612e2d,0x1dc01a0602e2d,0x1d6019d602e2c,0x1cd01985f2e2b,0x1c501925e2e2a,0x1bf018f5e2e29,0x1bc018c5d2e29,0x1b601895d2e28,0x1ad01835c2e27,0x1ac01815c2d27,0x1a7017f5c2e26,0x1a4017c5b2e26,0x19e01775b2d25,0x19501705a2d24,0x18c016a592d23,0x1820163582d22,0x17d015f582d21,0x179015c572d21,0x1740158572d20,0x16a0150562d1f,0x165014c562d1e,0x1600147552c1e,0x15b0143552c1d,0x1570140542c1d,0x151013c542c1c,0x14c0138542c1b,0x1480134532c1b,0x1420130532c1a,0x1380127522c19]
  | 64 => #[0x12f011f512c18,0x1250116502c17,0x11f0112502c16,0x11a010d4f2c16,0x11501094f2c15,0x10b01004e2c14,0x10a00ff4e2b14,0x10000f64d2b13,0xfa00f14d2b12,0xf500ec4c2b12,0xef00e74c2b11,0xea00e24b2b11,0xe400dd4b2b10,0xd900d34a2b0f,0xcd00c8492b0e,0xc800c3492b0d,0xbc00b8482b0c,0xbc00b7482a0c,0xaf00ac472b0b,0xaa00a7472b0a,0xa2009f462a0a,0x9c009a462a09,0x970095462a08,0x8e008c452a08,0x7f007e442a07,0x7a0079442a06,0x690068432a05,0x640064432a04,0x560056422a04,0x510051422a03,0x390039412a02,0x380038412a01,0xf000e402901,0x402900,0x3f2900,0x3e2901,0x3d2902,0x3d2903,0x3c2903,0x3c2904,0x3b2905,0x3b2805,0x3b2906,0x3a2907,0x3a2808,0x392808,0x392809,0x38280a,0x38280b,0x37280c,0x36280d,0x36280e,0x35280f,0x352810,0x352710,0x342711,0x342712,0x332713,0x332714,0x322715,0x322716,0x70002322717,0x312717,0x312618]
  | 65 => #[0x350029312619,0x38002a30261a,0x50004130261b,0x63005330261c,0x5200432f261c,0x6500542f261d,0x7600632f261e,0x8400702f261f,0x82006e2f251f,0x8700722e2620,0x95007e2e2621,0x93007b2e2521,0x9f00872e2522,0xab00912e2523,0xb7009b2e2524,0xae00932d2524,0xba009d2d2525,0xc500a62d2526,0xc300a32d2426,0xd000af2d2527,0xd800b52d2428,0xe200bd2d2429,0xec00c52d242a,0xf600cd2d242b,0xff00d42d242c,0x10900db2d242d,0x11200e22d242e,0x11000df2d232e,0x11900e52d232f,0x12200ec2d2330,0x13000f62e2331,0x13800fc2e2332,0x14101022e2333,0x13e00fe2e2233,0x14b01082f2234,0x153010d2f2235,0x1600116302236,0x168011a302237,0x171011e312138,0x1790122312139,0x17d0126322139,0x185012a32213a,0x189012d33213a,0x190013033213b,0x194013334213b,0x191012e34203b,0x19c013435203c,0x1a0013736203c,0x1a7013a36203d,0x1ab013d37203d,0x1ab013a381f3d,0x1b2013c381f3e,0x1b6013e391f3e,0x1b901413a1f3e,0x1c401453b1f3f,0x1c701473c1f3f,0x1c401413c1e3f,0x1c701433d1e3f,0x1cb01453e1e3f,0x1ce01463f1e3f,0x1d10148401e3f,0x1ce0141401d3f,0x1d10143411d3f,0x1d40144421d3f]
  | 66 => #[0x1d60145431d3f,0x1d90147441d3f,0x1d30145441d3e,0x1d30140451c3e,0x1d50141461c3e,0x1d20141471c3d,0x1d50142481c3d,0x1cf0141481c3c,0x1cf013b491b3c,0x1d2013c4a1b3c,0x1cc013b4a1b3b,0x1cf013c4b1b3b,0x1c9013b4b1b3a,0x1cc013c4c1b3a,0x1c901344c1a3a,0x1c301344c1a39,0x1c601354d1a39,0x1c001344d1a38,0x1c301354e1a38,0x1bd01344e1a37,0x1ba012c4e1937,0x1b701344e1a36,0x1b5012c4e1936,0x1b8012d4f1936,0x1b2012c4f1935,0x1ad012c4f1934,0x1b0012c501934,0x1aa012c501933,0x1a70124501833,0x1a20123501832,0x19c0123501831,0x1a00124511831,0x19a0123511830,0x195012351182f,0x18f012251182e,0x188011a51172d,0x183011951172c,0x17d011851172b,0x178011851172a,0x1730117511729,0x16e0116511728,0x166010e511627,0x161010e511626,0x15c010d511625,0x153010a501624,0x14e0109501623,0x14c0102501523,0x1490108501622,0x1420101501521,0x13d0100501520,0x13400fc4f151f,0x12f00fb4f151e,0x12b00f94f151d,0x12100f44e151c,0x12000f04e141c,0x11b00ee4e141b,0x11600ed4e141a,0x11100e94d141a,0x10d00e74d1419,0x10800e54d1418,0xfe00df4c1417,0xf900dd4c1416,0xf500db4c1415,0xef00d64b1415]
  | 67 => #[0xe900d14b1314,0xe500ce4b1313,0xda00c74a1312,0xd600c44a1311,0xcb00bc491310,0xc600b949130f,0xbb00af48130e,0xaf00a547130d,0xaa00a147120c,0x9e009646120b,0x99009346120a,0x8c0087451209,0x880084451208,0x790076441207,0x790076441107,0x750073441206,0x650064431205,0x610061431104,0x530052421104,0x4f004f421103,0x380038411102,0x380038411101,0xd000c401101,0x401100,0x3f1100,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3c1003,0x3c1004,0x3b1004,0x3b1005,0x3a1006,0x3a1007,0x391007,0x390f08,0x380f08,0x380f09,0x370f0a,0x360f0b,0x360f0c,0x350f0d,0x350e0d,0x340f0e,0x340f0f,0x330e0f,0x330e10,0x320e11,0x310e12,0x300e13,0x300e14,0x2f0e15,0x2f0d15,0x2e0d16,0x2e0d17,0x2d0d17,0x2c0d18,0x2c0d19,0x2b0d1a,0x2a0d1b,0x2a0d1c,0x290d1c,0x290c1c]
  | 68 => #[0x290c1d,0x280c1e,0x270c1f,0x270c20,0x260c20,0x260c21,0x250b21,0x250b22,0x250b23,0x240b23,0x240b24,0x230b24,0x230b25,0x220b25,0x220b26,0x210b27,0x210b28,0x200a28,0x200a29,0x1f0a2a,0x1f0a2b,0x1e0a2b,0x1e0a2c,0x1d092c,0x1d0a2d,0x1c092e,0x1c092f,0x1b092f,0x1b0930,0x1a0930,0x1a0931,0x190931,0x190831,0x190832,0x190833,0x180833,0x180834,0x170834,0x170835,0x170836,0x170736,0x160737,0x160738,0x160739,0x160639,0x150639,0x15063a,0x15063b,0x15063c,0x15053c,0x15053d,0x15043d,0x16043e,0x17043f,0x17033f,0x18033f,0x19033f,0x19023f,0x1a023f,0x1b023f,0x1c023f,0x1c013f,0x1d013f,0x1d013e]
  | 69 => #[0x1e013e,0x1e003e,0x1f013e,0x1f003d,0x20003d,0x21003d,0x21003c,0x22003c,0x23003c,0x23003b,0x24003b,0x25003b,0x25003a,0x26003a,0x260039,0x270039,0x280038,0x290038,0x290037,0x2a0037,0x5f0013380225,0x6c0016390225,0x660015390224,0x7200183a0224,0x6c00173a0223,0x6600163a0222,0x6d00183b0221,0x7900253b0320,0x8400283c0320,0x6e001a3c021f,0x7e00273c031f,0x7900273c031e,0x7e00293d031d,0x7900283d031c,0x7300283d031b,0x7a002a3e031a,0x8300373e041a,0x7d00363e0419,0x7800363e0418,0x7200353e0417,0x7e00383f0417,0x7800383f0416,0x7300373f0415,0x6e00373f0414,0x6800363f0413,0x6200353f0412,0x740045400512,0x6f0044400511,0x6a0044400510,0x64004240050f,0x5f004140050e,0x59003f40050d,0x5c004640060d,0x56004340060c,0x50004040060b,0x4a003d40060a,0x440039400609,0x3d0035400608,0x370030400607,0x30002b400606,0x290026400605,0x230021400704,0x1c001a400703,0x130013400702]
  | 70 => #[0xb000b400701,0x400700,0x3f0700,0x3f0800,0x3f0801,0x3f0802,0x3f0803,0x3e0803,0x3e0804,0x3e0805,0x3e0806,0x3d0807,0x3d0907,0x3d0908,0x3d0909,0x3c090a,0x3c090b,0x3b090c,0x3b090d,0x3b0a0e,0x3a0a0e,0x3a090f,0x3a0a0f,0x390a10,0x390a11,0x390a12,0x380a12,0x380a13,0x380a14,0x370a14,0x370b15,0x360b16,0x360b17,0x350b18,0x350b19,0x340b19,0x340b1a,0x330b1b,0x330b1c,0x320c1c,0x320c1d,0x2e0014320c1e,0x310c1e,0x280010310c1f,0x300c1f,0x22000b300c20,0x1c00072f0c21,0x2e00132f0d21,0x2b00102e0d22,0x4400212e0d23,0x29000e2d0d23,0x42001f2d0d24,0x42001e2c0d25,0x25000b2b0d25,0x41001c2b0d26,0x41001b2a0d27,0x5f00322a0e28,0x4e0025290e28,0x600032290e29,0x4f0025280e29,0x610031280e2a,0x500025270e2a,0x620031270e2b,0x520025260e2b]
  | 71 => #[0x640031260e2c,0x5f002f250f2c,0x70003b250f2d,0x560026240e2d,0x72003b240f2e,0x75003c230f2f,0x670032220f2f,0x77003d220f30,0x7a003e210f31,0x840047211031,0x870048201032,0x8a00491f1033,0x7e00401e1033,0x8d004a1e1034,0x8200411d1034,0x90004b1d1035,0x8500431c1035,0x94004c1c1036,0x93004e1b1136,0xa100571b1137,0x97004f1a1137,0x9b0051191138,0x9f0053181139,0xa8005b181239,0xa3005417113a,0xac005d17123a,0xa3005616123a,0xb0005f16123b,0xa8005815123b,0xb5006115123c,0xb5006314133c,0xac005c13133c,0xba006513133d,0xb1005e12133d,0xbe006712133e,0xb6006111133e,0xbf006911143e,0xc4006c10143f,0xcc007410153f,0xd3007c10163f,0xc6007310163e,0xce007b10173e,0xc0007210173d,0xc8007811173d,0xcf007f11183d,0xc2007611183c,0xca007d12183c,0xbd007312183b,0xc5007a13183b,0xb7007013183a,0xbe007713193a,0xb80074141939,0xaa006a141938,0xb30071151938,0xa50066151937,0xab006d151a37,0x9f0063161936,0xa6006a161a36,0x96005e161a35,0xa00066171a35,0x90005a171a34,0x9a0063181a34,0x8a0056181a33,0x91005d181b33]
  | 72 => #[0x8b0059191b32,0x79004b191b31,0x8500551a1b31,0x90005f1b1b31,0x7f00521b1b30,0x79004e1c1b2f,0x74004a1d1b2e,0x7a00501d1c2e,0x6600401d1c2d,0x74004c1e1c2d,0x60003b1e1c2c,0x6e00481f1c2c,0x690044201c2b,0x520032201c2a,0x4c002d211c29,0x5e003d221c29,0x450028221c28,0x4d002f221d28,0x46002a231d27,0x3f0025241d26,0x380020251d25,0x31001a261d24,0x290015271d23,0x271d22,0x21000f281d22,0x281e21,0x240012291e21,0x291e20,0x2a1e1f,0x2b1e1e,0x2c1e1d,0x2c1e1c,0x2d1e1c,0x2d1e1b,0x2e1e1a,0x2e1f1a,0x2f1f19,0x301f18,0x301f17,0x311f17,0x311f16,0x321f15,0x321f14,0x331f14,0x331f13,0x342012,0x352011,0x352010,0x362010,0x36200f,0x37200e,0x37200d,0x38200c,0x39200b,0x39210a,0x3a210a,0x3a2109,0x3a2108,0x3b2108,0x3b2107,0x3c2106,0x3c2105,0x3d2104,0x3d2103]
  | 73 => #[0x3e2202,0x3e2201,0x3f2201,0x3f2200,0x402200,0xe000e402201,0x390039412202,0x3e003e412203,0x450044412204,0x450044412304,0x5b005a422305,0x610060422306,0x670065422307,0x6e006b422308,0x790077432308,0x7f007c432309,0x85008243230a,0x8b008743230b,0x9b009644230c,0x9b009644240c,0xa1009c44240d,0xa700a144240e,0xae00a744240f,0xb400ac442410,0xc200b9452411,0xc800be452412,0xce00c3452413,0xd400c9452414,0xdc00cf452515,0xe200d4452516,0xe100d3452416,0xe900da452517,0xef00df452518,0xf600e4452519,0xfc00e945251a,0x10300ee45251b,0x10900f445251c,0x11100fa45261d,0x11600fe45251e,0x11800ff45261e,0x11e010445261f,0x1250109452620,0x12c010e452621,0x1320113452622,0x1390118452623,0x1350114442623,0x13b0119442624,0x142011d442625,0x143011f442725,0x14a0124442726,0x14d0125432727,0x154012a432728,0x15b012f432729,0x157012b422729,0x15e013042272a,0x165013442272b,0x166013742282b,0x16a013841282c,0x171013d41282d,0x174013e40282e,0x17b014340282f,0x17e01443f2830,0x18501483f2831,0x18201453e2831]
  | 74 => #[0x18b014c3e2932,0x18901493e2832,0x18e014d3d2933,0x19501523d2934,0x191014f3c2934,0x19501503b2935,0x19c01543b2936,0x19901513a2936,0x1a001553a2937,0x19c0152392937,0x19f0156392a37,0x1a6015a392a38,0x1a20157382a38,0x1a60158372a39,0x1aa015a362a3a,0x1a70157352a3a,0x1ae015b352a3b,0x1ad015c342b3b,0x1a70155332a3b,0x1b1015d332b3c,0x1ae015b322b3c,0x1b2015c312b3d,0x1ae0159302b3d,0x1ab01562f2b3d,0x1b3015b2f2b3e,0x1b1015c2e2c3e,0x1ae01592d2c3e,0x1aa01562c2c3e,0x1b2015b2c2c3f,0x1af01582b2c3f,0x1ab01552a2c3f,0x1a70151292c3f,0x1aa0155292d3f,0x1a60152282d3f,0x1a2014f272d3f,0x19e014c262d3f,0x19b0148252d3f,0x1990149242e3f,0x18e013f242d3e,0x1900143242e3e,0x18c013f232e3e,0x188013c222e3e,0x17f0136222e3d,0x17b0132212e3d,0x17d0135212f3d,0x174012f212f3c,0x171012b212e3c,0x16f012b202f3c,0x1660124202f3b,0x16101201f2f3b,0x15801191f2f3a,0x14e01121f2f39,0x15001151f3039,0x146010d1f3038,0x144010a1f2f38,0x13c01051f3037,0x13100fd1f3036,0x12700f51f3035,0x11c00ec1f3034,0x11100e41f3033,0x11300e61f3133,0x10600da1f3032,0x10800dd1f3132,0xfd00d41f3131]
  | 75 => #[0xf700d0203130,0xec00c620312f,0xdf00bc20312e,0xda00b821312d,0xcd00ad21312c,0xc000a121312b,0xc800a922312b,0xbd00a022322a,0xaf0093223229,0xb7009b233229,0xa9008f233228,0x9a0081233227,0x94007c243226,0x83006d243225,0x7d0068253224,0x690056253223,0x770063263223,0x620050263222,0x650053263322,0x5f004d273321,0x450035273320,0x3c002d28331f,0x33002529331e,0x11000b29331d,0xe00092a331c,0xa00062b331b,0x600032b331a,0x100012c3319,0x2c3318,0x2d3317,0x2e3317,0x2e3316,0x2e3415,0x2f3415,0x303414,0x303413,0x313412,0x323411,0x323410,0x33340f,0x34340f,0x34340e,0x34340d,0x35340d,0x36340c,0x36340b,0x37350a,0x383509,0x383408,0x383508,0x393507,0x3a3507,0x3a3506,0x3a3505,0x3b3505,0x3c3504,0x3c3503,0x3d3502,0x3e3501,0x3e3500,0x3f3500,0x403500,0xf000f403501,0x380038413501]
  | 76 => #[0x3a003a413602,0x520052423603,0x520051423503,0x650065433604,0x6b006a433605,0x760075443605,0x7c007b443606,0x860085453606,0x8b008a453607,0x990098463608,0x9f009d463609,0xac00aa47360a,0xb900b648360b,0xbf00bb48360c,0xcb00c749360d,0xd100cc49360e,0xd700d24a360e,0xdd00d84a360f,0xe300dd4b360f,0xe900e24b3610,0xf400ed4c3611,0xf400ed4c3711,0xff00f84d3712,0x10500fd4d3713,0x11001074e3714,0x116010c4e3715,0x11a01104f3715,0x12001154f3716,0x12b011f503717,0x1300124503718,0x13b012d513719,0x141013251371a,0x145013652371a,0x14b013a52371b,0x155014353371c,0x15b014853371d,0x164015054371e,0x16b015654381f,0x16f015a55381f,0x174015d553720,0x175015e553820,0x17e0166563821,0x185016b563822,0x18b0170563823,0x18e0173573823,0x1940177573824,0x19a017c573825,0x1a40183583826,0x1aa0188583827,0x1b3018f593828,0x1ba0194593829,0x1c0019859382a,0x1c3019b5a382a,0x1c9019f5a382b,0x1d001a35a382c,0x1d901aa5b382d,0x1da01ac5b392d,0x1e001b05b392e,0x1e701b45b392f,0x1ed01b85b3930,0x1f401bc5b3931,0x1fd01c25c3932,0x20401c65c3933,0x20a01ca5c3934]
  | 77 => #[0x21101cd5c3935,0x21701d15c3936,0x21e01d45c3937,0x21b01d25b3937,0x21d01d55b3a37,0x22401d95b3a38,0x22201d65b3938,0x22a01dc5b3a39,0x23101e05b3a3a,0x22f01de5a3a3a,0x23501e15a3a3b,0x23a01e3593a3c,0x24101e6593a3d,0x23e01e4583a3d,0x24301e6573a3e,0x24201e7563b3e,0x23e01e2553a3e,0x24701e9553b3f,0x24401e7543b3f,0x24201e5533b3f,0x24001e3523b3f,0x23d01e1513b3f,0x23b01e0503b3f,0x23801de4f3b3f,0x23601dc4e3b3f,0x22c01d64d3b3e,0x22a01d44c3b3e,0x22901d54b3c3e,0x22501d04a3b3e,0x21f01cf4a3c3d,0x21c01cd493c3d,0x21a01ca483c3d,0x21201c6483c3c,0x21001c4473c3c,0x20d01c2463c3c,0x20501bd463c3b,0x20301bb453c3b,0x1fb01b6453c3a,0x1f801b4443c3a,0x1f601b1433c3a,0x1ee01ad433c39,0x1eb01aa423c39,0x1e301a5423c38,0x1e101a3413c38,0x1d9019d413c37,0x1d6019b403c37,0x1a201743c3d32,0x19a016e3c3d31,0x18e01643b3d30,0x186015e3b3d2f,0x17e01583b3d2e,0x17901543a3d2e,0x171014d3a3d2d,0x1650143393d2c,0x15c013c393d2b,0x1540135393d2a,0x14c012e393d29,0x147012a383d29,0x13e0123383d28,0x136011c383d27,0x12d0114383d26,0x124010d383d25,0x1160100373d24,0x10d00f8373d23]
  | 78 => #[0x10400f0373d22,0xf100e0373d20,0x3a3e0a,0x3b3e0a,0x3b3e08,0x3c3e07,0x3d3e05,0x3d3e04,0x3d3e03,0x3e3e02,0x3e3e01,0x1d701af5d3d2b,0x1e901bc5f3d2d,0x1f201c3603d2e,0x1f901c7603d2f,0x20401d0623d30,0x20b01d4623d31,0x21401da633d32,0x21d01e0643d33,0x22601e5653d34,0x22f01eb663d35,0x23501ee663d36,0x23801f0673d36,0x23e01f3673d37,0x24001f5683d37,0x24901fa693d38,0x25f02056a3d3b,0x27c020f6c3c3f,0x27a020e6b3c3f,0x271020a6a3c3e,0x26f0208693c3e,0x2660204683c3d,0x2640203673c3d,0x25b01fe663c3c,0x23401e7613b38,0x22b01e1603b37,0x22101dc5f3b36,0x21b01d85f3b35,0x21801d65e3b35,0x21601d45d3b35,0x20f01d05d3b34,0x20601ca5c3b33,0x1fd01c45b3b32,0x1fa01c25a3b32,0x1f301bd5a3b31,0x1ea01b7593b30,0x1e701b4583b30,0x1e101b0583b2f,0x1d701a9573b2e,0x1ce01a2563b2d,0x1c4019b553b2c,0x1bd0196553b2b,0x1b90192543a2b,0x1b4018f543b2a,0x1b1018c533b2a,0x1a90185533a29,0x19f017e523a28,0x1950176513a27,0x18b016d503a26,0x1850168503a25,0x17a01604f3a24,0x17001574e3a23,0x16a01524e3a22,0x166014e4d3a22]
  | 79 => #[0x15f01494d3a21,0x15501404c3a20,0x14e013a4c3a1f,0x14a01374b3a1f,0x14301314b3a1e,0x13801274a3a1d,0x13101224a3a1c,0x1260118493a1b,0x11f0112493a1a,0x11b010d483a1a,0x1130107483919,0x10800fd473a18,0x10100f7473a17,0xfa00f0473916,0xf500eb463916,0xee00e4463915,0xe100d9453914,0xda00d2453913,0xd300cc453912,0xc500bf443911,0xbe00b9443910,0xb700b244390f,0xb000ab43390f,0xa800a443390e,0xa1009d43390d,0x91008e42390c,0x8a008742390b,0x82007f42390a,0x6f006d413909,0x670065413908,0x5f005e413907,0x570056413906,0x570056413806,0x4f004e413805,0x3c003b403805,0x320031403804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3801,0x3f3802,0x3f3803,0x3f3804,0x1a001a3f3805,0x2d002c3f3806,0x3b00393f3807,0x4700453f3808,0x4700453f3708,0x5200503f3809,0x5d005b3f380a,0x6700643f370b,0x71006d3f370c,0x7a00763f370d,0x84007f3f370e,0x8d00883f370f,0x9600903f3710,0x9f00983f3711,0xa700a03f3712,0xb000a83f3713,0xc000b8403714,0xc800bf403715,0xd000c7403716]
  | 80 => #[0xd800ce403717,0xe000d5403718,0xe600da413618,0xed00e1413619,0xf500e741361a,0xfd00ee41361b,0x10900fa42361c,0x111010042361d,0x118010642361e,0x124011143361f,0x12c0117433620,0x1370121443621,0x13f0127443622,0x14a0131453623,0x1510137453624,0x1500136453524,0x15c0140463625,0x1640146463626,0x1630144463526,0x16d014d473527,0x1740153473528,0x1780156483528,0x17f015b483529,0x18a016449352a,0x191016949352b,0x194016c4a352b,0x19b01714a352c,0x1a501794b352d,0x1ac017d4b352e,0x1af01804c352e,0x1ae017e4c342e,0x1b901884d352f,0x1c0018c4d3530,0x1bf018a4d3430,0x1c901914e3431,0x1d201984f3432,0x1dc019e503433,0x1e601a5513434,0x1ef01ab523435,0x1f901b1533436,0x1fc01b3543436,0x1fa01b0543336,0x20101b4543337,0x20301b6553337,0x20a01b9553338,0x20d01bb563338,0x21301be563339,0x21601c0573339,0x21f01c558333a,0x22801ca59333b,0x22b01cc5a333b,0x22d01cd5b333b,0x23401d05b333c,0x23201cc5b323c,0x23401ce5c323c,0x23b01d05c323d,0x23d01d25d323d,0x24001d35e323d,0x24801d75f323e,0x24b01d860323e,0x24d01d961323e,0x24b01d561313e,0x25101d761313f,0x25401d862313f]
  | 81 => #[0x25601d963313f,0x25801db64313f,0x25a01dc65313f,0x25901d765303f,0x25b01d866303f,0x25501d766303e,0x25701d867303e,0x25501d3672f3e,0x25101d667303d,0x24f01d2672f3d,0x24901d0672f3c,0x24301cf672f3b,0x23b01c9672e3a,0x23d01cd672f3a,0x23501c7672e39,0x22f01c6672e38,0x22d01c5662e38,0x22701c3662e37,0x22101c1662e36,0x21e01bf652e36,0x21701ba652d35,0x21801bd652e35,0x21101b8652d34,0x20e01b6642d34,0x20901b4642d33,0x20301b2642d32,0x20001b0632d32,0x1fa01ae632d31,0x1f201a9622d30,0x1ec01a7622d2f,0x1eb01a4622c2f,0x1e801a2612c2f,0x1e2019f612c2e,0x1dc019d612c2d,0x1d9019a602c2d,0x1d40198602c2c,0x1cb01935f2c2b,0x1c2018d5e2c2a,0x1bd018a5e2c29,0x1ba01885d2c29,0x1b401845d2c28,0x1ab017e5c2c27,0x1aa017c5c2b27,0x1a401795c2b26,0x1a101765b2b26,0x19c01735b2b25,0x193016d5a2b24,0x18a0166592b23,0x181015f582b22,0x17b015c582b21,0x1780159572b21,0x1710153572a20,0x1720155572b20,0x169014e562b1f,0x1620148562a1e,0x15f0145552a1e,0x1590141552a1d,0x155013d542a1d,0x1500139542a1c,0x14a0135542a1b,0x1460131532a1b,0x141012d532a1a,0x1370125522a19,0x12d011d512a18]
  | 82 => #[0x1230114502a17,0x11d010f502916,0x119010b4f2916,0x11301074f2915,0x10900fd4e2914,0xff00f44d2913,0xf900f04d2912,0xf400eb4c2912,0xef00e64c2911,0xe900e14b2911,0xe400dc4b2910,0xd800d24a290f,0xd800d14a280f,0xcd00c749290e,0xc700c249290d,0xbb00b648280c,0xae00ab47280b,0xa900a647280a,0xa1009e46280a,0x9c0099462809,0x970095462808,0x8e008c452808,0x7f007d442807,0x7a0078442806,0x690068432805,0x640063432804,0x560055422704,0x510050422703,0x390039412702,0x380038412701,0xe000e402701,0x402700,0x3f2700,0x3e2701,0x3d2702,0x3d2603,0x3c2603,0x3c2604,0x3b2605,0x3b2606,0x3a2607,0x3a2608,0x392608,0x392609,0x38260a,0x38250b,0x37260c,0x36250d,0x36250e,0x35250f,0x352510,0x342511,0x342512,0x332413,0x332514,0x322415,0x322416,0x322417,0x312417,0x312418,0x2d0020312419,0x2f002230241a,0x4a003a30241b,0x5e004d30241c]
  | 83 => #[0x4c003c2f241c,0x5d004b2f231d,0x6e005b2f231e,0x7d00682f231f,0x80006a2e2320,0x8e00762e2321,0x9b00812e2322,0xa7008c2e2323,0xb200962e2324,0xa7008a2d2224,0xb300942d2225,0xbe009e2d2226,0xc900a62d2227,0xd300af2d2228,0xde00b72d2229,0xe700bf2d222a,0xe500bc2d212a,0xef00c32d212b,0xf800ca2d212c,0x10100d12d212d,0x10b00d82d212e,0x11400de2d212f,0x11c00e52d2130,0x11a00e12d2030,0x12800ec2e2031,0x13000f12e2032,0x13900f72e2033,0x14601002f2034,0x14e01052f2035,0x14b01012f1f35,0x1580109301f36,0x15f010d301f37,0x16c0115311f38,0x1730119311f39,0x1740117321e39,0x17c011b321e3a,0x180011e331e3a,0x1870121331e3b,0x18b0124341e3b,0x196012a351e3c,0x1930124351d3c,0x1970127361d3c,0x19e012a361d3d,0x1a2012c371d3d,0x1a5012e381d3d,0x1ac0131381d3e,0x1b00133391d3e,0x1ac012d391c3e,0x1b0012f3a1c3e,0x1ba01323b1c3f,0x1bd01343c1c3f,0x1c101363d1c3f,0x1bd012f3d1b3f,0x1c101313e1b3f,0x1c401323f1b3f,0x1c70134401b3f,0x1ca0135411b3f,0x1ca012f421a3f,0x1cc0130431a3f,0x1cf0131441a3f,0x1c90130441a3e,0x1c9012945193e,0x1cc0131451a3e,0x1cb012a46193e]
  | 84 => #[0x1c8012a47193d,0x1cb012b48193d,0x1c5012a48193c,0x1c5012349183c,0x1c801234a183c,0x1c201234a183b,0x1c501244b183b,0x1bf01234b183a,0x1c201244c183a,0x1bf011b4c173a,0x1b9011b4c1739,0x1bc011b4d1739,0x1b7011b4d1738,0x1ba011c4e1738,0x1b4011b4e1737,0x1af011b4e1736,0x1af01124f1636,0x1a901124f1635,0x1a401124f1634,0x1a70112501634,0x1a20112501633,0x19f0109501533,0x19c0112501632,0x1940108501531,0x1970109511531,0x1920109511530,0x18d010951152f,0x188010851152e,0x18000fe51142d,0x17b00fe51142c,0x17600fe51142b,0x17100fe51142a,0x16c00fe511429,0x16700fe511428,0x16000f4511327,0x15b00f4511326,0x15600f4511325,0x14d00f3501324,0x14800f2501323,0x14400f2501322,0x13f00f2501321,0x13d00e9501221,0x13800e8501220,0x12f00e74f121f,0x12b00e74f121e,0x12600e64f121d,0x11d00e44e121c,0x11b00dc4e111c,0x11800e34e121b,0x11300e24e121a,0x10d00d94d111a,0x10800d84d1119,0x10400d74d1118,0xfa00d34c1117,0xf600d24c1116,0xf100d04c1115,0xec00cc4b1115,0xe600c64b1014,0xe200c54b1013,0xd700bf4a1012,0xd300bd4a1011,0xc800b5491010,0xc400b349100f,0xb900ab48100e]
  | 85 => #[0xad00a147100d,0xa8009d470f0c,0x9c0093460f0b,0x980090460f0a,0x8b0084450f09,0x870081450f08,0x780074440f07,0x780074440e07,0x740071440f06,0x650062430f05,0x610061430e04,0x520051420e04,0x4f004f420e03,0x380038410e02,0x380038410e01,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d00,0x3e0d00,0x3e0d01,0x3d0d02,0x3c0d03,0x3c0d04,0x3b0d04,0x3b0d05,0x3a0d06,0x3a0d07,0x390d07,0x390c08,0x380c08,0x380c09,0x370c0a,0x360c0b,0x360c0c,0x350c0d,0x350b0d,0x340b0e,0x340b0f,0x330b0f,0x330b10,0x320b11,0x310b12,0x300b13,0x300b14,0x2f0b15,0x2f0a15,0x2e0a16,0x2e0a17,0x2d0a17,0x2c0a18,0x2c0a19,0x2b0a1a,0x2b091a,0x2a0a1b,0x2a0a1c,0x29091c,0x29091d,0x28091e,0x27091f,0x270920,0x260920,0x260921,0x250821]
  | 86 => #[0x250822,0x250823,0x240823,0x240824,0x230824,0x230825,0x220825,0x220826,0x210827,0x210828,0x200728,0x200729,0x1f072a,0x1f072b,0x1e072b,0x1e072c,0x1d062c,0x1d062d,0x1c062e,0x1c062f,0x1b062f,0x1b0630,0x1a0630,0x1a0631,0x190631,0x190531,0x190532,0x190533,0x180533,0x180534,0x170534,0x170435,0x170436,0x160437,0x160438,0x160439,0x160339,0x150339,0x15033a,0x15033b,0x15023b,0x15023c,0x15023d,0x15013d,0x16013e,0x16003e,0x17013f,0x17003f,0x18003f,0x19003f,0x1a003f,0x1b003f,0x1c003f,0x1d003f,0x1d003e,0x1f003e,0x1a00012c0234,0x3800052d0234,0x3f00062e0233,0x50000a2f0233,0x4600082f0232,0x3a00062f0231,0x6e001731032f,0x79001b32032f]
  | 87 => #[0x7c001d33032e,0x75001b33032d,0x80001e34032d,0x79001d34032c,0x8d002a34042c,0x90002c35042b,0x93002e36042a,0x8c002c360429,0x960030370429,0x8f002e370428,0x930030380427,0x8c002f380426,0x92003a380525,0x9b003e390525,0x95003c390524,0x9e00403a0524,0x98003f3a0523,0x92003d3a0522,0x9500403b0521,0x9e004b3b0621,0x97004a3b0620,0xa0004e3c0620,0x9a004d3c061f,0x94004b3c061e,0x98004e3d061d,0x92004d3d061c,0x8c004c3d061b,0x90004f3e061a,0x9500593e071a,0x8f00583e0719,0x8900563e0718,0x8300543e0717,0x8d005a3f0717,0x8800583f0716,0x8200563f0715,0x85005e3f0815,0x7f005c3f0814,0x7900593f0813,0x7200563f0812,0x7e005f400812,0x79005c400811,0x73005a400810,0x6d005640080f,0x67005340080e,0x60005040080d,0x62005340090d,0x5c004f40090c,0x56004a40090b,0x4f004640090a,0x480041400909,0x42003b400908,0x3b0036400907,0x3c0037400a07,0x340031400a06,0x2c0029400905,0x250024400a04,0x1d001c400a03,0x150014400a02,0xb000b400a01,0x400a00,0x3f0a00,0x3f0b00,0x3f0b01,0x3f0b02]
  | 88 => #[0x3f0b03,0x3e0b03,0x3e0b04,0x3e0b05,0x3e0b06,0x3d0b07,0x3d0c07,0x3d0c08,0x3d0c09,0x3c0c0a,0x3c0c0b,0x3b0c0c,0x3b0d0d,0x3b0d0e,0x3a0d0e,0x3a0d0f,0x390d10,0x390d11,0x390d12,0x380d12,0x380d13,0x380d14,0x370d14,0x370e15,0x360e16,0x360e17,0x350e18,0x240012350e19,0x340e19,0x190009340e1a,0x260013340f1a,0x1e000d330f1b,0x31001a330e1c,0x150006320f1c,0x36001e320f1d,0x4a002d320f1e,0x32001a310f1e,0x48002b310f1f,0x2f0016300f1f,0x460028300f20,0x4500262f0f21,0x4d002e2f1021,0x4c002c2e1022,0x5e00392e1023,0x4c002b2d1023,0x5e00382d1024,0x5e00382c1025,0x4d00292b1025,0x5f00372b1026,0x6000372a1027,0x77004a2a1128,0x69003e291128,0x78004a291129,0x6b003f281129,0x7a004a28112a,0x6d003f27112a,0x7c004a27112b,0x70004026112b,0x7e004b26112c,0x7a004825122c,0x88005325122d,0x75004124112d,0x8b005424122e,0x8e005523122f]
  | 89 => #[0x83004c22122f,0x910056221230,0x940057211231,0x9b005e211331,0x9e0060201332,0xa200611f1333,0x9800591e1333,0xa500621e1334,0x9c005b1d1334,0xa900641d1335,0xa0005c1c1335,0xad00651c1336,0xab00661b1436,0xb8006f1b1437,0xaf00681a1437,0xb4006a191438,0xb8006c181439,0xbc006d17143a,0xc3007517153a,0xbb006f16153a,0xc8007716153b,0xc0007115153b,0xcd007915153c,0xc5007314153c,0xcc007b14163c,0xbd006d13153c,0xc4007413163c,0xd1007d13163d,0xc9007712163d,0xd6007f12163e,0xce007911163e,0xd5008111173e,0xda008310173f,0xe1008a10183f,0xe7009110193f,0xdb008910193e,0xe10090101a3e,0xd50087101a3d,0xdc008d111a3d,0xe20093111b3d,0xd5008a111b3c,0xdc0091121b3c,0xd00087121b3b,0xd7008e131b3b,0xca0084131b3a,0xd0008b131c3a,0xca0087141c39,0xbd007d141c38,0xc50084151c38,0xb7007a151c37,0xb10076161c36,0xb7007c161d36,0xa80071161d35,0xb10079171d35,0xa2006d171d34,0xac0075181d34,0x9d0069181d33,0x970066191d32,0x8c005e191e31,0x9600671a1e31,0xa000701b1e31,0x9100641b1e30,0x8b00601c1e2f,0x85005c1d1e2e]
  | 90 => #[0x73004c1d1e2d,0x8000581e1e2d,0x6d00481e1e2c,0x7f00591f1f2c,0x7a0055201f2b,0x660045201f2a,0x600040211f29,0x6f004e221f29,0x5a003c221f28,0x540037231f27,0x4d0032241f26,0x530038242026,0x4d0034252025,0x47002f262024,0x41002b272023,0x170008272022,0x3b0026282022,0x282021,0x350021292021,0x292020,0x2a201f,0x2a211f,0x2b211e,0x2c211d,0x2c211c,0x2d211c,0x2d211b,0x2e211a,0x2f2119,0x302118,0x302217,0x312217,0x312216,0x322215,0x322214,0x332214,0x332213,0x342212,0x352211,0x352210,0x362310,0x36230f,0x37230e,0x37230d,0x38230c,0x39230b,0x39230a,0x3a230a,0x3a2309,0x3a2308,0x3b2408,0x3b2407,0x3c2406,0x3c2405,0x3d2404,0x3d2403,0x3e2402,0x3e2401,0x3f2401,0x3f2400,0x3f2500,0x402500,0xe000e402401,0xe000e402501]
  | 91 => #[0x390039412502,0x3f003e412503,0x450044412504,0x5b005a422505,0x610060422506,0x680066422507,0x6e006c422608,0x7a0077432608,0x80007d432509,0x86008343260a,0x8d008943260b,0x9c009744260c,0xa2009d44260d,0xa800a244260e,0xaf00a844260f,0xb500ae442610,0xc300ba452611,0xca00c0452712,0xd000c6452713,0xd700cb452714,0xdd00d1452715,0xe400d6452716,0xea00dc452717,0xf100e1452718,0xf700e7452719,0xf800e8452819,0xff00ed45281a,0x10600f245281b,0x10c00f845281c,0x11300fd45281d,0x11a010245281e,0x120010745281f,0x127010d452820,0x12e0112452821,0x12f0113452921,0x1360118452922,0x13b011c452823,0x1380119442923,0x13f011f442924,0x1460124442925,0x14d0128442926,0x150012a432927,0x157012f432928,0x15e0133432929,0x15b0132422a29,0x1620137422a2a,0x169013c422a2b,0x16d013d412a2c,0x1740142412a2d,0x1770144402a2e,0x17f0148402a2f,0x183014c3f2b30,0x189014e3f2a31,0x187014d3e2b31,0x18e01523e2b32,0x19201533d2b33,0x19901583d2b34,0x19501553c2b34,0x19901563b2b35,0x1a2015e3b2c36,0x19f015b3a2c36,0x1a6015f3a2c37,0x1a3015c392c37,0x1aa0161392c38]
  | 92 => #[0x1a6015e382c38,0x1ab015f372c39,0x1af0161362c3a,0x1ab015e352c3a,0x1b50166352d3b,0x1b10163342d3b,0x1ae0160332d3b,0x1b60164332d3c,0x1b20161322d3c,0x1b70163312d3d,0x1b30160302d3d,0x1b201612f2e3d,0x1ba01662f2e3e,0x1b701622f2d3e,0x1b601632e2e3e,0x1b301602d2e3e,0x1af015d2c2e3e,0x1b701622c2e3f,0x1b4015f2b2e3f,0x1b0015c2a2e3f,0x1b2015f2a2f3f,0x1af015c292f3f,0x1ac0159292e3f,0x1ab0159282f3f,0x1a70156272f3f,0x1a30153262f3f,0x1a0014f252f3f,0x19e014f24303f,0x1930146242f3e,0x195014924303e,0x191014623303e,0x18d014322303e,0x184013c22303d,0x180013921303d,0x182013c21313d,0x179013521313c,0x176013221303c,0x174013120313c,0x16b012a20313b,0x16601261f313b,0x15c011f1f313a,0x15201181f3139,0x14801101f3138,0x14b01131f3238,0x140010b1f3237,0x13601031f3236,0x12b00fb1f3235,0x12100f21f3234,0x11600e91f3233,0x10b00e01f3232,0x10d00e31f3332,0x10100d91f3331,0xfc00d5203330,0xf000cb20332f,0xe400c120332e,0xde00bd21332d,0xd200b221332c,0xc500a621332b,0xcc00ae22332b,0xbf00a222332a,0xb10096223329,0xb9009e233329,0xad0094233428,0x9e0086233427]
  | 93 => #[0x990081243426,0x880072243425,0x82006d253424,0x6f005c253423,0x7c0068263423,0x680056263422,0x620050273421,0x490039273420,0x40003128341f,0x44003528351f,0x3b002e29351e,0x19001029341d,0x20001529351d,0x1c00132a351c,0x1900102b351b,0x15000e2b351a,0x11000b2c3519,0xc00082c3518,0x800052d3517,0x800052e3517,0x300022e3516,0x2e3515,0x2f3515,0x303514,0x303513,0x313612,0x323611,0x323510,0x323610,0x33360f,0x34360f,0x34360e,0x34360d,0x35360d,0x36360c,0x36360b,0x37360a,0x383609,0x383608,0x393607,0x3a3607,0x3a3606,0x3a3605,0x3b3605,0x3c3604,0x3c3603,0x3c3703,0x3d3702,0x3e3701,0x3e3700,0x3f3700,0x403700,0xf000f403701,0x380038413701,0x3a003a413702,0x520052423703,0x650065433704,0x6b006a433705,0x760076443705,0x7c007b443706,0x860085453706,0x8b008a453707,0x9a0098463708,0x9f009d463709]
  | 94 => #[0xad00aa47380a,0xba00b748380b,0xba00b648370b,0xc000bc48380c,0xcc00c849380d,0xd200cd49380e,0xd800d34a380e,0xde00d84a380f,0xe300de4b380f,0xe900e34b3810,0xf500ee4c3811,0x10000f84d3812,0x10500fd4d3813,0x11001074e3814,0x116010c4e3815,0x11b01114f3815,0x12101164f3816,0x12b011f503817,0x1310124503818,0x13b012d513819,0x141013251381a,0x145013652381a,0x14b013b52381b,0x14c013c52391b,0x156014553391c,0x15c014a53391d,0x166015254391e,0x16c015754391f,0x16f015b55391f,0x175015f553920,0x17f0167563921,0x185016c563922,0x18b0171563923,0x18f0174573923,0x1950179573924,0x19b017d573925,0x1a50185583926,0x1ab0189583927,0x1b40191593928,0x1bb0195593929,0x1c2019b593a2a,0x1c5019e5a3a2a,0x1ca01a05a392b,0x1cb01a25a3a2b,0x1d201a65a3a2c,0x1db01ad5b3a2d,0x1e101b15b3a2e,0x1e801b65b3a2f,0x1ee01ba5b3a30,0x1f501be5b3a31,0x1fe01c45c3a32,0x20501c85c3a33,0x20b01cc5c3a34,0x21201d05c3a35,0x21901d35c3a36,0x21f01d75c3a37,0x21e01d75b3b37,0x22501db5b3b38,0x22c01df5b3b39,0x23201e25b3b3a,0x23001e05a3b3a,0x23701e45a3b3b,0x23b01e5593b3c,0x24201e9593b3d]
  | 95 => #[0x24001e7583b3d,0x24501e9573b3e,0x24401ea563c3e,0x24001e5553b3e,0x24801eb553c3f,0x24601ea543c3f,0x24401e8533c3f,0x24101e6523c3f,0x23f01e4513c3f,0x23c01e2503c3f,0x23a01e14f3c3f,0x23801df4e3c3f,0x22e01d94d3c3e,0x22b01d74c3c3e,0x22601d34a3c3e,0x21101c6473d3c,0x20e01c4463d3c,0x20401bd453d3b,0x1fa01b6443d3a,0x1f701b4433d3a,0x1ef01af433d39,0x1ed01ac423d39,0x1e501a7423d38,0x1e201a5413d38,0x1da01a0413d37,0x1d7019d403d37,0x1cf0198403d36,0x1cc01953f3d36,0x1c4018f3f3d35,0x1c1018c3e3d35,0x1b901863e3d34,0x1ad017d3d3d33,0x1a501773d3d32,0x19201683c3d30,0xe900d8373e1f,0xdf00d0373e1e,0xd500c7373e1d,0xcb00be373e1c,0xb600ab373e1a,0xab00a0373e19,0xa00096373e18,0x94008b373e17,0x88007f373e16,0x86007e383e15,0x790072383e14,0x6b0065383e13,0x5c0056383e12,0x5c0057393e11,0x4b0047393e10,0x370033393e0f,0x150011393e0e,0x1e001b3a3e0d,0x3a3e0c,0x3a3e0b,0x3b3e09,0x3c3e06,0x980096453e09,0x25901fd653c3c,0x25001f8643c3b,0x24501f2623c3a,0x23c01ed613c39,0x23301e7603c38,0x23001e55f3c38,0x22901e25f3c37]
  | 96 => #[0x22701e05e3c37,0x22001dc5e3c36,0x21401d45c3c35,0x20e01d05c3c34,0x20b01ce5b3c34,0x20401ca5b3c33,0x20201c85a3c33,0x1f201bd593c31,0x1e601b4573c30,0x1b70190533b2b,0x1a30181513b29,0x19d017c513b28,0x1990179503b28,0x1930174503b27,0x18f01714f3b27,0x189016b4f3b26,0x17e01634e3b25,0x178015e4e3b24,0x174015a4d3b24,0x16d01554d3b23,0x163014c4c3b22,0x15c01464c3b21,0x151013d4b3b20,0x14701344a3b1f,0x140012e4a3b1e,0x13b012a493b1e,0x1350124493b1d,0x12e011e493b1c,0x1220114483b1b,0x1170109473b1a,0x10f0103473a19,0x10400f8463b18,0xfd00f2463b17,0xf000e6453a16,0xe900e0453a15,0xd400cd443a13,0xcd00c6443a12,0xbf00b9433a11,0xb800b2433a10,0xa1009d423a0e,0x990095423a0d,0x80007d413a0b,0x780075413a0a,0x470046403a06,0x97009240380f,0xa0009a403810,0xa800a2403811,0xb000aa403812,0xb900b1403813,0xcf00c6413815,0xd700ce413816,0xdf00d5413817,0xed00e1423818,0xf400e8423819,0xfc00ee42381a,0x10800fa43381b,0x110010043381c,0x117010743381d,0x116010643371d,0x123011144381e,0x12b011844381f,0x12a011744371f,0x131011d443720,0x1350121453720]
  | 97 => #[0x13d0127453721,0x144012d453722,0x1480131463722,0x14f0136463723,0x156013c463724,0x15a0140473724,0x1610145473725,0x16c014e483726,0x1770157493727,0x17e015d493728,0x1850162493729,0x18801654a3729,0x18f016a4a372a,0x193016d4b372a,0x19801714b362b,0x1a301794c362c,0x1a9017d4c362d,0x1ad01804d362d,0x1b401854d362e,0x1b701884e362e,0x1bd018c4e362f,0x1c701944f3630,0x1d1019b503631,0x1db01a1513632,0x1e201a6513633,0x1e501a8523633,0x1ed01ac533534,0x1ee01ae533634,0x1f501b2533635,0x1f601b2543535,0x20001b8553536,0x20201ba563536,0x20901be563537,0x20c01c0573537,0x21201c3573538,0x21501c5583538,0x21c01c8583539,0x21e01ca593539,0x22701cf5a353a,0x22601cc5a343a,0x23001d45b353b,0x23101d25c343b,0x23a01d75d343c,0x23c01d85e343c,0x24501dc5f343d,0x24801de60343d,0x24e01e060343e,0x25001e161343e,0x25101df62333e,0x26001e566333f,0x26101e267323f,0x26301e368323f,0x25d01e268323e,0x25b01dd68313e,0x25501dc68313d,0x24f01da68313c,0x24801d968313b,0x24101d368303a,0x24201d768313a,0x23b01d1683039,0x22c01cc673037,0x21c01c3662f35,0x21e01c6663035,0x20e01bd652f33]
  | 98 => #[0x1f701b2632f30,0x19a01745a2d25,0x1610149552d1e,0x13e012c522c1a,0x1340123512c19,0x12a011b502c18,0x11001044e2c15,0x39280a,0x38280c,0x37280d,0x36280f,0x352711,0x352712,0x342713,0x342714,0x332715,0x70002332716,0x340028322618,0x4c003f322619,0x4e004031261a,0x61005131261b,0x71006031261c,0x73006230261d,0x82006f30261e,0x8f007b30261f,0x8d007830251f,0x9c0086302620,0x9f00882f2621,0x9c00852f2521,0xa900902f2522,0xb400992f2523,0xbf00a32f2524,0xca00ac2f2525,0xcd00ad2e2526,0xd200b22f2426,0xde00bd2f2527,0xdf00bb2e2428,0xe900c32e2429,0xf300cb2e242a,0xf900d12f242a,0x10200d82f242b,0x10b00df2f242c,0x10500d92e242c,0x11400e52f242d,0x11d00ec2f242e,0x11b00e92f232e,0x12300ef2f232f,0x12c00f52f2330,0x13a00ff302331,0x1420105302332,0x14a010a302333,0x14c010b312233,0x1540110312234,0x15c0115312235,0x169011d322236,0x1700121322237,0x1740125332237,0x1790125332138,0x17e0128342138,0x185012c342139,0x190013235213a,0x194013536213a,0x19c013936213b,0x199013436203b]
  | 99 => #[0x19c013737203b,0x1a4013a37203c,0x1a7013c38203c,0x1b2014139203d,0x1b501443a203d,0x1b3013e3a1f3d,0x1bd01433b1f3e,0x1c001453c1f3e,0x1c401473d1f3e,0x1ce014b3e1f3f,0x1d40149411e3f,0x1d7014b421e3f,0x1da014c431e3f,0x1dc0148451d3f,0x1df0149461d3f,0x1db0149471d3e,0x1d80142471c3e,0x1db0143481c3e,0x1de0144491c3e,0x1d80143491c3d,0x1db01444a1c3d,0x1dd01454b1c3d,0x1d701444b1c3c,0x1d4013d4b1b3c,0x1d7013e4c1b3c,0x1d4013e4d1b3b,0x1d1013e4e1b3a,0x1ce01364e1a3a,0x1cb01364f1a39,0x1c601364f1a38,0x1c90137501a38,0x1c30136501a37,0x1c0012e501937,0x1bd0135501a36,0x1bb012d501936,0x1be012e511936,0x1b8012e511935,0x1b3012d511934,0x1b6012e521934,0x1b0012e521933,0x1ad0125521833,0x1a80125521832,0x1a30125521831,0x19d0124521830,0x198012452182f,0x19b012453182f,0x196012453182e,0x193012352182e,0x18e011b53172d,0x189011b53172c,0x186011a52172c,0x184011b53172b,0x17f011a53172a,0x17b011952172a,0x1760118521729,0x1710118521728,0x16a0110521627,0x165010f521626,0x160010e521625,0x15b010e521624,0x152010b511623,0x1500104511523,0x14d010a511622,0x1460103511521]
  | 100 => #[0x1420102511520,0x13900fe50151f,0x13400fd50151e,0x12600f84f151c,0x12400f34f141c,0x11f00f14f141b,0x11b00f04f141a,0x11100eb4e1419,0x10d00e94e1418,0x10300e34d1417,0xfe00e14d1416,0xef00d64c1314,0xe000cc4b1312,0xd100c14a1310,0xc200b649130e,0xb700ac48130d,0xb200a848120c,0xa6009e47120b,0x950090461209,0x1a0831,0x190834,0x180835,0x180836,0x170737,0x170738,0x170639,0x16063a,0x16063b,0x16063c,0x16053c,0x17053c,0x17053d,0x17043d,0x17043e,0x18043e,0x18043f,0x1a033f,0x1b033f,0x1d023f,0x1e013f,0x20013e,0x20003e,0x21013e,0x22003d,0x23003d,0x24003c,0x25003c,0x26003b,0x27003b,0x27003a,0x28003a,0x290039,0x2a0039,0x2a0038,0x2b0038,0x2b0037,0x2c0037,0x2c0036,0x7700193a0225,0x81001a3b0225,0x7c001a3b0224,0x77001a3b0223,0x82001b3c0223,0x7d001b3c0222]
  | 101 => #[0x78001b3c0221,0x8e002a3d0320,0x79001c3d021f,0x89002a3d031f,0x8e002b3e031e,0x89002b3e031d,0x84002a3e031c,0x89002b3f031b,0x85002b3f031a,0x8d00393f041a,0x8800393f0419,0x8300393f0418,0x89003a400417,0x84003a400416,0x7f003a400415,0x7a0039400414,0x750039400413,0x700039400412,0x750047410510,0x70004741050f,0x6b004741050e,0x66004641050d,0x69004f41060d,0x64004e41060c,0x5f004c41060b,0x5a004a41060a,0x550048410609,0x500045410608,0x4b0043410607,0x3d0805,0x3d0806,0x3c0908,0x3c0909,0x3b090b,0x3a090d,0x39090f,0x390a0f,0x380a11,0x370a13,0x360b15,0x350b16,0x350b17,0x340b18,0x330b19,0x330b1a,0x320b1b,0x320b1c,0x310c1c,0x310c1d,0x300c1e,0x2f0c1f,0x2f0c20,0x2e0c21,0x2e0d21,0x2d0d22,0x2c0d23,0x26000c2c0d24,0x2a0d25,0x24000a2a0d26,0x240009290d27,0x380015280e28,0x390016270e29,0x3b0016260e2a,0x3d0017250e2b]
  | 102 => #[0x540026250e2c,0x4e0023240f2c,0x620030240f2d,0x430019230e2d,0x640031230f2e,0x540025220f2e,0x570026210f2f,0x6a0033210f30,0x6d0034200f31,0x6a00331f1031,0x7b003f1f1032,0x6e00351e1032,0x7200371d1033,0x7600381c1034,0x7a003a1b1035,0x7e003c1a1036,0x8800451a1136,0x8c0047191137,0x81003f181137,0x910049181138,0x860041171138,0x95004b171139,0x9f0054171239,0x95004d161239,0x99004d16113a,0x99004f15123a,0x9e005114123b,0xa3005313123c,0xa3005512133c,0xa8005811133d,0x9b0066191b33,0x9600631a1b32,0x8b005c1c1b30,0x8500581d1b2f,0x8100571f1c2d,0x7c0054201c2c,0x630040211c2a,0x580039231c28,0x5e003f231d28,0x59003b241d27,0x540037251d26,0x4e0033261d25,0x490030271d24,0x44002c281d23,0x1c000d2a1e20,0x1300062b1e1f,0x200002c1e1e,0x2e1e1b,0x2f1f1a,0x301f19,0x321f16,0x341f14,0x341f13,0x352012,0x37200f,0x38200d,0x39200c,0x3e2103,0x4b004a412305,0x92008d43230c,0x92008e43240c,0x99009343240d,0xbb00b2442411,0xc100b7442412]
  | 103 => #[0xc800bd442413,0xce00c2442414,0xd600c9442515,0xdc00ce442516,0xdb00cd442416,0xe300d4442517,0xea00d9442518,0xf000df442519,0xf700e444251a,0xfe00e944251b,0x10400ef44251c,0x10c00f544261d,0x11200f944251e,0x11300fb44261e,0x11a010044261f,0x1200105442620,0x1220106432621,0x129010b432622,0x1300110432623,0x1370115432624,0x13a0116422625,0x13b0118422725,0x142011d422726,0x1490122422727,0x145011e412727,0x14c0123412728,0x1530128412729,0x156012940272a,0x15d012e40272b,0x15f013040282b,0x16201313f282c,0x16901363f282d,0x16501323e282d,0x16c01373e282e,0x173013c3e282f,0x16f01383d282f,0x176013d3d2830,0x17e01413d2831,0x179013e3c2831,0x18301453c2932,0x17d013f3b2832,0x18601473b2933,0x18a01483a2934,0x1860145392934,0x18d0149392935,0x191014b382936,0x195014c372937,0x193014c362a37,0x19b0151362a38,0x197014e352a38,0x19f0152352a39,0x19b014f342a39,0x19f0151332a3a,0x1a30152322a3b,0x1a60156322b3b,0x1a20153312b3b,0x1a0014f312a3b,0x1a60154302b3c,0x1a201512f2b3c,0x1a701532e2b3d,0x1a301502d2b3d,0x1ab01552d2b3e,0x1a801522c2b3e,0x1a601532b2c3e]
  | 104 => #[0x1a3014f2a2c3e,0x1a4014e282c3f,0x1a0014b272c3f,0x1970145242d3f,0x1930142232d3f,0x18f013e222d3f,0x1910142222e3f,0x1860138222d3e,0x1840138212e3e,0x1800135202e3e,0x176012e202e3d,0x172012a1f2e3d,0x175012e1f2f3d,0x16b01271f2f3c,0x16901241f2e3c,0x16701231e2f3c,0x15d011c1e2f3b,0x15301151e2f3a,0x14e01101d2f3a,0x14401091d2f39,0x146010c1d3039,0x13c01041d3038,0x13a01011d2f38,0x13100fc1d3037,0x12700f31d3036,0x11c00eb1d3035,0x11100e21d3034,0x10500d91d3033,0x10e00e11e3133,0x10000d51e3032,0x10200d81e3132,0xf600ce1e3131,0xea00c41e3130,0xf100ca1f3130,0xe500c01f312f,0xd800b51f312e,0xd300b120312d,0xc500a520312c,0xb4009721322a,0xa5008a213229,0xa00086223228,0x890072233226,0x70005b243224,0x4d003c263321,0x19001027331f,0x15000e28331e,0xe000929331c,0xa00062a331b,0xfa00f34c3712,0x10b01024d3714,0x1360129503719,0x151013f52371c,0x161014d53371e,0x170015a543720,0x171015b543820,0x17b0163553821,0x1810168553822,0x1910174563824,0x1a10180573826,0x1a70185573827,0x1b0018c583828,0x1b70191583829,0x1bd019558382a,0x1c6019c59382b]
  | 105 => #[0x1cd01a059382c,0x1d301a559382d,0x1d401a659392d,0x1de01ad5a392e,0x1e401b15a392f,0x1eb01b55a3930,0x1f101b95a3931,0x1f801bd5a3932,0x1fe01c15a3933,0x20501c55a3934,0x20c01c95a3935,0x21201cd5a3936,0x21901d05a3937,0x21a01d35a3a37,0x22101d75a3a38,0x22001d45a3938,0x21f01d5593a38,0x22501d8593a39,0x22c01dc593a3a,0x22a01da583a3a,0x23101dd583a3b,0x22e01db573a3b,0x23501df573a3c,0x23a01e1563a3d,0x23701df553a3d,0x23c01e0543a3e,0x23b01e1533b3e,0x23401da4d3b3f,0x23101d84c3b3f,0x22f01d64b3b3f,0x22201ce493b3e,0x22101cf483c3e,0x21701c8473c3d,0x21401c6463c3d,0x20a01bf453c3c,0x20801bd443c3c,0x1fd01b6433c3b,0x1fa01b4423c3b,0x1f301af423c3a,0x1f001ad413c3a,0x1e801a8413c39,0x1e501a5403c39,0x1de01a0403c38,0x1da019d3f3c38,0x1cf01953e3c37,0x1c7018f3e3c36,0x1bc01873d3c35,0x19a016d3a3d32,0x19201673a3d31,0x186015d393d30,0x17e0157393d2f,0x171014c383d2e,0x1690145383d2d,0x160013f383d2c,0x15c013a373d2c,0x1530134373d2b,0x14b012c373d2a,0x1420125373d29,0x13d0121363d29,0x1340119363d28,0x12c0112363d27,0x123010a363d26,0x11a0102363d25,0x11000fb363d24]
  | 106 => #[0x10700f3363d23,0xfe00ea363d22,0xf800e4353d22,0xeb00d9363d20,0xe400d3353d20,0x3b3e07,0x3c3e05,0x1da01b15e3d2b,0x1f501c5613d2e,0x1fb01c9613d2f,0x20d01d6633d31,0x21601dc643d32,0x21f01e2653d33,0x22801e7663d34,0x278020c6a3c3f,0x26d0207683c3e,0x26b0205673c3e,0x2620201663c3d,0x23101e5603b38,0x22801df5f3b37,0x22601dd5e3b37,0x21f01da5e3b36,0x21301d25c3b35,0x20d01ce5c3b34,0x20a01cc5b3b34,0x20301c85b3b33,0x20101c65a3b33,0x1f701bf593b32,0x1f101bb593b31,0x1ee01b9583b31,0x1e401b2573b30,0x1de01ae573b2f,0x1db01ab563b2f,0x1d401a6563b2e,0x1d101a4553b2e,0x1cb019f553b2d,0x1c8019d543b2d,0x1c10198543b2c,0x1b6018f533a2b,0x1ad0189523b2a,0x1a3017f513a29,0x19c017a513a28,0x1990177503a28,0x1920172503a27,0x18e016f4f3a27,0x188016a4f3a26,0x17e01624e3a25,0x177015c4e3a24,0x17301594d3a24,0x16d01544d3a23,0x162014b4c3a22,0x15b01454c3a21,0x151013c4b3a20,0x14601334a3a1f,0x13f012d4a3a1e,0x13b0129493a1e,0x1340123493a1d,0x12d011d493a1c,0x1220113483a1b,0x1160109473a1a,0x10f0102473919,0x10300f8463a18,0xfc00f1463a17,0xef00e5453916]
  | 107 => #[0xe800df453915,0xd400cc443913,0xcd00c6443912,0xbf00b8433911,0xb700b2433910,0xa0009c42390e,0x99009542390d,0x80007d41390b,0x77007541390a,0x460045403906,0x460045403806,0x97009240370f,0x9f009a403710,0xa800a1403711,0xb000a9403712,0xb800b1403713,0xcf00c6413715,0xd700cd413716,0xde00d4413717,0xe600db413718,0xeb00df423618,0xf300e6423619,0xfa00ed42361a,0x10700f843361b,0x10e00fe43361c,0x116010543361d,0x122010f44361e,0x129011544361f,0x130011b443620,0x1350120453620,0x13c0126453621,0x143012b453622,0x147012f463622,0x14e0135463623,0x155013b463624,0x158013d473524,0x1600144473625,0x16b014d483626,0x16a014c483526,0x1750154493527,0x17c0159493528,0x183015f493529,0x18601624a3529,0x18d01674a352a,0x190016a4b352a,0x197016f4b352b,0x1a101774c352c,0x1a8017c4c352d,0x1ab017e4d352d,0x1b201834d352e,0x1b401844e342e,0x1bc018a4e352f,0x1c601924f3530,0x1c5018f4f3430,0x1cf0196503431,0x1d8019d513432,0x1df01a1513433,0x1e201a3523433,0x1eb01a9533434,0x1f201ad533435,0x1f501af543435,0x1fe01b5553436,0x1ff01b5563336,0x20601b8563337]
  | 108 => #[0x20901ba573337,0x20f01bd573338,0x21201bf583338,0x21801c2583339,0x21b01c4593339,0x22401c95a333a,0x22f01cf5c333b,0x23801d35d333c,0x23701cf5d323c,0x23901d15e323c,0x24201d55f323d,0x24401d660323d,0x24f01db62323e,0x24d01d662313e,0x25d01dd66313f,0x25f01de67313f,0x25d01d967303f,0x25f01da68303f,0x25901d968303e,0x25701d4682f3e,0x25301d768303d,0x25101d3682f3d,0x24b01d1682f3c,0x24501d0682f3b,0x23d01ca682e3a,0x23f01cf682f3a,0x23701c9682e39,0x22901c4672e37,0x21901bb662d35,0x21b01bf662e35,0x20b01b6652d33,0x1f401ab632d30,0x19801705a2b25,0x13d0129522a1a,0x1330121512a19,0x1290119502a18,0x10f01024e2915,0x560055422804,0x39260a,0x38260c,0x37250d,0x36250f,0x352511,0x352512,0x342413,0x342514,0x332415,0x332416,0x2c0020322418,0x470039322419,0x48003a31241a,0x5c004c31241b,0x6c005b31241c,0x6c005930231d,0x7b006730231e,0x89007330231f,0x95007e302320,0x9800802f2321,0xa4008a2f2322,0xb000942f2323,0xbb009d2f2324,0xb8009b2f2224,0xc300a42f2225,0xc600a52e2226]
  | 109 => #[0xcd00ac2f2226,0xd800b42f2227,0xda00b62e2228,0xe400bd2e2229,0xee00c52e222a,0xf200c82f212a,0xfb00cf2f212b,0x10400d52f212c,0xfe00d02e212c,0x10d00dc2f212d,0x11600e22f212e,0x11f00e82f212f,0x12700ee2f2130,0x12500ea2f2030,0x13200f4302031,0x13a00fa302032,0x14200ff302033,0x1470103312033,0x14f0108312034,0x157010c312035,0x1540108311f35,0x1600110321f36,0x1680114321f37,0x16c0118331f37,0x174011c331f38,0x178011f341f38,0x17f0122341f39,0x17d011d341e39,0x1880124351e3a,0x18c0126361e3a,0x193012a361e3b,0x197012c371e3b,0x19e012f371e3c,0x19e012c381d3c,0x1a90130391d3d,0x1ac01333a1d3d,0x1b701373b1d3e,0x1b701323c1c3e,0x1ba01343d1c3e,0x1c401383e1c3f,0x1c701393f1c3f,0x1cb013b401c3f,0x1cd0136421b3f,0x1d00137431b3f,0x1d30138441b3f,0x1d20132451a3f,0x1d50133461a3f,0x1d20133471a3e,0x1ce012b47193e,0x1d40134481a3e,0x1d1012b48193e,0x1d4012c49193e,0x1ce012c49193d,0x1d1012c4a193d,0x1d4012d4b193d,0x1ce012d4b193c,0x1cb01244b183c,0x1cd01254c183c,0x1cb01254d183b,0x1c801254e183a,0x1c5011c4e173a,0x1c2011c4f1739,0x1bd011c4f1738,0x1bf011c501738]
  | 110 => #[0x1ba011c501737,0x1b5011c501736,0x1b50113511636,0x1af0113511635,0x1aa0113511634,0x1ad0113521634,0x1a80113521633,0x1a50109521533,0x1a30113521632,0x19b0109521531,0x1950109521530,0x190010952152f,0x194010953152f,0x18f010953152e,0x18b010952152e,0x18700ff53142d,0x18200ff53142c,0x17f00ff52142c,0x17d00ff53142b,0x17800ff53142a,0x17500ff52142a,0x17000fe521429,0x16b00fe521428,0x16300f4521327,0x15f00f4521326,0x15a00f4521325,0x15500f4521324,0x14c00f3511323,0x14800f3511322,0x14300f3511321,0x14100e9511221,0x13c00e9511220,0x13300e850121f,0x12f00e850121e,0x12100e64f121c,0x12000dd4f111c,0x11d00e54f121b,0x11800e44f121a,0x11200db4e111a,0x10d00da4e1119,0x10900da4e1118,0xff00d64d1117,0xfb00d54d1116,0xec00ca4c1014,0xdd00c34b1012,0xcf00bb4a1010,0xc000b149100e,0xb500a848100d,0xb000a4480f0c,0xa4009a470f0b,0x94008d460f09,0x1a0531,0x190534,0x180435,0x180436,0x170437,0x170438,0x170339,0x16033a,0x16033b,0x16023b,0x16023c,0x17023c,0x17023d]
  | 111 => #[0x17013d,0x17013e,0x18013e,0x18003e,0x18013f,0x1e003f,0x21003e,0x59000c2f0234,0x5e000d300233,0x6a0010310233,0x62000e310232,0x5b000d310231,0x83001e33032f,0x8d002134032f,0x86002034032e,0x90002235032e,0x8a002135032d,0x93002436032d,0x8d002336032c,0x9f003036042c,0xa2003237042b,0x9c003137042a,0xa4003338042a,0x9e0032380429,0xa10034390428,0x9c0033390427,0x9f00353a0426,0xa400413a0525,0xac00433b0525,0xa700423b0524,0xa100423b0523,0xaa00443c0523,0xa400433c0522,0x9e00433c0521,0xa6004f3c0621,0xa900513d0620,0xa300503d061f,0xa700523e061e,0xa100513e061d,0x9b00513e061c,0x9f00533f061b,0x9a00523f061a,0x9e005d3f071a,0x99005c3f0719,0x93005b3f0718,0x97005e400717,0x92005d400716,0x8c005c400715,0x900065400815,0x8a0063400814,0x840061400813,0x7d0062410810,0x78006041080f,0x73005d41080e,0x6d005a41080d,0x6f005e41090d,0x69005b41090c,0x64005841090b,0x5e005441090a,0x580050410909,0x53004c410908,0x4e0048410907,0x4e004a410a07,0x3d0b05]
  | 112 => #[0x3d0b06,0x3c0c08,0x3c0c09,0x3b0c0b,0x3a0d0d,0x390d0f,0x380d11,0x370d13,0x360e15,0x350e16,0x350e17,0x340e18,0x330e19,0x330e1a,0x330f1a,0x320f1b,0x320e1c,0x310f1c,0x30000310f1d,0x300f1e,0x2f0f1f,0x2c00142f0f20,0x2a00112e0f21,0x36001b2e1021,0x36001a2d1022,0x3500192c1023,0x4c002a2c1024,0x3600182a1025,0x4e00292a1026,0x4f0029291027,0x5a0032281128,0x5c0032271129,0x5f003326112a,0x61003425112b,0x72004025112c,0x6d003e24122c,0x7d004924122d,0x67003623112d,0x80004a23122e,0x73004022122e,0x76004221122f,0x86004d211230,0x89004e201231,0x86004d1f1331,0x9400581f1332,0x8a004f1e1332,0x8e00511d1333,0x9200531c1334,0x9600551b1335,0x9a00571a1336,0xa2005f1a1436,0xa60061191437,0x9d0059181437,0xab0063181438,0xa2005b171438,0xaf0065171439,0xa6005e161439,0xb4006716143a,0xb3006815153a,0xb8006a14153b,0xbc006e12163c,0xc1007011163d,0xa60072191d33,0xa1006e1a1d32]
  | 113 => #[0x9b006d1c1e30,0x9600691d1e2f,0x8b00621f1e2d,0x7a00541f1e2c,0x8b0064201f2c,0x740052211f2a,0x69004a231f28,0x640046241f27,0x5f0042251f26,0x640048252026,0x5f0044262025,0x5a0040272024,0x55003d282023,0x2f001d2a2020,0x31001f2b211f,0x2c001b2c211e,0x2e211b,0x2f211a,0x302119,0x322216,0x342214,0x342213,0x352212,0x362210,0x37230f,0x38230d,0x39230c,0x3b2308,0x3e2403,0x4c004b412505,0x93008f43260c,0x9a009543260d,0xbc00b3442611,0xc300ba442712,0xca00c0442713,0xd000c5442714,0xd700cb442715,0xde00d1442716,0xe500d6442717,0xeb00dc442718,0xf200e1442719,0xf300e3442819,0xfa00e844281a,0x10000ee44281b,0x10700f344281c,0x10e00f844281d,0x11500fe44281e,0x11c010344281f,0x1230108442820,0x1250109432821,0x126010b432921,0x12d0110432922,0x1330114432823,0x1340115432923,0x13b011b432924,0x13e011c422925,0x1450121422926,0x14c0126422927,0x1480122412927,0x14f0127412928,0x156012c412929,0x157012f412a29,0x15b0130402a2a,0x1620135402a2b]
  | 114 => #[0x16501363f2a2c,0x16c013b3f2a2d,0x16801373e2a2d,0x16f013c3e2a2e,0x17601413e2a2f,0x172013d3d2a2f,0x17b01453d2b30,0x18101473d2a31,0x17f01463c2b31,0x186014b3c2b32,0x18201483b2b32,0x18a014d3b2b33,0x18e014e3a2b34,0x18a014b392b34,0x1910150392b35,0x1970154382c36,0x19b0156372c37,0x1970152362c37,0x19f0157362c38,0x19b0154352c38,0x1a30159352c39,0x19f0156342c39,0x1a40158332c3a,0x1aa015d322d3b,0x1a6015a312d3b,0x1ab015b302d3c,0x1a701582f2d3c,0x1af015d2f2d3d,0x1ac015a2e2d3d,0x1a801572d2d3d,0x1aa015b2d2e3d,0x1ad01592c2d3e,0x1ab015a2b2e3e,0x1a701562a2e3e,0x1a90155282e3f,0x1a50152272e3f,0x19c014c242f3f,0x1980149232f3f,0x1940145222f3f,0x196014922303f,0x18b013f222f3e,0x189013f21303e,0x185013b20303e,0x17b013520303d,0x17701311f303d,0x17a01341f313d,0x170012d1f313c,0x16e012a1f303c,0x16c012a1e313c,0x16201221e313b,0x158011b1e313a,0x15301171d313a,0x149010f1d3139,0x13e01071d3138,0x141010a1d3238,0x13601021d3237,0x12c00f91d3236,0x12100f11d3235,0x11500e81d3234,0x10a00de1d3233,0x11000e41e3233,0x10500da1e3232,0x10700dd1e3332,0xfb00d31e3331]
  | 115 => #[0xef00c91e3330,0xf600cf1f3330,0xe900c51f332f,0xdd00ba1f332e,0xd700b620332d,0xca00ab20332c,0xb7009a21332a,0xa8008d213329,0xa4008b223428,0x8e0077233426,0x760061243424,0x510040263421,0x21001527341f,0x24001828351e,0x1c001329351c,0x1900102a351b,0xfa00f34c3812,0x10b01024d3814,0x1370129503819,0x152014152391c,0x162014f53391e,0x172015c543920,0x17c0164553921,0x1820169553922,0x1920175563924,0x1a10182573926,0x1a80186573927,0x1b1018e583928,0x1b80192583929,0x1bf0198583a2a,0x1c7019e59392b,0x1c8019f593a2b,0x1cf01a4593a2c,0x1d501a8593a2d,0x1df01af5a3a2e,0x1e501b35a3a2f,0x1ec01b75a3a30,0x1f201bb5a3a31,0x1f901bf5a3a32,0x1ff01c35a3a33,0x20601c75a3a34,0x20d01cb5a3a35,0x21401cf5a3a36,0x21c01d55a3b37,0x22201d95a3b38,0x22001d7593b38,0x22701db593b39,0x22e01de593b3a,0x22b01dc583b3a,0x23201e0583b3b,0x23001de573b3b,0x23701e2573b3c,0x23b01e3563b3d,0x23901e2553b3d,0x23d01e3543b3e,0x23d01e4533c3e,0x23501dd4d3c3f,0x23301db4c3c3f,0x23001d94b3c3f,0x22401d1493c3e,0x20901c0443d3c,0x1ff01b9433d3b,0x1fc01b6423d3b,0x1f101af413d3a]
  | 116 => #[0x1ea01aa413d39,0x1e701a7403d39,0x1df01a2403d38,0x1dc019f3f3d38,0x1d101973e3d37,0x1c901913e3d36,0x1c5018e3d3d36,0x1bd01893d3d35,0x1ba01863c3d35,0x1b201803c3d34,0x1ae017c3b3d34,0x1a601773b3d33,0x19e01713b3d32,0x18a01613a3d30,0xe200d2363e1f,0xd800c9363e1e,0xce00c0363e1d,0xc300b6363e1c,0xae00a2363e1a,0xa20098363e19,0x96008c363e18,0x8a0081363e17,0x7b0073373e15,0x6c0065373e14,0x5d0056373e13,0x4a0045373e12,0x4a0045383e11,0x340030383e10,0x160010383e0f,0x80005393e0d,0x393e0c]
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
  k < 7455 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_6816 : ∀ i : Fin 32, validPacked (6816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6848 : ∀ i : Fin 32, validPacked (6848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6880 : ∀ i : Fin 32, validPacked (6880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6912 : ∀ i : Fin 32, validPacked (6912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6944 : ∀ i : Fin 32, validPacked (6944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6976 : ∀ i : Fin 32, validPacked (6976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7008 : ∀ i : Fin 32, validPacked (7008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7040 : ∀ i : Fin 32, validPacked (7040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7072 : ∀ i : Fin 32, validPacked (7072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7104 : ∀ i : Fin 32, validPacked (7104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7136 : ∀ i : Fin 32, validPacked (7136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7168 : ∀ i : Fin 32, validPacked (7168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7200 : ∀ i : Fin 32, validPacked (7200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7232 : ∀ i : Fin 32, validPacked (7232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7264 : ∀ i : Fin 32, validPacked (7264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7296 : ∀ i : Fin 32, validPacked (7296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7328 : ∀ i : Fin 32, validPacked (7328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7360 : ∀ i : Fin 32, validPacked (7360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7392 : ∀ i : Fin 32, validPacked (7392+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7424 : ∀ i : Fin 31, validPacked (7424+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 7455) : validPacked i := by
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
  by_cases h6816 : i < 6848
  · have hh := validCert_6816 ⟨i-6816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6848 : i < 6880
  · have hh := validCert_6848 ⟨i-6848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6880 : i < 6912
  · have hh := validCert_6880 ⟨i-6880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6912 : i < 6944
  · have hh := validCert_6912 ⟨i-6912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6944 : i < 6976
  · have hh := validCert_6944 ⟨i-6944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6976 : i < 7008
  · have hh := validCert_6976 ⟨i-6976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7008 : i < 7040
  · have hh := validCert_7008 ⟨i-7008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7040 : i < 7072
  · have hh := validCert_7040 ⟨i-7040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7072 : i < 7104
  · have hh := validCert_7072 ⟨i-7072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7104 : i < 7136
  · have hh := validCert_7104 ⟨i-7104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7136 : i < 7168
  · have hh := validCert_7136 ⟨i-7136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7168 : i < 7200
  · have hh := validCert_7168 ⟨i-7168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7200 : i < 7232
  · have hh := validCert_7200 ⟨i-7200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7232 : i < 7264
  · have hh := validCert_7232 ⟨i-7232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7264 : i < 7296
  · have hh := validCert_7264 ⟨i-7264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7296 : i < 7328
  · have hh := validCert_7296 ⟨i-7296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7328 : i < 7360
  · have hh := validCert_7328 ⟨i-7328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7360 : i < 7392
  · have hh := validCert_7360 ⟨i-7360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7392 : i < 7424
  · have hh := validCert_7392 ⟨i-7392,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_7424 ⟨i-7424,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,36,896,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x16001500150014001400130012001200110010000f000e000d000c000c000b,0x210020001f001f001e001d001d001c001b001b001a001a0019001800180017,0x2c002c002b002b002a00290028002700260025002500240024002300230022,0x3600350034003400330033003300320032003100310030002f002e002e002d,0x3e003d003d003d003c003c003c003b003b003a003a003a0039003800380037,0x460045004500450045004400440044004300420042004200410040003f003f,0x4b004b004a004a004a004a004a004a00490048004800480048004700470047,0x4e004e004e004d004e004e004d004d004d004c004c004c004c004b004c004c,0x500050004f004f004f004f004f004f004f004e004e004e004e004e004e004e,0x57005600560055005500540054005300530052005100510051005000500050,0x5f005f005e005d005d005c005c005b005a005a005a00590059005900580057,0x69006800680067006700660066006500640064006300620062006100610060,0x730072007100700070006f006f006e006e006d006d006c006b006b006a006a,0x7d007c007b007b007a007a0079007800780077007700760076007500750074,0x89008800880087008600850085008400830082008200810080007f007f007e,0x950095009400930092009100910090008f008f008e008d008d008c008b008a,0xa200a100a0009f009e009d009d009c009b009a009a00990098009800970096,0xad00ac00ab00ab00aa00a900a900a800a700a600a600a600a500a400a400a3,0xb800b700b600b500b500b400b300b300b200b100b100b000af00ae00ae00ad,0xc400c300c200c200c100c000bf00be00be00bd00bc00bc00bb00ba00ba00b9,0xce00cd00cc00cb00cb00ca00ca00c900c800c800c700c700c600c500c500c4,0xd900d900d800d800d700d600d500d500d400d400d300d200d100d000d000cf,0xe200e200e100e100e100e000df00de00de00dd00dd00dd00dc00db00db00da,0xeb00eb00eb00ea00e900e800e800e700e600e500e500e400e400e300e300e3,0xf400f400f400f300f200f100f100f100f000ef00ef00ee00ee00ed00ec00ec,0xfb00fb00fb00fa00fa00f900f800f700f700f600f600f600f600f500f500f5,0x10000ff00fe00fe00fe00fe00fe00fd00fd00fd00fd00fd00fc00fc00fc00fc,0x104010401040104010301030103010301030102010201020101010101010100,0x109010901080108010801080107010701070107010601050105010601050104,0x11201110111011001100110010f010e010d010d010c010b010b010a010a0109,0x11d011d011c011b011a01190118011701170116011601150114011401130113,0x12901280128012701260125012401230122012101210120011f011f011f011e,0x136013501340133013201310130012f012e012e012d012c012b012a012a0129,0x1440143014201410140013f013e013d013c013b013a01390139013801380137,0x15101510150014f014e014d014c014b014a0149014901480147014601460145,0x15f015e015d015c015c015b015a015a01590158015701560155015401530152,0x16b016a016a0169016901680167016701660165016401630162016101610160,0x178017701760175017401730172017101710170016f016f016e016d016d016c,0x1820182018101810180017f017f017e017e017d017c017b017a017901790178,0x18d018c018c018b018b018a018a018901890188018701860186018501840183,0x195019501940194019401930193019201920191019101900190018f018e018e,0x19c019c019b019b019b019a019a019a01990199019901980198019701960196,0x1a501a501a501a401a201a301a201a101a001a0019f019f019e019e019d019c,0x1ad01ac01ac01ac01ac01ab01ab01aa01aa01a901a801a801a801a701a701a6,0x1b401b301b301b301b201b201b201b101b101b001af01af01ae01ae01ae01ad,0x1bb01bb01ba01b901b901b901b801b801b701b601b601b601b501b501b401b4,0x1c401c301c301c301c201c101c001bf01bf01bf01be01bd01bd01bc01bc01bc,0x1cd01cc01cb01cb01ca01ca01ca01c901c801c801c701c701c601c501c501c5,0x1d701d701d601d501d401d301d301d201d201d101d101d101d001cf01ce01cd,0x1df01df01de01de01dd01dd01dc01dc01db01db01da01da01d901d901d801d8,0x1e901e901e801e801e701e601e601e501e501e401e301e201e101e101e101e0,0x1f701f701f601f501f401f301f201f101f001f001ef01ee01ed01ec01eb01ea,0x2030202020202010200020001ff01fe01fe01fd01fc01fb01fa01f901f901f8,0x21202110210020f020e020d020c020b020b020a020902080207020602050204,0x220021f021f021e021d021c021b021a02190218021702160215021402140213,0x22e022d022c022b022a02290229022802280227022602250224022302220221,0x23b023a023a023902380237023602350234023302330232023102300230022f,0x24a02490248024702460246024502440243024202410240023f023e023d023c,0x25602550254025402530252025102500250024f024e024d024c024b024b024a,0x262026102600260025f025f025e025d025d025c025c025b025a025902580257,0x268026802680268026702670266026502640264026402630263026202620262,0x26d026d026c026c026c026b026b026b026b026b026a026a026a026a02690268,0x2720272027202710271027102710270026e026f026e026e026e026d026d026d,0x279027902780277027602760276027502750275027502740274027402730272,0x2820281028002800280027f027e027e027d027d027c027b027b027a027a027a,0x28e028d028d028c028b028a0289028902880287028702860285028402830283,0x29802970296029502940293029302920292029102900290028f028f028f028e,0x2a402a302a302a202a202a102a0029f029e029d029d029c029c029b029a0299,0x2b202b102b102b002af02af02ae02ad02ac02ab02aa02a902a802a702a602a5,0x2bd02bc02bc02bb02ba02b902b902b802b702b702b702b602b502b402b402b3,0x2c902c802c802c702c602c602c502c402c402c302c202c102c002bf02bf02be,0x2d602d502d402d302d202d102d002cf02ce02ce02cd02cd02cc02cb02cb02ca,0x2e102e002e002df02de02dd02dd02dc02db02da02d902d902d802d802d802d7,0x2f002ef02ee02ed02ec02eb02ea02e902e802e702e602e602e502e402e302e2,0x2fe02fd02fc02fb02fa02fa02f902f802f702f602f502f402f302f302f202f1,0x30b030a030903090308030703060305030503040304030303020301030002ff,0x3190319031803170316031503140313031203110310030f030e030d030c030c,0x32403230323032203210320031f031e031e031d031d031d031c031b031a031a,0x32e032d032c032b032b032b032a032a032a0329032903280327032703260325,0x333033303330332033203310331033003300330026902680268032f032f032e,0x339033903380339033903380338033803370337033603360336033603350334,0x33a033a033a033a033a033a033a033a033a033a033903390339033903390339,0x340033e033f033e033e033d033d033c033c033c033c033c033c033c033b033a,0x347034603460346034503450345034503440343034203420341034103400340,0x3500350034f034e034d034c034c034b034a034a034a03490349034903480347,0x35c035c035b035a035903580357035603560355035503540353035203510351,0x368036703660365036503640364036303630362036203610360035f035e035d,0x375037403740373037203710370036f036f036e036e036d036c036b036a0369,0x383038203810380037f037f037e037d037c037b037a03790378037703760375,0x390038f038f038e038d038c038b038a03890388038703860386038503850384,0x39c039b039b039a039903980398039703960396039503940393039203910391,0x3a903a803a703a603a503a403a403a303a203a203a103a0039f039e039d039d,0x3b303b203b203b103b103b003af03af03ae03ad03ad03ac03ab03ab03aa03aa,0x3bf03be03bd03bc03bb03bb03ba03ba03b903b803b703b603b603b503b403b4,0x3ca03c903c803c803c703c603c503c503c403c303c303c203c203c103c003bf,0x3d203d203d103d103d103d003cf03ce03ce03cd03cd03cd03cc03cb03cb03cb,0x3dd03dc03dc03dc03db03da03d903d803d703d603d503d503d503d403d403d3,0x3e503e403e403e403e303e301a101a201a203e203e103e003df03de03dd03dd,0x3ef03ee03ed03ed03ec03eb03eb03ea03ea03ea03e903e903e803e703e603e5,0x3f503f503f403f303f303f203f203f203f203f103f103f103f003f003ef03ef,0x3fd03fc03fc03fb03fb03fa03f903f903f903f803f803f703f703f603f603f5,0x4040404040404010403040104020401040003ff03fe03fe03fd03fd03fd03fd,0x40a040a040a0409040904090409040804080407040604060405040504050405,0x412041204120411041004100410040f040f040e040d040c040c040c040b040b,0x41d041d041d041c041b041b041a041904180418041704160415041404130413,0x429042804280427042604260425042504240423042204210420041f041f041e,0x43704360436043504340433043204310430042f042e042d042c042b042a0429,0x444044304430442044104400440043f043e043d043c043b043a043904390438,0x453045204510450044f044f044e044d044c044b044a04490448044704460445,0x460045f045e045e045d045c045c045b045a0459045804570456045504540454,0x46d046c046c046b046a04690468046804670466046604650464046304620461,0x47a047904780477047604750475047404730472047204710470046f046f046e,0x48404830483048204820481048104800480047f047e047e047d047c047b047b,0x48d048d048c048c048c048b048b048a048a0489048904880488048704860485,0x4950495049404930493049204920492049204910490048f048f048e048e048e,0x49b049a00ef049a049a04990499049804980497049704970497049604960496,0x49f049f049f049e049e049e049e049d049d049d049d049d049c049b049b049b,0x4a604a604a504a504a504a404a404a404a404a304a204a204a104a104a0049f,0x4ac04ab04ab04ab04ab04aa04aa04a904a904a904a804a804a804a704a704a7,0x4b504b404b404b304b204b204b204b104b004af04af04af04af04ae04ad04ac,0x4c004bf04be04bd04bc04bc04bb04bb04ba04b904b904b804b704b704b604b5,0x4cb04cb04ca04c904c804c704c704c604c604c504c504c504c404c304c204c1,0x4d504d404d404d304d204d104d104d004d004cf04cf04cf04ce04cd04cc04cc,0x4df04de04de04dd04dd04dc04dc04db04da04da04da04d904d804d804d704d6,0x4e904e804e804e704e604e604e504e504e404e304e304e204e104e104e004e0,0x4f404f304f304f204f104f004f004ef04ee04ee04ed04ec04ec04eb04eb04ea,0x4fe04fe04fd04fc04fc04fb04fa04f904f904f804f704f704f604f5]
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

def localPhase1 : Phase := ⟨439,36,928,32⟩
def refs1 : Array ℕ := #[0x4ff000a00090009000800070007000600050004000400030002000200010000,0x507050605060505050505040012050305020010000f05010500000c000c04ff,0x21051105100510050f050e050e050d050c050c050b050b050a050905090508,0x2c002c002b002b002a00290029002700260513051300240024051205120022,0x3600350034003400330033003300320032003100310030002f002e002e002d,0x3e003d003d003d003c003c003c003b003b003a003a003a0039003800380037,0x460045004500450045004400440044004300420042004200410040003f003f,0x4b004b004a004a004a004a004a004a00490048004800480048004700470047,0x4e05160516004d004e05160515004d004d0514004c004c004c004b004c004c,0x51805180517051705170517051705170517051605160516051605160516004e,0x51a005600560519051900540054005400540052005200520052051805180518,0x5f005f005e005d005d005c005c005b005a005a005a0059005900590058051a,0x69051b00680067006700660066006500640064006300620062006100610060,0x524052305220521052105200520051f051f051e051e006c006b051d051c006a,0x52d007c052c052c052b052b052a052905290528052805270527052605260525,0x8905310088008700860085008500840083008200820530052f007f007f052e,0x53c053c053b053a05390538053805370536053605350534053405330532008a,0xa105480547054605450544054405430542054105410540053f053f053e053d,0x5530552055105510550054f054f054e054d054c054c054c054b054a054a0549,0x55d055c00b7055b055b055a0559055905580557055705560555055405540553,0x569056805670567056605650564056305630562056105610560055f055f055e,0x57305720572057105710570056f056e056d056d056c056c056b056a056a0569,0x57d057d057c057c057b057a0579057905780578057705760575057405740574,0x5870587058605860586058505850584058405830583058205810580057f057e,0x591059105910590058f058e058d058c058b058a058a05890589058805880588,0x599059a05990598059705960596059605950594059405930593059205920592,0x5a105a105a105a005a0059f059f059e059e059d059d059d059d059c059c059b,0x5a705a605a605a605a605a605a605a505a505a505a505a405a205a305a205a2,0x5ab05ab05ab05ab05aa05aa05aa05aa05aa05a905a805a805a705a705a705a7,0x5af05af05ae05ae05ae05ae05ad05ad05ad05ad05ac05ac05ac05ac05ac05ab,0x5b705b605b605b505b505b505b405b305b205b205b205b105b105b005b005af,0x5c205c205c105c005bf05be05bd05bc05bc05bb05bb05ba05b905b905b805b8,0x5ce05cd05cd05cc05cb05ca05c905c805c705c605c605c505c405c405c405c3,0x5db05da05d905d805d705d605d505d405d305d305d205d105d005cf05cf05ce,0x5e905e805e705e605e505e405e305e205e105e005df05de05de05dd05dd05dc,0x5f605f605f505f405f305f205f105f005ef05ee05ee05ed05ec05eb05eb05ea,0x6040603060206010601060005ff05ff05fe05fd05fc05fb05fa05f905f805f7,0x61106100610060f060f060e060d060c060b060a060906080607060606060605,0x61d061c061b061a061906180618061706170616061506150614061306130612,0x628062806270627062606250625062406240623062206210620061f061e061d,0x6330632063106300630062f062f062e062e062d062d062c062c062b062a0629,0x63c063c063b063a063a06390638063706370636063606350635063406340634,0x6440644064306430643064206420641063f0640063f063e063e063d063d063d,0x64b064b064b064b064a064a064a064906480648064706470646064606450644,0x655065406530653065306520652065106510650064f064f064f064e064d064c,0x65c065b065b065b065a065a0659065806580657065706570656065606560655,0x66306630663066206620662066106610660065f065e065e065d065d065c065c,0x66d066c066b066b066a06690669066806680668066706660666066506640664,0x67706760675067506740674067306720671067106700670066f066e066e066e,0x68006800680067f067e067d067d067c067c067b067a067a0679067806780677,0x68a068a06890688068706860685068506840684068306830682068206810681,0x69406940693069306920691069106900690068f068e068d068c068c068c068b,0x6a106a106a0069f069e069d069d069c069b069b069a06990698069706960695,0x6ad06ac06ac06ab06aa06aa06a906a806a806a706a606a506a406a306a306a2,0x6bc06bb06ba06b906b806b706b606b506b506b406b306b206b106b006af06ae,0x6ca06c906c906c806c706c606c506c406c306c206c106c006bf06be06be06bd,0x6d806d706d606d506d406d306d306d206d206d106d006cf06ce06cd06cc06cb,0x6e506e406e406e306e206e106e006df06de06dd06dd06dc06db06da06da06d9,0x6f406f306f206f106f006f006ef06ee06ed06ec06eb06ea06e906e806e706e6,0x70006ff06fe06fe06fd06fc06fb06fa06fa06f906f806f706f606f506f506f4,0x70c070b070a070a070907090708070707070706070607050704070307020701,0x7120712071207120711071107110710070e070f070e070d070d070c070c070c,0x717071707160716071607150715071507150715071407140714071407130712,0x71b071b071b071a071a071a071a071a07190719071807180718071707170717,0x72207220722072107200720071f071e071e071e071e071d071d071d071c071b,0x72b072a07290729072907280727072707260726072507240724072307230723,0x7370736073607350734073307320732073107300730072f072e072d072d072c,0x742074207410740073f073e073e073d073d073c073b073a0738073907380737,0x74c074b074b074a074a07490749074807470746074607450745074407430743,0x2b202b102b102b002af02af02ae02ad02ac02ab02aa02aa074e02a702a7074d,0x752075102bc0750074f02b902b902b802b702b702b702b602b502b402b402b3,0x75e075d075d075c075b075b075a075907590758075707560755075407540753,0x76a07690769076807670767076607650764076407630763076207610760075f,0x7760775077407730772077107710770076f076e076d076d076c076c076c076b,0x7840783078207810780077f077e077d077c077b077a077a0779077807780777,0x7910790078f078e078d078d078c078b078a0789078907880787078707860785,0x79e079d079c079c079b079a0799079807980797079707960795079407930792,0x7ac07ac07ab07aa07a907a807a707a607a507a407a307a207a107a0079f079f,0x7b707b607b607b507b407b307b307b207b207b107b007b007af07ae07ad07ad,0x7c207c107c007bf07bf07be07bd07bd07bd07bc07bc07bb07ba07ba07b907b8,0x7c907c907c907c807c807c707c707c607c607c607c507c407c407c307c307c2,0x7ce07ce07cd07ce07ce07cd07cd07cd033c033c07cc07cc07cc07cc07cb07ca,0x7cf07cf07cf07cf07cf07cf07cf07cf07cf07cf07ce07ce07ce07ce07ce07ce,0x7d507d407d307d307d307d207d207d107d107d107d107d107d107d107d007cf,0x7dc07db07db07db07d907d907da07d907d807d707d707d707d607d607d507d5,0x7e507e507e407e307e207e107e107e007df07df07df07de07de07de07dd07dc,0x7f107f107f007ef07ee07ed07ec07eb07eb07ea07ea07e907e807e707e607e6,0x7fd07fc07fb07fa07fa07f907f907f807f807f707f607f507f407f307f307f2,0x80a080908090808080708060805080408040803080308020801080007ff07fe,0x818081708160815081408140813081208110810080f080e080d080c080b080a,0x8270826082508240823082208210820081f081e081d081c081c081b081a0819,0x8330832083208310830082f082e082d082c082c082c082b082a082908280828,0x83f083e083e083d083c083b083b083a08390839083808370836083508340834,0x84a084908480847084708460845084508440843084308420841084108400840,0x8550854085308520851085108500850084f084e084e084d084d084c084b084b,0x85f085e085e085e085d085c085b085a08590858085808570857085608560855,0x868086808670867086708660865086408640862086308620861086008600860,0x874087308720872087108700870086f086e086d086c086c086c086b086a0869,0x87e087c087d087c087b087a0879087808780877087608760875087508740874,0x887088608860886088508840883088208820882088108810880087f087f087e,0x88d088d088c088c088c088a088b088a088a0889088908890888088808870887,0x8950894089408930893089208920892089208910890088f088f088e088e088d,0x89a089a089a0898089908980898089808970897089608960895089508950895,0x8a108a108a108a008a008a008a0089f089f089d089e089d089c089b089b089b,0x8aa08aa08aa08a908a808a808a808a708a708a608a508a408a408a308a208a2,0x8b508b508b508b408b308b308b208b108b008b008af08ae08ad08ac08ab08ab,0x8c108c008c008bf08be08be08bd08bd08bc08bb08ba08b908b808b708b708b6,0x8ce08cd08cd08cc08cb08ca08c908c808c708c608c508c408c308c308c208c1,0x8db08da08da08d908d808d708d708d608d508d408d308d208d108d008d008cf,0x8e908e808e708e608e508e508e408e308e208e108e108e008df08de08dd08dc,0x8f708f608f508f408f308f208f208f108f008ef08ee08ed08ec08eb08ea08ea,0x9040903090309020901090008ff08ff08fe08fd08fd08fc08fb08fa08f908f8,0x91109100910090f090e090d090d090c090b090a090a09090908090709060905,0x91b091a091a0919091909180918091709170916091509150914091309120912,0x92409240923092209220921092109200920091f091f091e091e091d091d091c,0x92b092b092a0929092909280928092809280927092709260926092509250925,0x932093109310931093109300930092f092f092e092d092d092d092c092c092c,0x937093609360935093509350935093409340934093409340933093209320932,0x93d093d093c093c093c093b093b093b093b093a093a093a0939093909380937,0x943094209420942094209410941094009400940093f093f093f093e093e093e,0x94c094b094b094a094909490949094809470946094609460946094509440943,0x95604c0095509540953095309520952095109500950094f094e094e094d094c,0x9600960095f095e095d095c095c095b095b095a095a095a0959095804c30957,0x4d5096909690968096709660966096509650964096409640963096209610961,0x96b04de04de096a096a04dc04dc04db04da04da04da04d904d804d804d604d6,0x97509740974097309720972097109710970096f096f096e096d096d04e0096c,0x4f4097d097d04f204f1097c097c097b097a097a097909780978097709770976,0x4fe04fe04fd04fc04fc04fb04fa04f904f904f804f704f7097e04f5]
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

def localPhase2 : Phase := ⟨475,37,896,32⟩
def refs2 : Array ℕ := #[0xb097f00090009000800070007000600050004000400030002000200010000,0x160985001509840014098300120012098200100010000e0981000c000c0980,0x98e098d098c001f098b098a098a001c0989001b0988001a0987001800180986,0x995002c0994099409930029002800290026099200250991002409900023098f,0x360036099a0034099900330033099800320997003100300996002f002f002d,0x3f003d003d003d099e003c003c099d003b099c099c003a099b003800380038,0x460045004500450045004400440044004300420042004200410040003f003f,0x4b004b004a004a004a004a004a004a00480048004800480048004700470047,0x4e004e004e004e004e004e004e004e004e004b004b004b004b004b004b004b,0x510051099f099f099f099f099f004f004f004f004f004f004f004f004f004e,0x9a509a4051a09a309a309a205190055005509a109a009a009a009a000510051,0x9aa09a909a909a809a809a8005d09a709a7005b005b09a609a609a609a609a5,0x9b309b3006909b209b109b009af09ae09ae0065006509ad09ad09ac09ab09ab,0x9bf09be09be09bd09bd09bc09bb09ba09b909b809b709b609b6006c09b509b4,0x9cb09ca09c909c909c809c709c609c509c509c409c309c209c109c009c009bf,0x9d609d509d509d4008709d309d309d209d109d009cf09ce09ce09cd09cd09cc,0x9de09de0094009409dd09dc009109db09da09da008e09d909d909d8008c09d7,0xa200a100a0009f009f09e209e2009c009b009a009a09e109e00098009709df,0xad00ac00ab00ab00aa00a900a900a800a700a600a600a600a500a400a400a3,0x9e609e509e409e309e300b400b300b300b200b100b100b000af00ae00ae00ad,0x9f009ef09ee09ee09ed09ec00c009eb09eb09ea09e909e900bb09e809e809e7,0x9fc09fb09fa09f909f909f809f709f609f509f409f309f309f209f109f109f0,0xa080a070a060a060a050a050a040a030a020a010a000a0009ff09fe09fe09fd,0xa120a120a110a110a100a0f0a0e0a0d0a0d0a0c0a0c0a0c0a0b0a0a0a090a09,0xa1c0a1c0a1c0a1b0a1a0a190a190a180a170a160a150a150a150a140a140a13,0xa220a2200f500f50a210a200a200a200a1f0a1f0a1f0a1e0a1e04990a1d0a1d,0xfd00fd00fc00fc00fc0a250a240a240a2400f800f800f800f70a230a230a23,0xa260a270a260a260100010001000100010000fe00fe00fe00fe00fe00fd00fd,0xa2a0a2a0a2a0a2a0a290a290a290a290a290a290a290a290a280a270a270a26,0xa2f0a2f0a2e0a2e0a2e0a2e0a2d0a2d0a2d0a2d0a2c0a2b0a2b0a2c0a2b0a2a,0x111011101110a320a320a32010e010e010d0a310a30010a010a010a010a0a2f,0x11d011d011c011b01190119011801170a340116011601140114011401130a33,0x1290a350128012701260125012401230122012101210120011f011f011f011e,0x136013601340133013201310a36012f012e012e012d012c012b012a012a0129,0x1440143014201410140013f013e0a3a013c013c013a0a3901390a3801380a37,0x15101510150014f014f014d014c014b014a0149014901480147014601460145,0x15f015e015d015c015c015b015a015a01590158015701560155015401540152,0x16b0a3d0a3d01690a3c016801670a3b01660164016401630162016101610160,0xa470a46017501750a450a440a4301710a420a41016f0a400a3f016d016d0a3e,0xa500a500a4f0a4f0a4e0a4d0a4d0a4c0a4c0a4b017b0a4a0a490a480a480178,0xa5b0a5a0a590a580a580a570a570a560a560a550a540a530a530a520a520a51,0xa640a640a630a630a630a620a620a610a610a600a600a5f0a5f0a5e0a5d0a5c,0xa6c0a6c0a6b0a6b0a6a0a690a690a690a680a680a680a670a670a660a650a65,0xa740a740a730a720a710a700a6f0a6f03df03e003e003e00a6e0a6e0a6e0a6d,0xa7c0a7b0a7b0a7a0a7a0a7a0a790a780a780a770a760a760a750a750a750a74,0xa800a800a800a7f0a7f0a7f01b401b401b401b30a7e0a7d0a7d0a7d0a7c0a7c,0xa860a860a850a850a850a840a840a840a830a830a820a820a820a820a810a81,0xa8e0a8d0a8d0a8d0a8d0a8c0a8b0a8b0a8a0a8a0a8a0a890a880a880a870a87,0xa950a940a930a930a920a920a920a910a910a900a8f0a8f0a8f0a8e0a8e0a8e,0xa9f0a9e0a9d0a9c0a9b0a9b0a9b0a9a0a9a0a990a990a990a980a970a960a95,0xaaa0aaa0aa90aa90aa80aa80aa70aa60aa50aa50aa40aa30aa20aa20aa10aa0,0xab40ab40ab30ab30ab20ab10ab10ab00ab00aaf0aae0aad0aac0aac0aac0aab,0x1f70abf0abe01f50abd0abc0abb0aba0ab90ab901ee0ab80ab70ab60ab501ea,0xac6020202020ac502000ac40ac301fe0ac201fd01fc0ac101fa01f90ac001f8,0x21202110210020f020e020d020c020b020b0209020902080207020602050204,0x220021f021f021e021d021c021b021a02190218021702160215021402140213,0x22e022d022c022b022a02290229022802280227022602250224022302220221,0x23b023a023a023902380237023602350234023302330232023102300230022f,0x24a02490248024702460246024502440243024202410240023f023e023d023c,0x25602550254025402530252025102500250024f024e024d024c024b024b024a,0xacc026102600acb0aca0aca025d025d0ac90ac80ac8025b025a0ac702570257,0x32f032f032f032f032e032e0acf02640ace0ace02640acd0acd0acc0acc0acc,0xad60ad50ad40ad40ad40ad30ad30ad30ad30ad30ad10ad20ad10ad10ad0032f,0xad80ad8027302730273027302720ad70ad702720270027002700ad60ad60ad6,0x27b027b0ada0ad90ad90ad9027702770277027702760276027602760ad80ad8,0xae20ae10ae00ae00ae002810adf0adf0ade0ade0add0adc0adc0adb0adb0adb,0xaed0aec0aec0aeb0aea0ae90ae80ae80ae80ae70ae70ae60ae50ae40ae30ae3,0xaf70af60af50af40af30af20af20af10af10af10af00af00aef0aef0aee0aed,0xb050b040b030b020b020b010b000aff0afe0afd0afc0afb0afb0afa0af90af8,0xb120b110b110b100b0f0b0e0b0d0b0d0b0c0b0b0b0a0b090b080b070b060b05,0xb1b0b1b02bd0b1a0b190b180b180b170b160b160b160b150b140b130b130b12,0xb240b230b230b220b210b210b2002c402c402c302c30b1f0b1e0b1d0b1d0b1c,0x2d602d502d402d302d202d102d002cf0b290b290b280b280b270b260b260b25,0xb2c02e002e00b2b0b2a02dd02dd02dc02dc02da02d902d902d802d802d802d7,0xb3302ef02ef0b3202ec0b310b3002e902e90b2f02e602e60b2e02e402e30b2d,0xb3e0b3d0b3c0b3b0b3a0b3a0b3902f90b380b370b360b350b340b3402f202f2,0xb480b47030a030a0b460b450b440b430b430b420b420b410b4003020b3f0b3f,0xb510b500b4f03180b4e03160b4d03140b4c0b4c0b4b0b4b0b4a0b4a0b490b49,0xb5b0b5a0b5a03230b590b590b580b570b560b550b540b540b530b520b52031b,0x267032e0b640b630b620b620b610b600b600b5f0b5e0b5e0b5d0b5d0b5c0b5b,0xb680b680b68033303330b670b670331033103310b660b650b650b6502680267,0x33903390338033903390338033803380337033703370337033703370b690335,0x33a033a033a033a033a033a033a033a033a033a033903390339033903390339,0x340033e033f033e033e033d033d033c033c033c033c033c033c033c033b033a,0x347034603460346034503450345034503440343034203420341034103400340,0xb6a0b6a034f034e034e034c034c034c034a034a034a03490349034903480347,0xb6f035c035c0b6e035a035803570b6d03560b6c03550354035403530b6b0b6b,0xb780b770b760b750b750b740b740b730b730b720b72036103610b710b70035d,0x3750b7d03740b7c0372037203700b7b036f0b7a036e0b79036c036c036a036a,0xb8503820b8403800b83037f0b820b81037d037b037a0b8003780b7f03760b7e,0x390038f038f038e038d038c0b88038a0389038803870b8703860b8603850384,0xb8a039b039b039a03990398039803970396039603950394039303920b890391,0x3a903a803a703a60b8c0b8b0b8b03a303a203a203a1039f039f039e039d039d,0xb960b950b950b940b940b930b920b920b910b900b900b8f0b8e0b8e0b8d0b8d,0xba10ba00ba00b9f0b9e0b9e0b9d0b9d0b9c0b9b0b9a0b990b990b980b970b97,0xbac0bab0baa0baa0ba90ba80ba80ba80ba70ba60ba50ba40ba40ba30ba20ba1,0xbb70bb70bb60bb50bb50bb40bb30bb20bb20bb10bb00bb00baf0bae0bad0bad,0xbc20bc10bc00bc00bc00bbf0bbe0bbd0bbc0bbb0bba0bba0bba0bb90bb80bb8,0xbc90bc80bc80bc70bc70bc70bc60bc60bc50bc50bc401a001a00bc40bc30bc3,0x3f103f10bcf0bce0bcd0bcd0bcc0bcc0bcc03ec03ec03eb0bcb0bcb0bca0bca,0xbd303f70bd203f603f60bd10bd10bd00bd00bd003f403f403f403f403f203f2,0xbd90bd90bd80bd70bd70bd70bd60bd60bd60bd60bd50bd40bd40bd40bd30bd3,0xbe00be00bdf0bdd0bdd0bdd0bde0bdd0bdc0bdb0bda0bda0bd90bd90bd90bd9,0xbe60be60be60be50be50be50be50be40be40be30be20be20be10be10be10be1,0xbf00bf00bf00bef0bee0bed0bed0bec0bec0beb0bea0be90be90be80be70be7,0xbf80bf80bf8041c0bf70bf704190bf60bf50bf50bf404160bf30bf20bf10bf1,0xbfd042804280bfc04260bfb042504250bfa04230422042004200bf90bf9041e,0x43704360436043504340433043204310430042f042e042d042c042b0bfe0429,0x444044304430442044104400440043f043e043d043c043b043a043904390438,0x453045204510450044f044f044e044d044c044b044a04490448044704460445,0x460045f045e045e045d045c045c045b045a0bff045804570456045504540454,0x46d046c046c046a046a0c01046804680c000466046604650464046304620461,0xc070c060c05047604760c040c0404740c0304720472047004700c020c02046e,0xc0e0c0d0c0d0c0c0c0c0c0b0c0b0c0a0c0a047f047e0c09047c047c047b0c08,0xc160c160c150c150c150c140c140c130c130c120c120c110c110c100c0f0484,0xc1d0c1d0c1d0c1c0c1c0c1b0c1b0c1b0c1b0c1a0c190c180c180c170c170c17,0xc250c240c230c220c2200ed00ed0c210c210c200c200c200c200c1f0c1e0c1e,0xc290c290c280c280c2804a004a00c270c260c260c260c260c260c250c250c25,0x4a904a904a804a804a704a704a704a604a604a60c2a0c2a0c2a0c2a0c290c29,0xc300c2f0c2f04ad04ad04ad0c2e0c2d0c2d0c2c0c2c0c2b0c2b0c2b04a904a9,0xc360c360c360c350c350c350c340c340c330c330c330c320c320c320c310c30,0xc400c3f0c3e0c3e0c3d0c3d0c3d0c3c0c3b0c3b0c3a0c390c390c390c380c37,0xc4a0c4a0c490c480c470c470c460c450c450c440c430c430c420c420c410c40,0xc540c530c520c520c510c500c500c4f0c4e0c4d0c4d0c4d0c4c0c4c0c4b0c4b,0xc600c5f0c5e0c5d0c5d0c5c0c5b0c5a0c590c590c590c580c570c570c560c55,0xc6a04e804e80c690c680c680c670c670c660c650c650c640c630c620c610c61,0x4f404f304f30c720c7104f004f00c700c6f0c6f0c6e04ec0c6d0c6c0c6c0c6b,0x4fe04fe04fd04fc04fc04fb0c7404f904f90c7304f704f704f604f4]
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

def localPhase3 : Phase := ⟨475,37,928,32⟩
def refs3 : Array ℕ := #[0x4ff097f00090009000800070007000600050004000400030002000200010000,0x5070c7a05060c7905050c78001205030c770010001005010c76000c000c0c75,0x98e00210c8105100c800c7f0c7f050d0c7e050c0c7d050b0c7c050905090c7b,0x995002c09940994099300290029002900260c830513099100240c820512098f,0x360036099a0034099900330033099800320997003100300996002f002f002d,0x3f003d003d003d099e003c003c099d003b099c099c003a099b003800380038,0x460045004500450045004400440044004300420042004200410040003f003f,0x4b004b004a004a004a004a004a004a00480048004800480048004700470047,0x4e05160516004e004e05160516004e004e0c84004b004b004b004b004b004b,0x5200520c850c850c850c850c8505170517051705170517051705170517004e,0x9a409a4051a09a209a209a205190519051909a10c860c860c860c8600520052,0x9aa09a909a909a809a809a8005d09a709a7005b005b09a609a609a609a609a4,0x9b30c87006909b209b109b009af09ae09ae0065006509ad09ad09ac09ab09ab,0xc920c910c910c900c900c8f0c8e0c8d0c8c0c8b0c8a09b609b60c890c8809b4,0x9ca09ca0c9c0c9c0c9b0c9a0c990c980c980c970c960c950c940c930c930c92,0x9d60c9f09d509d4008709d309d309d209d109d009cf0c9e0c9e09cd09cd0c9d,0xca60ca6053b053b0ca50ca405380ca30ca20ca205350ca10ca10ca0053309d7,0xa105480547054605460caa0caa05430542054105410ca90ca8053f053e0ca7,0x5530552055105510550054f054f054e054d054c054c054c054b054a054a0549,0xcad0cac09e50cab0cab055a0559055905580557055705560555055405540553,0xcb70cb60cb50cb50cb40cb305650cb20cb20cb10cb00cb005600caf0caf0cae,0xcc30cc20cc10cc00cc00cbf0cbe0cbd0cbc0cbb0cba0cba0cb90cb80cb80cb7,0xcce0ccd0ccc0ccc0ccb0ccb0cca0cc90cc80cc70cc60cc60cc50cc40cc40cc4,0xcd80cd80cd70cd70cd60cd50cd50cd40cd40cd30cd30cd20cd10cd00ccf0ccf,0xce30ce30ce30ce20ce10ce00cdf0cde0cdd0cdc0cdb0cdb0cdb0cda0cda0cd9,0xce90ce8059b059b0ce70ce60ce60ce60ce50ce50ce5059505950ce40ce40ce4,0x5a405a405a205a205a20cec0cec0cec0cec059f059f059f059e0ceb0ceb0cea,0xced0ced0ced0ced05a705a705a705a705a705a605a600ff00ff05a605a405a4,0xcf10cf10cf10cf10cf00cf00cf00cf00cf00cf00cef0cef0cee0ced0ced0ced,0xcf50cf50cf40cf40cf40cf40cf30cf30cf30cf30cf20cf20cf20cf20cf20cf1,0x5b605b605b60cf70cf70cf705b305b305b20cf60cf605b005b005b005b00cf5,0x5c205c205c105c005bd05be05bd05bc0cf905bb05bb05b905b905b905b80cf8,0x5ce0cfa05cd05cc05cb05ca05c905c805c705c605c605c505c405c405c405c3,0x5db05db05d905d805d705d60cfb05d405d305d305d205d105d005cf05cf05ce,0x5e905e805e705e605e505e405e30cff05e105e105df0cfe05de0cfd05dd0cfc,0x5f605f605f505f405f405f205f105f005ef05ee05ee05ed05ec05eb05eb05ea,0x6040603060206010601060005ff05ff05fe05fd05fc05fb05fa05f905f905f7,0x6110d030d03060f0d02060e060d0d01060b0d00060906080607060606060605,0xd0c0d0b061a061a0d0a0d090d0906170d080d0706150d060d05061306130d04,0xd170d170d160d160d150d140d140d130d130d120d110d100d0f0d0e0d0d061d,0xd230d220d210d200d200d1f0d1f0d1e0d1e0d1d0d1c0d1b0d1b0d1a0d190d18,0xd2d0d2d0d2c0d2b0d2b0d2a0d290d280d280d270d270d260d260d240d250d24,0xd370d370d360d360d350d340d340d330d310d320d310d300d300d2f0d2e0d2e,0xd400d400d3f0d3f0d3e0d3d0d3d0d3d0d3c0d3b0d3a0d3a0d390d390d390d38,0x6580d470d460d450d450d450d440d440d440d430d430d430d420d420d410d40,0x65e065e065e065d065d065d0d490d490d490d480d4806590659065906580658,0xd4f0d4f0d4e0d4e0d4e0d4d0d4d0d4d0d4c0d4c0d4b0d4b0d4b0d4b0d4a0d4a,0xd570d560d550d550d550d540d540d540d530d530d530d520d510d510d500d50,0xd5f0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d580d580d580d570d570d57,0xd680d670d670d660d650d650d650d640d640d630d620d620d610d600d600d5f,0xd750d750d740d730d720d710d700d6f0d6e0d6e0d6d0d6c0d6b0d6b0d6a0d69,0xd7f0d7f0d7e0d7e0d7d0d7c0d7c0d7b0d7b0d7a0d790d780d770d770d770d76,0x6a10d88069f069f0d870d860d860d850d840d8406990d830d820d810d800695,0xd8f06ac06ac0d8e06aa0d8d0d8c06a80d8b06a706a60d8a06a406a30d8906a2,0x6bc06bb06ba06b906b806b706b606b506b506b306b306b206b106b006af06ae,0x6ca06c906c906c806c706c606c506c406c306c206c106c006bf06be06be06bd,0x6d806d706d606d506d406d306d306d206d206d106d006cf06ce06cd06cc06cb,0x6e506e406e406e306e206e106e006df06de06dd06dd06dc06db06da06da06d9,0x6f406f306f206f106f006f006ef06ee06ed06ec06eb06ea06e906e806e706e6,0x70006ff06fe06fe06fd06fc06fb06fa06fa06f906f806f706f606f506f506f4,0xd94070b070a0d930d920d92070707070d9107050705070507040d9007010701,0xd990d990d990d990d980d980d98070e0d970d96070e0d950d950d940d940d94,0xda00d9f0d9e0d9e0d9e0d9d0d9d0d9d0d9d0d9d0d9b0d9c0d9b0d9b0d9a0d99,0xda20da2071c071c071c071c071b071b071b071b0da10da10da10da00da00da0,0x724072407240da40da40da40da30da30da30da3071f071f071f071f0da20da2,0xdad0dac0dab0dab0dab0daa0da90da90da80da80da70da60da60da50da50da5,0xdb80db70db70db60db50db40db30db30db30db20db20db10db00daf0daf0dae,0xdc30dc30dc20dc10dc00dbf0dbf0dbe0dbe0dbe0dbd0dbc0dbb0dba0db90db8,0xdcf0dce0dcd0dcc0dcc0dcb0dcb0dca0dc90dc80dc70dc60dc60dc50dc40dc4,0xb120b110b110b100b0f0b0e0b0d0b0d0b0c0b0b0b0a0b0a0dd00b070b070dcf,0xdd30dd302bd0dd20dd10b180b180b170b160b160b160b150b140b130b130b12,0xddd0ddc0ddc0ddb0dda0dda0dd90759075907580dd80dd70dd60dd50dd50dd4,0x76a07690769076807670767076607650de30de30de20de20de10de00ddf0dde,0xde6077507740de50de40771077107700770076e076d076d076c076c076c076b,0xded078307830dec07800deb0dea077d077d0de9077a077a0de8077807780de7,0xdf70df60df50df40df30df30df2078c0df10df00df00def0dee0dee07860786,0xe010e00079d079d0dff0dfe0dfd0dfc0dfc0dfb0dfb0dfa0df907950df80df8,0xe0a0e090e0807ab0e0707a90e0607a70e050e050e040e040e030e030e020e02,0xe130e120e1207b60e110e1107b40e100e0f0e0e0e0d0e0d0e0c0e0b0e0b07ae,0xe1e07c20e1d0e1c0e1b0e1a0e190e180e180e170e160e160e150e150e140e13,0xe220e220e2207c907c90e210e2107c707c707c70e200e1f0e1f0e1f07c40e1e,0x7ce07ce07cd07ce07ce07cd07cd07cd033c033c033c033c033c033c033b07cb,0x7cf07cf07cf07cf07cf07cf07cf07cf07cf07cf07ce07ce07ce07ce07ce07ce,0x7d507d407d307d307d307d207d207d107d107d107d107d107d107d107d007cf,0x7dc07db07db07db07d907d907da07d907d807d707d707d707d607d607d507d5,0xe230e2307e407e307e307e107e107e107df07df07df07de07de07de07dd07dc,0xe2807f107f10e2707ef07ed07ec0e2607eb0e2507ea07e907e907e80e240e24,0xe310e300e2f0e2e0e2e0e2d0e2d0e2c0e2c0e2b0e2a07f507f50e290e2907f2,0x80a0e3608090e350807080708050e3408040e3308030e320801080107ff07ff,0xe3c0817081708150e3b08140e3a0e3908120810080f0e38080d080d080b0e37,0x8270826082508240823082208220820081f081e081d0e3e081c0e3d081a0819,0xe400832083208310830082f082e082d082c082c082c082b082a08290e3f0828,0x83f083e083e083d0e420e410e41083a08390839083808360836083508340834,0xe4d0e4c0e4b0e4a0e4a0e490e480e480e470e460e460e450e440e440e430e43,0xe570e560e560e550e540e540e530e530e520e510e510e500e500e4f0e4e0e4e,0xe610e600e600e600e5f0e5d0e5e0e5d0e5c0e5b0e5a0e590e590e580e580e57,0xe6d0e6d0e6c0e6b0e6b0e6a0e690e680e680e670e660e650e640e630e620e62,0xe760e750e740e740e740e730e720e720e710e710e700e700e700e6f0e6e0e6e,0x8800e7e0e7d0e7c0e7c0e7b0e7a0e7a0e790e790e780e780e780e780e770e77,0x8890889088908880e830e830e820e820e820e810e8108830e800e800e7f0e7f,0xe87088f088f088e088e088e0e86088d088d0e850e840e840e840e84088b088b,0xe8d0e8d0e8c0e8b0e8b0e8b0e8a0e8a0e8a0e8a0e890e880e880e880e870e87,0xe920e920e910e900e900e900e900e900e8f0e8f0e8e0e8e0e8d0e8d0e8d0e8d,0xe990e990e990e980e980e980e980e970e970e950e960e950e940e930e930e93,0xea30ea30ea30ea20ea10ea00ea00e9f0e9f0e9e0e9d0e9c0e9c0e9b0e9a0e9a,0xeab0eab0eab08b40eaa0eaa08b10ea90ea80ea80ea708ae0ea60ea50ea40ea4,0xeb008c008c00eaf08be0eae08bd08bd0ead08bb08ba08b808b80eac0eac08b6,0x8ce08cd08cd08cc08cb08ca08c908c808c708c608c508c408c308c30eb108c1,0x8db08da08da08d908d808d708d708d608d508d408d308d208d108d008d008cf,0x8e908e808e708e608e508e508e408e308e208e108e108e008df08de08dd08dc,0x8f708f608f508f408f308f208f208f108f008ee08ee08ed08ec08eb08ea08ea,0x90409030903090109010eb308ff08ff0eb208fd08fd08fc08fb08fa08f908f8,0xeb90eb80eb8090e090e0eb70eb7090c0eb6090a090a090809080eb50eb40905,0xec00ebf0ebf0ebe0ebe0ebd0ebd0ebc0ebc091609150ebb0913091309120eba,0xec80ec80ec70ec60ec60ec50ec50ec40ec40ec30ec30ec20ec20ec10ec1091b,0xece0ece0ece0ecd0ecd0ecc0ecc0ecc0ecc0ecb0ecb0eca0eca0ec90ec90ec9,0xed60ed50ed40ed40ed40ed30ed30ed20ed20ed10a1c0a1c0a1c0ed00ecf0ecf,0xedb0eda0ed90ed90ed9093809380ed80ed70ed70ed70ed70ed70ed60ed60ed6,0x9400940093f093f093e093e093e093d093d093d093c093c093c093c0eda0edb,0xee00edf0edf09440944094404ac0ede0ede0edd0edd0edc0edc0edc09400940,0xee50ee50ee50ee40ee40ee40ee30ee30ee20ee20ee20ee10ee10ee10c300ee0,0xeef0eee0eed0eed0eec0eec0eec0eeb0eea0eea0ee90ee80ee80ee80ee70ee6,0xef90ef90ef80ef70ef60ef60ef50ef40ef40ef30ef20ef20ef10ef10ef00eef,0xc540f020f010f010f000eff0eff0efe0efd0efc0efc0efc0efb0efb0efa0efa,0xf040c5f0c5e0f030f030c5c0c5b0c5a0c590c590c590c580c570c570c550c55,0xf0e097409740f0d0f0c0f0c0f0b0f0b0f0a0f090f090f080f070f060c610f05,0x4f4097d097d0c720c71097c097c0f140f130f130f1209780f110f100f100f0f,0x4fe04fe04fd04fc04fc04fb0c7404f904f90c7304f704f7097e04f4]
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

def localPhase4 : Phase := ⟨439,36,960,32⟩
def refs4 : Array ℕ := #[0x4ff0f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1a0f190f190f180f170f170f160f15,0x507050605060505050505040503050305020f220f21050105000f200f2004ff,0x21051105100510050f050e050e050d050c050c050b050b050a050905090508,0x2c002c002b002b002a00290029002700260513051300240024051205120022,0x3600350034003400330033003300320032003100310030002f002e002e002d,0x3e003d003d003d003c003c003c003b003b003a003a003a0039003800380037,0x460f250f25004500450f240f24004400430f230042004200410040003f003f,0xc840c840f290f290f290f290f290f290f280f270f270f270f270f260f260047,0x5160516051605150516051605150515051505140514051405140c8405140514,0x518051805170517051705170517051705170516051605160516051605160516,0x51a0f2a00560519051900540054005400540052005200520052051805180518,0xf320f320f310f300f300f2f0f2f0f2e0f2d0f2d0f2d005900590f2c0f2b051a,0xf3b051b051b0f3a0f3a0f390f390f380f370f370f360f350f350f340f340f33,0x5240f3c05220521052105200520051f051f051e051e0c89051d051d051c051c,0xf450f440f430f430f420f420f410f400f400f3f0f3f0f3e0f3e0f3d0f3d0525,0xf510f5005310f4f0f4e0f4d0f4d0f4c0f4b0f4a0f4a0f490f480f470f470f46,0xf5d0f5d0f5c0f5b0f5a0f590f590f580f570f570f560f550f550f540f530f52,0x5480f690f680f670f660f650f650f640f630f620f620f610f600f600f5f0f5e,0xf740f730f720f720f710f700f700f6f0f6e0f6d0f6d0f6d0f6c0f6b0f6b0f6a,0xf7e0f7d0f7d0f7c0f7c0f7b0f7a0f7a0f790f780f780f770f760f750f750f74,0xf8a0f890f880f880f870f860f850f840f840f830f820f820f810f800f800f7f,0xf950f940f940f930f930f920f920f910f900f900f8f0f8e0f8d0f8c0f8b0f8a,0xf9f0f9f0f9e0f9e0f9d0f9c0f9b0f9b0f9a0f9a0f990f980f970f960f960f96,0xfa80fa70fa60fa60fa60fa50fa50fa40fa40fa30fa30fa30fa20fa10fa10fa0,0xfb20fb20fb20fb10fb00faf0faf0fae0fad0fac0fac0fab0fab0faa0faa0fa9,0xfbb0fbb0fbb0fba0fb90fb80fb80fb80fb70fb60fb60fb50fb50fb40fb30fb3,0xfc20fc20fc20fc10fc10fc00fc00fbf0fbf0fbe0fbd0fbd0fbd0fbc0fbc0fbc,0xfc70fc60fc60fc60fc60fc60fc50fc40fc40fc40fc40fc40fc30fc30fc30fc3,0xfcb0fcb0fcb0fcb0fca0fca0fc90fc90fc90fc80fc80fc80fc70fc70fc70fc7,0xfd00fd00fce0fcf0fcf0fce0fcd0fcd0fcd0fcd0fcc0fcc0fcc0fcc0fcc0fcb,0xfd90fd80fd80fd70fd70fd60fd50fd40fd30fd30fd30fd20fd20fd10fd10fd0,0xfe40fe40fe30fe20fe10fe00fdf0fde0fde0fdd0fdd0fdc0fdb0fdb0fda0fda,0xff00fef0fef0fee0fed0fec0feb0fea0fe90fe80fe80fe70fe60fe60fe60fe5,0xffd0ffc0ffb0ffa0ff90ff80ff70ff60ff50ff50ff40ff30ff20ff10ff10ff0,0x100b100a100910081007100610051004100310021001100010000fff0fff0ffe,0x10191019101810171016101510141013101210111010100f100e100d100d100c,0x1026102510241023102310221022102210211020101f101e101d101c101b101a,0x103310321032103110311030102f102f102e102d102c102b102a102910281027,0x1040103f103e103d103c103b103b103a103a1039103810381037103610351034,0x104c104c104b104a104910481047104610461045104410431042104110411040,0x1057105610561055105510541054105310531052105110501050104f104e104d,0x105f105f105e105e105e105d105d105c105c105b105a10591059105810581058,0x1066106610651065106510641064106410631063106310621062106110601060,0x106e106e106e106e106d106d106c106b106a106a106910691068106810671066,0x107610751075107510751074107410731073107210711071107110701070106f,0x107e107d107c107c107b107b107b107a107a1079107910791078107810771076,0x108410841084108310831083108210821081108010801080107f107f107e107e,0x108c108b108b108b108a10891089108810881088108710861086108510851085,0x109810971096109510931094109310921091109110901090108f108e108d108d,0x10a110a110a110a0109f109e109e109d109d109c109b109b109a109910991098,0x10a910a910a810a810a710a710a610a610a510a510a410a410a310a310a210a2,0x10b310b310b210b210b110b010b010af10af10ae10ad10ac10ab10ab10ab10aa,0x10c010c010bf10be10bd10bc10bc10bb10ba10ba10b910b810b710b610b510b4,0x10cb10ca10ca10c910c810c810c710c610c610c510c510c410c310c210c210c1,0x10da10d910d810d710d610d510d410d310d310d210d110d010cf10ce10cd10cc,0x10e810e710e710e610e510e410e310e210e110e010df10de10dd10dc10dc10db,0x10f610f510f410f310f210f110f110f010f010ef10ee10ed10ec10eb10ea10e9,0x1103110211021101110010ff10fe10fd10fc10fb10fb10fa10f910f810f810f7,0x111211111110110f110e110e110d110c110b110a110911081107110611051104,0x111d111c111b111b111a11191119111811181117111611151114111311131112,0x11291128112711271126112611251124112411231123112211211120111f111e,0x112f112f112f112f112e112e112e112d112c112c112b112a112a112911291129,0x113411341134113411341133113211321132113211311131113111311130112f,0x1138113911381137113711371137113711361136113511351135113411341134,0x113f113f113f113e113d113d113c113b113b113b113b113a113a113a113a1138,0x1149114811471147114711461145114511441144114311421142114111401140,0x11531152115211511150114f114f114f114e114d114d114c114b114a114a114a,0x742074207410740073f073e073e073d073d073c073b073b0739073907391153,0x2a402a3074b02a202a207490749074807470746074607450745074407430743,0x115b115a115a115911581158115711561155115402a902a902a802a602a602a5,0x116811671167116611651164116311621161116111611160115f115e115d115c,0x1175117411731172117111711170116f116f116e116d116c116b116a116a1169,0x1180117f117f117e117d117d117c117b117a117a117911791178117711771176,0x118d118c118b118a118911881188118711861185118411841183118311821181,0x119b119a11991198119711961195119411931192119111911190118f118f118e,0x11a811a711a611a511a411a411a311a211a111a011a0119f119e119e119d119c,0x11b611b511b411b411b311b211b111b011b011af11ae11ad11ac11ab11aa11a9,0x11c411c411c311c211c111c011bf11be11bd11bc11bb11ba11b911b811b711b7,0x11cf11ce11ce11cd11cc11cb11cb11ca11ca11c911c811c811c711c611c511c5,0x11da11d911d811d711d711d611d511d511d511d411d411d311d211d211d111d0,0x11e111e111e111e011e011df11df11de11de11de11dd11dc11dc11db11db11da,0x11e611e611e511e511e511e511e511e507d107d111e411e411e411e411e311e2,0x11e711e711e711e711e711e711e611e711e711e611e611e611e611e611e611e6,0x11ed11ec11eb11eb11eb11ea11ea11e911e911e911e911e911e911e911e811e7,0x11f411f311f311f311f211f211f111f111f011ef11ef11ef11ee11ee11ed11ed,0x11ff11ff11fe11fd11fc11fb11fb11fa11f911f911f811f711f711f611f511f4,0x120b120b120a1209120812071206120512051204120412031202120112001200,0x12161215121512141214121312131212121212111210120f120e120d120d120c,0x12241223122212211220121f121e121d121d121c121c121b121a121912181217,0x12311230122f122e122d122d122c122b122a1229122912281227122612251224,0x123e123d123d123c123b123a1239123812371236123512341234123312331232,0x124a1249124812471246124512451244124312431243124212411240123f123f,0x1257125612561255125412531252125112501250124f124e124d124c124b124b,0x12621261126112601260125f125e125d125c125b125b125a1259125912581258,0x126e126d126c126b126a126a1269126912681267126612651265126412631263,0x12791278127712771276127512741274127312721272127112711270126f126e,0x12821282128112801280127f127e127d127d127c127c127c127b127a127a127a,0x128d128c128c128c128b128a1289128812871286128512851285128412841283,0x1295129412941294129312931292129112911290128f128f128e128e128d128d,0x129d129c129c129c129b129a129a129912991299129812981297129612961295,0x12a312a312a212a212a212a112a112a112a112a0129f129f129e129e129d129d,0x12ab12aa12aa12a912a912a812a812a812a812a712a612a512a512a412a412a3,0x12b212b212b212b012b112b012b012b012af12af12ae12ad12ac12ab12ab12ab,0x12b912b912b912b812b812b812b812b712b712b512b612b512b412b312b312b3,0x12c212c212c212c112c012c012c012bf12bf12be12bd12bc12bc12bb12ba12ba,0x12cc12cc12cc12cb12ca12ca12c912c812c712c712c612c512c412c412c312c3,0x12d812d712d712d612d512d512d412d412d312d212d112d012cf12ce12ce12cd,0x12e412e312e312e212e112e012df12de12dd12dc12dc12db12da12da12d912d8,0x12f212f112f012ef12ee12ed12ed12ec12eb12ea12e912e812e712e612e612e5,0x130012ff12fe12fd12fc12fc12fb12fa12f912f812f812f712f612f512f412f3,0x130e130d130c130c130b130a130a130913081307130613051304130313021301,0x131c131b131b131a13191318131713171316131513141313131213111310130f,0x132913281327132613251324132413231322132113211320131f131e131e131d,0x1333133213321331133113301330132f132f132e132d132d132c132b132a132a,0x133c133c133b133b133b133a133a133913391338133713361336133513351334,0x134413431342134113411340134013401340133f133f133e133e133d133d133d,0x134b134a134a134a134a13491349134813481347134713471347134513461345,0x134f09370937134e134e134e134e134d134d134d134d134d134c134b134b134b,0x135513551354135413541353135313531353135213521352135113511350134f,0x135b135a135a135a135a13591359135813581358135713571357135613561356,0x13641363136313621361136113611360135f135e135e135e135e135d135c135b,0x9560956136d136c136b136b136a136a13691368136813671366136613651364,0x13700960095f136f136e095c095c095b095b095a095a095a0959095809580957,0x137a137913791378137713761376137513751374137413741373137209611371,0x96b13811381096a096a13801380137f137e137e137e137d137c137c137b137b,0x97509740974097309720972097109710970096f096f096e096d096d096c096c,0x1382097d097d04f204f1097c097c097b097a097a097909780978097709770976,0xf150f15138a138a1389138804fc1387138604f904f91385138404f7097e1383]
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

def localPhase5 : Phase := ⟨439,36,992,32⟩
def refs5 : Array ℕ := #[0x4ff0f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1a0f190f190f180f170f170f160f15,0x507050605060505050505040503050305020f220f21050105000f200f2004ff,0x21051105100510050f050e050e050d050c050c050b050b050a050905090508,0x2c002c002b002b002a00290029002700260513051300240024051205120022,0x36138e138d00340033138c138c00320032138b00310030002f002e002e002d,0x1395139413941394139313931393139213921391139113911390138f138f0037,0x139a0f250f250f250f250f240f240f2413990f230f230f231398139713961396,0xc840c840f290f290f290f290f290f290f280f270f270f270f270f260f260f26,0x516139b051605150516051605150515051505140514051405140c8405140514,0x139d139d139c139c139c139c139c139c139c139b139b05160516139b139b0516,0x13a10f2a0f2a13a013a0139f139f139f139f139e139e139e139e139d139d139d,0xf3213a20f310f300f300f2f0f2f0f2e0f2d0f2d0f2d0f2c0f2c0f2c0f2b13a1,0x13ab13aa13aa13a913a913a813a813a713a613a613a513a413a413a313a30f33,0x13b513b413b313b213b213b113b113b013b013af13af13ae13ad13ad13ac13ac,0x13bf13be13bd13bd13bc13bc13bb13ba13ba13b913b913b813b813b713b713b6,0x13cb13ca0f5013c913c813c713c713c613c513c413c413c313c213c113c113c0,0x13d713d713d613d513d413d313d313d213d113d113d013cf13cf13ce13cd13cc,0x13e413e413e313e213e113e013df13de13dd13dc13dc13db13da13da13d913d8,0x13ef13ee13ed13ed13ec13eb13eb13ea13e913e813e813e813e713e613e613e5,0x13fa13f913f913f813f813f713f613f613f513f413f413f313f213f113f013ef,0x14061405140414041403140214011400140013ff13fe13fe13fd13fc13fc13fb,0x1410140f140e140d140d140c140c140b140a140a140914091408140714071406,0x141b141b141a141a141914181417141714161416141514141413141214121411,0x142514251424142414241423142314221422142114211420141f141e141d141c,0x142f142f142f142e142d142c142c142b142a1429142814271427142614261426,0x1438143814381437143614351434143414331432143214311431143014301430,0x143f143f143f143e143e143d143c143b143b143a143a143a143a143914391439,0x1444144314431442144214431442144114411441144114411440144014401440,0x1449144914491448144614471446144614461445144514451444144414441444,0x144e144e144c144d144d144c144b144b144b144b144a144a144a144a144a1449,0x1457145614561455145514541453145214511451145114501450144f144f144e,0x1462146214611460145f145e145d145c145c145b145b145a1459145914581458,0x146e146d146d146c146b146a1469146814671466146614651464146414641463,0x147c147b147a1479147814771476147514741473147214711470146f146f146e,0x14891488148714861485148414841483148214811480147f147f147e147e147d,0x149714971496149514941493149214911490148f148f148e148d148c148b148a,0x14a414a314a214a114a114a014a014a0149f149e149d149c149b149a14991498,0x14b014af14af14ae14ae14ad14ac14ac14ab14aa14a914a814a714a614a614a5,0x14bc14bb14ba14b914b814b714b714b614b614b514b414b414b314b214b214b1,0x14c614c614c514c514c414c314c314c214c214c114c014bf14be14bd14bd14bc,0x14d114d014cf14ce14ce14cd14cd14cc14cc14cb14cb14ca14ca14c914c814c7,0x14d914d914d814d814d814d714d614d514d514d414d414d314d314d214d214d2,0x14e014e014df14df14df14de14de14de14dd14dd14dc14db14db14da14da14da,0x14e814e814e714e714e614e614e614e514e414e414e314e314e214e214e114e0,0x14f114f014f014f014f014ef14ee14ed14ed14ec14eb14eb14eb14ea14ea14e9,0x14f814f714f714f714f614f614f614f514f514f414f314f314f214f214f214f1,0x14ff14ff14ff14fe14fe14fd14fc14fc14fb14fa14fa14fa14f914f914f814f8,0x1507150615061506150515041504150315031503150215011501150015001500,0x15111510150f150f150e150e150e150d150c150c150b150b150a150915081508,0x151a151a151a1519151815171517151615161515151415141513151215121511,0x152215221521152115201520151f151f151e151e151d151d151c151c151b151b,0x152c152c152b152b152a15291528152715271526152615251524152415241523,0x1539153915381537153615351535153415331533153215311530152f152e152d,0x1544154315431542154115411540153f153f153e153e153d153c153b153b153a,0x1553155215511550154f154e154d154c154c154b154a15491548154715461545,0x156115601560155f155e155d155c155b155a1559155815571556155515551554,0x156f156e156d156c156b156a156a156915691568156715661565156415631562,0x157c157b157b157a157915781578157715761575157415731572157115711570,0x158b158a15891588158715871586158515841583158215811580157f157e157d,0x1596159515941594159315921592159115911590158f158e158d158c158c158b,0x15a115a015a015a0159f159f159e159d159d159c159c159b159a159915981597,0x15a715a815a715a715a615a615a615a515a415a415a315a215a215a115a115a1,0x15ac15ac15ac15ac15ac15ab15aa15aa15aa15aa15a915a915a915a915a915a7,0x15b115b115b115b015b015b015b015b015af15af15af15ae15ae15ad15ac15ac,0x15b615b615b615b515b415b415b415b315b315b315b315b215b215b215b215b1,0x1149114811471147114711461145114511441144114315b715b7114111411141,0x7370736115207350734114f114f114f114e114d114d114c114b114a114a114a,0x298029715bd15bc15bb15ba15ba15b915b915b8073a073a0738073807380737,0x15c715c615c615c515c515c415c315c215c115c015c015bf15bf15be029a0299,0x15d415d315d215d115d015d015cf15ce15cd15cc15cb15cb15ca15c915c915c8,0x15e015df15df15de15dd15dc15db15da15d915d915d915d815d715d615d615d5,0x15ee15ed15ec15eb15ea15ea15e915e815e815e715e615e515e415e315e215e1,0x15fa15f915f915f815f715f715f615f515f415f315f215f215f115f015f015ef,0x16071606160516041603160216021601160015ff15fe15fe15fd15fd15fc15fb,0x16141613161216111610160f160f160e160d160c160b160b160a160916091608,0x162216211620161f161e161d161c161b161a1619161916181617161716161615,0x1630162f162e162e162d162c162b162a162a1629162816271626162516241623,0x163e163e163d163c163b163a1639163816371636163516341633163216311631,0x16491648164816471646164516451644164416431642164216411640163f163f,0x165316521651165016501650164f164f164f164e164e164d164c164c164b164a,0x165c165c165c165b165b165a1659165816581657165616551655165416541653,0x1661166116601660166016601660166011e911e9165f165f165f165f165e165d,0x1662166216621662166216621661166116611661166116611661166116611661,0x1668166716661666166616651665166416641664166316641664166316631662,0x166f166e166e166e166d166d166c166c166b166a166a166a1669166916681668,0x167816781678167716761675167516741673167316721671167116711670166f,0x16831683168216811680167f167f167e167e167d167d167c167b167a16791679,0x168e168d168d168c168c168b168a168916891688168816871686168516851684,0x169c169b169b169a16991698169716961696169516941693169216911690168f,0x16a916a816a716a616a516a516a416a316a216a116a116a0169f169e169d169c,0x16b616b516b516b416b316b216b116b016af16ae16ad16ac16ac16ab16ab16aa,0x16c316c216c216c116c016bf16be16bd16bc16bb16bb16ba16b916b816b716b7,0x16cf16ce16ce16cd16cc16cb16cb16ca16c916c916c816c716c616c516c416c4,0x16da16d916d816d716d716d616d516d516d416d316d316d216d116d116d016d0,0x16e616e516e416e316e216e116e016e016df16de16de16dd16dd16dc16db16db,0x16ef16ee16ee16ee16ed16ec16eb16eb16ea16e916e916e816e816e716e716e6,0x16f716f716f616f616f616f516f416f316f316f216f216f216f116f016f016f0,0x170117001700170016ff16fe16fe16fd16fc16fb16fa16fa16fa16f916f916f8,0x1709170817081708170717071706170517051704170317031702170217011701,0x17121711171117111710170f170f170e170e170e170d170c170b170a170a1709,0x1719171917181718171817171717171717171715171617151714171317121712,0x172117201720171f171f171e171e171e171e171d171c171b171b171a171a1719,0x1728172817281726172717261726172617251725172417231722172117211721,0x172e172e172e172d172d172d172d172c172c172b172a172a1729172917291729,0x17361736173617351734173417341733173317321731173017301730172f172f,0x174017401740173f173e173e173d173c173b173b173a17391738173817371737,0x174d174c174b174a174917481747174717461745174517441743174217421741,0x175917581758175717561755175417531752175117511750174f174f174e174d,0x1767176617661765176417631763176217611760175f175e175d175c175b175a,0x17761775177417731772177217711770176f176e176d176c176b176a17691768,0x17841783178217811780177f177f177e177d177c177b177a1779177817771777,0x179117901790178f178e178d178c178c178b178a178a17891788178717861785,0x179e179d179d179c179b179a179a179917981797179617951794179317931792,0x17a817a717a717a617a617a517a517a417a417a317a217a217a117a0179f179f,0x17b117b117b017b017b017af17af17ae17ae17ad17ad17ac17ac17ab17aa17a9,0x17b8134417b717b617b617b517b517b517b517b417b417b317b317b217b217b2,0x17be17bd17bd17bd17bd17bc17bc17bb17bb17ba17ba17ba17ba17b9134517b9,0x17c2134f134f17c117c117c117c117c017c017c017c017c017bf17be17be17be,0x17c817c817c717c717c717c617c617c617c617c517c517c517c417c417c317c2,0x135b17cd17cd17cd17cd17cc17cc17cb17cb17cb17ca17ca17ca17c917c917c9,0x17d11363136317d017cf136113611360135f135e135e135e135e135d17ce135b,0x17da17da17d917d817d717d717d617d617d517d417d417d317d217d2136517d1,0x1370137017e1136f136e17e017e017df17df17de17de17de17dd17dc17dc17db,0x137a137913791378137713761376137513751374137413741373137213711371,0x17e213811381096a096a13801380137f137e137e137e137d137c137c137b137b,0x17eb17ea17ea17e917e817e8097117e717e6096f096f17e517e4096d096c17e3,0x138217f517f517f417f317f217f217f117f017f017ef17ee17ee17ed17ed17ec,0xf150f15138a138a1389138813881387138617f717f713851384138417f61383]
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

def localPhase6 : Phase := ⟨475,37,960,32⟩
def refs6 : Array ℕ := #[0x4ff17f80f1e0f1e0f1d0f1c0f1c0f1b0f1a0f190f190f180f170f170f160f15,0x5070c7a05060c7905050c78050305030c770f220f2205010c760f200f200c75,0x98e00210c8105100c800c7f0c7f050d0c7e050c0c7d050b0c7c050905090c7b,0x995002c09940994099300290029002900260c830513099100240c820512098f,0x360036099a0034099900330033099800320997003100300996002f002f002d,0x3f003d003d003d099e003c003c099d003b099c099c003a099b003800380038,0x460f250f25004500450f240f24004400430f230042004200410040003f003f,0xc840c840f290f290f290f290f290f290f270f270f270f270f270f260f260047,0x516051605160516051605160516051605160c840c840c840c840c840c840c84,0x5200520c850c850c850c850c85051705170517051705170517051705170516,0x9a417f9051a09a209a209a205190519051909a10c860c860c860c8600520052,0x17fe17fd17fd17fc17fc17fc0f3017fb17fb0f2e0f2e09a609a617fa17fa09a4,0xc870c870f3b1806180518041803180218020f380f3818011801180017ff17ff,0xc9218090c910c900c900c8f0c8e0c8d0c8c0c8b0c8a180818080c890c881807,0x1814181418131813181218111810180f180f180e180d180c180b180a180a0c92,0x181f181e0c9f181d0f4f181c181c181b181a1819181818171817181618161815,0x182718270f5c0f5c182618250f591824182318230f561822182218210f541820,0x5480f690f680f670f67182b182b0f640f630f620f62182a18290f600f5f1828,0xf740f730f720f720f710f700f700f6f0f6e0f6d0f6d0f6d0f6c0f6b0f6b0f6a,0x182e182d182d182c182c0f7b0f7a0f7a0f790f780f780f770f760f750f750f74,0x1838183718361836183518340f86183318331832183118310f8118301830182f,0x18461845184418431843184218411840183f183e183d183c183b183a18391838,0x18511850184f184f184e184e184d184c184b184a184918491848184718471847,0x185b185a18591859185818571857185618561855185518551854185318521852,0x186518651865186418631862186218611860185f185e185e185e185d185d185c,0x186c186c0fbc0fbc186b186a186a186a18691869186918681868186718661866,0xfc40fc40fc30fc30fc318701870187018700fc0186f186f186e186d186d186d,0x18721872187218720fc70fc71871187118710fc50fc50fc50fc50fc50fc40fc4,0x1876187618761876187518751874187418741874187418741873187218721872,0x187b187b1879187a187a18791878187818781878187718771877187718771876,0xfd80fd80fd8187e187e187d0fd40fd40fd3187c187c0fd10fd10fd10fd1187b,0xfe40fe40fe30fe20fdf0fe00fdf0fde18800fdd0fdd0fdb0fdb0fdb0fda187f,0xff018810fef0fee0fed0fec0feb0fea0fe90fe80fe80fe70fe60fe60fe60fe5,0xffd0ffd0ffb0ffa0ff90ff818820ff60ff50ff50ff40ff30ff20ff10ff10ff0,0x100b100a1009100810071006100518861003100310011885100018840fff1883,0x10191019101810171017101510141013101210111010100f100e100d100d100c,0x1026102510241023102310221022102210211020101f101e101d101c101c101a,0x103318891889103118881030102f1887102e102c102c102b102a102910281027,0x18921891103d103d1890188f188f103a188e188d1038188c188b10361035188a,0x189d189d189c189b189a18991898189718971896104318951894189318931040,0x18a818a718a618a518a518a418a418a318a318a218a118a018a0189f189f189e,0x18b118b118b018b018b018af18af18ae18ae18ad18ac18ab18ab18a918aa18a9,0x18b918b918b818b818b718b618b618b618b518b518b518b418b418b318b218b2,0x18c218c218c118c118c018bf18be18be18bd18bc18bc18bc18bb18bb18bb18ba,0x18c918c818c818c718c718c718c618c618c618c518c418c418c318c318c318c2,0x1080108018cc18cb18cb18cb18ca18ca18ca107c107c107b107b107b18c918c9,0x18d218d218d118d118d118d018cf18cf18ce18ce18cd18cd18cd18cd10811081,0x18da18d918d918d918d918d818d818d818d718d718d618d518d418d418d318d3,0x18e418e318e218e118df18e018df18de18de18dd18dc18dc18dc18db18da18da,0x18ed18ec18ec18eb18ea18ea18ea18e918e918e818e718e718e618e518e518e4,0x18f818f818f718f718f618f618f518f418f318f318f218f118f018f018ef18ee,0x1902190219011901190018ff18ff18fe18fe18fd18fc18fb18fa18fa18fa18f9,0x10c0190b10be10be190a1909190919081907190710b8190619051904190310b4,0x191210ca10ca191110c81910190f10c6190e10c510c5190d10c310c2190c10c1,0x10da10d910d810d710d610d510d410d310d310d110d110d010cf10ce10cd10cc,0x10e810e710e710e610e510e410e310e210e110e010df10de10dd10dc10dc10db,0x10f610f510f410f310f210f110f110f010f010ef10ee10ed10ec10eb10ea10e9,0x1103110211021101110010ff10fe10fd10fc10fb10fb10fa10f910f810f810f7,0x111211111110110f110e110e110d110c110b110a110911081107110611051104,0x111d111c111b111b111a11191119111811181117111611151114111311131112,0x19171128112719161915191511241124191411221122112211211913111e111e,0x191b191b191b191b191a191a191a112c19191919112b19181918191719171917,0x192219211921192119211920191f191f191f191f191d191e191d191d191c191b,0x1925113b19241924192419241138113811381138192319231923192219221922,0x1142114211421927192719271926192619261926113c113c113c113c113b1925,0x114b192e192d192d192d1148192c192c192b192b1145192a192a192919281928,0x1938193719371936193519341933193319331932193219311930192f192f192f,0xdc30dc30dc20dc10dc00dbf0dbf0dbe0dbe0dbe0dbd0dbd0dba0dba19391938,0xb050b040dcd0b020b020dcb0dcb0dca0dc90dc80dc70dc60dc60dc50dc40dc4,0x194119401940193f193e193d193c193c193b193a0b090b090b080b060b060b05,0x194c194c1168194b194a19491948194719461946194619451944194319421941,0x1957195619551954195319531952116f116f116e19511950194f194e194e194d,0x1180117f117f117e117d117d117c117b195c195c195b195b195a195919591958,0x195f118c118b195e195d11881188118711871185118411841183118311821181,0x1966119a119a1965119719641963119411941962119111911961118f118f1960,0x1970196f196e196d196c196c196b11a3196a19691969196819671967119d119d,0x197a197911b511b519781977197719761976197519741973197211ac19711971,0x198519841983198219811980197f11bf197e197e197d197d197c197c197b197b,0x198e198d198d11ce198c198c11cc198b198a19891988198819871986198611c6,0x199911da199819971996199519941993199319921991199119901990198f198e,0x199d199d199d11e111e1199c199c11df11df11df199b199a199a199a11dc1999,0x11e611e611e511e511e511e511e511e507d107d107d107d107d107d107d011e3,0x11e711e711e711e711e711e711e611e711e711e611e611e611e611e611e611e6,0x11ed11ec11eb11eb11eb11ea11ea11e911e911e911e911e911e911e911e811e7,0x11f411f311f311f311f211f211f111f111f011ef11ef11ef11ee11ee11ed11ed,0x199e199e11fe11fd11fd11fb11fb11fb11f911f911f811f711f711f611f511f4,0x19a3120b120b19a212091207120619a1120519a01204120312031202199f199f,0x19ab19aa19aa19a919a919a819a819a719a719a619a5120f120f19a419a4120c,0x122419b0122219af12201220121e19ae121d19ad121c19ac121a121a12181218,0x19b612301230122e19b5122d19b419b3122b1229122919b212271227122519b1,0x123e123d123d123c123b123a123a123812371236123519b8123419b712331232,0x19ba124912481247124612451245124412431243124312421241124019b9123f,0x125712561256125519bd19bc19bb125112501250124f124d124d124c124b124b,0x19c819c719c719c619c619c519c419c319c219c119c119c019bf19bf19be19be,0x19d319d219d219d119d019d019cf19cf19ce19cd19cc19cb19cb19ca19c919c9,0x19de19dd19dc19dc19db19da19da19da19d919d819d719d619d619d519d419d3,0x19e919e919e819e719e719e619e519e419e419e319e219e219e119e019df19df,0x19f219f119f019f019f019ef19ee19ee19ed19ed19ec19ec19ec19eb19ea19ea,0x129719fa19fa19f919f919f919f819f719f619f519f419f419f419f419f319f3,0x129f129f129f129e1a001a0019ff19ff19ff129b19fe19fd19fc19fc19fb19fb,0x1a041a031a0312a412a412a412a412a312a312a31a021a021a021a021a011a01,0x1a0b1a0b1a0a1a091a091a091a081a081a081a081a071a061a061a051a041a04,0x1a121a121a111a101a101a101a101a101a0f1a0f1a0e1a0d1a0c1a0b1a0b1a0b,0x1a191a191a191a181a181a181a181a171a171a151a161a151a141a131a131a13,0x1a231a231a231a221a211a201a201a1f1a1f1a1e1a1d1a1c1a1c1a1b1a1a1a1a,0x1a291a291a2912cb1a281a2812c81a271a261a2612c512c51a251a251a241a24,0x1a2e12d712d71a2d12d51a2c12d412d41a2b12d212d112cf12cf1a2a1a2a12cd,0x12e412e312e312e212e112e012df12de12dd12dc12dc12db12da12da1a2f12d8,0x12f212f112f012ef12ee12ed12ed12ec12eb12ea12e912e812e712e612e612e5,0x130012ff12fe12fd12fc12fc12fb12fa12f912f812f812f712f612f512f412f3,0x130e130d130c130c130b130a130a130913081306130613051304130313021301,0x131c131b131b131913191a31131713171a30131513141313131213111310130f,0x1a371a361a35132513251a341a3413231a3313211321131f131f1a321a32131d,0x1a3e1a3d1a3d1a3c1a3c1a3b1a3b1a3a1a3a132e132d1a39132b132b132a1a38,0x1a461a461a451a451a451a441a441a431a431a421a411a401a401a3f1a3f1333,0x1a4d1a4c1a4c1a4b1a4b1a4a1a4a1a4a1a4a1a491a491a481a481a471a471a47,0x1a561a551a541a541a541a531a531a521a521a511a511a511a511a501a4f1a4e,0x1a5a0edb1a591a591a59135013501a581a571a571a571a571a571a561a561a56,0x135813581357135713561356135613551355135513541354135413540edb1a5a,0x1a5f1a5e1a5e135c135c135c09431a5d1a5d1a5c1a5c1a5b1a5b1a5b13581358,0x1a641a641a641a631a631a631a621a621a611a611a611a601a601a600ee01a5f,0xeef1a6d1a6c1a6c1a6b1a6b1a6b1a6a1a691a691a681a671a671a671a661a65,0x1a710ef90ef81a701a6f0ef60ef50ef40ef40ef30ef20ef20ef10ef11a6e0eef,0x1a7b1a7a1a791a791a781a771a771a761a751a741a741a741a731a730efa1a72,0xf041a841a830f030f031a821a811a801a7f1a7f1a7f1a7e1a7d1a7d1a7c1a7c,0xf0e097409740f0d0f0c0f0c0f0b0f0b0f0a0f090f090f080f070f060f050f05,0x1382097d097d0c720c71097c097c0f140f130f130f1209780f110f100f100f0f,0xf150f15138a138a1389138804fc13871a8604f904f91a85138404f7097e1382]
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

def localPhase7 : Phase := ⟨475,37,992,32⟩
def refs7 : Array ℕ := #[0x4ff17f80f1e0f1e0f1d0f1c0f1c0f1b0f1a0f190f190f180f170f170f160f15,0x5070c7a05060c7905050c78050305030c770f220f2205010c760f200f200c75,0x98e00210c8105100c800c7f0c7f050d0c7e050c0c7d050b0c7c050905090c7b,0x995002c09940994099300290029002900260c830513099100240c820512098f,0x361a891a8800340999138c138c099800321a87003100300996002f002f002d,0x13961394139413941a8d139313931a8c13921a8b1a8b13911a8a138f138f0038,0x139a0f250f250f250f250f240f240f2413990f230f230f231398139713961396,0xc840c840f290f290f290f290f290f290f270f270f270f270f270f260f260f26,0x516139b05160516051605160516051605160c840c840c840c840c840c840c84,0x139e139e1a8e1a8e1a8e1a8e1a8e139c139c139c139c05170517139c139c0516,0x17f917f913a11a911a911a9113a013a013a01a901a8f1a8f1a8f1a8f139e139e,0x17fe1a9217fd17fc17fc17fc0f3017fb17fb0f2e0f2e17fa17fa17fa17fa17f9,0x1a9b1a9b13ab1a9a1a991a981a971a961a9613a713a71a951a951a941a9317ff,0x1aa71aa618091aa51aa51aa41aa31aa21aa11aa01a9f1a9e1a9e13ae1a9d1a9c,0x1ab21ab21ab11ab11ab01aaf1aae1aad1aad1aac1aab1aaa1aa91aa81aa81aa7,0x1abd1abc181e1abb13c91aba1aba1ab91ab81ab71ab61ab51ab51ab41ab41ab3,0x1ac51ac513d613d61ac41ac313d31ac21ac11ac113d01ac01ac01abf13ce1abe,0x13e413e413e313e213e21aca1ac913de13dd13dc13dc1ac81ac713da13d91ac6,0x13ef13ee13ed13ed13ec13eb13eb13ea13e913e813e813e813e713e613e613e5,0x1acd1acc1acc1acb1acb13f713f613f613f513f413f413f313f213f113f013ef,0x1ad81ad71ad61ad61ad51ad41ad31ad21ad21ad11ad01ad013fd1acf1acf1ace,0x1ae41ae31ae21ae11ae11ae01adf1ade1add1adc1adb1adb1ada1ad91ad91ad8,0x1af01aef1aee1aee1aed1aed1aec1aeb1aea1ae91ae81ae81ae71ae61ae61ae5,0x1afa1afa1af91af91af81af71af71af61af61af51af51af41af31af21af11af1,0x1b041b041b041b031b021b011b011b001aff1afe1afd1afd1afd1afc1afc1afb,0x1b0a1b0a143914391b091b081b071b071b061b061b06143314331b051b051b05,0x144114411440144014401b0d1b0c1b0c1b0c143c143c143c143b1b0b1b0b1b0b,0x1b101b101b101b0f1b0e14441b0e1b0e1b0e1442144214421442144214411441,0x1b151b151b151b141b121b131b121b121b121b121b121b121b111b101b101b10,0x1b1a1b1a1b181b191b191b181b171b171b171b171b161b161b161b161b161b15,0x1456145614561b1d1b1d1b1c1452145214511b1b1b1b144f144f144f144f1b1a,0x1462146214611460145e145e145d145c1b1f145b145b14591459145914581b1e,0x146e1b20146d146c146b146a1469146814671466146614651464146414641463,0x147c147c147a1479147814771477147514741473147214711470146f146f146e,0x14891488148714861485148414841b241482148214801b23147f1b22147e1b21,0x149714971496149514951493149214911490148f148f148e148d148c148b148a,0x14a414a314a214a114a114a014a014a0149f149e149d149c149b149a1b251498,0x14b01b281b2814ae1b2714ad14ac1b2614ab14a914a914a814a714a614a614a5,0x1b311b3014b914b91b2f1b2e1b2e14b61b2d1b2c14b41b2b1b2a14b214b21b29,0x1b3a1b3a1b391b391b381b371b371b361b361b3514bf1b341b331b321b3214bc,0x1b461b451b441b431b431b421b421b411b411b401b3f1b3e1b3e1b3d1b3c1b3b,0x1b4f1b4f1b4e1b4e1b4e1b4d1b4c1b4b1b4b1b4a1b4a1b491b491b471b481b47,0x1b581b581b571b571b561b551b551b551b541b541b531b521b521b511b501b50,0x1b611b611b601b601b5f1b5e1b5e1b5e1b5d1b5c1b5c1b5c1b5b1b5b1b5a1b59,0x1b671b661b661b651b651b651b641b641b641b631b631b631b621b621b621b61,0x1b6b1b6b1b6b1b6a1b6a1b6a14f814f814f814f71b691b681b681b681b671b67,0x1b731b731b721b711b711b701b6f1b6f1b6e1b6e1b6d1b6d1b6d1b6d1b6c1b6c,0x1b7b1b7a1b7a1b7a1b7a1b791b791b791b781b781b771b761b751b751b741b74,0x1b831b821b811b811b801b801b801b7f1b7f1b7e1b7d1b7d1b7d1b7c1b7b1b7b,0x1b8c1b8b1b8b1b8a1b891b891b891b881b881b871b861b861b851b841b841b83,0x1b971b971b961b961b951b951b941b931b921b921b911b901b8f1b8f1b8e1b8d,0x1ba11ba11ba01ba01b9f1b9e1b9d1b9c1b9c1b9b1b9b1b9a1b991b991b991b98,0x15391bab153715371baa1ba91ba91ba81ba71ba71ba61ba51ba41ba31ba2152d,0x1bb2154315431bb115411bb01baf153f1bae153e153e1bad153c153b1bac153a,0x1553155215511550154f154e154d154c154c154a154a15491548154715461545,0x156115601560155f155e155d155c155b155a1559155815571556155515551554,0x156f156e156d156c156b156a156a156915691568156715661565156415631562,0x157c157b157b157a157915781578157715761575157415731572157115711570,0x158b158a15891588158715871586158515841583158215811580157f157e157d,0x1596159515941594159315921592159115911590158f158e158d158c158c158b,0x1bb715a015a01bb61bb51bb5159d159d1bb4159b159b159b159a1bb315971597,0x1bbb1bbc1bbb1bbb1bba1bba1bba15a41bb91bb915a31bb81bb81bb71bb71bb7,0x1bc21bc11bc11bc11bc11bc01bbf1bbf1bbf1bbf1bbd1bbe1bbd1bbd1bbd1bbb,0x15b315b315b215b215b215b215b115b115b115b115b01bc41bc41bc31bc21bc2,0x15b715b715b71bc51bc51bc515b515b515b515b515b415b415b415b415b315b3,0x114b192e192d192d192d1148192c192c192b192b11451bc61bc6192919291929,0xdb80db719370db60db519341933193319331932193219311930192f192f192f,0xaf70af61bcb1bca1bc91bc81bc81bc71bc71bc70dbc0dbc0dbb0dbb0db90db8,0x1bd71bd61bd51bd41bd41bd31bd21bd11bd01bcf1bce1bcd1bcd1bcc0af90af8,0x1be31be21be11be01bdf1bde1bdd1bdd1bdc1bdb1bda1bda1bd91bd81bd81bd7,0x1bed1bed15e01bec1beb1bea1be91be81be71be71be71be61be51be41be41be3,0x1bf81bf71bf61bf51bf41bf41bf315e815e815e715e71bf21bf11bf01bef1bee,0x15fa15f915f915f815f715f715f615f51bfe1bfd1bfc1bfc1bfb1bfa1bfa1bf9,0x1c01160616051c001bff160216021601160115ff15fe15fe15fd15fd15fc15fb,0x1c07161316131c0616101c051c05160e160e1c04160b160b1c03160916091c02,0x1c121c111c101c0f1c0e1c0d1c0c161c1c0b1c0a1c0a1c091c081c0816161616,0x1c1c1c1b162f162f1c1a1c191c191c181c181c171c161c151c1416261c131c13,0x1c271c261c251c241c231c221c2116391c201c201c1f1c1f1c1e1c1e1c1d1c1d,0x1c301c2f1c2f16481c2e1c2e16461c2d1c2c1c2b1c2a1c2a1c291c281c281640,0x1c3a16531c391c381c371c371c361c351c351c341c331c331c321c321c311c30,0x1c3d1c3d1c3d165c165c1c3c07d6165a165a165916591c3b1c3b1c3b16551c3a,0x1661166116601660166016601660166011e911e911e911e911e911e911e8165e,0x1662166216621662166216621661166116611661166116611661166116611661,0x1668166716661666166616651665166416641664166316641664166316631662,0x166f166e166e166e166d166d166c166c166b166a166a166a1669166916681668,0x1c3e1c3e1678167716771675167516751673167316721671167116711670166f,0x1c4416831c431c421681167f167f1c41167e1c40167d167c167c167b1c3f1c3f,0x1c4c1c4b1c4b1c4a1c4a1c491c481c471c471c461c46168716871c451c451684,0x169c1c51169b1c501699169916971c4f16961c4e16941c4d1692169216901690,0x1c5816a81c5716a61c5616a51c551c5416a316a116a11c53169f169f169d1c52,0x16b616b516b516b416b316b21c5b16b016af16ae16ad1c5a16ac1c5916ab16aa,0x1c5d16c216c216c116c016bf16be16bd16bc16bb16bb16ba16b916b81c5c16b7,0x16cf16ce16ce16cd1c5f1c5e1c5e16ca16c916c916c816c616c616c516c416c4,0x1c6a1c691c681c671c671c661c651c651c641c631c631c621c611c611c601c60,0x1c761c751c741c731c721c711c701c701c6f1c6e1c6e1c6d1c6d1c6c1c6b1c6b,0x1c801c7f1c7f1c7f1c7e1c7d1c7c1c7c1c7b1c7a1c791c781c781c771c771c76,0x1c8b1c8b1c8a1c891c891c881c871c861c861c851c841c841c831c821c811c81,0x1c941c931c921c921c921c911c901c901c8f1c8f1c8e1c8e1c8e1c8d1c8c1c8c,0x1c9b1c9a1c9a1c991c991c991c981c981c971c971c961c961c961c961c951c95,0x17161716171617131ca11ca11ca01ca01ca017101c9f170f1c9e1c9d1c9c1c9c,0x1ca51ca41ca4171a171a171a171a1719171917191ca3171817181ca31ca21ca2,0x1cac1cac1cab1caa1caa1caa1ca91ca91ca91ca91ca81ca71ca71ca61ca51ca5,0x1cb31cb31cb21cb11cb11cb11cb11cb11cb01cb01caf1cae1cad1cac1cac1cac,0x1cb91cb91cb91cb81cb81cb81cb81cb71cb71cb61cb51cb51cb41cb41cb41cb4,0x1cc31cc31cc31cc21cc11cc01cc01cbf1cbf1cbe1cbd1cbc1cbc1cbb1cba1cba,0x1cc91cc91cc9173f1cc81cc8173c1cc71cc61cc6173917391cc51cc51cc41cc4,0x1cce174c174b1ccd17491ccc174717471ccb17451745174317431cca1cca1741,0x175917581758175717561755175417531752175117511750174f174f1ccf174d,0x1767176617661765176417631763176217611760175f175e175d175c175b175a,0x17761775177417731772177217711770176f176e176d176c176b176a17691768,0x17841783178217811780177f177f177e177d177b177b177a1779177817771777,0x179117901790178e178e1cd1178c178c1cd0178a178a17891788178717861785,0x1cd61cd51cd5179b179b1cd41cd417991cd317971796179417941cd21cd21792,0x1cdd1cdc1cdc1cdb1cdb1cda1cda1cd91cd917a317a21cd817a017a0179f1cd7,0x1ce51ce51ce41ce41ce41ce31ce31ce21ce21ce11ce11ce01ce01cdf1cde17a8,0x1ceb1a4d1a4d1cea1cea1ce91ce91ce91ce91ce81ce81ce71ce71ce61ce61ce6,0x1cf31cf21cf11cf11cf11cf01cf01cef1cef1cee1cee1cee1cee1ced1a4e1cec,0x1cf71a5a1cf61cf61cf617c317c31cf51cf41cf41cf41cf41cf41cf31cf31cf3,0x17cb17cb17ca17ca17c917c917c917c817c817c817c717c717c717c71a5a1cf7,0x1a5f1cfb1cfb17ce17ce17ce135b1cfa1cfa1cf91cf91cf81cf81cf817cb17cb,0x1cfd1a641a641cfc1cfc1a631a621a621a611a611a611a601a601a601a5f1a5f,0x1d061d051d041d041d031d031d031d021d011d011d001cff1cff1cff1a661cfe,0x1a711a711d0d1a701a6f1a6f1d0c1d0b1d0b1d0a1d091d091d081d081d071d06,0x1a7b1a7a1a791a791a781a771a771a761a751a741a741a741a731a731a721a72,0x1d0e1a841a830f030f031a821a811a801a7f1a7f1a7f1a7e1a7d1a7d1a7c1a7c,0x1d1617ea17ea1d151d141d140f0b1d131d120f090f091d111d100f060f051d0f,0x138217f517f51d1e1d1d17f217f21d1c1d1b1d1b1d1a17ee1d191d181d181d17,0xf150f15138a138a13891388138813871a8617f717f71a851384138417f61382]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1024 : ∀ i : Fin 32, refOK localPhase7 refs7 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1056 : ∀ i : Fin 32, refOK localPhase7 refs7 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1088 : ∀ i : Fin 32, refOK localPhase7 refs7 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1120 : ∀ i : Fin 32, refOK localPhase7 refs7 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1152 : ∀ i : Fin 32, refOK localPhase7 refs7 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1184 : ∀ i : Fin 32, refOK localPhase7 refs7 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1216 : ∀ i : Fin 32, refOK localPhase7 refs7 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1248 : ∀ i : Fin 32, refOK localPhase7 refs7 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1280 : ∀ i : Fin 32, refOK localPhase7 refs7 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1312 : ∀ i : Fin 32, refOK localPhase7 refs7 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1344 : ∀ i : Fin 32, refOK localPhase7 refs7 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1376 : ∀ i : Fin 32, refOK localPhase7 refs7 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1408 : ∀ i : Fin 32, refOK localPhase7 refs7 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1440 : ∀ i : Fin 32, refOK localPhase7 refs7 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1472 : ∀ i : Fin 32, refOK localPhase7 refs7 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1504 : ∀ i : Fin 32, refOK localPhase7 refs7 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1536 : ∀ i : Fin 32, refOK localPhase7 refs7 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1568 : ∀ i : Fin 32, refOK localPhase7 refs7 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1600 : ∀ i : Fin 32, refOK localPhase7 refs7 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1632 : ∀ i : Fin 32, refOK localPhase7 refs7 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1664 : ∀ i : Fin 32, refOK localPhase7 refs7 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1696 : ∀ i : Fin 32, refOK localPhase7 refs7 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1728 : ∀ i : Fin 32, refOK localPhase7 refs7 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1760 : ∀ i : Fin 32, refOK localPhase7 refs7 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1792 : ∀ i : Fin 32, refOK localPhase7 refs7 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1824 : ∀ i : Fin 32, refOK localPhase7 refs7 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1856 : ∀ i : Fin 32, refOK localPhase7 refs7 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1888 : ∀ i : Fin 32, refOK localPhase7 refs7 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1920 : ∀ i : Fin 32, refOK localPhase7 refs7 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1952 : ∀ i : Fin 32, refOK localPhase7 refs7 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_1984 : ∀ i : Fin 32, refOK localPhase7 refs7 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_2016 : ∀ i : Fin 32, refOK localPhase7 refs7 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 2048) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := refChecked7_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked7_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked7_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked7_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked7_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked7_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked7_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked7_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked7_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked7_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked7_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked7_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked7_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked7_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked7_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked7_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked7_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked7_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked7_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked7_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked7_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked7_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked7_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked7_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked7_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked7_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked7_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked7_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked7_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked7_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked7_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked7_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((960:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((475:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((928:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((928:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((928:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((928:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((928:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((928:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hR2_g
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
  · have hR0_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((475:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((992:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((992:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((992:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((992:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((992:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((992:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1_p hR2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase7 localHeights7
          979956 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
